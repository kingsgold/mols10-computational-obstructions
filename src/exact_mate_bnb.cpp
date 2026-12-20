// Exact Branch-and-Bound Transversal-Cover Mate Optimizer (exact_mate_bnb.cpp)
// Supports n <= 10 (n*n <= 100), multi-word uint64_t bitsets, zero heap allocation in DFS,
// 3*n exact partition additive upper bounds (rows, cols, A-symbols), and strict 3-way status:
// PROVEN_OPTIMAL / UNSAT_UNDER_WMIN / TIMEOUT_OPEN.

#include <algorithm>
#include <array>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

using Clock = std::chrono::steady_clock;

// ---------------------------------------------------------------------------
// Minimal standards-compliant recursive-descent JSON parser
// ---------------------------------------------------------------------------
struct JsonVal {
    enum Type { NUL, BOOL, INT, ARR, OBJ, STR } type = NUL;
    bool b_val = false;
    long long i_val = 0;
    std::string s_val;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;
};

class JsonParser {
public:
    explicit JsonParser(const std::string& src) : s_(src), pos_(0) {}

    JsonVal parse() {
        skip_ws();
        JsonVal v = parse_val();
        skip_ws();
        if (pos_ != s_.size()) {
            throw std::runtime_error("Trailing characters after JSON root");
        }
        return v;
    }

private:
    const std::string& s_;
    size_t pos_;

    void skip_ws() {
        while (pos_ < s_.size() && std::isspace(static_cast<unsigned char>(s_[pos_]))) {
            ++pos_;
        }
    }

    char peek() {
        skip_ws();
        if (pos_ >= s_.size()) {
            throw std::runtime_error("Unexpected end of JSON");
        }
        return s_[pos_];
    }

    JsonVal parse_val() {
        char c = peek();
        if (c == '{') return parse_obj();
        if (c == '[') return parse_arr();
        if (c == '"') {
            JsonVal v;
            v.type = JsonVal::STR;
            v.s_val = parse_str();
            return v;
        }
        if (c == 't' || c == 'f') return parse_bool();
        if (c == 'n') return parse_null();
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) return parse_num();
        throw std::runtime_error(std::string("Unexpected JSON char: ") + c);
    }

    std::string parse_str() {
        skip_ws();
        if (pos_ >= s_.size() || s_[pos_] != '"') {
            throw std::runtime_error("Expected '\"'");
        }
        ++pos_;
        std::string out;
        while (pos_ < s_.size()) {
            char c = s_[pos_++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos_ >= s_.size()) throw std::runtime_error("Unterminated string escape");
                char e = s_[pos_++];
                switch (e) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u':
                        if (pos_ + 4 > s_.size()) throw std::runtime_error("Invalid \\u escape");
                        pos_ += 4;
                        out.push_back('?');
                        break;
                    default:
                        out.push_back(e);
                        break;
                }
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated JSON string");
    }

    JsonVal parse_obj() {
        ++pos_;  // '{'
        JsonVal v;
        v.type = JsonVal::OBJ;
        if (peek() == '}') {
            ++pos_;
            return v;
        }
        while (true) {
            std::string key = parse_str();
            if (peek() != ':') throw std::runtime_error("Expected ':' in JSON object");
            ++pos_;
            v.obj[key] = parse_val();
            char c = peek();
            if (c == '}') {
                ++pos_;
                break;
            }
            if (c != ',') throw std::runtime_error("Expected ',' or '}' in JSON object");
            ++pos_;
        }
        return v;
    }

    JsonVal parse_arr() {
        ++pos_;  // '['
        JsonVal v;
        v.type = JsonVal::ARR;
        if (peek() == ']') {
            ++pos_;
            return v;
        }
        while (true) {
            v.arr.push_back(parse_val());
            char c = peek();
            if (c == ']') {
                ++pos_;
                break;
            }
            if (c != ',') throw std::runtime_error("Expected ',' or ']' in JSON array");
            ++pos_;
        }
        return v;
    }

    JsonVal parse_bool() {
        if (s_.compare(pos_, 4, "true") == 0) {
            pos_ += 4;
            JsonVal v;
            v.type = JsonVal::BOOL;
            v.b_val = true;
            return v;
        }
        if (s_.compare(pos_, 5, "false") == 0) {
            pos_ += 5;
            JsonVal v;
            v.type = JsonVal::BOOL;
            v.b_val = false;
            return v;
        }
        throw std::runtime_error("Invalid boolean literal");
    }

    JsonVal parse_null() {
        if (s_.compare(pos_, 4, "null") == 0) {
            pos_ += 4;
            JsonVal v;
            v.type = JsonVal::NUL;
            return v;
        }
        throw std::runtime_error("Invalid null literal");
    }

    JsonVal parse_num() {
        skip_ws();
        size_t start = pos_;
        if (s_[pos_] == '-') ++pos_;
        while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        bool is_float = false;
        if (pos_ < s_.size() && s_[pos_] == '.') {
            is_float = true;
            ++pos_;
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        }
        if (pos_ < s_.size() && (s_[pos_] == 'e' || s_[pos_] == 'E')) {
            is_float = true;
            ++pos_;
            if (pos_ < s_.size() && (s_[pos_] == '+' || s_[pos_] == '-')) ++pos_;
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        }
        std::string tok = s_.substr(start, pos_ - start);
        JsonVal v;
        v.type = JsonVal::INT;
        v.i_val = is_float ? static_cast<long long>(std::stod(tok)) : std::stoll(tok);
        return v;
    }
};

// ---------------------------------------------------------------------------
// Latin square verification & pair distinctness
// ---------------------------------------------------------------------------
using Grid = std::vector<std::vector<int>>;

Grid extract_square(const JsonVal& sq_val, int n, const std::string& label) {
    if (sq_val.type != JsonVal::ARR || static_cast<int>(sq_val.arr.size()) != n) {
        throw std::runtime_error(label + ": invalid row count");
    }
    Grid g(n, std::vector<int>(n, 0));
    for (int r = 0; r < n; ++r) {
        const JsonVal& row = sq_val.arr[r];
        if (row.type != JsonVal::ARR || static_cast<int>(row.arr.size()) != n) {
            throw std::runtime_error(label + ": invalid col count");
        }
        for (int c = 0; c < n; ++c) {
            if (row.arr[c].type != JsonVal::INT) {
                throw std::runtime_error(label + ": non-integer entry");
            }
            int val = static_cast<int>(row.arr[c].i_val);
            if (val < 0 || val >= n) {
                throw std::runtime_error(label + ": entry out of range");
            }
            g[r][c] = val;
        }
    }
    return g;
}

bool is_latin_square(const Grid& L, int n) {
    if (static_cast<int>(L.size()) != n) return false;
    const uint32_t full_mask = (1u << n) - 1u;
    for (int r = 0; r < n; ++r) {
        if (static_cast<int>(L[r].size()) != n) return false;
        uint32_t rmask = 0;
        for (int c = 0; c < n; ++c) {
            int v = L[r][c];
            if (v < 0 || v >= n) return false;
            rmask |= (1u << v);
        }
        if (rmask != full_mask) return false;
    }
    for (int c = 0; c < n; ++c) {
        uint32_t cmask = 0;
        for (int r = 0; r < n; ++r) {
            cmask |= (1u << L[r][c]);
        }
        if (cmask != full_mask) return false;
    }
    return true;
}

int pair_distinct(const Grid& X, const Grid& Y, int n) {
    __uint128_t seen = 0;
    for (int r = 0; r < n; ++r) {
        for (int c = 0; c < n; ++c) {
            int idx = X[r][c] * n + Y[r][c];
            seen |= (static_cast<__uint128_t>(1) << idx);
        }
    }
    uint64_t lo = static_cast<uint64_t>(seen);
    uint64_t hi = static_cast<uint64_t>(seen >> 64);
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
}

// ---------------------------------------------------------------------------
// Exact 3-way bitmask MRV DFS for enumerating all transversals T(A)
// ---------------------------------------------------------------------------
struct TvEntry {
    int w = 0;
    std::array<int, 10> tv{};
};

class TransversalEnumerator {
public:
    TransversalEnumerator(const Grid& A, const Grid& B, int n) : A_(A), B_(B), n_(n) {
        cur_tv_.fill(-1);
        for (int r = 0; r < n_; ++r) {
            for (int c = 0; c < n_; ++c) {
                sym_cells_[A_[r][c]][sym_deg_[A_[r][c]]++] = {r, c};
            }
        }
    }

    std::vector<TvEntry> enumerate_all() {
        all_.clear();
        const uint32_t full = (1u << n_) - 1u;
        dfs_tv(0, full, full, full);
        return all_;
    }

private:
    const Grid& A_;
    const Grid& B_;
    int n_;
    std::array<int, 10> cur_tv_{};
    std::array<std::array<std::pair<int, int>, 10>, 10> sym_cells_{};
    std::array<int, 10> sym_deg_{};
    std::vector<TvEntry> all_;

    void dfs_tv(int placed, uint32_t rem_r, uint32_t rem_c, uint32_t rem_s) {
        if (placed == n_) {
            TvEntry e;
            uint32_t b_mask = 0;
            for (int r = 0; r < n_; ++r) {
                e.tv[r] = cur_tv_[r];
                b_mask |= (1u << B_[r][cur_tv_[r]]);
            }
            for (int r = n_; r < 10; ++r) {
                e.tv[r] = 0;
            }
            e.w = __builtin_popcount(b_mask);
            all_.push_back(e);
            return;
        }

        // 3-way MRV across uncovered rows, uncovered cols, and uncovered A-symbols
        int best_kind = -1;  // 0 = row, 1 = col, 2 = A-sym
        int best_idx = -1;
        int best_cnt = 100;

        // Check uncovered rows
        for (uint32_t m = rem_r; m != 0; m &= (m - 1)) {
            int r = __builtin_ctz(m);
            int cnt = 0;
            for (uint32_t cm = rem_c; cm != 0; cm &= (cm - 1)) {
                int c = __builtin_ctz(cm);
                if ((rem_s >> A_[r][c]) & 1u) {
                    ++cnt;
                }
            }
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_kind = 0;
                best_idx = r;
                if (best_cnt == 1) break;
            }
        }

        // Check uncovered cols
        if (best_cnt > 1) {
            for (uint32_t cm = rem_c; cm != 0; cm &= (cm - 1)) {
                int c = __builtin_ctz(cm);
                int cnt = 0;
                for (uint32_t rm = rem_r; rm != 0; rm &= (rm - 1)) {
                    int r = __builtin_ctz(rm);
                    if ((rem_s >> A_[r][c]) & 1u) {
                        ++cnt;
                    }
                }
                if (cnt == 0) return;
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_kind = 1;
                    best_idx = c;
                    if (best_cnt == 1) break;
                }
            }
        }

        // Check uncovered A-symbols
        if (best_cnt > 1) {
            for (uint32_t sm = rem_s; sm != 0; sm &= (sm - 1)) {
                int s = __builtin_ctz(sm);
                int cnt = 0;
                for (int k = 0; k < n_; ++k) {
                    int r = sym_cells_[s][k].first;
                    int c = sym_cells_[s][k].second;
                    if (((rem_r >> r) & 1u) && ((rem_c >> c) & 1u)) {
                        ++cnt;
                    }
                }
                if (cnt == 0) return;
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_kind = 2;
                    best_idx = s;
                    if (best_cnt == 1) break;
                }
            }
        }

        if (best_kind == 0) {
            int r = best_idx;
            for (uint32_t cm = rem_c; cm != 0; cm &= (cm - 1)) {
                int c = __builtin_ctz(cm);
                int s = A_[r][c];
                if ((rem_s >> s) & 1u) {
                    cur_tv_[r] = c;
                    dfs_tv(placed + 1, rem_r ^ (1u << r), rem_c ^ (1u << c), rem_s ^ (1u << s));
                }
            }
        } else if (best_kind == 1) {
            int c = best_idx;
            for (uint32_t rm = rem_r; rm != 0; rm &= (rm - 1)) {
                int r = __builtin_ctz(rm);
                int s = A_[r][c];
                if ((rem_s >> s) & 1u) {
                    cur_tv_[r] = c;
                    dfs_tv(placed + 1, rem_r ^ (1u << r), rem_c ^ (1u << c), rem_s ^ (1u << s));
                }
            }
        } else {
            int s = best_idx;
            for (int k = 0; k < n_; ++k) {
                int r = sym_cells_[s][k].first;
                int c = sym_cells_[s][k].second;
                if (((rem_r >> r) & 1u) && ((rem_c >> c) & 1u)) {
                    cur_tv_[r] = c;
                    dfs_tv(placed + 1, rem_r ^ (1u << r), rem_c ^ (1u << c), rem_s ^ (1u << s));
                }
            }
        }
    }
};

// ---------------------------------------------------------------------------
// Exact 3*n-Partition Bitset MRV Branch-and-Bound Solver (Zero Heap Alloc in DFS)
// ---------------------------------------------------------------------------
class ExactMateBnB {
public:
    ExactMateBnB(int n, const Grid& A, const std::vector<TvEntry>& filtered, int init_lb, double time_limit_sec)
        : n_(n),
          nn_(n * n),
          M_(static_cast<int>(filtered.size())),
          W_((M_ + 63) / 64),
          init_lb_(init_lb),
          time_limit_sec_(time_limit_sec),
          tvs_(filtered) {
        A_flat_.resize(nn_, 0);
        for (int r = 0; r < n_; ++r) {
            for (int c = 0; c < n_; ++c) {
                A_flat_[r * n_ + c] = A[r][c];
            }
        }

        tv_w_.resize(M_, 0);
        tv_occ_.resize(M_, 0);
        for (int i = 0; i < M_; ++i) {
            tv_w_[i] = tvs_[i].w;
            __uint128_t occ = 0;
            for (int r = 0; r < n_; ++r) {
                int p = r * n_ + tvs_[i].tv[r];
                occ |= (static_cast<__uint128_t>(1) << p);
            }
            tv_occ_[i] = occ;
        }

        cell_mask_.assign(static_cast<size_t>(nn_) * static_cast<size_t>(W_), 0ULL);
        cell_w0_.assign(nn_, W_);
        cell_w1_.assign(nn_, -1);
        for (int p = 0; p < nn_; ++p) {
            const __uint128_t pbit = (static_cast<__uint128_t>(1) << p);
            for (int i = 0; i < M_; ++i) {
                if (tv_occ_[i] & pbit) {
                    int wd = i >> 6;
                    cell_mask_[static_cast<size_t>(p) * W_ + wd] |= (1ULL << (i & 63));
                    if (wd < cell_w0_[p]) cell_w0_[p] = wd;
                    if (wd > cell_w1_[p]) cell_w1_[p] = wd;
                }
            }
        }

        // Precompute non-conflict masks: compat_mask_[i * W_ + wd] has bit j set iff j != i and disjoint(i, j)
        compat_mask_.assign(static_cast<size_t>(M_) * static_cast<size_t>(W_), 0ULL);
        for (int i = 0; i < M_; ++i) {
            const __uint128_t occ_i = tv_occ_[i];
            uint64_t* row_ptr = &compat_mask_[static_cast<size_t>(i) * W_];
            for (int j = 0; j < M_; ++j) {
                if ((occ_i & tv_occ_[j]) == 0) {
                    row_ptr[j >> 6] |= (1ULL << (j & 63));
                }
            }
        }

        // Flat pre-allocated availability stack across depths 0..n_
        avail_buf_.assign(static_cast<size_t>(n_ + 1) * static_cast<size_t>(W_), 0ULL);
        cur_sel_.fill(-1);
        best_sel_.fill(-1);
    }

    void solve(int min_w) {
        t_start_ = Clock::now();
        nodes_ = 0;
        timed_out_ = false;
        has_witness_ = false;
        best_d_ = -1;
        prune_lb_ = (init_lb_ > 0) ? init_lb_ : -1;

        if (M_ < n_) {
            return;
        }

        // If init_lb_ > 0 and min_w < 7, run a fast seed pass on the w >= 7 prefix of tvs_
        // with threshold (init_lb_ - 1) so that any w >= 7 witness achieving >= init_lb_
        // populates best_sel_ and has_witness_ = true before pruning <= init_lb_ on full T(A).
        if (init_lb_ > 0 && min_w < 7) {
            int m7 = 0;
            while (m7 < M_ && tv_w_[m7] >= 7) {
                ++m7;
            }
            if (m7 >= n_) {
                uint64_t* root_av = &avail_buf_[0];
                std::fill(root_av, root_av + W_, 0ULL);
                for (int i = 0; i < m7; ++i) {
                    root_av[i >> 6] |= (1ULL << (i & 63));
                }
                prune_lb_ = init_lb_ - 1;
                dfs(0, 0, static_cast<__uint128_t>(0));
                if (timed_out_) {
                    return;
                }
            }
        }

        // Main exact search over all M_ filtered transversals
        prune_lb_ = std::max(best_d_, (init_lb_ > 0) ? init_lb_ : -1);
        uint64_t* root_av = &avail_buf_[0];
        std::fill(root_av, root_av + W_, 0ULL);
        for (int i = 0; i < M_; ++i) {
            root_av[i >> 6] |= (1ULL << (i & 63));
        }
        dfs(0, 0, static_cast<__uint128_t>(0));
    }

    uint64_t nodes() const { return nodes_; }
    bool timed_out() const { return timed_out_; }
    bool has_witness() const { return has_witness_; }
    int best_d() const { return best_d_; }
    const std::array<int, 10>& best_sel() const { return best_sel_; }
    double elapsed_sec() const {
        return std::chrono::duration<double>(Clock::now() - t_start_).count();
    }

private:
    int n_;
    int nn_;
    int M_;
    int W_;
    int init_lb_;
    double time_limit_sec_;
    const std::vector<TvEntry>& tvs_;
    std::vector<int> A_flat_;
    std::vector<int> tv_w_;
    std::vector<__uint128_t> tv_occ_;
    std::vector<uint64_t> cell_mask_;
    std::vector<int> cell_w0_;
    std::vector<int> cell_w1_;
    std::vector<uint64_t> compat_mask_;
    std::vector<uint64_t> avail_buf_;

    Clock::time_point t_start_;
    uint64_t nodes_ = 0;
    bool timed_out_ = false;
    bool has_witness_ = false;
    int best_d_ = -1;
    int prune_lb_ = -1;
    std::array<int, 10> cur_sel_{};
    std::array<int, 10> best_sel_{};

    void dfs(int depth, int cur_sum, __uint128_t occ) {
        if (timed_out_) return;
        ++nodes_;
        if ((nodes_ & 4095ULL) == 0ULL) {
            double el = std::chrono::duration<double>(Clock::now() - t_start_).count();
            if (el >= time_limit_sec_) {
                timed_out_ = true;
                return;
            }
        }

        if (depth == n_) {
            if (cur_sum > prune_lb_) {
                best_d_ = cur_sum;
                prune_lb_ = cur_sum;
                best_sel_ = cur_sel_;
                has_witness_ = true;
            }
            return;
        }

        const uint64_t* cur_av = &avail_buf_[static_cast<size_t>(depth) * W_];
        uint64_t* nxt_av = &avail_buf_[static_cast<size_t>(depth + 1) * W_];

        int ub_col[10] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        int ub_sym[10] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0};

        int best_cell = -1;
        int best_cnt = M_ + 1;
        int best_mw = 100;

        for (int r = 0; r < n_; ++r) {
            int ub_r = 0;
            const int row_base = r * n_;
            for (int c = 0; c < n_; ++c) {
                const int p = row_base + c;
                if ((occ >> p) & 1) continue;

                const int w0 = cell_w0_[p];
                const int w1 = cell_w1_[p];
                if (w0 > w1) return;  // zero transversals ever cover p

                const uint64_t* cm = &cell_mask_[static_cast<size_t>(p) * W_];
                int cnt = 0;
                int first_idx = -1;
                for (int wd = w0; wd <= w1; ++wd) {
                    uint64_t v = cur_av[wd] & cm[wd];
                    if (v != 0ULL) {
                        if (first_idx < 0) {
                            first_idx = (wd << 6) + __builtin_ctzll(v);
                        }
                        cnt += __builtin_popcountll(v);
                    }
                }
                if (cnt == 0) return;

                const int mw = tv_w_[first_idx];
                ub_r += mw;
                ub_col[c] += mw;
                ub_sym[A_flat_[p]] += mw;

                if (cnt < best_cnt || (cnt == best_cnt && mw < best_mw)) {
                    best_cnt = cnt;
                    best_mw = mw;
                    best_cell = p;
                }
            }
            if (prune_lb_ >= 0 && cur_sum + ub_r <= prune_lb_) {
                return;
            }
        }

        if (prune_lb_ >= 0) {
            for (int c = 0; c < n_; ++c) {
                if (cur_sum + ub_col[c] <= prune_lb_) return;
            }
            for (int s = 0; s < n_; ++s) {
                if (cur_sum + ub_sym[s] <= prune_lb_) return;
            }
        }

        if (best_cell < 0) return;

        // Branch on cur_av & cell_mask[best_cell] in ascending index order (descending weight)
        const int bw0 = cell_w0_[best_cell];
        const int bw1 = cell_w1_[best_cell];
        const uint64_t* bcm = &cell_mask_[static_cast<size_t>(best_cell) * W_];
        const int rem_after = n_ - depth - 1;

        for (int wd = bw0; wd <= bw1; ++wd) {
            uint64_t mask = cur_av[wd] & bcm[wd];
            while (mask != 0ULL) {
                const int bit = __builtin_ctzll(mask);
                mask &= (mask - 1ULL);
                const int idx = (wd << 6) + bit;
                const int w_i = tv_w_[idx];

                // Quick optimistic check using w_i as upper bound on any subsequent descending-weight picks?
                // Careful: cur_av still includes indices < idx that didn't cover best_cell!
                // However, max possible weight of any transversal is n_, so cur_sum + w_i + rem_after * n_ <= prune_lb_ is always valid:
                if (prune_lb_ >= 0 && cur_sum + w_i + rem_after * n_ <= prune_lb_) {
                    // Since subsequent idx in best_cell have w <= w_i, we can return immediately!
                    return;
                }

                cur_sel_[depth] = idx;
                if (rem_after > 0) {
                    const uint64_t* comp = &compat_mask_[static_cast<size_t>(idx) * W_];
                    for (int k = 0; k < W_; ++k) {
                        nxt_av[k] = cur_av[k] & comp[k];
                    }
                }
                dfs(depth + 1, cur_sum + w_i, occ | tv_occ_[idx]);
                if (timed_out_) return;
            }
        }
    }
};

void write_grid_json(std::ostream& os, const Grid& G, int indent_spaces) {
    std::string ind(indent_spaces, ' ');
    std::string ind2(indent_spaces + 2, ' ');
    os << "[\n";
    for (size_t r = 0; r < G.size(); ++r) {
        os << ind2 << "[";
        for (size_t c = 0; c < G[r].size(); ++c) {
            if (c > 0) os << ", ";
            os << G[r][c];
        }
        os << "]" << (r + 1 < G.size() ? "," : "") << "\n";
    }
    os << ind << "]";
}

}  // namespace

int main(int argc, char** argv) {
    std::string input_path;
    std::string out_json_path;
    std::string out_witness_path;
    bool do_swap = false;
    int min_w = -1;
    int init_lb = 0;
    double time_limit_sec = 30.0;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--input" && i + 1 < argc) {
            input_path = argv[++i];
        } else if (arg == "--swap") {
            do_swap = true;
        } else if (arg == "--min-w" && i + 1 < argc) {
            min_w = std::stoi(argv[++i]);
        } else if (arg == "--init-lb" && i + 1 < argc) {
            init_lb = std::stoi(argv[++i]);
        } else if (arg == "--time-limit" && i + 1 < argc) {
            time_limit_sec = std::stod(argv[++i]);
        } else if (arg == "--out-json" && i + 1 < argc) {
            out_json_path = argv[++i];
        } else if (arg == "--out-witness" && i + 1 < argc) {
            out_witness_path = argv[++i];
        } else {
            std::cerr << "Unknown or incomplete CLI option: " << arg << "\n";
            return 2;
        }
    }

    if (input_path.empty() || min_w < 1) {
        std::cerr << "Usage: exact_mate_bnb --input <mols.json> [--swap] --min-w <W> "
                     "[--init-lb <LB>] [--time-limit <SEC>] [--out-json <path>] [--out-witness <path>]\n";
        return 2;
    }

    try {
        std::ifstream ifs(input_path);
        if (!ifs) {
            throw std::runtime_error("Cannot open input JSON: " + input_path);
        }
        std::ostringstream ss;
        ss << ifs.rdbuf();
        JsonVal root = JsonParser(ss.str()).parse();
        if (root.type != JsonVal::OBJ) {
            throw std::runtime_error("Root JSON must be an object");
        }
        auto it_n = root.obj.find("n");
        auto it_sq = root.obj.find("squares");
        if (it_n == root.obj.end() || it_n->second.type != JsonVal::INT) {
            throw std::runtime_error("Missing integer 'n' in input JSON");
        }
        int n = static_cast<int>(it_n->second.i_val);
        if (n < 1 || n > 10 || n * n > 100) {
            throw std::runtime_error("Supported range is 1 <= n <= 10 (n*n <= 100)");
        }
        if (min_w > n) {
            throw std::runtime_error("--min-w cannot exceed n");
        }
        if (it_sq == root.obj.end() || it_sq->second.type != JsonVal::ARR || it_sq->second.arr.size() < 2) {
            throw std::runtime_error("Input JSON 'squares' must have at least 2 squares");
        }

        Grid A = extract_square(it_sq->second.arr[0], n, "squares[0]");
        Grid B = extract_square(it_sq->second.arr[1], n, "squares[1]");
        if (!is_latin_square(A, n) || !is_latin_square(B, n)) {
            throw std::runtime_error("Input squares[0] or squares[1] is not a valid Latin square");
        }
        if (pair_distinct(A, B, n) != n * n) {
            throw std::runtime_error("Input (A, B) is not a 2-MOLS(n)");
        }
        if (do_swap) {
            std::swap(A, B);
        }

        const auto t_total_start = Clock::now();

        // 1. Enumerate all transversals T(A) via exact 3-way bitmask MRV DFS
        TransversalEnumerator enumerator(A, B, n);
        std::vector<TvEntry> all_tvs = enumerator.enumerate_all();
        const int n_tvs_total = static_cast<int>(all_tvs.size());

        std::vector<int> w_hist(n + 1, 0);
        std::vector<TvEntry> filtered;
        filtered.reserve(all_tvs.size());
        for (const auto& e : all_tvs) {
            if (e.w >= 1 && e.w <= n) {
                ++w_hist[e.w];
            }
            if (e.w >= min_w) {
                filtered.push_back(e);
            }
        }

        // Deterministic descending weight order, tie-break lexicographically on tv
        std::sort(filtered.begin(), filtered.end(), [](const TvEntry& a, const TvEntry& b) {
            if (a.w != b.w) return a.w > b.w;
            return a.tv < b.tv;
        });
        const int n_tvs_filtered = static_cast<int>(filtered.size());

        // 2. Run exact 3*n-partition bitset MRV B&B
        ExactMateBnB solver(n, A, filtered, init_lb, time_limit_sec);
        solver.solve(min_w);

        const double elapsed_sec = std::chrono::duration<double>(Clock::now() - t_total_start).count();
        const bool timed_out = solver.timed_out();
        const bool has_witness = solver.has_witness();
        const int best_d = solver.best_d();

        // 3. Reconstruct C and strictly verify Latin + orthogonality + exact d_BC
        Grid C(n, std::vector<int>(n, -1));
        if (has_witness) {
            std::vector<std::array<int, 10>> chosen;
            chosen.reserve(n);
            for (int k = 0; k < n; ++k) {
                int idx = solver.best_sel()[k];
                if (idx < 0 || idx >= n_tvs_filtered) {
                    throw std::runtime_error("Internal error: best_sel index out of range");
                }
                chosen.push_back(filtered[idx].tv);
            }
            // Canonical symbol assignment sorted by row-0 column (lexicographically)
            std::sort(chosen.begin(), chosen.end());
            int covered = 0;
            for (int sym = 0; sym < n; ++sym) {
                for (int r = 0; r < n; ++r) {
                    int c = chosen[sym][r];
                    if (C[r][c] != -1) {
                        throw std::runtime_error("Internal error: overlapping transversals in best_sel");
                    }
                    C[r][c] = sym;
                    ++covered;
                }
            }
            if (covered != n * n || !is_latin_square(C, n)) {
                throw std::runtime_error("Internal error: reconstructed C is not a valid Latin square");
            }
            if (pair_distinct(A, C, n) != n * n) {
                throw std::runtime_error("Internal error: pair_distinct(A, C) != n*n");
            }
            if (pair_distinct(B, C, n) != best_d) {
                throw std::runtime_error("Internal error: pair_distinct(B, C) != best_d");
            }
        }

        // 4. Strict 3-way status determination
        std::string status;
        if (timed_out) {
            status = "TIMEOUT_OPEN";
        } else if (has_witness) {
            status = "PROVEN_OPTIMAL";
        } else {
            status = "UNSAT_UNDER_WMIN";
        }

        // 5. Write witness JSON if requested and witness found
        if (!out_witness_path.empty() && has_witness) {
            std::ofstream wofs(out_witness_path);
            if (!wofs) {
                throw std::runtime_error("Cannot open --out-witness path: " + out_witness_path);
            }
            const bool full_mols = (best_d == n * n);
            wofs << "{\n";
            wofs << "  \"kind\": \"" << (full_mols ? "mols" : "aot") << "\",\n";
            wofs << "  \"n\": " << n << ",\n";
            wofs << "  \"k\": 3,\n";
            wofs << "  \"swap\": " << (do_swap ? "true" : "false") << ",\n";
            wofs << "  \"min_w\": " << min_w << ",\n";
            wofs << "  \"d_bc\": " << best_d << ",\n";
            wofs << "  \"status\": \"" << status << "\",\n";
            wofs << "  \"claimed_distinct_pairs\": [" << (n * n) << ", " << (n * n) << ", " << best_d << "],\n";
            wofs << "  \"squares\": [\n    ";
            write_grid_json(wofs, A, 4);
            wofs << ",\n    ";
            write_grid_json(wofs, B, 4);
            wofs << ",\n    ";
            write_grid_json(wofs, C, 4);
            wofs << "\n  ]\n";
            wofs << "}\n";
        }

        // 6. Format JSON summary
        std::ostringstream jss;
        jss << std::fixed << std::setprecision(6);
        jss << "{\n";
        jss << "  \"status\": \"" << status << "\",\n";
        jss << "  \"n\": " << n << ",\n";
        jss << "  \"swap\": " << (do_swap ? "true" : "false") << ",\n";
        jss << "  \"min_w\": " << min_w << ",\n";
        jss << "  \"init_lb\": " << init_lb << ",\n";
        jss << "  \"n_tvs_total\": " << n_tvs_total << ",\n";
        jss << "  \"n_tvs_filtered\": " << n_tvs_filtered << ",\n";
        jss << "  \"w_hist\": {";
        for (int w = 1; w <= n; ++w) {
            if (w > 1) jss << ", ";
            jss << "\"" << w << "\": " << w_hist[w];
        }
        jss << "},\n";
        jss << "  \"nodes\": " << solver.nodes() << ",\n";
        jss << "  \"elapsed_sec\": " << elapsed_sec << ",\n";
        jss << "  \"timed_out\": " << (timed_out ? "true" : "false") << ",\n";
        if (has_witness) {
            jss << "  \"best_d_found\": " << best_d << ",\n";
        } else if (init_lb > 0) {
            jss << "  \"best_d_found\": " << init_lb << ",\n";
        } else {
            jss << "  \"best_d_found\": null,\n";
        }
        if (status == "PROVEN_OPTIMAL") {
            jss << "  \"d_bc_opt\": " << best_d << "\n";
        } else {
            jss << "  \"d_bc_opt\": null\n";
        }
        jss << "}\n";

        const std::string json_out = jss.str();
        if (!out_json_path.empty()) {
            std::ofstream jofs(out_json_path);
            if (!jofs) {
                throw std::runtime_error("Cannot open --out-json path: " + out_json_path);
            }
            jofs << json_out;
        }
        std::cout << json_out;
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
}
