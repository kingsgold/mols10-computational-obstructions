// Fast backward-RUP deletion-free DRAT proof trimmer (fast_drat_trim.cpp)
// Standard C++17 with zero external dependencies.

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <unordered_map>
#include <vector>

struct Clause {
    std::vector<int> lits;     // mutable for 2WL (lits[0], lits[1] are watches)
    std::vector<int> out_lits; // canonical original order for output
    bool is_learned = false;
    bool active = false;
    bool perm_dead = false;
    bool watched_init = false;
    bool marked = false;
};

struct Step {
    bool is_add;
    int cid;
};

struct VecHash {
    size_t operator()(const std::vector<int> &v) const noexcept {
        uint64_t h = 1469598103934665603ULL ^ (uint64_t)v.size();
        for (int x : v) {
            uint64_t ux = (uint32_t)x;
            h ^= ux + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

static inline int lit_idx(int lit) {
    return (lit > 0) ? (lit << 1) : ((-lit << 1) | 1);
}

static bool canon_clause(std::vector<int> &lits) {
    std::sort(lits.begin(), lits.end());
    lits.erase(std::unique(lits.begin(), lits.end()), lits.end());
    for (size_t i = 0; i + 1 < lits.size(); ++i) {
        if (lits[i] == -lits[i + 1]) return true; // tautology
    }
    return false;
}

struct Propagator2WL {
    std::vector<Clause> &clauses;
    int max_var = 0;
    std::vector<std::vector<int>> watches;
    std::vector<int> unit_cids;
    std::vector<int8_t> assign;
    std::vector<int> reason_cid;
    std::vector<int> trail;
    std::vector<int> seen_stamp;
    int stamp = 0;

    explicit Propagator2WL(std::vector<Clause> &cls, int mv) : clauses(cls), max_var(mv) {
        watches.resize((size_t)(max_var + 4) * 2);
        assign.assign((size_t)max_var + 4, 0);
        reason_cid.assign((size_t)max_var + 4, -2);
        trail.reserve((size_t)max_var + 4);
        seen_stamp.assign(cls.size() + 4, 0);
    }

    void activate_clause(int cid) {
        Clause &c = clauses[cid];
        c.active = true;
        if (c.watched_init) return;
        c.watched_init = true;
        if (c.lits.size() == 1) {
            unit_cids.push_back(cid);
        } else if (c.lits.size() >= 2) {
            watches[lit_idx(c.lits[0])].push_back(cid);
            watches[lit_idx(c.lits[1])].push_back(cid);
        }
    }

    inline int8_t lit_val(int lit) const {
        int8_t a = assign[std::abs(lit)];
        return (lit > 0) ? a : (int8_t)(-a);
    }

    bool check_rup_and_mark(int target_cid) {
        trail.clear();
        int conflict_cid = -1;
        int conflict_extra = -1;

        const auto &cl = clauses[target_cid].lits;
        for (int l : cl) {
            int lit = -l;
            int v = std::abs(lit);
            int8_t val = (lit > 0) ? 1 : -1;
            if (assign[v] == -val) {
                for (int t : trail) {
                    assign[std::abs(t)] = 0;
                    reason_cid[std::abs(t)] = -2;
                }
                return true;
            }
            if (assign[v] == 0) {
                assign[v] = val;
                reason_cid[v] = -1;
                trail.push_back(lit);
            }
        }

        // Seed active unit clauses
        for (size_t i = 0; i < unit_cids.size(); ++i) {
            int ucid = unit_cids[i];
            if (!clauses[ucid].active) continue;
            int u = clauses[ucid].lits[0];
            int v = std::abs(u);
            int8_t val = (u > 0) ? 1 : -1;
            if (assign[v] == -val) {
                conflict_cid = ucid;
                if (reason_cid[v] >= 0) conflict_extra = reason_cid[v];
                break;
            }
            if (assign[v] == 0) {
                assign[v] = val;
                reason_cid[v] = ucid;
                trail.push_back(u);
            }
        }

        size_t qhead = 0;
        while (conflict_cid == -1 && qhead < trail.size()) {
            int true_lit = trail[qhead++];
            int false_lit = -true_lit;
            int widx = lit_idx(false_lit);
            auto &wlist = watches[widx];
            size_t j = 0;
            size_t i = 0;
            const size_t n = wlist.size();
            while (i < n) {
                int cid = wlist[i++];
                Clause &c = clauses[cid];
                if (c.perm_dead) continue;
                if (!c.active) {
                    wlist[j++] = cid;
                    continue;
                }
                if (c.lits[0] == false_lit) {
                    std::swap(c.lits[0], c.lits[1]);
                }
                int other = c.lits[0];
                if (lit_val(other) == 1) {
                    wlist[j++] = cid;
                    continue;
                }
                bool found_new = false;
                const size_t clen = c.lits.size();
                for (size_t k = 2; k < clen; ++k) {
                    if (lit_val(c.lits[k]) != -1) {
                        std::swap(c.lits[1], c.lits[k]);
                        watches[lit_idx(c.lits[1])].push_back(cid);
                        found_new = true;
                        break;
                    }
                }
                if (found_new) continue;
                wlist[j++] = cid;
                int8_t ov = lit_val(other);
                if (ov == -1) {
                    conflict_cid = cid;
                    while (i < n) {
                        int rem = wlist[i++];
                        if (!clauses[rem].perm_dead) wlist[j++] = rem;
                    }
                    break;
                }
                if (ov == 0) {
                    int ov_var = std::abs(other);
                    assign[ov_var] = (other > 0) ? 1 : -1;
                    reason_cid[ov_var] = cid;
                    trail.push_back(other);
                }
            }
            wlist.resize(j);
        }

        if (conflict_cid != -1) {
            ++stamp;
            std::vector<int> stack;
            auto push_dep = [&](int cid) {
                if (cid >= 0 && seen_stamp[cid] != stamp) {
                    seen_stamp[cid] = stamp;
                    clauses[cid].marked = true;
                    stack.push_back(cid);
                }
            };
            push_dep(conflict_cid);
            if (conflict_extra >= 0) push_dep(conflict_extra);
            while (!stack.empty()) {
                int cur = stack.back();
                stack.pop_back();
                for (int lk : clauses[cur].lits) {
                    int rc = reason_cid[std::abs(lk)];
                    if (rc >= 0 && rc != cur) push_dep(rc);
                }
            }
        }

        for (int t : trail) {
            int tv = std::abs(t);
            assign[tv] = 0;
            reason_cid[tv] = -2;
        }
        return conflict_cid != -1;
    }
};

static bool parse_cnf(const char *path, std::vector<Clause> &clauses, int &max_var,
                      std::unordered_map<std::vector<int>, std::vector<int>, VecHash> &active_map) {
    FILE *f = std::fopen(path, "r");
    if (!f) return false;
    std::vector<char> buf(1 << 20);
    std::vector<int> cur;
    int c;
    while ((c = std::fgetc(f)) != EOF) {
        if (std::isspace(c)) continue;
        if (c == 'c' || c == 'p') {
            while ((c = std::fgetc(f)) != EOF && c != '\n') {}
            continue;
        }
        std::ungetc(c, f);
        int lit = 0;
        if (std::fscanf(f, "%d", &lit) != 1) {
            std::fclose(f);
            return false;
        }
        if (lit == 0) {
            if (!canon_clause(cur)) {
                int cid = (int)clauses.size();
                Clause cl;
                cl.lits = cur;
                cl.out_lits = cur;
                cl.is_learned = false;
                cl.active = true;
                for (int l : cur) max_var = std::max(max_var, std::abs(l));
                active_map[cl.lits].push_back(cid);
                clauses.push_back(std::move(cl));
            }
            cur.clear();
        } else {
            cur.push_back(lit);
        }
    }
    if (!cur.empty() && !canon_clause(cur)) {
        int cid = (int)clauses.size();
        Clause cl;
        cl.lits = cur;
        cl.out_lits = cur;
        cl.is_learned = false;
        cl.active = true;
        for (int l : cur) max_var = std::max(max_var, std::abs(l));
        active_map[cl.lits].push_back(cid);
        clauses.push_back(std::move(cl));
    }
    std::fclose(f);
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "Usage: " << argv[0] << " <cnf> <in.drat> <out.drat>\n";
        return 2;
    }

    std::vector<Clause> clauses;
    clauses.reserve(250000);
    int max_var = 0;
    std::unordered_map<std::vector<int>, std::vector<int>, VecHash> active_map;
    active_map.reserve(262144);

    if (!parse_cnf(argv[1], clauses, max_var, active_map)) {
        std::cerr << "Cannot parse CNF\n";
        return 2;
    }

    for (size_t i = 0; i < clauses.size(); ++i) {
        if (clauses[i].lits.empty()) {
            FILE *fout = std::fopen(argv[3], "w");
            if (!fout) return 2;
            std::fprintf(fout, "0\n");
            std::fclose(fout);
            std::cout << "TRIMMED empty_in_cnf=1 kept=1\n";
            return 0;
        }
    }

    FILE *pf = std::fopen(argv[2], "r");
    if (!pf) {
        std::cerr << "Cannot open DRAT\n";
        return 2;
    }

    std::vector<Step> steps;
    steps.reserve(300000);
    int empty_cid = -1;
    std::vector<char> linebuf(1 << 20);
    std::vector<int> lits;
    lits.reserve(256);

    while (std::fgets(linebuf.data(), (int)linebuf.size(), pf)) {
        const char *p = linebuf.data();
        while (*p && std::isspace((unsigned char)*p)) ++p;
        if (*p == '\0' || *p == 'c') continue;
        bool is_del = false;
        if (*p == 'd' && (p[1] == '\0' || std::isspace((unsigned char)p[1]))) {
            is_del = true;
            ++p;
        }
        lits.clear();
        bool saw_zero = false;
        while (*p) {
            while (*p && std::isspace((unsigned char)*p)) ++p;
            if (*p == '\0') break;
            char *endp = nullptr;
            long val = std::strtol(p, &endp, 10);
            if (endp == p) break;
            p = endp;
            if (val == 0) {
                saw_zero = true;
                break;
            }
            lits.push_back((int)val);
        }
        if (!saw_zero) continue;
        if (canon_clause(lits)) continue;

        if (is_del) {
            auto it = active_map.find(lits);
            if (it != active_map.end() && !it->second.empty()) {
                int del_cid = it->second.back();
                it->second.pop_back();
                if (it->second.empty()) active_map.erase(it);
                clauses[del_cid].active = false;
                steps.push_back({false, del_cid});
            }
            continue;
        }

        int cid = (int)clauses.size();
        Clause cl;
        cl.lits = lits;
        cl.out_lits = lits;
        cl.is_learned = true;
        cl.active = true;
        for (int l : lits) max_var = std::max(max_var, std::abs(l));
        if (!lits.empty()) {
            active_map[cl.lits].push_back(cid);
        }
        clauses.push_back(std::move(cl));
        steps.push_back({true, cid});
        if (lits.empty()) {
            empty_cid = cid;
            break;
        }
    }
    std::fclose(pf);
    active_map.clear();

    if (empty_cid == -1) {
        std::cerr << "NO_EMPTY_CLAUSE\n";
        return 4;
    }

    // Initialize 2WL for clauses active just before empty_cid
    Propagator2WL prop(clauses, max_var);
    for (int cid = 0; cid < empty_cid; ++cid) {
        if (clauses[cid].active) {
            prop.activate_clause(cid);
        }
    }
    clauses[empty_cid].active = false;
    clauses[empty_cid].perm_dead = true;
    clauses[empty_cid].marked = true;

    // Backward walk over steps from empty_cid down
    for (int sidx = (int)steps.size() - 1; sidx >= 0; --sidx) {
        const Step &st = steps[sidx];
        if (!st.is_add) {
            // Undo deletion: re-activate clause
            prop.activate_clause(st.cid);
        } else {
            int cid = st.cid;
            clauses[cid].active = false;
            clauses[cid].perm_dead = true;
            if (clauses[cid].marked) {
                if (!prop.check_rup_and_mark(cid)) {
                    std::cerr << "NON_RUP_STEP at cid=" << cid << "\n";
                    return 3;
                }
            }
        }
    }

    FILE *fout = std::fopen(argv[3], "w");
    if (!fout) return 2;
    int kept = 0;
    for (int cid = 0; cid <= empty_cid; ++cid) {
        if (clauses[cid].marked && clauses[cid].is_learned) {
            ++kept;
            for (int l : clauses[cid].out_lits) {
                std::fprintf(fout, "%d ", l);
            }
            std::fprintf(fout, "0\n");
        }
    }
    std::fclose(fout);
    std::cout << "TRIMMED empty_cid=" << empty_cid << " kept=" << kept << "\n";
    return 0;
}
