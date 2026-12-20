/* Independent deterministic DRAT (RUP + RAT) checker for DIMACS CNF + text DRAT proofs.
 * Pure C99/C11 with zero external dependencies.
 * Uses literal occurrence lists + counter-based unit propagation for O(propagations) speed.
 */
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int *lits;
    int len;
    int active;
} Clause;

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

typedef struct {
    Clause *items;
    int count;
    int cap;
    int max_var;
    IntVec *occ_pos; /* occ_pos[v] holds cids containing +v */
    IntVec *occ_neg; /* occ_neg[v] holds cids containing -v */
    int occ_cap;     /* variable index capacity */
    IntVec unit_cids;
} ClauseDB;

static void die(const char *msg) {
    fprintf(stderr, "DRAT CHECK ERROR: %s\n", msg);
    exit(1);
}

static void vec_push(IntVec *v, int val) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
        if (!v->data) die("OOM IntVec");
    }
    v->data[v->len++] = val;
}

static IntVec *occ_for_lit(ClauseDB *db, int lit) {
    int v = abs(lit);
    if (v >= db->occ_cap) {
        int old_cap = db->occ_cap;
        int new_cap = v + 256;
        db->occ_pos = (IntVec *)realloc(db->occ_pos, (size_t)new_cap * sizeof(IntVec));
        db->occ_neg = (IntVec *)realloc(db->occ_neg, (size_t)new_cap * sizeof(IntVec));
        if (!db->occ_pos || !db->occ_neg) die("OOM occ");
        for (int i = old_cap; i < new_cap; i++) {
            db->occ_pos[i].data = NULL;
            db->occ_pos[i].len = 0;
            db->occ_pos[i].cap = 0;
            db->occ_neg[i].data = NULL;
            db->occ_neg[i].len = 0;
            db->occ_neg[i].cap = 0;
        }
        db->occ_cap = new_cap;
    }
    return (lit > 0) ? &db->occ_pos[v] : &db->occ_neg[v];
}

static int cmp_int(const void *a, const void *b) {
    int va = *(const int *)a;
    int vb = *(const int *)b;
    if (va < vb) return -1;
    if (va > vb) return 1;
    return 0;
}

static void db_init(ClauseDB *db) {
    memset(db, 0, sizeof(*db));
}

static void canonicalize_clause(int *lits, int *len_io, int *taut_out) {
    int n = *len_io;
    *taut_out = 0;
    if (n == 0) return;
    qsort(lits, (size_t)n, sizeof(int), cmp_int);
    int w = 0;
    for (int i = 0; i < n; i++) {
        if (w == 0 || lits[i] != lits[w - 1]) {
            lits[w++] = lits[i];
        }
    }
    for (int i = 0; i < w; i++) {
        for (int j = i + 1; j < w; j++) {
            if (lits[i] == -lits[j]) {
                *taut_out = 1;
                break;
            }
        }
        if (*taut_out) break;
    }
    *len_io = w;
}

static void db_add_raw(ClauseDB *db, const int *lits, int len, int sort_canon) {
    int *copy = NULL;
    int actual_len = len;
    if (len > 0) {
        copy = (int *)malloc((size_t)len * sizeof(int));
        if (!copy) die("OOM malloc clause lits");
        memcpy(copy, lits, (size_t)len * sizeof(int));
        if (sort_canon) {
            int taut = 0;
            canonicalize_clause(copy, &actual_len, &taut);
            if (taut) {
                free(copy);
                return;
            }
        }
    }
    if (db->count == db->cap) {
        db->cap = db->cap ? db->cap * 2 : 1024;
        db->items = (Clause *)realloc(db->items, (size_t)db->cap * sizeof(Clause));
        if (!db->items) die("OOM realloc ClauseDB");
    }
    int cid = db->count++;
    db->items[cid].lits = copy;
    db->items[cid].len = actual_len;
    db->items[cid].active = 1;

    for (int i = 0; i < actual_len; i++) {
        int v = abs(copy[i]);
        if (v > db->max_var) db->max_var = v;
        vec_push(occ_for_lit(db, copy[i]), cid);
    }
    if (actual_len == 1) {
        vec_push(&db->unit_cids, cid);
    }
}

static int clauses_equal_sorted(const int *a, int la, const int *b, int lb) {
    if (la != lb) return 0;
    for (int i = 0; i < la; i++) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static void db_delete(ClauseDB *db, int *lits, int len) {
    int taut = 0;
    int actual_len = len;
    if (actual_len > 0) {
        canonicalize_clause(lits, &actual_len, &taut);
        if (taut) return;
    }
    if (actual_len == 0) {
        for (int i = db->count - 1; i >= 0; i--) {
            if (db->items[i].active && db->items[i].len == 0) {
                db->items[i].active = 0;
                return;
            }
        }
        return;
    }
    IntVec *occ = occ_for_lit(db, lits[0]);
    for (int idx = occ->len - 1; idx >= 0; idx--) {
        int cid = occ->data[idx];
        if (!db->items[cid].active) continue;
        if (clauses_equal_sorted(db->items[cid].lits, db->items[cid].len, lits, actual_len)) {
            db->items[cid].active = 0;
            return;
        }
    }
}

static void load_cnf(const char *path, ClauseDB *db) {
    FILE *f = fopen(path, "r");
    if (!f) die("Cannot open CNF file");
    int buf_cap = 256;
    int *buf = (int *)malloc((size_t)buf_cap * sizeof(int));
    if (!buf) die("OOM");
    int cur_len = 0;
    int c;
    while ((c = fgetc(f)) != EOF) {
        if (isspace(c)) continue;
        if (c == 'c' || c == 'p') {
            while ((c = fgetc(f)) != EOF && c != '\n') {}
            continue;
        }
        ungetc(c, f);
        int lit = 0;
        if (fscanf(f, "%d", &lit) != 1) die("Malformed integer in CNF");
        if (lit == 0) {
            db_add_raw(db, buf, cur_len, 1);
            cur_len = 0;
        } else {
            if (cur_len == buf_cap) {
                buf_cap *= 2;
                buf = (int *)realloc(buf, (size_t)buf_cap * sizeof(int));
                if (!buf) die("OOM");
            }
            buf[cur_len++] = lit;
        }
    }
    if (cur_len > 0) {
        db_add_raw(db, buf, cur_len, 1);
    }
    free(buf);
    fclose(f);
}

typedef struct {
    int8_t *assign;
    int assign_cap;
    int *false_cnt;
    int fc_cap;
    int *trail;
    int trail_cap;
    int *touched;
    int touched_len;
    int touched_cap;
} PropScratch;

static void ensure_scratch(PropScratch *sc, const ClauseDB *db) {
    int need_a = db->max_var + 64;
    if (need_a > sc->assign_cap) {
        sc->assign_cap = need_a * 2;
        sc->assign = (int8_t *)realloc(sc->assign, (size_t)sc->assign_cap);
        sc->trail_cap = sc->assign_cap;
        sc->trail = (int *)realloc(sc->trail, (size_t)sc->trail_cap * sizeof(int));
        if (!sc->assign || !sc->trail) die("OOM scratch assign");
        memset(sc->assign, 0, (size_t)sc->assign_cap);
    }
    if (db->count + 64 > sc->fc_cap) {
        int old = sc->fc_cap;
        sc->fc_cap = (db->count + 256) * 2;
        sc->false_cnt = (int *)realloc(sc->false_cnt, (size_t)sc->fc_cap * sizeof(int));
        sc->touched_cap = sc->fc_cap;
        sc->touched = (int *)realloc(sc->touched, (size_t)sc->touched_cap * sizeof(int));
        if (!sc->false_cnt || !sc->touched) die("OOM scratch fc");
        memset(sc->false_cnt + old, 0, (size_t)(sc->fc_cap - old) * sizeof(int));
    }
}

static int check_rup(const ClauseDB *db, const int *cl, int cl_len, PropScratch *sc) {
    ensure_scratch(sc, db);
    int trail_len = 0;
    sc->touched_len = 0;

    int conflict = 0;
    /* Assign negated literals of C */
    for (int i = 0; i < cl_len; i++) {
        int lit = -cl[i];
        int v = abs(lit);
        int8_t val = (lit > 0) ? 1 : -1;
        if (sc->assign[v] == -val) {
            conflict = 1;
            break;
        }
        if (sc->assign[v] == 0) {
            sc->assign[v] = val;
            sc->trail[trail_len++] = lit;
        }
    }

    /* Seed active unit clauses */
    if (!conflict) {
        for (int i = 0; i < db->unit_cids.len; i++) {
            int cid = db->unit_cids.data[i];
            if (!db->items[cid].active) continue;
            int u = db->items[cid].lits[0];
            int v = abs(u);
            int8_t val = (u > 0) ? 1 : -1;
            if (sc->assign[v] == -val) {
                conflict = 1;
                break;
            }
            if (sc->assign[v] == 0) {
                sc->assign[v] = val;
                sc->trail[trail_len++] = u;
            }
        }
    }

    int qhead = 0;
    while (!conflict && qhead < trail_len) {
        int true_lit = sc->trail[qhead++];
        int neg_lit = -true_lit;
        int v = abs(neg_lit);
        if (v >= db->occ_cap) continue;
        const IntVec *occ = (neg_lit > 0) ? &db->occ_pos[v] : &db->occ_neg[v];
        for (int i = 0; i < occ->len; i++) {
            int cid = occ->data[i];
            if (!db->items[cid].active) continue;
            if (sc->false_cnt[cid] == 0) {
                sc->touched[sc->touched_len++] = cid;
            }
            int fc = ++sc->false_cnt[cid];
            int clen = db->items[cid].len;
            if (fc == clen) {
                conflict = 1;
                break;
            }
            if (fc == clen - 1) {
                const int *lits = db->items[cid].lits;
                int unit_lit = 0;
                int sat = 0;
                for (int k = 0; k < clen; k++) {
                    int lk = lits[k];
                    int vk = abs(lk);
                    int8_t need = (lk > 0) ? 1 : -1;
                    if (sc->assign[vk] == need) {
                        sat = 1;
                        break;
                    }
                    if (sc->assign[vk] == 0) {
                        unit_lit = lk;
                        break;
                    }
                }
                if (!sat && unit_lit != 0) {
                    int uv = abs(unit_lit);
                    sc->assign[uv] = (unit_lit > 0) ? 1 : -1;
                    sc->trail[trail_len++] = unit_lit;
                }
            }
        }
    }

    /* Reset only modified entries */
    for (int i = 0; i < trail_len; i++) {
        sc->assign[abs(sc->trail[i])] = 0;
    }
    for (int i = 0; i < sc->touched_len; i++) {
        sc->false_cnt[sc->touched[i]] = 0;
    }
    return conflict;
}

static int check_rat(const ClauseDB *db, const int *orig_cl, int orig_len, PropScratch *sc) {
    if (orig_len == 0) return 0;
    int pivot = orig_cl[0];
    int neg_pivot = -pivot;
    int nv = abs(neg_pivot);
    if (nv >= db->occ_cap) return 1;
    const IntVec *occ = (neg_pivot > 0) ? &db->occ_pos[nv] : &db->occ_neg[nv];

    int buf_cap = orig_len + 64;
    int *buf = (int *)malloc((size_t)buf_cap * sizeof(int));
    if (!buf) die("OOM RAT");

    for (int idx = 0; idx < occ->len; idx++) {
        int cid = occ->data[idx];
        if (!db->items[cid].active) continue;
        const int *d = db->items[cid].lits;
        int dlen = db->items[cid].len;
        if (orig_len + dlen > buf_cap) {
            buf_cap = orig_len + dlen + 64;
            buf = (int *)realloc(buf, (size_t)buf_cap * sizeof(int));
            if (!buf) die("OOM RAT");
        }
        int rlen = 0;
        for (int k = 0; k < orig_len; k++) buf[rlen++] = orig_cl[k];
        for (int k = 0; k < dlen; k++) {
            if (d[k] != neg_pivot) buf[rlen++] = d[k];
        }
        int taut = 0;
        canonicalize_clause(buf, &rlen, &taut);
        if (taut) continue;
        if (!check_rup(db, buf, rlen, sc)) {
            free(buf);
            return 0;
        }
    }
    free(buf);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <formula.cnf> <proof.drat>\n", argv[0]);
        return 2;
    }
    ClauseDB db;
    db_init(&db);
    load_cnf(argv[1], &db);

    FILE *pf = fopen(argv[2], "r");
    if (!pf) die("Cannot open DRAT proof file");

    for (int i = 0; i < db.count; i++) {
        if (db.items[i].active && db.items[i].len == 0) {
            printf("VERIFIED UNSAT (empty clause in CNF)\n");
            fclose(pf);
            return 0;
        }
    }

    PropScratch sc;
    memset(&sc, 0, sizeof(sc));

    char line[65536];
    int step = 0;
    int verified_empty = 0;
    int buf_cap = 256;
    int *buf = (int *)malloc((size_t)buf_cap * sizeof(int));
    if (!buf) die("OOM");

    while (fgets(line, sizeof(line), pf)) {
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0' || *p == 'c') continue;
        int is_del = 0;
        if (*p == 'd' && (isspace((unsigned char)p[1]) || p[1] == '\0')) {
            is_del = 1;
            p++;
        }
        int len = 0;
        int saw_zero = 0;
        while (*p) {
            while (*p && isspace((unsigned char)*p)) p++;
            if (*p == '\0') break;
            char *endp = NULL;
            long val = strtol(p, &endp, 10);
            if (endp == p) die("Malformed token in DRAT line");
            p = endp;
            if (val == 0) {
                saw_zero = 1;
                break;
            }
            if (len == buf_cap) {
                buf_cap *= 2;
                buf = (int *)realloc(buf, (size_t)buf_cap * sizeof(int));
                if (!buf) die("OOM");
            }
            buf[len++] = (int)val;
            int av = abs((int)val);
            if (av > db.max_var) db.max_var = av;
        }
        if (!saw_zero && len == 0) continue;
        if (!saw_zero) die("DRAT clause line missing terminating 0");

        step++;
        if (is_del) {
            db_delete(&db, buf, len);
            continue;
        }

        int *canon = NULL;
        int clen = len;
        int taut = 0;
        if (len > 0) {
            canon = (int *)malloc((size_t)len * sizeof(int));
            if (!canon) die("OOM");
            memcpy(canon, buf, (size_t)len * sizeof(int));
            canonicalize_clause(canon, &clen, &taut);
        }

        int ok = 0;
        if (taut) {
            ok = 1;
        } else if (check_rup(&db, canon, clen, &sc)) {
            ok = 1;
        } else if (check_rat(&db, buf, len, &sc)) {
            ok = 1;
        }

        if (!ok) {
            fprintf(stderr, "DRAT CHECK FAILED at proof step %d (len=%d)\n", step, len);
            free(canon);
            free(buf);
            fclose(pf);
            return 1;
        }
        if (!taut) {
            db_add_raw(&db, canon, clen, 0);
        }
        free(canon);

        if (len == 0) {
            verified_empty = 1;
            break;
        }
    }

    free(buf);
    fclose(pf);

    if (!verified_empty) {
        fprintf(stderr, "DRAT CHECK FAILED: empty clause 0 never derived (steps=%d)\n", step);
        return 1;
    }
    printf("VERIFIED UNSAT (steps=%d)\n", step);
    return 0;
}
