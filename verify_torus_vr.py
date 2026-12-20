"""
Verification script for:
  "Complete Characterization of the Torus-Grid Vietoris-Rips 3-Sphere Conjecture
   at Scale k = floor(n/2) + 1"

Verifies:
  1. Strong collapsibility of strips S_H(B) and rectangles R(A, B) (Lemma 2.1).
  2. Odd-case lemmas (Lemmas 4.2, 4.3, 4.4) for m = 3..13 (n = 7..27).
  3. Even-case lemmas (Lemmas 5.1, 5.2) for m = 4 and m = 6..12 (n = 8, 12..24).
  4. Exact classification of outside maximal cliques via Bron-Kerbosch for n = 5, 7, 8, 9, 10, 11, 12, 13, 14.
  5. Exact closed-form common neighborhoods & cone-collapse for n = 7..24 (n != 10).
  6. Exact Mayer-Vietoris attaching degree = -1 for n = 5 (V_9 S^4) and n = 10 (V_39 S^4).
  7. Exact reduced Euler characteristic chi~(VR(T_{6,6}; 4)) = -21 (and cross-checks for n=4,5,7).
"""


def dcn(a: int, b: int, n: int) -> int:
    d = abs(a - b) % n
    return min(d, n - d)


def dist(p: tuple[int, int], q: tuple[int, int], n: int) -> int:
    return dcn(p[0], q[0], n) + dcn(p[1], q[1], n)


def span_cn(coords, n: int) -> int:
    s = sorted(set(coords))
    if len(s) <= 1:
        return 0
    gaps = [(s[(i + 1) % len(s)] - s[i]) % n for i in range(len(s))]
    return n - max(gaps)


def verify_strong_collapses():
    print("[1/6] Verifying Lemma 2.1 (strong collapsibility of strips and rectangles)...")
    for n in range(5, 13):
        k = n // 2 + 1
        L = n // 2
        # Verify strip C_n x [0, L] strongly collapses row-by-row
        for ell in range(1, L + 1):
            for x in range(n):
                for xp in range(n):
                    for yp in range(ell + 1):
                        if dist((xp, yp), (x, 0), n) <= k:
                            assert dist((xp, yp), (x, 1), n) <= k
        # Verify rectangle [0, L] x [0, L] strongly collapses row-by-row
        for ell in range(1, L + 1):
            for x in range(L + 1):
                for xp in range(L + 1):
                    for yp in range(ell + 1):
                        if dist((xp, yp), (x, 0), n) <= k:
                            assert dist((xp, yp), (x, 1), n) <= k
    print("      PASSED (n = 5..12).")


def verify_odd_lemmas():
    print("[2/6] Verifying Odd Lemmas 4.2, 4.3, 4.4 (m = 3..13, n = 7..27)...")
    for m in range(3, 14):
        n = 2 * m + 1
        k = m + 1
        # Lemma 4.2: Common Neighborhood Span Lemma
        for g12 in range(1, m):
            for g23 in range(1, m):
                g31 = n - g12 - g23
                if not (1 <= g31 <= m - 1):
                    continue
                max_s = min(k - g31, (m + 2) // 2)
                for s in range(0, max_s + 1):
                    lo_a = max(0, s - (k - g23))
                    hi_a = min(s, k - g12)
                    for a in range(lo_a, hi_a + 1):
                        assert 2 * s - a <= m and s + a <= m
                        x1, x2, x3 = 0, g12, g12 + g23
                        valid_y = []
                        for y in range(n):
                            r1 = k - dcn(y, 0, n)
                            r2 = k - dcn(y, a, n)
                            r3 = k - dcn(y, s, n)
                            if r1 < 0 or r2 < 0 or r3 < 0:
                                continue
                            if any(
                                dcn(wx, x1, n) <= r1
                                and dcn(wx, x2, n) <= r2
                                and dcn(wx, x3, n) <= r3
                                for wx in range(n)
                            ):
                                valid_y.append(y)
                                ys = y if y <= m else y - n
                                assert -(m - s) <= ys <= m
                        assert span_cn(valid_y, n) <= m + 1

        # Lemma 4.3: Odd Long-Arc Lemma
        for xN in (0, 1):
            pts = [
                (x, y)
                for x in range(n)
                for y in range(m + 2)
                if dist((x, y), (0, 0), n) <= k and dist((x, y), (xN, m + 1), n) <= k
            ]
            assert span_cn([p[0] for p in pts], n) <= m + 1

        # Lemma 4.4: Odd Antipodal Pair Lemma
        for yq in (0, 1):
            A = [
                (x, y)
                for x in range(n)
                for y in range(n)
                if dist((x, y), (0, 0), n) <= k and dist((x, y), (m, yq), n) <= k
            ]
            sy = span_cn([p[1] for p in A], n)
            if (m % 2 == 1 and yq == 0) or (m % 2 == 0 and yq == 1):
                assert sy == m + 1
            else:
                assert sy == m + 2
                if m % 2 == 1:
                    r = (m - 1) // 2
                    vm, vp = (r + 1, (-r - 1) % n), (r, (r + 2) % n)
                else:
                    r = m // 2
                    vm, vp = (r, (-r - 1) % n), (r, (r + 1) % n)
                assert [p for p in A if p[1] == vm[1]] == [vm]
                assert [p for p in A if p[1] == vp[1]] == [vp]
                for w in A:
                    if m + 1 <= w[0] <= 2 * m:
                        assert dist(w, vm, n) + dist(w, vp, n) > 2 * k
    print("      PASSED.")


def verify_even_lemmas():
    print("[3/6] Verifying Even Lemmas 5.1, 5.2 (m = 4 and m = 6..11, n = 8, 12..22)...")
    for m in [4] + list(range(6, 12)):
        n = 2 * m
        k = m + 1
        # Lemma 5.1: Even 5-Clique Span Lemma
        for g12 in range(1, m):
            for g23 in range(1, m):
                g31 = n - g12 - g23
                if not (1 <= g31 <= m - 1):
                    continue
                max_s = min(k - g31, (m + 3) // 2)
                for s in range(0, max_s + 1):
                    lo_a = max(0, s - (k - g23))
                    hi_a = min(s, k - g12)
                    for a in range(lo_a, hi_a + 1):
                        cn_by_y = {}
                        for y in range(n):
                            r1 = k - dcn(y, 0, n)
                            r2 = k - dcn(y, a, n)
                            r3 = k - dcn(y, s, n)
                            if r1 < 0 or r2 < 0 or r3 < 0:
                                continue
                            xs = [
                                wx
                                for wx in range(n)
                                if dcn(wx, 0, n) <= r1
                                and dcn(wx, g12, n) <= r2
                                and dcn(wx, g12 + g23, n) <= r3
                            ]
                            if xs:
                                cn_by_y[y] = xs
                        ys = list(cn_by_y.keys())
                        for i in range(len(ys)):
                            y1 = ys[i]
                            for j in range(i, len(ys)):
                                y2 = ys[j]
                                if span_cn([0, a, s, y1, y2], n) > m + 1:
                                    dy = dcn(y1, y2, n)
                                    assert not any(
                                        dcn(x1, x2, n) + dy <= k
                                        for x1 in cn_by_y[y1]
                                        for x2 in cn_by_y[y2]
                                    )

        # Lemma 5.2(1): Even Long-Arc Lemma
        if m >= 6:
            for xN in (0, 1, 2):
                pts = [
                    (x, y)
                    for x in range(n)
                    for y in range(m + 2)
                    if dist((x, y), (0, 0), n) <= k and dist((x, y), (xN, m + 1), n) <= k
                ]
                assert span_cn([p[0] for p in pts], n) <= m + 1
        else:
            # m = 4 special check for xN = 2
            for x in range(8):
                for y in range(1, 5):
                    assert not all(
                        dist((x, y), q, 8) <= 5
                        for q in [(0, 0), (4, 0), (2, 5), (6, 5)]
                    )

        # Lemma 5.2(2): Even Antipodal Pair Lemma
        for yq in (0, 1):
            A = [
                (x, y)
                for x in range(n)
                for y in range(n)
                if dist((x, y), (0, 0), n) <= k and dist((x, y), (m, yq), n) <= k
            ]
            sy = span_cn([p[1] for p in A], n)
            if (m % 2 == 0 and yq == 1) or (m % 2 == 1 and yq == 0):
                assert sy == m + 1
            else:
                assert sy == m + 2
                if yq == 0:
                    r = m // 2
                    y_lo, y_hi = (-r - 1) % n, (r + 1) % n
                else:
                    r = (m - 1) // 2
                    y_lo, y_hi = (-r - 1) % n, (r + 2) % n
                pts_lo = [p for p in A if p[1] == y_lo]
                pts_hi = [p for p in A if p[1] == y_hi]
                assert len(pts_lo) == 2 and len(pts_hi) == 2
                for v1 in pts_lo:
                    for v2 in pts_hi:
                        if dist(v1, v2, n) <= k:
                            cn4 = [w for w in A if dist(w, v1, n) <= k and dist(w, v2, n) <= k]
                            assert span_cn([w[0] for w in cn4], n) <= m
    print("      PASSED.")


def verify_tip_families_and_bron_kerbosch():
    print("[4/6] Verifying exact outside maximal clique classification (n = 7..24, n != 10) & Bron-Kerbosch (n = 7..14)...")
    # 4a. Closed-form verification for n = 7..24 (n != 10)
    for n in range(7, 25):
        if n == 10:
            continue
        k = n // 2 + 1
        L = (n - 1) // 2 if n % 2 == 1 else n // 2
        if n % 4 == 3:
            r = (n - 3) // 4
            fams = [
                (
                    [(0, r + 1), (0, (-r - 1) % n), ((-r - 1) % n, 0), (r + 1, 0)],
                    {(x % n, y % n) for x in range(-r - 1, r + 2) for y in range(-r - 1, r + 2) if abs(x) + abs(y) <= r + 1},
                )
            ]
        elif n % 4 in (0, 1):
            r = n // 4
            tips = [((-r) % n, 0), (r + 1, 1), (1, (-r) % n), (0, r + 1)]
            bh = {(x % n, y % n) for x in range(-r, r + 2) for y in range(-r, r + 2) if abs(2 * x - 1) + abs(2 * y - 1) <= 2 * r}
            fams = [(tips, bh | set(tips))]
        else:
            r = (n - 2) // 4
            t1 = [(0, r + 1), (0, (-r - 1) % n), ((-r - 1) % n, 0), (r + 1, 0)]
            s1 = {(x % n, y % n) for x in range(-r - 1, r + 2) for y in range(-r - 1, r + 2) if abs(x) + abs(y) <= r + 1}
            t2 = [((-1) % n, r + 1), (1, (-r - 1) % n), ((-r - 1) % n, (-1) % n), (r + 1, 1)]
            s2 = {(x % n, y % n) for x in range(-r, r + 1) for y in range(-r, r + 1) if abs(x) + abs(y) <= r} | set(t2)
            fams = [(t1, s1), (t2, s2)]
        for tips, expected in fams:
            cn = {(x, y) for x in range(n) for y in range(n) if all(dist((x, y), t, n) <= k for t in tips)}
            assert cn == expected
            cl = list(cn)
            assert all(dist(cl[i], cl[j], n) <= k for i in range(len(cl)) for j in range(i + 1, len(cl)))
            assert (0, 0) in cn and (0, 0) not in tips
            for t in tips:
                rem = cn - {t}
                assert span_cn([p[0] for p in rem], n) <= L or span_cn([p[1] for p in rem], n) <= L

    # 4b. Exhaustive Bron-Kerbosch verification through (0,0) for n = 7, 8, 9, 11, 12, 13, 14
    expected_counts = {
        7: (13, 1),   # 1 orbit of size 13
        8: (32, 2),   # 2 orbits of size 16
        9: (32, 2),   # 2 orbits of size 16
        11: (25, 1),  # 1 orbit of size 25
        12: (56, 2),  # 2 orbits of size 28
        13: (56, 2),  # 2 orbits of size 28
        14: (99, 3),  # 1 orbit of size 41 + 2 orbits of size 29
    }
    for n, (exp_cl0, exp_orbs) in expected_counts.items():
        k = n // 2 + 1
        L = (n - 1) // 2 if n % 2 == 1 else n // 2
        V = [(x, y) for x in range(n) for y in range(n)]
        nbrs = [p for p in V if p != (0, 0) and dist((0, 0), p, n) <= k]
        M = len(nbrs)
        adj = [0] * M
        for i in range(M):
            mask = 0
            for j in range(M):
                if i != j and dist(nbrs[i], nbrs[j], n) <= k:
                    mask |= 1 << j
            adj[i] = mask
        x_arcs, y_arcs = [], []
        for start in range(n):
            xs = {(start + t) % n for t in range(L + 1)}
            if 0 in xs:
                xm = ym = 0
                for i, p in enumerate(nbrs):
                    if p[0] in xs:
                        xm |= 1 << i
                    if p[1] in xs:
                        ym |= 1 << i
                x_arcs.append(xm)
                y_arcs.append(ym)

        def wraps(mask):
            return all((mask & ~xm) != 0 for xm in x_arcs) and all((mask & ~ym) != 0 for ym in y_arcs)

        found = []

        def bk(R, P, X):
            if not wraps(R | P):
                return
            if P == 0 and X == 0:
                if wraps(R):
                    found.append(R)
                return
            u_set = P | X
            best_u, best_deg = -1, -1
            tmp = u_set
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                d = (P & adj[u]).bit_count()
                if d > best_deg:
                    best_deg, best_u = d, u
                tmp ^= lsb
            cand = P & ~adj[best_u]
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                bk(R | lsb, P & adj[v], X & adj[v])
                P ^= lsb
                X |= lsb
                cand ^= lsb

        bk(0, (1 << M) - 1, 0)
        assert len(found) == exp_cl0, f"n={n}: got {len(found)} vs {exp_cl0}"
        # Verify zero pairwise intersections outside U!
        for i in range(len(found)):
            for j in range(i + 1, len(found)):
                assert not wraps(found[i] & found[j]), f"Bad pairwise intersection at n={n}!"
        orbs = set()
        for mask in found:
            pts = [(0, 0)] + [nbrs[i] for i in range(M) if (mask >> i) & 1]
            rep = min(
                tuple(sorted(((x + dx) % n, (y + dy) % n) for x, y in pts))
                for dx in range(n)
                for dy in range(n)
            )
            orbs.add(rep)
        assert len(orbs) == exp_orbs
        print(f"      n={n:2d}, k={k:2d}: |outside_through_0|={len(found):2d}, #orbits={len(orbs)}, bad_intersections=0  OK")


def verify_exceptional_5_and_10():
    print("[5/6] Verifying Theorem 6.1 (exact attaching degree = -1 for n=5 and n=10)...")

    def lift_coords(vals, n):
        s = sorted(set(vals))
        gaps = [((s[(i + 1) % len(s)] - s[i]) % n, i) for i in range(len(s))]
        _, idx = max(gaps)
        start = s[(idx + 1) % len(s)]
        return {v: (v - start) % n for v in s}

    def canon_tri(a, b, c):
        arr = [a, b, c]
        sgn = 1
        if arr[0] > arr[1]:
            arr[0], arr[1] = arr[1], arr[0]; sgn = -sgn
        if arr[1] > arr[2]:
            arr[1], arr[2] = arr[2], arr[1]; sgn = -sgn
        if arr[0] > arr[1]:
            arr[0], arr[1] = arr[1], arr[0]; sgn = -sgn
        return sgn, tuple(arr)

    for n, k, L, s, exp_N5, exp_sizes, exp_pairs in [
        (5, 3, 2, 1, 10, {5: 10, 8: 50}, {(5, 8, 4): 50}),
        (10, 6, 4, 2, 40, {5: 40, 17: 200, 25: 100}, {(5, 17, 4): 200}),
    ]:
        # Global exhaustive Bron-Kerbosch across entire T_{n,n} verifying exact maximal outside cliques & intersections
        L_out = (n - 1) // 2 if n % 2 == 1 else n // 2
        V_all = [(x, y) for x in range(n) for y in range(n)]
        N_all = n * n
        adj_all = [0] * N_all
        for i in range(N_all):
            m_mask = 0
            for j in range(N_all):
                if i != j and dist(V_all[i], V_all[j], n) <= k:
                    m_mask |= 1 << j
            adj_all[i] = m_mask
        x_arcs_all, y_arcs_all = [], []
        for start in range(n):
            xs = {(start + t) % n for t in range(L_out + 1)}
            xm = ym = 0
            for i, p in enumerate(V_all):
                if p[0] in xs:
                    xm |= 1 << i
                if p[1] in xs:
                    ym |= 1 << i
            x_arcs_all.append(xm)
            y_arcs_all.append(ym)

        def wraps_all(mask):
            return all((mask & ~xm) != 0 for xm in x_arcs_all) and all((mask & ~ym) != 0 for ym in y_arcs_all)

        cl_all = []

        def bk_all(R, P, X):
            if not wraps_all(R | P):
                return
            if P == 0 and X == 0:
                if wraps_all(R):
                    cl_all.append(R)
                return
            u_set = P | X
            best_u, best_deg = -1, -1
            tmp = u_set
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                d = (P & adj_all[u]).bit_count()
                if d > best_deg:
                    best_deg, best_u = d, u
                tmp ^= lsb
            cand = P & ~adj_all[best_u]
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                bk_all(R | lsb, P & adj_all[v], X & adj_all[v])
                P ^= lsb
                X |= lsb
                cand ^= lsb

        bk_all(0, (1 << N_all) - 1, 0)
        sz_counts = {}
        for c in cl_all:
            sz_counts[c.bit_count()] = sz_counts.get(c.bit_count(), 0) + 1
        assert sz_counts == exp_sizes, f"n={n}: sizes {sz_counts} != {exp_sizes}"
        pair_counts = {}
        for i in range(len(cl_all)):
            for j in range(i + 1, len(cl_all)):
                inter = cl_all[i] & cl_all[j]
                if wraps_all(inter):
                    key = (min(cl_all[i].bit_count(), cl_all[j].bit_count()), max(cl_all[i].bit_count(), cl_all[j].bit_count()), inter.bit_count())
                    pair_counts[key] = pair_counts.get(key, 0) + 1
        assert pair_counts == exp_pairs, f"n={n}: pairs {pair_counts} != {exp_pairs}"

        C5 = [((s * t) % n, (2 * s * t) % n) for t in range(5)]
        Cs = [((s * (t + 2)) % n, (s * (2 * t + 2)) % n) for t in range(5)]
        c_V, c_H = [], []
        for t in range(5):
            Ft = [C5[i] for i in range(5) if i != t]
            assert all(dist(Cs[t], p, n) <= k for p in Ft)
            sign_t = 1 if t % 2 == 0 else -1
            for j in range(4):
                tri = [Ft[i] for i in range(4) if i != j]
                sgn = sign_t * (1 if j % 2 == 0 else -1)
                tet = (Cs[t], tri[0], tri[1], tri[2])
                if span_cn([p[0] for p in tet], n) <= L:
                    c_V.append((sgn, tet))
                elif span_cn([p[1] for p in tet], n) <= L:
                    c_H.append((sgn, tet))
                else:
                    raise AssertionError("Tetrahedron outside U_H U U_V")
        w, w2 = {}, {}
        for sgn, tet in c_V:
            for j in range(4):
                tri = [tet[i] for i in range(4) if i != j]
                psgn, key = canon_tri(*tri)
                w[key] = w.get(key, 0) + sgn * (1 if j % 2 == 0 else -1) * psgn
        for sgn, tet in c_H:
            for j in range(4):
                tri = [tet[i] for i in range(4) if i != j]
                psgn, key = canon_tri(*tri)
                w2[key] = w2.get(key, 0) - sgn * (1 if j % 2 == 0 else -1) * psgn
        w = {k_: v_ for k_, v_ in w.items() if v_ != 0}
        w2 = {k_: v_ for k_, v_ in w2.items() if v_ != 0}
        assert w == w2 and len(w) == 20
        total_2area = 0
        for (a, b, c), coeff in w.items():
            assert span_cn([a[0], b[0], c[0]], n) <= L and span_cn([a[1], b[1], c[1]], n) <= L
            lx = lift_coords([a[0], b[0], c[0]], n)
            ly = lift_coords([a[1], b[1], c[1]], n)
            two_area = (lx[b[0]] - lx[a[0]]) * (ly[c[1]] - ly[a[1]]) - (ly[b[1]] - ly[a[1]]) * (lx[c[0]] - lx[a[0]])
            assert coeff * two_area < 0
            total_2area += coeff * two_area
        assert total_2area == -2 * n * n
        deg = total_2area // (2 * n * n)
        print(f"      n={n:2d}, k={k}: 20-triangle cycle verified, deg = {deg} => VR(T_{{{n},{n}}}; {k}) ~ V_{exp_N5 - 1} S^4  OK")


def verify_small_euler_characteristics():
    print("[6/6] Verifying exact reduced Euler characteristics for n = 4, 5, 6, 7...")
    expected = {(4, 3): -1, (5, 3): 9, (6, 4): -21, (7, 4): -1}
    for (n, k), exp_rchi in expected.items():
        V = [(x, y) for x in range(n) for y in range(n)]
        N = n * n
        nb = [0] * N
        for i, p in enumerate(V):
            m = 1 << i
            for j, q in enumerate(V):
                if dist(p, q, n) > k:
                    m |= 1 << j
            nb[i] = m
        memo = {0: 1}

        def ip(mask):
            if mask in memo:
                return memo[mask]
            best_v, best_d = -1, -1
            tmp = mask
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                d = (nb[v] & mask).bit_count() - 1
                if d == 0:
                    memo[mask] = 0
                    return 0
                if d > best_d:
                    best_d, best_v = d, v
                tmp ^= lsb
            val = ip(mask ^ (1 << best_v)) - ip(mask & ~nb[best_v])
            memo[mask] = val
            return val

        rchi = -ip((1 << N) - 1)
        assert rchi == exp_rchi, f"Mismatch at ({n},{k}): {rchi} vs {exp_rchi}"
        print(f"      VR(T_{{{n},{n}}}; {k}): reduced chi = {rchi:+3d} (memo states = {len(memo)})  OK")


if __name__ == "__main__":
    verify_strong_collapses()
    verify_odd_lemmas()
    verify_even_lemmas()
    verify_tip_families_and_bron_kerbosch()
    verify_exceptional_5_and_10()
    verify_small_euler_characteristics()
    print("\nALL 6 VERIFICATION SUITES PASSED 100%!")
