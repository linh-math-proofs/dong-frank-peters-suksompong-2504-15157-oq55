#!/usr/bin/env python3
"""
verify_alt.py — Independent standalone verification of the disproof of Open Question 5.5
(Dong, Frank, Peters, and Suksompong, AAAI 2026 / arXiv:2504.15157, Section 5, p. 18):
  DFPS2504.answer_ci = false  (¬ EJRConnectedOnCI)
  DFPS2504.answer_vi = false  (¬ EJRConnectedOnVI)

Verifies directly from the exact definitions in `spec/Defs.lean` (zero external helper imports)
on the explicit palindromic profile (n = 84, m = 26, k = 12):
  1. 0 < n, 0 < k <= m.
  2. IsCandidateInterval A (explicit check over ALL v in Fin n and ALL 0 <= i <= r <= j < m).
  3. IsVoterInterval A (explicit check over ALL c in Fin m and ALL 0 <= i <= r <= j < n).
  4. InEJR A k W and InEJR A k H with W != H (checking ALL ell >= 1 and ALL cohesive voter sets).
  5. Every committee W' of size k at swap distance 1 from W (`|W \\ W'| == 1` and `|W' \\ W| == 1`)
     violates SatisfiesEJR A k W', certified BOTH by exhaustive cohesive-set search AND by the
     explicit hand-proof witness groups from Section 5 of PROOF.md.
"""
import sys


def build_counterexample():
    n, m, k = 84, 26, 12
    groups = [
        (7, 0, 0),    # G0
        (1, 0, 4),    # G1
        (20, 1, 6),   # G2
        (1, 3, 8),    # G3
        (1, 4, 9),    # G4
        (1, 8, 12),   # G5
        (1, 9, 13),   # G6
        (20, 10, 15), # G7
        (1, 12, 16),  # G8
        (1, 13, 17),  # G9
        (1, 16, 21),  # G10
        (1, 17, 22),  # G11
        (20, 19, 24), # G12
        (1, 21, 25),  # G13
        (7, 25, 25),  # G14
    ]
    A = []
    group_slices = []
    cur = 0
    for cnt, a, b in groups:
        ballot = frozenset(range(a, b + 1))
        idx_set = frozenset(range(cur, cur + cnt))
        group_slices.append(idx_set)
        for _ in range(cnt):
            A.append(ballot)
        cur += cnt
    assert len(A) == n and cur == n
    W = frozenset({0, 3, 4, 8, 9, 12, 13, 16, 17, 21, 22, 25})
    H = frozenset({0, 1, 5, 6, 10, 11, 14, 15, 19, 20, 24, 25})
    return n, m, k, A, group_slices, W, H


def common_approvals(A, m, N_prime):
    return frozenset(c for c in range(m) if all(c in A[v] for v in N_prime))


def is_large(n, k, ell, N_prime):
    return ell * n <= k * len(N_prime)


def is_cohesive(A, n, m, k, ell, N_prime):
    return is_large(n, k, ell, N_prime) and ell <= len(common_approvals(A, m, N_prime))


def check_witness_violates_ejr(A, n, m, k, U, ell, N_prime):
    assert 1 <= ell, f"Invalid ell={ell}"
    assert is_cohesive(A, n, m, k, ell, N_prime), f"N' not {ell}-cohesive (|N'|={len(N_prime)})"
    for v in N_prime:
        assert len(A[v] & U) < ell, f"Voter {v} has |A_v cap U| = {len(A[v] & U)} >= {ell}"


def satisfies_ejr_exact(A, n, m, k, U):
    """
    Exact check of Defs.SatisfiesEJR across ALL ell >= 1 and ALL subsets N' subseteq Fin n:
    Note that for any nonempty N' subseteq Fin n, K := commonApprovals(A, N') is an intersection
    of ballots in A. Conversely, for any nonempty intersection K of ballots in A and any 1 <= ell <= |K|,
    a subset N' with K subseteq commonApprovals(A, N') and (forall v in N', |A_v cap U| < ell) exists
    with ell * n <= k * |N'| iff the maximal such set N'_{K, ell} := {v : K subseteq A_v and |A_v cap U| < ell}
    satisfies ell * n <= k * |N'_{K, ell}|. (For ell > m, |commonApprovals| <= m < ell is impossible.)
    """
    full = frozenset(range(m))
    intersections = {full}
    for ballot in set(A):
        intersections |= {K & ballot for K in intersections} | {ballot}
    intersections.discard(frozenset())

    for K in intersections:
        for ell in range(1, len(K) + 1):
            N_max = frozenset(v for v in range(n) if K.issubset(A[v]) and len(A[v] & U) < ell)
            if is_large(n, k, ell, N_max):
                check_witness_violates_ejr(A, n, m, k, U, ell, N_max)
                return False
    return True


def hand_proof_witness(group_slices, n, d, c):
    """Explicit witness (ell, N') from Section 5 of PROOF.md for (W \\ {d}) U {c}."""
    G = group_slices
    if d in {13, 16, 17, 21, 22, 25}:
        ell, N_left = hand_proof_witness(G, n, 25 - d, 25 - c)
        return ell, frozenset(n - 1 - v for v in N_left)
    if d == 0:
        return 1, G[0]
    if d in {3, 4}:
        if c in {1, 2}:
            return 3, G[2] | G[3]
        if c in {5, 6}:
            return 3, G[1] | G[2]
        return 2, G[2]
    if d == 8:
        if c <= 7:
            return 3, G[5] | G[7]
        return 3, G[2] | G[3]
    if d == 9:
        if c <= 7:
            return 3, G[5] | G[6] | G[7]
        return 3, G[2] | G[4]
    if d == 12:
        if c in {10, 11}:
            return 3, G[7] | G[8]
        if c in {14, 15}:
            return 3, G[5] | G[6] | G[7]
        return 2, G[7]
    raise ValueError(f"Unexpected d={d}")


def main():
    n, m, k, A, G, W, H = build_counterexample()
    assert 0 < n and 0 < k <= m
    assert len(W) == k and len(H) == k and W != H

    # 1. Exact literal check of Defs.IsCandidateInterval with sigma = id:
    for v in range(n):
        for i in range(m):
            for r in range(i, m):
                for j in range(r, m):
                    if i in A[v] and j in A[v]:
                        assert r in A[v], f"IsCandidateInterval failed at v={v}, ({i},{r},{j})"

    # 2. Exact literal check of Defs.IsVoterInterval with tau = id:
    for c in range(m):
        for i in range(n):
            for r in range(i, n):
                for j in range(r, n):
                    if c in A[i] and c in A[j]:
                        assert c in A[r], f"IsVoterInterval failed at c={c}, ({i},{r},{j})"

    # 3. Verify InEJR A k W and InEJR A k H:
    assert satisfies_ejr_exact(A, n, m, k, W), "W failed SatisfiesEJR!"
    assert satisfies_ejr_exact(A, n, m, k, H), "H failed SatisfiesEJR!"

    # 4. Verify ALL 168 single-swap neighbors of W violate SatisfiesEJR (both exhaustively & via explicit PROOF.md witnesses):
    checked_swaps = 0
    for d in sorted(W):
        for c in range(m):
            if c in W:
                continue
            W_nbr = (W - {d}) | {c}
            assert len(W_nbr) == k and len(W - W_nbr) == 1 and len(W_nbr - W) == 1
            ell, N_prime = hand_proof_witness(G, n, d, c)
            check_witness_violates_ejr(A, n, m, k, W_nbr, ell, N_prime)
            assert not satisfies_ejr_exact(A, n, m, k, W_nbr), f"Neighbor (W\\{{{d}}})U{{{c}}} satisfied EJR!"
            checked_swaps += 1

    assert checked_swaps == k * (m - k) == 168
    print(f"VERIFIED: (n={n}, m={m}, k={k}) lies in CI cap VI; W != H both in InEJR(A, {k}); all {checked_swaps} 1-swap neighbors of W violate EJR.")
    print("VERIFIED: answer_ci = false and answer_vi = false.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
