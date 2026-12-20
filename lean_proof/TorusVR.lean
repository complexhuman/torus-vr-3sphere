/-
  TorusVR.lean

  Root module for the Lean 4 formalization of:
    "Exact Homotopy Types of Vietoris–Rips Complexes of Torus Grids at Scale ⌊n/2⌋ + 1"

  Modules:
  - `TorusVR.Basic`               : Torus l1-metric, Lemma 2.1 (row domination),
                                    Theorem 2.2 (minimal cyclic arc uniqueness),
                                    Theorem 3.1 (even antipodal row bounds), and
                                    universal circle combinatorics (Lemma 4.1).
  - `TorusVR.OddCase`             : Section 4 (all odd n = 2m + 1, m ≥ 3):
                                    Lemmas 4.2–4.4, Corollary 4.5, Theorem 4.6
                                    (exact classification into B(p, r+1) and D_{p, ±1}).
  - `TorusVR.EvenCase`            : Section 5 (all even n = 2m, m = 4 or m ≥ 6):
                                    Lemmas 5.1–5.2, Corollary 5.3, Theorem 5.4
                                    (exact classification into D_{p, ±1}, B(p, r+1), D^{(2)}_{p, ±1}).
  - `TorusVR.MorseAndExceptional`       : Abstract Perfect Acyclic Discrete Morse Matching,
                                          Theorem 6.1 (symbolic Mayer–Vietoris degree = -1 for all s ≥ 1,
                                          covering (5,3) and (10,6)), and Section 6.2
                                          (n ≤ 3 contractible, n = 4 cross-polytope S^7,
                                          n = 6 exact kernel-verified χ̃ = -21 ≠ -1).
  - `TorusVR.ExceptionalClassification` : Complete zero-brute-force outside-clique classification and
                                          kernel-verified gluing/disjointness for (5, 3) and (10, 6)
                                          (eliminating all reliance on Python clique enumeration).
-/
import TorusVR.Basic
import TorusVR.OddCase
import TorusVR.EvenCase
import TorusVR.MorseAndExceptional
import TorusVR.ExceptionalClassification
