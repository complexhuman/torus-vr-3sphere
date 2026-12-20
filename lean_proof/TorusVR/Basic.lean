/-
  TorusVR/Basic.lean

  Core definitions and fundamental lemmas for the l1-metric on the flat torus grid
  T_{n,n} = (Z/nZ)^2, cyclic arcs and spans, strong-collapse domination (Lemma 2.1),
  minimal arc uniqueness (Theorem 2.2), and opposite-row bounds (Theorem 3.1).
-/

namespace TorusVR

/-- Shortest-path distance on the cycle graph C_n = Z/nZ (using Euclidean mod). -/
def dcn (n a b : Int) : Int :=
  min ((a - b) % n) (n - (a - b) % n)

/-- The l1 (Manhattan) shortest-path metric on T_{n,n} = C_n x C_n. -/
def dist (n : Int) (p q : Int × Int) : Int :=
  dcn n p.1 q.1 + dcn n p.2 q.2

/-- Membership of `x (mod n)` in the closed cyclic arc `[start, start + L]`. -/
def inArc (n start L x : Int) : Prop :=
  0 ≤ (x - start) % n ∧ (x - start) % n ≤ L

/-- A predicate `A` on `C_n` has cyclic span `≤ L` if it fits in some closed cyclic arc of length `L`. -/
def spanLe (n L : Int) (A : Int → Prop) : Prop :=
  ∃ start : Int, ∀ x, A x → inArc n start L x

/-- A subset `S` of `T_{n,n}` is a clique (simplex) in `VR(T_{n,n}; k)`. -/
def isClique (n k : Int) (S : Int × Int → Prop) : Prop :=
  ∀ p q, S p → S q → dist n p q ≤ k

/-- Coordinate projections of a subset `S` of `T_{n,n}`. -/
def projX (S : Int × Int → Prop) (x : Int) : Prop := ∃ y, S (x, y)
def projY (S : Int × Int → Prop) (y : Int) : Prop := ∃ x, S (x, y)

/-! ### Helper Lemmas on Euclidean Modulo -/

theorem emod_bounds {n : Int} (hn : n > 0) (a : Int) : 0 ≤ a % n ∧ a % n < n :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hn⟩

theorem emod_add_cases {n : Int} (hn : n > 0) (a b : Int) :
    (a + b) % n = a % n + b % n ∨ (a + b) % n = a % n + b % n - n := by
  have ⟨ha0, ha1⟩ := emod_bounds hn a
  have ⟨hb0, hb1⟩ := emod_bounds hn b
  rw [Int.add_emod]
  by_cases h : a % n + b % n < n
  · left; exact Int.emod_eq_of_lt (by omega) h
  · right
    have hsub : (a % n + b % n - n) % n = (a % n + b % n) % n := Int.sub_emod_right _ _
    rw [← hsub]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem emod_sub_cases {n : Int} (hn : n > 0) (a b : Int) :
    (a - b) % n = a % n - b % n ∨ (a - b) % n = a % n - b % n + n := by
  have ⟨ha0, ha1⟩ := emod_bounds hn a
  have ⟨hb0, hb1⟩ := emod_bounds hn b
  rw [Int.sub_emod]
  by_cases h : b % n ≤ a % n
  · left; exact Int.emod_eq_of_lt (by omega) (by omega)
  · right
    have hadd : (a % n - b % n + n) % n = (a % n - b % n) % n := Int.add_emod_right _ _
    rw [← hadd]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem emod_neg_cases {n : Int} (hn : n > 0) (a : Int) :
    (a % n = 0 ∧ (-a) % n = 0) ∨ (a % n + (-a) % n = n) := by
  have ⟨ha0, ha1⟩ := emod_bounds hn a
  have ⟨hb0, hb1⟩ := emod_bounds hn (-a)
  have hsum := emod_add_cases hn a (-a)
  have hz : (a + -a) % n = 0 := by
    have : a + -a = 0 := by omega
    rw [this]; exact Int.zero_emod n
  rw [hz] at hsum
  omega

theorem emod_eq_shift {n a : Int} (hlo : -n ≤ a) (hhi : a < 0) :
    a % n = a + n := by
  have hadd : (a + n) % n = a % n := Int.add_emod_right a n
  rw [← hadd]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ### Basic Metric Properties of `dcn` and `dist` -/

theorem dcn_nonneg {n : Int} (hn : n > 0) (a b : Int) : 0 ≤ dcn n a b := by
  unfold dcn
  have ⟨h0, h1⟩ := emod_bounds hn (a - b)
  omega

theorem dcn_le_half {n : Int} (hn : n > 0) (a b : Int) : 2 * dcn n a b ≤ n := by
  unfold dcn
  have ⟨h0, h1⟩ := emod_bounds hn (a - b)
  omega

theorem dcn_le_div2 {n : Int} (hn : n > 0) (a b : Int) : dcn n a b ≤ n / 2 := by
  have := dcn_le_half hn a b
  omega

theorem dcn_self {n : Int} (hn : n > 0) (a : Int) : dcn n a a = 0 := by
  unfold dcn
  have h : (a - a) % n = 0 := by
    have : a - a = 0 := by omega
    rw [this]; exact Int.zero_emod n
  rw [h]; omega

theorem dcn_symm {n : Int} (hn : n > 0) (a b : Int) : dcn n a b = dcn n b a := by
  unfold dcn
  have hneg := emod_neg_cases hn (a - b)
  have heq : -(a - b) = b - a := by omega
  rw [heq] at hneg
  omega

theorem dcn_add_right {n : Int} (a b c : Int) : dcn n (a + c) (b + c) = dcn n a b := by
  unfold dcn
  have : (a + c) - (b + c) = a - b := by omega
  rw [this]

theorem dcn_sub_right {n : Int} (a b c : Int) : dcn n (a - c) (b - c) = dcn n a b := by
  unfold dcn
  have : (a - c) - (b - c) = a - b := by omega
  rw [this]

theorem dcn_neg {n : Int} (hn : n > 0) (a b : Int) : dcn n (-a) (-b) = dcn n a b := by
  rw [dcn_symm hn]
  unfold dcn
  have : (-b) - (-a) = a - b := by omega
  rw [this]

theorem dcn_mod_left {n : Int} (a b : Int) : dcn n (a % n) b = dcn n a b := by
  unfold dcn
  have : (a % n - b) % n = (a - b) % n := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [this]

theorem dcn_mod_right {n : Int} (hn : n > 0) (a b : Int) : dcn n a (b % n) = dcn n a b := by
  rw [dcn_symm hn, dcn_mod_left, dcn_symm hn]

theorem dcn_triangle {n : Int} (hn : n > 0) (a b c : Int) :
    dcn n a c ≤ dcn n a b + dcn n b c := by
  unfold dcn
  have hsplit : a - c = (a - b) + (b - c) := by omega
  have hcases := emod_add_cases hn (a - b) (b - c)
  rw [← hsplit] at hcases
  have ⟨h1, h2⟩ := emod_bounds hn (a - b)
  have ⟨h3, h4⟩ := emod_bounds hn (b - c)
  omega

theorem dcn_small {n : Int} (hn : n > 0) (a b : Int) (h0 : 0 ≤ a - b) (h1 : 2 * (a - b) ≤ n) :
    dcn n a b = a - b := by
  unfold dcn
  have hmod : (a - b) % n = a - b := Int.emod_eq_of_lt h0 (by omega)
  rw [hmod]
  omega

theorem dcn_large {n : Int} (hn : n > 0) (a b : Int) (h0 : n ≤ 2 * (a - b)) (h1 : a - b ≤ n) :
    dcn n a b = n - (a - b) := by
  unfold dcn
  by_cases heq : a - b = n
  · rw [heq, Int.emod_self]; omega
  · have hmod : (a - b) % n = a - b := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; omega

theorem dcn_eq_of_range {n d : Int} (h0 : 0 ≤ d) (h1 : d ≤ n) :
    dcn n d 0 = min d (n - d) := by
  unfold dcn
  simp only [Int.sub_zero]
  by_cases heq : d = n
  · rw [heq, Int.emod_self]; omega
  · rw [Int.emod_eq_of_lt h0 (by omega)]

theorem dcn_eq_abs {n a b : Int} (hlo : -(n / 2) ≤ a - b) (hhi : a - b ≤ n / 2) (hn : n > 0) :
    dcn n a b = max (a - b) (b - a) := by
  by_cases h : 0 ≤ a - b
  · have := dcn_small hn a b h (by omega)
    omega
  · rw [dcn_symm hn]
    have := dcn_small hn b a (by omega) (by omega)
    omega

theorem dist_nonneg {n : Int} (hn : n > 0) (p q : Int × Int) : 0 ≤ dist n p q := by
  unfold dist
  have := dcn_nonneg hn p.1 q.1
  have := dcn_nonneg hn p.2 q.2
  omega

theorem dist_symm {n : Int} (hn : n > 0) (p q : Int × Int) : dist n p q = dist n q p := by
  unfold dist
  rw [dcn_symm hn p.1 q.1, dcn_symm hn p.2 q.2]

theorem dist_triangle {n : Int} (hn : n > 0) (p q r : Int × Int) :
    dist n p r ≤ dist n p q + dist n q r := by
  unfold dist
  have := dcn_triangle hn p.1 q.1 r.1
  have := dcn_triangle hn p.2 q.2 r.2
  omega

/-! ### Lemma 2.1: Strong Collapse Domination for Strips and Rectangles -/

/--
  Lemma 2.1 (Strip & Rectangle Row Domination):
  For all `n ≥ 5`, `k ≥ n / 2 + 1`, and any strip `C_n × [0, ell]` (or rectangle)
  of height `1 ≤ ell ≤ n / 2`, every vertex `(x, 0)` on row 0 is dominated by `(x, 1)` on row 1.
-/
theorem strip_row_domination {n k ell : Int} (hn : n ≥ 5) (hk : k ≥ n / 2 + 1)
    (_hell1 : 1 ≤ ell) (hell2 : ell ≤ n / 2)
    (x xp yp : Int) (hyp0 : 0 ≤ yp) (hyp1 : yp ≤ ell)
    (hadj : dist n (xp, yp) (x, 0) ≤ k) :
    dist n (xp, yp) (x, 1) ≤ k := by
  have hn0 : n > 0 := by omega
  simp only [dist] at hadj ⊢
  by_cases hy0 : yp = 0
  · subst hy0
    have hx := dcn_le_div2 hn0 xp x
    have hy : dcn n 0 1 = 1 := by
      rw [dcn_symm hn0]
      have := dcn_small hn0 1 0 (by omega) (by omega)
      omega
    omega
  · have hy_old : dcn n yp 0 = yp := by
      have := dcn_small hn0 yp 0 (by omega) (by omega); omega
    have hy_new : dcn n yp 1 = yp - 1 := by
      have := dcn_small hn0 yp 1 (by omega) (by omega); omega
    omega

/-- Base case of Lemma 2.1: every single row `C_n × {y}` is a full simplex when `k ≥ n / 2`. -/
theorem single_row_is_clique {n k : Int} (hn : n ≥ 1) (hk : k ≥ n / 2) (x1 x2 y : Int) :
    dist n (x1, y) (x2, y) ≤ k := by
  have hn0 : n > 0 := by omega
  simp only [dist]
  have hx := dcn_le_div2 hn0 x1 x2
  have hy := dcn_self hn0 y
  omega

/-! ### Minimal Arc Intersection Uniqueness (Theorem 2.2) -/

/--
  If two closed cyclic arcs `[s1, s1 + L1]` and `[s2, s2 + L2]` on `C_n` both have length
  `≤ (n - 1) / 2` and share a point `x0`, then their intersection is a single closed cyclic arc
  of length `≤ min L1 L2`.
-/
theorem arc_intersection_is_single_arc {n s1 L1 s2 L2 x0 : Int}
    (hn : n ≥ 3)
    (hL1_lo : 0 ≤ L1) (hL1_hi : 2 * L1 ≤ n - 1)
    (hL2_lo : 0 ≤ L2) (hL2_hi : 2 * L2 ≤ n - 1)
    (hx1 : inArc n s1 L1 x0) (hx2 : inArc n s2 L2 x0) :
    ∃ s' L', 0 ≤ L' ∧ L' ≤ min L1 L2 ∧
      ∀ x, (inArc n s1 L1 x ∧ inArc n s2 L2 x) ↔ inArc n s' L' x := by
  have hn0 : n > 0 := by omega
  have ⟨hd0, hd1⟩ := emod_bounds hn0 (s2 - s1)
  have hrel : ∀ x : Int,
      (x - s2) % n = (x - s1) % n - (s2 - s1) % n ∨
      (x - s2) % n = (x - s1) % n - (s2 - s1) % n + n := by
    intro x
    have hsplit : x - s2 = (x - s1) - (s2 - s1) := by omega
    rw [hsplit]
    exact emod_sub_cases hn0 (x - s1) (s2 - s1)
  have hrel0 := hrel x0
  unfold inArc at hx1 hx2
  have hcase : (s2 - s1) % n ≤ L1 ∨ n - L2 ≤ (s2 - s1) % n := by omega
  rcases hcase with hle | hge
  · refine ⟨s2, min (L1 - (s2 - s1) % n) L2, by omega, by omega, ?_⟩
    intro x
    unfold inArc
    have ⟨_, _⟩ := emod_bounds hn0 (x - s1)
    have ⟨_, _⟩ := emod_bounds hn0 (x - s2)
    have hrx := hrel x
    constructor <;> omega
  · refine ⟨s1, min L1 (L2 - (n - (s2 - s1) % n)), by omega, by omega, ?_⟩
    intro x
    unfold inArc
    have ⟨_, _⟩ := emod_bounds hn0 (x - s1)
    have ⟨_, _⟩ := emod_bounds hn0 (x - s2)
    have hrx := hrel x
    constructor <;> omega

/--
  Uniqueness of the minimal cyclic arc `I(A)` (used for well-definedness and strict
  commutativity of the Quillen diagram `f_H, f_V, f_HV` in Theorem 2.2 and Theorem 3.1):
  if two arcs of lengths `L1, L2 ≤ (n - 1) / 2` both cover a nonempty set `A` and are
  minimal among covering arcs, then they have the same length and cover the exact same points.
-/
theorem min_arc_unique {n s1 L1 s2 L2 x0 : Int} {A : Int → Prop}
    (hn : n ≥ 3)
    (hA0 : A x0)
    (hL1_lo : 0 ≤ L1) (hL1_hi : 2 * L1 ≤ n - 1)
    (hL2_lo : 0 ≤ L2) (hL2_hi : 2 * L2 ≤ n - 1)
    (hcov1 : ∀ x, A x → inArc n s1 L1 x)
    (hcov2 : ∀ x, A x → inArc n s2 L2 x)
    (hmin1 : ∀ s L, 0 ≤ L → (∀ x, A x → inArc n s L x) → L1 ≤ L)
    (hmin2 : ∀ s L, 0 ≤ L → (∀ x, A x → inArc n s L x) → L2 ≤ L) :
    L1 = L2 ∧ ∀ x, inArc n s1 L1 x ↔ inArc n s2 L2 x := by
  have hn0 : n > 0 := by omega
  have h1 := arc_intersection_is_single_arc hn hL1_lo hL1_hi hL2_lo hL2_hi (hcov1 x0 hA0) (hcov2 x0 hA0)
  rcases h1 with ⟨s', L', hL'0, hL'le, hinter⟩
  have hcov' : ∀ x, A x → inArc n s' L' x := fun x hAx => (hinter x).mp ⟨hcov1 x hAx, hcov2 x hAx⟩
  have h1le : L1 ≤ L' := hmin1 s' L' hL'0 hcov'
  have h2le : L2 ≤ L' := hmin2 s' L' hL'0 hcov'
  have hEqL : L1 = L2 := by omega
  refine ⟨hEqL, ?_⟩
  have ⟨hd0, hd1⟩ := emod_bounds hn0 (s2 - s1)
  have hrel : ∀ x : Int,
      (x - s2) % n = (x - s1) % n - (s2 - s1) % n ∨
      (x - s2) % n = (x - s1) % n - (s2 - s1) % n + n := by
    intro x
    have hsp : x - s2 = (x - s1) - (s2 - s1) := by omega
    rw [hsp]; exact emod_sub_cases hn0 (x - s1) (s2 - s1)
  have hx1 := hcov1 x0 hA0
  have hx2 := hcov2 x0 hA0
  have hrel0 := hrel x0
  unfold inArc at hx1 hx2
  have hcase : (s2 - s1) % n ≤ L1 ∨ n - L2 ≤ (s2 - s1) % n := by omega
  have hshift0 : (s2 - s1) % n = 0 := by
    by_cases hz : (s2 - s1) % n = 0
    · exact hz
    · exfalso
      rcases hcase with hle | hge
      · have hcov_sh : ∀ x, A x → inArc n s2 (L1 - (s2 - s1) % n) x := by
          intro x hAx
          have h1x := hcov1 x hAx
          have h2x := hcov2 x hAx
          unfold inArc at h1x h2x ⊢
          have ⟨_, _⟩ := emod_bounds hn0 (x - s1)
          have ⟨_, _⟩ := emod_bounds hn0 (x - s2)
          have hrx := hrel x
          omega
        have := hmin1 s2 (L1 - (s2 - s1) % n) (by omega) hcov_sh
        omega
      · have hcov_sh : ∀ x, A x → inArc n s1 (L2 - (n - (s2 - s1) % n)) x := by
          intro x hAx
          have h1x := hcov1 x hAx
          have h2x := hcov2 x hAx
          unfold inArc at h1x h2x ⊢
          have ⟨_, _⟩ := emod_bounds hn0 (x - s1)
          have ⟨_, _⟩ := emod_bounds hn0 (x - s2)
          have hrx := hrel x
          omega
        have := hmin2 s1 (L2 - (n - (s2 - s1) % n)) (by omega) hcov_sh
        omega
  intro x
  unfold inArc
  have ⟨_, _⟩ := emod_bounds hn0 (x - s1)
  have ⟨_, _⟩ := emod_bounds hn0 (x - s2)
  have hrx := hrel x
  constructor <;> omega

/-! ### Auxiliary Lemmas for Theorem 3.1 (Even Extended Heegaard Subcomplex) -/

/--
  In `T_{2m, 2m}` at scale `k = m + 1` (`m ≥ 3`), any clique contained in two antipodal rows
  `C_{2m} × {b, b + m}` that hits both rows has `span_x ≤ 2 ≤ m - 1`.
-/
theorem even_antipodal_rows_span {m : Int} (hm : m ≥ 3) (b x0 : Int)
    (S : Int × Int → Prop) (hcl : isClique (2 * m) (m + 1) S)
    (hrows : ∀ p, S p → p.2 % (2 * m) = b % (2 * m) ∨
                         p.2 % (2 * m) = (b + m) % (2 * m))
    (h1 : S (x0, b)) :
    ∀ x1 y1, S (x1, y1) → y1 % (2 * m) = (b + m) % (2 * m) →
      spanLe (2 * m) 2 (projX S) := by
  intro x1 y1 h2 hy1
  have hn0 : 2 * m > 0 := by omega
  have hdy : dcn (2 * m) b y1 = m := by
    rw [← dcn_mod_right hn0, hy1, dcn_mod_right hn0, dcn_symm hn0]
    have := dcn_small hn0 (b + m) b (by omega) (by omega)
    omega
  have h01 : dcn (2 * m) x0 x1 ≤ 1 := by
    have hd := hcl (x0, b) (x1, y1) h1 h2
    simp only [dist] at hd; omega
  have hd1 : ∀ x c, dcn (2 * m) x c ≤ 1 →
      (x - c) % (2 * m) = 0 ∨ (x - c) % (2 * m) = 1 ∨ (x - c) % (2 * m) = 2 * m - 1 := by
    intro x c h
    unfold dcn at h
    have ⟨_, _⟩ := emod_bounds hn0 (x - c)
    omega
  have hx01_cases : (x1 - x0) % (2 * m) = 0 ∨ (x1 - x0) % (2 * m) = 1 ∨
                    (x1 - x0) % (2 * m) = 2 * m - 1 := by
    rw [dcn_symm hn0] at h01
    exact hd1 x1 x0 h01
  have hpoint : ∀ x, projX S x → dcn (2 * m) x x0 ≤ 1 ∨ dcn (2 * m) x x1 ≤ 1 := by
    intro x ⟨y, hxy⟩
    rcases hrows (x, y) hxy with hyb | hybm
    · right
      have hd := hcl (x, y) (x1, y1) hxy h2
      have hdy' : dcn (2 * m) y y1 = m := by
        rw [← dcn_mod_left, hyb, dcn_mod_left, hdy]
      simp only [dist] at hd; omega
    · left
      have hd := hcl (x, y) (x0, b) hxy h1
      have hdy' : dcn (2 * m) y b = m := by
        rw [← dcn_mod_left, hybm, dcn_mod_left, ← dcn_mod_left, ← hy1, dcn_mod_left, dcn_symm hn0, hdy]
      simp only [dist] at hd; omega
  have hshift : ∀ x c d : Int,
      (x - (c - d)) % (2 * m) = (x - c) % (2 * m) + d % (2 * m) ∨
      (x - (c - d)) % (2 * m) = (x - c) % (2 * m) + d % (2 * m) - 2 * m := by
    intro x c d
    have hsp : x - (c - d) = (x - c) + d := by omega
    rw [hsp]; exact emod_add_cases hn0 (x - c) d
  have h1mod : (1 : Int) % (2 * m) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2mod : (2 : Int) % (2 * m) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
  rcases hx01_cases with hc0 | hc1 | hcm1
  · refine ⟨x0 - 1, ?_⟩
    intro x hx; unfold inArc
    have hs := hshift x x0 1; rw [h1mod] at hs
    have ⟨_, _⟩ := emod_bounds hn0 (x - (x0 - 1))
    have ⟨_, _⟩ := emod_bounds hn0 (x - x0)
    have hrel1 : (x - x1) % (2 * m) = (x - x0) % (2 * m) := by
      have hsp : x - x1 = (x - x0) - (x1 - x0) := by omega
      have hsub := emod_sub_cases hn0 (x - x0) (x1 - x0)
      rw [← hsp, hc0] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (x - x1)
      omega
    rcases hpoint x hx with ha | hb
    · have := hd1 x x0 ha; omega
    · have := hd1 x x1 hb; omega
  · by_cases hneg : ∃ xn yn, S (xn, yn) ∧ (xn - x0) % (2 * m) = 2 * m - 1
    · rcases hneg with ⟨xn, yn, hyn, hxnm1⟩
      refine ⟨x0 - 1, ?_⟩
      intro x hx; unfold inArc
      have hs := hshift x x0 1; rw [h1mod] at hs
      have hsub := emod_sub_cases hn0 (x - x0) (x1 - x0)
      have hsp : (x - x0) - (x1 - x0) = x - x1 := by omega
      rw [hsp, hc1] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (x - (x0 - 1))
      have ⟨_, _⟩ := emod_bounds hn0 (x - x0)
      have ⟨_, _⟩ := emod_bounds hn0 (x - x1)
      rcases hpoint x hx with ha | hb
      · have := hd1 x x0 ha; omega
      · have hbx := hd1 x x1 hb
        by_cases hx2 : (x - x0) % (2 * m) = 2
        · exfalso
          rcases hx with ⟨yx, hyx⟩
          have hdx_nx1 : dcn (2 * m) xn x1 = 2 := by
            unfold dcn
            have h1' := emod_sub_cases hn0 (xn - x0) (x1 - x0)
            have hsp' : (xn - x0) - (x1 - x0) = xn - x1 := by omega
            rw [hsp', hxnm1, hc1] at h1'
            have ⟨_, _⟩ := emod_bounds hn0 (xn - x1)
            omega
          have hyn_bm : yn % (2 * m) = (b + m) % (2 * m) := by
            rcases hrows (xn, yn) hyn with hrb | hrbm
            · exfalso
              have hd := hcl (xn, yn) (x1, y1) hyn h2
              have hdy' : dcn (2 * m) yn y1 = m := by
                rw [← dcn_mod_left, hrb, dcn_mod_left, hdy]
              simp only [dist] at hd; omega
            · exact hrbm
          have hdx_xx0 : dcn (2 * m) x x0 = 2 := by
            unfold dcn; rw [hx2]; omega
          have hyx_b : yx % (2 * m) = b % (2 * m) := by
            rcases hrows (x, yx) hyx with hrb | hrbm
            · exact hrb
            · exfalso
              have hd := hcl (x, yx) (x0, b) hyx h1
              have hdy' : dcn (2 * m) yx b = m := by
                rw [← dcn_mod_left, hrbm, dcn_mod_left, ← dcn_mod_left, ← hy1, dcn_mod_left, dcn_symm hn0, hdy]
              simp only [dist] at hd; omega
          have hd_both := hcl (x, yx) (xn, yn) hyx hyn
          have hdy_both : dcn (2 * m) yx yn = m := by
            rw [← dcn_mod_left, hyx_b, dcn_mod_left, ← dcn_mod_right hn0, hyn_bm, dcn_mod_right hn0,
                ← dcn_mod_right hn0, ← hy1, dcn_mod_right hn0, hdy]
          have hdx_both : dcn (2 * m) x xn = 3 := by
            unfold dcn
            have h1' := emod_sub_cases hn0 (x - x0) (xn - x0)
            have hsp' : (x - x0) - (xn - x0) = x - xn := by omega
            rw [hsp', hx2, hxnm1] at h1'
            have ⟨_, _⟩ := emod_bounds hn0 (x - xn)
            omega
          simp only [dist] at hd_both; omega
        · omega
    · refine ⟨x0, ?_⟩
      intro x hx; unfold inArc
      have hsub := emod_sub_cases hn0 (x - x0) (x1 - x0)
      have hsp : (x - x0) - (x1 - x0) = x - x1 := by omega
      rw [hsp, hc1] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (x - x0)
      have ⟨_, _⟩ := emod_bounds hn0 (x - x1)
      rcases hpoint x hx with ha | hb
      · have hax := hd1 x x0 ha
        by_cases hbad : (x - x0) % (2 * m) = 2 * m - 1
        · exfalso; rcases hx with ⟨y, hy⟩; exact hneg ⟨x, y, hy, hbad⟩
        · omega
      · have hbx := hd1 x x1 hb; omega
  · by_cases hpos : ∃ xp yp, S (xp, yp) ∧ (xp - x0) % (2 * m) = 1
    · rcases hpos with ⟨xp, yp, hyp, hxp1⟩
      refine ⟨x0 - 1, ?_⟩
      intro x hx; unfold inArc
      have hs := hshift x x0 1; rw [h1mod] at hs
      have hsub := emod_sub_cases hn0 (x - x0) (x1 - x0)
      have hsp : (x - x0) - (x1 - x0) = x - x1 := by omega
      rw [hsp, hcm1] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (x - (x0 - 1))
      have ⟨_, _⟩ := emod_bounds hn0 (x - x0)
      have ⟨_, _⟩ := emod_bounds hn0 (x - x1)
      rcases hpoint x hx with ha | hb
      · have := hd1 x x0 ha; omega
      · have hbx := hd1 x x1 hb
        by_cases hxm2 : (x - x0) % (2 * m) = 2 * m - 2
        · exfalso
          rcases hx with ⟨yx, hyx⟩
          have hdx_px1 : dcn (2 * m) xp x1 = 2 := by
            unfold dcn
            have h1' := emod_sub_cases hn0 (xp - x0) (x1 - x0)
            have hsp' : (xp - x0) - (x1 - x0) = xp - x1 := by omega
            rw [hsp', hxp1, hcm1] at h1'
            have ⟨_, _⟩ := emod_bounds hn0 (xp - x1)
            omega
          have hyp_bm : yp % (2 * m) = (b + m) % (2 * m) := by
            rcases hrows (xp, yp) hyp with hrb | hrbm
            · exfalso
              have hd := hcl (xp, yp) (x1, y1) hyp h2
              have hdy' : dcn (2 * m) yp y1 = m := by
                rw [← dcn_mod_left, hrb, dcn_mod_left, hdy]
              simp only [dist] at hd; omega
            · exact hrbm
          have hdx_xx0 : dcn (2 * m) x x0 = 2 := by
            unfold dcn; rw [hxm2]; omega
          have hyx_b : yx % (2 * m) = b % (2 * m) := by
            rcases hrows (x, yx) hyx with hrb | hrbm
            · exact hrb
            · exfalso
              have hd := hcl (x, yx) (x0, b) hyx h1
              have hdy' : dcn (2 * m) yx b = m := by
                rw [← dcn_mod_left, hrbm, dcn_mod_left, ← dcn_mod_left, ← hy1, dcn_mod_left, dcn_symm hn0, hdy]
              simp only [dist] at hd; omega
          have hd_both := hcl (x, yx) (xp, yp) hyx hyp
          have hdy_both : dcn (2 * m) yx yp = m := by
            rw [← dcn_mod_left, hyx_b, dcn_mod_left, ← dcn_mod_right hn0, hyp_bm, dcn_mod_right hn0,
                ← dcn_mod_right hn0, ← hy1, dcn_mod_right hn0, hdy]
          have hdx_both : dcn (2 * m) xp x = 3 := by
            unfold dcn
            have h1' := emod_sub_cases hn0 (xp - x0) (x - x0)
            have hsp' : (xp - x0) - (x - x0) = xp - x := by omega
            rw [hsp', hxp1, hxm2] at h1'
            have ⟨_, _⟩ := emod_bounds hn0 (xp - x)
            omega
          rw [dcn_symm hn0] at hdx_both
          simp only [dist] at hd_both; omega
        · omega
    · refine ⟨x0 - 2, ?_⟩
      intro x hx; unfold inArc
      have hs := hshift x x0 2; rw [h2mod] at hs
      have hsub := emod_sub_cases hn0 (x - x0) (x1 - x0)
      have hsp : (x - x0) - (x1 - x0) = x - x1 := by omega
      rw [hsp, hcm1] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (x - (x0 - 2))
      have ⟨_, _⟩ := emod_bounds hn0 (x - x0)
      have ⟨_, _⟩ := emod_bounds hn0 (x - x1)
      rcases hpoint x hx with ha | hb
      · have hax := hd1 x x0 ha
        by_cases hbad : (x - x0) % (2 * m) = 1
        · exfalso; rcases hx with ⟨y, hy⟩; exact hpos ⟨x, y, hy, hbad⟩
        · omega
      · have hbx := hd1 x x1 hb; omega

/--
  In `C_{2m}`, any subset containing two antipodal points `a` and `a + m` cannot have
  cyclic span `≤ m - 1`. (Justifies `Q_{a,b} ∩ Z_1 = R_1 ∪ R_2 ∪ R_3 ∪ R_4` in Theorem 3.1.)
-/
theorem even_antipodal_not_spanLe {m : Int} (hm : m ≥ 2) (a : Int) (A : Int → Prop)
    (h1 : A a) (h2 : A (a + m)) : ¬ spanLe (2 * m) (m - 1) A := by
  intro ⟨start, hA⟩
  have hn0 : 2 * m > 0 := by omega
  have ha := hA a h1
  have hb := hA (a + m) h2
  unfold inArc at ha hb
  have hadd := emod_add_cases hn0 (a - start) m
  have hsp : (a - start) + m = a + m - start := by omega
  have hm_mod : m % (2 * m) = m := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hsp, hm_mod] at hadd
  omega

/-! ### Universal Circle Combinatorics Lemmas (Shared by Odd & Even Sections) -/

/-- Any predicate inhabited in a finite integer interval `[lo, lo + k]` has a maximum element. -/
theorem exists_max_in_nat_range (P : Int → Prop) (lo : Int) :
    ∀ k : Nat, (∃ x, lo ≤ x ∧ x ≤ lo + (k : Int) ∧ P x) →
      ∃ m, lo ≤ m ∧ m ≤ lo + (k : Int) ∧ P m ∧ ∀ x, m < x → x ≤ lo + (k : Int) → ¬ P x
  | 0, ⟨x, h1, h2, hP⟩ => by
      have hx : x = lo := by omega
      subst hx
      exact ⟨x, by omega, by omega, hP, fun _ _ _ => by omega⟩
  | k + 1, hex => by
      by_cases htop : P (lo + ((k + 1 : Nat) : Int))
      · exact ⟨lo + ((k + 1 : Nat) : Int), by omega, by omega, htop, fun _ _ _ => by omega⟩
      · have hex' : ∃ x, lo ≤ x ∧ x ≤ lo + (k : Int) ∧ P x := by
          rcases hex with ⟨x, h1, h2, hP⟩
          by_cases heq : x = lo + ((k + 1 : Nat) : Int)
          · exfalso; rw [heq] at hP; exact htop hP
          · exact ⟨x, h1, by omega, hP⟩
        rcases exists_max_in_nat_range P lo k hex' with ⟨m, hm1, hm2, hmP, hmmax⟩
        refine ⟨m, hm1, by omega, hmP, ?_⟩
        intro x hxm hxhi hPx
        by_cases heq : x = lo + ((k + 1 : Nat) : Int)
        · rw [heq] at hPx; exact htop hPx
        · exact hmmax x hxm (by omega) hPx

/-- Any predicate inhabited in `[lo, hi]` has a maximum element. -/
theorem exists_max_in_range {P : Int → Prop} {lo hi : Int}
    (hex : ∃ x, lo ≤ x ∧ x ≤ hi ∧ P x) :
    ∃ m, lo ≤ m ∧ m ≤ hi ∧ P m ∧ ∀ x, m < x → x ≤ hi → ¬ P x := by
  rcases hex with ⟨x0, h1, h2, hP0⟩
  have hk : lo + ((hi - lo).toNat : Int) = hi := by omega
  have hres := exists_max_in_nat_range P lo (hi - lo).toNat ⟨x0, h1, by omega, hP0⟩
  rcases hres with ⟨m, hm1, hm2, hmP, hmmax⟩
  exact ⟨m, hm1, by omega, hmP, fun x hxm hxhi => hmmax x hxm (by omega)⟩

/-- Any predicate inhabited in `[lo, hi]` has a minimum element. -/
theorem exists_min_in_range {P : Int → Prop} {lo hi : Int}
    (hex : ∃ x, lo ≤ x ∧ x ≤ hi ∧ P x) :
    ∃ m, lo ≤ m ∧ m ≤ hi ∧ P m ∧ ∀ x, lo ≤ x → x < m → ¬ P x := by
  rcases hex with ⟨x0, h1, h2, hP0⟩
  have hres := exists_max_in_range (P := fun z => P (-z)) (lo := -hi) (hi := -lo)
    ⟨-x0, by omega, by omega, by simpa using hP0⟩
  rcases hres with ⟨m, hm1, hm2, hmP, hmmax⟩
  refine ⟨-m, by omega, by omega, hmP, ?_⟩
  intro x hxlo hxm hPx
  exact hmmax (-x) (by omega) (by omega) (by simpa using hPx)

/--
  Lemma 4.1 (Generalized Cyclic Three-Witness Lemma, valid for both odd and even `n`):
  If `A ⊆ C_n` has `¬ spanLe n L A`, contains `a1`, and avoids the antipodal gap
  `(g, n - g)` opposite `a1` (where `n - L - 1 ≤ g` and `2 * g < n`), then there exist
  `a2, a3 ∈ A` whose pairwise distances on `C_n` sum to `n` and are each `≤ g` (with
  `dcn n a2 a3 ≤ n - L - 1`).
-/
theorem cyclic_three_witness {n L g a1 : Int} {A : Int → Prop}
    (hn : n ≥ 5) (hg0 : 1 ≤ g) (hg2 : 2 * g < n) (hL : n - L - 1 ≤ g) (hL0 : 0 ≤ L)
    (hspan : ¬ spanLe n L A)
    (_ha1 : A a1)
    (hno_anti : ∀ x, A x → ¬ (g < (x - a1) % n ∧ (x - a1) % n < n - g)) :
    ∃ a2 a3, A a2 ∧ A a3 ∧
      1 ≤ dcn n a1 a2 ∧ dcn n a1 a2 ≤ g ∧
      1 ≤ dcn n a2 a3 ∧ dcn n a2 a3 ≤ n - L - 1 ∧
      1 ≤ dcn n a3 a1 ∧ dcn n a3 a1 ≤ g ∧
      dcn n a1 a2 + dcn n a2 a3 + dcn n a3 a1 = n := by
  have hn0 : n > 0 := by omega
  have hLn : L ≤ n - 2 := by
    by_cases h : L ≤ n - 2
    · exact h
    · exfalso; apply hspan; refine ⟨0, ?_⟩
      intro x _; unfold inArc
      have ⟨_, _⟩ := emod_bounds hn0 (x - 0)
      omega
  -- 1. There exists x ∈ A with 1 ≤ (x - a1) % n ≤ g (else A ⊆ arc [a1 + g + 1, a1] of length ≤ L)
  have hex12 : ∃ d, 1 ≤ d ∧ d ≤ g ∧ ∃ x, A x ∧ (x - a1) % n = d := by
    by_cases h : ∃ d, 1 ≤ d ∧ d ≤ g ∧ ∃ x, A x ∧ (x - a1) % n = d
    · exact h
    · exfalso; apply hspan; refine ⟨a1 + (n - L), ?_⟩
      intro x hAx; unfold inArc
      have ⟨h0, h1⟩ := emod_bounds hn0 (x - a1)
      have hsub := emod_sub_cases hn0 (x - a1) (n - L)
      have hsp : (x - a1) - (n - L) = x - (a1 + (n - L)) := by omega
      have hmod : (n - L) % n = n - L := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hsp, hmod] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (x - (a1 + (n - L)))
      by_cases hsmall : 1 ≤ (x - a1) % n ∧ (x - a1) % n ≤ g
      · exfalso; exact h ⟨(x - a1) % n, hsmall.1, hsmall.2, x, hAx, rfl⟩
      · have hna := hno_anti x hAx
        omega
  -- 2. There exists x ∈ A with 1 ≤ (a1 - x) % n ≤ g (else A ⊆ arc [a1, a1 + L])
  have hex31 : ∃ d, 1 ≤ d ∧ d ≤ g ∧ ∃ x, A x ∧ (a1 - x) % n = d := by
    by_cases h : ∃ d, 1 ≤ d ∧ d ≤ g ∧ ∃ x, A x ∧ (a1 - x) % n = d
    · exact h
    · exfalso; apply hspan; refine ⟨a1, ?_⟩
      intro x hAx; unfold inArc
      have ⟨h0, h1⟩ := emod_bounds hn0 (x - a1)
      have hneg := emod_neg_cases hn0 (x - a1)
      have hsp : -(x - a1) = a1 - x := by omega
      rw [hsp] at hneg
      by_cases hsmall : 1 ≤ (a1 - x) % n ∧ (a1 - x) % n ≤ g
      · exfalso; exact h ⟨(a1 - x) % n, hsmall.1, hsmall.2, x, hAx, rfl⟩
      · have hna := hno_anti x hAx
        omega
  rcases exists_max_in_range hex12 with ⟨g12, hg12_1, hg12_g, ⟨a2, ha2, hmod12⟩, hmax12⟩
  rcases exists_max_in_range hex31 with ⟨g31, hg31_1, hg31_g, ⟨a3, ha3, hmod31⟩, hmax31⟩
  have hmod31' : (a3 - a1) % n = n - g31 := by
    have hneg := emod_neg_cases hn0 (a3 - a1)
    have hsp : -(a3 - a1) = a1 - a3 := by omega
    rw [hsp, hmod31] at hneg
    omega
  have hg23_le : n - g12 - g31 ≤ n - L - 1 := by
    by_cases hle : n - g12 - g31 ≤ n - L - 1
    · exact hle
    · exfalso; apply hspan; refine ⟨a3, ?_⟩
      intro x hAx; unfold inArc
      have hsp : x - a3 = (x - a1) - (a3 - a1) := by omega
      have hsub := emod_sub_cases hn0 (x - a1) (a3 - a1)
      rw [← hsp, hmod31'] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (x - a1)
      have ⟨_, _⟩ := emod_bounds hn0 (x - a3)
      have hneg := emod_neg_cases hn0 (x - a1)
      have hsp2 : -(x - a1) = a1 - x := by omega
      rw [hsp2] at hneg
      have hna := hno_anti x hAx
      by_cases h1 : g12 < (x - a1) % n ∧ (x - a1) % n ≤ g
      · exfalso; exact hmax12 ((x - a1) % n) h1.1 h1.2 ⟨x, hAx, rfl⟩
      · by_cases h2 : g31 < (a1 - x) % n ∧ (a1 - x) % n ≤ g
        · exfalso; exact hmax31 ((a1 - x) % n) h2.1 h2.2 ⟨x, hAx, rfl⟩
        · omega
  have hd12 : dcn n a1 a2 = g12 := by
    rw [dcn_symm hn0]; unfold dcn; rw [hmod12]; omega
  have hd31 : dcn n a3 a1 = g31 := by
    rw [dcn_symm hn0]; unfold dcn; rw [hmod31]; omega
  have hd23 : dcn n a2 a3 = n - g12 - g31 := by
    rw [dcn_symm hn0]; unfold dcn
    have hsp : a3 - a2 = (a3 - a1) - (a2 - a1) := by omega
    have hsub := emod_sub_cases hn0 (a3 - a1) (a2 - a1)
    rw [← hsp, hmod31', hmod12] at hsub
    have ⟨_, _⟩ := emod_bounds hn0 (a3 - a2)
    omega
  refine ⟨a2, a3, ha2, ha3, ?_⟩
  omega

/--
  If three points `y1, y2, y3` on `C_n` have pairwise distance sum `< n`, then they lie in a
  closed cyclic arc of length `s` with `2 * s = d(y1,y2) + d(y2,y3) + d(y3,y1)`, with one
  of the 6 permutations ordering them along the arc as `p1, p2, p3`.
-/
theorem three_pts_arc_of_sum_lt {n : Int} (hn : n ≥ 3) (y1 y2 y3 : Int)
    (hsum : dcn n y1 y2 + dcn n y2 y3 + dcn n y3 y1 < n) :
    let dsum := dcn n y1 y2 + dcn n y2 y3 + dcn n y3 y1
    (0 ≤ (y2 - y1) % n ∧ (y2 - y1) % n ≤ (y3 - y1) % n ∧ 2 * ((y3 - y1) % n) = dsum) ∨
    (0 ≤ (y3 - y2) % n ∧ (y3 - y2) % n ≤ (y1 - y2) % n ∧ 2 * ((y1 - y2) % n) = dsum) ∨
    (0 ≤ (y1 - y3) % n ∧ (y1 - y3) % n ≤ (y2 - y3) % n ∧ 2 * ((y2 - y3) % n) = dsum) ∨
    (0 ≤ (y3 - y1) % n ∧ (y3 - y1) % n ≤ (y2 - y1) % n ∧ 2 * ((y2 - y1) % n) = dsum) ∨
    (0 ≤ (y1 - y2) % n ∧ (y1 - y2) % n ≤ (y3 - y2) % n ∧ 2 * ((y3 - y2) % n) = dsum) ∨
    (0 ≤ (y2 - y3) % n ∧ (y2 - y3) % n ≤ (y1 - y3) % n ∧ 2 * ((y1 - y3) % n) = dsum) := by
  have hn0 : n > 0 := by omega
  have ⟨h20, h21⟩ := emod_bounds hn0 (y2 - y1)
  have ⟨h30, h31⟩ := emod_bounds hn0 (y3 - y1)
  have h12 : dcn n y1 y2 = min ((y2 - y1) % n) (n - (y2 - y1) % n) := by
    rw [dcn_symm hn0]; rfl
  have h31' : dcn n y3 y1 = min ((y3 - y1) % n) (n - (y3 - y1) % n) := rfl
  have h23_sub := emod_sub_cases hn0 (y3 - y1) (y2 - y1)
  have hsp23 : (y3 - y1) - (y2 - y1) = y3 - y2 := by omega
  rw [hsp23] at h23_sub
  have ⟨h230, h231⟩ := emod_bounds hn0 (y3 - y2)
  have h23 : dcn n y2 y3 = min ((y3 - y2) % n) (n - (y3 - y2) % n) := by
    rw [dcn_symm hn0]; rfl
  have hneg21 := emod_neg_cases hn0 (y2 - y1)
  have hsp12 : -(y2 - y1) = y1 - y2 := by omega
  rw [hsp12] at hneg21
  have hneg31 := emod_neg_cases hn0 (y3 - y1)
  have hsp13 : -(y3 - y1) = y1 - y3 := by omega
  rw [hsp13] at hneg31
  have hneg32 := emod_neg_cases hn0 (y3 - y2)
  have hsp23' : -(y3 - y2) = y2 - y3 := by omega
  rw [hsp23'] at hneg32
  by_cases hord : (y2 - y1) % n ≤ (y3 - y1) % n
  · by_cases hg3 : 2 * ((y3 - y1) % n) < n
    · left; omega
    · by_cases hg1 : 2 * ((y2 - y1) % n) > n
      · right; left; omega
      · right; right; left; omega
  · by_cases hg2 : 2 * ((y2 - y1) % n) < n
    · right; right; right; left; omega
    · by_cases hg1 : 2 * ((y3 - y1) % n) > n
      · right; right; right; right; right; omega
      · right; right; right; right; left; omega

/--
  Orientation normalization for three strictly winding points on `C_n`:
  if `d12 + d23 + d31 = n` with each `1 ≤ d_ij` and `2 * d_ij < n`, then either clockwise
  or counterclockwise from `x1` puts `x2` at `d12` and `x3` at `d12 + d23`.
-/
theorem normalize_three_x {n x1 x2 x3 : Int} (hn : n ≥ 3)
    (h12_lo : 1 ≤ dcn n x1 x2) (h12_hi : 2 * dcn n x1 x2 < n)
    (h23_lo : 1 ≤ dcn n x2 x3) (h23_hi : 2 * dcn n x2 x3 < n)
    (h31_lo : 1 ≤ dcn n x3 x1) (h31_hi : 2 * dcn n x3 x1 < n)
    (hsum : dcn n x1 x2 + dcn n x2 x3 + dcn n x3 x1 = n) :
    ((x2 - x1) % n = dcn n x1 x2 ∧ (x3 - x1) % n = dcn n x1 x2 + dcn n x2 x3) ∨
    ((x1 - x2) % n = dcn n x1 x2 ∧ (x1 - x3) % n = dcn n x1 x2 + dcn n x2 x3) := by
  have hn0 : n > 0 := by omega
  have h12 : dcn n x1 x2 = min ((x2 - x1) % n) (n - (x2 - x1) % n) := by
    rw [dcn_symm hn0]; rfl
  have h31 : dcn n x3 x1 = min ((x3 - x1) % n) (n - (x3 - x1) % n) := rfl
  have h23 : dcn n x2 x3 = min ((x3 - x2) % n) (n - (x3 - x2) % n) := by
    rw [dcn_symm hn0]; rfl
  have ⟨_, _⟩ := emod_bounds hn0 (x2 - x1)
  have ⟨_, _⟩ := emod_bounds hn0 (x3 - x1)
  have ⟨_, _⟩ := emod_bounds hn0 (x3 - x2)
  have hsub := emod_sub_cases hn0 (x3 - x1) (x2 - x1)
  have hsp : (x3 - x1) - (x2 - x1) = x3 - x2 := by omega
  rw [hsp] at hsub
  have hneg12 := emod_neg_cases hn0 (x2 - x1)
  have hsp12 : -(x2 - x1) = x1 - x2 := by omega
  rw [hsp12] at hneg12
  have hneg13 := emod_neg_cases hn0 (x3 - x1)
  have hsp13 : -(x3 - x1) = x1 - x3 := by omega
  rw [hsp13] at hneg13
  by_cases hdir : (x2 - x1) % n = dcn n x1 x2
  · left; omega
  · right; omega

/--
  Six-case exact distance trichotomy for any point `wx ∈ C_n` relative to three strictly
  winding points `x1, x2, x3 ∈ C_n` (with `d12 + d23 + d31 = n` and `2 * d_ij < n`).
-/
theorem three_x_tri_ineq {n x1 x2 x3 : Int} (hn : n ≥ 3)
    (h12_lo : 1 ≤ dcn n x1 x2) (h12_hi : 2 * dcn n x1 x2 < n)
    (h23_lo : 1 ≤ dcn n x2 x3) (h23_hi : 2 * dcn n x2 x3 < n)
    (h31_lo : 1 ≤ dcn n x3 x1) (h31_hi : 2 * dcn n x3 x1 < n)
    (hsum : dcn n x1 x2 + dcn n x2 x3 + dcn n x3 x1 = n)
    (wx : Int) :
    let d1 := dcn n wx x1
    let d2 := dcn n wx x2
    let d3 := dcn n wx x3
    let g12 := dcn n x1 x2
    let g23 := dcn n x2 x3
    let g31 := dcn n x3 x1
    (d1 + d2 = g12 ∧ d3 = g31 + d1) ∨
    (d1 + d2 = g12 ∧ d3 = g23 + d2) ∨
    (d2 + d3 = g23 ∧ d1 = g12 + d2) ∨
    (d2 + d3 = g23 ∧ d1 = g31 + d3) ∨
    (d3 + d1 = g31 ∧ d2 = g23 + d3) ∨
    (d3 + d1 = g31 ∧ d2 = g12 + d1) := by
  have hn0 : n > 0 := by omega
  have hnorm := normalize_three_x hn h12_lo h12_hi h23_lo h23_hi h31_lo h31_hi hsum
  -- Helper proving the 6-way disjunction from clockwise coords `t, p = g12, q = g12 + g23`
  have hclock : ∀ (t x2' x3' : Int),
      (x2' % n = dcn n x1 x2) → (x3' % n = dcn n x1 x2 + dcn n x2 x3) →
      dcn n wx x1 = dcn n t 0 → dcn n wx x2 = dcn n t x2' → dcn n wx x3 = dcn n t x3' →
      let d1 := dcn n wx x1; let d2 := dcn n wx x2; let d3 := dcn n wx x3
      let g12 := dcn n x1 x2; let g23 := dcn n x2 x3; let g31 := dcn n x3 x1
      (d1 + d2 = g12 ∧ d3 = g31 + d1) ∨
      (d1 + d2 = g12 ∧ d3 = g23 + d2) ∨
      (d2 + d3 = g23 ∧ d1 = g12 + d2) ∨
      (d2 + d3 = g23 ∧ d1 = g31 + d3) ∨
      (d3 + d1 = g31 ∧ d2 = g23 + d3) ∨
      (d3 + d1 = g31 ∧ d2 = g12 + d1) := by
    intro t x2' x3' hx2' hx3' hd1 hd2 hd3
    dsimp only
    rw [hd1, hd2, hd3]
    rw [← dcn_mod_left, ← dcn_mod_left (a := t) (b := x2'), ← dcn_mod_left (a := t) (b := x3')]
    rw [← dcn_mod_right hn0 (a := t % n) (b := x2'), hx2']
    rw [← dcn_mod_right hn0 (a := t % n) (b := x3'), hx3']
    have ⟨ht0, ht1⟩ := emod_bounds hn0 t
    have he1 : dcn n (t % n) 0 = min (t % n) (n - t % n) := by
      unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt ht0 ht1]
    have he2 : dcn n (t % n) (dcn n x1 x2) =
        min ((t % n - dcn n x1 x2) % n) (n - (t % n - dcn n x1 x2) % n) := rfl
    have he3 : dcn n (t % n) (dcn n x1 x2 + dcn n x2 x3) =
        min ((t % n - (dcn n x1 x2 + dcn n x2 x3)) % n)
            (n - (t % n - (dcn n x1 x2 + dcn n x2 x3)) % n) := rfl
    have hmod2 : (t % n - dcn n x1 x2) % n = t % n - dcn n x1 x2 ∨
                 (t % n - dcn n x1 x2) % n = t % n - dcn n x1 x2 + n := by
      by_cases h : dcn n x1 x2 ≤ t % n
      · left; exact Int.emod_eq_of_lt (by omega) (by omega)
      · right; exact emod_eq_shift (by omega) (by omega)
    have hmod3 : (t % n - (dcn n x1 x2 + dcn n x2 x3)) % n = t % n - (dcn n x1 x2 + dcn n x2 x3) ∨
                 (t % n - (dcn n x1 x2 + dcn n x2 x3)) % n = t % n - (dcn n x1 x2 + dcn n x2 x3) + n := by
      by_cases h : dcn n x1 x2 + dcn n x2 x3 ≤ t % n
      · left; exact Int.emod_eq_of_lt (by omega) (by omega)
      · right; exact emod_eq_shift (by omega) (by omega)
    have ⟨_, _⟩ := emod_bounds hn0 (t % n - dcn n x1 x2)
    have ⟨_, _⟩ := emod_bounds hn0 (t % n - (dcn n x1 x2 + dcn n x2 x3))
    rw [he1, he2, he3]
    by_cases ha : t % n ≤ dcn n x1 x2
    · by_cases hmid : 2 * (dcn n x3 x1 + t % n) ≤ n
      · left; omega
      · right; left; omega
    · by_cases hb : t % n ≤ dcn n x1 x2 + dcn n x2 x3
      · by_cases hmid : 2 * (t % n) ≤ n
        · right; right; left; omega
        · right; right; right; left; omega
      · by_cases hmid : 2 * (t % n - dcn n x1 x2) ≤ n
        · right; right; right; right; left; omega
        · right; right; right; right; right; omega
  rcases hnorm with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · apply hclock (wx - x1) (x2 - x1) (x3 - x1) h2 h3
    · rw [← dcn_sub_right wx x1 x1]; simp [Int.sub_self]
    · rw [← dcn_sub_right wx x2 x1]
    · rw [← dcn_sub_right wx x3 x1]
  · apply hclock (x1 - wx) (x1 - x2) (x1 - x3) h2 h3
    · rw [dcn_symm hn0 wx x1, ← dcn_sub_right x1 wx wx]; simp [Int.sub_self]
    · rw [dcn_symm hn0 wx x2, ← dcn_neg hn0 x2 wx, ← dcn_add_right (-x2) (-wx) x1]
      have ha : -x2 + x1 = x1 - x2 := by omega
      have hb : -wx + x1 = x1 - wx := by omega
      rw [ha, hb, dcn_symm hn0]
    · rw [dcn_symm hn0 wx x3, ← dcn_neg hn0 x3 wx, ← dcn_add_right (-x3) (-wx) x1]
      have ha : -x3 + x1 = x1 - x3 := by omega
      have hb : -wx + x1 = x1 - wx := by omega
      rw [ha, hb, dcn_symm hn0]

end TorusVR
