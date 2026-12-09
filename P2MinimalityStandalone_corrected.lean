import Mathlib

/-!
# Exact finite-demand attainment for the continuous planar 2-center problem

On the unit square, the optimal Euclidean 2-center radius is sqrt(5)/4.
The five-point set
  (0,0), (1,1/2), (0,1), (1,0), (1/2,1)
attains that radius.

Squared Euclidean distance on R x R is used to avoid unnecessary square
roots. For nonnegative radii, `sqDist x c <= r^2` is exactly Euclidean
closed-disk membership. The centers are unrestricted points of R x R.

Main result: `p2_exact_attainment` proves that sqrt(5)/4 is the least
feasible radius for both the entire square and the finite demand set.

Only Mathlib is imported. No `sorry`, `admit`, extra axioms, or numerical
approximations are used.
-/


noncomputable section

namespace P2ExactAttainment

abbrev Point := ℝ × ℝ

def sqDist (x y : Point) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def InSquare (x : Point) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

private def v0 : Point := (0, 0)
private def v1 : Point := (1, 1 / 2)
private def v2 : Point := (0, 1)
private def v3 : Point := (1, 0)
private def v4 : Point := (1 / 2, 1)

-- An explicitly finite, five-element demand set.
def Witness (x : Point) : Prop :=
  x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4

def Covered (r : ℝ) (c1 c2 x : Point) : Prop :=
  sqDist x c1 ≤ r ^ 2 ∨ sqDist x c2 ≤ r ^ 2

def FeasibleSquare (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c1 c2 : Point, ∀ x : Point, InSquare x → Covered r c1 c2 x

def FeasibleWitness (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c1 c2 : Point, ∀ x : Point, Witness x → Covered r c1 c2 x

def R : ℝ := Real.sqrt 5 / 4

private theorem R_nonneg : 0 ≤ R := by
  unfold R
  positivity

private theorem R_sq : R ^ 2 = (5 : ℝ) / 16 := by
  unfold R
  rw [div_pow]
  have hs : (Real.sqrt (5 : ℝ)) ^ 2 = 5 :=
    Real.sq_sqrt (by norm_num)
  rw [hs]
  norm_num

private theorem witness_in_square (x : Point) (hx : Witness x) :
    InSquare x := by
  change x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4 at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [InSquare, v0, v1, v2, v3, v4]

private def leftCenter : Point := (1 / 4, 1 / 2)
private def rightCenter : Point := (3 / 4, 1 / 2)

-- Both rectangular halves of the square are covered at squared radius 5/16.
theorem square_cover : FeasibleSquare R := by
  refine ⟨R_nonneg, leftCenter, rightCenter, ?_⟩
  intro x hx
  rcases hx with ⟨hx0, hx1, hy0, hy1⟩
  change sqDist x leftCenter ≤ R ^ 2 ∨
    sqDist x rightCenter ≤ R ^ 2
  by_cases hleft : x.1 ≤ (1 : ℝ) / 2
  · left
    have hxmul : 0 ≤ x.1 * ((1 : ℝ) / 2 - x.1) :=
      mul_nonneg hx0 (by linarith)
    have hymul : 0 ≤ x.2 * (1 - x.2) :=
      mul_nonneg hy0 (by linarith)
    rw [R_sq]
    dsimp [sqDist, leftCenter]
    nlinarith [hxmul, hymul]
  · right
    have hright : (1 : ℝ) / 2 < x.1 := lt_of_not_ge hleft
    have hxmul : 0 ≤ (x.1 - (1 : ℝ) / 2) * (1 - x.1) :=
      mul_nonneg (by linarith) (by linarith)
    have hymul : 0 ≤ x.2 * (1 - x.2) :=
      mul_nonneg hy0 (by linarith)
    rw [R_sq]
    dsimp [sqDist, rightCenter]
    nlinarith [hxmul, hymul]

-- A squared-distance consequence of the triangle inequality.
-- Indeed 2(|u-z|^2+|v-z|^2)-|u-v|^2 = |u+v-2z|^2 >= 0.
private theorem squared_triangle (u v z : Point) :
    sqDist u v ≤ 2 * (sqDist u z + sqDist v z) := by
  unfold sqDist
  nlinarith [sq_nonneg (u.1 + v.1 - 2 * z.1),
              sq_nonneg (u.2 + v.2 - 2 * z.2)]

private theorem pair_bound (r : ℝ) (u v z : Point)
    (hsep : (5 : ℝ) / 4 ≤ sqDist u v)
    (hu : sqDist u z ≤ r ^ 2)
    (hv : sqDist v z ≤ r ^ 2) :
    (5 : ℝ) / 4 ≤ 4 * r ^ 2 := by
  have htri := squared_triangle u v z
  linarith

-- A 5-cycle cannot be properly 2-colored. Written separately to make the
-- combinatorial certificate independent of the geometric inequalities.
private theorem odd_cycle
    (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : Prop)
    (h0 : p0 ∨ q0) (h1 : p1 ∨ q1)
    (h2 : p2 ∨ q2) (h3 : p3 ∨ q3) (h4 : p4 ∨ q4) :
    (p0 ∧ p1) ∨ (q0 ∧ q1) ∨
    (p1 ∧ p2) ∨ (q1 ∧ q2) ∨
    (p2 ∧ p3) ∨ (q2 ∧ q3) ∨
    (p3 ∧ p4) ∨ (q3 ∧ q4) ∨
    (p4 ∧ p0) ∨ (q4 ∧ q0) := by
  tauto

-- No matter where two centers are placed, covering the witness at radius r
-- forces 5/4 <= 4*r^2.
theorem five_point_obstruction (r : ℝ) (c1 c2 : Point)
    (h : ∀ x : Point, Witness x → Covered r c1 c2 x) :
    (5 : ℝ) / 4 ≤ 4 * r ^ 2 := by
  have h0 : Covered r c1 c2 v0 := h v0 (by simp [Witness])
  have h1 : Covered r c1 c2 v1 := h v1 (by simp [Witness])
  have h2 : Covered r c1 c2 v2 := h v2 (by simp [Witness])
  have h3 : Covered r c1 c2 v3 := h v3 (by simp [Witness])
  have h4 : Covered r c1 c2 v4 := h v4 (by simp [Witness])
  change sqDist v0 c1 ≤ r ^ 2 ∨ sqDist v0 c2 ≤ r ^ 2 at h0
  change sqDist v1 c1 ≤ r ^ 2 ∨ sqDist v1 c2 ≤ r ^ 2 at h1
  change sqDist v2 c1 ≤ r ^ 2 ∨ sqDist v2 c2 ≤ r ^ 2 at h2
  change sqDist v3 c1 ≤ r ^ 2 ∨ sqDist v3 c2 ≤ r ^ 2 at h3
  change sqDist v4 c1 ≤ r ^ 2 ∨ sqDist v4 c2 ≤ r ^ 2 at h4
  have hcycle := odd_cycle
    (sqDist v0 c1 ≤ r ^ 2) (sqDist v1 c1 ≤ r ^ 2)
    (sqDist v2 c1 ≤ r ^ 2) (sqDist v3 c1 ≤ r ^ 2)
    (sqDist v4 c1 ≤ r ^ 2)
    (sqDist v0 c2 ≤ r ^ 2) (sqDist v1 c2 ≤ r ^ 2)
    (sqDist v2 c2 ≤ r ^ 2) (sqDist v3 c2 ≤ r ^ 2)
    (sqDist v4 c2 ≤ r ^ 2)
    h0 h1 h2 h3 h4
  rcases hcycle with hab1 | hab2 | hbc1 | hbc2 | hcd1 | hcd2 |
    hde1 | hde2 | hea1 | hea2
  · exact pair_bound r v0 v1 c1
      (by norm_num [sqDist, v0, v1]) hab1.1 hab1.2
  · exact pair_bound r v0 v1 c2
      (by norm_num [sqDist, v0, v1]) hab2.1 hab2.2
  · exact pair_bound r v1 v2 c1
      (by norm_num [sqDist, v1, v2]) hbc1.1 hbc1.2
  · exact pair_bound r v1 v2 c2
      (by norm_num [sqDist, v1, v2]) hbc2.1 hbc2.2
  · exact pair_bound r v2 v3 c1
      (by norm_num [sqDist, v2, v3]) hcd1.1 hcd1.2
  · exact pair_bound r v2 v3 c2
      (by norm_num [sqDist, v2, v3]) hcd2.1 hcd2.2
  · exact pair_bound r v3 v4 c1
      (by norm_num [sqDist, v3, v4]) hde1.1 hde1.2
  · exact pair_bound r v3 v4 c2
      (by norm_num [sqDist, v3, v4]) hde2.1 hde2.2
  · exact pair_bound r v4 v0 c1
      (by norm_num [sqDist, v4, v0]) hea1.1 hea1.2
  · exact pair_bound r v4 v0 c2
      (by norm_num [sqDist, v4, v0]) hea2.1 hea2.2

theorem witness_lower_bound (r : ℝ) (h : FeasibleWitness r) : R ≤ r := by
  obtain ⟨hr, c1, c2, hcov⟩ := h
  have hsep : (5 : ℝ) / 4 ≤ 4 * r ^ 2 :=
    five_point_obstruction r c1 c2 hcov
  have hsq : R ^ 2 ≤ r ^ 2 := by
    nlinarith [R_sq]
  by_contra hn
  have hlt : r < R := lt_of_not_ge hn
  have hprod : 0 < (R - r) * (R + r) :=
    mul_pos (by linarith) (by linarith [R_nonneg])
  nlinarith

theorem square_lower_bound (r : ℝ) (h : FeasibleSquare r) : R ≤ r := by
  obtain ⟨hr, c1, c2, hcov⟩ := h
  apply witness_lower_bound r
  refine ⟨hr, c1, c2, ?_⟩
  intro x hx
  exact hcov x (witness_in_square x hx)

theorem witness_cover : FeasibleWitness R := by
  obtain ⟨hr, c1, c2, hcov⟩ := square_cover
  exact ⟨hr, c1, c2, fun x hx => hcov x (witness_in_square x hx)⟩

/-- sqrt(5)/4 is the *least* feasible two-center radius for both the
unit square and the explicitly finite five-point witness. -/
theorem p2_exact_attainment :
    IsLeast {r : ℝ | FeasibleSquare r} R ∧
    IsLeast {r : ℝ | FeasibleWitness r} R := by
  constructor
  · refine ⟨square_cover, ?_⟩
    intro r hr
    exact square_lower_bound r hr
  · refine ⟨witness_cover, ?_⟩
    intro r hr
    exact witness_lower_bound r hr


/-!
# Cardinality minimality extension
The additional section below formalizes the universal strict four-point
covering bound, making the five-point exact witness cardinality-minimal.
-/


private theorem R_sq_min : R ^ 2 = (5 : ℝ) / 16 := by
  unfold R
  rw [div_pow]
  have hs : (Real.sqrt (5 : ℝ)) ^ 2 = 5 :=
    Real.sq_sqrt (by norm_num)
  rw [hs]
  norm_num

private theorem R_nonneg_min : 0 ≤ R := by
  unfold R
  positivity

private theorem sqDist_nonneg (a b : Point) : 0 ≤ sqDist a b := by
  unfold sqDist
  positivity

private theorem sqDist_symm (a b : Point) : sqDist a b = sqDist b a := by
  unfold sqDist
  ring

private theorem sqDist_self (a : Point) : sqDist a a = 0 := by
  simp [sqDist]

private theorem squared_triangle_min (u v z : Point) :
    sqDist u v ≤ 2 * (sqDist u z + sqDist v z) := by
  unfold sqDist
  nlinarith [sq_nonneg (u.1 + v.1 - 2 * z.1),
              sq_nonneg (u.2 + v.2 - 2 * z.2)]

private def mid (a b : Point) : Point :=
  ((a.1 + b.1) / 2, (a.2 + b.2) / 2)

private theorem sqDist_mid_left (a b : Point) :
    sqDist a (mid a b) = sqDist a b / 4 := by
  unfold sqDist mid
  ring

private theorem sqDist_mid_right (a b : Point) :
    sqDist b (mid a b) = sqDist a b / 4 := by
  unfold sqDist mid
  ring

/-! ## I. The far-region disk lemma, with exact constants -/

private def FarDisk (q : Point) : Prop :=
  ∃ center : Point, ∀ z : Point,
    InSquare z → (5 : ℝ) / 4 ≤ sqDist z q →
      sqDist z center ≤ (1 : ℝ) / 4

-- When q is in the lower-left quarter, a far point strictly left
-- of x=1/2 forces q to be the exceptional bottom-edge midpoint.
private theorem far_left_exception (q z : Point)
    (hq : InSquare q) (hz : InSquare z)
    (hqx : q.1 ≤ (1 : ℝ) / 2) (hqy : q.2 ≤ (1 : ℝ) / 2)
    (hzx : z.1 < (1 : ℝ) / 2)
    (hfar : (5 : ℝ) / 4 ≤ sqDist z q) :
    q.1 = (1 : ℝ) / 2 ∧ q.2 = 0 := by
  have hxp : 0 ≤ ((1 : ℝ) / 2 - (z.1 - q.1)) *
      ((1 : ℝ) / 2 + (z.1 - q.1)) := by
    apply mul_nonneg <;> rcases hq with ⟨hq0, hq1, hq2, hq3⟩ <;>
      rcases hz with ⟨hz0, hz1, hz2, hz3⟩ <;> linarith
  have hyp : 0 ≤ (1 - (z.2 - q.2)) * (1 + (z.2 - q.2)) := by
    apply mul_nonneg <;> rcases hq with ⟨hq0, hq1, hq2, hq3⟩ <;>
      rcases hz with ⟨hz0, hz1, hz2, hz3⟩ <;> linarith
  have hx2 : (z.1 - q.1) ^ 2 = (1 : ℝ) / 4 := by
    dsimp [sqDist] at hfar
    nlinarith [hxp, hyp]
  have hy2 : (z.2 - q.2) ^ 2 = (1 : ℝ) := by
    dsimp [sqDist] at hfar
    nlinarith [hxp, hyp]
  have hxprod : (z.1 - q.1 - (1 : ℝ) / 2) *
      (z.1 - q.1 + (1 : ℝ) / 2) = 0 := by
    nlinarith [hx2]
  have hyprod : (z.2 - q.2 - 1) * (z.2 - q.2 + 1) = 0 := by
    nlinarith [hy2]
  have hxminus : z.1 - q.1 + (1 : ℝ) / 2 = 0 := by
    rcases mul_eq_zero.mp hxprod with h | h
    · exfalso
      have hq0 := hq.1
      linarith
    · exact h
  have hyplus : z.2 - q.2 - 1 = 0 := by
    rcases mul_eq_zero.mp hyprod with h | h
    · exact h
    · exfalso
      have hq2 := hq.2.2.1
      have hz2 := hz.2.2.1
      linarith
  constructor
  · have hz0 := hz.1
    linarith
  · have hz1 := hz.2.2.2
    have hq2 := hq.2.2.1
    linarith

private def swapCoords (p : Point) : Point := (p.2, p.1)

private theorem square_swap (p : Point) (hp : InSquare p) :
    InSquare (swapCoords p) := by
  rcases hp with ⟨hx0, hx1, hy0, hy1⟩
  exact ⟨hy0, hy1, hx0, hx1⟩

private theorem sqDist_swap (a b : Point) :
    sqDist (swapCoords a) (swapCoords b) = sqDist a b := by
  unfold sqDist swapCoords
  ring

private theorem far_bottom_exception (q z : Point)
    (hq : InSquare q) (hz : InSquare z)
    (hqx : q.1 ≤ (1 : ℝ) / 2) (hqy : q.2 ≤ (1 : ℝ) / 2)
    (hzy : z.2 < (1 : ℝ) / 2)
    (hfar : (5 : ℝ) / 4 ≤ sqDist z q) :
    q.1 = 0 ∧ q.2 = (1 : ℝ) / 2 := by
  have hfar' : (5 : ℝ) / 4 ≤
      sqDist (swapCoords z) (swapCoords q) := by
    rwa [sqDist_swap]
  have h := far_left_exception (swapCoords q) (swapCoords z)
    (square_swap q hq) (square_swap z hz) hqy hqx hzy hfar'
  exact ⟨h.2, h.1⟩

-- At the exceptional bottom-edge midpoint, the only far points
-- are the two upper corners; both lie in the radius-1/2 top disk.
private theorem bottom_midpoint_disk (z : Point)
    (hz : InSquare z)
    (hfar : (5 : ℝ) / 4 ≤ sqDist z ((1 / 2, 0) : Point)) :
    sqDist z ((1 / 2, 1) : Point) ≤ (1 : ℝ) / 4 := by
  have hxp : 0 ≤ ((1 : ℝ) / 2 - (z.1 - 1 / 2)) *
      ((1 : ℝ) / 2 + (z.1 - 1 / 2)) := by
    apply mul_nonneg <;> rcases hz with ⟨hx0, hx1, hy0, hy1⟩ <;> linarith
  have hyp : 0 ≤ (1 - z.2) * (1 + z.2) := by
    apply mul_nonneg <;> rcases hz with ⟨hx0, hx1, hy0, hy1⟩ <;> linarith
  have hy2 : z.2 ^ 2 = (1 : ℝ) := by
    dsimp [sqDist] at hfar
    nlinarith [hxp, hyp]
  have hprod : (1 - z.2) * (1 + z.2) = 0 := by
    nlinarith [hy2]
  have hy : z.2 = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exfalso
      have hz0 := hz.2.2.1
      linarith
  dsimp [sqDist]
  nlinarith [hxp]

private theorem left_midpoint_disk (z : Point)
    (hz : InSquare z)
    (hfar : (5 : ℝ) / 4 ≤ sqDist z ((0, 1 / 2) : Point)) :
    sqDist z ((1, 1 / 2) : Point) ≤ (1 : ℝ) / 4 := by
  have hfar' : (5 : ℝ) / 4 ≤
      sqDist (swapCoords z) (swapCoords ((0, 1 / 2) : Point)) := by
    rw [sqDist_swap]
    exact hfar
  have h := bottom_midpoint_disk (swapCoords z) (square_swap z hz)
    (show (5 : ℝ) / 4 ≤
      sqDist (swapCoords z) ((1 / 2, 0) : Point) by
      simpa only [swapCoords] using hfar')
  have h' : sqDist (swapCoords z)
      (swapCoords ((1, 1 / 2) : Point)) ≤ (1 : ℝ) / 4 := by
    simpa only [swapCoords] using h
  rwa [sqDist_swap] at h'

private theorem far_disk_normalized (q : Point) (hq : InSquare q)
    (hqx : q.1 ≤ (1 : ℝ) / 2)
    (hqy : q.2 ≤ (1 : ℝ) / 2) : FarDisk q := by
  by_cases hA : q = ((1 / 2, 0) : Point)
  · refine ⟨(1 / 2, 1), ?_⟩
    intro z hz hfar
    rw [hA] at hfar
    exact bottom_midpoint_disk z hz hfar
  by_cases hB : q = ((0, 1 / 2) : Point)
  · refine ⟨(1, 1 / 2), ?_⟩
    intro z hz hfar
    rw [hB] at hfar
    exact left_midpoint_disk z hz hfar
  refine ⟨(1, 1), ?_⟩
  intro z hz hfar
  have hzx : (1 : ℝ) / 2 ≤ z.1 := by
    by_contra hh
    have hzlt : z.1 < (1 : ℝ) / 2 := lt_of_not_ge hh
    obtain ⟨heq1, heq2⟩ := far_left_exception q z hq hz hqx hqy hzlt hfar
    exact hA (Prod.ext heq1 heq2)
  have hzy : (1 : ℝ) / 2 ≤ z.2 := by
    by_contra hh
    have hzlt : z.2 < (1 : ℝ) / 2 := lt_of_not_ge hh
    obtain ⟨heq1, heq2⟩ := far_bottom_exception q z hq hz hqx hqy hzlt hfar
    exact hB (Prod.ext heq1 heq2)
  have hqxprod : 0 ≤ q.1 * (2 * z.1 - q.1) := by
    apply mul_nonneg hq.1
    linarith
  have hqyprod : 0 ≤ q.2 * (2 * z.2 - q.2) := by
    apply mul_nonneg hq.2.2.1
    linarith
  have hnorm : (5 : ℝ) / 4 ≤ z.1 ^ 2 + z.2 ^ 2 := by
    dsimp [sqDist] at hfar
    nlinarith [hqxprod, hqyprod]
  have hprod : 0 ≤ (1 - z.1) * (1 - z.2) := by
    apply mul_nonneg
    · linarith [hz.2.1]
    · linarith [hz.2.2.2]
  have hsum : (3 : ℝ) / 2 ≤ z.1 + z.2 := by
    by_contra hh
    have hlt : z.1 + z.2 < (3 : ℝ) / 2 := lt_of_not_ge hh
    have hmul : 0 < ((3 : ℝ) / 2 - (z.1 + z.2)) *
        ((z.1 + z.2) - (1 : ℝ) / 2) := by
      apply mul_pos <;> linarith
    nlinarith [hnorm, hprod, hmul]
  have ht0 : 0 ≤ (1 - z.1) + (1 - z.2) := by
    rcases hz with ⟨hx0, hx1, hy0, hy1⟩
    linarith
  have ht1 : (1 - z.1) + (1 - z.2) ≤ (1 : ℝ) / 2 := by
    linarith
  have hsmall : 0 ≤ ((1 : ℝ) / 2 - ((1 - z.1) + (1 - z.2))) *
      ((1 : ℝ) / 2 + ((1 - z.1) + (1 - z.2))) := by
    apply mul_nonneg <;> linarith
  dsimp [sqDist]
  nlinarith [hsmall, hprod]

private def flipX (p : Point) : Point := (1 - p.1, p.2)
private def flipY (p : Point) : Point := (p.1, 1 - p.2)

private theorem square_flipX (p : Point) (hp : InSquare p) :
    InSquare (flipX p) := by
  rcases hp with ⟨hx0, hx1, hy0, hy1⟩
  exact ⟨by dsimp [flipX]; linarith,
         by dsimp [flipX]; linarith, hy0, hy1⟩

private theorem square_flipY (p : Point) (hp : InSquare p) :
    InSquare (flipY p) := by
  rcases hp with ⟨hx0, hx1, hy0, hy1⟩
  exact ⟨hx0, hx1, by dsimp [flipY]; linarith,
         by dsimp [flipY]; linarith⟩

private theorem sqDist_flipX (a b : Point) :
    sqDist (flipX a) (flipX b) = sqDist a b := by
  unfold sqDist flipX
  ring

private theorem sqDist_flipY (a b : Point) :
    sqDist (flipY a) (flipY b) = sqDist a b := by
  unfold sqDist flipY
  ring

private theorem farDisk_flipX (q : Point) : FarDisk (flipX q) → FarDisk q := by
  rintro ⟨c, hc⟩
  refine ⟨flipX c, ?_⟩
  intro z hz hfar
  have hz' := square_flipX z hz
  have hf' : (5 : ℝ) / 4 ≤ sqDist (flipX z) (flipX q) := by
    rwa [sqDist_flipX]
  have h := hc (flipX z) hz' hf'
  calc
    sqDist z (flipX c) = sqDist (flipX z) c := by
      unfold sqDist flipX
      ring
    _ ≤ (1 : ℝ) / 4 := h

private theorem farDisk_flipY (q : Point) : FarDisk (flipY q) → FarDisk q := by
  rintro ⟨c, hc⟩
  refine ⟨flipY c, ?_⟩
  intro z hz hfar
  have hz' := square_flipY z hz
  have hf' : (5 : ℝ) / 4 ≤ sqDist (flipY z) (flipY q) := by
    rwa [sqDist_flipY]
  have h := hc (flipY z) hz' hf'
  calc
    sqDist z (flipY c) = sqDist (flipY z) c := by
      unfold sqDist flipY
      ring
    _ ≤ (1 : ℝ) / 4 := h

/-- Every point at squared distance at least 5/4 from q lies inside one
radius-1/2 closed disk. This disk may depend on q but not on z. -/
theorem far_region_disk (q : Point) (hq : InSquare q) : FarDisk q := by
  by_cases hx : q.1 ≤ (1 : ℝ) / 2
  · by_cases hy : q.2 ≤ (1 : ℝ) / 2
    · exact far_disk_normalized q hq hx hy
    · apply farDisk_flipY q
      apply far_disk_normalized (flipY q) (square_flipY q hq)
      · change q.1 ≤ (1 : ℝ) / 2
        exact hx
      · change 1 - q.2 ≤ (1 : ℝ) / 2
        have hgt : (1 : ℝ) / 2 < q.2 := lt_of_not_ge hy
        linarith
  · by_cases hy : q.2 ≤ (1 : ℝ) / 2
    · apply farDisk_flipX q
      apply far_disk_normalized (flipX q) (square_flipX q hq)
      · change 1 - q.1 ≤ (1 : ℝ) / 2
        have hgt : (1 : ℝ) / 2 < q.1 := lt_of_not_ge hx
        linarith
      · change q.2 ≤ (1 : ℝ) / 2
        exact hy
    · apply farDisk_flipX q
      apply farDisk_flipY (flipX q)
      apply far_disk_normalized (flipY (flipX q))
        (square_flipY (flipX q) (square_flipX q hq))
      · change 1 - q.1 ≤ (1 : ℝ) / 2
        have hgt : (1 : ℝ) / 2 < q.1 := lt_of_not_ge hx
        linarith
      · change 1 - q.2 ≤ (1 : ℝ) / 2
        have hgt : (1 : ℝ) / 2 < q.2 := lt_of_not_ge hy
        linarith

/-! ## II. Three-point and four-vertex combinatorics -/

private def Near (a b : Point) : Prop := sqDist a b < (5 : ℝ) / 4

private theorem near_symm (a b : Point) : Near a b ↔ Near b a := by
  unfold Near
  rw [sqDist_symm]

-- Three points of the unit square cannot be pairwise >= sqrt(5)/2 apart.
private theorem triple_near (a b c : Point)
    (ha : InSquare a) (hb : InSquare b) (hc : InSquare c) :
    Near a b ∨ Near a c ∨ Near b c := by
  by_cases hab : Near a b
  · exact Or.inl hab
  by_cases hac : Near a c
  · exact Or.inr (Or.inl hac)
  by_cases hbc : Near b c
  · exact Or.inr (Or.inr hbc)
  have hba_far : (5 : ℝ) / 4 ≤ sqDist b a := by
    rw [sqDist_symm]
    exact le_of_not_gt hab
  have hca_far : (5 : ℝ) / 4 ≤ sqDist c a := by
    rw [sqDist_symm]
    exact le_of_not_gt hac
  obtain ⟨center, hfar⟩ := far_region_disk a ha
  have hb' : sqDist b center ≤ (1 : ℝ) / 4 := hfar b hb hba_far
  have hc' : sqDist c center ≤ (1 : ℝ) / 4 := hfar c hc hca_far
  have htri := squared_triangle_min b c center
  have hbc_far : (5 : ℝ) / 4 ≤ sqDist b c := le_of_not_gt hbc
  exfalso
  linarith

-- Pure propositional graph lemma: on 4 vertices, if every 3-set spans
-- an edge, there is a matching of size 2 or an isolated vertex.
private theorem four_graph_dichotomy
    (e01 e02 e03 e12 e13 e23 : Prop)
    (h012 : e01 ∨ e02 ∨ e12)
    (h013 : e01 ∨ e03 ∨ e13)
    (h023 : e02 ∨ e03 ∨ e23)
    (h123 : e12 ∨ e13 ∨ e23) :
    (e01 ∧ e23) ∨ (e02 ∧ e13) ∨ (e03 ∧ e12) ∨
    (¬ e01 ∧ ¬ e02 ∧ ¬ e03) ∨
    (¬ e01 ∧ ¬ e12 ∧ ¬ e13) ∨
    (¬ e02 ∧ ¬ e12 ∧ ¬ e23) ∨
    (¬ e03 ∧ ¬ e13 ∧ ¬ e23) := by
  tauto

/-! ## III. Four-point strict squared-radius certificate -/

private theorem paired_cover (a b c d : Point)
    (hab : Near a b) (hcd : Near c d) :
    ∃ t : ℝ, 0 ≤ t ∧ t < (5 : ℝ) / 16 ∧
      ∃ u v : Point,
        sqDist a u ≤ t ∧ sqDist b u ≤ t ∧
        sqDist c v ≤ t ∧ sqDist d v ≤ t := by
  change sqDist a b < (5 : ℝ) / 4 at hab
  change sqDist c d < (5 : ℝ) / 4 at hcd
  let t : ℝ := max (sqDist a b / 4) (sqDist c d / 4)
  have ht0 : 0 ≤ t := by
    change 0 ≤ max (sqDist a b / 4) (sqDist c d / 4)
    exact le_trans (div_nonneg (sqDist_nonneg a b) (by norm_num))
      (le_max_left _ _)
  have htlt : t < (5 : ℝ) / 16 := by
    change max (sqDist a b / 4) (sqDist c d / 4) < (5 : ℝ) / 16
    simp only [max_lt_iff]
    constructor <;> nlinarith
  refine ⟨t, ht0, htlt, mid a b, mid c d, ?_, ?_, ?_, ?_⟩
  · rw [sqDist_mid_left]
    exact le_max_left _ _
  · rw [sqDist_mid_right]
    exact le_max_left _ _
  · rw [sqDist_mid_left]
    exact le_max_right _ _
  · rw [sqDist_mid_right]
    exact le_max_right _ _

private theorem isolated_cover (q a b c : Point)
    (hq : InSquare q)
    (ha : InSquare a) (hb : InSquare b) (hc : InSquare c)
    (hqa : ¬ Near q a) (hqb : ¬ Near q b) (hqc : ¬ Near q c) :
    ∃ t : ℝ, 0 ≤ t ∧ t < (5 : ℝ) / 16 ∧
      ∃ u v : Point,
        sqDist q u ≤ t ∧ sqDist a v ≤ t ∧
        sqDist b v ≤ t ∧ sqDist c v ≤ t := by
  obtain ⟨center, hfar⟩ := far_region_disk q hq
  have hqa' : (5 : ℝ) / 4 ≤ sqDist a q := by
    rw [sqDist_symm]
    exact le_of_not_gt hqa
  have hqb' : (5 : ℝ) / 4 ≤ sqDist b q := by
    rw [sqDist_symm]
    exact le_of_not_gt hqb
  have hqc' : (5 : ℝ) / 4 ≤ sqDist c q := by
    rw [sqDist_symm]
    exact le_of_not_gt hqc
  refine ⟨(1 : ℝ) / 4, by norm_num, by norm_num,
    q, center, ?_, hfar a ha hqa', hfar b hb hqb', hfar c hc hqc'⟩
  norm_num [sqDist]

private def Four (a b c d : Point) (x : Point) : Prop :=
  x = a ∨ x = b ∨ x = c ∨ x = d

/-- Every 4-tuple of square points has a two-center covering of squared
radius t < 5/16; in particular coinciding points are allowed. -/
theorem four_cover_strict_sq (a b c d : Point)
    (ha : InSquare a) (hb : InSquare b)
    (hc : InSquare c) (hd : InSquare d) :
    ∃ t : ℝ, 0 ≤ t ∧ t < (5 : ℝ) / 16 ∧
      ∃ u v : Point, ∀ x : Point, Four a b c d x →
        sqDist x u ≤ t ∨ sqDist x v ≤ t := by
  have h012 := triple_near a b c ha hb hc
  have h013 := triple_near a b d ha hb hd
  have h023 := triple_near a c d ha hc hd
  have h123 := triple_near b c d hb hc hd
  have hgraph := four_graph_dichotomy
    (Near a b) (Near a c) (Near a d) (Near b c) (Near b d) (Near c d)
    h012 h013 h023 h123
  rcases hgraph with h01_23 | h02_13 | h03_12 | h0 | h1 | h2 | h3
  · obtain ⟨t, ht0, htlt, u, v, hA, hB, hC, hD⟩ :=
      paired_cover a b c d h01_23.1 h01_23.2
    refine ⟨t, ht0, htlt, u, v, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl hA
    · exact Or.inl hB
    · exact Or.inr hC
    · exact Or.inr hD
  · obtain ⟨t, ht0, htlt, u, v, hA, hC, hB, hD⟩ :=
      paired_cover a c b d h02_13.1 h02_13.2
    refine ⟨t, ht0, htlt, u, v, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl hA
    · exact Or.inr hB
    · exact Or.inl hC
    · exact Or.inr hD
  · obtain ⟨t, ht0, htlt, u, v, hA, hD, hB, hC⟩ :=
      paired_cover a d b c h03_12.1 h03_12.2
    refine ⟨t, ht0, htlt, u, v, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl hA
    · exact Or.inr hB
    · exact Or.inr hC
    · exact Or.inl hD
  · obtain ⟨t, ht0, htlt, u, v, hA, hB, hC, hD⟩ :=
      isolated_cover a b c d ha hb hc hd h0.1 h0.2.1 h0.2.2
    refine ⟨t, ht0, htlt, u, v, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl hA
    · exact Or.inr hB
    · exact Or.inr hC
    · exact Or.inr hD
  · have hba : ¬ Near b a := by
      intro h
      exact h1.1 ((near_symm b a).mp h)
    obtain ⟨t, ht0, htlt, u, v, hB, hA, hC, hD⟩ :=
      isolated_cover b a c d hb ha hc hd hba h1.2.1 h1.2.2
    refine ⟨t, ht0, htlt, u, v, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr hA
    · exact Or.inl hB
    · exact Or.inr hC
    · exact Or.inr hD
  · have hca : ¬ Near c a := by
      intro h
      exact h2.1 ((near_symm c a).mp h)
    have hcb : ¬ Near c b := by
      intro h
      exact h2.2.1 ((near_symm c b).mp h)
    obtain ⟨t, ht0, htlt, u, v, hC, hA, hB, hD⟩ :=
      isolated_cover c a b d hc ha hb hd hca hcb h2.2.2
    refine ⟨t, ht0, htlt, u, v, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr hA
    · exact Or.inr hB
    · exact Or.inl hC
    · exact Or.inr hD
  · have hda : ¬ Near d a := by
      intro h
      exact h3.1 ((near_symm d a).mp h)
    have hdb : ¬ Near d b := by
      intro h
      exact h3.2.1 ((near_symm d b).mp h)
    have hdc : ¬ Near d c := by
      intro h
      exact h3.2.2 ((near_symm d c).mp h)
    obtain ⟨t, ht0, htlt, u, v, hD, hA, hB, hC⟩ :=
      isolated_cover d a b c hd ha hb hc hda hdb hdc
    refine ⟨t, ht0, htlt, u, v, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr hA
    · exact Or.inr hB
    · exact Or.inr hC
    · exact Or.inl hD

/-! ## IV. Convert strict squared bounds to strict Euclidean radii -/

private theorem sqrt_strict_R (t : ℝ)
    (ht0 : 0 ≤ t) (ht : t < (5 : ℝ) / 16) :
    Real.sqrt t < R := by
  have hs : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0
  have hn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  by_contra h
  have hge : R ≤ Real.sqrt t := le_of_not_gt h
  have hp : 0 ≤ (Real.sqrt t - R) * (Real.sqrt t + R) := by
    apply mul_nonneg
    · linarith
    · linarith [R_nonneg_min]
  nlinarith [R_sq_min]

/-- Any ordered four-tuple in Q is feasible at some radius r < R. -/
theorem four_points_strictly_better (a b c d : Point)
    (ha : InSquare a) (hb : InSquare b)
    (hc : InSquare c) (hd : InSquare d) :
    ∃ r : ℝ, 0 ≤ r ∧ r < R ∧
      ∃ u v : Point, ∀ x : Point, Four a b c d x → Covered r u v x := by
  obtain ⟨t, ht0, htlt, u, v, hcov⟩ :=
    four_cover_strict_sq a b c d ha hb hc hd
  refine ⟨Real.sqrt t, Real.sqrt_nonneg t, sqrt_strict_R t ht0 htlt,
    u, v, ?_⟩
  intro x hx
  have hh := hcov x hx
  change sqDist x u ≤ (Real.sqrt t) ^ 2 ∨
    sqDist x v ≤ (Real.sqrt t) ^ 2
  rwa [Real.sq_sqrt ht0]

/-- An upper bound of 4 on the number of demand points is represented
without introducing any finite-set encoding: all points in S must be among
four (possibly repeated) square points. -/
def AtMostFourInSquare (S : Point → Prop) : Prop :=
  ∃ a b c d : Point,
    InSquare a ∧ InSquare b ∧ InSquare c ∧ InSquare d ∧
    ∀ x : Point, S x → Four a b c d x

def FeasibleDemand (S : Point → Prop) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ u v : Point, ∀ x : Point, S x → Covered r u v x

/-- Every set supported on at most four points of Q has strictly
smaller 2-center radius than Q. -/
theorem at_most_four_strictly_better (S : Point → Prop)
    (hS : AtMostFourInSquare S) :
    ∃ r : ℝ, r < R ∧ FeasibleDemand S r := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsub⟩ := hS
  obtain ⟨r, hr0, hrlt, u, v, hcov⟩ :=
    four_points_strictly_better a b c d ha hb hc hd
  exact ⟨r, hrlt, hr0, u, v, fun x hx => hcov x (hsub x hx)⟩

/-- No demand set consisting of at most four square points has
R as its least feasible radius. -/
theorem no_at_most_four_attainment (S : Point → Prop)
    (hS : AtMostFourInSquare S) :
    ¬ IsLeast {r : ℝ | FeasibleDemand S r} R := by
  intro hleast
  obtain ⟨r, hrlt, hrfeas⟩ := at_most_four_strictly_better S hS
  exact (not_le_of_gt hrlt) (hleast.2 hrfeas)

/-- Five-point attainment from the previous file, together with the
universal four-point exclusion, establishes cardinality minimality. -/
theorem five_witness_is_cardinality_minimal :
    (IsLeast {r : ℝ | FeasibleSquare r} R ∧
     IsLeast {r : ℝ | FeasibleWitness r} R) ∧
    (∀ S : Point → Prop, AtMostFourInSquare S →
      ¬ IsLeast {r : ℝ | FeasibleDemand S r} R) := by
  exact ⟨p2_exact_attainment, no_at_most_four_attainment⟩


end P2ExactAttainment
