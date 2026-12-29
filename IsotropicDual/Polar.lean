import IsotropicDual.Basic
import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality

/-!
# Polarity and the normalization in Theorem 1.1
-/

noncomputable section

open Set ConvexBody
open scoped Gradient
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- Identity (2.1) at the corresponding normal directions. -/
theorem eq_2_1 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    let y := K.polarGaussDir hK.isC2Plus h0 x
    K.innerSupportFun x.val ^ (n + 2) * (K.polarBody h0).innerSupportFun y.val ^ (n + 2) /
      (K.gaussCurvature x * (K.polarBody h0).gaussCurvature y) = 1 :=
  polarBody_gaussCurvature_eq_one (n := n) (by omega) hK h0 x

private theorem powers {a b d : ℝ} (ha : 0 < a) (he : b + d = -((n+2 : ℕ) : ℝ)) :
    a ^ b * a ^ d * a ^ (n+2) = 1 := by
  rw [← Real.rpow_add ha,← Real.rpow_natCast,← Real.rpow_add ha,he,neg_add_cancel,Real.rpow_zero]

private theorem dual_exponents {h r k l : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hd : h ^ (n+2) * r⁻¹ ^ (n+2) / (k*l) = 1)
    (he : r⁻¹ ^ (p-1) * h⁻¹ ^ ((n:ℝ)+1-q) * l = 1) :
    h ^ (-q-1) * r ^ ((n:ℝ)+1-(-p)) * k = 1 := by
  have ha := powers (n := n) (b := -q-1) (d := -((n:ℝ)+1-q)) hh (by push_cast; ring)
  have hb := powers (n := n) (b := -((n:ℝ)+1-(-p))) (d := p-1)
    (inv_pos.mpr hr) (by push_cast; ring)
  rw [Real.rpow_neg_eq_inv_rpow] at ha
  rw [Real.rpow_neg_eq_inv_rpow,inv_inv] at hb
  calc
    _ = (h ^ (-q-1) * r ^ ((n:ℝ)+1-(-p)) * k) *
        (r⁻¹ ^ (p-1) * h⁻¹ ^ ((n:ℝ)+1-q) * l) := by rw [he,mul_one]
    _ = (h ^ (-q-1) * h⁻¹ ^ ((n:ℝ)+1-q)) *
        (r ^ ((n:ℝ)+1-(-p)) * r⁻¹ ^ (p-1)) * (k*l) := by ring
    _ = (h ^ (-q-1) * h⁻¹ ^ ((n:ℝ)+1-q) * h ^ (n+2)) *
        (r ^ ((n:ℝ)+1-(-p)) * r⁻¹ ^ (p-1) * r⁻¹ ^ (n+2)) := by
      rw [← eq_of_div_eq_one hd]
      ring
    _ = 1 := by rw [ha,hb,mul_one]

private theorem equation_from_polar (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (he : Equation (K.polarBody h0) p q) : Equation K (-q) (-p) := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by
    rw [show Module.finrank ℝ (Euc n) = n + 1 from Fact.out]
    omega
  intro x
  have hh := K.zero_mem_interior_iff_forall_sphere_pos.mp h0 x
  have hr := norm_pos_iff.mpr (hK.isC2Plus.gradient_innerSupportFun_ne_zero h0 x)
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hd := eq_2_1 hn hK h0 x
  dsimp only at hd
  specialize he (K.polarGaussDir hK.isC2Plus h0 x)
  rw [polarBody_innerSupportFun_polarGaussDir hK h0] at hd he
  rw [polarBody_gradient_polarGaussDir hK hdim h0,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hh.le),hx,mul_one] at he
  exact dual_exponents hh hr hd he

/-- The polar solves the isotropic dual Minkowski problem with parameters
`(-q,-p)`. Apply (2.1) starting from the polar to cover every normal direction. -/
theorem polar_equation (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q) :
    Equation (K.polarBody h0) (-q) (-p) := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by
    rw [show Module.finrank ℝ (Euc n) = n + 1 from Fact.out]
    omega
  apply equation_from_polar hn (hK.polarBody hdim h0) (K.zero_mem_interior_polarBody h0)
  rw [K.polarBody_polarBody h0]
  exact he

theorem unit_of_polar (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (h : K.polarBody h0 = ConvexBody.closedBall 0 1 zero_le_one) :
    K = ConvexBody.closedBall 0 1 zero_le_one := by
  apply ConvexBody.ext
  rw [← K.polarBody_polarBody h0,coe_polarBody,h,coe_closedBall,
    InnerProductSpace.oneSidedPolar_closedBall zero_lt_one,inv_one]

/-- For a sphere of radius c the equation reduces to c raised to the
power p−q being one. Since p < q, the radius must be one. -/
theorem unit_of_constant (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q)
    (hpq : p < q) (hc : ∃ c : ℝ, ∀ x : Sph n, K.innerSupportFun x.val = c) :
    K = ConvexBody.closedBall 0 1 zero_le_one := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨hpos,hB⟩ := eq_closedBall_of_innerSupportFun_eq_const h0 hc
  let i : Fin (n+1) := ⟨1,by omega⟩
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let x : Sph n := ⟨e i,mem_sphere_zero_iff_norm.mpr (e.orthonormal.1 i)⟩
  have hr : ‖gradient K.innerSupportFun x.val‖ = c := by
    have hh := hK.isC2Plus.gradient_innerSupportFun_mem_frontier x
    rw [hB,coe_closedBall] at hh
    rw [hB]
    exact mem_sphere_zero_iff_norm.mp (Metric.frontier_closedBall_subset_sphere hh)
  have hk : K.gaussCurvature x = (c ^ n)⁻¹ := by
    rw [hB,gaussCurvature_closedBall _ hpos,
      show Module.finrank ℝ (Euc n) = n + 1 from Fact.out,Nat.add_sub_cancel]
  have h := he x
  rw [hc x,hr,hk,← Real.rpow_natCast,← Real.rpow_neg hpos.le,
    ← Real.rpow_add hpos,← Real.rpow_add hpos,show p-1+(n+1-q)+ -(n:ℝ) = p-q by ring] at h
  have h1 : c = 1 := Real.rpow_left_injOn (sub_ne_zero.mpr hpq.ne) hpos.le (zero_le_one : (0:ℝ) ≤ 1)
    (h.trans (Real.one_rpow _).symm)
  subst h1
  exact hB

/-- Case 2 of Theorem 1.1 follows by applying Case 1 to the polar body. -/
theorem case_two_of_case_one (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q)
    (hp : -(n+1 : ℝ) ≤ p ∧ p ≤ -(n:ℝ)) (hq : 1 ≤ q ∧ q < n+1)
    (first : ∀ {L : ConvexBody (Euc n)} {s t : ℝ}, L.IsSmoothStrictlyConvex →
      (0 : Euc n) ∈ interior (L : Set (Euc n)) → Equation L s t →
      (-(n+1 : ℝ) < s ∧ s ≤ -1) → ((n:ℝ) ≤ t ∧ t ≤ n+1) →
      L = ConvexBody.closedBall 0 1 zero_le_one) :
    K = ConvexBody.closedBall 0 1 zero_le_one := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by
    rw [show Module.finrank ℝ (Euc n) = n + 1 from Fact.out]
    omega
  apply unit_of_polar h0
  exact first (hK.polarBody hdim h0) (K.zero_mem_interior_polarBody h0) (polar_equation hn hK h0 he)
    ⟨neg_lt_neg hq.2,neg_le_neg hq.1⟩ ⟨le_neg.mpr hp.2,neg_le.mp hp.1⟩

end IsotropicDual
