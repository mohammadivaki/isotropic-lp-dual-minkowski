import IsotropicDual.Uniqueness

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- The hypersurface formulation, with h > 0 and equation (1.1) written out. -/
theorem unit_sphere (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (hh : ∀ x : Sph n, 0 < K.innerSupportFun x.val)
    (he : ∀ x : Sph n, K.innerSupportFun x.val ^ (p-1) *
      ‖gradient K.innerSupportFun x.val‖ ^ ((n:ℝ)+1-q) * K.gaussCurvature x = 1)
    (hrange : (-(n+1 : ℝ) < p ∧ p ≤ -1) ∧ ((n:ℝ) ≤ q ∧ q ≤ n+1) ∨
      (-(n+1 : ℝ) ≤ p ∧ p ≤ -(n:ℝ)) ∧ (1 ≤ q ∧ q < n+1)) :
    frontier (K : Set (Euc n)) = sphere (0 : Euc n) 1 := by
  have h0 := (zero_mem_interior_iff_forall_sphere_pos K).mpr hh
  rw [theorem_1_1 hn hK h0 he hrange,ConvexBody.coe_closedBall,
    frontier_closedBall _ one_ne_zero]

/-- The converse holds for every pair of exponents. -/
theorem equation_ball (p q : ℝ) :
    Equation (ConvexBody.closedBall (0 : Euc n) 1 zero_le_one) p q := by
  intro x
  let B := ConvexBody.closedBall (0 : Euc n) 1 zero_le_one
  have hb : B.IsC2Plus := IsC2Plus.closedBall 0 zero_lt_one
  have hr : ‖gradient B.innerSupportFun x.val‖ = 1 := by
    have hh := hb.gradient_innerSupportFun_mem_frontier x
    rw [show B = _ from rfl,coe_closedBall] at hh
    exact mem_sphere_zero_iff_norm.mp (Metric.frontier_closedBall_subset_sphere hh)
  have hh : B.innerSupportFun x.val = 1 := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall,
      InnerProductSpace.toDual_apply_apply,LinearIsometryEquiv.norm_map,norm_eq_of_mem_sphere x]
    simp
  change B.innerSupportFun x.val ^ (p-1) * ‖gradient B.innerSupportFun x.val‖ ^ _ *
    B.gaussCurvature x = 1
  rw [hr,hh,gaussCurvature_closedBall _ zero_lt_one]
  simp

end IsotropicDual
