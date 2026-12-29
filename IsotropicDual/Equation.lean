import IsotropicDual.Geometry

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- The Monge–Ampère form in §2.1, with the same c as in (1.1). -/
theorem monge_ampere (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (p q c : ℝ) :
    (∀ x : Sph n, support K x ^ (p-1) * r K x ^ ((n:ℝ)+1-q) * K.gaussCurvature x = c) ↔
      ∀ x : Sph n, support K x ^ (1-p) * r K x ^ (q-(n:ℝ)-1) *
        LinearMap.det (tangentialHessian K.innerSupportFun x.val) = c⁻¹ := by
  refine forall_congr' fun x ↦ ?_
  have hd : (K.gaussCurvature x)⁻¹ =
      LinearMap.det (tangentialHessian K.innerSupportFun x.val) := by
    rw [inv_gaussCurvature_eq_principalRadiiSymm_top,principalRadiiSymm_top]
  rw [← hd,show 1-p = -(p-1) by ring, show q-(n:ℝ)-1 = -((n:ℝ)+1-q) by ring,
    Real.rpow_neg (support_pos h0 x).le,Real.rpow_neg (radius_pos hK h0 x).le,
    ← mul_inv,← mul_inv,inv_inj]

theorem normalized_monge_ampere (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    Equation K p q ↔ ∀ x : Sph n, support K x ^ (1-p) * r K x ^ (q-(n:ℝ)-1) *
      LinearMap.det (tangentialHessian K.innerSupportFun x.val) = 1 := by
  simpa only [inv_one] using! monge_ampere hK h0 p q 1

end IsotropicDual
