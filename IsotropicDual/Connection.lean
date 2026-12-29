import IsotropicDual.LaplacianEquality
import IsotropicDual.Dual
import IsotropicDual.Trace

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- The trace of the conormal Hessian is the divergence Laplacian. -/
theorem lap_as_trace (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : Sph n) :
    lap K f x = ∑ i, caHessStar K f x (gaussFrame hK x i) (gaussFrame hK x i) := by
  rw [lap_eq_caLaplacian hn hK h0 hf]
  exact (dual_hessian_trace hK h0 hf x).symm

/-- Equation (2.4), by tracing the difference of the conjugate connections. -/
theorem eq_2_4 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : Sph n) :
    lap K f x - caStarLaplacian hK f x =
      mvfderiv (𝓡 n) (logRatio K) x (centroGrad K f x) := by
  have he (v : GaussPlane x) :
      caHessStar K f x v v - caHess K f x v v =
        -fderiv ℝ (f ∘ gaussChart x) 0 (dualGamma K x v v - gaussGamma K x v v) := by
    simp only [caHessStar,caHess,map_sub]
    ring
  rw [lap_as_trace hn hK h0 hf,caStarLaplacian,← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_neg_distrib,← map_sum, trace_Q hK h0,map_neg,neg_neg,
    chart_differential (hf.of_le one_le_two), LinearIsometryEquiv.symm_apply_apply,
    ← inner_mgradient,← inner_mgradient,real_inner_comm (centroGrad K (logRatio K) x),
    real_inner_comm (centroGrad K f x)]
  apply mul_right_cancel₀ (coneVolumeDensity_pos hK.isC2Plus h0 x).ne'
  rw [← energy_eq hK h0,← energy_eq hK h0,energy_comm hK.isC2Plus]

/-- The dual divergence and the trace of the centro-affine Hessian agree. -/
theorem lapStar_as_trace (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : Sph n) :
    lapStar K f x = caStarLaplacian hK f x :=
  sub_right_inj.mp ((divergence_difference hK h0 f x).trans (eq_2_4 hn hK h0 hf x).symm)

/-- Equation (3.1), tested against a fixed vector as in the proof of Theorem 3.1. -/
theorem eq_3_1 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (w : Euc n) (x : Sph n) :
    lap K (position K w) x + (n:ℝ)*position K w x =
      ⟪support K x • barGrad (logRatio K) x,w⟫_ℝ := by
  have hd := eq_2_4 hn hK h0 (position_c2 hK w) x
  rw [frame_contraction hK h0] at hd
  linarith only [hd,caStarLaplacian_position hK h0 w x]

end IsotropicDual
