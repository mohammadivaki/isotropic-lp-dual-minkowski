import IsotropicDual.Divergence
import IsotropicDual.Regularity
import IsotropicDual.Laplacian

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

variable {f : Sph n → ℝ}

theorem continuous_lap (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) : Continuous (lap K f) := by
  have hY := centroGrad_c1 hK h0 hf
  have hd := continuous_divergence ((density_c1 hK).smul_section hY)
  refine (hd.div (density_c1 hK).continuous
    (fun x => (coneVolumeDensity_pos hK.isC2Plus h0 x).ne')).congr fun x => ?_
  rw [Pi.div_apply,weighted_divergence hK h0 hY, mul_div_cancel_left₀ _
    (coneVolumeDensity_pos hK.isC2Plus h0 x).ne']

/-- Both expressions for the centro-affine Laplacian have the same pairing
with every smooth test function by (2.3). Continuity gives equality everywhere. -/
theorem lap_eq_caLaplacian (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    lap K f = caLaplacian hK.isC2Plus hf := by
  have hl := continuous_lap hK h0 hf
  have hc := continuous_caLaplacian hn hK.isC2Plus hf
  have hd := (density_c1 hK).continuous
  let R (x : Sph n) := (lap K f x - caLaplacian hK.isC2Plus hf x) * coneVolumeDensity K x
  have hR : Continuous R := (hl.sub hc).mul hd
  have hz : R =ᵐ[area n] 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 n) hR.locallyIntegrable ?_
    intro g hg _
    have hi := weighted_ibp hK h0 (centroGrad_c1 hK h0 hf) (hg.of_le (by simp))
    have hj := integral_caLaplacian_mul hn hK.isC2Plus hf (hg.of_le (by simp))
    have hh := sub_eq_zero.mpr (hi.trans hj.symm)
    rw [← integral_sub (by exact integrable_of_continuous_toSphere ((hl.mul hg.continuous).mul hd))
      (by exact integrable_of_continuous_toSphere ((hc.mul hg.continuous).mul hd))] at hh
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) hh
    change g x * R x = _
    unfold R
    ring
  have hz' := Measure.eq_of_ae_eq hz hR continuous_zero
  funext x
  exact sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hz' x)).resolve_right
    (coneVolumeDensity_pos hK.isC2Plus h0 x).ne')

end IsotropicDual
