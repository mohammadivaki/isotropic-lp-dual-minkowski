import IsotropicDual.Connection

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

variable {f g : Sph n → ℝ}

theorem position_grad_c1 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (w : Euc n) :
    ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% (centroGrad K (position K w))) := by
  rw [position_grad hK h0]
  exact ((support_c2 hK).of_le one_le_two).smul_section
    (contMDiff_mgradient (n := 1) ((contMDiff_height_sphere w).of_le (by simp)))

def Z (K : ConvexBody (Euc n)) (x : Sph n) : Euc n :=
  support K x • barGrad (logRatio K) x

theorem Z_cont (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    Continuous (Z K) :=
  (support_c2 hK).continuous.smul (barGrad_cont (ratio_c1 hK h0))

theorem position_ibp (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (w : Euc n)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g) :
    shifted K (position K w) g =
      ∫ x, ⟪Z K x,w⟫_ℝ * g x * coneVolumeDensity K x ∂area n := by
  have hv := continuous_coneVolumeDensity hK.isC2Plus
  have hp := (position_c2 hK w).continuous
  have hl : Continuous (lap K (position K w)) :=
    (((Z_cont hK h0).inner (continuous_const (y := w))).sub
      ((continuous_const (y := (n:ℝ))).mul hp)).congr
      fun x ↦ (eq_sub_of_add_eq (eq_3_1 hn hK h0 w x)).symm
  rw [shifted,sub_eq_add_neg, ← weighted_ibp hK h0 (position_grad_c1 hK h0 w) hg,
    ← integral_const_mul, ← integral_add (by exact integrable_of_continuous_toSphere (continuous_const.mul ((hp.mul hg.continuous).mul hv)))
      (by exact integrable_of_continuous_toSphere ((hl.mul hg.continuous).mul hv))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Z,← eq_3_1 hn hK h0]
  ring

theorem integral_X_inner (hK : K.IsSmoothStrictlyConvex)
    (hf : Continuous f) (w : Euc n) :
    (∫ x, (f * position K w) x * coneVolumeDensity K x ∂area n) =
      ⟪∫ x, (f x * coneVolumeDensity K x) • X K x ∂area n,w⟫_ℝ := by
  have hi : Integrable (fun x ↦ (f x * coneVolumeDensity K x) • X K x) (area n) :=
    integrable_of_continuous_toSphere
    ((hf.mul (continuous_coneVolumeDensity hK.isC2Plus)).smul (X_cont hK))
  rw [real_inner_comm, ← integral_inner (𝕜 := ℝ) hi]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Pi.mul_apply,real_inner_smul_right,real_inner_comm]
  change f x * ⟪X K x,w⟫_ℝ * _ = _
  ring

/-- The integrated identity in Theorem 3.1. -/
theorem theorem_3_1 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    (n:ℝ) • (∫ x, coneVolumeDensity K x • X K x ∂area n) =
      ∫ x, coneVolumeDensity K x • Z K x ∂area n := by
  have hc := continuous_coneVolumeDensity hK.isC2Plus
  apply ext_inner_left ℝ
  intro w
  have he := position_ibp hn hK h0 w (g := fun _ ↦ 1) contMDiff_const
  simp only [shifted,CentroAffine.energy,mgradient_const,Pi.zero_apply,map_zero,inner_zero_right,mul_zero,
    integral_zero,sub_zero,mul_one] at he
  have hi : Integrable (fun x ↦ coneVolumeDensity K x • X K x) (area n) :=
    integrable_of_continuous_toSphere (hc.smul (X_cont hK))
  have hj : Integrable (fun x ↦ coneVolumeDensity K x • Z K x) (area n) :=
    integrable_of_continuous_toSphere (hc.smul (Z_cont hK h0))
  rw [real_inner_smul_right,← integral_inner (𝕜 := ℝ) hi,← integral_inner (𝕜 := ℝ) hj]
  simp_rw [real_inner_smul_right,real_inner_comm _ w,mul_comm (coneVolumeDensity K _)]
  exact he

end IsotropicDual
