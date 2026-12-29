import IsotropicDual.Basic

/-!
# The weighted first moment in the proof of Theorem 1.1

We integrate the spherical Laplacian of each linear coordinate against
the power of the support function appearing on page 5.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

private theorem support_power (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (b : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ K.innerSupportFun x.val ^ b) := by
  intro x
  have hh := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hd : ContDiffAt ℝ 1 (fun s : ℝ ↦ s ^ b) (K.innerSupportFun x.val) :=
    Real.contDiffAt_rpow_const (n := 1) (Or.inl hh.ne')
  exact hd.contMDiffAt.comp x (((contMDiff_innerSupportFun_sphere hK).of_le one_le_two) x)

private theorem tangent_component (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (p : ℝ) (v : Euc n) (x : Sph n) :
    ⟪mgradient (𝓡 n) (fun y : Sph n ↦ K.innerSupportFun y.val ^ (p+1)) x,
      mgradient (𝓡 n) (fun y : Sph n ↦ ⟪v,y.val⟫_ℝ) x⟫_ℝ =
      (p+1) * ⟪v,K.innerSupportFun x.val ^ p • G K x⟫_ℝ := by
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  have hh : 0 < h x := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hd : MDifferentiableAt (𝓡 n) 𝓘(ℝ) h x :=
    ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two).mdifferentiable one_ne_zero x
  have he : mgradient (𝓡 n) (fun y : Sph n ↦ K.innerSupportFun y.val ^ (p+1)) x =
      ((p+1) * K.innerSupportFun x.val ^ p) • mgradient (𝓡 n) h x := by
    have hg := mgradient_comp_hasDerivAt (f := h)
      (Real.hasDerivAt_rpow_const (p := p+1) (Or.inl hh.ne')) hd
    rw [add_sub_cancel_right] at hg
    exact hg
  rw [he,real_inner_smul_left]
  unfold h
  rw [height_derivative hK v x,real_inner_smul_right,G,inner_sub_right,
    real_inner_smul_right,real_inner_comm (X K x) v,mul_assoc]
  rfl

private theorem gradient_continuous (hK : K.IsC2Plus) : Continuous (G K) :=
  (continuous_gradient_innerSupportFun_sphere hK).sub
    ((contMDiff_innerSupportFun_sphere hK).continuous.smul continuous_subtypeVal)

/-- Test the identity Δx + nx = 0 against the support function to the
power p + 1 and integrate by parts on the round sphere. -/
theorem moment_parts (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (p : ℝ) :
    (n : ℝ) • (∫ x : Sph n, K.innerSupportFun x.val ^ (p+1) • x.val ∂area n) =
      (p+1) • ∫ x : Sph n, K.innerSupportFun x.val ^ p • G K x ∂area n := by
  let f : Sph n → ℝ := fun x ↦ K.innerSupportFun x.val ^ (p+1)
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f := support_power hK h0 (p+1)
  have hi : Integrable (fun x : Sph n ↦ f x • x.val) (area n) :=
    integrable_of_continuous_toSphere (hf.continuous.smul continuous_subtypeVal)
  have hj : Integrable (fun x : Sph n ↦ K.innerSupportFun x.val ^ p • G K x) (area n) :=
    integrable_of_continuous_toSphere
      ((support_power hK h0 p).continuous.smul (gradient_continuous hK))
  apply ext_inner_left ℝ
  intro v
  let L : Sph n → ℝ := fun y ↦ ⟪v,y.val⟫_ℝ
  have hL : ContMDiff (𝓡 n) 𝓘(ℝ) 2 L := (contMDiff_height_sphere v).of_le (by simp)
  have hibp := neg_eq_iff_eq_neg.mpr (integral_mul_laplaceBeltrami_toSphere hf hL)
  rw [real_inner_smul_right,real_inner_smul_right,← integral_inner (𝕜 := ℝ) hi,
    ← integral_inner (𝕜 := ℝ) hj,← integral_const_mul,← integral_const_mul]
  refine Eq.trans ?_ (hibp.trans ?_)
  · rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hl : laplaceBeltrami (𝓡 n) L x = -((n : ℝ) * ⟪v,x.val⟫_ℝ) :=
      eq_neg_of_add_eq_zero_left (laplaceBeltrami_inner_add_eq_zero v x)
    dsimp only
    rw [hl,real_inner_smul_right]
    ring
  · exact integral_congr_ae (.of_forall (tangent_component hK h0 p v))

/-- The first moment with density hᵖ. No sign restriction on p is needed. -/
theorem moment_support (hn : 1 ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (p : ℝ) :
    (∫ x : Sph n, K.innerSupportFun x.val ^ p • X K x ∂area n) =
      (((n:ℝ)+1+p)/n) • ∫ x : Sph n, K.innerSupportFun x.val ^ p • G K x ∂area n := by
  have he (x : Sph n) : K.innerSupportFun x.val ^ p • X K x =
      K.innerSupportFun x.val ^ (p+1) • x.val + K.innerSupportFun x.val ^ p • G K x := by
    rw [Real.rpow_add (innerSupportFun_pos_of_zero_mem_interior h0 x),Real.rpow_one,
      mul_smul,G,smul_sub,add_sub_cancel]
  have hi : Integrable (fun x : Sph n ↦ K.innerSupportFun x.val ^ (p+1) • x.val) (area n) :=
    integrable_of_continuous_toSphere
      ((support_power hK h0 (p+1)).continuous.smul continuous_subtypeVal)
  have hj : Integrable (fun x : Sph n ↦ K.innerSupportFun x.val ^ p • G K x) (area n) :=
    integrable_of_continuous_toSphere
      ((support_power hK h0 p).continuous.smul (gradient_continuous hK))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_congr_ae (.of_forall he),integral_add hi hj]
  apply smul_right_injective _ hn'
  dsimp only
  rw [smul_add,moment_parts hK h0 p,← add_smul,smul_smul]
  congr 1
  field_simp
  ring

/-- Using (1.1) to write the weighted cone-volume measure as hᵖ dμ. -/
theorem moment_density (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q) (x : Sph n) :
    r K x ^ (q - (n:ℝ) - 1) * coneVolumeDensity K x = K.innerSupportFun x.val ^ p := by
  have hh := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hr : 0 < r K x := by
    have hsq := norm_gradient_innerSupportFun_sq_eq hK x
    change 0 < ‖gradient K.innerSupportFun x.val‖
    nlinarith [norm_nonneg (gradient K.innerSupportFun x.val),
      sq_nonneg ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖]
  have he' : K.innerSupportFun x.val ^ (p-1) * r K x ^ ((n:ℝ)+1-q) =
      (K.gaussCurvature x)⁻¹ := eq_inv_of_mul_eq_one_left (he x)
  rw [coneVolumeDensity_def,div_eq_mul_inv,← he',Real.rpow_sub hh,Real.rpow_one,
    show (n:ℝ)+1-q = -(q - n - 1) by ring,Real.rpow_neg hr.le]
  field_simp [hh.ne', (Real.rpow_pos_of_pos hr (q - n - 1)).ne']

/-- The weighted first moment in the proof of Theorem 1.1, page 5. -/
theorem moment (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q) :
    (∫ x, (r K x ^ (q - (n:ℝ) - 1) * coneVolumeDensity K x) • X K x ∂area n) =
      (((n:ℝ)+1+p)/n) •
        ∫ x, (r K x ^ (q - (n:ℝ) - 1) * coneVolumeDensity K x) • G K x ∂area n := by
  simp_rw [moment_density hK.isC2Plus h0 he]
  exact moment_support (by omega) hK.isC2Plus h0 p

end IsotropicDual
