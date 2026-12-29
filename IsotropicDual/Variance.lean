import IsotropicDual.Geometry

/-!
# The variance at the end of the proof of Theorem 1.1

At p = −1 the variance still vanishes. The weighted gradient is therefore
equal to its mean everywhere. This mean is tangent to the sphere at every
point and hence vanishes.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p : ℝ}

/-- Expansion of the square after subtracting the cone-volume mean. -/
theorem cone_variance (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {u : Sph n → Euc n} (hu : Continuous u) :
    let m := ∫ x, coneVolumeDensity K x • u x ∂area n
    (∫ x, ‖u x - (coneVolumeTotal K)⁻¹ • m‖ ^ 2 * coneVolumeDensity K x ∂area n) =
      (∫ x, ‖u x‖ ^ 2 * coneVolumeDensity K x ∂area n) - ‖m‖ ^ 2 / coneVolumeTotal K := by
  intro m
  let w := coneVolumeDensity K
  let V := coneVolumeTotal K
  let c := V⁻¹ • m
  have hw : Continuous w := continuous_coneVolumeDensity hK
  have hv : 0 < V := coneVolumeTotal_pos hK h0
  have hm : Integrable (fun x ↦ w x • u x) (area n) :=
    integrable_of_continuous_toSphere (hw.smul hu)
  have he (x : Sph n) : ‖u x - c‖ ^ 2 * w x =
      (‖u x‖ ^ 2 * w x - 2 * ⟪c,w x • u x⟫_ℝ) + ‖c‖ ^ 2 * w x := by
    rw [norm_sub_sq_real,real_inner_comm c (u x),real_inner_smul_right]
    ring
  have hA : Integrable (fun x ↦ ‖u x‖ ^ 2 * w x) (area n) :=
    integrable_of_continuous_toSphere ((hu.norm.pow 2).mul hw)
  have hB : Integrable (fun x ↦ 2 * ⟪c,w x • u x⟫_ℝ) (area n) :=
    integrable_of_continuous_toSphere
      (continuous_const.mul (continuous_const.inner (hw.smul hu)))
  have hC : Integrable (fun x ↦ ‖c‖ ^ 2 * w x) (area n) :=
    integrable_of_continuous_toSphere (continuous_const.mul hw)
  have hAB : Integrable (fun x ↦ ‖u x‖ ^ 2 * w x - 2 * ⟪c,w x • u x⟫_ℝ) (area n) := hA.sub hB
  change (∫ x, ‖u x - c‖ ^ 2 * w x ∂area n) = _
  rw [integral_congr_ae (.of_forall he),integral_add hAB hC, integral_sub hA hB,
    integral_const_mul, integral_const_mul, integral_inner hm]
  change (∫ x, ‖u x‖ ^ 2 * w x ∂area n) - 2 * ⟪c,m⟫_ℝ + ‖c‖ ^ 2 * V =
    (∫ x, ‖u x‖ ^ 2 * w x ∂area n) - ‖m‖ ^ 2 / V
  unfold c
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hv)]
  field_simp
  ring

private theorem variance_tangent_constant {c : Euc n}
    (hc : ∀ x : Sph n, ⟪c,x.val⟫_ℝ = 0) : c = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let x : Sph n := ⟨‖c‖⁻¹ • c, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])⟩
  have hh : ⟪c,‖c‖⁻¹ • c⟫_ℝ = 0 := hc x
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  exact (mul_pos (inv_pos.mpr hp) (pow_pos hp _)).ne' hh

/-- A continuous tangent field with zero cone-volume variance is zero. -/
theorem cone_variance_zero (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {u : Sph n → Euc n} (hu : Continuous u) (ht : ∀ x, ⟪u x,x.val⟫_ℝ = 0)
    (hb : (∫ x, ‖u x‖ ^ 2 * coneVolumeDensity K x ∂area n) ≤
      ‖∫ x, coneVolumeDensity K x • u x ∂area n‖ ^ 2 / coneVolumeTotal K) :
    ∀ x, u x = 0 := by
  let m := ∫ x, coneVolumeDensity K x • u x ∂area n
  let c := (coneVolumeTotal K)⁻¹ • m
  let d := fun x ↦ ‖u x - c‖ ^ 2 * coneVolumeDensity K x
  have hd : Continuous d := ((hu.sub continuous_const).norm.pow 2).mul
    (continuous_coneVolumeDensity hK)
  have hn : 0 ≤ d := fun x ↦ mul_nonneg (sq_nonneg _) (coneVolumeDensity_pos hK h0 x).le
  have he : (∫ x, d x ∂area n) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    exact (cone_variance hK h0 hu).trans_le (sub_nonpos.mpr hb)
  have hz : d = 0 := (hd.ae_eq_iff_eq (area n) continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hn (integrable_of_continuous_toSphere hd)).mp he)
  have hc (x : Sph n) : u x = c := by
    have hh : ‖u x - c‖ ^ 2 * coneVolumeDensity K x = 0 := congrFun hz x
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hh).resolve_right (coneVolumeDensity_pos hK h0 x).ne')))
  have hc0 : c = 0 := variance_tangent_constant fun x ↦ by rw [← hc x,ht]
  exact fun x ↦ (hc x).trans hc0

/-- The last inequality on page 5 implies constancy also when p = −1. -/
theorem variance_rigidity (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hp : p ≤ -1) (a : ℝ)
    (hb : (∫ x, r K x ^ (2*a) * ‖G K x‖^2 * coneVolumeDensity K x ∂area n) ≤
      (((n:ℝ)+1+p)/n) * ‖∫ x, (r K x ^ a * coneVolumeDensity K x) • G K x ∂area n‖^2 /
        coneVolumeTotal K) :
    ∃ c : ℝ, ∀ x : Sph n, K.innerSupportFun x.val = c := by
  let u := fun x ↦ r K x ^ a • G K x
  have hr (x : Sph n) := radius_pos hK h0 x
  have hr' : Continuous (r K) := (X_cont hK).norm
  have hu : Continuous u := (hr'.rpow_const (fun x ↦ Or.inl (hr x).ne')).smul (G_cont hK)
  have ht (x : Sph n) : ⟪u x,x.val⟫_ℝ = 0 := by
    unfold u
    rw [real_inner_smul_left,G_tangent hK x,mul_zero]
  have hsq (x : Sph n) : ‖u x‖ ^ 2 = r K x ^ (2*a) * ‖G K x‖ ^ 2 := by
    unfold u
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,two_mul,Real.rpow_add (hr x),sq]
  have hw (x : Sph n) : coneVolumeDensity K x • u x =
      (r K x ^ a * coneVolumeDensity K x) • G K x := by
    unfold u
    rw [smul_smul,mul_comm]
  have hc : ((n:ℝ)+1+p)/n ≤ 1 := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn']
    linarith
  have hz : ∀ x, u x = 0 := by
    apply cone_variance_zero hK.isC2Plus h0 hu ht
    simp_rw [hsq,hw]
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (sq_nonneg _) hc) (coneVolumeTotal_pos hK.isC2Plus h0).le)
  apply eq_const_of_mgradient_eq_zero_sphere (by omega) ((support_c2 hK).of_le one_le_two)
  intro x
  have hg : G K x = 0 := (smul_eq_zero.mp (hz x)).resolve_left
    (Real.rpow_pos_of_pos (hr x) a).ne'
  rw [G_eq hK] at hg
  apply (sphereTangentEquiv x).injective
  rw [map_zero]
  exact Subtype.ext hg

end IsotropicDual
