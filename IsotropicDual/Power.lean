import IsotropicDual.Radial
import IsotropicDual.Moment

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

variable {p q : ℝ}

/-- The inequality of Lemma 3.3, written with respect to the round measure. -/
def RadialInequality (K : ConvexBody (Euc n)) (k : ℕ∞ω) : Prop :=
  ∀ {φ : ℝ → ℝ}, ContDiffOn ℝ k φ (Ioi 0) → (∀ s : ℝ, 0 < s → 0 < φ s) →
    (∫ x, φ (r K x) ^ 2 *
      (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ -
        (r K x * deriv (Real.log ∘ φ) (r K x)) ^ 2 *
          ⟪barGrad (Real.log ∘ r K) x,support K x • X K x⟫_ℝ) * coneVolumeDensity K x ∂area n) ≤
    (n:ℝ) * ‖∫ x, (φ (r K x) * coneVolumeDensity K x) • X K x ∂area n‖^2 / coneVolumeTotal K

/-- Substitution of the curvature equation in the logarithm in (3.1). -/
theorem power_log_ratio (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q) :
    logRatio K = ((n:ℝ)+1+p) • (Real.log ∘ support K) +
      (-(q-n-1)) • (Real.log ∘ r K) := by
  funext x
  have hh := support_pos h0 x
  have hr := radius_pos hK h0 x
  have h : support K x ^ (p-1) * r K x ^ ((n:ℝ)+1-q) = (K.gaussCurvature x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (he x)
  change Real.log (support K x ^ (n + 2) / K.gaussCurvature x) = _
  rw [div_eq_mul_inv,← h,Real.log_mul (pow_ne_zero _ hh.ne')
      (mul_ne_zero (Real.rpow_pos_of_pos hh _).ne' (Real.rpow_pos_of_pos hr _).ne'),
    Real.log_mul (Real.rpow_pos_of_pos hh _).ne' (Real.rpow_pos_of_pos hr _).ne',
    Real.log_pow,Real.log_rpow hh,Real.log_rpow hr]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Nat.cast_add,Nat.cast_ofNat]
  ring

private theorem gradient_support_inner (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    ⟪barGrad (Real.log ∘ support K) x,support K x • X K x⟫_ℝ = ‖G K x‖^2 := by
  have hg : ⟪G K x,X K x⟫_ℝ = ‖G K x‖^2 := by
    conv_lhs => rhs; rw [show X K x = G K x + support K x • x.val from
      (sub_add_cancel _ _).symm]
    rw [inner_add_right,real_inner_smul_right,G_tangent hK x,mul_zero,
      add_zero,real_inner_self_eq_norm_sq]
  have hs := (support_c2 hK).mdifferentiable (by simp) x
  have hd : mgradient (𝓡 n) (Real.log ∘ support K) x =
      (support K x)⁻¹ • mgradient (𝓡 n) (support K) x := mgradient_log hs
  rw [barGrad,hd,map_smul,Submodule.coe_smul,real_inner_smul_left,real_inner_smul_right,
    inv_mul_cancel_left₀ (support_pos h0 x).ne']
  rw [G_eq hK] at hg ⊢
  exact hg

theorem power_inner (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q) (x : Sph n) :
    ⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ =
      ((n:ℝ)+1+p) * ‖G K x‖^2 -
      (q-n-1) * ⟪barGrad (Real.log ∘ r K) x,support K x • X K x⟫_ℝ := by
  have hh : MDifferentiable (𝓡 n) 𝓘(ℝ) (Real.log ∘ support K) :=
    ((support_c2 hK).log fun y => (support_pos h0 y).ne').mdifferentiable (by simp)
  have hr : MDifferentiable (𝓡 n) 𝓘(ℝ) (Real.log ∘ r K) :=
    ((radius_c2 hK h0).log fun y => (radius_pos hK h0 y).ne').mdifferentiable (by simp)
  have ha := gradient_support_inner hK h0 x
  rw [power_log_ratio hK h0 he]
  unfold barGrad at ha ⊢
  rw [mgradient_add (hh.const_smul _) (hr.const_smul _),Pi.add_apply,mgradient_smul,
    mgradient_smul,Pi.smul_apply,Pi.smul_apply,map_add,map_smul,map_smul,
    Submodule.coe_add,Submodule.coe_smul,Submodule.coe_smul,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,ha,neg_mul,← sub_eq_add_neg]

private theorem continuous_gradient_ambient {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) : Continuous (barGrad f) := by
  suffices h : Continuous (fun x => (barGrad f x).ofLp) from
    (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp h
  refine continuous_pi fun i => ?_
  let e : Euc n := EuclideanSpace.single i 1
  refine (continuous_inner_mgradient hf ((contMDiff_height_sphere e).of_le (by simp))).congr
    fun x => ?_
  rw [← barGrad_inner]
  simp [e]

private theorem log_power_derivative (a : ℝ) {s : ℝ} (hs : 0 < s) :
    s * deriv (Real.log ∘ fun z : ℝ => z ^ a) s = a := by
  have h : HasDerivAt (Real.log ∘ fun z : ℝ => z ^ a) (a * s⁻¹) s := by
    refine ((Real.hasDerivAt_log hs.ne').const_mul a).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with z hz
    exact Real.log_rpow hz a
  rw [h.deriv,mul_comm a,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]

/-- The first inequality on page 5 in the proof of Theorem 1.1.
At this stage the coefficient α(α + 1) still has arbitrary sign. -/
theorem power_inequality (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q)
    (hr : RadialInequality K 2) :
    let a := q - (n:ℝ) - 1
    ((n:ℝ)+1+p) * (∫ x, r K x ^ (2*a) * ‖G K x‖^2 * coneVolumeDensity K x ∂area n) ≤
      a * (a+1) * (∫ x, r K x ^ (2*a) *
        ⟪barGrad (Real.log ∘ r K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x ∂area n) +
      (n:ℝ) * ‖∫ x, (r K x ^ a * coneVolumeDensity K x) • X K x ∂area n‖^2 /
        coneVolumeTotal K := by
  intro a
  let φ := fun s : ℝ => s ^ a
  have hd : ContDiffOn ℝ 2 φ (Ioi 0) := fun _ h =>
    (Real.contDiffAt_rpow_const (n := 2) (p := a) (Or.inl (ne_of_gt h))).contDiffWithinAt
  have hp (s : ℝ) (hs : 0 < s) : 0 < φ s := Real.rpow_pos_of_pos hs a
  let H := fun x => ⟪barGrad (Real.log ∘ r K) x,support K x • X K x⟫_ℝ
  let W := fun x => r K x ^ (2*a)
  let U := fun x => W x * ‖G K x‖^2 * coneVolumeDensity K x
  let V := fun x => W x * H x * coneVolumeDensity K x
  have hl : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (Real.log ∘ r K) :=
    ((radius_c2 hK h0).of_le one_le_two).log (fun y => (radius_pos hK h0 y).ne')
  have ch : Continuous H :=
    (continuous_gradient_ambient hl).inner ((support_c2 hK).continuous.smul (X_cont hK))
  have cw : Continuous W := (radius_c2 hK h0).continuous.rpow_const
    (fun x => Or.inl (radius_pos hK h0 x).ne')
  have iu : Integrable U (area n) :=
    integrable_of_continuous_toSphere ((cw.mul ((G_cont hK).norm.pow 2)).mul
      (continuous_coneVolumeDensity hK.isC2Plus))
  have iv : Integrable V (area n) :=
    integrable_of_continuous_toSphere ((cw.mul ch).mul (continuous_coneVolumeDensity hK.isC2Plus))
  have id (x : Sph n) :
      φ (r K x) ^ 2 *
        (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ -
          (r K x * deriv (Real.log ∘ φ) (r K x)) ^ 2 * H x) * coneVolumeDensity K x =
        ((n:ℝ)+1+p) * U x - a * (a+1) * V x := by
    have hh := radius_pos hK h0 x
    have hh' : φ (r K x) ^ 2 = W x := by
      unfold W φ
      rw [two_mul,Real.rpow_add hh,pow_two]
    have hg : ⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ =
        ((n:ℝ)+1+p) * ‖G K x‖^2 - a * H x := power_inner hK h0 he x
    rw [hh',hg,show r K x * deriv (Real.log ∘ φ) (r K x) = a from log_power_derivative _ hh]
    unfold U V
    ring
  have hi := hr hd hp
  rw [integral_congr_ae (.of_forall id), integral_sub (iu.const_mul _) (iv.const_mul _),
    integral_const_mul,integral_const_mul] at hi
  exact sub_le_iff_le_add'.mp hi

/-- Equation (3.4). The factor α(α + 1) is nonpositive when n ≤ q ≤ n + 1.
The inner product in the remaining integral is nonnegative by the
principal direction computation in Lemma 3.3. -/
theorem eq_3_4_of_radial (_hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (he : Equation K p q)
    (hq : (n:ℝ) ≤ q ∧ q ≤ n+1) (hr : RadialInequality K 2) :
    let a := q - (n:ℝ) - 1
    ((n:ℝ)+1+p) * (∫ x, r K x ^ (2*a) * ‖G K x‖^2 * coneVolumeDensity K x ∂area n) ≤
      (n:ℝ) * ‖∫ x, (r K x ^ a * coneVolumeDensity K x) • X K x ∂area n‖^2 /
        coneVolumeTotal K := by
  intro a
  have ha : a * (a+1) ≤ 0 := by
    unfold a
    apply mul_nonpos_of_nonpos_of_nonneg <;> linarith
  refine (power_inequality hK h0 he hr).trans
    (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg ha ?_))
  apply integral_nonneg
  intro x
  exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (radius_pos hK h0 x) _).le
    (radial_nonneg hK h0 x)) (coneVolumeDensity_pos hK.isC2Plus h0 x).le

end IsotropicDual
