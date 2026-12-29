import IsotropicDual.Geometry

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

private theorem val_ne_zero (x : Sph n) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)

theorem position_vector_c2 (hK : K.IsSmoothStrictlyConvex) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Euc n) 2 (X K) := by
  intro x
  have hh : ContDiffAt ℝ ∞ K.innerSupportFun x.val :=
    hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (val_ne_zero x))
  have hd : ContDiffAt ℝ 2 (gradient K.innerSupportFun) x.val :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      x.val (hh.fderiv_right (m := 2) (by simp))
  exact hd.contMDiffAt.comp x (contMDiff_coe_sphere x)

theorem radius_c2 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (r K) := by
  intro x
  have hx : X K x ≠ 0 := norm_pos_iff.mp (radius_pos hK h0 x)
  exact (contDiffAt_norm ℝ hx).contMDiffAt.comp x (position_vector_c2 hK x)

/-- Differentiating r² = ⟨X,X⟩ in a tangent direction gives twice
the derivative of the component of X in the fixed direction X(x). -/
theorem radius_sq_gradient (hK : K.IsSmoothStrictlyConvex) (x : Sph n) :
    mgradient (𝓡 n) (fun y => r K y ^ 2) x =
      (2:ℝ) • mgradient (𝓡 n) (position K (X K x)) x := by
  have hx := (position_vector_c2 hK).mdifferentiable (by norm_num) x
  have hh : DifferentiableAt ℝ (fun z : Euc n => ‖z‖^2) (X K x) :=
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt
  have he : position K (X K x) = fun y => innerSL ℝ (X K x) (X K y) :=
    funext fun y => real_inner_comm _ _
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left,he,(innerSL ℝ (X K x)).inner_mgradient_comp hx v,inner_mgradient]
  change mvfderiv (𝓡 n) ((fun z : Euc n => ‖z‖^2) ∘ X K) x v = _
  rw [mvfderiv_comp_apply_of_differentiableAt hh hx,fderiv_norm_sq_apply]
  simp

set_option maxHeartbeats 400000 in
theorem radius_gradient (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    r K x • mgradient (𝓡 n) (r K) x =
      mgradient (𝓡 n) (position K (X K x)) x := by
  have h := radius_sq_gradient hK x
  have hr := (radius_c2 hK h0).mdifferentiable (by norm_num) x
  have hs : HasDerivAt (fun z : ℝ => z^2) (2 * r K x) (r K x) := by
    simpa using hasDerivAt_pow 2 (r K x)
  have hh : mgradient (𝓡 n) (fun y => r K y ^ 2) x =
      (2 * r K x) • mgradient (𝓡 n) (r K) x :=
    mgradient_comp_hasDerivAt hs hr
  rw [hh,mul_smul] at h
  exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) h

theorem radius_log_gradient (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    r K x ^ 2 • mgradient (𝓡 n) (Real.log ∘ r K) x =
      mgradient (𝓡 n) (position K (X K x)) x := by
  have hr := (radius_c2 hK h0).mdifferentiable (by norm_num) x
  rw [Function.comp_def,mgradient_log hr,pow_two,smul_smul,mul_assoc,
    mul_inv_cancel₀ (radius_pos hK h0 x).ne',mul_one,radius_gradient hK h0]

theorem radial_chain (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) (hp : ∀ s : ℝ, 0 < s → 0 < φ s)
    (x : Sph n) :
    mgradient (𝓡 n) (Real.log ∘ (φ ∘ r K)) x =
      (r K x * deriv (Real.log ∘ φ) (r K x)) • mgradient (𝓡 n) (Real.log ∘ r K) x := by
  have h := radius_pos hK h0 x
  have hd := (hφ.contDiffAt (isOpen_Ioi.mem_nhds h)).differentiableAt one_ne_zero
  have hl : DifferentiableAt ℝ (Real.log ∘ φ) (r K x) := hd.log (hp _ h).ne'
  have hr := (radius_c2 hK h0).mdifferentiable (by norm_num) x
  rw [← Function.comp_assoc,mgradient_comp_deriv hl hr]
  have hg : mgradient (𝓡 n) (Real.log ∘ r K) x = (r K x)⁻¹ • mgradient (𝓡 n) (r K) x :=
    mgradient_log hr
  rw [hg,smul_smul,mul_comm (r K x),mul_assoc,mul_inv_cancel₀ h.ne',mul_one]

/-- The round orthonormal principal frame and the corresponding radii of
curvature used in Theorem 3.1 and Lemma 3.3. -/
structure RadialFrame (K : ConvexBody (Euc n)) (x : Sph n) where
  v : OrthonormalBasis (Fin n) ℝ (ℝ ∙ x.val)ᗮ
  l : Fin n → ℝ
  eigen : ∀ i, tangentialHessian K.innerSupportFun x.val (v i) = l i • v i
  pos : ∀ i, 0 < l i

theorem radial_frame (hK : K.IsSmoothStrictlyConvex) (x : Sph n) :
    Nonempty (RadialFrame K x) := by
  have hd : Module.finrank ℝ (ℝ ∙ x.val)ᗮ = n :=
    finrank_orth_span_sphere (Nat.le_add_left 1 n) x
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1 (val_ne_zero x)
  let v := hs.eigenvectorBasis hd
  let l := hs.eigenvalues hd
  have he (i) : tangentialHessian K.innerSupportFun x.val (v i) = l i • v i := by
    simp [v,l]
  refine ⟨⟨v,l,he,?_⟩⟩
  intro i
  have hh := hK.isC2Plus.tangentialHessian_pos x (v.orthonormal.ne_zero i)
  rwa [he,real_inner_smul_left,real_inner_self_eq_norm_sq,v.orthonormal.1 i,one_pow,mul_one] at hh

namespace RadialFrame
variable {x : Sph n} (B : RadialFrame K x)

def e (i : Fin n) : (ℝ ∙ x.val)ᗮ := √(support K x / B.l i) • B.v i

/-- The diagonalization of the energy in the frame eᵢ = √(h/λᵢ) vᵢ.
We obtain the coefficients of the cofactor from A cof(A) = det(A) I. -/
theorem energy_sum (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f : Sph n → ℝ) :
    energy K f f x =
      (∑ i, ⟪barGrad f x,(B.e i).val⟫_ℝ^2) * coneVolumeDensity K x := by
  let A := tangentialHessian K.innerSupportFun x.val
  let T := LinearMap.newtonTensor n A
  let W := sphereTangentEquiv x (mgradient (𝓡 n) f x)
  have hs : A.IsSymmetric :=
    tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1 (val_ne_zero x)
  have hd : Module.finrank ℝ (ℝ ∙ x.val)ᗮ = n :=
    finrank_orth_span_sphere (Nat.le_add_left 1 n) x
  have he : A.comp T = LinearMap.det A • LinearMap.id := by
    simpa only [hd] using hs.comp_newtonTensor_finrank
  have h (i) : ⟪T W,B.v i⟫_ℝ = LinearMap.det A * ⟪W,B.v i⟫_ℝ / B.l i := by
    have hh := hs (T W) (B.v i)
    rw [← LinearMap.comp_apply,he,LinearMap.smul_apply,LinearMap.id_apply,
      real_inner_smul_left,show A (B.v i) = _ from B.eigen i,real_inner_smul_right] at hh
    rw [eq_div_iff (B.pos i).ne',mul_comm,hh]
  rw [coneVolumeDensity_eq_mul_principalRadiiSymm_top,principalRadiiSymm_top]
  change support K x ^ 2 * ⟪T W,W⟫_ℝ =
    (∑ i, ⟪W,B.e i⟫_ℝ^2) * (support K x * LinearMap.det A)
  rw [← B.v.sum_inner_mul_inner,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,real_inner_comm W (B.v i),e,real_inner_smul_right,mul_pow,
    Real.sq_sqrt (div_nonneg (support_pos h0 x).le (B.pos i).le)]
  ring

/-- The component of the spherical gradient of log r along vᵢ. -/
theorem radial_projection (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (i : Fin n) :
    r K x ^ 2 * ⟪barGrad (Real.log ∘ r K) x,(B.v i).val⟫_ℝ =
      B.l i * ⟪(B.v i).val,X K x⟫_ℝ := by
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1 (val_ne_zero x)
  let W := sphereTangentEquiv x (mgradient (𝓡 n) (Real.log ∘ r K) x)
  have he : r K x ^ 2 • W = tangentialHessian K.innerSupportFun x.val
      ((ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto (X K x)) := by
    rw [show W = _ from rfl,← map_smul,radius_log_gradient hK h0]
    exact sphereTangentEquiv_mgradient_inner_gradient_eq hK.isC2Plus _ _
  change r K x ^ 2 * ⟪W,B.v i⟫_ℝ = _
  rw [← real_inner_smul_left,he,hs _ _,B.eigen,real_inner_smul_right,
    real_inner_comm (B.v i) _,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem radial_sum (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    r K x ^ 2 * ⟪barGrad (Real.log ∘ r K) x,support K x • X K x⟫_ℝ =
      ∑ i, support K x * B.l i * ⟪(B.v i).val,X K x⟫_ℝ^2 := by
  let W := sphereTangentEquiv x (mgradient (𝓡 n) (Real.log ∘ r K) x)
  rw [real_inner_smul_right]
  change r K x ^ 2 * (support K x * ⟪W.val,X K x⟫_ℝ) = _
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left W,
    ← B.v.sum_inner_mul_inner,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have h : r K x ^ 2 * ⟪W,B.v i⟫_ℝ = _ := B.radial_projection hK h0 i
  linear_combination support K x * ⟪(B.v i).val,X K x⟫_ℝ * h

/-- The first equality in the proof of Lemma 3.3, evaluated in the
centro-affine orthonormal directions. -/
theorem derivative (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) (hp : ∀ s : ℝ, 0 < s → 0 < φ s)
    (i : Fin n) :
    ⟪barGrad (Real.log ∘ (φ ∘ r K)) x,(B.e i).val⟫_ℝ =
      deriv (Real.log ∘ φ) (r K x) / r K x * √(support K x * B.l i) *
        ⟪(B.v i).val,X K x⟫_ℝ := by
  have hr := radius_pos hK h0 x
  have hl := B.pos i
  have hh := support_pos h0 x
  have hc : √(support K x * B.l i) = √(support K x / B.l i) * B.l i := by
    conv_rhs => rhs; rw [← Real.sqrt_sq hl.le]
    rw [← Real.sqrt_mul (div_pos hh hl).le]
    congr 1
    field_simp
  have h := B.radial_projection hK h0 i
  have h' := (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr ((mul_comm _ _).trans h)
  rw [barGrad,radial_chain hK h0 hφ hp,map_smul,Submodule.coe_smul_of_tower,
    real_inner_smul_left,e,Submodule.coe_smul_of_tower,real_inner_smul_right]
  unfold barGrad at h'
  rw [h',hc]
  field_simp
end RadialFrame

theorem radial_nonneg (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    0 ≤ ⟪barGrad (Real.log ∘ r K) x,support K x • X K x⟫_ℝ := by
  obtain ⟨B⟩ := radial_frame hK x
  apply nonneg_of_mul_nonneg_right _ (pow_pos (radius_pos hK h0 x) 2)
  rw [B.radial_sum hK h0]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_pos (support_pos h0 x) (B.pos i)).le (sq_nonneg _)

/-- The energy identity in Lemma 3.3, including the cone-volume density. -/
theorem radial_energy (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) (hp : ∀ s : ℝ, 0 < s → 0 < φ s)
    (x : Sph n) :
    r K x ^ 2 * energy K (Real.log ∘ (φ ∘ r K)) (Real.log ∘ (φ ∘ r K)) x =
      (r K x * deriv (Real.log ∘ φ) (r K x)) ^ 2 *
        ⟪barGrad (Real.log ∘ r K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x := by
  obtain ⟨B⟩ := radial_frame hK x
  have hr := radius_pos hK h0 x
  rw [B.energy_sum hK h0,mul_pow,← mul_assoc,mul_comm (r K x ^ 2) (_ ^ 2),
    mul_assoc (_ ^ 2) (r K x ^ 2),B.radial_sum hK h0]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.derivative hK h0 hφ hp,mul_pow,mul_pow,
    Real.sq_sqrt (mul_pos (support_pos h0 x) (B.pos i)).le]
  field_simp

end IsotropicDual
