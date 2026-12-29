import IsotropicDual.Metric

/-!
# The Gauss equation and its trace

At x use the coordinates z ↦ (x + z)/‖x + z‖ on the open hemisphere.
The inverse Gauss map is Y(z) = Dh(x + z). Differentiating the orthogonality
of dY(v) and x + z gives the normal component in (2.2).
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

abbrev GaussPlane (x : Sph n) := (ℝ ∙ x.val)ᗮ

private theorem gauss_ne_zero (x : Sph n) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)

theorem gauss_add_ne_zero (x : Sph n) (z : GaussPlane x) : x.val + z.val ≠ 0 := by
  intro he
  have hh : ⟪x.val + z.val,x.val⟫_ℝ = 0 := by rw [he,inner_zero_left]
  rw [inner_add_left,Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere x,one_pow,add_zero] at hh
  exact one_ne_zero hh

def gaussChart (x : Sph n) (z : GaussPlane x) : Sph n :=
  ⟨‖x.val + z.val‖⁻¹ • (x.val + z.val), mem_sphere_zero_iff_norm.mpr (by
    have hh := norm_pos_iff.mpr (gauss_add_ne_zero x z)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne'])⟩

theorem gaussChart_zero (x : Sph n) : gaussChart x 0 = x := by
  apply Subtype.ext
  change ‖x.val + 0‖⁻¹ • (x.val + 0) = x.val
  rw [add_zero,norm_eq_of_mem_sphere x, inv_one,one_smul]

theorem gaussChart_derivative (x : Sph n) :
    HasFDerivAt (fun z ↦ (gaussChart x z).val) (GaussPlane x).subtypeL 0 := by
  let R : GaussPlane x → Euc n := fun z ↦ x.val + z.val
  have hR : R 0 = x.val := add_zero _
  have hd : HasFDerivAt R (GaussPlane x).subtypeL 0 :=
    (GaussPlane x).subtypeL.hasFDerivAt.const_add x.val
  have he : HasFDerivAt (fun z ↦ ‖R z‖ ^ 2) (0 : GaussPlane x →L[ℝ] ℝ) 0 := by
    refine hd.norm_sq.congr_fderiv ?_
    have ht : (innerSL ℝ (R 0)).comp (GaussPlane x).subtypeL = 0 := by
      rw [hR]
      exact ContinuousLinearMap.ext fun v ↦
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
    rw [ht,smul_zero]
  have h1 : ‖R 0‖ = 1 := by rw [hR,norm_eq_of_mem_sphere x]
  have hs : HasFDerivAt (fun z ↦ ‖R z‖) (0 : GaussPlane x →L[ℝ] ℝ) 0 := by
    have hh := (Real.hasDerivAt_sqrt one_ne_zero).comp_hasFDerivAt_of_eq 0 he (by simp [h1])
    simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hh
  have hi := (hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0)).comp_hasFDerivAt_of_eq 0 hs h1.symm
  change HasFDerivAt (fun z ↦ ‖R z‖⁻¹ • R z) _ 0
  simpa [Function.comp_def,h1] using! hi.smul hd

def localX (K : ConvexBody (Euc n)) (x : Sph n) (z : GaussPlane x) :=
  gradient K.innerSupportFun (x.val + z.val)

theorem X_gaussChart (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (z : GaussPlane x) : X K (gaussChart x z) = localX K x z :=
  gradient_smul_of_pos (isC2Plus_iff.mp hK.isC2Plus).1
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (gauss_add_ne_zero x z)
    (inv_pos.mpr (norm_pos_iff.mpr (gauss_add_ne_zero x z)))

private theorem gauss_gradient_c2 (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (z : GaussPlane x) :
    ContDiffAt ℝ 2 (gradient K.innerSupportFun) (x.val + z.val) := by
  have hh : ContDiffAt ℝ ∞ K.innerSupportFun (x.val + z.val) :=
    hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gauss_add_ne_zero x z))
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    _ (hh.fderiv_right (m := 2) (by simp))

theorem localX_c2 (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (z : GaussPlane x) : ContDiffAt ℝ 2 (localX K x) z :=
  (gauss_gradient_c2 hK x z).comp z (contDiffAt_const.add (GaussPlane x).subtypeL.contDiff.contDiffAt)

theorem localX_derivative (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (z v : GaussPlane x) :
    fderiv ℝ (localX K x) z v = fderiv ℝ (gradient K.innerSupportFun) (x.val + z.val) v.val := by
  have ha : HasFDerivAt (fun y : GaussPlane x ↦ x.val + y.val) (GaussPlane x).subtypeL z :=
    (GaussPlane x).subtypeL.hasFDerivAt.const_add x.val
  have hh := ((gauss_gradient_c2 hK x z).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hh.comp z ha).fderiv v

theorem localX_derivative_zero (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (v : GaussPlane x) :
    fderiv ℝ (localX K x) 0 v = (tangentialHessian K.innerSupportFun x.val v : Euc n) := by
  rw [localX_derivative hK, Submodule.coe_zero,add_zero]
  exact (coe_tangentialHessian_eq (isC2Plus_iff.mp hK.isC2Plus).1
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (gauss_ne_zero x) v).symm

theorem localX_tangent (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (z v : GaussPlane x) :
    ⟪fderiv ℝ (localX K x) z v,x.val + z.val⟫_ℝ = 0 := by
  have hh := (isC2Plus_iff.mp hK.isC2Plus).1
  rw [localX_derivative hK, inner_fderiv_gradient_symm hh (gauss_add_ne_zero x z),
    fderiv_gradient_self hh (fun y _ hc ↦ K.innerSupportFun_smul_of_nonneg y hc)
      (gauss_add_ne_zero x z),inner_zero_right]

/-- Metric coefficients in the chart centered at x. -/
def gaussMetric (K : ConvexBody (Euc n)) (x : Sph n) (u v : GaussPlane x) :=
  ⟪tangentialHessian K.innerSupportFun x.val u,v⟫_ℝ / support K x

theorem gaussMetric_eq (K : ConvexBody (Euc n)) (x : Sph n) (u v : GaussPlane x) :
    gaussMetric K x u v =
      centroMetric K x ((sphereTangentEquiv x).symm u) ((sphereTangentEquiv x).symm v) := by
  simp only [gaussMetric,centroMetric,LinearIsometryEquiv.apply_symm_apply]

def gaussSecond (K : ConvexBody (Euc n)) (x : Sph n) (u v : GaussPlane x) :=
  fderiv ℝ (fun z ↦ fderiv ℝ (localX K x) z v) 0 u

private theorem gauss_differentiable (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (v : GaussPlane x) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ (localX K x) z v) 0 :=
  (((localX_c2 hK x 0).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const _)

theorem gauss_normal (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (u v : GaussPlane x) :
    ⟪gaussSecond K x u v,x.val⟫_ℝ +
      ⟪tangentialHessian K.innerSupportFun x.val u,v⟫_ℝ = 0 := by
  have ha : HasFDerivAt (fun y : GaussPlane x ↦ x.val + y.val) (GaussPlane x).subtypeL 0 :=
    (GaussPlane x).subtypeL.hasFDerivAt.const_add x.val
  have hh := (gauss_differentiable hK x v).hasFDerivAt.inner ℝ ha
  have hz : (fun z : GaussPlane x ↦ (0:ℝ)) =ᶠ[𝓝 0]
      (fun z ↦ ⟪fderiv ℝ (localX K x) z v,x.val + z.val⟫_ℝ) :=
    .of_forall fun z ↦ (localX_tangent hK x z v).symm
  have he := DFunLike.congr_fun ((hh.congr_of_eventuallyEq hz).unique
    (hasFDerivAt_const (0:ℝ) (0:GaussPlane x))) u
  simp only [ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,Submodule.subtypeL_apply,
    Submodule.coe_zero,add_zero,localX_derivative_zero hK] at he
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1 (gauss_ne_zero x)
  rw [hs u v,real_inner_comm (tangentialHessian K.innerSupportFun x.val v) u,add_comm]
  exact he

/-- The Christoffel symbols in the hemisphere coordinates. We invert dX
on the tangent plane by its cofactor. -/
def gaussGamma (K : ConvexBody (Euc n)) (x : Sph n) (u v : GaussPlane x) : GaussPlane x :=
  let A := tangentialHessian K.innerSupportFun x.val
  (LinearMap.det A)⁻¹ • LinearMap.newtonTensor n A
    ((GaussPlane x).orthogonalProjectionOnto (gaussSecond K x u v + gaussMetric K x u v • X K x))

/-- The centro-affine Gauss equation (2.2) on constant coordinate fields. -/
theorem eq_2_2 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (x : Sph n) (u v : GaussPlane x) :
    gaussSecond K x u v =
      fderiv ℝ (localX K x) 0 (gaussGamma K x u v) - gaussMetric K x u v • X K x := by
  let W := gaussSecond K x u v + gaussMetric K x u v • X K x
  have hw : W ∈ GaussPlane x := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
    unfold W
    rw [inner_add_left,real_inner_smul_left,X_inner hK x,gaussMetric,
      div_mul_cancel₀ _ (support_pos h0 x).ne']
    exact gauss_normal hK x u v
  have he := A_cofactor hK x
  dsimp only at he
  rw [eq_sub_iff_add_eq,localX_derivative_zero hK]
  unfold gaussGamma
  dsimp only
  rw [map_smul,← LinearMap.comp_apply,he,LinearMap.smul_apply,LinearMap.id_apply,
    inv_smul_smul₀ (hK.isC2Plus.det_tangentialHessian_pos x).ne',
    Submodule.coe_orthogonalProjectionOnto_apply]
  exact ((GaussPlane x).starProjection_eq_self_iff.mpr hw).symm

private theorem gauss_second_eq (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (u v : GaussPlane x) :
    gaussSecond K x u v = fderiv ℝ (fderiv ℝ (localX K x)) 0 u v := by
  have hh := ((localX_c2 hK x 0).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hv := (hh.hasFDerivAt.clm_apply (hasFDerivAt_const v (0:GaussPlane x))).fderiv
  unfold gaussSecond
  rw [hv]
  simp

/-- Symmetry of the Christoffel symbols, hence absence of torsion. -/
theorem gaussGamma_symm (hK : K.IsSmoothStrictlyConvex) (x : Sph n) (u v : GaussPlane x) :
    gaussGamma K x u v = gaussGamma K x v u := by
  have hs : gaussSecond K x u v = gaussSecond K x v u := by
    rw [gauss_second_eq hK,gauss_second_eq hK]
    exact (localX_c2 hK x 0).isSymmSndFDerivAt (by simp) u v
  have hg : gaussMetric K x u v = gaussMetric K x v u := by
    unfold gaussMetric
    rw [inner_tangentialHessian_eq,inner_tangentialHessian_eq,
      inner_fderiv_gradient_symm (isC2Plus_iff.mp hK.isC2Plus).1 (gauss_ne_zero x),
      real_inner_comm]
  unfold gaussGamma
  rw [hs,hg]

/-- Covariant derivative of a vector field given by its chart components. -/
def gaussConnection (K : ConvexBody (Euc n)) (x : Sph n) (u : GaussPlane x)
    (V : GaussPlane x → GaussPlane x) : GaussPlane x :=
  fderiv ℝ V 0 u + gaussGamma K x u (V 0)

/-- Equation (2.2) for arbitrary differentiable coordinate fields. -/
theorem eq_2_2_field (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (x : Sph n) (u : GaussPlane x) {V : GaussPlane x → GaussPlane x}
    (hV : DifferentiableAt ℝ V 0) :
    fderiv ℝ (fun z ↦ fderiv ℝ (localX K x) z (V z)) 0 u =
      fderiv ℝ (localX K x) 0 (gaussConnection K x u V) -
        gaussMetric K x u (V 0) • X K x := by
  have hh := ((localX_c2 hK x 0).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hh hV]
  change fderiv ℝ (localX K x) 0 (fderiv ℝ V 0 u) +
    fderiv ℝ (fderiv ℝ (localX K x)) 0 u (V 0) = _
  rw [← gauss_second_eq hK,eq_2_2 hK h0,
    gaussConnection,map_add,add_sub_assoc]

/-- The Hessian with respect to the connection induced by X. -/
def caHess (K : ConvexBody (Euc n)) (f : Sph n → ℝ) (x : Sph n)
    (u v : GaussPlane x) : ℝ :=
  let F := f ∘ gaussChart x
  fderiv ℝ (fun z ↦ fderiv ℝ F z v) 0 u - fderiv ℝ F 0 (gaussGamma K x u v)

private theorem position_in_chart (hK : K.IsSmoothStrictlyConvex)
    (w : Euc n) (x : Sph n) (z v : GaussPlane x) :
    fderiv ℝ (position K w ∘ gaussChart x) z v =
      (innerSL ℝ w) (fderiv ℝ (localX K x) z v) := by
  have he : position K w ∘ gaussChart x = (innerSL ℝ w) ∘ localX K x := by
    funext y
    change ⟪X K (gaussChart x y),w⟫_ℝ = ⟪w,localX K x y⟫_ℝ
    rw [X_gaussChart hK,real_inner_comm]
  rw [he,fderiv_comp _ (innerSL ℝ w).differentiableAt
    ((localX_c2 hK x z).differentiableAt (by simp)),ContinuousLinearMap.fderiv]
  rfl

theorem caHess_position (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (w : Euc n)
    (x : Sph n) (u v : GaussPlane x) :
    caHess K (position K w) x u v = -gaussMetric K x u v * position K w x := by
  have hf : (fun z ↦ fderiv ℝ (position K w ∘ gaussChart x) z v) =
      (innerSL ℝ w) ∘ fun z ↦ fderiv ℝ (localX K x) z v :=
    funext fun z ↦ position_in_chart hK w x z v
  unfold caHess
  dsimp only
  rw [hf,position_in_chart hK,fderiv_comp _ (innerSL ℝ w).differentiableAt
    (gauss_differentiable hK x v),ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  change ⟪w,gaussSecond K x u v⟫_ℝ - ⟪w,fderiv ℝ (localX K x) 0 (gaussGamma K x u v)⟫_ℝ =
    -gaussMetric K x u v * ⟪X K x,w⟫_ℝ
  rw [eq_2_2 hK h0,inner_sub_right,real_inner_smul_right,real_inner_comm (X K x) w]
  ring

private theorem gauss_symmetric (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) : (tangentialHessian K.innerSupportFun x.val).IsSymmetric :=
  tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1 (gauss_ne_zero x)

theorem gauss_dimension (x : Sph n) : Module.finrank ℝ (GaussPlane x) = n :=
  finrank_orth_span_sphere (Nat.le_add_left 1 n) x

/-- The round orthonormal basis vᵢ of principal directions in §3. -/
def principalBasis (hK : K.IsSmoothStrictlyConvex) (x : Sph n) :
    OrthonormalBasis (Fin n) ℝ (GaussPlane x) :=
  (gauss_symmetric hK x).eigenvectorBasis (gauss_dimension x)

/-- The principal radii λᵢ in the basis vᵢ. -/
def principalRadius (hK : K.IsSmoothStrictlyConvex) (x : Sph n) : Fin n → ℝ :=
  (gauss_symmetric hK x).eigenvalues (gauss_dimension x)

theorem principalBasis_apply (hK : K.IsSmoothStrictlyConvex) (x : Sph n) (i : Fin n) :
    tangentialHessian K.innerSupportFun x.val (principalBasis hK x i) =
      principalRadius hK x i • principalBasis hK x i :=
  (gauss_symmetric hK x).apply_eigenvectorBasis (gauss_dimension x) i

theorem principalRadius_pos (hK : K.IsSmoothStrictlyConvex) (x : Sph n) (i : Fin n) :
    0 < principalRadius hK x i := by
  have he := hK.isC2Plus.tangentialHessian_pos x ((principalBasis hK x).toBasis.ne_zero i)
  change 0 < ⟪tangentialHessian K.innerSupportFun x.val (principalBasis hK x i),
    principalBasis hK x i⟫_ℝ at he
  rwa [principalBasis_apply, real_inner_smul_left, OrthonormalBasis.inner_eq_ite,
    ite_eq_left rfl,mul_one] at he

/-- The frame eᵢ = √(h/λᵢ) vᵢ used in Theorem 3.1. -/
def gaussFrame (hK : K.IsSmoothStrictlyConvex) (x : Sph n) (i : Fin n) : GaussPlane x :=
  Real.sqrt (support K x / principalRadius hK x i) • principalBasis hK x i

theorem gaussFrame_orthonormal (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (i j : Fin n) :
    gaussMetric K x (gaussFrame hK x i) (gaussFrame hK x j) =
      if i = j then 1 else 0 := by
  have hh := support_pos h0 x
  have hl := principalRadius_pos hK x i
  rw [gaussMetric,gaussFrame,gaussFrame,map_smul,principalBasis_apply,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  split_ifs with he
  · subst j
    have hs := Real.sq_sqrt (div_pos hh hl).le
    rw [mul_one, mul_left_comm,← sq,hs]
    field_simp
  · simp

theorem gaussFrame_dX (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (i : Fin n) :
    fderiv ℝ (localX K x) 0 (gaussFrame hK x i) =
      Real.sqrt (support K x * principalRadius hK x i) • (principalBasis hK x i).val := by
  have hh := support_pos h0 x
  have hl := principalRadius_pos hK x i
  rw [localX_derivative_zero hK,gaussFrame,map_smul,principalBasis_apply,smul_smul,
    Submodule.coe_smul_of_tower]
  congr 1
  rw [Real.sqrt_div hh.le,Real.sqrt_mul hh.le,div_mul_eq_mul_div,div_eq_iff
    (Real.sqrt_pos.mpr hl).ne',mul_assoc,Real.mul_self_sqrt hl.le]

/-- The trace of the centro-affine Hessian with respect to g. -/
def caStarLaplacian (hK : K.IsSmoothStrictlyConvex) (f : Sph n → ℝ) (x : Sph n) : ℝ :=
  ∑ i, caHess K f x (gaussFrame hK x i) (gaussFrame hK x i)

/-- Taking the trace of (2.2), as in Theorem 3.1. -/
theorem caStarLaplacian_position (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (w : Euc n) (x : Sph n) :
    caStarLaplacian hK (position K w) x + (n:ℝ) * position K w x = 0 := by
  simp [caStarLaplacian,caHess_position hK h0,gaussFrame_orthonormal hK h0]

end IsotropicDual
