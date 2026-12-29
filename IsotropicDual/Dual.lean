import IsotropicDual.Gauss

/-!
# The conormal and the conjugate connection in §2.2

In the coordinates of the Gauss equation, write H(z) = h(x + z). The
identity H ξ* = x + z gives the dual connection and its Gauss equation.
The same product rule applied to H f gives the formula for Hess* f.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

def dualNormal (K : ConvexBody (Euc n)) (x : Sph n) := (support K x)⁻¹ • x.val

theorem dualNormal_pair (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    ⟪X K x,dualNormal K x⟫_ℝ = 1 := by
  rw [dualNormal,real_inner_smul_right,X_inner hK,inv_mul_cancel₀ (support_pos h0 x).ne']

theorem dualNormal_orthogonal (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (v : GaussPlane x) :
    ⟪fderiv ℝ (localX K x) 0 v,dualNormal K x⟫_ℝ = 0 := by
  have he := localX_tangent hK x 0 v
  rw [Submodule.coe_zero,add_zero] at he
  rw [dualNormal,real_inner_smul_right,he,mul_zero]

theorem dualNormal_smooth (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Euc n) ∞ (dualNormal K) := by
  intro x
  have hx : x.val ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)
  have hc := hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  exact ((hc.inv (support_pos h0 x).ne').smul contDiffAt_id).contMDiffAt.comp x
    (contMDiff_coe_sphere x)

/-- The two conormal pairings determine ξ* uniquely at each point. -/
theorem dualNormal_unique (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (y : Euc n)
    (hX : ⟪X K x,y⟫_ℝ = 1) (hd : ∀ v, ⟪fderiv ℝ (localX K x) 0 v,y⟫_ℝ = 0) :
    y = dualNormal K x := by
  let d := y - dualNormal K x
  let a := ⟪d,x.val⟫_ℝ / support K x
  have hw : d - a • X K x ∈ GaussPlane x := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
    rw [inner_sub_left,real_inner_smul_left,X_inner hK]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (support_pos h0 x).ne').symm
  let A := tangentialHessian K.innerSupportFun x.val
  let v := (LinearMap.det A)⁻¹ • LinearMap.newtonTensor n A ⟨_,hw⟩
  have he : fderiv ℝ (localX K x) 0 v = d - a • X K x := by
    have hc := A_cofactor hK x
    dsimp only at hc
    unfold v A
    rw [localX_derivative_zero hK,map_smul,← LinearMap.comp_apply,hc,LinearMap.smul_apply,
      LinearMap.id_apply,inv_smul_smul₀ (hK.isC2Plus.det_tangentialHessian_pos x).ne']
  have hz : ⟪fderiv ℝ (localX K x) 0 v,d⟫_ℝ = 0 := by
    rw [show d = y - dualNormal K x from rfl,inner_sub_right,hd,dualNormal_orthogonal hK,
      sub_zero]
  have hi : ⟪X K x,d⟫_ℝ = 0 := by
    rw [show d = y - dualNormal K x from rfl,inner_sub_right,hX,dualNormal_pair hK h0,
      sub_self]
  rw [he,inner_sub_left,real_inner_smul_left,hi,mul_zero,sub_zero] at hz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

def chartRay (x : Sph n) (z : GaussPlane x) := x.val + z.val

def chartH (K : ConvexBody (Euc n)) (x : Sph n) := K.innerSupportFun ∘ chartRay x

def localDual (K : ConvexBody (Euc n)) (x : Sph n) (z : GaussPlane x) :=
  (chartH K x z)⁻¹ • chartRay x z

private theorem chartRay_derivative (x : Sph n) (z : GaussPlane x) :
    HasFDerivAt (chartRay x) (GaussPlane x).subtypeL z :=
  (GaussPlane x).subtypeL.hasFDerivAt.const_add x.val

private theorem chartRay_pull {f : Euc n → ℝ} (hf : ContDiffOn ℝ 2 f {0}ᶜ)
    (x : Sph n) : ContDiff ℝ 2 (f ∘ chartRay x) :=
  hf.comp_contDiff (contDiff_const.add (GaussPlane x).subtypeL.contDiff)
    (fun z ↦ gauss_add_ne_zero x z)

theorem chartH_pos (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (x : Sph n) (z : GaussPlane x) : 0 < chartH K x z := by
  have hh := support_pos h0 (gaussChart x z)
  have hr := norm_pos_iff.mpr (gauss_add_ne_zero x z)
  change 0 < K.innerSupportFun (‖x.val + z.val‖⁻¹ • (x.val + z.val)) at hh
  rw [K.innerSupportFun_smul_of_nonneg _ (inv_pos.mpr hr).le] at hh
  exact pos_of_mul_pos_right hh (inv_pos.mpr hr).le

theorem localDual_eq (x : Sph n) (z : GaussPlane x) :
    localDual K x z = dualNormal K (gaussChart x z) := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (gauss_add_ne_zero x z))
  change (K.innerSupportFun (x.val + z.val))⁻¹ • (x.val + z.val) =
    (K.innerSupportFun (‖x.val + z.val‖⁻¹ • (x.val + z.val)))⁻¹ •
      ‖x.val + z.val‖⁻¹ • (x.val + z.val)
  rw [K.innerSupportFun_smul_of_nonneg _ hp.le,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hp.ne',mul_one]

theorem localDual_c2 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    ContDiff ℝ 2 (localDual K x) :=
  ((chartRay_pull (isC2Plus_iff.mp hK.isC2Plus).1 x).inv
    (fun z ↦ (chartH_pos h0 x z).ne')).smul (contDiff_const.add (GaussPlane x).subtypeL.contDiff)

private theorem localDual_product (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (x : Sph n) : chartH K x • localDual K x = chartRay x := by
  funext z
  exact smul_inv_smul₀ (chartH_pos h0 x z).ne' _

private theorem ray_derivative {f : Euc n → ℝ} (hf : ContDiffOn ℝ 2 f {0}ᶜ)
    (x : Sph n) (z v : GaussPlane x) :
    fderiv ℝ (f ∘ chartRay x) z v = ⟪gradient f (chartRay x z),v.val⟫_ℝ := by
  have hd : DifferentiableAt ℝ f (chartRay x z) :=
    (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gauss_add_ne_zero x z))).differentiableAt
      (by simp)
  rw [fderiv_comp _ hd (chartRay_derivative x z).differentiableAt,
    (chartRay_derivative x z).fderiv,ContinuousLinearMap.comp_apply,inner_gradient_left]
  rfl

private theorem ray_second {f : Euc n → ℝ} (hf : ContDiffOn ℝ 2 f {0}ᶜ)
    (x : Sph n) (u v : GaussPlane x) :
    fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ chartRay x) z v) 0 u =
      ⟪tangentialHessian f x.val u,v⟫_ℝ := by
  have hh : ContDiffAt ℝ 2 f (chartRay x 0) :=
    hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gauss_add_ne_zero x 0))
  have hd : DifferentiableAt ℝ (gradient f) (chartRay x 0) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.differentiableAt.comp _
      ((hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have he : (fun z ↦ fderiv ℝ (f ∘ chartRay x) z v) =
      (innerSL ℝ v.val) ∘ (gradient f ∘ chartRay x) := by
    funext z
    rw [ray_derivative hf,real_inner_comm]
    rfl
  rw [he,fderiv_comp _ (innerSL ℝ v.val).differentiableAt
    (hd.comp _ (chartRay_derivative x 0).differentiableAt),
    fderiv_comp _ hd (chartRay_derivative x 0).differentiableAt,
    (chartRay_derivative x 0).fderiv, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,real_inner_comm,inner_tangentialHessian_eq]
  simp [chartRay]

private theorem product_first {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → ℝ} {Y : E → F} {z : E}
    (hh : DifferentiableAt ℝ h z) (hy : DifferentiableAt ℝ Y z) (v : E) :
    fderiv ℝ (h • Y) z v = h z • fderiv ℝ Y z v + fderiv ℝ h z v • Y z := by
  rw [fderiv_smul hh hy]
  rfl

private theorem product_second {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → ℝ} {Y : E → F}
    (hh : ContDiff ℝ 2 h) (hy : ContDiff ℝ 2 Y) (u v : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (h • Y) z v) 0 u =
      h 0 • fderiv ℝ (fun z ↦ fderiv ℝ Y z v) 0 u +
      fderiv ℝ h 0 u • fderiv ℝ Y 0 v +
      (fderiv ℝ h 0 v • fderiv ℝ Y 0 u +
      fderiv ℝ (fun z ↦ fderiv ℝ h z v) 0 u • Y 0) := by
  have hd := hh.differentiable (by simp)
  have he := hy.differentiable (by simp)
  have ha : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Y z v) 0 :=
    ((hy.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hb : DifferentiableAt ℝ (fun z ↦ fderiv ℝ h z v) 0 :=
    ((hh.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hf : (fun z ↦ fderiv ℝ (h • Y) z v) =
      h • (fun z ↦ fderiv ℝ Y z v) + (fun z ↦ fderiv ℝ h z v) • Y :=
    funext fun z ↦ product_first (hd z) (he z) v
  rw [hf,fderiv_add ((hd 0).smul ha) (hb.smul (he 0)), fderiv_smul (hd 0) ha,
    fderiv_smul hb (he 0)]
  rfl

/-- Christoffel symbols of the conjugate connection. -/
def dualGamma (K : ConvexBody (Euc n)) (x : Sph n) (u v : GaussPlane x) :=
  -((fderiv ℝ (chartH K x) 0 u / support K x) • v +
    (fderiv ℝ (chartH K x) 0 v / support K x) • u)

theorem dualGamma_symm (K : ConvexBody (Euc n)) (x : Sph n) (u v : GaussPlane x) :
    dualGamma K x u v = dualGamma K x v u :=
  congrArg Neg.neg (add_comm _ _)

private theorem chartH_zero (K : ConvexBody (Euc n)) (x : Sph n) :
    chartH K x 0 = support K x := by simp [chartH,chartRay,support]

private theorem dual_product_rule {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n)
    {Y : GaussPlane x → F} (hy : ContDiff ℝ 2 Y) (u v : GaussPlane x) :
    fderiv ℝ (fun z ↦ fderiv ℝ (chartH K x • Y) z v) 0 u =
      support K x • (fderiv ℝ (fun z ↦ fderiv ℝ Y z v) 0 u -
        fderiv ℝ Y 0 (dualGamma K x u v) + gaussMetric K x u v • Y 0) := by
  have hh : ContDiff ℝ 2 (chartH K x) := chartRay_pull (isC2Plus_iff.mp hK.isC2Plus).1 x
  have hd : fderiv ℝ (fun z ↦ fderiv ℝ (chartH K x) z v) 0 u =
      ⟪tangentialHessian K.innerSupportFun x.val u,v⟫_ℝ :=
    ray_second (isC2Plus_iff.mp hK.isC2Plus).1 x u v
  rw [product_second hh hy,chartH_zero,hd,dualGamma,map_neg,map_add,map_smul,map_smul,
    sub_neg_eq_add,gaussMetric]
  simp only [smul_add,smul_smul,mul_div_cancel₀ _ (support_pos h0 x).ne']
  abel

theorem localDual_derivative (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (v : GaussPlane x) :
    support K x • fderiv ℝ (localDual K x) 0 v =
      v.val - ⟪X K x,v.val⟫_ℝ • dualNormal K x := by
  have hh : ContDiff ℝ 2 (chartH K x) := chartRay_pull (isC2Plus_iff.mp hK.isC2Plus).1 x
  have he := product_first (hh.differentiable (by simp) 0)
    ((localDual_c2 hK h0 x).differentiable (by simp) 0) v
  have hd : fderiv ℝ (chartH K x) 0 v = ⟪X K x,v.val⟫_ℝ := by
    unfold chartH
    rw [ray_derivative (isC2Plus_iff.mp hK.isC2Plus).1]
    simp [chartRay,X]
  rw [localDual_product h0,(chartRay_derivative x 0).fderiv,chartH_zero,hd,
    localDual_eq,gaussChart_zero] at he
  exact eq_sub_of_add_eq he.symm

theorem dual_X_orthogonal (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (v : GaussPlane x) :
    ⟪X K x,fderiv ℝ (localDual K x) 0 v⟫_ℝ = 0 := by
  apply mul_left_cancel₀ (support_pos h0 x).ne'
  rw [mul_zero,← real_inner_smul_right,localDual_derivative hK h0,
    inner_sub_right,real_inner_smul_right,dualNormal_pair hK h0,mul_one,sub_self]

theorem dual_transversal (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    dualNormal K x ∉ Set.range (fderiv ℝ (localDual K x) 0) := by
  rintro ⟨v,hv⟩
  have hz := dual_X_orthogonal hK h0 x v
  rw [hv,dualNormal_pair hK h0] at hz
  exact one_ne_zero hz

theorem dual_metric (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u v : GaussPlane x) :
    ⟪fderiv ℝ (localX K x) 0 u,fderiv ℝ (localDual K x) 0 v⟫_ℝ = gaussMetric K x u v := by
  rw [gaussMetric,eq_div_iff (support_pos h0 x).ne',mul_comm,← real_inner_smul_right,
    localDual_derivative hK h0,inner_sub_right,real_inner_smul_right,
    dualNormal_orthogonal hK,mul_zero,sub_zero,localX_derivative_zero hK]
  rfl

theorem dual_immersion (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    Function.Injective (fderiv ℝ (localDual K x) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra hn
  have he := dual_metric hK h0 x u u
  rw [hu,inner_zero_right,gaussMetric] at he
  exact (div_pos (hK.isC2Plus.tangentialHessian_pos x hn) (support_pos h0 x)).ne he

/-- Dual Gauss equation with the same metric g = A[h]/h. -/
theorem dual_gauss (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (x : Sph n) (u v : GaussPlane x) :
    fderiv ℝ (fun z ↦ fderiv ℝ (localDual K x) z v) 0 u =
      fderiv ℝ (localDual K x) 0 (dualGamma K x u v) -
        gaussMetric K x u v • dualNormal K x := by
  have he := dual_product_rule hK h0 x (localDual_c2 hK h0 x) u v
  have hf : (fun z ↦ fderiv ℝ (chartRay x) z v) = fun _ ↦ v.val :=
    funext fun z ↦ DFunLike.congr_fun (chartRay_derivative x z).fderiv v
  rw [localDual_product h0,hf,fderiv_const_apply,localDual_eq,gaussChart_zero] at he
  have hz := (smul_eq_zero.mp he.symm).resolve_left (support_pos h0 x).ne'
  rw [eq_sub_iff_add_eq]
  apply sub_eq_zero.mp
  rw [add_sub_right_comm]
  exact hz

def dualConnection (K : ConvexBody (Euc n)) (x : Sph n) (u : GaussPlane x)
    (V : GaussPlane x → GaussPlane x) :=
  fderiv ℝ V 0 u + dualGamma K x u (V 0)

theorem dual_gauss_field (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u : GaussPlane x)
    {V : GaussPlane x → GaussPlane x} (hV : DifferentiableAt ℝ V 0) :
    fderiv ℝ (fun z ↦ fderiv ℝ (localDual K x) z (V z)) 0 u =
      fderiv ℝ (localDual K x) 0 (dualConnection K x u V) -
        gaussMetric K x u (V 0) • dualNormal K x := by
  have hd := (((localDual_c2 hK h0 x).contDiffAt (x := 0)).fderiv_right
    (m := 1) le_rfl).differentiableAt one_ne_zero
  have he := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (V 0) (0:GaussPlane x))).fderiv
  have hh := dual_gauss hK h0 x u (V 0)
  rw [he] at hh
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply] at hh
  rw [fderiv_clm_apply hd hV]
  change fderiv ℝ (localDual K x) 0 (fderiv ℝ V 0 u) +
    fderiv ℝ (fderiv ℝ (localDual K x)) 0 u (V 0) = _
  rw [hh,dualConnection,map_add,add_sub_assoc]

/-- The pullback pairing g(v,w) = ⟨dX(v),dξ*(w)⟩ in the hemisphere coordinates. -/
def chartMetric (K : ConvexBody (Euc n)) (x : Sph n) (z v w : GaussPlane x) :=
  ⟪fderiv ℝ (localX K x) z v,fderiv ℝ (localDual K x) z w⟫_ℝ

/-- The connections induced by X and ξ* are conjugate with respect to g. -/
theorem dual_conjugacy (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u : GaussPlane x)
    {V W : GaussPlane x → GaussPlane x} (hV : DifferentiableAt ℝ V 0)
    (hW : DifferentiableAt ℝ W 0) :
    fderiv ℝ (fun z ↦ chartMetric K x z (V z) (W z)) 0 u =
      gaussMetric K x (gaussConnection K x u V) (W 0) +
      gaussMetric K x (V 0) (dualConnection K x u W) := by
  have hd := (((localX_c2 hK x 0).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).clm_apply hV
  have he := ((((localDual_c2 hK h0 x).contDiffAt (x := 0)).fderiv_right
    (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply hW
  have hh := DFunLike.congr_fun (hd.hasFDerivAt.inner ℝ he.hasFDerivAt).fderiv u
  unfold chartMetric
  rw [hh,ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,
    eq_2_2_field hK h0 x u hV, dual_gauss_field hK h0 x u hW,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,dual_X_orthogonal hK h0,dualNormal_orthogonal hK,
    mul_zero,mul_zero,sub_zero,sub_zero,dual_metric hK h0,dual_metric hK h0,add_comm]

def caHessStar (K : ConvexBody (Euc n)) (f : Sph n → ℝ) (x : Sph n)
    (u v : GaussPlane x) :=
  let F := f ∘ gaussChart x
  fderiv ℝ (fun z ↦ fderiv ℝ F z v) 0 u - fderiv ℝ F 0 (dualGamma K x u v)

/-- Hess* f + f g = A[h f]/h, with the homogeneous extension of h f. -/
theorem dual_hessian (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : Sph n) (u v : GaussPlane x) :
    caHessStar K f x u v + f x * gaussMetric K x u v =
      ⟪tangentialHessian (liftH hK.isC2Plus hf).val x.val u,v⟫_ℝ / support K x := by
  let L := liftH hK.isC2Plus hf
  have he : L.val ∘ chartRay x = chartH K x • (f ∘ gaussChart x) := by
    funext z
    have hz : chartRay x z ≠ 0 := gauss_add_ne_zero x z
    unfold L
    rw [Function.comp_apply,liftH,homogC2OfSphereMul_def,dite_eq_right hz,mul_comm]
    rfl
  have hl := (mem_homogC2Submodule_iff.mp L.property).1
  have hh : ContDiff ℝ 2 (chartH K x) := chartRay_pull (isC2Plus_iff.mp hK.isC2Plus).1 x
  have hF : ContDiff ℝ 2 (f ∘ gaussChart x) := by
    have hq := (hh.inv (fun z ↦ (chartH_pos h0 x z).ne')).smul (chartRay_pull hl x)
    rw [he] at hq
    have he2 : (chartH K x)⁻¹ • (chartH K x • (f ∘ gaussChart x)) = f ∘ gaussChart x :=
      funext fun z ↦ inv_smul_smul₀ (chartH_pos h0 x z).ne' _
    rwa [he2] at hq
  have hy := dual_product_rule hK h0 x hF u v
  rw [← he,ray_second hl,Function.comp_apply,gaussChart_zero,smul_eq_mul,smul_eq_mul] at hy
  rw [eq_div_iff (support_pos h0 x).ne',mul_comm, mul_comm (f x)]
  exact hy.symm

/-- The diagonal of the inverse metric in a principal frame. -/
private theorem principal_cofactor (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (i : Fin n) (w : GaussPlane x) :
    K.gaussCurvature x * ⟪principalBasis hK x i,
      LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val) w⟫_ℝ =
      ⟪w,principalBasis hK x i⟫_ℝ / principalRadius hK x i := by
  have hx : x.val ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)
  have he := A_cofactor hK x
  dsimp only at he
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1 hx
  have ht := hs (principalBasis hK x i)
    (LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val) w)
  rw [principalBasis_apply,real_inner_smul_left,← LinearMap.comp_apply,he,
    LinearMap.smul_apply,LinearMap.id_apply,real_inner_smul_right,
    real_inner_comm w] at ht
  rw [gaussCurvature_def,eq_div_iff (principalRadius_pos hK x i).ne',mul_assoc,
    mul_comm _ (principalRadius hK x i),ht,
    inv_mul_cancel_left₀ (hK.isC2Plus.det_tangentialHessian_pos x).ne']

/-- The trace of Hess* f is the cofactor expression for Δ f used in §2.2. -/
theorem dual_hessian_trace (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : Sph n) :
    (∑ i, caHessStar K f x (gaussFrame hK x i) (gaussFrame hK x i)) =
      K.gaussCurvature x * LinearMap.trace ℝ (GaussPlane x)
        (LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val) ∘ₗ
          tangentialHessian (liftH hK.isC2Plus hf).val x.val) - (n:ℝ) * f x := by
  rw [eq_sub_iff_add_eq,LinearMap.trace_eq_sum_inner _ (principalBasis hK x),
    Finset.mul_sum,show (n:ℝ) * f x = ∑ _i : Fin n, f x by simp,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := dual_hessian hK h0 hf x (gaussFrame hK x i) (gaussFrame hK x i)
  rw [gaussFrame_orthonormal hK h0,ite_eq_left rfl,mul_one] at he
  rw [he,LinearMap.comp_apply,principal_cofactor hK,gaussFrame,map_smul,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    Real.sq_sqrt (div_pos (support_pos h0 x) (principalRadius_pos hK x i)).le]
  have hh := support_pos h0 x
  have hl := principalRadius_pos hK x i
  field_simp

end IsotropicDual
