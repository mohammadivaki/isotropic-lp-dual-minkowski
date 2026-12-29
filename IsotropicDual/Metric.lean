import IsotropicDual.Geometry

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

open scoped RealInnerProductSpace

/-- The metric g = A[h]/h. -/
def centroMetric (K : ConvexBody (Euc n)) (x : Sph n) (u v : TangentSpace (𝓡 n) x) : ℝ :=
  ⟪tangentialHessian K.innerSupportFun x.val (sphereTangentEquiv x u),
     sphereTangentEquiv x v⟫_ℝ / support K x

/-- The inverse metric acting on df. The cofactor formula gives h A[h]⁻¹. -/
def centroGrad (K : ConvexBody (Euc n)) (f : Sph n → ℝ) (x : Sph n) :
    TangentSpace (𝓡 n) x :=
  (sphereTangentEquiv x).symm ((support K x ^ 2 / coneVolumeDensity K x) •
    LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val)
      (sphereTangentEquiv x (mgradient (𝓡 n) f x)))

theorem metric_pos (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n)
    (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) : 0 < centroMetric K x v v :=
  div_pos (hK.isC2Plus.tangentialHessian_pos x
    (by simpa only [ne_eq,map_eq_zero_iff _ (sphereTangentEquiv x).injective] using hv))
    (support_pos h0 x)

theorem inv_metric_factor (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    support K x ^ 2 / coneVolumeDensity K x *
      LinearMap.det (tangentialHessian K.innerSupportFun x.val) = support K x := by
  have ha := hK.isC2Plus.det_tangentialHessian_pos x
  have hh := support_pos h0 x
  rw [coneVolumeDensity_eq_mul_principalRadiiSymm_top,principalRadiiSymm_top]
  unfold support at *
  field_simp

theorem A_cofactor (hK : K.IsSmoothStrictlyConvex) (x : Sph n) :
    let A := tangentialHessian K.innerSupportFun x.val
    A.comp (LinearMap.newtonTensor n A) = LinearMap.det A • LinearMap.id := by
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; norm_num)
  have he := (tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1 hx).comp_newtonTensor_finrank
  have hd : Module.finrank ℝ (ℝ ∙ x.val)ᗮ = n :=
    finrank_orth_span_sphere (Nat.le_add_left 1 n) x
  rw [hd] at he
  exact he

theorem centroGrad_spec (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f : Sph n → ℝ)
    (x : Sph n) (v : TangentSpace (𝓡 n) x) :
    centroMetric K x (centroGrad K f x) v = mvfderiv (𝓡 n) f x v := by
  unfold centroMetric centroGrad
  have he := A_cofactor hK x
  dsimp only at he
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, ← LinearMap.comp_apply,he,
    LinearMap.smul_apply,LinearMap.id_apply,smul_smul,inv_metric_factor hK h0,
    real_inner_smul_left,LinearIsometryEquiv.inner_map_map,inner_mgradient,
    mul_div_cancel_left₀ _ (support_pos h0 x).ne']

theorem energy_eq (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f g : Sph n → ℝ) (x : Sph n) :
    energy K f g x = ⟪centroGrad K f x,mgradient (𝓡 n) g x⟫_ℝ * coneVolumeDensity K x := by
  rw [← (sphereTangentEquiv x).inner_map_map]
  unfold centroGrad CentroAffine.energy
  rw [LinearIsometryEquiv.apply_symm_apply,real_inner_smul_left,mul_right_comm,
    div_mul_cancel₀ _ (coneVolumeDensity_pos hK.isC2Plus h0 x).ne']
  rfl

def height (w : Euc n) (x : Sph n) := ⟪w,x.val⟫_ℝ

theorem position_grad (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (w : Euc n) :
    centroGrad K (position K w) = support K • mgradient (𝓡 n) (height w) := by
  funext x
  apply (sphereTangentEquiv x).injective
  have he := A_cofactor hK x
  dsimp only at he
  rw [LinearMap.commute_newtonTensor] at he
  have hp : sphereTangentEquiv x (mgradient (𝓡 n) (height w) x) =
      (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto w := by
    have hg : HasGradientAt (fun z : Euc n => ⟪w,z⟫_ℝ) w x.val :=
      hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ w).hasFDerivAt
    change sphereTangentEquiv x (mgradient (𝓡 n)
      ((fun z : Euc n => ⟪w,z⟫_ℝ) ∘ Subtype.val) x) = _
    rw [sphereTangentEquiv_mgradient_comp_coe hg.differentiableAt,hg.gradient]
  unfold centroGrad position
  rw [LinearIsometryEquiv.apply_symm_apply,sphereTangentEquiv_mgradient_inner_gradient_eq
    hK.isC2Plus,← LinearMap.comp_apply,he,LinearMap.smul_apply,LinearMap.id_apply,smul_smul,
    inv_metric_factor hK h0]
  change _ = (sphereTangentEquiv x) (support K x • mgradient (𝓡 n) (height w) x)
  rw [map_smul,hp]

end IsotropicDual
