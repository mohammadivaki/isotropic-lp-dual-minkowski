import IsotropicDual.Position
import IsotropicDual.Parallel
import IsotropicDual.Dual
import IsotropicDual.LocalBM

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

private theorem trace_unit_ne_zero (x : Sph n) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)

/-- The differential at the center of the hemisphere chart is the identity
in round tangent coordinates. -/
theorem chart_differential {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (x : Sph n) (u : GaussPlane x) :
    fderiv ℝ (f ∘ gaussChart x) 0 u =
      mvfderiv (𝓡 n) f x ((sphereTangentEquiv x).symm u) := by
  obtain ⟨F,hF,rfl⟩ := radial_extension hf
  have hd := (hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (trace_unit_ne_zero x))).differentiableAt one_ne_zero
  have hD : HasFDerivAt F (fderiv ℝ F x.val) (gaussChart x 0).val := by
    rw [gaussChart_zero]
    exact hd.hasFDerivAt
  have he := hD.comp (f := fun z ↦ (gaussChart x z).val) 0 (gaussChart_derivative x)
  rw [mvfderiv_comp_coe_sphere hd,mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply,← coe_sphereTangentEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply,inner_gradient_left,Function.comp_assoc]
  exact DFunLike.congr_fun he.fderiv u

private theorem chart_differentiable {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (x : Sph n) : DifferentiableAt ℝ (f ∘ gaussChart x) 0 := by
  obtain ⟨F,hF,rfl⟩ := radial_extension hf
  have hd := (hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (trace_unit_ne_zero x))).differentiableAt one_ne_zero
  rw [← gaussChart_zero x] at hd
  exact hd.comp (f := fun z ↦ (gaussChart x z).val) 0 (gaussChart_derivative x).differentiableAt

private theorem subtract_last_column (v : Fin n → Euc n) (y : Euc n) (a : Fin n → ℝ) :
    ambientDet n (Fin.snoc (α := fun _ ↦ Euc n) (fun i ↦ v i - a i • y) y) =
      ambientDet n (Fin.snoc (α := fun _ ↦ Euc n) v y) := by
  let V (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then v i - a i • y else v i
  let M (s : Finset (Fin n)) := Fin.snoc (α := fun _ ↦ Euc n) (V s) y
  suffices hh : ∀ s, ambientDet n (M s) = ambientDet n (M ∅) by
    simpa [M,V] using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    have hv : V (insert i s) = Function.update (V s) i (V s i - a i • y) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [V,hi]
      · simp [V,hj]
    have hm : M (insert i s) = Function.update (M s) i.castSucc
        (M s i.castSucc - a i • M s (Fin.last n)) := by
      unfold M
      rw [hv,Fin.snoc_update,Fin.snoc_last,Fin.snoc_castSucc]
    rw [hm, AlternatingMap.map_update_sub, Function.update_eq_self,
      AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _
        (Fin.castSucc_ne_last i), smul_zero,sub_zero,ih]


private def traceProj (y : Sph n) (u : Euc n) : GaussPlane y :=
  ⟨u - ⟪u,y.val⟫_ℝ • y.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (by rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere y,one_pow,mul_one,sub_self])⟩

private theorem round_project (x : Sph n) (z : GaussPlane x) (v : Fin n → GaussPlane x) :
    roundGaussForm (gaussChart x z) (fun i ↦ traceProj (gaussChart x z) (v i).val) =
      ‖x.val + z.val‖⁻¹ * roundGaussForm x v := by
  let y := gaussChart x z
  let V := (GaussPlane x).subtype ∘ v
  let M := Fin.snoc (α := fun _ ↦ Euc n) V x.val
  refine (subtract_last_column V y.val (fun i ↦ ⟪(v i).val,y.val⟫_ℝ)).trans ?_
  have hz : ambientDet n (Fin.snoc (α := fun _ ↦ Euc n) V z.val) = 0 := by
    let A := (ambientDet n).compLinearMap (GaussPlane x).subtype
    let B : Fin (n+1) → GaussPlane x := Fin.snoc v z
    have hh : ¬ LinearIndependent ℝ B := by
      intro hi
      have hc := hi.fintype_card_le_finrank
      rw [Fintype.card_fin,gauss_dimension] at hc
      exact Nat.not_succ_le_self n hc
    have h := A.map_linearDependent B hh
    change ambientDet n ((GaussPlane x).subtype ∘ Fin.snoc v z) = 0 at h
    rw [Fin.comp_snoc] at h
    exact h
  have h := (ambientDet n).map_update_smul M (Fin.last n) ‖x.val + z.val‖⁻¹ (x.val + z.val)
  rw [AlternatingMap.map_update_add] at h
  unfold M at h
  rw [Fin.update_snoc_last, Fin.update_snoc_last, Fin.update_snoc_last,hz,add_zero] at h
  exact h


private theorem trace_dX (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (z u : GaussPlane x) :
    fderiv ℝ (localX K x) z u = fderiv ℝ (localX K (gaussChart x z)) 0
      (‖x.val + z.val‖⁻¹ • traceProj (gaussChart x z) u.val) := by
  let y := gaussChart x z
  let a := ‖x.val + z.val‖
  have ha : 0 < a := norm_pos_iff.mpr (gauss_add_ne_zero x z)
  have he : x.val + z.val = a • y.val := (smul_inv_smul₀ ha.ne' _).symm
  have hs := fderiv_gradient_smul_of_pos (isC2Plus_iff.mp hK.isC2Plus).1
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (trace_unit_ne_zero y) ha
  have hz := fderiv_gradient_self (isC2Plus_iff.mp hK.isC2Plus).1
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (trace_unit_ne_zero y)
  rw [localX_derivative hK,localX_derivative hK,Submodule.coe_zero,add_zero]
  change fderiv ℝ (gradient K.innerSupportFun) (x.val + z.val) u.val =
    fderiv ℝ (gradient K.innerSupportFun) y.val
      (a⁻¹ • (u.val - ⟪u.val,y.val⟫_ℝ • y.val))
  rw [he,hs,smul_apply,map_smul,map_sub,map_smul,hz,smul_zero,sub_zero]


/-- Pulling V back to the hemisphere chart introduces the round Jacobian
‖x + z‖^{−(n+1)}. -/
theorem gaussVolume_chart (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (z : GaussPlane x) (v : Fin n → GaussPlane x) :
    gaussVolume K x z v = coneVolumeDensity K (gaussChart x z) *
      (‖x.val + z.val‖⁻¹ ^ (n + 1)) * roundGaussForm x v := by
  let y := gaussChart x z
  let c := ‖x.val + z.val‖⁻¹
  let V (i : Fin n) := traceProj y (v i).val
  have hv : fderiv ℝ (localX K x) z ∘ v =
      fderiv ℝ (localX K y) 0 ∘ (fun i ↦ c • V i) :=
    funext fun i ↦ trace_dX hK x z (v i)
  have hx : localX K x z = localX K y 0 := by
    rw [← X_gaussChart hK,← X_gaussChart hK y,gaussChart_zero]
  have he : gaussVolume K x z v = gaussVolume K y 0 (fun i ↦ c • V i) := by
    rw [gaussVolume,hv,hx,gaussVolume]
  have hr : roundGaussForm y V = c * roundGaussForm x v := round_project x z v
  rw [he,gaussVolume_eq_coneVolume hK,AlternatingMap.map_smul_univ _ (fun _ ↦ c) V,
    Finset.prod_const, Finset.card_univ,Fintype.card_fin, smul_eq_mul,hr]
  change _ = coneVolumeDensity K y * c ^ (n + 1) * _
  ring


private theorem trace_jacobian (x : Sph n) :
    HasFDerivAt (fun z : GaussPlane x ↦ ‖x.val + z.val‖⁻¹ ^ (n + 1))
      (0 : GaussPlane x →L[ℝ] ℝ) 0 := by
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
  simpa only [smul_zero] using! hi.pow (n+1)


private theorem trace_density (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (u : GaussPlane x) (v : Fin n → GaussPlane x) :
    fderiv ℝ (fun z ↦ gaussVolume K x z v) 0 u =
      fderiv ℝ (coneVolumeDensity K ∘ gaussChart x) 0 u * roundGaussForm x v := by
  let D := coneVolumeDensity K ∘ gaussChart x
  have hd : DifferentiableAt ℝ D 0 := chart_differentiable (density_c1 hK) x
  have hm := (hd.hasFDerivAt.mul (trace_jacobian x)).mul_const (roundGaussForm x v)
  have he := DFunLike.congr_fun hm.fderiv u
  simp only [Submodule.coe_zero,add_zero,norm_eq_of_mem_sphere x,
    inv_one,one_pow,smul_zero,zero_add,one_smul,smul_apply,smul_eq_mul] at he
  simp_rw [gaussVolume_chart hK]
  exact he.trans (mul_comm _ _)

private theorem round_volume_update (x : Sph n)
    (v : OrthonormalBasis (Fin n) ℝ (GaussPlane x)) (i : Fin n) (u : GaussPlane x) :
    roundGaussForm x (Function.update v i u) = ⟪v i,u⟫_ℝ * roundGaussForm x v := by
  conv_lhs => rw [← v.sum_repr u,AlternatingMap.map_update_sum]
  rw [Finset.sum_eq_single i]
  · rw [AlternatingMap.map_update_smul,Function.update_eq_self,
      OrthonormalBasis.repr_apply_apply,smul_eq_mul]
  · intro j _ hj
    rw [AlternatingMap.map_update_smul,AlternatingMap.map_update_self _ _ hj.symm,smul_zero]
  · simp


/-- The trace of Γ follows by differentiating the parallel volume in
the hemisphere chart at its center. -/
theorem gaussGamma_trace (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u : GaussPlane x)
    (v : OrthonormalBasis (Fin n) ℝ (GaussPlane x)) :
    ∑ i, ⟪v i,gaussGamma K x u (v i)⟫_ℝ =
      mvfderiv (𝓡 n) (Real.log ∘ coneVolumeDensity K) x ((sphereTangentEquiv x).symm u) := by
  have he := sub_eq_zero.mp (eq_2_3 hK h0 x u v)
  rw [trace_density hK,chart_differential (density_c1 hK)] at he
  simp_rw [gaussVolume_eq_coneVolume hK,round_volume_update x v] at he
  rw [← Finset.mul_sum,← Finset.sum_mul,← mul_assoc] at he
  have hn : roundGaussForm x v ≠ 0 := abs_ne_zero.mp ((roundGaussForm_abs x v).trans_ne one_ne_zero)
  have hc := mul_right_cancel₀ hn he
  rw [← inner_mgradient,Function.comp_def,mgradient_log ((density_c1 hK).mdifferentiable
    one_ne_zero x), real_inner_smul_left,inner_mgradient,hc,
    inv_mul_cancel_left₀ (coneVolumeDensity_pos hK.isC2Plus h0 x).ne']


private theorem trace_H (hK : K.IsSmoothStrictlyConvex) (x : Sph n) (u : GaussPlane x) :
    fderiv ℝ (chartH K x) 0 u =
      mvfderiv (𝓡 n) (support K) x ((sphereTangentEquiv x).symm u) := by
  have hd := (hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (trace_unit_ne_zero x))).differentiableAt (by simp)
  have he : HasFDerivAt K.innerSupportFun (fderiv ℝ K.innerSupportFun x.val)
      (chartRay x 0) := by
    simpa [chartRay] using! hd.hasFDerivAt
  have ha : HasFDerivAt (chartRay x) (GaussPlane x).subtypeL 0 :=
    (GaussPlane x).subtypeL.hasFDerivAt.const_add x.val
  change _ = mvfderiv (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x _
  rw [mvfderiv_comp_coe_sphere hd,mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply,← coe_sphereTangentEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply,inner_gradient_left,chartH,(he.comp 0 ha).fderiv]
  rfl


theorem dualGamma_trace (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (u : GaussPlane x)
    (v : OrthonormalBasis (Fin n) ℝ (GaussPlane x)) :
    ∑ i, ⟪v i,dualGamma K x u (v i)⟫_ℝ =
      -((n+1 : ℝ) * mvfderiv (𝓡 n) (Real.log ∘ support K) x ((sphereTangentEquiv x).symm u)) := by
  let L := fderiv ℝ (chartH K x) 0
  have he : ∑ i, L (v i) / support K x * ⟪v i,u⟫_ℝ = L u / support K x := by
    have hh := congrArg L (v.sum_repr u)
    simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,smul_eq_mul] at hh
    rw [← hh, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  change ∑ i, ⟪v i,-((L u / support K x) • v i + (L (v i) / support K x) • u)⟫_ℝ = _
  simp only [inner_neg_right,inner_add_right,real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite,ite_true,mul_one,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he]
  unfold L
  rw [← inner_mgradient, Function.comp_def,mgradient_log ((support_c2 hK).mdifferentiable
    (by simp) x),real_inner_smul_left,inner_mgradient,trace_H hK]
  ring


private theorem trace_chart_metric (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (z u v : GaussPlane x) :
    chartMetric K x z u v = (chartH K x z)⁻¹ * ⟪fderiv ℝ (localX K x) z u,v.val⟫_ℝ := by
  have ha : HasFDerivAt (chartRay x) (GaussPlane x).subtypeL z :=
    (GaussPlane x).subtypeL.hasFDerivAt.const_add x.val
  have hd : DifferentiableAt ℝ (chartH K x) z := by
    have hh := (hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (gauss_add_ne_zero x z))).differentiableAt (by simp)
    exact hh.comp (f := chartRay x) z ha.differentiableAt
  have hi := hd.inv (chartH_pos h0 x z).ne'
  change ⟪_,fderiv ℝ ((chartH K x)⁻¹ • chartRay x) z v⟫_ℝ = _
  rw [fderiv_smul hi ha.differentiableAt,ha.fderiv]
  change ⟪_,(chartH K x z)⁻¹ • v.val + fderiv ℝ (chartH K x)⁻¹ z v •
    (x.val + z.val)⟫_ℝ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    localX_tangent hK,mul_zero,add_zero]

theorem chartMetric_symm (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (z u v : GaussPlane x) :
    chartMetric K x z u v = chartMetric K x z v u := by
  rw [trace_chart_metric hK h0,trace_chart_metric hK h0,localX_derivative hK,
    localX_derivative hK,inner_fderiv_gradient_symm (isC2Plus_iff.mp hK.isC2Plus).1
      (gauss_add_ne_zero x z),real_inner_comm]


private theorem trace_g_symm (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (u v : GaussPlane x) :
    gaussMetric K x u v = gaussMetric K x v u := by
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK.isC2Plus).1
    (trace_unit_ne_zero x)
  rw [gaussMetric,gaussMetric,hs u v,real_inner_comm]

private theorem trace_g_sub (K : ConvexBody (Euc n))
    (x : Sph n) (u v w : GaussPlane x) :
    gaussMetric K x (u - v) w = gaussMetric K x u w - gaussMetric K x v w := by
  rw [gaussMetric,gaussMetric,gaussMetric,map_sub,inner_sub_left,sub_div]

/-- Conjugacy and torsion-freeness give the symmetry of the cubic tensor. -/
theorem Q_cubic (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u v w : GaussPlane x) :
    gaussMetric K x (dualGamma K x u v - gaussGamma K x u v) w =
      gaussMetric K x (dualGamma K x w u - gaussGamma K x w u) v := by
  have hh (a b : GaussPlane x) := dual_conjugacy hK h0 x u
    (V := fun _ ↦ a) (W := fun _ ↦ b) (differentiableAt_const _) (differentiableAt_const _)
  have he := hh v w
  simp_rw [chartMetric_symm hK h0 x _ v w] at he
  rw [hh w v] at he
  simp [gaussConnection,dualConnection] at he
  rw [trace_g_symm hK x w,trace_g_symm hK x v] at he
  rw [trace_g_sub,trace_g_sub,dualGamma_symm K x w,gaussGamma_symm hK x w]
  linarith only [he]


private theorem trace_Q_smul (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (u v : GaussPlane x) (c : ℝ) :
    dualGamma K x u (c • v) - gaussGamma K x u (c • v) =
      c • (dualGamma K x u v - gaussGamma K x u v) := by
  have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (localX K x) z v) 0 :=
    (((localX_c2 hK x 0).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have he : gaussSecond K x u (c • v) = c • gaussSecond K x u v := by
    have hh : (fun z ↦ fderiv ℝ (localX K x) z (c • v)) =
        c • (fun z ↦ fderiv ℝ (localX K x) z v) :=
      funext fun z ↦ map_smul _ _ _
    rw [gaussSecond,hh,fderiv_const_smul hd]
    rfl
  have hg : gaussMetric K x u (c • v) = c * gaussMetric K x u v := by
    rw [gaussMetric,gaussMetric,real_inner_smul_right,mul_div_assoc]
  have hΓ : gaussGamma K x u (c • v) = c • gaussGamma K x u v := by
    dsimp only [gaussGamma]
    rw [he,hg,mul_smul,← smul_add,map_smul,map_smul,smul_comm]
  rw [hΓ,smul_sub,dualGamma,dualGamma,map_smul,smul_eq_mul,mul_div_assoc,
    smul_neg,smul_add,mul_smul,smul_comm]


private theorem trace_Q_diagonal (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n)
    (u : GaussPlane x) (i : Fin n) :
    gaussMetric K x (dualGamma K x (gaussFrame hK x i) (gaussFrame hK x i) -
      gaussGamma K x (gaussFrame hK x i) (gaussFrame hK x i)) u =
        ⟪principalBasis hK x i,dualGamma K x u (principalBasis hK x i)⟫_ℝ -
        ⟪principalBasis hK x i,gaussGamma K x u (principalBasis hK x i)⟫_ℝ := by
  have hh := support_pos h0 x
  have hl := principalRadius_pos hK x i
  rw [Q_cubic hK h0,trace_g_symm hK,gaussFrame,trace_Q_smul hK,
    gaussMetric,map_smul,principalBasis_apply,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,mul_left_comm (principalRadius hK x i),← mul_assoc,← sq,
    Real.sq_sqrt (div_pos hh hl).le,inner_sub_right]
  field_simp


private theorem trace_Q_pair (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u : GaussPlane x) :
    gaussMetric K x (∑ i, (dualGamma K x (gaussFrame hK x i) (gaussFrame hK x i) -
      gaussGamma K x (gaussFrame hK x i) (gaussFrame hK x i))) u =
        -mvfderiv (𝓡 n) (logRatio K) x ((sphereTangentEquiv x).symm u) := by
  have hs (v : Fin n → GaussPlane x) :
      gaussMetric K x (∑ i, v i) u = ∑ i, gaussMetric K x (v i) u := by
    simp only [gaussMetric,map_sum,sum_inner,Finset.sum_div]
  have hd : MDifferentiable (𝓡 n) 𝓘(ℝ) (Real.log ∘ coneVolumeDensity K) :=
    ((density_c1 hK).log fun y => (coneVolumeDensity_pos hK.isC2Plus h0 y).ne').mdifferentiable one_ne_zero
  have hh : MDifferentiable (𝓡 n) 𝓘(ℝ) (Real.log ∘ support K) :=
    ((support_c2 hK).log fun y => (support_pos h0 y).ne').mdifferentiable (by simp)
  rw [hs]
  simp_rw [trace_Q_diagonal hK h0]
  rw [Finset.sum_sub_distrib,dualGamma_trace hK,gaussGamma_trace hK h0,log_ratio_eq hK h0,
    ← inner_mgradient,← inner_mgradient,← inner_mgradient,mgradient_add hd (hh.const_smul _),
    Pi.add_apply,mgradient_smul,Pi.smul_apply,inner_add_left,real_inner_smul_left]
  ring


/-- The trace of Q = ∇* − ∇ in §2.2, just before (2.4). -/
theorem trace_Q (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) :
    (∑ i, (dualGamma K x (gaussFrame hK x i) (gaussFrame hK x i) -
      gaussGamma K x (gaussFrame hK x i) (gaussFrame hK x i))) =
        -(sphereTangentEquiv x (centroGrad K (logRatio K) x)) := by
  let U := ∑ i, (dualGamma K x (gaussFrame hK x i) (gaussFrame hK x i) -
      gaussGamma K x (gaussFrame hK x i) (gaussFrame hK x i))
  let V := -(sphereTangentEquiv x (centroGrad K (logRatio K) x))
  have hz (u : GaussPlane x) : gaussMetric K x (U - V) u = 0 := by
    rw [trace_g_sub]
    unfold U V
    rw [trace_Q_pair hK h0]
    have hn (w : GaussPlane x) : gaussMetric K x (-w) u = -gaussMetric K x w u := by
      rw [gaussMetric,gaussMetric,map_neg,inner_neg_left,neg_div]
    rw [hn,gaussMetric_eq,LinearIsometryEquiv.symm_apply_apply,centroGrad_spec hK h0,sub_self]
  apply sub_eq_zero.mp
  by_contra hne
  exact (div_pos (hK.isC2Plus.tangentialHessian_pos x hne) (support_pos h0 x)).ne'
    (hz (U - V))

end IsotropicDual
