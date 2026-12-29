import IsotropicDual.Gauss

/-!
# The parallel volume form in (2.3)

The last column of the determinant is the position X. Its derivative
is tangent. In the first n columns, the normal part of (2.2) repeats
the last column. Only the covariant derivatives remain.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

def ambientDet (n : ℕ) : Euc n [⋀^Fin (n+1)]→ₗ[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.det

private def continuousDet (n : ℕ) : Euc n [⋀^Fin (n+1)]→L[ℝ] ℝ := by
  refine (ambientDet n).mkContinuous 1 ?_
  intro v
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hh := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl] at hh
  rw [Real.norm_eq_abs,one_mul]
  exact hh

private theorem det_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Fin (n+1) → E → Euc n} {z : E} (hg : ∀ i, DifferentiableAt ℝ (g i) z)
    (u : E) :
    fderiv ℝ (fun y ↦ ambientDet n (fun i ↦ g i y)) z u =
      ∑ i, ambientDet n (Function.update (fun j ↦ g j z) i (fderiv ℝ (g i) z u)) := by
  have he := fderiv_continuousAlternatingMap_apply_apply
    (differentiableAt_const (continuousDet n)) hg u
  rw [fderiv_const_apply] at he
  change _ = (0:ℝ) + _ at he
  rw [zero_add] at he
  exact he

private theorem det_tangent (x : Sph n) (v : Fin n → GaussPlane x) (w : GaussPlane x) :
    ambientDet n (Fin.snoc (α := fun _ ↦ Euc n) ((GaussPlane x).subtype ∘ v) w.val) = 0 := by
  let f := (ambientDet n).compLinearMap (GaussPlane x).subtype
  let V : Fin (n+1) → GaussPlane x := Fin.snoc v w
  have hh : ¬ LinearIndependent ℝ V := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,gauss_dimension] at hc
    exact Nat.not_succ_le_self n hc
  have h := f.map_linearDependent V hh
  change ambientDet n ((GaussPlane x).subtype ∘ Fin.snoc v w) = 0 at h
  rw [Fin.comp_snoc] at h
  exact h

/-- Volume form V evaluated on vectors represented by their coordinate
components at z in the hemisphere chart centered at x. -/
def gaussVolume (K : ConvexBody (Euc n)) (x : Sph n) (z : GaussPlane x)
    (v : Fin n → GaussPlane x) : ℝ :=
  ambientDet n (Fin.snoc (α := fun _ ↦ Euc n) (fderiv ℝ (localX K x) z ∘ v) (localX K x z))

private theorem last_column (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (u : GaussPlane x) (v : Fin n → GaussPlane x) :
    ambientDet n (Fin.snoc (α := fun _ ↦ Euc n)
      (fderiv ℝ (localX K x) 0 ∘ v) (fderiv ℝ (localX K x) 0 u)) = 0 := by
  have hh : fderiv ℝ (localX K x) 0 ∘ v =
      (GaussPlane x).subtype ∘ (tangentialHessian K.innerSupportFun x.val ∘ v) :=
    funext fun i ↦ localX_derivative_zero hK x (v i)
  rw [hh,localX_derivative_zero hK]
  exact det_tangent x _ _

private theorem tangent_column (K : ConvexBody (Euc n)) (x : Sph n)
    (v : Fin n → GaussPlane x) (i : Fin n) (w : GaussPlane x) (a : ℝ) :
    let M := Fin.snoc (α := fun _ ↦ Euc n) (fderiv ℝ (localX K x) 0 ∘ v) (localX K x 0)
    ambientDet n (Function.update M i.castSucc
      (fderiv ℝ (localX K x) 0 w - a • X K x)) =
      gaussVolume K x 0 (Function.update v i w) := by
  intro M
  have hm : M (Fin.last n) = X K x := by
    unfold M
    rw [Fin.snoc_last]
    simp [localX,X]
  have hz : ambientDet n (Function.update M i.castSucc (X K x)) = 0 := by
    rw [← hm]
    exact (ambientDet n).map_update_self M (Fin.castSucc_ne_last i)
  rw [AlternatingMap.map_update_sub,AlternatingMap.map_update_smul,hz,smul_zero,sub_zero,
    gaussVolume,Function.comp_update,Fin.snoc_update]

/-- Equation (2.3) on arbitrary differentiable fields. Differentiating V
in direction u gives the sum of V with each field replaced in turn by
its covariant derivative. -/
theorem volume_parallel (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u : GaussPlane x)
    {V : Fin n → GaussPlane x → GaussPlane x} (hV : ∀ i, DifferentiableAt ℝ (V i) 0) :
    fderiv ℝ (fun z ↦ gaussVolume K x z (fun i ↦ V i z)) 0 u =
      ∑ i, gaussVolume K x 0 (Function.update (fun j ↦ V j 0) i (gaussConnection K x u (V i))) := by
  let col : Fin (n+1) → GaussPlane x → Euc n := fun i z ↦
    Fin.snoc (α := fun _ ↦ Euc n) (fderiv ℝ (localX K x) z ∘ fun j ↦ V j z) (localX K x z) i
  have hc : col (Fin.last n) = localX K x := funext fun _ ↦ Fin.snoc_last _ _
  have ht (i : Fin n) : col i.castSucc = fun z ↦ fderiv ℝ (localX K x) z (V i z) :=
    funext fun _ ↦ Fin.snoc_castSucc _ _ _
  have hd : ∀ i, DifferentiableAt ℝ (col i) 0 := by
    refine Fin.lastCases ?_ ?_
    · rw [hc]
      exact (localX_c2 hK x _).differentiableAt (by simp)
    · intro i
      rw [ht]
      exact (((localX_c2 hK x 0).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).clm_apply (hV i)
  have he := det_derivative hd u
  rw [Fin.sum_univ_castSucc,hc] at he
  let v := fun i ↦ V i 0
  have hM : (fun i ↦ col i 0) = Fin.snoc (α := fun _ ↦ Euc n)
      (fderiv ℝ (localX K x) 0 ∘ v) (localX K x 0) := rfl
  rw [hM,Fin.update_snoc_last,last_column hK,add_zero] at he
  refine he.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [ht,eq_2_2_field hK h0 x u (hV i)]
  exact tangent_column K x v i _ _

/-- In particular, the covariant derivative of the volume form is zero
on all constant coordinate fields. -/
theorem eq_2_3 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n) (u : GaussPlane x)
    (v : Fin n → GaussPlane x) :
    fderiv ℝ (fun z ↦ gaussVolume K x z v) 0 u -
      ∑ i, gaussVolume K x 0 (Function.update v i (gaussGamma K x u (v i))) = 0 := by
  apply sub_eq_zero.mpr
  simpa [gaussConnection] using!
    volume_parallel hK h0 x u (V := fun i _ ↦ v i) (fun i ↦ differentiableAt_const _)

/-- The round volume form with the radial vector in the last column. -/
def roundGaussForm (x : Sph n) : GaussPlane x [⋀^Fin n]→ₗ[ℝ] ℝ where
  toFun v := ambientDet n (Fin.snoc (α := fun _ ↦ Euc n) ((GaussPlane x).subtype ∘ v) x.val)
  map_update_add' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro inst v i y z
    have hi : inst = d := Subsingleton.elim _ _
    subst inst
    simp only [Function.comp_update, Fin.snoc_update, map_add, AlternatingMap.map_update_add]
  map_update_smul' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro inst v i a y
    have hi : inst = d := Subsingleton.elim _ _
    subst inst
    simp only [Function.comp_update, Fin.snoc_update, map_smul, AlternatingMap.map_update_smul,
      RingHom.id_apply]
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    refine (ambientDet n).map_eq_zero_of_eq _ (i := i.castSucc) (j := j.castSucc) ?_
      (fun hh ↦ hne (Fin.castSucc_injective _ hh))
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc,Function.comp_apply,Function.comp_apply,hij]

theorem roundGaussForm_comp (x : Sph n) (A : GaussPlane x →ₗ[ℝ] GaussPlane x)
    (v : Fin n → GaussPlane x) :
    roundGaussForm x (A ∘ v) = LinearMap.det A * roundGaussForm x v := by
  let b := Module.finBasisOfFinrankEq ℝ (GaussPlane x) (gauss_dimension x)
  rw [(roundGaussForm x).eq_smul_basis_det b,smul_apply,
    smul_apply,b.det_comp,smul_eq_mul,smul_eq_mul]
  ring

private theorem last_position (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (v : Fin n → GaussPlane x) :
    ambientDet n (Fin.snoc (α := fun _ ↦ Euc n) ((GaussPlane x).subtype ∘ v) (X K x)) =
      support K x * roundGaussForm x v := by
  let W : GaussPlane x :=
    ⟨G K x,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (G_tangent hK x)⟩
  let M := Fin.snoc (α := fun _ ↦ Euc n) ((GaussPlane x).subtype ∘ v) x.val
  have he : X K x = support K x • x.val + W.val := by
    change X K x = support K x • x.val + (X K x - support K x • x.val)
    abel
  have h := (ambientDet n).map_update_add M (Fin.last n) (support K x • x.val) W.val
  rw [AlternatingMap.map_update_smul] at h
  unfold M at h
  simp only [Fin.update_snoc_last,det_tangent x v W,add_zero,smul_eq_mul] at h
  rw [he]
  exact h

/-- At the center of the chart V = h det(A[h]) dμ. -/
theorem gaussVolume_density (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (v : Fin n → GaussPlane x) :
    gaussVolume K x 0 v = support K x * LinearMap.det (tangentialHessian K.innerSupportFun x.val)
      * roundGaussForm x v := by
  have hX : localX K x 0 = X K x := by rw [← X_gaussChart hK,gaussChart_zero]
  have hh : fderiv ℝ (localX K x) 0 ∘ v =
      (GaussPlane x).subtype ∘ (tangentialHessian K.innerSupportFun x.val ∘ v) :=
    funext fun i ↦ localX_derivative_zero hK x (v i)
  rw [gaussVolume,hh,hX,last_position hK,roundGaussForm_comp,mul_assoc]

theorem gaussVolume_eq_coneVolume (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (v : Fin n → GaussPlane x) :
    gaussVolume K x 0 v = coneVolumeDensity K x * roundGaussForm x v := by
  rw [gaussVolume_density hK,coneVolumeDensity_eq_mul_principalRadiiSymm_top,principalRadiiSymm_top]
  rfl

/-- On a round orthonormal frame the determinant gives the orientation sign. -/
theorem roundGaussForm_abs (x : Sph n) (v : OrthonormalBasis (Fin n) ℝ (GaussPlane x)) :
    |roundGaussForm x v| = 1 := by
  let B : Fin (n+1) → Euc n :=
    Fin.snoc (α := fun _ ↦ Euc n) ((GaussPlane x).subtype ∘ v) x.val
  have hc (i : Fin n) : B i.castSucc = (v i).val := Fin.snoc_castSucc _ _ _
  have hl : B (Fin.last n) = x.val := Fin.snoc_last _ _
  have ho : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    refine Fin.lastCases ?_ ?_
    · refine Fin.lastCases ?_ ?_
      · rw [hl,ite_eq_left rfl,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere x,one_pow]
      · intro j
        rw [hl,hc,ite_eq_right (Fin.castSucc_ne_last j).symm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v j).property
    · intro i
      refine Fin.lastCases ?_ ?_
      · rw [hc,hl,ite_eq_right (Fin.castSucc_ne_last i)]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (v i).property
      · intro j
        simp only [hc,Fin.castSucc_inj]
        exact v.inner_eq_ite i j
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have he := b.toBasis.orientation.abs_volumeForm_apply_of_pairwise_orthogonal ho.2
  rw [b.toBasis.orientation.volumeForm_robust b rfl] at he
  change |b.toBasis.det B| = 1
  simpa only [ho.1,Finset.prod_const_one] using he

theorem gaussVolume_abs (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (x : Sph n)
    (v : OrthonormalBasis (Fin n) ℝ (GaussPlane x)) :
    |gaussVolume K x 0 v| = coneVolumeDensity K x := by
  rw [gaussVolume_eq_coneVolume hK,abs_mul,roundGaussForm_abs x v,mul_one,
    abs_of_pos (coneVolumeDensity_pos hK.isC2Plus h0 x)]

theorem gaussVolume_oriented (hK : K.IsSmoothStrictlyConvex)
    (x : Sph n) (v : OrthonormalBasis (Fin n) ℝ (GaussPlane x))
    (hv : 0 < roundGaussForm x v) :
    gaussVolume K x 0 v =
      support K x * LinearMap.det (tangentialHessian K.innerSupportFun x.val) := by
  have he := roundGaussForm_abs x v
  rw [abs_of_pos hv] at he
  rw [gaussVolume_density hK,he,mul_one]

end IsotropicDual
