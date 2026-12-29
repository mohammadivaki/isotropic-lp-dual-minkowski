import IsotropicDual.Laplacian
import PaperLib.Geometry.Convex.MixedVolume.SphericalHarmonicTrace

/-!
# Rigidity for a limit of smooth test functions

If a sequence tends to the kernel of a mixed area form, replacing one copy
of a strictly convex body by a ball preserves this property. After all
copies have been replaced, spherical harmonics identify the limit.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem mixed_tendsto_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : LinearMap.BilinForm ℝ X) (hs : Q.IsSymm) (ha : Q.IsHyperbolicForm)
    {H : X} (hp : 0 < Q H H) {F : ℕ → X}
    (hd : Tendsto (fun j => Q (F j) (F j)) atTop (𝓝 0))
    (hf : Tendsto (fun j => Q (F j) H) atTop (𝓝 0)) (G : X) :
    Tendsto (fun j => Q (F j) G) atTop (𝓝 0) := by
  have hup (Y : X) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, Q (F j) Y < ε := by
    let C := (Q Y H)^2 - Q Y Y * Q H H
    have hc : 0 ≤ C := sub_nonneg.mpr (ha.mul_self_le_sq Y hp.le)
    let t := (C + 1) / (2 * Q H H * ε)
    have ht : 0 < t := by unfold t; positivity
    have he : 2 * t * Q H H * ε = C + 1 := by unfold t; field_simp
    have htend : Tendsto (fun j => (Q Y H + t * Q (F j) H)^2 -
        (Q Y Y + t^2 * Q (F j) (F j)) * Q H H) atTop (𝓝 C) := by
      simpa only [mul_zero,add_zero,C] using
        (((tendsto_const_nhds (x := Q Y H)).add (hf.const_mul t)).pow 2).sub
          (((tendsto_const_nhds (x := Q Y Y)).add (hd.const_mul (t^2))).mul_const (Q H H))
    filter_upwards [htend.eventually (gt_mem_nhds (show C < C + 1 by linarith))] with j hj
    have h := ha.mul_self_le_sq (Y + t • F j) hp.le
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hs.eq Y (F j)] at h
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * t * Q H H by positivity)
    rw [he]
    change (Q Y H + t * Q (F j) H)^2 -
        (Q Y Y + t^2 * Q (F j) (F j)) * Q H H < C + 1 at hj
    linarith only [h,hj]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hup G ε hε,hup (-G) ε hε] with j h₁ h₂
  rw [map_neg] at h₂
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨neg_lt.mp h₂,h₁⟩

variable {n : ℕ} {K : ConvexBody (Euc n)}

private theorem sphere_ne_zero (x : Sph n) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; norm_num)

private theorem tangent_lower (hK : K.IsC2Plus) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Sph n, ∀ v : (ℝ ∙ x.val)ᗮ,
      c * ‖v‖^2 ≤ ⟪tangentialHessian K.innerSupportFun x.val v,v⟫_ℝ := by
  let T : Set (Sph n × Sph n) := {p | ⟪p.1.val,p.2.val⟫_ℝ = 0}
  have ht : IsCompact T := (isClosed_eq
    ((continuous_subtypeVal.comp continuous_fst).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp continuous_snd)) continuous_const).isCompact
  let D := fderiv ℝ (gradient K.innerSupportFun)
  have hc : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hK.1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
  have hd : Continuous (fun x : Sph n => D x.val) :=
    (hc.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl).comp_continuous
      continuous_subtypeVal sphere_ne_zero
  have hd' : Continuous (fun p : Sph n × Sph n => ⟪D p.1.val p.2.val,p.2.val⟫_ℝ) :=
    ((hd.comp continuous_fst).clm_apply (continuous_subtypeVal.comp continuous_snd)).inner
      (continuous_subtypeVal.comp continuous_snd)
  obtain ⟨c,hc,h⟩ := ht.exists_forall_le' hd'.continuousOn
    (a := 0) (fun p hp => hK.2 p.1 ⟨p.2.val,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp⟩
      (fun he => sphere_ne_zero p.2 (congrArg Subtype.val he)))
  refine ⟨c,hc,fun x v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y : Sph n := ⟨‖v‖⁻¹ • v.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),show ‖v.val‖ = ‖v‖ by rfl,
      inv_mul_cancel₀ hv'.ne'])⟩
  have hy : (x,y) ∈ T := by
    change ⟪x.val,‖v‖⁻¹ • v.val⟫_ℝ = 0
    rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property,mul_zero]
  have hxy := h (x,y) hy
  change c ≤ ⟪D x.val (‖v‖⁻¹ • v.val),‖v‖⁻¹ • v.val⟫_ℝ at hxy
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at hxy
  rw [inner_tangentialHessian_eq]
  unfold D at hxy
  field_simp at hxy
  exact hxy

/-- A strictly convex support function admits a positive ball summand. -/
private theorem ball_summand (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    ∃ (r : ℝ) (L : ConvexBody (Euc n)), 0 < r ∧ L.IsC2Plus ∧
      (0 : Euc n) ∈ interior (L : Set (Euc n)) ∧ K = L + r • closedUnitBall (Euc n) := by
  obtain ⟨c,hc,hb⟩ := tangent_lower hK
  obtain ⟨a,ha,ha'⟩ := isCompact_univ.exists_forall_le'
    (contMDiff_innerSupportFun_sphere hK).continuous.continuousOn
    (a := 0) (fun x _ => innerSupportFun_pos_of_zero_mem_interior h0 x)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hc ha)
  let B := closedUnitBall (Euc n)
  have hB := isC2Plus_closedUnitBall (n+1)
  let H : Euc n → ℝ := fun x => K.innerSupportFun x + (-r) * B.innerSupportFun x
  have hD : ContDiffOn ℝ 2 H {0}ᶜ := hK.1.add (contDiffOn_const.mul hB.1)
  have hhom (x : Euc n) (s : ℝ) (hs : 0 ≤ s) : H (s • x) = s * H x := by
    simp only [H,K.innerSupportFun_smul_of_nonneg x hs,B.innerSupportFun_smul_of_nonneg x hs]
    ring
  have hp (x : Sph n) (v : (ℝ ∙ x.val)ᗮ) (hv : v ≠ 0) :
      0 < ⟪fderiv ℝ (gradient H) x.val v.val,v.val⟫_ℝ := by
    rw [← inner_tangentialHessian_eq H x.val v v]
    unfold H
    rw [tangentialHessian_add_of_contDiffOn hK.1 (contDiffOn_const.mul hB.1) (sphere_ne_zero x),
      tangentialHessian_const_mul_of_contDiffOn hB.1 (-r) (sphere_ne_zero x),
      tangentialHessian_closedUnitBall,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith only [hb x v,mul_lt_mul_of_pos_right (lt_min_iff.mp hr').1
      (pow_pos (norm_pos_iff.mpr hv) 2)]
  have hs := subadd_of_tangentialHessian_nonneg
    (by rw [show Module.finrank ℝ (Euc n) = n+1 from finrank_euclideanSpace_fin]; omega)
    hD hhom (fun x v => by
      by_cases hv : v = 0
      · simp [hv]
      exact (hp x v hv).le)
  refine ⟨r,ofInnerSupportFun H hhom hs,hr,?_,?_,?_⟩
  · rw [isC2Plus_iff,innerSupportFun_ofInnerSupportFun]
    exact ⟨hD,hp⟩
  · rw [zero_mem_interior_iff_forall_sphere_pos,innerSupportFun_ofInnerSupportFun]
    intro x
    simp only [H,B,innerSupportFun_closedUnitBall,norm_eq_of_mem_sphere x,mul_one]
    have := ha' x (mem_univ _)
    simp only [Function.comp_apply] at this
    linarith only [this,(lt_min_iff.mp hr').2]
  · apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
    intro x
    rw [innerSupportFun_add,innerSupportFun_smul hr.le,innerSupportFun_ofInnerSupportFun]
    unfold H B
    ring

section Update

variable {d : ℕ} {A : Fin (d-2) → ConvexBody (EuclideanSpace ℝ (Fin d))}
  {P R : ConvexBody (EuclideanSpace ℝ (Fin d))}

private theorem form_pos (hd : 2 ≤ d) (hP : P.IsC2Plus)
    (hp : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (P : Set _))
    (hA : ∀ i, (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (A i : Set _)) :
    0 < mixedC2BilinForm hd A
      ⟨P.innerSupportFun,hP.innerSupportFun_mem_homogC2Submodule⟩
      ⟨P.innerSupportFun,hP.innerSupportFun_mem_homogC2Submodule⟩ := by
  rw [mixedC2BilinForm_apply_innerSupportFun hd A hP hP]
  apply mixedVolume_pos_of_nonempty_interior
  intro i
  rcases i with ⟨_ | _ | k,hi⟩
  · rw [afTuple_zero hd]; exact ⟨_,hp⟩
  · rw [afTuple_one hd]; exact ⟨_,hp⟩
  · let j : Fin (d-2) := ⟨k,by omega⟩
    rw [show (⟨k+2,hi⟩ : Fin d) = ⟨j.val+2,hi⟩ by rfl,afTuple_add_two]
    exact ⟨_,hA j⟩

private theorem update_eq (hd : 2 ≤ d) (i : Fin (d-2)) (hi : A i = P)
    (hP : P.IsC2Plus) (hR : R.IsC2Plus) (f : homogC2Submodule d) :
    mixedC2BilinForm hd (Function.update A i R) f
      ⟨P.innerSupportFun,hP.innerSupportFun_mem_homogC2Submodule⟩ =
      mixedC2BilinForm hd A f ⟨R.innerSupportFun,hR.innerSupportFun_mem_homogC2Submodule⟩ := by
  let z : Fin (d-1) := ⟨0,by omega⟩
  let j : Fin (d-1) := ⟨i.val+1,by omega⟩
  have he : consTail P (Function.update A i R) = consTail R A ∘ Equiv.swap z j := by
    funext k
    rw [Function.comp_apply]
    by_cases hk : k = z
    · rw [hk,Equiv.swap_apply_left]
      exact (consTail_zero hd _ _).trans ((consTail_add_one R A i).trans hi).symm
    by_cases hk' : k = j
    · rw [hk',Equiv.swap_apply_right]
      exact (consTail_add_one _ _ i).trans (by rw [Function.update_self,consTail_zero hd])
    rw [Equiv.swap_apply_of_ne_of_ne hk hk']
    have hv : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp only [consTail_def,hv,↓reduceDIte]
    apply Function.update_of_ne
    intro he
    exact hk' (Fin.ext (by change k.val = i.val+1; have := congrArg Fin.val he; dsimp at this; omega))
  rw [mixedC2BilinForm_apply_right_innerSupportFun hd _ f hP,
    mixedC2BilinForm_apply_right_innerSupportFun hd _ f hR,he,funMixedVolume_comp_perm]

private theorem update_decompose (hd : 2 ≤ d) (i : Fin (d-2))
    {S : ConvexBody (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r)
    (hi : A i = R + r • S) (f g : homogC2Submodule d) :
    mixedC2BilinForm hd A f g =
      mixedC2BilinForm hd (Function.update A i R) f g +
        r * mixedC2BilinForm hd (Function.update A i S) f g := by
  let j : Fin (d-1) := ⟨i.val+1,by omega⟩
  have hu (B T : ConvexBody (EuclideanSpace ℝ (Fin d))) :
      consTail B (Function.update A i T) = Function.update (consTail B A) j T := by
    funext k
    by_cases hk : k = j
    · rw [hk,Function.update_self]
      exact (consTail_add_one B _ i).trans (Function.update_self ..)
    rw [Function.update_of_ne hk]
    simp only [consTail_def]
    split_ifs with h
    · rfl
    apply Function.update_of_ne
    intro he
    exact hk (Fin.ext (by change k.val = i.val+1; have := congrArg Fin.val he; dsimp at this; omega))
  let φ := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => f.val u.val
  have hf : Continuous φ := (homogC2RestrictSphere d f).continuous
  have hev (B : ConvexBody (EuclideanSpace ℝ (Fin d))) :
      funMixedVolume φ (consTail B A) =
        funMixedVolume φ (consTail B (Function.update A i R)) +
          r * funMixedVolume φ (consTail B (Function.update A i S)) := by
    rw [hu,hu,← funMixedVolume_update_smul φ (consTail B A) j hr.le S,
      ← funMixedVolume_update_add hf,← hi,← hu,Function.update_eq_self]
  obtain ⟨L,M,_,_,hg⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.property
  simp only [mixedC2BilinForm_apply_right_sub hd _ f g L M hg]
  rw [hev L,hev M]
  ring

/-- Replace a summand by one of its factors in the mixed area form. -/
private theorem update_limit (hd : 2 ≤ d) (i : Fin (d-2))
    {S : ConvexBody (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r)
    (hP : P.IsC2Plus) (hR : R.IsC2Plus) (hS : S.IsC2Plus)
    (hp : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (P : Set _))
    (hA : ∀ i, (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (A i : Set _))
    (hR0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (R : Set _))
    (hS0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (S : Set _))
    (hi : A i = P) (hs : P = R + r • S) {F : ℕ → homogC2Submodule d}
    (hdiag : Tendsto (fun j => mixedC2BilinForm hd A (F j) (F j)) atTop (𝓝 0))
    (hcross : Tendsto (fun j => mixedC2BilinForm hd A (F j)
      ⟨P.innerSupportFun,hP.innerSupportFun_mem_homogC2Submodule⟩) atTop (𝓝 0)) :
    Tendsto (fun j => mixedC2BilinForm hd (Function.update A i S) (F j) (F j)) atTop (𝓝 0) ∧
    Tendsto (fun j => mixedC2BilinForm hd (Function.update A i S) (F j)
      ⟨P.innerSupportFun,hP.innerSupportFun_mem_homogC2Submodule⟩) atTop (𝓝 0) := by
  let H : homogC2Submodule d := ⟨P.innerSupportFun,hP.innerSupportFun_mem_homogC2Submodule⟩
  let Q (T : ConvexBody (EuclideanSpace ℝ (Fin d))) := mixedC2BilinForm hd (Function.update A i T)
  have hc {T : ConvexBody (EuclideanSpace ℝ (Fin d))} (hT : T.IsC2Plus) :
      Tendsto (fun j => Q T (F j) H) atTop (𝓝 0) := by
    simp only [Q,H,update_eq hd i hi hP hT]
    exact mixed_tendsto_zero _ (mixedC2BilinForm_isSymm hd A)
      (isHyperbolicForm_mixedC2BilinForm hd A) (form_pos hd hP hp hA) hdiag hcross _
  have hb {T : ConvexBody (EuclideanSpace ℝ (Fin d))}
      (hT : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (T : Set _)) : 0 < Q T H H := by
    refine form_pos hd hP hp fun k => ?_
    by_cases hk : k = i
    · rw [hk,Function.update_self]
      exact hT
    rw [Function.update_of_ne hk]
    exact hA k
  let b (T : ConvexBody (EuclideanSpace ℝ (Fin d))) (j : ℕ) :=
    (Q T (F j) H)^2 / Q T H H
  have hb' {T : ConvexBody (EuclideanSpace ℝ (Fin d))}
      (hT : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (T : Set _)) (j : ℕ) :
      Q T (F j) (F j) ≤ b T j :=
    (le_div_iff₀ (hb hT)).mpr
      (mixedC2BilinForm_mul_self_le_sq hd _ (F j) (hb hT).le)
  have hlim {T : ConvexBody (EuclideanSpace ℝ (Fin d))} (hT : T.IsC2Plus) :
      Tendsto (b T) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_div] using
      ((hc hT).pow 2).div_const (Q T H H)
  refine ⟨?_,hc hS⟩
  have hlow : Tendsto (fun j => (mixedC2BilinForm hd A (F j) (F j) - b R j)/r) atTop
      (𝓝 0) := by simpa only [sub_zero,zero_div] using (hdiag.sub (hlim hR)).div_const r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (hlim hS) ?_ (hb' hS0)
  intro j
  rw [div_le_iff₀ hr,update_decompose hd i hr (hi.trans hs)]
  have he := hb' hR0 j
  unfold Q at he
  linarith only [he]

end Update

private theorem limit_ball (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {F : ℕ → homogC2Submodule (n+1)}
    (hd : Tendsto (fun j => mixedC2BilinForm (show 2 ≤ n+1 by omega)
      (localAFTuple n K) (F j) (F j)) atTop (𝓝 0))
    (hf : Tendsto (fun j => mixedC2BilinForm (show 2 ≤ n+1 by omega)
      (localAFTuple n K) (F j) ⟨K.innerSupportFun,hK.innerSupportFun_mem_homogC2Submodule⟩)
        atTop (𝓝 0)) (G : homogC2Submodule (n+1)) :
    Tendsto (fun j => mixedC2BilinForm (show 2 ≤ n+1 by omega)
      (localAFTuple 1 K) (F j) G) atTop (𝓝 0) := by
  obtain ⟨r,R,hr,hR,hR0,hs⟩ := ball_summand hn hK h0
  have hn' : 2 ≤ n+1 := by omega
  let Q (k : ℕ) := mixedC2BilinForm hn' (localAFTuple k K)
  let H : homogC2Submodule (n+1) := ⟨K.innerSupportFun,hK.innerSupportFun_mem_homogC2Submodule⟩
  let L (k : ℕ) := Tendsto (fun j => Q k (F j) (F j)) atTop (𝓝 0) ∧
    Tendsto (fun j => Q k (F j) H) atTop (𝓝 0)
  have hl : L 1 := by
    refine Nat.decreasingInduction (motive := fun k _ => 1 ≤ k → L k)
      ?_ (fun _ => ⟨hd,hf⟩) (show 1 ≤ n by omega) le_rfl
    intro k hk ih hk'
    let i : Fin (n+1-2) := ⟨k-1,by omega⟩
    have hi : localAFTuple (k+1) K i = K := by
      rw [localAFTuple_apply,ite_eq_left (by dsimp [i]; omega)]
    have he : localAFTuple k K =
        Function.update (localAFTuple (k+1) K) i (closedUnitBall (Euc n)) := by
      funext j
      by_cases hj : j = i
      · rw [hj,Function.update_self,localAFTuple_apply,ite_eq_right (by dsimp [i]; omega)]
      rw [Function.update_of_ne hj,localAFTuple_apply,localAFTuple_apply]
      have hji : j.val ≠ k-1 := fun h => hj (Fin.ext h)
      split_ifs <;> first | rfl | omega
    unfold L Q
    rw [he]
    exact update_limit hn' i hr hK hR (isC2Plus_closedUnitBall (n+1)) h0
      (zero_mem_interior_localAFTuple (k+1) h0) hR0
      (zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall)
      hi hs (ih (by omega)).1 (ih (by omega)).2
  exact mixed_tendsto_zero _ (mixedC2BilinForm_isSymm hn' (localAFTuple 1 K))
    (isHyperbolicForm_mixedC2BilinForm hn' (localAFTuple 1 K))
    (form_pos hn' hK h0 (zero_mem_interior_localAFTuple 1 h0)) hl.1 hl.2 G

/-- A uniform limit in the null space of the mixed area form is linear
on the sphere. The hypotheses on the sequence use no uniform C² bound. -/
theorem local_bm_limit_linear (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {F : ℕ → homogC2Submodule (n+1)}
    {g : C(Sph n,ℝ)} (hg : Tendsto (fun j => homogC2RestrictSphere (n+1) (F j)) atTop (𝓝 g))
    (hd : Tendsto (fun j => mixedC2BilinForm (show 2 ≤ n+1 by omega)
      (localAFTuple n K) (F j) (F j)) atTop (𝓝 0))
    (hf : Tendsto (fun j => mixedC2BilinForm (show 2 ≤ n+1 by omega)
      (localAFTuple n K) (F j) ⟨K.innerSupportFun,hK.innerSupportFun_mem_homogC2Submodule⟩)
        atTop (𝓝 0)) :
    ∃ w : Euc n, ∀ x : Sph n, g x = ⟪w,x.val⟫_ℝ := by
  refine MvPolynomial.exists_inner_eq_of_integral_mul_sphericalHarmonic_eq_zero
    (Nat.le_add_left 1 n) ?_
  intro d hd' Y hY
  obtain ⟨p,hp,rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  let G : homogC2Submodule (n+1) := ⟨MvPolynomial.homogPolyExt d p,
    mem_homogC2Submodule_iff.mpr ⟨MvPolynomial.contDiffOn_homogPolyExt d p,
      fun x _ hx => MvPolynomial.homogPolyExt_smul_of_nonneg
        (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1 x hx⟩⟩
  let c := 1 - (d:ℝ) * ((d:ℝ) + ((n+1:ℕ):ℝ) - 2) / (((n+1:ℕ):ℝ) - 1)
  have hc : c ≠ 0 := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    intro he
    unfold c at he
    have ht := (eq_div_iff (by push_cast; linarith)).mp (sub_eq_zero.mp he)
    push_cast at ht
    by_cases hd0 : d = 0
    · simp [hd0] at ht
      linarith
    have hd2 : 2 ≤ (d:ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    nlinarith
  have hn' : 2 ≤ n+1 := by omega
  let Y := MvPolynomial.sphereEval p
  let I (u : C(Sph n,ℝ)) := ∫ x, u x * Y x ∂area n
  have hi : Continuous I := by
    have he : Continuous (fun p : C(Sph n,ℝ) × Sph n => p.1 p.2) := continuous_eval
    exact TauCeti.continuous_parametric_integral_of_compactSpace (area n)
      (he.mul (Y.continuous.comp continuous_snd))
  have he (j : ℕ) :
      mixedC2BilinForm hn' (localAFTuple 1 K) (F j) G =
      ((n+1:ℕ):ℝ)⁻¹ * (c * I (homogC2RestrictSphere (n+1) (F j))) := by
    rw [mixedC2BilinForm_eq_integral_of_isC2Plus hn' (isC2Plus_localAFTuple 1 hK)]
    unfold I
    rw [← integral_const_mul c]
    refine congrArg (((n+1:ℕ):ℝ)⁻¹ * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
    dsimp only [homogC2RestrictSphere_apply]
    rw [mul_left_comm c]
    refine congrArg ((F j).val x.val * ·) (Eq.trans ?_
      (MvPolynomial.mixedDiscriminant_tangentialHessian_homogPolyExt hn' hp x))
    refine congrArg LinearMap.mixedDiscriminant (funext fun k => ?_)
    have hk : (finCongr (finrank_orth_span_sphere (Nat.le_add_left 1 n) x) k).val =
        k.val := rfl
    split_ifs <;> first | rfl | omega | simp [tangentialHessian_closedUnitBall]
  have hl := limit_ball hn hK h0 hd hf G
  simp only [he] at hl
  have hz := tendsto_nhds_unique
    (((hi.tendsto g).comp hg).const_mul c |>.const_mul (((n+1:ℕ):ℝ)⁻¹)) hl
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))).resolve_left hc

end IsotropicDual
