import IsotropicDual.LocalBMRigidity

/-!
# Equality in (2.5) on C¹ test functions

We subtract the cone-volume average and approximate in C¹. The resulting
functions approach the null space of the mixed area form. Its rigidity
shows that the centered function is a conormal coordinate.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {f : Sph n → ℝ}

private theorem form_diagonal (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    mixedC2BilinForm (show 2 ≤ n+1 by omega) (localAFTuple n K)
      (liftH hK hf) (liftH hK hf) = shifted K f f / (((n+1:ℕ):ℝ) * n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [eq_div_iff (by positivity),mul_comm,shifted_as_trace hn hK hf hf]
  have h := mixedC2BilinForm_localAFTuple_eq_trace
    (show 2 ≤ n+1 by omega) (show 1 ≤ n by omega) le_rfl hK (liftH hK hf) (liftH hK hf)
  simpa only [Nat.add_sub_cancel,Nat.choose_self,Nat.cast_one,mul_one,
    liftH,coe_homogC2OfSphereMul_sphere] using! h

private theorem form_average (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    mixedC2BilinForm (show 2 ≤ n+1 by omega) (localAFTuple n K) (liftH hK hf)
      ⟨K.innerSupportFun,hK.innerSupportFun_mem_homogC2Submodule⟩ =
      (∫ x, f x * coneVolumeDensity K x ∂area n) / ((n+1:ℕ):ℝ) := by
  rw [eq_div_iff (by positivity),mul_comm]
  have h := mixedC2BilinForm_localAFTuple_right_innerSupportFun
    (show 2 ≤ n+1 by omega) (show 1 ≤ n by omega) le_rfl hK (liftH hK hf)
  simpa only [Nat.add_sub_cancel,Nat.choose_self,Nat.cast_one,mul_one,
    liftH,coe_homogC2OfSphereMul_sphere,mul_assoc,
    coneVolumeDensity_eq_mul_principalRadiiSymm_top,principalRadiiSymm_def] using! h


/-- Simultaneous approximation in the uniform norm, the mass and the
Dirichlet form. This allows us to retain equality when passing to C¹. -/
theorem local_bm_approx (hK : K.IsC2Plus) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    ∃ g : ℕ → C(Sph n,ℝ), (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) 2 (g j)) ∧
      Tendsto g atTop (𝓝 ⟨f,hf.continuous⟩) ∧
      Tendsto (fun j => shifted K (g j) (g j)) atTop (𝓝 (shifted K f f)) ∧
      Tendsto (fun j => ∫ x, g j x * coneVolumeDensity K x ∂area n) atTop
        (𝓝 (∫ x, f x * coneVolumeDensity K x ∂area n)) := by
  obtain ⟨F,hF,rfl⟩ := radial_extension hf
  let X := C(Sph n,ℝ × Euc n)
  let J (G : Euc n → ℝ) (hG : ContDiffOn ℝ 1 G {0}ᶜ) : X :=
    ⟨fun x => (G x.val,∇ G x.val),
      (hG.continuousOn.comp_continuous continuous_subtypeVal local_bm_unit_nonzero).prodMk
        ((InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp
          ((hG.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl).comp_continuous
            continuous_subtypeVal local_bm_unit_nonzero))⟩
  let T : Set X := {u | ∃ (G : Euc n → ℝ) (hG : ContDiff ℝ ∞ G),
      J G (hG.of_le (by simp)).contDiffOn = u}
  have hclos : J F hF ∈ closure T := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨G,hG,h⟩ := hF.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt
      isClosed_singleton.isOpen_compl (isCompact_sphere _ _)
      (show Metric.sphere (0 : Euc n) 1 ⊆ {0}ᶜ from fun x hx => local_bm_unit_nonzero ⟨x,hx⟩) hε
    refine ⟨_,⟨G,hG,rfl⟩,?_⟩
    rw [dist_comm,ContinuousMap.dist_lt_iff hε]
    intro x
    change dist (G x.val,∇ G x.val) (F x.val,∇ F x.val) < ε
    rw [Prod.dist_eq,max_lt_iff,gradient,gradient,LinearIsometryEquiv.dist_map,
      dist_eq_norm,dist_eq_norm]
    exact h x.val x.property
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hclos
  let R (v : X) : C(Sph n,ℝ) := ⟨fun x => (v x).1,v.continuous.fst⟩
  let A (v : X) := ∫ x, (v x).1 * (v x).1 * coneVolumeDensity K x ∂area n
  let B (v : X) := ∫ x, dirichlet K x (v x).2 ∂area n
  let M (v : X) := ∫ x, (v x).1 * coneVolumeDensity K x ∂area n
  have he : Continuous (fun p : X × Sph n => p.1 p.2) := continuous_eval
  have hw := (continuous_coneVolumeDensity hK).comp (continuous_snd (X := X))
  have hr : Continuous R := ContinuousMap.continuous_of_continuous_uncurry R he.fst
  have ha : Continuous A := TauCeti.continuous_parametric_integral_of_compactSpace (area n)
    ((he.fst.mul he.fst).mul hw)
  have hb : Continuous B := by
    let ψ : X × Sph n → Sph n × Euc n := fun p => (p.2,(p.1 p.2).2)
    have hψ : Continuous ψ := continuous_snd.prodMk he.snd
    have hh := (continuous_dirichlet hK).comp hψ
    exact TauCeti.continuous_parametric_integral_of_compactSpace (area n)
      (f := fun v : X => fun x : Sph n => dirichlet K x (v x).2) hh
  have hm : Continuous M := TauCeti.continuous_parametric_integral_of_compactSpace (area n)
    (he.fst.mul hw)
  have hRlim := (hr.tendsto (J F hF)).comp hu'
  have hMlim := (hm.tendsto (J F hF)).comp hu'
  have hLlim := ((((ha.tendsto (J F hF)).comp hu').const_mul (n:ℝ)).sub
      ((hb.tendsto (J F hF)).comp hu'))
  refine ⟨R ∘ u,?_,hRlim,?_,hMlim⟩
  · intro j
    change ContMDiff (𝓡 n) 𝓘(ℝ) 2 (R (u j))
    obtain ⟨G,hG,he⟩ := hu j
    rw [← he]
    exact (hG.of_le (by simp)).contMDiff.comp contMDiff_coe_sphere
  · have hJ (G : Euc n → ℝ) (hG : ContDiffOn ℝ 1 G {0}ᶜ) :
        (n:ℝ) * A (J G hG) - B (J G hG) =
          shifted K (G ∘ Subtype.val) (G ∘ Subtype.val) := by
      unfold shifted
      simp only [← dirichlet_restrict hG]
      rfl
    rw [← hJ F hF]
    refine hLlim.congr' (Eventually.of_forall fun j => ?_)
    change (n:ℝ) * A (u j) - B (u j) = shifted K (R (u j)) (R (u j))
    obtain ⟨G,hG,he⟩ := hu j
    rw [← he]
    exact hJ G (hG.of_le (by simp)).contDiffOn

private theorem centered_rigidity (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (hd : shifted K f f = 0) (hm : (∫ x, f x * coneVolumeDensity K x ∂area n) = 0) :
    ∃ w : Euc n, ∀ x, f x = conormal K w x := by
  obtain ⟨g,hg,hg',ha,hb⟩ := local_bm_approx hK hf
  rw [hd] at ha
  rw [hm] at hb
  let F : ℕ → homogC2Submodule (n+1) := fun j => liftH hK (hg j)
  let H : C(Sph n,ℝ) := ⟨K.innerSupportFun ∘ Subtype.val,
    (contMDiff_innerSupportFun_sphere hK).continuous⟩
  let u : C(Sph n,ℝ) := ⟨f,hf.continuous⟩
  have hu : Tendsto (fun j => homogC2RestrictSphere (n+1) (F j)) atTop (𝓝 (u * H)) := by
    refine (hg'.mul_const H).congr' (Eventually.of_forall fun j => ?_)
    ext x
    simp [F,H,liftH,coe_homogC2OfSphereMul_sphere]
  have hdiag : Tendsto (fun j => mixedC2BilinForm (show 2 ≤ n+1 by omega)
      (localAFTuple n K) (F j) (F j)) atTop (𝓝 0) := by
    simp only [F,form_diagonal hn hK]
    simpa only [zero_div] using ha.div_const (((n+1:ℕ):ℝ) * n)
  have hcross : Tendsto (fun j => mixedC2BilinForm (show 2 ≤ n+1 by omega)
      (localAFTuple n K) (F j) ⟨K.innerSupportFun,hK.innerSupportFun_mem_homogC2Submodule⟩)
        atTop (𝓝 0) := by
    simp only [F,form_average hn hK]
    simpa only [zero_div] using hb.div_const ((n+1:ℕ):ℝ)
  obtain ⟨w,hw⟩ := local_bm_limit_linear hn hK h0 hu hdiag hcross
  refine ⟨w,fun x => ?_⟩
  exact (eq_div_iff (innerSupportFun_pos_of_zero_mem_interior h0 x).ne').mpr (hw x)

private theorem shifted_const (c : ℝ) (f : Sph n → ℝ) :
    shifted K (fun _ => c) f =
      (n:ℝ) * (c * ∫ x, f x * coneVolumeDensity K x ∂area n) := by
  simp [shifted,Papers.arxiv_2408_06172.CentroAffine.energy,mgradient_const,mul_assoc,
    integral_const_mul]

/-- Equality in (2.5) holds precisely for conormal coordinates up to an
additive constant. When the average vanishes, the constant vanishes. -/
theorem local_bm_eq_iff (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    shifted K f f = (n:ℝ) * (∫ x, f x * coneVolumeDensity K x ∂area n)^2 /
      coneVolumeTotal K ↔ ∃ (w : Euc n) (c : ℝ), ∀ x, f x = conormal K w x + c := by
  constructor
  · intro he
    let m := ∫ x, f x * coneVolumeDensity K x ∂area n
    let c := -m / coneVolumeTotal K
    have hc : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun _ : Sph n => c) := contMDiff_const
    have hV := coneVolumeTotal_pos hK.isC2Plus h0
    have hw := continuous_coneVolumeDensity hK.isC2Plus
    let v := f + fun _ => c
    have hv : ContMDiff (𝓡 n) 𝓘(ℝ) 1 v := hf.add hc
    have hm : (∫ x, v x * coneVolumeDensity K x ∂area n) = 0 := by
      simp only [v,Pi.add_apply,add_mul]
      rw [integral_add,integral_const_mul]
      · change m + c * coneVolumeTotal K = 0
        rw [show c = -m / coneVolumeTotal K by rfl,div_mul_cancel₀ _ hV.ne',add_neg_cancel]
      · exact integrable_of_continuous_toSphere (hf.continuous.mul hw)
      · exact integrable_of_continuous_toSphere (hc.continuous.mul hw)
    have hd : shifted K v v = 0 := by
      rw [show shifted K v v = shifted K f v + shifted K (fun _ => c) v from
        shifted_add hK.isC2Plus hf hc hv,shifted_const c v,hm,shifted_comm hK.isC2Plus f v,
        show shifted K v f = shifted K f f + shifted K (fun _ => c) f from
          shifted_add hK.isC2Plus hf hc hf,he,shifted_const c f]
      change (n:ℝ) * m^2 / coneVolumeTotal K + n * (c * m) + n * (c * 0) = 0
      unfold c
      ring
    obtain ⟨w,hw'⟩ := centered_rigidity hn hK.isC2Plus h0 hv hd hm
    exact ⟨w,-c,fun x => by rw [← hw']; simp [v]⟩
  · rintro ⟨w,c,hw⟩
    have hf' : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f := by
      rw [funext hw]
      exact (contMDiff_conormal hK.isC2Plus h0 w).add contMDiff_const
    exact (local_bm_eq_iff_c2 hn hK h0 hf').mpr ⟨w,c,hw⟩

/-- With zero cone-volume average the equality case takes exactly the
form printed below (2.5). -/
theorem local_bm_eq_iff_mean_zero (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (hm : (∫ x, f x * coneVolumeDensity K x ∂area n) = 0) :
    shifted K f f = 0 ↔ ∃ w : Euc n, ∀ x, f x = conormal K w x := by
  refine ⟨fun hd => centered_rigidity hn hK.isC2Plus h0 hf hd hm,?_⟩
  rintro ⟨w,hw⟩
  have he := (local_bm_eq_iff hn hK h0 hf).mpr ⟨w,0,fun x => by rw [hw,add_zero]⟩
  simpa only [hm,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] using he

end IsotropicDual
