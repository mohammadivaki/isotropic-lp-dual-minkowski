import IsotropicDual.Basic
import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare
import Papers.arxiv_2408_06172.C1Approximation
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The local Brunn–Minkowski inequality

The cone-volume density is h det A[h]. The Dirichlet integral in the
centro-affine metric has coefficient h² cof A[h]. Thus the top weighted
Poincaré inequality gives (2.5). To pass to C¹ test functions we extend
radially and approximate the value and first derivative simultaneously.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {f g : Sph n → ℝ}

theorem local_bm_unit_nonzero (x : Sph n) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; norm_num)

/-- A zero-homogeneous extension, only differentiated off the origin. -/
theorem radial_extension (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    ∃ F : Euc n → ℝ, ContDiffOn ℝ 1 F {0}ᶜ ∧
      F ∘ (Subtype.val : Sph n → Euc n) = f := by
  classical
  let U := TauCeti.puncturedSpace (Euc n)
  let p : U → Sph n := fun z => ⟨NormedSpace.normalize (z : Euc n),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr
      (TauCeti.mem_puncturedSpace.mp z.property))⟩
  let F : Euc n → ℝ := fun x => if hx : x ∈ U then f (p ⟨x,hx⟩) else 0
  have he : F ∘ (Subtype.val : U → Euc n) = f ∘ p := by
    funext y
    simp only [Function.comp_apply,F,y.property,↓reduceDIte]
  have hc : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ) 1 (F ∘ (Subtype.val : U → Euc n)) := by
    rw [he]
    exact hf.comp (TauCeti.contMDiff_normalize_sphere (E := Euc n) (n := n) (m := 1))
  refine ⟨F,?_,?_⟩
  · intro x hx
    let z : U := ⟨x,TauCeti.mem_puncturedSpace.mpr hx⟩
    exact (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_subtype_iff.mp (hc z))).contDiffWithinAt
  · funext x
    have hx : x.val ∈ U := TauCeti.mem_puncturedSpace.mpr (local_bm_unit_nonzero x)
    simp only [Function.comp_apply,F,hx,↓reduceDIte]
    apply congrArg f
    apply Subtype.ext
    change NormedSpace.normalize x.val = x.val
    simpa only [norm_eq_of_mem_sphere x,one_smul] using NormedSpace.norm_smul_normalize x.val

private def tangentPart (x : Sph n) (w : Euc n) := (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto w

private theorem tangentPart_continuous :
    Continuous (fun p : Sph n × Euc n => (tangentPart p.1 p.2).val) := by
  have hx : Continuous (fun p : Sph n × Euc n => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  refine (continuous_snd.sub ((hx.inner (𝕜 := ℝ) continuous_snd).smul hx)).congr ?_
  rintro ⟨x,w⟩
  change w - ⟪x.val,w⟫_ℝ • x.val = _
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere x,one_pow,
      mul_one,sub_self]
  · rw [sub_sub_cancel,Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.val)

def dirichlet (K : ConvexBody (Euc n)) (x : Sph n) (w : Euc n) : ℝ :=
  K.innerSupportFun x.val ^ 2 *
    ⟪LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val)
        (tangentPart x w), tangentPart x w⟫_ℝ

/-- Continuity of the cofactor quadratic form in the base point and
the ambient gradient, using the Newton tensor recurrence. -/
theorem continuous_dirichlet (hK : K.IsC2Plus) :
    Continuous (Function.uncurry (dirichlet K)) := by
  have hK2 := (isC2Plus_iff.mp hK).1
  have hc : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hK2.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
  have hd : Continuous (fun x : Sph n => fderiv ℝ (gradient K.innerSupportFun) x.val) :=
    (hc.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl).comp_continuous
      continuous_subtypeVal local_bm_unit_nonzero
  have ht (j : ℕ) : Continuous (fun p : Sph n × Euc n =>
      (LinearMap.newtonTensor j (tangentialHessian K.innerSupportFun p.1.val)
        (tangentPart p.1 p.2)).val) := by
    induction j with
    | zero =>
      simp only [LinearMap.newtonTensor_zero,LinearMap.zero_apply,Submodule.coe_zero]
      exact continuous_const
    | succ j ih =>
      refine ((((continuous_principalRadiiSymm hK j).comp continuous_fst).smul
        tangentPart_continuous).sub ((hd.comp continuous_fst).clm_apply ih)).congr ?_
      rintro ⟨x,w⟩
      rw [LinearMap.newtonTensor_succ,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
        LinearMap.comp_apply,Submodule.coe_sub,Submodule.coe_smul,
        coe_tangentialHessian_eq hK2 (fun z _ h => K.innerSupportFun_smul_of_nonneg z h)
          (local_bm_unit_nonzero x),← principalRadiiSymm_def]
      rfl
  exact (((contMDiff_innerSupportFun_sphere hK).continuous.comp continuous_fst).pow 2).mul
    ((ht n).inner (𝕜 := ℝ) tangentPart_continuous)

theorem dirichlet_restrict {F : Euc n → ℝ} (hF : ContDiffOn ℝ 1 F {0}ᶜ) (x : Sph n) :
    dirichlet K x (∇ F x.val) = energy K (F ∘ Subtype.val) (F ∘ Subtype.val) x := by
  have h := hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (local_bm_unit_nonzero x))
  unfold Papers.arxiv_2408_06172.CentroAffine.energy
  rw [sphereTangentEquiv_mgradient_comp_coe (h.differentiableAt one_ne_zero)]
  rfl

private theorem density_top (K : ConvexBody (Euc n)) (x : Sph n) :
    K.innerSupportFun x.val * LinearMap.elemSymm n
      (tangentialHessian K.innerSupportFun x.val) = coneVolumeDensity K x := by
  rw [← principalRadiiSymm_def,← coneVolumeDensity_eq_mul_principalRadiiSymm_top]

/-- Equality in (2.5) on C² functions. Adding a constant leaves the
variance and the Dirichlet integral unchanged. -/
theorem local_bm_eq_iff_c2 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    shifted K f f = (n:ℝ) * (∫ x, f x * coneVolumeDensity K x ∂area n)^2 /
      coneVolumeTotal K ↔ ∃ (w : Euc n) (c : ℝ), ∀ x, f x = conormal K w x + c := by
  have hn' : 1 ≤ n := by omega
  have he := ConvexBody.weighted_poincare_sub_eq_iff hn' hn' le_rfl hK.isC2Plus h0 hf
  rw [eq_div_iff (coneVolumeTotal_pos hK.isC2Plus h0).ne',mul_comm (shifted K f f)]
  have hw (w : Euc n) (x : Sph n) : conormal K w x = ⟪x.val,w⟫_ℝ / K.innerSupportFun x.val :=
    congrArg (· / K.innerSupportFun x.val) (real_inner_comm _ _)
  unfold shifted
  simpa only [hw,coneVolumeTotal_def,area,← sq,mul_assoc,density_top] using! he

/-- The local Brunn–Minkowski inequality (2.5) on C¹ functions. -/
theorem local_bm (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    shifted K f f ≤ (n:ℝ) * (∫ x, f x * coneVolumeDensity K x ∂area n)^2 /
      coneVolumeTotal K := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨F,hF,rfl⟩ := radial_extension hf
  rw [le_div_iff₀ (coneVolumeTotal_pos hK.isC2Plus h0),mul_comm (shifted K _ _)]
  have hw := weighted_integral_le_of_contDiffOn_one (area n)
    (continuous_coneVolumeDensity hK.isC2Plus) (continuous_dirichlet hK.isC2Plus)
    (coneVolumeTotal K) (n:ℝ) (F := F)
  unfold shifted
  simp only [Function.comp_apply,← sq,← dirichlet_restrict hF]
  refine hw ?_ hF
  intro G hG
  have hG₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (G ∘ (Subtype.val : Sph n → Euc n)) :=
    (hG.of_le (by simp)).contMDiff.comp contMDiff_coe_sphere
  have hs := ConvexBody.weighted_poincare_sub_le hn' hn' le_rfl hK.isC2Plus hG₂
  simpa only [coneVolumeTotal_def,area,mul_assoc,density_top,Function.comp_apply,
    dirichlet_restrict (hG.of_le (by simp)).contDiffOn] using! hs

end IsotropicDual

