import IsotropicDual.Position

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

variable {f g : Sph n → ℝ}

theorem barGrad_cont (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) : Continuous (barGrad f) := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have he : barGrad f = fun x ↦ ∑ i, ⟪barGrad f x,b i⟫_ℝ • b i := by
    funext x
    refine Eq.trans (b.sum_repr (barGrad f x)).symm ?_
    simp only [b.repr_apply_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [he]
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.smul (f := fun x ↦ ⟪barGrad f x,b i⟫_ℝ) (g := fun _ ↦ b i) ?_ continuous_const
  simp_rw [barGrad_inner]
  exact continuous_inner_mgradient hf ((contMDiff_height_sphere (b i)).of_le (by simp))

theorem weighted_divergence (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% (centroGrad K f))) (x : Sph n) :
    divergence (𝓡 n) (coneVolumeDensity K • centroGrad K f) x =
      coneVolumeDensity K x * lap K f x := by
  have hd := (density_c1 hK).mdifferentiable one_ne_zero x
  rw [divergence_smul_function _ _ _ _ hd (hY.mdifferentiable one_ne_zero x),← inner_mgradient,
    lap,Function.comp_def,mgradient_log hd,real_inner_smul_left,mul_add,
    mul_inv_cancel_left₀ (coneVolumeDensity_pos hK.isC2Plus h0 x).ne']

/-- The weighted integration by parts of §2.2, with a continuously differentiable test. -/
theorem weighted_ibp (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% (centroGrad K f)))
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g) :
    (∫ x, lap K f x * g x * coneVolumeDensity K x ∂area n) =
      -∫ x, energy K f g x ∂area n := by
  have hi := integral_mul_divergence_toSphere hg ((density_c1 hK).smul_section hY)
  refine Eq.trans ?_ (hi.trans (congrArg Neg.neg ?_))
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [weighted_divergence hK h0 hY]
    ring
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ⟪_,coneVolumeDensity K x • centroGrad K f x⟫_ℝ = _
    rw [real_inner_smul_right,energy_eq hK h0,real_inner_comm,mul_comm]

end IsotropicDual
