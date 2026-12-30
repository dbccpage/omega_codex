import Gln.GaussianModel.QuaternionForms.Disc.Comparison.BorelKernels

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal PowerSeries Pointwise

variable {F E D : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
  {I J L : ℕ → RIdeal (MvPowerSeries (Fin 2) (𝒪 E))} {A B C P : D → ℝ} {i j : Fin 2} {e : Const F →ᵣ 𝒪 E}

def Nearly (I J : ℕ → RIdeal (MvPowerSeries (Fin 2) (𝒪 E))) : Prop :=
  ∀ (N : ℕ) (s : ℝ), Tendsto (fun n => SLen (I n) (J n ⊔ (deep s ⊔ ⨆ i, img (.X i ^ N)))) atTop (𝓝 0)

namespace Nearly

theorem of_le (l : ∀ n, I n ≤ J n) : Nearly I J := fun _ _ => tendsto_const_nhds.congr fun n => (SLen.eq_zero (le_sup_of_le_left (l n))).symm

theorem trans (h : Nearly I J) (k : Nearly J L) : Nearly I L := fun N s => squeeze (add_zero (0 : ℝ≥0∞) ▸ (h N s).add (k N s)) fun n => by
  generalize (deep s ⊔ ⨆ i, img (.X i ^ N) : RIdeal (MvPowerSeries (Fin 2) (𝒪 E))) = M
  grw [SLen.triangle _ (J n ⊔ M), SLen.sup_le_add, SLen.eq_zero (X := M) le_sup_right, add_zero]

theorem sup (h : Nearly I J) (K) : Nearly (K ⊔ I ·) (K ⊔ J ·) := fun N s => squeeze (h N s) fun _ => by
  rw [sup_assoc]; exact (SLen.sup_sup ..).trans (by simp)

theorem smul (h : Nearly I J) (f : MvPowerSeries (Fin 2) (𝒪 E)) : Nearly (f • I ·) (f • J ·) := fun N s => squeeze (h N s) fun _ => by
  refine (SLen.anti_right ?_).trans (SLen.smul_le f ..)
  rw [Submodule.smul_sup']
  refine sup_le_sup_left (RIdeal.smul_le.2 (RIdeal.mem_stab_sup (fun g m => ?_) (RIdeal.mem_stab_iSup fun i => ((MvPowerSeries.commute_X f i).pow_right N).mem_stab))) _
  simpa using mul_mem_deep (s := 0) (f := f) (by simp [mem_deep]) m

theorem levelLE {I J : RIdeal (MvPowerSeries (Fin 2) (𝒪 E))} (h : Nearly (fun _ => I) fun _ => J) : LevelLE I J := fun N s => by
  rw [sup_assoc]; exact tendsto_const_nhds_iff.1 (h N s)

end Nearly

variable [VComplete F] [VComplete E] (Δ : QuaternionForms.Disc S)

theorem nearly_borel {P Q : ℕ → D → ℝ} (h : ∀ n, IsProfile (P n)) (k : ∀ n, IsProfile (Q n)) (t : Tendsto (fun n => excess (Q n) (P n)) atTop (𝓝 0))
    {y : Arg 2 e} (o : y.IsSubstitutable₂ i) : Nearly (fun n => Δ.ideal (borel Δ (P n)) i y) fun n => Δ.ideal (borel Δ (Q n)) i y := fun N s => by
  refine squeeze (mul_zero (_ : ℝ≥0∞) ▸ ENNReal.Tendsto.const_mul (a := ENNReal.ofReal s * N ^ (2 - 1)) t (.inr (by finiteness))) fun n => ?_
  grw [← rk_borel Δ (h n) (k n), ← (isKernel_borel Δ (h n)).len_ideal_le (isKernel_borel Δ (k n)) o, ← sup_assoc]
  exact SLen.anti_right (sup_le_sup_left (iSup₂_le_iSup _ _) _)

theorem borel_adj (h : i ≠ j) (p : IsProfile P) :
    LevelLE (Δ.ideal (borel Δ P) i (.var j : Arg 2 e)) (Δ.ideal (borel Δ (adjointProfile P)) j (.var i : Arg 2 e)) := by
  obtain ⟨Q, a, b⟩ := p.exists_approx
  refine (((nearly_borel Δ (fun _ => p) (fun _ => isProfile _) a.above (y := .var j) h.symm).trans (.of_le fun n => ?_)).trans
    (nearly_borel Δ (fun _ => isProfile _) (fun _ => p.adj) b.below (y := .var i) h)).levelLE
  simp only [borel_coe]; exact (Δ.𝒦_adj h).le

theorem borel_binomial (h : i ≠ j) {y : Point e} (d : y.depth ≠ 0) (a : IsProfile A) (b : IsProfile B) (c : IsProfile C) (p : IsProfile P)
    {B' C' P' : Profile D} (f : B'.Fits C' P') (b' : B ≤ B') (c' : C ≤ C') (p' : P' ≤ P) :
    LevelLE (Δ.ideal (borel Δ P) i (.pt y) ⊓ Δ.ideal (borel Δ A) j (.pt y))
      (Δ.ideal (borel Δ B) i (.var j : Arg 2 e) ⊔ Δ.ideal (borel Δ (A + C)) j (.pt y)) := by
  obtain ⟨Q, t, -⟩ := a.exists_approx
  obtain ⟨g, l, k⟩ := exists_generator (Δ.isKernel P')
  have m {K} (k' : Δ.IsKernel K) : Δ.subst i (.pt y) g • Δ.ideal K j (.pt y) = Δ.ideal (Δ.K P') i (.pt y) ⊓ Δ.ideal K j (.pt y) := by
    obtain ⟨g', l', e⟩ := exists_generator k'
    rw [(Δ.isKernel P').ideal_inf_ideal k' k e (lies_pair l l') h (y := .pt y) (w := .pt y) d d (by simp), SeriesSpace.IsKernel.ideal_eq e l', smul_img]
  have u := (nearly_borel Δ (fun _ => a) (fun _ => isProfile _) t.above (i := j) (y := .pt y) d).smul (Δ.subst i (.pt y) g)
  have w := nearly_borel Δ (fun n => isProfile (Q n + C')) (fun _ => a.add c) (i := j) (y := .pt y)
    (squeeze t.below fun n => lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (by dsimp; linarith [c' σ])) d
  refine ((Nearly.of_le fun _ => ?_).trans (u.trans ((Nearly.of_le fun n => ?_).trans (w.sup _)))).levelLE
  · rw [m (isKernel_borel Δ a), ← borel_coe]; grw [borel_anti Δ p (isProfile P') p']
  · grw [← borel_anti Δ (isProfile B') b b']
    simp only [borel_coe, m (Δ.isKernel _)]; exact Δ.binomial_inf f h (y := .pt y) d d

end QuaternionForms.DiscComparison
