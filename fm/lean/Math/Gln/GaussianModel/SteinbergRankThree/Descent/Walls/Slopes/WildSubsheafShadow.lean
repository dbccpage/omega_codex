import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.Height
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.IntegralBound
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSums

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms RankTwoForms.Surf MeasureTheory Filter Topology Slopes

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {α : F.S.SystemClass₂} {Y : (Fun F.k).Sub Unit} {A : ℝ → (Fun K.k).Sub Unit}

namespace Slopes

theorem supermodular (e : K.Hom F) (Y : (Fun F.k).Sub Unit) : Supermodular (fun Z => rk (Y ⊓ Fun.map e.emb Z)) 0 1 := by
  have f := supermodular_meanOn (Shadow.lawSupportedIn_ind Y)
  exact ⟨by simp, fun X Z => by simpa using f.add_le (Fun.map e.emb X) (Fun.map e.emb Z), fun l => by simpa using f.ge ((Fun.map e.emb).le_iff.2 l),
    fun l => by simpa using f.le ((Fun.map e.emb).le_iff.2 l)⟩

theorem exists_flag (e : K.Hom F) (Y : (Fun F.k).Sub Unit) : ∃ E, IsShadow (K.S.V.field ·) (fun Z => rk (Y ⊓ Fun.map e.emb Z)) E :=
  (supermodular e Y).exists_shadow (Flag.isLat_class _) (K.S.V.field.closed _)

theorem ae_eq_flag {E} (h : IsShadow (K.S.V.field ·) (fun Z => rk (Y ⊓ Fun.map e.emb Z)) E) {U} (a : ∀ᵐ s ∂volume.restrict U, IsShadowStep e Y s (A s)) :
    ∀ᵐ s ∂volume.restrict U, A s = E s := by
  filter_upwards [a, ae_restrict_of_ae (ae_unique h (Flag.isLat_class _) (supermodular e Y))] with s a u using u _ a.field (a.le (h.mem s))

theorem chern_map (e : K.Hom F) {B} (b : K.S.V.Subsheaf B) : F.S.chern (Fun.map e.emb B) = e.cl (K.S.chern B) := by
  simp only [← poles_eq_chern, e.change.cl_poles b]

end Slopes

theorem exists_shadowSteps (e : K.Hom F) (Y) : ∃ A : ℝ → (Fun K.k).Sub Unit, Antitone A ∧ ∀ s, IsShadowStep e Y s (A s) :=
  have ⟨E, h⟩ := exists_flag e Y; ⟨E, E.antitone, fun s => ⟨h.mem s, fun _ => h.max s⟩⟩

theorem integral_rk_shadowSteps (a : ∀ s ∈ Set.Ioo 0 1, IsShadowStep e Y s (A s)) :
    IntegrableOn (fun s => rk (A s)) (Set.Ioo 0 1) ∧ ∫ s in Set.Ioo 0 1, rk (A s) = rk Y := by
  obtain ⟨E, h⟩ := exists_flag e Y
  have q := (ae_eq_flag h (ae_restrict_of_forall_mem measurableSet_Ioo a)).mono fun _ => congrArg rk
  have m : Antitone fun t => rk (E t) := fun _ _ l => rk_mono (E.antitone l)
  rw [IntegrableOn, integrable_congr q, integral_congr_ae q]
  refine ⟨m.intervalIntegrable.1.mono_set Set.Ioo_subset_Ioc_self, ?_⟩
  simpa [h.mean, intervalIntegral.integral_of_le, integral_Ioc_eq_integral_Ioo] using
    (Maass.Gauss.meanOn_eq (h.lawSupportedIn_of_supermodular (Flag.isLat_class _) (supermodular e Y)) zero_le_one ⊤).symm

theorem Safe.integral_le_of_ae (h : Safe e α) (nef : Nef α) (y : F.S.V.Subsheaf Y) (a : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 1), IsShadowStep e Y s (A s)) :
    (∀ᵐ s ∂volume.restrict (Set.Ioo 0 1), K.S.V.Subsheaf (A s)) ∧ IntegrableOn (fun s => dot (1, 0) (K.S.chern (A s))) (Set.Ioo 0 1) ∧
      ∫ s in Set.Ioo 0 1, dot (1, 0) (K.S.chern (A s)) ≤ dot α (F.S.chern Y) := by
  obtain ⟨E, s⟩ := exists_flag e Y
  have q := (ae_eq_flag s a).mono fun _ => congrArg fun Z => dot (1, 0) (K.S.chern Z)
  obtain ⟨m, i, l⟩ := Slopes.integral_le s (Flag.isLat_class _) (supermodular e Y) (G := fun Z => -dot α (F.S.chern (Y ⊓ Fun.map e.emb Z))) (Slopes.degree K.S)
    (fun _ => isClosed_height) height_nonneg ⟨Class.bot _, Class.top _, bot_le⟩ (by simp) (by simp) (fun _ x => x.1) (fun _ => K.S.dense) fun U V μ p le => by
      have u := e.change.subsheaf p.1; have v := Class.inf _ y (e.change.subsheaf p.2)
      have uv := (Fun.map e.emb).le_iff.2 p.le
      have a := submodular nef v u
      have b := rk_sup_add_inf (Y ⊓ Fun.map e.emb V) (Fun.map e.emb U)
      rw [inf_assoc, inf_of_le_right uv] at a b
      linear_combination h p.1 p.2 p.le (degree_le.1 le) (Class.sup _ v u) le_sup_right (sup_le inf_le_right uv) + a + μ * b
  rw [IntegrableOn, integrable_congr q, integral_congr_ae q]
  exact ⟨(m.and (ae_eq_flag s a)).mono fun _ h => h.2 ▸ h.1, i, l.trans (by simp)⟩

theorem Safe.integral_le (h : Safe e α) (nef : Nef α) (y : F.S.V.Subsheaf Y) {A : ℝ → (Fun K.k).Sub Unit} (a : ∀ s ∈ Set.Ioo 0 1, IsShadowStep e Y s (A s)) :
    (∀ᵐ s ∂volume.restrict (Set.Ioo 0 1), K.S.V.Subsheaf (A s)) ∧ IntegrableOn (fun s => dot (1, 0) (K.S.chern (A s))) (Set.Ioo 0 1) ∧
      ∫ s in Set.Ioo 0 1, dot (1, 0) (K.S.chern (A s)) ≤ dot α (F.S.chern Y) :=
  h.integral_le_of_ae nef y (ae_restrict_of_forall_mem measurableSet_Ioo a)

theorem Safe.dot_cl (h : Safe e α) (β) : dot α (e.cl β) = dot (1, 0) β := by
  let S := Slopes.degree K.S
  let f : K.S.SystemClass₂ →L[ℝ] ℝ := (dotL α).comp e.cl - dotL (1, 0)
  have ap β : f β = dot α (e.cl β) - dot (1, 0) β := rfl
  have mono {U V s t} (p : HarderNarasimhanLattice.Pair _ U V) (l : s ≤ t) (lo : S.QuotientSlopesGe U V s) (hi : S.Le U V t) : f (K.S.chern U) ≤ f (K.S.chern V) :=
    neg_le_neg_iff.1 <| Slopes.sweep S p l lo hi (fun U _ => -f (K.S.chern U)) zero_le_one fun U V s t p _ _ _ _ _ ge le _ => by
      have := h p.1 p.2 p.le (degree_le.1 le) (e.change.subsheaf p.2) ((Fun.map e.emb).le_iff.2 p.le) le_rfl
      simp only [chern_map e p.1, chern_map e p.2, Emb.rk_eq, ap] at this ⊢
      linear_combination this + ge U p.1 le_rfl p.le
  have zero {B} (b : K.S.V.Subsheaf B) : f (K.S.chern B) = 0 := by
    refine le_antisymm ?_ ?_
    · have p : HarderNarasimhanLattice.Pair (K.S.V.Subsheaf ·) B ⊤ := ⟨b, Class.top _, le_top⟩
      have t : Tendsto (S.step B ⊤) atTop (𝓝 B) := tendsto_iff_dist_tendsto_zero.2 <| by
        simpa [dist_comm _ B, dist_of_le (S.le_step p _)] using (S.tendsto_step_atTop p).sub_const (rk B)
      refine le_of_tendsto ((f.continuous.tendsto _).comp (tendsto_chern b t ?_)) ?_ <;> filter_upwards [eventually_ge_atTop 0] with μ l
      · exact ⟨S.step_mem p μ, by linear_combination (S.ge_step p μ).mono (S.step_mem p μ) l B b le_rfl (S.le_step p μ)⟩
      · simpa using mono (S.step_pair p μ) l (fun U _ _ _ => by simpa [-dot_rulings_left] using height_nonneg U) (S.le_quot_step p μ)
    · have p : HarderNarasimhanLattice.Pair (K.S.V.Subsheaf ·) ⊥ B := ⟨Class.bot _, b, bot_le⟩
      have t : Tendsto (S.step ⊥ B) atBot (𝓝 B) := tendsto_iff_dist_tendsto_zero.2 <| by
        simpa [dist_of_le (S.step_le p _)] using (S.tendsto_step_atBot p).const_sub (rk B)
      refine ge_of_tendsto ((f.continuous.tendsto _).comp (tendsto_chern b t ?_)) ?_ <;> filter_upwards [eventually_le_atBot 0] with μ l
      · exact ⟨S.step_mem p μ, by linear_combination (S.le_quot_step p μ).mono (S.step_mem p μ) l B b (S.step_le p μ) le_rfl⟩
      · simpa using mono (S.pair_step p μ) l (S.ge_step p μ) fun U _ _ _ => by simpa [-dot_rulings_left] using height_nonneg U
  have cls X : f (K.S.cls X) = 0 := by
    by_cases x : K.S.Fixed X
    · rw [← X.sys_source] at x ⊢
      obtain ⟨n, a, p, s⟩ := fixed_sys.1 x
      have := zero s
      rwa [Chern.kernel n a, map_smul, smul_eq_zero_iff_right p.ne'] at this
    · simp [cls_of_not x]
  have nef {β} (n : Nef β) : f β = 0 := n.induction (isClosed_eq f.continuous continuous_const) fun X _ => cls X
  have split (a D) : f (a, D) = f (0, D) := by
    rw [show (a, D) = ((a⁺, 0) - (a⁻, 0) + (0, D) : K.S.SystemClass₂) by simp, map_add, map_sub, nef (K.S.nef_rulings (posPart_nonneg a)),
      nef (K.S.nef_rulings (negPart_nonneg a))]; simp
  refine sub_eq_zero.1 ((split β.1 β.2).trans ?_)
  change f.comp (.inr ..) β.2 = 0
  exact Prim.induction (isClosed_eq (map_continuous _) continuous_const) (fun X => (split ..).symm.trans (cls X))
    (fun _ _ a b => by rw [map_add, a, b, add_zero]) (fun _ _ a => by rw [map_smul, a, smul_zero]) β.2

end SteinbergRankThree.Descent
