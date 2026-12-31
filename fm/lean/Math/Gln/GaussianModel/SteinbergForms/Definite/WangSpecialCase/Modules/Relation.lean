import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.CycleNumbers
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Relation

noncomputable section
namespace SteinbergForms.Minors.Modules.TranslatedGraphModules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Finset MeasureTheory
open SteinbergRankThree (AdicField)
open Cell (simplex)
open Definite.Wang

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type}
  [MulAction G P] [Fintype J] {Q : J → Slide} {S : Variety Ω G P} (O : Over K S) {r : ℕ} {e : LeafGroup → ℝ} {c : Equiv.Perm (Fin r) → ℝ}

variable (e) in
def relationSolutions (c : J → ℝ) : Submodule ℝ (J → (Fin r → LeafGroup) → ℝ) where
  carrier := {k | (∀ π, Integrable fun u => (∏ i, e (u i)) * k π u) ∧ ∑ π, c π * ∫ u, (∏ i, e (u i)) * k π u = 0}
  zero_mem' := by simp
  add_mem' a b := by
    simp only [Set.mem_ofPred, Pi.add_apply, mul_add, integral_add (a.1 _) (b.1 _), sum_add_distrib, a.2, b.2]; exact ⟨fun π => (a.1 π).add (b.1 π), add_zero _⟩
  smul_mem' t _ a := by
    simp only [Set.mem_ofPred, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul, ← mul_sum, a.2]; exact ⟨(a.1 · |>.const_mul t), mul_zero _⟩

theorem relationSolutions_of_tendsto (h : Slide.Relates Q e c) (i : Integrable e) {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated] 
    {k : I → (Fin r → J) × Equiv.Perm (Fin r) → (Fin r → LeafGroup) → ℝ} {f : (Fin r → J) × Equiv.Perm (Fin r) → (Fin r → LeafGroup) → ℝ}
    (t : ∀ π u, Tendsto (k · π u) l (𝓝 (f π u))) (bound : ∀ π, ∃ C, ∀ᶠ n in l, ∀ u, ‖k n π u‖ ≤ C) (cycle : ∀ᶠ n in l, ∃ χ, ∃ a ≠ 0, IsCycle χ ∧
      ∀ π : (Fin r → J) × Equiv.Perm (Fin r), NearNumbers (push (Sum.elim (Q ∘ π.1) 1) χ) (fun i => ![Sum.inl i.1, .inr (π.2 i.1)] i.2) (a * k n π ·)) :
    f ∈ relationSolutions e (c ·.2) := by
  choose C bound using bound
  have int : Integrable fun u : Fin r → LeafGroup => ∏ j, e (u j) := .fintype_prod fun _ => i
  have all : ∀ᶠ n in l, (∀ π, Continuous (k n π)) ∧ ∑ π : _ × _, c π.2 * ∫ u, (∏ i, e (u i)) * k n π u = 0 := by
    filter_upwards [cycle, eventually_all.2 bound] with n ⟨χ, a, z, cycle, near⟩ le
    replace near (π) := (near π).hasNumbers (cycle.push _) (by simp)
    refine ⟨fun π => by simpa [z] using (near π).1.const_mul a⁻¹, ?_⟩
    simpa [mul_left_comm _ a, integral_const_mul, ← mul_sum, z, Fintype.sum_prod_type] using h _ _
      (by convert cycle.linked fun j : Fin r → J => Sum.elim (Q ∘ j) 1; ext (_ | _) <;> rfl) (fun j π => (near (j, π)).2) fun j π =>
      ⟨(near _).1.measurable, _, fun u => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (le (j, π) u) (abs_nonneg a))⟩
  refine ⟨fun π => ?_, tendsto_nhds_unique (tendsto_finsetSum _ fun π _ => .const_mul _ <| tendsto_integral_filter_of_dominated_convergence _
    (all.mono fun n h => int.1.mul (h.1 π).aestronglyMeasurable) ((bound π).mono fun n h => .of_forall fun u => norm_mul_le_of_le le_rfl (h u))
      (int.norm.mul_const _) (.of_forall fun u => (t π u).const_mul _)) (tendsto_const_nhds.congr' (all.mono fun _ h => h.2.symm))⟩
  obtain ⟨n, lim, all⟩ := exists_seq_forall_of_frequently all.frequently
  exact int.mul_bdd (aestronglyMeasurable_of_tendsto_ae atTop (fun j => ((all j).1 π).aestronglyMeasurable) (.of_forall fun u => (t π u).comp lim))
    (.of_forall fun u => le_of_tendsto (t π u).norm ((bound π).mono fun _ h => h u))

theorem Over.eventually_relationSolutions [S.Smooth] [Tight S] (adic : SteinbergRankThree.Picard.Adic O.emb) {lift : Gd → G} (onto : ∀ u, O.f (lift u) = u) (i : Integrable e)
    (h : Slide.Relates Q e c) {Y : Sheaf Ω G P (Fin r ⊕ Fin r)} {d : ℕ+} {U} (s : Splits S Y fun _ _ => d / 2) (y : Y.LiesOn U) (u : U.Countable) : ∀ᶠ w : ℝ in atTop,
    ∀ T, Fresh S U T (fun _ _ => w) → (fun (π : (Fin r → J) × Equiv.Perm (Fin r)) u =>
      Y.number T ((pairs π.2).symm · |>.2) (turn (fun i => lift (LeafGroup.toTranslationGroup (u i) * (Q (π.1 i)).h⁻¹)) <| (pairs π.2).symm ·)) ∈ relationSolutions e (c ·.2) := by
  have pos := rate_pos; have d0 : (0 : ℝ) < d := by positivity
  let p : ℕ := 2 * G.m * Fintype.card (Fin r ⊕ Fin r) + 1
  filter_upwards [eventually_gt_atTop (2 * (base 0 + (d + p * d)))] with W big T fresh
  obtain ⟨w, rfl⟩ : ∃ w, 2 * (base 0 + (w + p * d)) = W := ⟨W / 2 - base 0 - p * d, by ring⟩
  replace big : d < w := by linarith
  obtain ⟨R, M, off, width⟩ := O.exists_at (w := fun (_ : Fin r ⊕ Fin r) _ => (w + p * d) / rate) (fun _ _ => by have := d0.trans big; positivity) u
  replace width (i) : rate • M.w i = fun _ => w + p * d := by ext; simp [width, mul_div_cancel₀ _ pos.ne']
  obtain ⟨R', V, far, size⟩ := O.exists_at (w := fun (_ : Fin r) _ => 2 * (rate⁻¹ + (1 + 1))) (fun _ _ => by positivity) (u.union (Set.countable_iUnion R.countable))
  have v : Fresh S _ (O.tuple V) fun _ => base + base := ⟨far.mono_right (O.sites_subset V), O.tuple_mem V, fun _ => by ext; simp [O.width_eq, size, base]; ring⟩
  have := neBot_thin 𝔾
  have slim : ∃ᶠ β in G.thin, ∃ b, O.IsThinSimplex b ∧ (O.f.pull (simplex b).star).star = β :=
    (O.tendsto_pull.comp Cell.tendsto_simplex_thin).frequently <| Eventually.frequently <| by
      have small := Cell.thin_support O.X.nhd_mem
      filter_upwards [Cell.tendsto_simplex_thin.eventually (small.and (Cell.tendsto_star_thin.eventually small)),
        (SteinbergRankThree.tendsto_peak_thin.const_mul O.X.bound).eventually_le_const (u := 1) (by simp)] with b x z using ⟨b, ⟨x.1, x.2, z⟩, star_pull ..⟩
  obtain ⟨β, thin, slim⟩ := exists_seq_forall_of_frequently slim
  refine (Submodule.smul_mem_iff _ Y.unit_pos.ne').1 <| relationSolutions_of_tendsto h i (fun π g => (tendsto_joint (w := fun _ _ => w + p * d) (pairs π.2)
    (fun i => lift (LeafGroup.toTranslationGroup (g i) * (Q (π.1 i)).h⁻¹)) u
    ⟨off.mono_right (O.sites_subset M), O.tuple_mem M, fun i => (O.width_eq ..).trans (width i)⟩ (v.mono (Set.union_subset_union_right _ (O.sites_subset M)))
    { fresh with width _ := by ext; simp [fresh.width, base]; ring } y s.fits fun i a => (s.wide i a).trans (le_add_of_le_of_nonneg (by linarith) (by positivity))).comp thin)
    (fun π => (O.exists_joint_le M V (far.symm.mono_right Set.subset_union_right) (pairs π.2)).imp fun _ h => (thin.eventually h).mono fun _ h g =>
      h (fun i => lift (LeafGroup.toTranslationGroup (g i) * (Q (π.1 i)).h⁻¹)) Y.space (rels Y (O.tuple M))) ?_
  filter_upwards [thin.eventually Cell.thin_ne_zero] with n z
  obtain ⟨b, slim, eq⟩ := slim n
  obtain ⟨χ, cycle, near⟩ := HilbertCount.exists_cycle
    ⟨Y, U, R, M, b, fun _ _ => d, fun _ _ => w, y, u, off, slim, s, fun _ _ => big, width⟩ onto adic v
  have a := (mul_pos (O.tuple M).unit_pos (pow_pos (Cell.area_pos.2 z) (2 * Fintype.card (Fin r)))).ne'
  refine ⟨χ, _, mul_ne_zero (pow_ne_zero (Fintype.card (Fin r)) apex_ne_zero) a, cycle, fun π => ?_⟩
  simp only [Function.comp_apply, mul_assoc (apex ^ _), mul_div_cancel₀ _ a]
  have := near (Sum.elim (Q ∘ π.1) 1) (pairs π.2) (fun i => ![Sum.inl i.1, .inr (π.2 i.1)] i.2) fun _ => ⟨rfl, rfl⟩
  simp only [show ∀ j, (Sum.elim (Q ∘ π.1) 1 (pairs π.2 (true, j))).h = 1 from fun _ => rfl, one_mul] at this
  exact eq ▸ this

end SteinbergForms.Minors.Modules.TranslatedGraphModules
