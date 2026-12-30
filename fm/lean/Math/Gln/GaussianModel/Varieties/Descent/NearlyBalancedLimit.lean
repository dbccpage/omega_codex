import Gln.GaussianModel.Cohomology.Formula.Main
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula Slices GaussianFoundations GaussianFoundations.Laurent Filter Topology Function
open RamanujanBound (IsHard)
variable {R R' N J ι κ I : Type} [OpField R] [OpField R'] [Ring N] [Norm N] [Neumann N] {F S C T : Set Site} {lo hi ε : ℝ}

abbrev copy (g : Laurent.Sym) (U : Submodule R R) : Submodule R R := along (MulSemiringAction.toRingHom _ R g) U

theorem tendsto_gain {z : J → R} {P G} (h : IsGain F z P G) {l : Filter I} {r : I → R → ℝ} {w : R → ℝ} (t : ∀ f, Tendsto (r · f) l (𝓝 (w f))) :
    Tendsto (fun i => G (r i)) l (𝓝 (G w)) := by
  induction h with
  | single a => exact (t _).const_mul a
  | add _ _ a b => exact a.add b

variable [IsHard (lin R)] [Saturated R] [Finite J]

theorem exists_chains_bound [Fintype ι] [DecidableEq ι] {S : ι → Set Site} {z : ι → J → R} {x y : ι → R} (ρ : R →+* N) (h : IsReps F S z x y)
    (lo0 : 0 ≤ lo) (le : lo ≤ hi) (hi1 : hi ≤ 1) {G} (hG : IsGain F (uncurry z) False G)
    (rat : ∀ δ U V, IsTame F S z x y lo hi δ U V → G (fun f => exc (img U f) V) ≤ δ) (pos : 0 < ε) :
    ∃ m : ℕ, ∃ δ > 0, ∀ W, Chains ρ F S z x y lo ((hi - lo) / ↑(m + 1)) δ (m + 1) W → G (fun f => exc (img (⨅ i, W i (m + 1)) (ρ f)) (⨆ i, W i 0)) ≤ ε := by
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt pos 3
  obtain ⟨K, K0, thin⟩ := exists_thin_bound (ρ := ρ) h hG lo0 hi1 rat ε0
  obtain ⟨m, small⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat (hi - lo)).comp (tendsto_add_atTop_nat 1)).const_mul (2 * K)).eventually_le_const (u := ε) (by simpa)).exists
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt ε0 (2 ^ (∑ _ : ι, (m + 1 - 0) + 1) * K)
  refine ⟨m, δ, δ0, fun W w => ?_⟩
  have η0 : 0 ≤ (hi - lo) / ↑(m + 1) := div_nonneg (sub_nonneg.2 le) (by positivity)
  have total : ↑(m + 1) * ((hi - lo) / ↑(m + 1)) = hi - lo := by field_simp
  simp only [comp_apply] at small
  generalize (hi - lo) / ↑(m + 1) = η at *
  have := w.le_of_boxes (hG.sub (.single (ε + 2 * K * η) (homRing _ _).one_mem (by simp))) (mul_nonneg K0 δ0.le) (fun a l => ?_) (_ + 1) (fun _ => 0) (fun _ => m + 1)
    (by simp) (Nat.lt_succ_self _)
  · simp only [map_one, img_one] at this
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ε + 2 * K * η) (relDim_le_one (⨅ i, W i (m + 1)) (⨆ i, W i 0))]
  have dA : Definable _ (⨅ i, W i (a i + 1)) := .iInf fun _ => (w.formula ..).bot
  have dC : Definable _ (⨆ i, W i (a i)) := .iSup fun _ => (w.formula ..).bot
  have b (i) := w.between h a (l i)
  generalize ⨅ i, W i (a i + 1) = A, ⨆ i, W i (a i) = C at *
  have e := mul_nonneg η0 (relDim_nonneg₃ A C)
  have := thin (fun i => lo + a i * η) (2 * η * exc A C + δ) A C
    (fun i => ⟨le_add_of_nonneg_right (by positivity), by nlinarith [(Nat.cast_lt (α := ℝ)).2 (l i)]⟩) (by linarith) dA dC fun i => ⟨((b i).mono (by linarith)).1, fun X d m => by
      have := (b i).2 X d m
      have k {f} (k : IsHom F (uncurry z) f) := mul_le_mul_of_nonneg_left (relDim_mono (mem_keeping.1 (k.keeps le_rfl dA)) m) η0
      unfold theta at this ⊢; push_cast at this; linarith [k (h.joint i).isHom_x, k (h.joint i).isHom_y]⟩
  simp only [map_one, img_one]; linarith

theorem exists_degeneration [Fintype ι] [Finite κ] {z : J → R} {x y : R} (rep : IsRep S z x y) (φ : R →ₒ R') (c : C.Countable) (d : Disjoint S C)
    {l : Filter I} [l.NeBot] {U : I → Submodule R' R'} (h : ∀ k, Definable (words (φ ∘ z) (lying R' C)) (U k)) (lo0 : 0 ≤ lo) (le : lo ≤ hi) (hi1 : hi ≤ 1)
    (m : ∀ δ > 0, ∀ᶠ k in l, Between (ratWords S (φ ∘ z)) (φ x) (φ y) lo hi δ (U k) ⊥) (γ : ι → Laurent.Sym)
    (apart : Pairwise fun i j => Disjoint (γ i '' (S ∪ C)) (γ j '' (S ∪ C))) (cF : F.Countable) (sF : ∀ i, γ i '' S ⊆ F) (dF : ∀ i, Disjoint F (γ i '' C))
    {w : R → ℝ} (lim : ∀ f, Tendsto (fun k => rdim R' (img (⨅ i, copy (γ i) (U k)) (φ f))) l (𝓝 (w f)))
    (a : κ → ℝ) (f : κ → R) (hom : ∀ k, IsHom F (uncurry (γ · • z)) (f k)) (idem : ∀ k, a k < 0 → f k * f k = f k) (pos : 0 < ε) :
    ∃ r > 0, ∃ δ U V, IsTame F (γ · '' S) (γ · • z) (γ · • x) (γ · • y) lo hi δ U V ∧ r * δ < ε ∧ ∀ k, a k * (r * exc (img U (f k)) V - w (f k)) < ε := by
  classical
  have : IsHard (lin R') := .map φ.toLin.toEmb
  let j := MulSemiringAction.toRingHom Laurent.Sym R'
  have sub (i) : γ i '' S ⊆ γ i '' (S ∪ C) := Set.image_mono Set.subset_union_left
  have reps : IsReps F (γ · '' S) (γ · • z) (γ · • x) (γ · • y) := ⟨cF, sF, fun _ => rep.smul _, fun _ _ n => (apart n).mono (sub _) (sub _)⟩
  have whole (X) : words (φ ∘ z) (lying R' X) ≤ lying R' (S ∪ X) :=
    words_le (fun a => φ.lies_iff.2 ((rep.lies_arrows.apply a).mono Set.subset_union_left)) fun _ m => Lies.mono m Set.subset_union_right
  have move {X U V} (g : Laurent.Sym) (h : IsFormula (words (φ ∘ z) (lying R' X)) U V) : IsFormula (words (φ.toRingHom ∘ (g • z)) (lying R' (g '' X))) (along (j g) U) (along (j g) V) :=
    h.along (words_le (B := .comap (j g) _) (fun a => by simpa [j] using arrow_mem_words (φ ∘ (g • z)) (lying R' (g '' X)) a)
      fun _ m => Subring.mem_comap.2 (mem_words (Lies.image m g)))
  refine exists_tame reps (fun G hG rat => le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_) a f hom idem pos
  obtain ⟨k, δ, δ0, bound⟩ := exists_chains_bound φ.toRingHom reps lo0 le hi1 hG rat pos
  refine le_of_tendsto (tendsto_gain hG lim) ((m δ δ0).mono fun n m => ?_)
  suffices ∃ W, Chains φ.toRingHom F (γ · '' S) (γ · • z) (γ · • x) (γ · • y) lo ((hi - lo) / ↑(k + 1)) δ (k + 1) W ∧ ∀ i, W i 0 = ⊥ ∧ W i (k + 1) = copy (γ i) (U n) by
    obtain ⟨W, w, e⟩ := this
    simpa only [e, iSup_bot, Formula.relDim_bot] using! bound W w
  obtain ⟨W, bot, top, form, thin⟩ := (summands (ρ := .id R') (rep.map φ) (coeffs_lying rep.countable).off).exists_chain δ0 (fun i => lo + i * ((hi - lo) / ↑(k + 1))) k
    ⟨(h n).mono (words_mono fun _ m => Lies.mono m d.subset_compl_left), .bot, bot_le⟩ (by rw [mul_div_cancel₀ _ (by positivity)]; simpa using! m)
  obtain ⟨X, cX, big, def'⟩ := Site.exists_large ((Site.eventually_subset (rep.countable.union c)).and (eventually_countable_forall.2 fun k => (form k).bot.eventually_lying))
  obtain ⟨g, same, dis, new⟩ := exists_extend_copies apart big cX cF
  have image (i) : γ i '' S = g i '' S := Set.image_congr fun s m => (same i s (.inl m)).symm
  have copy (i) := Prod.mk_inj.1 (rep.lies.congr fun s m => (same i s (.inl m)).symm)
  have ends (i) : along (j (g i)) (U n) = along (j (γ i)) (U n) := by
    obtain ⟨t, e⟩ := h n
    rw [← e, along_space, along_space]; exact congrArg _ (RingHom.ext fun b => Lies.congr (whole C b.2) (same i))
  have on' (i k) : Definable (lying R' (g i '' X)) (along (j (g i)) (W k)) := ((def' k).mono (whole _)).along fun _ m =>
    (Lies.mono m (Set.union_subset (Set.subset_union_left.trans big) Set.sdiff_subset)).image _
  simp only [image, (copy _).1, (Prod.mk_inj.1 (copy _).2).1, (Prod.mk_inj.1 (copy _).2).2]
  refine ⟨fun i k => along (j (g i)) (W k), ⟨fun i k => ?_, fun i k l => ?_, fun i k => ?_⟩, fun i => ⟨by simp [bot], by simpa only [top] using ends i⟩⟩
  · refine (move (g i) ⟨def' _, def' _, (form k).le⟩).mono (words_le (fun a => arrow_mem_words (φ.toRingHom ∘ uncurry (g · • z)) _ (i, a))
      fun _ m => mem_words (lying_subset_off φ (Lies.mono m ?_)))
    rintro _ ⟨s, m, rfl⟩
    by_cases e : s ∈ C
    exacts [(dF i).notMem_of_mem_right ⟨s, e, (same i s (.inr e)).symm⟩, new i s ⟨m.1, not_or_intro m.2 e⟩]
  · refine Between.all (rep.smul _) ?_ ⟨lying_subset_off φ, _, rep.countable.image (g i), fun _ => φ.lies_iff.2⟩ ((g i).image_compl S ▸ move (g i) (form k))
    simpa [j] using (thin k (Nat.le_of_lt_succ l)).along (B := words (φ.toRingHom ∘ (g i • z)) (lying R' (g i '' S)ᶜ)) (rep.map φ) (form k) (j (g i))
      (words_le (fun a => by simpa [j] using arrow_mem_words (j (g i) ∘ φ ∘ z) (off (j (g i)) S) a) fun a m => mem_words <| by
        simpa [j] using act_mem_off (ρ := j (g i)) (S := S) ((Lies.image m (g i)⁻¹).mono (by simp [Equiv.image_compl])))
  have := regular_lying (R := R') (Set.countable_iUnion fun a : {a // a ≠ i} => cX.image (g a))
  obtain ⟨E, m, idem, e⟩ := ((on' i k).mono (C := lying R' (⋃ a : {a // a ≠ i}, g a '' X)ᶜ) fun _ m =>
    Lies.mono m (Set.disjoint_iUnion_left.2 fun a : {a // a ≠ i} => dis a.2).subset_compl_left).exists_idem
  refine ⟨E, idem, e, fun a n => ?_⟩
  replace m : Lies (g a '' X)ᶜ E := Lies.mono m (Set.compl_subset_compl.2 (Set.subset_iUnion_of_subset ⟨a, n⟩ le_rfl))
  exact ⟨lying_subset_off φ (m.mono (Set.compl_subset_compl.2 (Set.image_mono (Set.subset_union_left.trans big)))),
    fun l => (on' a l).keeps fun _ o => (Lies.apart o m disjoint_compl_right).commute⟩
end GaussianVarieties.Descent
