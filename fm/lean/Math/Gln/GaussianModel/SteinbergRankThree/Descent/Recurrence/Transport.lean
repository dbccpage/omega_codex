import Gln.GaussianModel.SteinbergRankThree.Descent.Recurrence.FrameIsomorphism
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Wild
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Stars Filter Finset

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] {G : HaarGroup}
  {P P' ι : Type} [MulAction G P] [MulAction G P'] [Fintype ι] {R R' : Frame Ω G P} {L : ι → Frame Ω G P} {α : ι → Profile G}
  {N : ι → Ω.Sub Unit} {k : G → ℝ} {𝓕 : Set (Frame Ω G P)}

theorem count_root [IsRich Ω] (h : R.IsCopy R') {S : Set Site} (c : S.Countable) (d : Disjoint S R.sites) (d' : Disjoint S R'.sites)
    (l : ∀ i, (L i).sites ⊆ S) (n : ∀ i, On S (N i)) : count R' L α N = count R L α N := by
  have a : Frame.AreCopies (fun _ : Unit => R) (fun _ => R') S := ⟨fun _ => h, Subsingleton.pairwise, Subsingleton.pairwise, c, fun _ => ⟨d, d'⟩⟩
  have s (i) : Frame.Same (fun _ : Unit => R) (fun _ => R') S _ _ := .const (On.mono (L i).on_space (l i))
  have p : Frame.Paired (fun _ : Unit => R) (fun _ => R') R R' := ⟨(), rfl, rfl⟩
  have e := a.excess_eq_of_same (X := R.space ⊓ univ.inf N) (Y := R'.space ⊓ univ.inf N) (X' := starRelations₂ R L α) (Y' := starRelations₂ R' L α) (by same_expr)
    (.finsetSup fun i _ => .inf (.inf (.space p) (s i)) <| .iInf fun x => .iInf fun A => .iInf fun B => .iInf fun _ =>
      .sup (.inf (.K p x A) (s i)) (.inf (.space p) (.const (On.mono ((L i).on_K x B) (l i))))) (by simp [Frame.joint]) (by simp [Frame.joint])
  simpa only [count, ← div_div, Fintype.prod_unique] using congrArg (· / jets L α) e

theorem count_map (φ : SitedFieldEmbedding Ω E) : count (R.map φ) (fun i => (L i).map φ) α (fun i => φ (N i)) = count R L α N := by
  have a : φ (univ.inf N) = univ.inf fun i => φ (N i) := apply_inf_eq_inf_comp (φ ·) (by simp) (by simp)
  have b : φ (starRelations₂ R L α) = starRelations₂ (R.map φ) (fun i => (L i).map φ) α := by
    simp only [starRelations₂, Frame.D_map]; exact apply_sup_eq_sup_comp (φ ·) (by simp) (by simp)
  rw [count, ← a, ← b, Frame.map_space, ← φ.map_inf, φ.excess_hom_eq]; rfl

theorem WideFramesNearlyContain.of_counts {𝓕' : Set (Frame E G P')} (h : WideFramesNearlyContain 𝓕 k) (H : ∀ U ∈ 𝓕', ∃ T ∈ 𝓕, T.width = U.width ∧ ∀ A : Pair Ω G P, A.T = T →
    ∃ A' : Pair E G P', A'.T = U ∧ ∀ (ι : Type) [Fintype ι] (r) (s : ι → ℤˣ) (u α), A'.counts 𝓕' r s u α ⊆ A.counts 𝓕 r s u α) : WideFramesNearlyContain 𝓕' k := by
  obtain ⟨A, c, w, p, e, h⟩ := h
  have this (U) : ∃ A' : Pair E G P', A'.T = U ∧ (U ∈ 𝓕' → ∃ T ∈ 𝓕, T.width = U.width ∧
      ∀ (ι : Type) [Fintype ι] (r) (s : ι → ℤˣ) (u α), A'.counts 𝓕' r s u α ⊆ (A T).counts 𝓕 r s u α) := by
    by_cases m : U ∈ 𝓕'
    · obtain ⟨T, t, w, H⟩ := H U m
      exact (H _ (e T)).imp fun _ a => ⟨a.1, fun _ => ⟨T, t, w, a.2⟩⟩
    · exact ⟨⟨U, fun _ => U.space, _, U.countable, le_rfl, fun _ => le_rfl, fun _ => U.on_space⟩, rfl, fun n => (m n).elim⟩
  choose A' e' H using this
  refine ⟨A', c, w, p, e', fun V ε q => (h V ε q).imp fun _ => And.imp_right fun h ι _ r s u α l a => (h ι r s u α l a).mono fun t h U m v x n => ?_⟩
  obtain ⟨T, t, w, H⟩ := H U m
  exact h T t (w.trans v) x (H _ _ _ _ _ n)

theorem WideFramesNearlyContain.map (h : WideFramesNearlyContain 𝓕 k) (φ : SitedFieldEmbedding Ω E) : WideFramesNearlyContain ((·.map φ) '' 𝓕) k := by
  refine h.of_counts (Set.forall_mem_image.2 fun T m => ⟨T, m, rfl, ?_⟩)
  rintro A rfl
  refine ⟨⟨A.T.map φ, fun s => φ (A.N s), A.sites, A.countable, A.subset, fun s => φ.mono (A.le s), fun s => φ.on (A.on_N s)⟩, rfl, ?_⟩
  rintro ι _ r s u α _ ⟨_, ⟨R, n, rfl⟩, g, w, a, rfl⟩
  exact ⟨R, n, g, w, ⟨a.root, a.leaves⟩, by simp only [← Frame.map_translate, ← Frame.map_move, ← φ.map_perm, count_map]⟩

theorem WideFramesNearlyContain.of_wide {v : ℝ} (h : WideFramesNearlyContain {T ∈ 𝓕 | v ≤ T.width} k) : WideFramesNearlyContain 𝓕 k := by
  obtain ⟨A, c, w, p, e, h⟩ := h
  refine ⟨A, c, w, p, e, fun V ε q => (h V ε q).imp fun _ => And.imp_right fun h ι _ r s u α l a => ?_⟩
  filter_upwards [h ι r s u α l a, (tendsto_id.atTop_mul_const p).eventually_ge_atTop v,
    (tendsto_id.atTop_mul_const ((Nat.cast_nonneg _).trans_lt l)).eventually_ge_atTop v] with t h a b T m e x ⟨R, n, g, w, k⟩
  exact h T ⟨m, e ▸ a⟩ e x ⟨R, ⟨n, w ▸ b⟩, g, w, k⟩

@[simps] def Pair.image (A : Pair Ω G P) {U} (f : A.T.Iso U) : Pair Ω G P :=
  ⟨U, fun s => f.app (A.N s), f.sites ∪ A.sites, f.countable.union A.countable, f.right.trans Set.subset_union_left,
    fun s => f.app_space ▸ f.mono (A.le s), fun s => f.on_app (A.on_N s)⟩

theorem Pair.count_image (A : Pair Ω G P) {U} (f : A.T.Iso U) (d : Disjoint A.sites f.new) {g : ι → _} (a : (A.image f).Apart R g) (s : ι → ℤˣ)
    (u : ι → G) : count R (fun i => (U.translate (u i)).move (g i)) α (fun i => perm (g i) (f.app (A.N (s i)))) =
      count R (fun i => (A.T.translate (u i)).move (g i)) α fun i => perm (g i) (A.N (s i)) := by
  have e := Frame.Iso.excess_sup_eq_prod_unit_ratio_mul (Y := R.space) (Z := ⊥) (N := fun i => perm (g i) (A.N (s i))) (fun i => (f.translate (u i)).move (g i)) α
    (fun _ => Set.image_mono Set.subset_union_left) a.root a.leaves (fun _ => On.image (On.inr (A.on_N _)) _)
    (fun i => On.compl (On.image (A.on_N _) _) ((Set.disjoint_image_iff (g i).injective).2 d.symm)) (fun i => (perm (g i)).mono (A.le _)) univ
    fun i _ => ⟨On.compl R.on_space (a.root i).symm, Class.bot _⟩
  simp only [inf_comm _ R.space, sup_bot_eq, show ∀ i X, ((f.translate (u i)).move (g i)).app (perm (g i) X) = perm (g i) (f.app X) by simp] at e
  rw [count, starRelations₂, e]
  have := U.unit_pos; have := A.T.unit_pos
  simp only [count, starRelations₂, jets, Frame.move_unit, Frame.translate_unit, prod_mul_distrib, prod_const, div_pow]
  field_simp

theorem WideFramesNearlyContain.of_iso [IsRich Ω] {𝓕' : Set (Frame Ω G P)} (h : WideFramesNearlyContain 𝓕 k) (move : ∀ T ∈ 𝓕, ∀ g, T.move g ∈ 𝓕)
    (iso : ∀ U ∈ 𝓕', ∃ T ∈ 𝓕, T.IsCopy U ∧ ∀ S : Set Site, S.Countable → ∃ f : T.Iso U, Disjoint S f.new) : WideFramesNearlyContain 𝓕' k := by
  refine h.of_counts fun U m => (iso U m).imp fun T ⟨t, c, H⟩ => ⟨t, c.width.symm, ?_⟩
  rintro A rfl
  obtain ⟨f, d⟩ := H _ A.countable
  refine ⟨A.image f, rfl, ?_⟩
  rintro ι _ r s u α _ ⟨R', n, g, w, a, rfl⟩
  obtain ⟨R, n, c, -⟩ := iso R' n
  have count : (⋃ i, g i '' A.sites).Countable := Set.countable_iUnion fun _ => A.countable.image _
  obtain ⟨p, off, -⟩ := Frame.exists_moves count fun _ : Unit => R
  have sub := Set.subset_iUnion fun i => g i '' A.sites
  refine ⟨_, move R n (p ()), g, c.width.symm.trans w, ⟨fun i => (off ()).mono_right (sub i), fun i j ne => (a.leaves ne).mono
    (Set.image_mono Set.subset_union_right) (Set.image_mono Set.subset_union_right)⟩,
    congrArg (· / 2) (sum_congr rfl fun e _ => .trans ?_ (A.count_image f d a (e * s ·) u).symm)⟩
  exact count_root (c.symm.trans (.move ..)) count (Set.disjoint_iUnion_left.2 fun i => ((a.root i).mono_right (Set.image_mono Set.subset_union_right)).symm)
    (off ()).symm (fun i => (Set.image_mono A.subset).trans (sub i)) fun i => On.mono (On.image (A.on_N _) _) (sub i)

end SteinbergRankThree.Picard.Wild
