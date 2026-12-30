import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.WildPieces

noncomputable section
namespace FormsAsCovers.Labels.Degen
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding Free Good turn IsShift expressions)
open GaussianFoundations.Nullstellensatz.Spectrum (Scalars rk_pow_of_free rk_free_pow)

theorem exists_extreme {J : Type*} {K : Set (J → ℝ)} (c : IsCompact K) (n : K.Nonempty) (j₀ : J) : ∃ x ∈ K, (∀ y ∈ K, y j₀ ≤ x j₀) ∧
    ∀ y ∈ K, ∀ y' ∈ K, ∀ z ∈ Set.Icc (0 : ℝ) 1, (∀ j, x j ≤ z * y j + (1 - z) * y' j) → ∀ j, z * y j = z * x j := by
  obtain ⟨w, m, max⟩ := c.exists_isMaxOn n (continuous_apply j₀).continuousOn
  obtain ⟨x, ⟨k, l⟩, last⟩ := Galois.exists_last (c.inter_right (isClosed_le (continuous_const (y := w j₀)) (continuous_apply j₀))) ⟨w, m, le_refl (w j₀)⟩
  refine ⟨x, k, fun y m => (max m).trans l, fun y a y' b z ⟨p, q⟩ h j => ?_⟩
  obtain rfl | p := p.eq_or_lt
  · simp
  have u : y j₀ ≤ w j₀ := max a; have v : y' j₀ ≤ w j₀ := max b; have e := l.trans (h j₀)
  have a : y ∈ K ∩ {y | w j₀ ≤ y j₀} := ⟨a, show w j₀ ≤ _ by nlinarith⟩
  obtain rfl | q := q.eq_or_lt
  · rw [last y a y a 1 p 1 p fun j => by linarith [h j]]
  · rw [last y a y' ⟨b, show w j₀ ≤ _ by nlinarith⟩ z p _ (sub_pos.2 q) fun j => by linarith [h j]]

variable {N : Lin} [Sited N] {R : Set Site} {f : Site ↪ Site} {b : N.Sub Unit → N.Sub Unit → ℝ}

def Symmetric (R : Set Site) (b : N.Sub Unit → N.Sub Unit → ℝ) : Prop :=
  ∀ {g : Equiv.Perm Site} Z Z', (∀ s ∈ R, g s = s) → b (perm g Z) (perm g Z') = b Z Z'

theorem exists_symmetric (h : IsGain R b) : ∃ b' : N.Sub Unit → N.Sub Unit → ℝ, IsGain R b' ∧ Symmetric R b' ∧ b' ⊥ ⊤ = b ⊥ ⊤ ∧
    ∀ {c Z Z'}, c < b' Z Z' → ∃ g : Equiv.Perm Site, (∀ s ∈ R, g s = s) ∧ c < b (perm g Z) (perm g Z') := by
  let G := fixingSubgroup (Equiv.Perm Site) R
  have fix (g : G) : ∀ s ∈ R, g.1 s = s := fun s m => g.2 ⟨s, m⟩
  have off (g : G) {Z : N.Sub Unit} (o : On Rᶜ Z) : On Rᶜ (perm g Z) := by
    simpa only [Equiv.image_compl, Site.image_of_fix (fix g)] using On.image o g
  obtain ⟨C, c⟩ := h.bounded
  have bound {Z Z'} (o : On Rᶜ Z) (o' : On Rᶜ Z') (l : Z ≤ Z') (g : G) := abs_le.1 (c (off g o) (off g o') ((perm g.1).mono l))
  simp only [Emb.rk_eq] at bound
  have le {Z Z'} o o' (l : Z ≤ Z') := le_ciSup ⟨_, Set.forall_mem_range.2 (bound o o' l · |>.2)⟩
  refine ⟨fun Z Z' => ⨆ g : G, b (perm g Z) (perm g Z'),
    ⟨⟨C, fun o o' l => abs_le.2 ⟨(bound o o' l 1).1.trans (le o o' l 1), ciSup_le (bound o o' l · |>.2)⟩⟩, fun x y z l l' => ciSup_le fun g =>
      (h.le_add (off g x) (off g y) (off g z) (Lax.mono _ l) (Lax.mono _ l')).trans (add_le_add (le x y l g) (le y z l' g))⟩,
    fun {g} Z Z' e => ?_, by simp, fun l => (exists_lt_of_lt_ciSup l).elim fun g l => ⟨g, fix g, l⟩⟩
  exact (Equiv.mulRight (⟨g, fun s => e s s.2⟩ : G)).iSup_congr (by simp [perm_mul])

def Even {I : Type} (𝒰 : Ultrafilter I) (Q : I → Piece N f) (R : Set Site) (b : N.Sub Unit → N.Sub Unit → ℝ) (x : ℝ) : Prop :=
  ∀ {V : ∀ i, (Q i).lin.Sub Unit} {z : ℝ}, (∀ i, On Rᶜ ((Q i).raise (V i))) → Tendsto (fun i => rk (V i)) 𝒰 (𝓝 z) →
    Tendsto (fun i => b (Q i).bot ((Q i).raise (V i)) / (Q i).size) 𝒰 (𝓝 (z * x)) ∧
    Tendsto (fun i => b ((Q i).raise (V i)) (Q i).top / (Q i).size) 𝒰 (𝓝 ((1 - z) * x))

theorem exists_move (c : R.Countable) (sub : R ⊆ Set.range f) (inf : (Set.range f)ᶜ.Infinite) {Z Z' : N.Sub Unit} (o : On Rᶜ Z) (o' : On Rᶜ Z')
    (l : Z < Z') : ∃ (Q : Piece N f) (g : Equiv.Perm Site), (∀ s ∈ R, g s = s) ∧ Q.bot = perm g Z ∧ Q.top = perm g Z' := by
  obtain ⟨T, a, t, o⟩ := On.exists_countable o
  obtain ⟨U, b, u, o'⟩ := On.exists_countable o'
  obtain ⟨n, inj⟩ := Set.countable_iff_exists_injOn.1 (t.union u)
  obtain ⟨h, e⟩ := Site.exists_extend (t.union u) ((Subtype.val_injective.comp (inf.natEmbedding _).injective).comp_injOn inj)
  have k : h '' (T ∪ U) ⊆ (Set.range f)ᶜ := Set.image_subset_iff.2 fun s m => Set.mem_preimage.2 (e s m ▸ Subtype.prop _)
  obtain ⟨g, x, y⟩ := Site.exists_glue₂ c (t.union u) 1 h (by grind) (by simpa using disjoint_compl_right.mono sub k)
  rw [← Set.image_congr y, Set.image_union, Set.union_subset_iff] at k
  exact ⟨⟨⟨_, _, by simpa only [lt_iff_le_not_ge, Emb.le_iff] using l⟩, On.mono (On.image o g) k.1, On.mono (On.image o' g) k.2⟩, g, x, rfl, rfl⟩

theorem exists_even (c : R.Countable) (sub : R ⊆ Set.range f) (inf : (Set.range f)ᶜ.Infinite) {J : Type*} {F : J → N.Sub Unit → N.Sub Unit → ℝ}
    (gain : ∀ j, IsGain R (F j)) (symm : ∀ j, Symmetric R (F j)) (j₀ : J) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (Q : I → Piece N f) (x : J → ℝ), Unbounded (𝒰 : Filter I) ∧ F j₀ ⊥ ⊤ ≤ x j₀ ∧ ∀ j, Even 𝒰 Q R (F j) (x j) := by
  let pt (Q : Piece N f) (j) := F j Q.bot Q.top / Q.size
  have off {Z : N.Sub Unit} (o : On (Set.range f)ᶜ Z) : On Rᶜ Z := On.mono o (Set.compl_subset_compl.2 sub)
  choose C bound using fun j => (gain j).bounded
  have compact : IsCompact (closure (Set.range pt)) := (isCompact_univ_pi fun j => isCompact_Icc (a := -C j) (b := C j)).closure_of_subset <|
    Set.range_subset_iff.2 fun Q j _ => abs_le.1 <| by
      rw [abs_div, abs_of_pos Q.size_pos, div_le_iff₀ Q.size_pos]; exact bound j (off Q.on_bot) (off Q.on_top) Q.lt.le
  let O : Piece N f := ⟨⟨⊥, ⊤, bot_lt_iff_ne_bot.2 (ne_of_apply_ne rk (by simp))⟩, by simp, by simp⟩
  have mem Q : pt Q ∈ closure (Set.range pt) := subset_closure ⟨Q, rfl⟩
  obtain ⟨x, m, max, last⟩ := exists_extreme compact ⟨_, mem O⟩ j₀
  have : (Filter.comap pt (𝓝 x)).NeBot := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 m)
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (Filter.comap pt (𝓝 x) ×ˢ (atTop : Filter ℕ))
  refine ⟨_, 𝒰, Prod.fst, x, ⟨_, tendsto_snd.mono_left l⟩, by simpa [pt, O, Subquot.size] using max _ (mem O), fun j V z o t => ?_⟩
  have limit {Z Z' : Piece N f × ℕ → N.Sub Unit} {z} (o : ∀ i, On Rᶜ (Z i)) (o' : ∀ i, On Rᶜ (Z' i)) (l : ∀ i, Z i ≤ Z' i)
      (t : Tendsto (fun i => (rk (Z' i) - rk (Z i)) / i.1.size) 𝒰 (𝓝 z)) :
      ∃ y ∈ closure (Set.range pt), ∀ j, Tendsto (fun i => F j (Z i) (Z' i) / i.1.size) 𝒰 (𝓝 (z * y j)) := by
    have (i : Piece N f × ℕ) : ∃ Q, ∀ j, F j (Z i) (Z' i) = (rk (Z' i) - rk (Z i)) * pt Q j := by
      obtain e | e := (l i).eq_or_lt
      · exact ⟨O, fun j => by simpa [e] using bound j (o i) (o' i) (l i)⟩
      obtain ⟨Q, g, h, a, b⟩ := exists_move c sub inf (o i) (o' i) e
      exact ⟨Q, fun j => by simp [pt, Subquot.size, a, b, symm j _ _ h, mul_div_cancel₀ _ (sub_pos.2 (rk_strictMono e)).ne']⟩
    choose Q e using this
    obtain ⟨y, m, h⟩ := compact.ultrafilter_le_nhds' (𝒰.map (pt ∘ Q)) (Ultrafilter.mem_map.2 (univ_mem' fun i => mem (Q i)))
    exact ⟨y, m, fun j => (t.mul (tendsto_pi_nhds.1 h j)).congr fun i => by rw [e, mul_div_right_comm]; rfl⟩
  obtain ⟨y, a, u⟩ := limit (off ·.1.on_bot) o (fun _ => bot_le_raise ..) (t.congr fun i => by simp [Subquot.rk_raise, i.1.size_pos.ne'])
  obtain ⟨y', b, v⟩ := limit o (off ·.1.on_top) (fun _ => raise_le_top ..) ((t.const_sub 1).congr fun i => by
    rw [eq_div_iff i.1.size_pos.ne']; simp [Subquot.rk_raise, Subquot.size]; ring)
  have le j : x j ≤ z * y j + (1 - z) * y' j :=
    le_of_tendsto_of_tendsto' (tendsto_pi_nhds.1 (tendsto_comap.comp (tendsto_fst.mono_left l)) j) ((u j).add (v j)) fun i => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right ((gain j).le_add (off i.1.on_bot) (o i) (off i.1.on_top) (bot_le_raise ..) (raise_le_top ..)) i.1.size_pos.le
  have p := ge_of_tendsto' t fun _ => rk_nonneg _
  have q := le_of_tendsto' t fun _ => rk_le_one _
  exact ⟨last y a y' b z ⟨p, q⟩ le j ▸ u j, last y' b y a (1 - z) ⟨by linarith, by linarith⟩ (fun j => by linarith [le j]) j ▸ v j⟩

end FormsAsCovers.Labels.Degen
