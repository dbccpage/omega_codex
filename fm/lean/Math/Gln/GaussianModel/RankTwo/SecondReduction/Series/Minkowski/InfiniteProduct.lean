import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Semistable
import Gln.GaussianModel.Foundations.Limit.DirectLimitSwaps

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Limit Filter Topology Lin.Sub Equiv
variable {L K : Lin} [World L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} {S A : Set Site}

variable (L) in
structure Piece where
  top : L.Sub Unit
  x : ℝ
  pos : 0 < rk top
  semistable : Semistable x top
  c4 : Splitting.C4 L

namespace Piece
variable (E : Piece L)

def hi (F : Finset Site) : L.Sub Unit := F.inf fun s => along (block s) E.top

@[simp] theorem hi_empty : E.hi ∅ = ⊤ := rfl
theorem hi_union : E.hi (F ∪ G) = E.hi F ⊓ E.hi G := Finset.inf_union
theorem hi_sdiff (l : F ⊆ G) : E.hi G = E.hi F ⊓ E.hi (G \ F) := by rw [← hi_union, Finset.union_sdiff_of_subset l]
theorem on_hi (m : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A := by simp) : On A (E.hi F) := (On A).finsetInf fun s h => on_along (on_univ _) fun t _ => m s h t
theorem indep_hi (x : On (dom F) X) : Indep X (E.hi (G \ F)) := On.indep_compl x E.on_hi
theorem rk_sdiff (l : F ⊆ G) : rk (E.hi G) = rk (E.hi F) * rk (E.hi (G \ F)) := by rw [E.hi_sdiff l, (E.indep_hi E.on_hi).rk_inf]

theorem hi_spec (F) : 0 < rk (E.hi F) ∧ Semistable (F.card * E.x) (E.hi F) := by
  induction F using Finset.induction with
  | empty => simpa using semistable_neutral Neutral.top
  | insert s F h ih =>
    have i := On.indep_compl (E.on_hi (A := dom F) (F := F)) (E.on_hi (F := {s}) (by simpa))
    obtain ⟨g, e⟩ := exists_perm_eq (block s) E.top
    rw [Finset.card_insert_of_notMem h, ← Finset.union_singleton, hi_union]
    rw [show E.hi {s} = perm g E.top by simpa [hi]] at i ⊢
    exact ⟨by simpa [i.rk_inf] using mul_pos ih.1 E.pos, by simpa [add_mul] using ih.2.inf (E.semistable.perm g) i⟩

theorem rk_pos (F) : 0 < rk (E.hi F) := (E.hi_spec F).1

def stage (F : Finset Site) : Subquot L Unit := ⟨⊥, E.hi F, bot_le.lt_of_ne fun e => (E.rk_pos F).ne' (by simp [← e])⟩

theorem along_hi {u : Site ↪ Site} {σ : Site → Site} (h : ∀ s t, u (cell (s, some t)) = cell (σ s, some t)) (F) : along u (E.hi F) = E.hi (F.image σ) := by
  simp [hi, fun s => along_along (u := u) (v := block s) (w := block (σ s)) (on_univ E.top) fun t _ => h s t, Function.comp_def]

theorem induces_stage (l : F ⊆ G) : Induces (On (dom F)) ⊥ (E.hi F) (E.stage G).lax.toFun := by
  have i : Induces _ ⊥ (E.hi G) _ := induces_lax (E.stage G) (on_univ _) (on_univ _)
  refine ⟨Class.bot _, E.on_hi, (E.stage F).lt, fun _ _ => Lax.le_comap _, fun {ι _ X} x => mul_left_cancel₀ (E.rk_pos (G \ F)).ne' ?_, fun f X x t => ?_⟩
  · have := i.rk_eq (on_univ X)
    rw [E.rk_sdiff l, E.hi_sdiff l, Lin.Sub.pow_inf, ← inf_assoc, rk_inf_pow (E.indep_hi (Class.inf _ x (Class.pow _ E.on_hi)))] at this
    simp only [pow_bot, inf_bot_eq, rk_bot] at this ⊢; linarith
  rw [← i.inf_top (on_univ X), ← i.map f (on_univ _) inf_le_right, ← i.inf_top (on_univ (X.map f)), E.hi_sdiff l]
  simp only [Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 t, inf_eq_left.2 (map_le_iff.2 (t.trans (pow_le_comap _ f))), map_inf_pow (E.indep_hi x)]

theorem exists_direct : ∃ (K : Lin) (_ : Ranked K) (π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι),
    (∀ F, Induces (On (dom F)) ⊥ (E.hi F) π) ∧ ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), ∃ F X, On (dom F) X ∧ π X = Y := by
  have i {F G : Finset Site} (l : F ⊆ G) := E.induces_stage l
  let P : Families fun F => (E.stage F).lin :=
    { Mem {ι} _ Y := ∀ᶠ F in atTop, ∃ X, On (dom F) X ∧ X ≤ (E.hi F).pow ι ∧ ∀ G, F ⊆ G → (E.stage G).lax X = Y G
      top := .of_forall fun F => ⟨_, (On _).pow (i le_rfl).top, le_rfl, fun G l => (i l).eq_top ((On _).pow (i l).top) le_rfl⟩
      inf h k := by
        filter_upwards [h, k] with F ⟨X, x, t, e⟩ ⟨Y, y, _, e'⟩
        exact ⟨_, (On _).inf x y, inf_le_left.trans t, fun G l => by rw [(i l).inf x y (by simp), e G l, e' G l]⟩
      map {_ _ _ _ f _} h := h.mono fun F ⟨X, x, t, e⟩ => ⟨_, (i le_rfl).mem ((On _).map (f := f) x), ind_le bot_le,
        fun G l => by rw [(i l).induced ((On _).map x), (i l).map f x t, e G l]⟩
      comap {_ _ _ _ f _} h := h.mono fun F ⟨X, x, _, e⟩ => ⟨_, (i le_rfl).mem ((On _).comap (f := f) x), ind_le bot_le,
        fun G l => by rw [(i l).induced ((On _).comap x), (i l).comap f x (by simp), e G l]⟩ }
  have p {ι : Type} [Finite ι] {F} {X : L.Sub ι} (x : On (dom F) X) : P fun G => (E.stage G).lax X := (eventually_ge_atTop F).mono fun G l =>
    ⟨_, (i le_rfl).mem (on_dom x l), ind_le bot_le, fun _ k => (i k).induced (on_dom x l)⟩
  obtain ⟨𝒰, u⟩ := exists_ultrafilter_le (atTop : Filter (Finset Site))
  have ev F : ∀ᶠ G in (𝒰 : Filter (Finset Site)), F ⊆ G := u (eventually_ge_atTop F)
  obtain ⟨K, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 P
  refine ⟨K, _, fun X => Λ.lim fun G => (E.stage G).lax X, fun F => ⟨(i le_rfl).bot, (i le_rfl).top, (i le_rfl).lt, fun x y l => ?_,
    fun x => tendsto_nhds_unique (((Λ.tendsto_rk (p x)).const_mul _).congr' ((ev F).mono fun G l => (i l).rk_eq x)) tendsto_const_nhds,
    fun f X x t => ?_⟩, fun Y => ?_⟩
  · rw [← Λ.lim_comap _ (p y)]; exact Λ.lim_mono (p x) (P.comap (p y)) (.of_forall fun G => Lax.le_comap _ l)
  · rw [← Λ.lim_map _ (p x)]; exact Λ.lim_congr (p ((On _).map x)) (P.map (p x)) ((ev F).mono fun G l => (i l).map f x t)
  obtain ⟨Y, y, rfl⟩ := Λ.surjective Y
  obtain ⟨F, X, x, -, e⟩ := Eventually.exists y
  exact ⟨F, X, x, Λ.lim_congr (p x) y ((ev F).mono e)⟩

def Direct : Lin := E.exists_direct.choose
instance : Ranked E.Direct := E.exists_direct.choose_spec.choose

def π : ∀ {ι : Type} [Finite ι], L.Sub ι → E.Direct.Sub ι := E.exists_direct.choose_spec.choose_spec.choose

theorem induces (F) : Induces (On (dom F)) ⊥ (E.hi F) E.π := E.exists_direct.choose_spec.choose_spec.choose_spec.1 F
theorem exists_π (Y : E.Direct.Sub ι) : ∃ F X, On (dom F) X ∧ E.π X = Y := E.exists_direct.choose_spec.choose_spec.choose_spec.2 Y

@[simp] theorem π_top : E.π (⊤ : L.Sub ι) = ⊤ := (E.induces ∅).eq_top (On _).top le_top
@[simp] theorem π_bot : E.π (⊥ : L.Sub ι) = ⊥ := (E.induces ∅).eq_bot (On _).bot bot_le
theorem π_inf (x : On (dom F) X) (y : On (dom F) X') : E.π (X ⊓ X') = E.π X ⊓ E.π X' := (E.induces F).inf x y (by simp)
theorem π_comap (f : Mat κ ι) (x : On (dom F) X) : E.π (X.comap f) = (E.π X).comap f := (E.induces F).comap f x (by simp)

theorem π_tens {Y : L.Sub κ} (x : On (dom F) X) (y : On (dom F) Y) : E.π (X.tens Y) = (E.π X).tens (E.π Y) := by
  have key {ι α μ : Type} [Finite ι] [Finite α] [Finite μ] {X : L.Sub ι} (x : On (dom F) X) (f : α → Mat μ ι) :
      E.π (inter fun a => X.comap (f a)) = inter fun a => (E.π X).comap (f a) := by
    simp only [(E.induces F).inter (fun a => (On _).comap (f := f a) x) (by simp), E.π_comap _ x]
  exact (E.π_inf (Class.left _ x) (Class.right _ y)).trans (congrArg₂ _ (key x _) (key y _))

structure At (F : Finset Site) (X : L.Sub ι) (Y : E.Direct.Sub ι) : Prop where
  mem : On (dom F) X
  le : X ≤ (E.hi F).pow ι
  eq : E.π X = Y

theorem at_inf (x : On (dom F) X) : E.At F (X ⊓ (E.hi F).pow ι) (E.π X) := ⟨Class.inf _ x (Class.pow _ E.on_hi), inf_le_right, (E.induces F).inf_top x⟩
theorem at_empty (x : On (dom ∅) X) : E.At ∅ X (E.π X) := ⟨x, by simp, rfl⟩
theorem at_bot (F) : E.At F (⊥ : L.Sub ι) ⊥ := ⟨Class.bot _, bot_le, E.π_bot⟩

namespace At
variable {E} {Y Y' : E.Direct.Sub ι} (h : E.At F X Y) (k : E.At F X' Y')
include h

theorem up (l : F ⊆ G) : E.At G (X ⊓ (E.hi (G \ F)).pow ι) Y := by
  simpa only [E.hi_sdiff l, Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 h.le, h.eq] using E.at_inf (on_dom h.mem l)

theorem rk_eq : rk X = rk (E.hi F) * rk Y := by simpa [rk_bot, h.eq] using ((E.induces F).rk_of_le h.mem (by simp) h.le).symm

theorem map (f : Mat ι κ) : E.At F (X.map f) (Y.map f) :=
  ⟨Class.map _ h.mem, map_le_iff.2 (h.le.trans (pow_le_comap _ f)), h.eq ▸ (E.induces F).map f h.mem h.le⟩

theorem fibre (f : Mat ι κ) {X' Y'} (k : E.At F X' Y') : E.At F (X ⊓ X'.comap f) (Y ⊓ Y'.comap f) :=
  ⟨(On _).inf h.mem ((On _).comap k.mem), inf_le_left.trans h.le, by rw [(E.induces F).fibre f h.mem k.mem (by simp), h.eq, k.eq]⟩

theorem prod {X' : L.Sub κ} {Y'} (k : E.At F X' Y') : E.At F (X.prod X') (Y.prod Y') := by
  have := ((E.at_inf (On (dom F)).top).fibre .fst h).fibre .snd k
  rwa [π_top, top_inf_eq, top_inf_eq, inf_assoc, inf_eq_right.2] at this
  exact (Lin.Sub.prod_mono h.le k.le).trans (by rw [← Lin.Sub.pow_sum])

include k

theorem sup : E.At F (X ⊔ X') (Y ⊔ Y') := ⟨(On _).sup h.mem k.mem, sup_le h.le k.le, by rw [(E.induces F).sup h.mem k.mem h.le, h.eq, k.eq]⟩
theorem inf : E.At F (X ⊓ X') (Y ⊓ Y') := by simpa using h.fibre 1 k
theorem excess_eq_rank_mul_excess : exc X X' = rk (E.hi F) * exc Y Y' := by rw [exc, exc, (h.sup k).rk_eq, k.rk_eq, mul_sub]
theorem dist_eq : dist X X' = rk (E.hi F) * dist Y Y' := by simp [dist_eq_excess_add_excess, h.excess_eq_rank_mul_excess k, k.excess_eq_rank_mul_excess h, mul_add]
theorem le_iff : X ≤ X' ↔ Y ≤ Y' := by rw [← excess_eq_zero₂, h.excess_eq_rank_mul_excess k, mul_eq_zero_iff_left (E.rk_pos F).ne', excess_eq_zero₂]
theorem eq_iff : X = X' ↔ Y = Y' := by simp only [le_antisymm_iff, h.le_iff k, k.le_iff h]

end At

theorem eventually_at (Y : E.Direct.Sub ι) : ∀ᶠ F in atTop, ∃ X, E.At F X Y := by
  obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
  exact (eventually_ge_atTop F).mono fun G l => ⟨_, E.at_inf (on_dom x l)⟩

theorem exists_at (Y : E.Direct.Sub ι) : ∃ F X, E.At F X Y := (E.eventually_at Y).exists

theorem exists_at₂ (Y : E.Direct.Sub ι) (Y' : E.Direct.Sub κ) : ∃ F X X', E.At F X Y ∧ E.At F X' Y' := by
  simpa using ((E.eventually_at Y).and (E.eventually_at Y')).exists

theorem exists_emb {ρ : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (i : ∀ F, Induces (On (dom F)) ⊥ (E.hi F) ρ) :
    ∃ θ : Emb E.Direct K, ∀ {ι : Type} [Finite ι] {F} {X : L.Sub ι}, On (dom F) X → θ (E.π X) = ρ X := by
  have key (ι : Type) [Finite ι] (Y : E.Direct.Sub ι) : ∃ Z, ∀ {F X}, On (dom F) X → E.π X = Y → Z = ρ X := by
    obtain ⟨G, Y, y, rfl⟩ := E.exists_π Y
    refine ⟨ρ Y, fun {F X} x e => ?_⟩
    replace x := on_dom x (G := F ∪ G) (by simp); replace y := on_dom y (G := F ∪ G) (by simp)
    exact ((i _).eq_iff y x).2 (((E.induces _).eq_iff y x).1 e.symm)
  choose θ e using key
  have a {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) := e _ _ h.mem h.eq
  refine ⟨⟨.mk' (θ _) (fun Y Y' => ?_) (fun f Y => ?_) fun f Y => ?_, fun Y => ?_⟩, fun x => e _ _ x rfl⟩
  · obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'; rw [a h, a k, a (h.inf k), (i F).inf h.mem k.mem (by simp)]
  all_goals obtain ⟨F, X, h⟩ := E.exists_at Y
  · rw [a h, a (h.map f), (i F).map f h.mem h.le]
  · rw [a h, ← (i F).comap f h.mem (by simp)]; exact e _ _ ((On _).comap h.mem) (h.eq ▸ E.π_comap f h.mem)
  · exact (congrArg rk (a h)).trans (mul_left_cancel₀ (E.rk_pos F).ne' (by simpa [rk_bot, ← h.rk_eq] using (i F).rk_of_le h.mem (by simp) h.le))

private theorem exists_move (g : Perm Site) : ∃ θ : Emb E.Direct E.Direct, ∀ {ι : Type} [Finite ι] {F} {X : L.Sub ι},
    On (dom F) X → θ (E.π X) = E.π (along (lift g) X) := E.exists_emb fun F => by
  refine .comp (along (lift g)) ?_ (E.induces F).bot (E.induces F).top (on_lift g)
  rw [Lax.map_bot, E.along_hi (σ := g) (by simp)]; exact E.induces _

instance : Sited E.Direct where
  perm g := (E.exists_move g).choose
  perm_one Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    rw [(E.exists_move _).choose_spec x, along_self x (cell.surjective.forall.2 (by simp))]
  perm_mul g h Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    rw [(E.exists_move _).choose_spec x, (E.exists_move _).choose_spec x, (E.exists_move _).choose_spec (on_lift h x),
      along_along (w := lift (g * h)) x (cell.surjective.forall.2 (by simp))]
  exists_fixed Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    obtain ⟨A, a, o⟩ := exists_on X
    refine ⟨_, a.image owner, fun g f => ?_⟩
    rw [(E.exists_move _).choose_spec x, along_self o (cell.surjective.forall.2 fun p m => by simp [f p.1 ⟨_, m, block_index_cell p⟩])]

theorem perm_π (g) (x : On (dom F) X) : perm g (E.π X) = E.π (along (lift g) X) := (E.exists_move g).choose_spec x

theorem on_π (x : On (dom F) X) (o : On (owner ⁻¹' S) X) : On S (E.π X) := by
  obtain ⟨A, l, a, o⟩ := On.exists_countable o
  refine ⟨_, Set.image_subset_iff.2 l, a.image owner, fun g f => ?_⟩
  rw [E.perm_π g x, along_self o (cell.surjective.forall.2 fun p m => by simp [f p.1 ⟨_, m, block_index_cell p⟩])]

variable {E} in
protected theorem At.perm {Y} (h : E.At F X Y) (g : Perm Site) : E.At (F.image g) (along (lift g) X) (perm g Y) :=
  ⟨on_lift g h.mem, by simpa [E.along_hi (σ := g)] using (along (lift g)).mono h.le, by rw [← E.perm_π g h.mem, h.eq]⟩

end Piece
end RankTwoForms.Integers.Minkowski
