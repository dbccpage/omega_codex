import Gln.GaussianModel.Foundations.Moduli.Tripod.TensorFactor.Blocks

noncomputable section
namespace GaussianFoundations.Moduli.Tripod.Factor
open Filter Topology Lin.Sub Equiv Galois
open Limit (ind Induces le_ind ind_le mem_ind induces_lax cell owner plain block dom lift CountableBlockShift block_index_cell cell_mem_dom exists_into)
variable {L K : Lin} [Tensor L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} {S A : Set Site}

theorem on_lift (g : Perm Site) (x : On (dom F) X) : On (dom (F.image g)) (along (lift g) X) := on_along x (cell.surjective.forall.2 (by simp))
theorem on_plain (F) (X : L.Sub ι) : On (dom F) (along plain X) := on_along (on_univ X) (by simp)

namespace Constant
variable (E : Constant L)

theorem exists_direct : ∃ (K : Lin) (_ : Ranked K) (π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι),
    (∀ F, Induces (On (dom F)) (E.lo F) (E.hi F) π) ∧ ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), ∃ F X, On (dom F) X ∧ π X = Y := by
  have i {F G} (l : F ⊆ G) := (E.times_sdiff l).induces (induces_lax (E.stage G) (on_univ _) (on_univ _)) fun _ _ _ _ => on_univ _
  let P : Families fun F => (E.stage F).lin :=
    { Mem {ι} _ Y := ∀ᶠ F in atTop, ∃ X, On (dom F) X ∧ (E.lo F).pow ι ≤ X ∧ X ≤ (E.hi F).pow ι ∧ ∀ G, F ⊆ G → (E.stage G).lax X = Y G
      top := .of_forall fun F => ⟨_, (On _).pow (i le_rfl).top, (i le_rfl).pow_le, le_rfl, fun G l => (i l).eq_top ((On _).pow (i l).top) le_rfl⟩
      inf h k := by
        filter_upwards [h, k] with F ⟨X, x, b, t, e⟩ ⟨Y, y, b', _, e'⟩
        exact ⟨_, (On _).inf x y, le_inf b b', inf_le_left.trans t, fun G l => by rw [(i l).inf x y b, e G l, e' G l]⟩
      map {_ _ _ _ f _} h := h.mono fun F ⟨X, x, _, t, e⟩ => ⟨_, (i le_rfl).mem ((On _).map (f := f) x), le_ind, ind_le (E.lo_le F),
        fun G l => by rw [(i l).induced ((On _).map x), (i l).map f x t, e G l]⟩
      comap {_ _ _ _ f _} h := h.mono fun F ⟨X, x, b, _, e⟩ => ⟨_, (i le_rfl).mem ((On _).comap (f := f) x), le_ind, ind_le (E.lo_le F),
        fun G l => by rw [(i l).induced ((On _).comap x), (i l).comap f x b, e G l]⟩ }
  have p {ι : Type} [Finite ι] {F} {X : L.Sub ι} (x : On (dom F) X) : P fun G => (E.stage G).lax X := (eventually_ge_atTop F).mono fun G l =>
    ⟨_, (i le_rfl).mem (on_dom x l), le_ind, ind_le (E.lo_le G), fun _ k => (i k).induced (on_dom x l)⟩
  obtain ⟨𝒰, u⟩ := exists_ultrafilter_le (atTop : Filter (Finset Site))
  have ev F : ∀ᶠ G in (𝒰 : Filter (Finset Site)), F ⊆ G := u (eventually_ge_atTop F)
  obtain ⟨K, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 P
  refine ⟨K, _, fun X => Λ.lim fun G => (E.stage G).lax X, fun F => ⟨(i le_rfl).bot, (i le_rfl).top, (i le_rfl).lt, fun x y l => ?_,
    fun x => tendsto_nhds_unique (((Λ.tendsto_rk (p x)).const_mul _).congr' ((ev F).mono fun G l => (i l).rk_eq x)) tendsto_const_nhds,
    fun f X x t => ?_⟩, fun Y => ?_⟩
  · rw [← Λ.lim_comap _ (p y)]; exact Λ.lim_mono (p x) (P.comap (p y)) (.of_forall fun G => Lax.le_comap _ l)
  · rw [← Λ.lim_map _ (p x)]; exact Λ.lim_congr (p ((On _).map x)) (P.map (p x)) ((ev F).mono fun G l => (i l).map f x t)
  obtain ⟨Y, y, rfl⟩ := Λ.surjective Y
  obtain ⟨F, X, x, -, -, e⟩ := Eventually.exists y
  exact ⟨F, X, x, Λ.lim_congr (p x) y ((ev F).mono e)⟩

def Direct : Lin := E.exists_direct.choose
instance : Ranked E.Direct := E.exists_direct.choose_spec.choose

def π : ∀ {ι : Type} [Finite ι], L.Sub ι → E.Direct.Sub ι := E.exists_direct.choose_spec.choose_spec.choose

theorem induces (F) : Induces (On (dom F)) (E.lo F) (E.hi F) E.π := E.exists_direct.choose_spec.choose_spec.choose_spec.1 F
theorem exists_π (Y : E.Direct.Sub ι) : ∃ F X, On (dom F) X ∧ E.π X = Y := E.exists_direct.choose_spec.choose_spec.choose_spec.2 Y

structure At (F : Finset Site) (X : L.Sub ι) (Y : E.Direct.Sub ι) : Prop where
  mem : On (dom F) X
  ge : (E.lo F).pow ι ≤ X
  le : X ≤ (E.hi F).pow ι
  eq : E.π X = Y

theorem at_ind (x : On (dom F) X) : E.At F (ind (E.lo F) (E.hi F) X) (E.π X) :=
  ⟨(E.induces F).mem x, le_ind, ind_le (E.lo_le F), (E.induces F).induced x⟩

theorem at_empty (x : On (dom ∅) X) : E.At ∅ X (E.π X) := ⟨x, by simp, by simp, rfl⟩
@[simp] theorem π_top : E.π (⊤ : L.Sub ι) = ⊤ := (E.induces ∅).eq_top (On _).top le_top
@[simp] theorem π_bot : E.π (⊥ : L.Sub ι) = ⊥ := (E.induces ∅).eq_bot (On _).bot bot_le
theorem at_bot (F) : E.At F ((E.lo F).pow ι) ⊥ := by simpa [ind] using E.at_ind (ι := ι) (On (dom F)).bot

namespace At
variable {E} {Y Y' : E.Direct.Sub ι} (h : E.At F X Y) (k : E.At F X' Y')
include h

theorem up (l : F ⊆ G) : E.At G (ind (E.lo G) (E.hi G) X) Y := h.eq ▸ E.at_ind (on_dom h.mem l)
theorem ind_eq : ind (E.lo F) (E.hi F) X = X := Limit.ind_eq h.ge h.le
theorem rk_eq : E.mass F * rk Y = rk X - rk ((E.lo F).pow ι) := h.eq ▸ (E.induces F).rk_of_le h.mem h.ge h.le

theorem map (f : Mat ι κ) : E.At F (X.map f ⊔ (E.lo F).pow κ) (Y.map f) := by
  simpa only [ind, (E.induces F).map f h.mem h.le, h.eq, inf_eq_left.2 (map_le_iff.2 (h.le.trans (pow_le_comap _ f))), sup_comm]
    using E.at_ind ((On _).map (f := f) h.mem)

theorem fibre (f : Mat ι κ) {X' Y'} (k : E.At F X' Y') : E.At F (X ⊓ X'.comap f) (Y ⊓ Y'.comap f) :=
  ⟨(On _).inf h.mem ((On _).comap k.mem), le_inf h.ge ((pow_le_comap _ f).trans (Lin.Sub.comap_mono f k.ge)), inf_le_left.trans h.le,
    by rw [(E.induces F).fibre f h.mem k.mem k.ge, h.eq, k.eq]⟩

include k

theorem sup : E.At F (X ⊔ X') (Y ⊔ Y') :=
  ⟨(On _).sup h.mem k.mem, h.ge.trans le_sup_left, sup_le h.le k.le, by rw [(E.induces F).sup h.mem k.mem h.le, h.eq, k.eq]⟩
theorem inf : E.At F (X ⊓ X') (Y ⊓ Y') := by simpa using h.fibre 1 k
theorem exc_eq_mass_mul_exc : exc X X' = E.mass F * exc Y Y' := by rw [← h.eq, ← k.eq, mass, (E.induces F).rk_sub_mul_exc_eq_exc_ind h.mem k.mem, h.ind_eq, k.ind_eq]
theorem dist_eq : dist X X' = E.mass F * dist Y Y' := by simp [dist_eq_excess_add_excess, h.exc_eq_mass_mul_exc k, k.exc_eq_mass_mul_exc h, mul_add]
theorem le_iff : X ≤ X' ↔ Y ≤ Y' := by rw [← excess_eq_zero₂, h.exc_eq_mass_mul_exc k]; simp [(E.mass_pos F).ne']
theorem eq_iff : X = X' ↔ Y = Y' := by simp only [le_antisymm_iff, h.le_iff k, k.le_iff h]

end At

theorem eventually_at (Y : E.Direct.Sub ι) : ∀ᶠ F in atTop, ∃ X, E.At F X Y := by
  obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
  exact (eventually_ge_atTop F).mono fun G l => ⟨_, E.at_ind (on_dom x l)⟩

theorem exists_at (Y : E.Direct.Sub ι) : ∃ F X, E.At F X Y := (E.eventually_at Y).exists

theorem exists_at₂ (Y : E.Direct.Sub ι) (Y' : E.Direct.Sub κ) : ∃ F X X', E.At F X Y ∧ E.At F X' Y' := by
  simpa using ((E.eventually_at Y).and (E.eventually_at Y')).exists

theorem exists_emb {ρ : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (i : ∀ F, Induces (On (dom F)) (E.lo F) (E.hi F) ρ) :
    ∃ θ : Emb E.Direct K, ∀ {ι : Type} [Finite ι] {F} {X : L.Sub ι}, On (dom F) X → θ (E.π X) = ρ X := by
  have key (ι : Type) [Finite ι] (Y : E.Direct.Sub ι) : ∃ Z, ∀ {F X}, On (dom F) X → E.π X = Y → Z = ρ X := by
    obtain ⟨G, Y, y, rfl⟩ := E.exists_π Y
    refine ⟨ρ Y, fun {F X} x e => ?_⟩
    replace x := on_dom x (G := F ∪ G) (by simp); replace y := on_dom y (G := F ∪ G) (by simp)
    exact ((i _).eq_iff y x).2 (((E.induces _).eq_iff y x).1 e.symm)
  choose θ e using key
  have a {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) := e _ _ h.mem h.eq
  refine ⟨⟨.mk' (θ _) (fun Y Y' => ?_) (fun f Y => ?_) fun f Y => ?_, fun Y => ?_⟩, fun x => e _ _ x rfl⟩
  · obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'; rw [a h, a k, a (h.inf k), (i F).inf h.mem k.mem h.ge]
  all_goals obtain ⟨F, X, h⟩ := E.exists_at Y
  · rw [a h, ← (i F).map f h.mem h.le]; exact e _ _ ((On _).map h.mem) (h.eq ▸ (E.induces F).map f h.mem h.le)
  · rw [a h, ← (i F).comap f h.mem h.ge]; exact e _ _ ((On _).comap h.mem) (h.eq ▸ (E.induces F).comap f h.mem h.ge)
  · exact (congrArg rk (a h)).trans (mul_left_cancel₀ (E.mass_pos F).ne' (((i F).rk_of_le h.mem h.ge h.le).trans h.rk_eq.symm))

private theorem exists_move (g : Perm Site) : ∃ θ : Emb E.Direct E.Direct, ∀ {ι : Type} [Finite ι] {F} {X : L.Sub ι},
    On (dom F) X → θ (E.π X) = E.π (along (lift g) X) := E.exists_emb fun F => by
  refine .comp (along (lift g)) ?_ (E.induces F).bot (E.induces F).top (on_lift g)
  rw [E.along_lo (σ := g) (by simp), E.along_hi (σ := g) (by simp)]; exact E.induces _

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

variable {E} in
protected theorem At.perm {Y} (h : E.At F X Y) (g : Perm Site) : E.At (F.image g) (along (lift g) X) (perm g Y) :=
  ⟨on_lift g h.mem, by simpa [E.along_lo (σ := g)] using (along (lift g)).mono h.ge,
    by simpa [E.along_hi (σ := g)] using (along (lift g)).mono h.le, by rw [← E.perm_π g h.mem, h.eq]⟩

def ext : SitedFieldEmbedding L E.Direct where
  toHom := .mk' (fun X => E.π (along plain X)) (fun X Y => by simpa using (E.induces ∅).inf (on_plain _ X) (on_plain _ Y))
    (fun f X => by simpa using (E.induces ∅).map f (on_plain _ X)) fun f X => by simpa using (E.induces ∅).comap f (on_plain _ X)
  rk_eq X := by simpa [Hom.mk'] using (E.at_empty (on_plain _ X)).rk_eq
  map_perm g X := .trans (congrArg E.π <| by
    rw [perm_eq_along, along_along (w := plain.trans (lift g)) (on_univ X) (by simp), along_along (w := plain.trans (lift g)) (on_univ X) (by simp)])
    (E.perm_π g (on_plain ∅ X)).symm

structure Over (A : Set Site) (F : Finset Site) (X : L.Sub ι) (Y : E.Direct.Sub ι) : Prop extends E.At F X Y where
  sites : On A X
  blocks : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A

variable {E} {Y Y' : E.Direct.Sub ι}

theorem exists_over (o : On S Y) (l : S ⊆ A) (i : (A \ S).Infinite) : ∃ F X, E.Over (owner ⁻¹' A) F X Y := by
  obtain ⟨F, X, h⟩ := E.exists_at Y
  obtain ⟨C, c, x⟩ := exists_on X
  obtain ⟨T, m, t, o⟩ := On.exists_countable o
  obtain ⟨g, f, r⟩ := exists_into t ((c.image owner).union F.countable_toSet) (i.mono (Set.sdiff_subset_sdiff_right m))
  replace r := Set.image_subset_iff.1 (r.trans (show _ ⊆ A by grind))
  exact ⟨_, _, On.fixed o f ▸ h.perm g, on_along x (cell.surjective.forall.2 fun p m => by simpa using r (.inl ⟨_, m, rfl⟩)),
    Finset.forall_mem_image.2 fun s m _ => by simpa using r (.inr m)⟩

namespace Over
variable {U : L.Sub κ} {V : E.Direct.Sub κ} (h : E.Over A F X Y) (k : E.Over Aᶜ G U V)
include h k

theorem tens : E.At (F ∪ G) ((E.lo (F ∪ G)).pow _ ⊔ X.tens U) (Y.tens V) := by
  have t := E.times h.blocks k.blocks; have i := E.induces (F ∪ G); have := i.bot
  have f : F ⊆ F ∪ G := by simp
  have g : G ⊆ F ∪ G := by simp
  have := on_dom h.mem f; have := on_dom k.mem g; have := on_dom (E.induces F).top f; have := on_dom (E.induces G).top g
  have e : (E.hi (F ∪ G)).pow (ι × κ) = ((E.hi F).pow ι).tens ((E.hi G).pow κ) := by rw [Times.pow_tens, t.top]
  refine ⟨by in_class, le_sup_left, sup_le i.pow_le (e ▸ tens_mono h.le k.le), ?_⟩
  have key {ι α μ : Type} [Finite ι] [Finite α] [Finite μ] {F X} {Y : E.Direct.Sub ι} (h : E.At F X Y) (f : α → Mat μ ι) :
      (inter fun a => Y.comap (f a)) = E.π (inter fun a => X.comap (f a)) := by
    rw [(E.induces F).inter (fun _ => (On _).comap h.mem) fun _ => (pow_le_comap ..).trans (Lin.Sub.comap_mono _ h.ge)]
    simp only [(E.induces F).comap _ h.mem h.ge, h.eq]
  rw [t.bot_sup_tens h.ge h.le k.ge k.le, i.inf (by in_class) (by in_class) le_sup_left, i.bot_sup (by in_class), i.bot_sup (by in_class),
    show Y.tens V = E.π (X.left κ) ⊓ E.π (U.right ι) from congrArg₂ _ (key h.toAt _) (key k.toAt _),
    ← i.inf_top (X := X.left κ) (by in_class), ← i.inf_top (X := U.right ι) (by in_class), e, ← tens_top, ← top_tens, ← tens_inf, ← tens_inf]
  simp [h.le, k.le]

theorem rk_tens : rk (Y.tens V) = rk Y * rk V := by
  have t := E.times h.blocks k.blocks; have := t.b; have := t.b'; have := h.sites; have := k.sites
  have r := rk_sup_add_inf ((E.lo (F ∪ G)).pow _) (X.tens U)
  rw [t.bot_inf_tens h.ge h.le k.ge k.le, rk_tens_sup_tens (by indep) (by indep) (by indep) h.ge k.ge, GaussianFoundations.rk_tens (by indep), ← h.rk_eq, ← k.rk_eq] at r
  have m : E.mass (F ∪ G) = E.mass F * E.mass G := t.size
  exact mul_left_cancel₀ (E.mass_pos (F ∪ G)).ne' (by linear_combination (h.tens k).rk_eq + r - rk Y * rk V * m)

end Over

instance : Tensor E.Direct where
  rk_tens x y := by
    obtain ⟨S, l, s, x⟩ := On.exists_countable x; obtain ⟨T, l', t, y⟩ := On.exists_countable y
    obtain ⟨U, c, i, u⟩ := Limit.exists_infinite (s.union t); obtain ⟨V, -, j, v⟩ := Limit.exists_infinite ((s.union t).union c)
    obtain ⟨_, _, h⟩ := exists_over (A := S ∪ U) x (by simp) (i.mono (by clear * - u; grind))
    obtain ⟨_, _, k⟩ := exists_over (A := (S ∪ U)ᶜ) y (by clear * - u l l'; grind) (j.mono (by clear * - v; grind))
    exact h.rk_tens k

end GaussianFoundations.Moduli.Tripod.Factor.Constant
