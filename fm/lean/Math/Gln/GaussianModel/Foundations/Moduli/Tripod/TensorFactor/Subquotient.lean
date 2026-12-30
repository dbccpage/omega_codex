import Gln.GaussianModel.Foundations.Moduli.Tripod.TensorFactor.DirectLimit

noncomputable section
namespace GaussianFoundations.Moduli.Tripod.Factor
open Filter Topology Lin.Sub Equiv Galois
open Limit (ind Induces le_ind ind_le mem_ind induces_lax cell owner plain block dom lift CountableBlockShift block_index_cell cell_mem_dom exists_into)
variable {L K : Lin} [Tensor L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} {S A : Set Site}

structure Factors (S : Set Site) (B T : L.Sub Unit) (d : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι) : Prop where
  induces : Induces (On .univ) B T d
  off {ι : Type} [Finite ι] {X : L.Sub ι} : On Sᶜ X → d X = X
  map_perm {ι : Type} [Finite ι] {g : Perm Site} (X : L.Sub ι) : (∀ s ∈ S, g s = s) → d (perm g X) = perm g (d X)

theorem Constant.exists_factors (E : Constant L) (c : S.Countable) (H : CountableBlockShift S) (ob : On S E.bot) (ot : On S E.top) :
    ∃ d : ∀ {ι : Type} [Finite ι], E.Direct.Sub ι → E.Direct.Sub ι, Factors S (E.ext E.bot) (E.ext E.top) d := by
  let N (F : Finset Site) := F.image H.next ∪ {H.first}
  let B F := E.hi F ⊓ along plain E.bot ⊔ E.lo F ⊓ along plain E.top
  let T F := E.hi F ⊓ along plain E.top
  have ne (F : Finset Site) : H.first ∉ F.image H.next := by simpa using fun s _ => H.range_next.le ⟨s, rfl⟩
  have mN F : E.mass (N F) = E.mass F * E.size := by rw [← E.mass_image H.move_some F, ← E.mass_insert (ne F)]; simp [N]
  have mv {Q : L.Sub Unit} (o : On S Q) : along H.move (along plain Q) = along (block H.first) Q := along_along o H.move_none
  have t (F : Finset Site) := E.times (F := F.image H.next) (G := {H.first}) (A := dom (F.image H.next)) (fun _ m => by simp only [cell_mem_dom, m]; simp)
    (by simpa using ne F)
  have eB F : along H.move (B F) = E.lo (N F) := by rw [(t F).bot]; simp [B, mv, ob, ot, E.along_hi H.move_some, E.along_lo H.move_some]
  have eT F : along H.move (T F) = E.hi (N F) := by rw [(t F).top]; simp [T, mv, ot, E.along_hi H.move_some]
  have oN {ι : Type} [Finite ι] {F} {X : L.Sub ι} (x : On (dom F) X) : On (dom (N F)) (along H.move X) := on_along x <| cell.surjective.forall.2 <| by
    rintro ⟨s, _ | t⟩ m
    · by_cases s ∈ S <;> simp [H.move_none, H.move_off, N, *]
    · simpa [H.move_some, N] using .inr ⟨s, by simpa using m, rfl⟩
  have j F : Induces (On (dom F)) (B F) (T F) fun X => E.π (along H.move X) :=
    .comp _ (eB F ▸ eT F ▸ E.induces (N F)) ((On _).sup ((On _).inf (E.induces F).top (on_plain ..)) ((On _).inf (E.induces F).bot (on_plain ..)))
      ((On _).inf (E.induces F).top (on_plain ..)) oN
  have aQ (ι : Type) [Finite ι] F (Q : L.Sub Unit) : E.At F (ind (E.lo F) (E.hi F) ((along plain Q).pow ι)) ((E.ext Q).pow ι) := by
    rw [← Lax.map_pow, ← Lax.map_pow]; exact E.at_ind (on_plain ..)
  have cut {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) Z : X ⊓ ind (E.lo F) (E.hi F) Z = (E.lo F).pow ι ⊔ X ⊓ Z := by
    rw [ind, inf_comm, sup_inf_assoc_of_le _ h.ge, inf_assoc, inf_eq_right.2 h.le, inf_comm]
  have rank {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) :
      E.size * rk (E.π (along H.move X)) = rk (Y ⊓ (E.ext E.top).pow ι) - rk (Y ⊓ (E.ext E.bot).pow ι) := by
    have r := (j F).rk_eq h.mem; have p := (h.inf (aQ ι F E.top)).rk_eq; have q := (h.inf (aQ ι F E.bot)).rk_eq
    rw [← (along H.move).rk_eq (T F), ← (along H.move).rk_eq (B F), eT, eB, ← mass, mN] at r
    simp only [T, B, Lin.Sub.pow_inf, Lin.Sub.pow_sup, cut h] at r p q
    have l := pow_mono (κ := ι) ((along plain).mono E.lt.le); have := h.ge; have := h.le
    generalize (along plain E.bot).pow ι = b, (along plain E.top).pow ι = t at r p q l
    rw [show X ⊓ ((E.hi F).pow ι ⊓ t) = X ⊓ t by order, sup_comm, inf_comm X (_ ⊔ _), sup_inf_assoc_of_le _ (inf_le_left.trans h.ge),
      show (E.hi F).pow ι ⊓ b ⊓ X = X ⊓ b by order] at r
    have e := rk_sup_add_inf ((E.lo F).pow ι ⊓ t) (X ⊓ b); have e' := rk_sup_add_inf ((E.lo F).pow ι) (X ⊓ t)
    rw [show (E.lo F).pow ι ⊓ t ⊓ (X ⊓ b) = (E.lo F).pow ι ⊓ (X ⊓ b) by order] at e; rw [← inf_assoc, inf_eq_left.2 h.ge] at e'
    exact mul_left_cancel₀ (E.mass_pos F).ne' (by linarith [rk_sup_add_inf ((E.lo F).pow ι) (X ⊓ b)])
  have up {ι : Type} [Finite ι] {F G} {X X' : L.Sub ι} {Y} (h : E.At F X Y) (k : E.At G X' Y) (l : F ⊆ G) :
      E.π (along H.move X) = E.π (along H.move X') := by
    refine eq_of_le_of_rk_le ?_ (mul_left_cancel₀ E.size_pos.ne' ((rank k).trans (rank h).symm)).le
    refine ((j G).inf_top (on_dom h.mem l)).ge.trans ((j G).mono ((On _).inf (on_dom h.mem l) ((On _).pow (j G).top)) k.mem ?_)
    exact ((h.up l).eq_iff k).2 rfl ▸ le_sup_of_le_right (inf_le_inf_left _ (pow_mono inf_le_left))
  have ex (ι : Type) [Finite ι] (Y : E.Direct.Sub ι) : ∃ Z, ∀ {F X}, E.At F X Y → Z = E.π (along H.move X) := by
    obtain ⟨G, U, k⟩ := E.exists_at Y
    exact ⟨E.π (along H.move U), fun {F X} h => have u := h.up (G := F ∪ G) (by simp); (up k u (by simp)).trans (up h u (by simp)).symm⟩
  choose d ex using ex
  have e {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) := ex _ _ h
  have split {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) (l : Y ≤ (E.ext E.top).pow ι) : X ⊓ (T F).pow ι ⊔ (E.lo F).pow ι = X := by
    rw [Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 h.le, sup_comm, ← cut h, inf_eq_left.2 ((h.le_iff (aQ ..)).2 l)]
  have size : rk (E.ext E.top) - rk (E.ext E.bot) = E.size := by simp [Subquot.size]
  refine ⟨d _, ⟨on_univ _, on_univ _, by simpa [lt_iff_le_not_ge] using E.lt, fun {_ _ _ _ f Y Y'} _ _ l => ?_, fun {_ _ Y} _ => ?_,
    fun {ι κ _ _} f Y _ l => ?_⟩, fun {_ _ Y} o => ?_, fun {_ _ g} Y f => ?_⟩ <;> beta_reduce
  · obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    rw [e h, e k]; exact (j F).le_comap h.mem k.mem (inf_eq_left.1 (((h.fibre f k).eq_iff h).2 (inf_eq_left.2 l)))
  · obtain ⟨F, X, h⟩ := E.exists_at Y; rw [size, e h, rank h]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    have x := (On _).inf h.mem ((On _).pow (j F).top)
    have z : E.π (along H.move ((E.lo F).pow κ)) = ⊥ := by simpa [E.size_pos.ne'] using rank (E.at_bot (ι := κ) F)
    rw [e h, e (h.map f), ← (j F).inf_top h.mem, ← (j F).map f x inf_le_right]
    conv_lhs => rw [← split h l, Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
    rw [(j F).sup ((On _).map x) (E.at_bot F).mem (map_le_iff.2 (inf_le_right.trans (pow_le_comap _ f))), z, sup_bot_eq]
  · obtain ⟨A, l, a, o⟩ := On.exists_countable o
    obtain ⟨U, -, i, u⟩ := Limit.exists_infinite (c.union a)
    obtain ⟨F, X, h⟩ := exists_over o l (i.mono (by clear * - u; grind))
    rw [e h.toAt, along_self h.sites (cell.surjective.forall.2 fun p m => (H.move_off p.1 (by simpa using m) _).symm), h.eq]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    rw [e h, e (h.perm g), E.perm_π g (oN h.mem), along_along (w := (lift g).trans H.move) (on_univ X) fun _ _ => rfl,
      along_along (w := (lift g).trans H.move) (on_univ X) (cell.surjective.forall.2 fun ⟨s, o⟩ _ => ?_)]
    by_cases m : s ∈ S
    · cases o <;> simp [H.move_none s m, H.move_some, f s m, f _ H.first_mem, f _ (H.next_mem s m)]
    · simp [H.move_off s m, H.move_off (g s) fun n => m (g.injective (f _ n) ▸ n)]

end GaussianFoundations.Moduli.Tripod.Factor
