import Gln.GaussianModel.Foundations.Moduli.Tripod.TensorFactor.DirectLimit
import Gln.GaussianModel.Foundations.Limit.DirectLimitSwaps

noncomputable section
namespace GaussianFoundations.Moduli.Tripod.Factor
open Lin.Sub Equiv Galois
open Limit (ind le_ind cell owner plain dom exists_into)
variable {L : Lin} [Tensor L]

theorem exists_finitary (g : Perm Site) (F : Finset Site) :
    ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ G.image k = G ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s := by
  suffices ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ (∀ s ∉ G, k s = s) ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s from
    this.imp fun k => .imp fun G h => ⟨h.1, by simpa [Finset.map_eq_image] using Finset.map_perm (σ := k) (s := G) fun s => not_imp_comm.1 (h.2.1 s), h.2.2⟩
  induction F using Finset.induction with
  | empty => exact ⟨1, ∅, by simp +contextual⟩
  | insert a F _ ih =>
    obtain ⟨k, G, l, p, q⟩ := ih
    have := k.injective; have := g.injective
    exact ⟨swap (k a) (g a) * k, {a, k a, g a} ∪ G, by grind, by simp only [Perm.mul_apply]; grind, by simp only [Perm.mul_apply]; grind⟩

theorem Constant.on_π (E : Constant L) {ι : Type} [Finite ι] {X : L.Sub ι} {F S} (x : On (dom F) X) (o : On (owner ⁻¹' S) X) : On S (E.π X) := by
  obtain ⟨A, l, a, o⟩ := On.exists_countable o
  refine ⟨_, Set.image_subset_iff.2 l, a.image owner, fun g f => ?_⟩
  rw [E.perm_π g x, along_self o (cell.surjective.forall.2 fun p m => by simp [f p.1 ⟨_, m, Limit.block_index_cell p⟩])]

theorem Constant.exactSwaps (E : Constant L) (sw : (⊤ : Class L).ExactSwaps) : (⊤ : Class E.Direct).ExactSwaps := by
  intro g R r f ι _ Y
  obtain ⟨F₀, X, h⟩ := E.exists_at Y
  obtain ⟨g', F, l, i, e⟩ := exists_finitary g F₀
  obtain ⟨k, q⟩ : ∃ k : Perm Site, ∀ s o, k (cell (s, o)) = cell (if o = none then g s else g' s, o) :=
    ⟨cell.permCongr (prodCongrLeft fun o => if o = none then g else g'), fun s o => by cases o <;> simp⟩
  have kB : perm k (E.lo F) = E.lo F := by rw [perm_eq_along, E.along_lo (σ := g') (by simp [q]), i]
  have kT : perm k (E.hi F) = E.hi F := by rw [perm_eq_along, E.along_hi (σ := g') (by simp [q]), i]
  have x := h.up l
  have y := (h.perm g).up (G := F) (Finset.image_subset_iff.2 fun s m => e s (.inl m) ▸ i ▸ Finset.mem_image_of_mem _ (l m))
  rw [along_eq (g := k) h.mem (cell.surjective.forall.2 fun ⟨s, o⟩ => by cases o <;> simp +contextual [q, e])] at y
  have w := (On _).prod (E.induces F).bot (E.induces F).top
  obtain ⟨A, m, a, o⟩ := On.exists_countable ((On _).prod ((On _).prod x.mem w) ((On _).prod y.mem w))
  obtain ⟨G, -, p, c⟩ := sw k (A ∩ owner ⁻¹' R) (a.mono (by simp))
    (cell.surjective.forall.2 fun ⟨s, o⟩ m => by have := f s (by simpa using m.2); simp [q, e s (.inr this), this])
    ((ind (E.lo F) (E.hi F) X).prod ((E.lo F).prod (E.hi F)))
  obtain ⟨C, u, v, p⟩ := On.exists_countable p
  obtain ⟨U, -, j, d⟩ := Limit.exists_infinite (r.union (a.preimage plain.injective))
  obtain ⟨t, s, z⟩ := exists_into (F := dom F ∩ owner ⁻¹' Rᶜ) a v ((j.image plain.injective.injOn).mono <| Set.image_subset_iff.2 fun s m => by
    simpa using Set.disjoint_left.1 d m)
  replace p := On.mono (T := dom F ∩ owner ⁻¹' Rᶜ) (On.image p t) (z.trans (Set.union_subset (fun s k => ⟨m k.2, fun n => u k.1 ⟨k.2, n⟩⟩) le_rfl))
  have p' := On.mono p Set.inter_subset_left
  replace s := On.fixed o s; rw [Lax.map_prod, Lin.Sub.prod_inj] at s
  rw [show perm k _ = (ind (E.lo F) (E.hi F) (perm k X)).prod ((E.lo F).prod (E.hi F)) from ?_] at c
  swap; simp [ind, kB, kT]
  replace c := c.hom (perm t).toHom; rw [s.1, s.2] at c
  replace c := (E.induces F).carries c p' x.mem y.mem le_ind le_ind; rw [x.eq, y.eq] at c
  exact ⟨_, trivial, E.on_π p' (On.mono p Set.inter_subset_right), c⟩

end GaussianFoundations.Moduli.Tripod.Factor
