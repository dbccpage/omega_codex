import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding

noncomputable section
namespace FormsAsCovers.Labels.Degen
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding Free Good turn IsShift expressions)
open GaussianFoundations.Laurent.Op (mem_turn_graph isPacking_graph exists_unit turnEmb)
open GaussianFoundations.Nullstellensatz.Spectrum (Scalars rk_pow_of_free rk_free_pow)

variable {N : Lin} {ι κ : Type} [Finite ι] [Finite κ] {R S : Set Site} {f : Site ↪ Site} {X : N.Sub ι}

@[gcongr] theorem pow_le_pow {Z Z' : N.Sub Unit} (l : Z ≤ Z') : Z.pow ι ≤ Z'.pow ι := fun _ m => mem_pow.2 fun i => l (mem_pow.1 m i)

theorem raise_lax_of_le (Q : Subquot N Unit) (l : Q.bot.pow ι ≤ X) (l' : X ≤ Q.top.pow ι) : Q.raise (Q.lax X) = X := by simp [Q.raise_lax, l, l']

theorem bot_le_raise (Q : Subquot N Unit) (V : Q.lin.Sub Unit) : Q.bot ≤ Q.raise V := by simpa using Q.le_raise V

theorem raise_le_top (Q : Subquot N Unit) (V : Q.lin.Sub Unit) : Q.raise V ≤ Q.top := by simpa using Q.raise_le V

theorem raise_pow (Q : Subquot N Unit) (V : Q.lin.Sub Unit) : Q.raise (V.pow ι) = (Q.raise V).pow ι := by
  rw [← raise_lax_of_le Q (pow_le_pow (bot_le_raise Q V)) (pow_le_pow (raise_le_top Q V)), Lax.map_pow, Q.lax_raise]

theorem turn_lax (Q : Subquot N Unit) {a : Op N} {b : Op Q.lin} (e : b.graph = Q.lax a.graph) (h : Keeps a Q.top) :
    turn b.graph (Q.lax X) ≤ Q.lax (turn a.graph X) := fun w k => by
  obtain ⟨_, n, rfl⟩ := mem_turn_graph.1 k
  obtain ⟨t, m, rfl⟩ := Q.mem_induce.1 n
  let t' i : Q.top := ⟨fun _ => a ((t i).1 ()), keeps_iff.1 h _ (t i).2⟩
  refine Q.mem_induce.2 ⟨t', mem_left.2 fun _ => mem_turn_graph.2 ⟨_, mem_left.1 m (), rfl⟩, funext fun i => ?_⟩
  exact (Tuples.mem_graph.1 (e.ge (Q.mem_induce.2 ⟨Sum.elim (fun _ => t i) fun _ => t' i, mem_left.2 fun _ => Tuples.mem_graph.2 rfl, rfl⟩))).symm

variable [Sited N]

variable (N f) in
structure Piece extends Subquot N Unit where
  on_bot : On (Set.range f)ᶜ bot
  on_top : On (Set.range f)ᶜ top

theorem fixed_via (o : On (Set.range f)ᶜ X) (g : Equiv.Perm Site) : perm (g.viaEmbedding f) X = X := On.fixed o (g.viaEmbedding_apply_of_notMem f)

theorem via_eq {g : Equiv.Perm Site} {h : Site → Site} (a : ∀ s ∉ Set.range f, h s = s) (b : ∀ s, f s ∈ S → h (f s) = f (g s)) :
    ∀ s ∈ S, g.viaEmbedding f s = h s := fun s m => by
  by_cases c : s ∈ Set.range f
  · obtain ⟨s, rfl⟩ := c; rw [g.viaEmbedding_apply, b s m]
  · rw [g.viaEmbedding_apply_of_notMem f s c, a s c]

variable (N f) in
def shift : Emb N N := (Galois.exists_shift N f.injective).choose

theorem isShift : IsShift f (shift N f) := (Galois.exists_shift N f.injective).choose_spec

variable (f) in
theorem exists_shift_eq (o : On S X) : ∃ g, shift N f X = perm g X ∧ On (f '' S) (shift N f X) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  obtain ⟨g, e⟩ := Site.exists_extend t f.injective.injOn
  exact ⟨g, isShift.eq o e, isShift.eq o e ▸ On.mono (On.image o g) (Set.image_congr e ▸ Set.image_mono l)⟩

theorem on_shift (o : On S X) : On (f '' S) (shift N f X) := (exists_shift_eq f o).choose_spec.2

theorem free_shift (h : Free X) : Free (shift N f X) := (exists_shift_eq f (on_univ X)).elim fun g e => e.1 ▸ h.perm g

theorem indep_shift {Z : N.Sub κ} (o : On (Set.range f)ᶜ Z) : Indep (shift N f X) Z := ⟨_, Set.image_univ ▸ on_shift (on_univ X), o⟩

namespace Piece
variable (Q : Piece N f)

theorem raise_aux (g : Equiv.Perm Site) (V : Q.lin.Sub ι) :
    Q.raise (Q.lax (perm (g.viaEmbedding f) (Q.raise V))) = perm (g.viaEmbedding f) (Q.raise V) :=
  raise_lax_of_le _ (by simpa [fixed_via Q.on_bot] using (perm (g.viaEmbedding f)).mono (Q.le_raise V))
    (by simpa [fixed_via Q.on_top] using (perm (g.viaEmbedding f)).mono (Q.raise_le V))

instance : Sited Q.lin where
  perm g := ⟨.mk' (fun V => Q.lax (perm (g.viaEmbedding f) (Q.raise V))) (fun _ _ => Q.raise_inj.1 (by rw [raise_aux]; simp [raise_aux]))
    (fun _ _ => Q.raise_inj.1 (by rw [raise_aux]; simp [raise_aux, Q.raise_map, fixed_via Q.on_bot]))
    (fun _ _ => Q.raise_inj.1 (by rw [raise_aux]; simp [raise_aux, Q.raise_comap, fixed_via Q.on_top])),
    fun V => mul_left_cancel₀ Q.size_pos.ne' (add_right_cancel ((Q.rk_raise (Q.lax _)).symm.trans (by rw [raise_aux, Emb.rk_eq, Q.rk_raise])))⟩
  perm_one V := show Q.lax (perm (Equiv.Perm.viaEmbeddingHom f 1) _) = _ by simp
  perm_mul g h V := show Q.lax (perm (Equiv.Perm.viaEmbeddingHom f (g * h)) _) = Q.lax (perm _ (Q.raise (Q.lax _))) by
    rw [raise_aux, map_mul, perm_mul]; rfl
  exists_fixed V := by
    obtain ⟨S, c, o⟩ := exists_on (Q.raise V)
    refine ⟨_, c.preimage f.injective, fun g h => show Q.lax _ = _ from ?_⟩
    rw [On.fixed o (via_eq (h := id) (by simp) fun s m => by rw [h s m, id]), Q.lax_raise]

theorem raise_perm (g : Equiv.Perm Site) (V : Q.lin.Sub ι) : Q.raise (perm g V) = perm (g.viaEmbedding f) (Q.raise V) := Q.raise_aux g V

theorem on_raise (c : (Set.range f)ᶜ.Countable) {V : Q.lin.Sub ι} (o : On Sᶜ V) : On (f '' S)ᶜ (Q.raise V) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  refine ⟨(Set.range f)ᶜ ∪ f '' T, Set.union_subset (by simp) ((Set.image_mono l).trans (Set.image_compl_subset f.injective)),
    c.union (t.image f), fun h e => ?_⟩
  choose u q using fun s => show h (f s) ∈ Set.range f from by_contra fun n => n ⟨s, (h.injective (e _ (.inl n))).symm⟩
  obtain ⟨U, n, v⟩ := exists_on (Q.raise V)
  obtain ⟨g, a⟩ := Site.exists_extend (t.union (n.preimage f.injective)) (f := u) fun x _ y _ k => by simpa [q] using congrArg f k
  rw [← On.congr v (via_eq (g := g) (fun s m => e s (.inl m)) fun s m => by rw [a s (.inr m), q]), ← raise_perm,
    On.fixed o fun s m => f.injective (by rw [a s (.inl m), q, e _ (.inr ⟨s, m, rfl⟩)])]

def φ : Lax N Q.lin := Q.lax.comp (shift N f).toLax

theorem φ_apply : Q.φ X = Q.lax (shift N f X) := rfl

theorem φ_perm (g) : Q.φ (perm g X) = perm g (Q.φ X) := by
  have : shift N f (perm g X) = perm (g.viaEmbedding f) (shift N f X) :=
    (isShift.comp (Galois.isShift_perm g)).congr ((Galois.isShift_perm _).comp isShift) (on_univ X) (by simp [Equiv.Perm.viaEmbedding_apply])
  rw [← Q.raise_inj, raise_perm]; simp [φ_apply, this, Q.raise_lax, fixed_via Q.on_bot, fixed_via Q.on_top]

theorem good (c : (Set.range f)ᶜ.Countable) : Good Q.φ := by
  have r {ι : Type} [Finite ι] {X : N.Sub ι} {Z} (h : Free X) (o : On (Set.range f)ᶜ Z) := rk_pow_of_free (free_shift h) (indep_shift o)
  have same {ι : Type} [Finite ι] {X : N.Sub ι} (h : Free X) : rk (Q.φ X) = rk X :=
    mul_left_cancel₀ Q.size_pos.ne' (by rw [φ_apply, Q.rk_lax, r h Q.on_top, r h Q.on_bot, Subquot.size, Emb.rk_eq]; ring)
  refine ⟨fun g _ => Q.φ_perm g, fun {ι _ A} a κ _ V i => ?_, same, fun {ι _ A B} a b s i => ?_⟩
  · obtain ⟨U, T, u, t, d, x, y⟩ := i.exists_countable
    obtain ⟨W, w, o⟩ := exists_on A
    obtain ⟨g, e, off⟩ := Site.exists_move_off u w t d
    rw [← On.fixed x e, ← φ_perm, same (a.perm g), φ_apply, ← (shift N f).rk_eq (perm g A)]
    have h₁ := free_shift (f := f) (a.perm g) ⟨_, on_shift (On.image o g), Q.on_raise c (On.compl y off.symm)⟩
    have h₂ := free_shift (a.perm g) (indep_shift ((On _).pow (κ := κ) Q.on_bot))
    generalize shift N f (perm g A) = B at h₁ h₂
    have k (Z : N.Sub Unit) : Z.pow (ι × κ) = (Z.pow κ).right ι := by ext; simp
    have lo := right_mono (κ := ι) (Q.le_raise V)
    have e : Q.lax (B.tens (Q.raise V)) = (Q.lax B).tens V := by
      rw [tens, inf_comm, Q.lax_apply, left_inf, Q.induce_inf fun x m => mem_left.2 fun _ => lo (by simpa using m)]
      simp [← Q.lax_apply, tens, inf_comm]
    refine mul_left_cancel₀ Q.size_pos.ne' ?_
    rw [← e, Q.rk_lax, k, k, tens, inf_assoc, inf_assoc, inf_of_le_left (a := (Q.raise V).right ι) (right_mono (Q.raise_le V)), inf_eq_right.2 lo, ← tens, ← tens, h₁, h₂,
      Q.rk_raise, rk_pow]
    ring
  · have h := r s Q.on_top; have h' := r i Q.on_top; have x := r a Q.on_top; have y := r b Q.on_top
    simp only [φ_apply, Hom.map_sup, Hom.map_inf] at h h' ⊢
    generalize shift N f A = A, shift N f B = B at h h' x y
    have := rk_sup_add_inf (A ⊓ Q.top.pow ι) (B ⊓ Q.top.pow ι)
    rw [← inf_inf_distrib_right] at this
    rw [← Q.raise_inj, Q.raise_sup, Q.raise_lax, Q.raise_lax, Q.raise_lax, ← sup_sup_distrib_right,
      eq_of_le_of_rk_le (a := A ⊓ Q.top.pow ι ⊔ B ⊓ Q.top.pow ι) (b := (A ⊔ B) ⊓ Q.top.pow ι) (by order)
        (by linear_combination h + h' - this - x - y + rk Q.top * rk_sup_add_inf A B)]

theorem turn_φ {a : Op N} {b : Op Q.lin} (h : Free a.graph) (e : b.graph = Q.φ a.graph) : turn (Q.φ a.graph) (Q.φ X) ≤ Q.φ (turn a.graph X) := by
  have := turn_lax (X := shift N f X) Q.1 (a := a.map (shift N f).toHom) (b := b) (by rw [e, Op.graph_map, φ_apply])
    ((turn_unit ..).ge.trans (turn_le (by simpa using free_shift h) (by simpa using indep_shift Q.on_top)))
  simpa [e, φ_apply] using this

end Piece
end FormsAsCovers.Labels.Degen
