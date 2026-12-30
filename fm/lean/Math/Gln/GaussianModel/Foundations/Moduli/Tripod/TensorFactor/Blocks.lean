import Gln.GaussianModel.Foundations.Limit.TensorFactor
import Gln.GaussianModel.Foundations.Galois.Roots.AbsorbingFactor

noncomputable section
namespace GaussianFoundations.Moduli.Tripod.Factor
open Filter Topology Lin.Sub Equiv Galois
open Limit (ind Induces le_ind ind_le mem_ind induces_lax cell owner plain block dom lift CountableBlockShift block_index_cell cell_mem_dom exists_into)
variable {L K : Lin} [Tensor L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} {S A : Set Site}
variable {Y : L.Sub κ} {B T B' T' B₂ T₂ : L.Sub Unit}

theorem rk_ind (l : B ≤ T) (X : L.Sub ι) : rk (X ⊓ T.pow ι) - rk (X ⊓ B.pow ι) = rk (ind B T X) - rk (B.pow ι) := by
  rw [ind, sup_comm, ← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (pow_mono (κ := ι) l)]

structure Times (A : Set Site) (B T B' T' B₂ T₂ : L.Sub Unit) : Prop where
  b : On A B
  t : On A T
  b' : On Aᶜ B'
  t' : On Aᶜ T'
  le : B ≤ T
  le' : B' ≤ T'
  bot : B₂ = T ⊓ B' ⊔ B ⊓ T'
  top : T₂ = T ⊓ T'

namespace Times
variable (h : Times A B T B' T' B₂ T₂)
include h

theorem rk_bot : rk B₂ = rk T * rk B' + rk B * (rk T' - rk B') :=
  h.bot ▸ isProduct_inf.rk_sup (On.indep_compl h.b h.t') (On.indep_compl h.b h.b') (On.indep_compl h.t h.b') h.le h.le'

theorem size : rk T₂ - rk B₂ = (rk T - rk B) * (rk T' - rk B') := by rw [h.rk_bot, h.top, (On.indep_compl h.t h.t').rk_inf]; ring

theorem ind_eq (x : On A X) : ind B₂ T₂ X = ind B T X ⊓ T'.pow ι ⊔ T.pow ι ⊓ B'.pow ι := by
  obtain ⟨b, t, -, t', -, -, rfl, rfl⟩ := h
  rw [ind, ind, sup_inf_pow (by indep) (by indep)]; simp only [Lin.Sub.pow_sup, Lin.Sub.pow_inf]; ac_rfl

theorem rk_ind (x : On A X) : rk (ind B₂ T₂ X) - rk (B₂.pow ι) = (rk T' - rk B') * (rk (ind B T X) - rk (B.pow ι)) := by
  have i := mem_ind h.b h.t x
  rw [h.ind_eq x, sup_comm, isProduct_inf_pow.rk_sup (On.indep_compl i h.t') (On.indep_compl i h.b') (On.indep_compl ((On A).pow h.t) h.b')
    (ind_le h.le) h.le']
  simp only [rk_pow, h.rk_bot]; ring

theorem induces {P : Class L} {π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (i : Induces P B₂ T₂ π) (l : On A ≤ P) : Induces (On A) B T π := by
  have p := mul_ne_zero_iff.1 (h.size ▸ i.pos.ne')
  refine ⟨h.b, h.t, h.le.lt_of_ne fun e => p.1 (by simp [e]), fun x y => i.le_comap (l x) (l y), fun {ι _ X} x => mul_left_cancel₀ p.2 ?_, fun f X x t => ?_⟩
  · rw [Factor.rk_ind h.le, ← h.rk_ind x, ← Factor.rk_ind i.lt.le, ← i.rk_eq (l x), h.size]; ring
  rw [← i.inf_top (l x), ← i.map f (P.inf (l x) (P.pow i.top)) inf_le_right, ← i.inf_top (P.map (l x)), h.top]
  simp only [Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 t, inf_eq_left.2 (map_le_iff.2 (t.trans (pow_le_comap _ f))), map_inf_pow (On.indep_compl x h.t')]

omit h [Tensor L] in
theorem pow_tens (B T : L.Sub Unit) : (B.pow ι).tens (T.pow κ) = (B ⊓ T).pow (ι × κ) := by simp [tens, Lin.Sub.pow_inf]

theorem bot_pow : B₂.pow (ι × κ) = (B.pow ι).tens (T'.pow κ) ⊔ (T.pow ι).tens (B'.pow κ) := by
  rw [pow_tens, pow_tens, h.bot, Lin.Sub.pow_sup, sup_comm]

variable (u : B.pow ι ≤ X) (v : X ≤ T.pow ι) (u' : B'.pow κ ≤ Y) (v' : Y ≤ T'.pow κ)
include u v u' v'

theorem bot_inf_tens : B₂.pow (ι × κ) ⊓ X.tens Y = (B.pow ι).tens Y ⊔ X.tens (B'.pow κ) := by
  rw [show X.tens Y = X.tens (T'.pow κ) ⊓ (T.pow ι).tens Y by simp [← tens_inf, v, v'], h.bot_pow, ← inf_assoc,
    sup_inf_assoc_of_le _ (tens_mono u le_rfl), sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (tens_mono le_rfl u')), sup_comm]
  simp [← tens_inf, v, v', u.trans v, u'.trans v']

theorem bot_sup_tens : B₂.pow (ι × κ) ⊔ X.tens Y = (B₂.pow _ ⊔ X.tens (T'.pow κ)) ⊓ (B₂.pow _ ⊔ (T.pow ι).tens Y) := by
  rw [sup_inf_assoc_of_le _ le_sup_left, h.bot_pow, sup_assoc _ _ ((T.pow ι).tens Y), sup_eq_right.2 (tens_mono (le_refl (T.pow ι)) u'), inf_comm,
    sup_inf_assoc_of_le _ (tens_mono u le_rfl), ← tens_inf, inf_eq_right.2 v, inf_eq_left.2 v']
  order

end Times

variable {g : Perm Site} {u v : Site ↪ Site}

def along (u : Site ↪ Site) : Emb L L := (exists_shift L u.injective).choose

theorem along_eq (x : On A X) (e : ∀ s ∈ A, g s = u s) : along u X = perm g X := (exists_shift L u.injective).choose_spec.eq x e
theorem perm_eq_along (g : Perm Site) (X : L.Sub ι) : perm g X = along g.toEmbedding X := (along_eq (on_univ X) fun _ _ => rfl).symm

theorem along_self (x : On A X) (e : ∀ s ∈ A, s = u s) : along u X = X := (along_eq (g := 1) x e).trans (perm_one X)

theorem on_along {S} (x : On S X) (m : ∀ s ∈ S, u s ∈ A) : On A (along u X) := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨g, e⟩ := Site.exists_extend t u.injective.injOn
  exact along_eq x e ▸ On.mono (On.image x g) (by grind)

theorem along_along {w : Site ↪ Site} (x : On A X) (e : ∀ s ∈ A, u (v s) = w s) : along u (along v X) = along w X := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨g, p⟩ := Site.exists_extend t v.injective.injOn
  obtain ⟨h, q⟩ := Site.exists_extend (t.image g) u.injective.injOn
  rw [along_eq x p, along_eq (On.image x g) q, ← perm_mul, along_eq x (g := h * g) fun s m => by rw [Perm.mul_apply, q _ ⟨s, m, rfl⟩, p s m, e s (l m)]]

theorem on_dom (x : On (dom F) X) (l : F ⊆ G) : On (dom G) X := On.mono x fun _ => .imp_right (@l _)

variable (L) in
structure Constant extends Subquot L Unit

namespace Constant
variable (E : Constant L)

def hi (F : Finset Site) : L.Sub Unit := F.inf fun s => along (block s) E.top
def lo (F : Finset Site) : L.Sub Unit := F.sup fun s => along (block s) E.bot ⊓ E.hi F
def mass (F : Finset Site) : ℝ := rk (E.hi F) - rk (E.lo F)

theorem on_hi (m : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) : On A (E.hi F) := (On A).finsetInf fun s h => on_along (on_univ _) fun t _ => m s h t
theorem on_lo (m : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) : On A (E.lo F) :=
  (On A).finsetSup fun s h => (On A).inf (on_along (on_univ _) fun t _ => m s h t) (E.on_hi m)
theorem lo_le (F) : E.lo F ≤ E.hi F := Finset.sup_le fun _ _ => inf_le_right
@[simp] theorem hi_empty : E.hi ∅ = ⊤ := rfl
@[simp] theorem lo_empty : E.lo ∅ = ⊥ := rfl
@[simp] theorem mass_empty : E.mass ∅ = 1 := by simp [mass]
@[simp] theorem hi_singleton (s) : E.hi {s} = along (block s) E.top := by simp [hi]
@[simp] theorem lo_singleton (s) : E.lo {s} = along (block s) E.bot := by simp [lo, E.lt.le]

theorem times (f : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) (g : ∀ s ∈ G, ∀ t, cell (s, some t) ∈ Aᶜ) :
    Times A (E.lo F) (E.hi F) (E.lo G) (E.hi G) (E.lo (F ∪ G)) (E.hi (F ∪ G)) := by
  have key {F G A} (f : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) (g : ∀ s ∈ G, ∀ t, cell (s, some t) ∈ (Aᶜ : Set Site)) :
      E.lo F ⊓ E.hi G = F.sup fun s => along (block s) E.bot ⊓ E.hi (F ∪ G) := by
    rw [lo, isProduct_inf.finsetSup fun s h => On.indep_compl ((On A).inf (on_along (on_univ _) fun t _ => f s h t) (E.on_hi f)) (E.on_hi g)]
    simp only [hi, Finset.inf_union, inf_assoc]
  refine ⟨E.on_lo f, E.on_hi f, E.on_lo g, E.on_hi g, E.lo_le _, E.lo_le _, ?_, Finset.inf_union⟩
  rw [key f g, inf_comm, key g (by simpa using f), Finset.union_comm G, sup_comm]; exact Finset.sup_union

theorem times_sdiff (l : F ⊆ G) : Times (dom F) (E.lo F) (E.hi F) (E.lo (G \ F)) (E.hi (G \ F)) (E.lo G) (E.hi G) := by
  simpa only [Finset.union_sdiff_of_subset l] using E.times (F := F) (G := G \ F) (A := dom F) (by simp) (by simp)

theorem mass_sdiff (l : F ⊆ G) : E.mass G = E.mass F * E.mass (G \ F) := (E.times_sdiff l).size

theorem mass_insert {s} (h : s ∉ F) : E.mass (insert s F) = E.mass F * E.size := by
  simpa [mass, Subquot.size] using (E.times (F := F) (G := {s}) (A := dom F) (by simp) (by simpa)).size

theorem mass_pos (F) : 0 < E.mass F := by
  induction F using Finset.induction with
  | empty => simp
  | insert s F h ih => exact E.mass_insert h ▸ mul_pos ih E.size_pos

def stage (F : Finset Site) : Subquot L Unit := ⟨E.lo F, E.hi F, (E.lo_le F).lt_of_ne fun e => (E.mass_pos F).ne' (by simp [mass, e])⟩

variable {σ : Site → Site} (h : ∀ s t, u (cell (s, some t)) = cell (σ s, some t))
include h

private theorem along_block (s) (X : L.Sub ι) : along u (along (block s) X) = along (block (σ s)) X := along_along (on_univ X) fun t _ => h s t
theorem along_hi (F) : along u (E.hi F) = E.hi (F.image σ) := by simp [hi, along_block h, Function.comp_def]
theorem along_lo (F) : along u (E.lo F) = E.lo (F.image σ) := by simp [lo, along_block h, E.along_hi h, Function.comp_def]
theorem mass_image (F : Finset Site) : E.mass (F.image σ) = E.mass F := by simp [mass, ← E.along_hi h, ← E.along_lo h]

end Constant
end GaussianFoundations.Moduli.Tripod.Factor
