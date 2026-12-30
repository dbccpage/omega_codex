import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Hull

noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub
variable {L : Lin} [Tensor L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ]

structure Eigen (K : SubField L) (c : ℝ) (T : Set Site) (E : L.Sub Unit) : Prop extends Degree K c where
  countable : T.Countable
  on : On T E
  rk_eq : rk E = c
  hull_eq : hull K E = ⊤

def tilde (K : SubField L) (E : L.Sub Unit) (B : L.Sub ι) : L.Sub ι := hull K (B ⊓ E.pow ι)

variable {K : SubField L} {c : ℝ} {T : Set Site} {E : L.Sub Unit} {A B U : L.Sub ι}

@[simp] theorem tilde_mem : K (tilde K E B) := hull_mem ..
theorem le_tilde : B ⊓ E.pow ι ≤ tilde K E B := le_hull ..
theorem tilde_mono (l : A ≤ B) : tilde K E A ≤ tilde K E B := (hull K).mono (inf_le_inf_right _ l)
theorem perm_tilde (g) : perm g (tilde K E B) = tilde K (perm g E) (perm g B) := by simp [tilde]
theorem on_tilde {S} (e : On T E) (b : On S B) : On (T ∪ S) (tilde K E B) := on_hull K ((On _).inf (On.inr b) ((On _).pow (On.inl e)))

namespace Eigen
variable (h : Eigen K c T E)
include h

theorem indep (o : On Tᶜ B) : Indep B E := (On.indep_compl h.on o).symm

theorem rk_inf (k : K U) : rk (U ⊓ E.pow ι) ≤ c * rk U := by simpa [h.hull_eq, h.rk_eq, mul_comm] using h.rk_inf_le (E.pow ι) k

theorem rk_tilde (o : On Tᶜ B) : rk (tilde K E B) = rk B := by
  refine mul_left_cancel₀ h.pos.ne' (((h.rk_le _).antisymm ((rk_mono (le_inf le_tilde inf_le_right)).trans (h.rk_inf tilde_mem))).trans ?_)
  rw [rk_inf_pow (h.indep o), h.rk_eq, mul_comm]

theorem tilde_inf_pow (o : On Tᶜ B) : tilde K E B ⊓ E.pow ι = B ⊓ E.pow ι :=
  .symm <| eq_of_le_of_rk_le (le_inf le_tilde inf_le_right) <| (h.rk_inf tilde_mem).trans <| by
    rw [rk_inf_pow (h.indep o), h.rk_tilde o, h.rk_eq, mul_comm]

theorem tilde_of_mem (o : On Tᶜ B) (k : K B) : tilde K E B = B := eq_of_le_of_rk_le (hull_le k inf_le_left) (h.rk_tilde o).ge

theorem tilde_map (f : Mat ι κ) (o : On Tᶜ B) : tilde K E (B.map f) = (tilde K E B).map f := by
  rw [tilde, ← map_inf_pow (h.indep o), hull_map, tilde]

theorem tilde_sup (a : On Tᶜ A) (b : On Tᶜ B) : tilde K E (A ⊔ B) = tilde K E A ⊔ tilde K E B := by
  simp only [tilde, sup_inf_pow (h.indep a) (h.indep b), hull_sup]

theorem tilde_inf (a : On Tᶜ A) (b : On Tᶜ B) : tilde K E (A ⊓ B) = tilde K E A ⊓ tilde K E B := by
  refine eq_of_le_of_rk_le (le_inf (tilde_mono inf_le_left) (tilde_mono inf_le_right)) ?_
  have := rk_sup_add_inf (tilde K E A) (tilde K E B)
  rw [← h.tilde_sup a b] at this
  linarith [rk_sup_add_inf A B, h.rk_tilde a, h.rk_tilde b, h.rk_tilde ((On _).sup a b), h.rk_tilde ((On _).inf a b)]

theorem tilde_comap (f : Mat κ ι) (o : On Tᶜ B) : tilde K E (B.comap f) = (tilde K E B).comap f := by
  refine eq_of_le_of_rk_le (map_le_iff.1 (h.tilde_map f ((On _).comap o) ▸ tilde_mono (map_le_iff.2 le_rfl))) ?_
  have := h.rk_tilde (B := map f ⊤ ⊔ B) (by in_class)
  rw [h.tilde_sup (by in_class) o, h.tilde_map f (On _).top, h.tilde_of_mem (On _).top K.top] at this
  rw [h.rk_tilde ((On _).comap o), rk_comap, rk_comap, exc, this, h.rk_tilde o, exc]

def emb : PartialRankEmbedding (On (L := L) Tᶜ) L := ⟨⟨tilde K E, h.tilde_inf, fun f _ => h.tilde_map f, fun f _ => h.tilde_comap f⟩, h.rk_tilde⟩

@[simp] theorem emb_apply : h.emb B = tilde K E B := rfl

end Eigen

structure Split (K : SubField L) (c : ℝ) (T : Set Site) (E Y : L.Sub Unit) : Prop extends Eigen K c T E where
  on' : On T Y
  disjoint : Disjoint E Y
  le {g : Equiv.Perm Site} : Disjoint T (g '' T) → tilde K E (perm g E) ≤ Y ⊔ perm g E

theorem Split.le' {Y} (h : Split K c T E Y) {g : Equiv.Perm Site} (d : Disjoint T (g '' T)) : tilde K E (perm g E) ≤ perm g Y ⊔ E := by
  simpa [tilde, inf_comm] using (perm g).mono (h.le (g := g⁻¹) (Set.disjoint_left.2 fun _ a ⟨s, b, e⟩ => d.notMem_of_mem_left b ⟨_, a, by simp [← e]⟩))

end GaussianFoundations.Integers.Criterion
