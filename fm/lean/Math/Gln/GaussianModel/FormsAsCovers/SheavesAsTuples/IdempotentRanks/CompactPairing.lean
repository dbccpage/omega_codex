import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.CompactKernel
import Gln.GaussianModel.Foundations.Sites.Independence

namespace FormsAsCovers.Tuples.Pairs
open GaussianFoundations Lin.Sub Finset

section
variable {α : Type} [Lattice α] [OrderBot α] [RankLattice α] {I K X Y : α}

def Split (I K X : α) : Prop := rk X ≤ rk (X ⊓ I) + rk (X ⊓ K)

theorem rk_inf_add_le (X Y I : α) : rk (X ⊓ I) + rk (Y ⊓ I) ≤ rk ((X ⊔ Y) ⊓ I) + rk (X ⊓ Y ⊓ I) := by
  rw [← rk_sup_add_inf, ← inf_inf_distrib_right]
  exact add_le_add (rk_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))) le_rfl

theorem rk_parts_le (X I K : α) : rk (X ⊓ I) + rk (X ⊓ K) ≤ rk X + rk (I ⊓ K) := by
  rw [← rk_sup_add_inf]
  exact add_le_add (rk_mono (sup_le inf_le_left inf_le_left)) (rk_mono (inf_le_inf inf_le_right inf_le_right))

theorem parts_le (d : I ⊓ K = ⊥) (X : α) : rk (X ⊓ I) + rk (X ⊓ K) ≤ rk X := by simpa [d, rk_bot] using rk_parts_le X I K

namespace Split

theorem symm (x : Split I K X) : Split K I X := le_of_le_of_eq x (add_comm ..)
theorem bot : Split I K ⊥ := by simp [Split, rk_bot]

variable (d : I ⊓ K = ⊥) (x : Split I K X) (y : Split I K Y)
include d x

theorem eq : rk (X ⊓ I) + rk (X ⊓ K) = rk X := (parts_le d X).antisymm x

include y

theorem spec : Split I K (X ⊔ Y) ∧ Split I K (X ⊓ Y) ∧ rk ((X ⊔ Y) ⊓ I) + rk (X ⊓ Y ⊓ I) = rk (X ⊓ I) + rk (Y ⊓ I) := by
  unfold Split at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith [rk_inf_add_le X Y I, rk_inf_add_le X Y K, parts_le d (X ⊔ Y), parts_le d (X ⊓ Y), rk_sup_add_inf X Y]

theorem sup : Split I K (X ⊔ Y) := (x.spec d y).1
theorem inf : Split I K (X ⊓ Y) := (x.spec d y).2.1

end Split
end

variable {L L' : Lin} [Tensor L] [Tensor L'] {I K X Y : L.Sub Unit} {S : Set Site}

theorem Split.map (x : Split I K X) (φ : Emb L L') : Split (φ I) (φ K) (φ X) := by simpa only [Split, ← φ.map_inf, φ.rk_eq] using x

def subs (I K : L.Sub Unit) (S : Set Site) : Set (L.Sub Unit) := {X | On S X ∧ Split I K X}

theorem bot_mem_submoduleSet : ⊥ ∈ subs I K S := ⟨Class.bot _, .bot⟩

theorem isSublattice_submoduleSet (d : I ⊓ K = ⊥) : IsSublattice (subs I K S) :=
  ⟨fun _ x _ y => ⟨Class.sup _ x.1 y.1, x.2.sup d y.2⟩, fun _ x _ y => ⟨Class.inf _ x.1 y.1, x.2.inf d y.2⟩⟩

theorem isClosed_submoduleSet : IsClosed (subs I K S) := 
  (On.closed S Unit).inter (isClosed_le (g := fun X => rk (X ⊓ I) + rk (X ⊓ K)) continuous_rk (by fun_prop))

theorem valuation_right (d : I ⊓ K = ⊥) (x : X ∈ subs I K S) : IsValuation (subs I K Sᶜ) fun Y => rk (X ⊓ Y ⊓ I) := fun Y y Z z => by
  simp only [(On.indep_compl x.1 y.1).inf_sup (On.indep_compl x.1 z.1)]
  rw [inf_inf_distrib_left X Y Z]
  exact ((x.2.inf d y.2).spec d (x.2.inf d z.2)).2.2

theorem valuation_left (d : I ⊓ K = ⊥) (y : Y ∈ subs I K Sᶜ) : IsValuation (subs I K S) fun X => rk (X ⊓ Y ⊓ I) := by
  simpa only [compl_compl, inf_comm Y] using valuation_right d y

theorem exists_agree {δ : ℝ} (pos : 0 < δ) : ∃ N, ∀ {L : Lin} [Tensor L] {I K : L.Sub Unit} {S : Set Site} {n} (X Y : Fin n → L.Sub Unit), N < n →
    I ⊓ K = ⊥ → Split I K ⊤ → (∀ a, X a ∈ subs I K S) → (∀ a, Y a ∈ subs I K Sᶜ) → ∃ a b, a ≠ b ∧ rk (X b ⊓ Y b ⊓ I) ≤ rk (X a ⊓ Y b ⊓ I) + δ := by
  obtain ⟨N, H⟩ := exists_pair pos
  refine ⟨N, fun {L} _ I K S n X Y big d top hX hY => ?_⟩
  obtain ⟨ι, _, A, B, h, t, r⟩ := exists_steps (isSublattice_submoduleSet d) bot_mem_submoduleSet ⟨Class.top _, top⟩ hX univ
  obtain ⟨κ, _, A', B', h', t', r'⟩ := exists_steps (isSublattice_submoduleSet d) bot_mem_submoduleSet ⟨Class.top _, top⟩ hY univ
  choose x hx ex using fun a => r a (mem_univ a)
  choose y hy ey using fun a => r' a (mem_univ a)
  let G (I : L.Sub Unit) (i j) := rk (B i ⊓ B' j ⊓ I) - rk (B i ⊓ A' j ⊓ I) - (rk (A i ⊓ B' j ⊓ I) - rk (A i ⊓ A' j ⊓ I))
  have nn (I i j) : 0 ≤ G I i j := by
    have := rk_inf_add_le (B i ⊓ A' j) (A i ⊓ B' j) I
    have u := rk_mono (inf_le_inf_right I (sup_le (inf_le_inf_left (B i) (h' j).2.2) (inf_le_inf_right (B' j) (h i).2.2)))
    have v : rk (B i ⊓ A' j ⊓ (A i ⊓ B' j) ⊓ I) ≤ rk (A i ⊓ A' j ⊓ I) := rk_mono fun _ m => ⟨⟨m.1.2.1, m.1.1.2⟩, m.2⟩
    simp only [G]; linarith
  have both {X Y} (x : X ∈ subs I K S) (y : Y ∈ subs I K Sᶜ) := ((x.2.inf d y.2).eq d).trans (On.indep_compl x.1 y.1).rk_inf
  have e (a b) : rk (X a ⊓ Y b ⊓ I) = ∑ i, ∑ j, x a i * y b j * G I i j := by
    rw [ex a _ (valuation_left d (hY b)) (by simp)]
    refine sum_congr rfl fun i _ => ?_
    rw [ey b _ (valuation_right d (h i).1) (by simp), ey b _ (valuation_right d (h i).2.1) (by simp), ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by simp only [G]; ring
  obtain ⟨a, b, ne, l⟩ := H (fun i => rk (B i) - rk (A i)) (fun j => rk (B' j) - rk (A' j)) (G I) x y (by simpa using big)
    (fun i => sub_nonneg.2 (rk_mono (h i).2.2)) (fun j => sub_nonneg.2 (rk_mono (h' j).2.2)) ((t rk).trans (by simp)) ((t' rk).trans (by simp))
    (fun i j => by
      have := nn K i j
      rw [abs_of_nonneg (nn I i j)]; simp only [G] at this ⊢
      linarith [both (h i).1 (h' j).1, both (h i).1 (h' j).2.1, both (h i).2.1 (h' j).1, both (h i).2.1 (h' j).2.1]) hx hy
  simp only [sub_mul (x b _), sub_mul (x b _ * _), sum_sub_distrib, ← e] at l
  exact ⟨a, b, ne, by linarith⟩

end FormsAsCovers.Tuples.Pairs
