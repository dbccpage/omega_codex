import Gln.GaussianModel.QuaternionForms.Length.Gauge
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace FormsAsCovers.Tests.Sec
open Finset
open scoped ENNReal
variable {Λ C M : Type} [Ring Λ] [CommRing C] [AddCommGroup M] [Module Λ M] [Module C M] [SMulCommClass C Λ M] {N I : ℕ → Submodule Λ M} {f g : C} {a : ℕ} {v : M}

variable (Λ M) in
abbrev mul (f : C) : M →ₗ[Λ] M := DistribSMul.toLinearMap Λ M f

def Raises (N : ℕ → Submodule Λ M) (f : C) : Prop := ∀ ⦃a v⦄, v ∈ N a → f • v ∈ N (a + 1)

omit [SMulCommClass C Λ M] in
theorem Raises.pow (h : Raises N f) (m : v ∈ N a) (n : ℕ) : f ^ n • v ∈ N (a + n) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', mul_smul]; exact h ih

def tors (I : ℕ → Submodule Λ M) (f : C) (a : ℕ) : Submodule Λ M where
  carrier := {v | ∀ᶠ n in .atTop, f ^ n • v ∈ I (a + n)}
  zero_mem' := by simp
  add_mem' h k := (h.and k).mono fun _ h => by rw [smul_add]; exact add_mem h.1 h.2
  smul_mem' c _ h := Filter.Eventually.mono h fun _ h => by rw [smul_comm]; exact Submodule.smul_mem _ _ h

theorem Raises.mem_tors (h : Raises I f) : v ∈ tors I f a ↔ ∃ n, f ^ n • v ∈ I (a + n) := by
  refine ⟨Filter.Eventually.exists, fun ⟨n, m⟩ => Filter.eventually_atTop.2 ⟨n, fun k l => ?_⟩⟩
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  rw [pow_add, mul_comm, mul_smul, ← add_assoc]; exact h.pow m k

variable {k : Type} [CommRing k] [Algebra k C] {V : Submodule k C} (h : ∀ f ∈ V, Raises I f)

section
include h

theorem tors_add (hf : f ∈ V) (hg : g ∈ V) (p : v ∈ tors I f a) (q : v ∈ tors I g a) : v ∈ tors I (f + g) a := by
  obtain ⟨n, e⟩ := Filter.eventually_atTop.1 (Filter.Eventually.and p q)
  refine (h _ (add_mem hf hg)).mem_tors.2 ⟨n + n, ?_⟩
  rw [(Commute.all f g).add_pow', sum_smul]
  refine sum_mem fun ⟨i, j⟩ m => smul_assoc (Nat.choose _ _) (_ : C) v ▸ nsmul_mem ?_ _
  replace m : i + j = n + n := by simpa using m
  by_cases l : n ≤ i
  · rw [mul_comm, mul_smul, ← m, ← add_assoc]; exact (h g hg).pow (e i l).1 j
  · rw [mul_smul, ← m, add_comm i, ← add_assoc]; exact (h f hf).pow (e j (by omega)).2 i

theorem tors_smul (hf : f ∈ V) (c : k) (p : v ∈ tors I f a) : v ∈ tors I (c • f) a := by
  obtain ⟨n, e⟩ := (h f hf).mem_tors.1 p
  refine (h _ (V.smul_mem c hf)).mem_tors.2 ⟨n + 1, ?_⟩
  rw [smul_pow, pow_succ' f, ← smul_mul_assoc, mul_smul]
  exact h _ (V.smul_mem _ hf) e

variable {t : ℝ → k} (u : Pairwise fun x y => IsUnit (t x - t y)) (hf : f ∈ V) (hg : g ∈ V)
include u hf hg

theorem tors_pair {x y : ℝ} (n : x ≠ y) (p : v ∈ tors I (f + t x • g) a) (q : v ∈ tors I (f + t y • g) a) : v ∈ tors I f a ⊓ tors I g a := by
  have m x := add_mem hf (V.smul_mem (t x) hg)
  obtain ⟨c, e⟩ := (u n).exists_left_inv
  have b := tors_add h (V.smul_mem c (m x)) (V.smul_mem (-c) (m y)) (tors_smul h (m x) c p) (tors_smul h (m y) (-c) q)
  rw [show c • (f + t x • g) + -c • (f + t y • g) = g by linear_combination (norm := module) e • g] at b
  exact ⟨by simpa using tors_add h (m x) (V.smul_mem (-t x) hg) p (tors_smul h hg _ b), b⟩

theorem tors_indep {x : ℝ} {s : Finset ℝ} (n : x ∉ s) (p : v ∈ tors I (f + t x • g) a) (q : v ∈ s.sup fun y => tors I (f + t y • g) a) :
    v ∈ tors I f a ⊓ tors I g a := by
  have m x := h _ (add_mem hf (V.smul_mem (t x) hg))
  have up {x a v} y n (p : v ∈ tors I (f + t x • g) a) : (f + t y • g) ^ n • v ∈ tors I (f + t x • g) (a + n) :=
    Filter.Eventually.mono p fun j p => by rw [smul_comm, add_right_comm]; exact (m y).pow p n
  suffices ∀ a v w, v ∈ tors I (f + t x • g) a → w ∈ (s.sup fun y => tors I (f + t y • g) a) → v - w ∈ I a → v ∈ tors I f a ⊓ tors I g a from
    this a v v p q (by simp)
  clear p q
  induction s using Finset.cons_induction with
  | empty =>
    rintro a v w - (rfl : w = 0) e
    exact ⟨(h f hf).mem_tors.2 ⟨0, by simpa using e⟩, (h g hg).mem_tors.2 ⟨0, by simpa using e⟩⟩
  | cons y s _ ih =>
    intro a v w p q e
    rw [mem_cons, not_or] at n
    rw [sup_cons] at q
    obtain ⟨w', q', w, q₂, rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨j, e⟩ := (m y).mem_tors.1 (add_mem ((m y).mem_tors (v := v - (w' + w)).2 ⟨0, by simpa using e⟩) q')
    have le : (s.sup fun y => tors I (f + t y • g) a) ≤ (s.sup fun y => tors I (f + t y • g) (a + j)).comap (mul Λ M ((f + t y • g) ^ j)) :=
      Finset.sup_le fun z l _ p => le_sup (f := fun y => tors I (f + t y • g) (a + j)) l (up y j p)
    have := ih n.2 _ _ ((f + t y • g) ^ j • w) (up y j p) (le q₂) (by convert e using 1; module)
    obtain ⟨i, e⟩ := (m y).mem_tors.1 (tors_add h hf (V.smul_mem (t y) hg) this.1 (tors_smul h hg _ this.2))
    exact tors_pair h u hf hg n.1 p ((m y).mem_tors.2 ⟨j + i, by rwa [pow_add, mul_comm, mul_smul, ← add_assoc]⟩)

theorem countable_tors (G : QuaternionForms.Gauge Λ) {W : Submodule Λ M} (fin : G W ⊥ ≠ ∞) (a) :
    {x | G (W ⊓ tors I (f + t x • g) a) (tors I f a ⊓ tors I g a) ≠ 0}.Countable := by
  set Z := tors I f a ⊓ tors I g a
  have le x : Z ≤ tors I (f + t x • g) a := fun _ m => tors_add h hf (V.smul_mem _ hg) m.1 (tors_smul h hg _ m.2)
  refine Summable.countable_support_ennreal (ne_top_of_le_ne_top fin (ENNReal.summable.tsum_le_of_sum_le fun s => ?_))
  refine le_trans ?_ (G.mono (X := s.sup fun x => W ⊓ tors I (f + t x • g) a) (Y := Z) (Finset.sup_le fun _ _ => inf_le_left) bot_le)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s n ih =>
    rw [sum_cons, sup_cons, sup_comm, G.sup_left, add_comm]
    refine add_le_add ih ((G.anti_right ?_).trans (G.self_inf ..).le)
    rintro v ⟨⟨-, p⟩, q⟩
    obtain ⟨w, q', z, m, rfl⟩ := Submodule.mem_sup.1 q
    exact add_mem (tors_indep h u hf hg n ((add_mem_cancel_right (le x m)).1 p) (SetLike.le_def.1 (sup_mono_fun fun _ _ => inf_le_right) q')) m

end

theorem exists_generic {β ι : Type} [Countable β] {I : β → ℕ → Submodule Λ M} (h : ∀ b, ∀ f ∈ V, Raises (I b) f) {t : ℝ → k}
    (u : Pairwise fun x y => IsUnit (t x - t y)) (G : QuaternionForms.Gauge Λ) {N : β → ℕ → Submodule Λ M} (fin : ∀ b a, G (N b a) ⊥ ≠ ∞) {g : ι → C} (m : ∀ i, g i ∈ V)
    (s : Finset ι) : ∃ f ∈ V, ∀ b a, G (N b a ⊓ tors (I b) f a) (s.inf fun i => tors (I b) (g i) a) = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | cons i s _ ih =>
    obtain ⟨f, hf, e⟩ := ih
    obtain ⟨x, n⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun e => Set.not_countable_univ (α := ℝ)
      (e ▸ Set.countable_iUnion fun b => Set.countable_iUnion fun a => countable_tors (h b) u hf (m i) G (fin b a) a)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at n
    refine ⟨_, add_mem hf (V.smul_mem (t x) (m i)), fun b a => nonpos_iff_eq_zero.1 ?_⟩
    have p := G.inf_inf (N b a) (N b a ⊓ tors (I b) (f + t x • g i) a) (N b a) (tors (I b) f a ⊓ tors (I b) (g i) a)
    rw [n, G.self, inf_left_idem, ← inf_assoc] at p
    grw [inf_cons, inf_comm (tors ..), G.triangle _ (N b a ⊓ tors (I b) f a ⊓ tors (I b) (g i) a), p, G.inf_inf, e]; simp

end FormsAsCovers.Tests.Sec
