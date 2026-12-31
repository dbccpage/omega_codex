import Gln.GaussianModel.Varieties.Descent.DefinableLimits
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations GaussianFoundations.Laurent Filter Topology Function
open FormsAsCovers.Hall (IsUnits)
variable {F F' J ι : Type} [OpField F] [OpField F'] {S S' : Set Site} {q : ℕ → Fin 2 → Fin 2 → F} {B : Subring F} {y : ℕ → F} {f : F}

structure Qubits (S' : Set Site) (q : ℕ → Fin 2 → Fin 2 → F) : Prop where
  units (i) : IsUnits (q i)
  commute {i j} (a b c d) : i ≠ j → Commute (q i a b) (q j c d)
  lies (i a b) : Lies S' (q i a b)

theorem isUnits_map [Fintype ι] [DecidableEq ι] {N N' : Type} [Ring N] [Ring N'] {E : ι → ι → N} (u : IsUnits E) (j : N →+* N') : IsUnits fun a b => j (E a b) :=
  ⟨by simp [← map_mul, u.mul, apply_ite j], by simp [← map_sum, u.sum]⟩

variable (F ι) in
theorem exists_units [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : Frame) : ∃ E : ι → ι → F, IsUnits E ∧ ∀ i j, Lies (.range a) (E i j) := by
  obtain ⟨E, m, s, -⟩ := exists_matrix_units F ι
  obtain ⟨g, -, l⟩ := exists_move_into (Nominal.lies E) Set.countable_empty (Set.infinite_range_of_injective a.injective) (by simp)
  exact ⟨_, isUnits_map ⟨m, s⟩ (MulSemiringAction.toRingHom _ _ g), fun i j => by simpa using (l.apply i).apply j⟩

variable (F) in
theorem exists_qubits (a : Frame) : ∃ q : ℕ → Fin 2 → Fin 2 → F, Qubits (.range a) q := by
  choose q u l using fun i : ℕ => exists_units F (Fin 2) ⟨fun n => a (i.pair n), fun _ _ e => by simpa using a.injective e⟩
  exact ⟨q, u, fun _ _ _ _ n => ((l ..).apart (l ..) (by simp [Set.disjoint_range_iff, a.injective.eq_iff, n])).commute,
    fun _ _ _ => (l ..).mono (Set.range_comp_subset_range _ a)⟩

def cell (q : ℕ → Fin 2 → Fin 2 → F) : ℕ → F
  | 0 => q 0 1 1
  | j + 1 => q 0 0 0 * cell (q <| · + 1) j

def pack (q : ℕ → Fin 2 → Fin 2 → F) (y : ℕ → F) : F := ∑' j, cell q j * y j

theorem cell_mem {j} (h : ∀ i ≤ j, ∀ a b, q i a b ∈ B) : cell q j ∈ B := by
  induction j generalizing q with
  | zero => exact h 0 le_rfl ..
  | succ j ih => exact mul_mem (h 0 (by simp) ..) (ih fun i l => h _ (by simpa))

theorem commute_cell (h : ∀ i a b, Commute f (q i a b)) (j) : Commute f (cell q j) :=
  cell_mem (B := .centralizer {f}) (fun i _ a b => forall_eq.2 (h i a b)) f rfl

theorem map_cell (φ : F →+* F') (j) : φ (cell q j) = cell (fun i a b => φ (q i a b)) j := by induction j generalizing q <;> simp [cell, *]

theorem pack_mem (c : IsClosed (B : Set F)) (h : ∀ i a b, q i a b ∈ B) (k : ∀ j, y j ∈ B) : pack q y ∈ B :=
  tsum_mem c fun j => mul_mem (cell_mem fun i _ => h i) (k j)

theorem commute_pack (h : ∀ i a b, Commute f (q i a b)) (k : ∀ j, Commute f (y j)) : Commute f (pack q y) :=
  .tsum_right _ fun j => (commute_cell h j).mul_right (k j)

namespace Qubits
variable (h : Qubits S' q)
include h

theorem tail : Qubits S' (q <| · + 1) := ⟨fun _ => h.units _, fun _ _ _ _ n => h.commute _ _ _ _ (by simpa), fun _ => h.lies _⟩

theorem commute_head (a b j) : Commute (q 0 a b) (cell (q <| · + 1) j) := commute_cell (fun _ _ _ => h.commute _ _ _ _ (by simp)) j

theorem cell_mul (i j) : cell q i * cell q j = if i = j then cell q j else 0 := by
  induction i generalizing j q with
  | zero => cases j <;> simp [cell, ← mul_assoc, (h.units 0).mul]
  | succ i ih =>
    cases j
    · simp [cell, (h.commute_head ..).symm.right_comm, (h.units 0).mul]
    · simp [cell, (h.commute_head ..).symm.mul_mul_mul_comm, (h.units 0).mul, ih h.tail]

theorem hasSum (y : ℕ → F) : HasSum (fun j => cell q j * y j) (pack q y) := by
  have o : OrthogonalIdempotents (cell q) := ⟨by simp [IsIdempotentElem, h.cell_mul], fun _ _ n => by simp [h.cell_mul, n]⟩
  refine ((summable_of_sum_range_le (fun j => norm_nonneg (cell q j)) fun n => le_of_eq_of_le ?_ (rank_le_one (∑ j ∈ .range n, cell q j))).of_norm_bounded
    fun _ => rank_mul_le_left ..).hasSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, rank_add o.isIdempotentElem_sum (o.idem n)] <;> simp [Finset.sum_mul, Finset.mul_sum, h.cell_mul]

theorem cell_mul_pack (j) : cell q j * pack q y = cell q j * y j := by
  simpa [← mul_assoc, h.cell_mul, eq_comm] using ((h.hasSum y).mul_left (cell q j)).tsum_eq

theorem map_pack (φ : F →+* F') (c : Continuous φ) : φ (pack q y) = pack (fun i a b => φ (q i a b)) (φ <| y ·) := by
  simpa [map_cell, pack] using ((h.hasSum y).map φ c).tsum_eq.symm

omit h in
theorem of_cell {q : ℕ → Fin 2 → Fin 2 → F} (h : Qubits S' q) {p : F → Prop} {j} (add : ∀ x y, p x → p y → p (x + y)) (conj : ∀ i ≤ j, ∀ a b x, p x → p (q i a b * x * q i b a)) (k : p (cell q j)) : p 1 := by
  have f b x (c : ∀ a, Commute (q 0 b a) x) (k : p (q 0 b b * x)) : p x := by
    simpa [← mul_assoc, (c _).symm.right_comm, (h.units 0).mul, ← add_mul, ← Fin.sum_univ_two fun a => q 0 a a, -Fin.sum_univ_two, (h.units 0).sum]
      using add _ _ (conj 0 (by simp) 0 b _ k) (conj 0 (by simp) 1 b _ k)
  cases j with
  | zero => exact f 1 1 (by simp) (by simpa)
  | succ j => exact Qubits.of_cell h.tail add (fun i l => conj _ (by simpa using l)) (f 0 _ (h.commute_head 0 · j) k)
end Qubits

def withQubits (q : ℕ → Fin 2 → Fin 2 → F) (s : Set ℕ) (Λ : Set F) : Subring F := words (fun p : s × _ × _ => q p.1 p.2.1 p.2.2) Λ

theorem qubit_mem {s Λ i} (a b) (m : i ∈ s := by simp) : q i a b ∈ withQubits q s Λ := arrow_mem_words (fun p : s × _ × _ => q p.1 p.2.1 p.2.2) Λ (⟨i, m⟩, a, b)

theorem withQubits_le {s Λ} (h : ∀ i ∈ s, ∀ a b, q i a b ∈ B) (k : Λ ⊆ (B : Set F)) : withQubits q s Λ ≤ B := words_le (fun p => h _ p.1.2 ..) k

theorem exists_swap {E G : Fin 2 → Fin 2 → F} (e : IsUnits E) (g : IsUnits G) (c : ∀ a b c d, Commute (G a b) (E c d)) :
    ∃ θ, θ * θ = 1 ∧ (∀ a b, θ * E a b * θ = G a b) ∧ ∀ B : Subring F, (∀ a b, E a b ∈ B ∧ G a b ∈ B) → θ ∈ B := by
  have k i j : (∑ a, ∑ b, E a b * G b a) * E i j * (∑ a, ∑ b, E a b * G b a) = G i j := by
    have x : (∑ a, ∑ b, E a b * G b a) * E i j = ∑ a, E a j * G i a := by simp [-Fin.sum_univ_two, Finset.sum_mul, (c ..).right_comm, e.mul]
    rw [x, Finset.sum_mul, ← one_mul (G i j), ← e.sum, Finset.sum_mul]
    simp [-Fin.sum_univ_two, Finset.mul_sum, (c ..).mul_mul_mul_comm, e.mul, g.mul]
  refine ⟨_, ?_, k, fun B m => sum_mem fun a _ => sum_mem fun b _ => mul_mem (m ..).1 (m ..).2⟩
  simpa only [← Finset.sum_mul, ← Finset.mul_sum, e.sum, g.sum, mul_one] using Finset.sum_congr (s₁ := .univ) rfl fun i _ => k i i

theorem Qubits.exists_flip (h : Qubits S' q) (cS : S.Countable) (cS' : S'.Countable) (d : Disjoint S S') {μ : J → F} (l : ∀ j, Lies S (μ j)) [Finite ι]
    {X : ι → Submodule F F} (m : ∀ i, Made (F ∙ μ ·) (withQubits q .univ (lying F (S ∪ S')ᶜ)) (X i)) :
    ∃ θ ∈ (withQubits q .univ (lying F (S ∪ S')ᶜ)).toSubmonoid.units, ∀ i, Made (F ∙ μ ·) (lying F (S ∪ S')ᶜ) (pre (X i) θ) := by
  classical
  have ev {I : Type} {L : Filter I} {s Λ} {C : I → Subring F} {X : ι → Submodule F F} (m : ∀ i, Made (F ∙ μ ·) (withQubits q s Λ) (X i))
      (a : ∀ i ∈ s, ∀ a b, ∀ᶠ k in L, q i a b ∈ C k) (b : ∀ c ∈ Λ, ∀ᶠ k in L, c ∈ C k) : ∀ᶠ k in L, ∀ i, Made (F ∙ μ ·) (C k) (X i) :=
    eventually_all.2 fun i => (m i).eventually fun _ => Subring.closure_induction (p := fun c _ => ∀ᶠ k in L, c ∈ C k)
      (by rintro c (⟨p, rfl⟩ | m); exacts [a _ p.1.2 .., b c m]) (by simp) (by simp) (fun _ _ _ _ a b => a.mp (b.mono fun _ b a => add_mem a b)) (by simp)
        fun _ _ _ _ a b => a.mp (b.mono fun _ b a => mul_mem a b)
  obtain ⟨s, k⟩ := (ev (L := atTop) (C := fun s : Finset ℕ => withQubits q s (lying F (S ∪ S')ᶜ)) m
    (fun i _ a b => (eventually_ge_atTop {i}).mono fun _ l => qubit_mem a b (by simpa using l)) fun _ m => .of_forall fun _ => mem_words m).exists
  clear m
  induction s using Finset.induction generalizing X with
  | empty => exact ⟨1, one_mem _, fun i => ((k i).mono (withQubits_le (by simp) le_rfl)).pre (one_mem _)⟩
  | insert j s n ih =>
    obtain ⟨T, cT, k⟩ := Site.exists_large <| ev (C := fun T => withQubits q ↑(insert j s) (lying F (T \ (S ∪ S')))) k
      (fun _ m a b => .of_forall fun _ => qubit_mem a b m) fun _ l => let ⟨_, s, c, l⟩ := Lies.exists_countable l
        (Site.eventually_subset c).mono fun _ t => mem_words (l.mono (Set.subset_inter t s))
    obtain ⟨u, inj, new⟩ := Site.exists_new ℕ (cT.union (cS.union cS'))
    obtain ⟨G, g, o⟩ := exists_units F (Fin 2) ⟨u, inj⟩
    replace o a b : Lies (T ∪ (S ∪ S'))ᶜ (G a b) := (o a b).mono (Set.range_subset_iff.2 new)
    have c {A} {x : F} (l : Lies A x) (s : A ⊆ T ∪ (S ∪ S')) a b : Commute (G a b) x := ((o a b).apart (l.mono s) disjoint_compl_left).commute
    obtain ⟨θ, sq, swap, mem⟩ := exists_swap (h.units j) g fun a b _ _ => c (h.lies ..) (by grind) a b
    have com {x} (a : ∀ a b, Commute (q j a b) x) (b : ∀ a b, Commute (G a b) x) : Commute x θ :=
      mem (.centralizer {x}) (fun _ _ => ⟨forall_eq.2 (a ..).symm, forall_eq.2 (b ..).symm⟩) x rfl
    replace o a b : Lies (S ∪ S')ᶜ (G a b) := (o a b).mono (by grind)
    have mθ := mem (withQubits q .univ (lying F (S ∪ S')ᶜ)) fun a b => ⟨qubit_mem a b, mem_words (o a b)⟩
    obtain ⟨θ', m, k⟩ := ih (X := fun i => pre (X i) θ) fun i => (k i).conj ⟨θ, θ, sq, sq⟩ (fun i => by
      have : θ ∈ keeping (F ∙ μ i) := img_top (f := μ i) ▸ keeping_img (fun _ _ => trivial) (com (fun _ _ => ((h.lies ..).apart (l i) d.symm).commute) (c (l i) (by grind))).symm
      exact le_antisymm (fun v m => by simpa [mul_assoc, sq] using this _ m) this) <| withQubits_le
        (B := .comap (MulSemiringAction.toRingHom _ F (ConjAct.toConjAct (⟨θ, θ, sq, sq⟩ : Fˣ))) (withQubits q s (lying F (S ∪ S')ᶜ))) (fun i m a b => by
          change θ * _ * θ ∈ withQubits ..
          obtain rfl | ne := eq_or_ne j i; · exact swap a b ▸ mem_words (o a b)
          rw [← (com (fun _ _ => h.commute _ _ a b ne) (c (h.lies ..) (by grind))).eq, mul_assoc, sq, mul_one]; exact qubit_mem a b (by grind)) fun x (l : Lies _ x) => by
          change θ * x * θ ∈ withQubits ..
          rw [← (com (fun _ _ => ((h.lies ..).apart l (by grind)).commute) (c l (by grind))).eq, mul_assoc, sq, mul_one]; exact mem_words (l.mono fun _ => And.right)
    exact ⟨θ' * ⟨θ, θ, sq, sq⟩, mul_mem m ⟨mθ, mθ⟩, fun i => (k i).congr (by simp [mul_assoc])⟩
end GaussianVarieties.Descent
