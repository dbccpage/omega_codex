import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Defs

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

section

variable {H H' : Type} [TopologicalSpace H] [MeasurableSpace H] [TopologicalSpace H'] [MeasurableSpace H'] {C : Set H}

theorem tendsto_image_fine {u : H' → H} (c : Continuous u) (m : Measurable u) : Tendsto (u '' ·) (fine H') (fine H) := fun _ h _ k => by
  classical
  obtain ⟨S, s, h⟩ := h _ (k.image c)
  refine ⟨S.image (u ⁻¹' ·), ?_⟩; simp only [Finset.forall_mem_image]
  exact ⟨fun A a => m (s A a), fun Z s e => h _ (image_mono s) fun A a => forall_mem_image.2 fun g z i => image_subset_iff.2 (e a g z i)⟩

theorem exists_finite_of_fine {r : H → H → Prop} (h : ∀ᶠ Z in fine H, ∀ g ∈ Z, ∀ g' ∈ Z, r g g') (c : IsCompact C) :
    ∃ T : Set H, T.Finite ∧ ∀ g ∈ C, ∃ g' ∈ T, r g g' := by
  obtain ⟨S, -, h⟩ := h C c
  obtain ⟨T, s, b⟩ := exists_subset_bijOn C fun g (A : S) => g ∈ A.1
  refine ⟨T, .of_finite_image (toFinite _) b.injOn, fun g m => ?_⟩
  obtain ⟨x, t, e⟩ := b.surjOn ⟨g, m, rfl⟩
  exact ⟨x, t, h {g, x} (pair_subset m (s t)) (fun A a => by have := congrFun e ⟨A, a⟩; grind) g (by simp) x (by simp)⟩

end

variable [Datum] {σ : Scale} {P H P' H' : Type} [Leaf P] [TopologicalSpace H] [MeasurableSpace H] [Leaf P'] [TopologicalSpace H']
  [MeasurableSpace H'] {f f' : σ → H → P → Cl} {C Z : Set H} {α : Type*}

section

variable {x y : Cl} {a b : ℝ≥0}

theorem add_mul_le (h : ‖x‖₊ * a ≤ b) (k : ‖y‖₊ * a ≤ b) : ‖x + y‖₊ * a ≤ b := by
  grw [IsUltrametricDist.nnnorm_add_le_max, max_mul, h, k, max_self]

theorem sub_mul_le (h : ‖x‖₊ * a ≤ b) (k : ‖y‖₊ * a ≤ b) : ‖x - y‖₊ * a ≤ b := sub_eq_add_neg x y ▸ add_mul_le h (by simpa)

theorem ultra_add (h : ‖x‖₊ ≤ b) (k : ‖y‖₊ ≤ b) : ‖x + y‖₊ ≤ b := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le h k)

theorem ultra_sub (h : ‖x‖₊ ≤ b) (k : ‖y‖₊ ≤ b) : ‖x - y‖₊ ≤ b := sub_eq_add_neg x y ▸ ultra_add h (by simpa)

theorem ultra_sum {s : Finset α} {x : α → Cl} (h : ∀ a ∈ s, ‖x a‖₊ ≤ b) : ‖∑ a ∈ s, x a‖₊ ≤ b := IsUltrametricDist.nnnorm_sum_le_of_forall_le h

end

namespace IsTimes

theorem isMult (h : IsTimes f) (g) : IsMult (f · g) := ⟨⟨⊥, .of_forall (h.isFn · g)⟩, (h.bdd · g)⟩

theorem of_isMult {f : σ → P → Cl} (h : IsMult f) (k : ∀ i, IsFn ⊥ (f i)) : IsTimes fun i (_ : H) => f i :=
  ⟨fun i _ => k i, fun R _ => h.le R, by simp⟩

theorem of_pow {u : P → Cl} (h : IsFn ⊥ u) (w) : IsTimes fun (i : σ) (_ : H) z => u z ^ expo w i :=
  of_isMult (h.isMult_pow (.expo w)) fun _ => h.pow _

protected theorem zero : IsTimes (0 : σ → H → P → Cl) := of_isMult (.const 0) fun _ => isFn_zero

protected theorem one : IsTimes (1 : σ → H → P → Cl) := of_isMult (.const 1) fun _ => isFn_one

theorem eventually_le (h : IsTimes f) (R) (c : IsCompact C) :
    ∀ᶠ t in atTop, ∀ g ∈ C, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i g z‖₊ ≤ size t i := by
  obtain ⟨T, t, k⟩ := exists_finite_of_fine (h.step R 0) c
  choose u b using h.bdd R
  filter_upwards [eventually_ge_atTop 0, t.eventually_all.2 fun g _ => eventually_ge_atTop (u g)] with t p l g m
  obtain ⟨x, m, k⟩ := k g m
  filter_upwards [k, b x] with i k b z r
  simpa using ultra_add ((k z r).trans (size_mono p)) ((b z r).trans (size_mono (l x m)))

protected theorem add (a : IsTimes f) (b : IsTimes f') : IsTimes (f + f') where
  isFn i g := (a.isFn i g).add (b.isFn i g)
  bdd R g := ((a.isMult g).add (b.isMult g)).le R
  step R t := by
    filter_upwards [a.step R t, b.step R t] with Z a b g m x n
    filter_upwards [a g m x n, b g m x n] with i a b z r
    simpa [add_sub_add_comm] using ultra_add (a z r) (b z r)

protected theorem mul (a : IsTimes f) (b : IsTimes f') : IsTimes (f * f') where
  isFn i g := (a.isFn i g).mul (b.isFn i g)
  bdd R g := ((a.isMult g).mul (b.isMult g)).le R
  step R t := Bundles.fine_of_compact fun C c => by
    obtain ⟨u, h, k⟩ := ((a.eventually_le R c).and (b.eventually_le R c)).exists
    filter_upwards [a.step R (t - u), b.step R (t - u)] with Z a b s g m x n
    filter_upwards [a g m x n, b g m x n, h x (s n), k g (s m)] with i a b h k z r
    rw [show (f * f') i g z - (f * f') i x z = (f i g z - f i x z) * f' i g z + (f' i g z - f' i x z) * f i x z by simp; ring]
    apply ultra_add <;> rw [nnnorm_mul, ← sub_add_cancel t u, size_add]
    exacts [mul_le_mul' (a z r) (k z r), mul_le_mul' (b z r) (h z r)]

protected theorem neg (a : IsTimes f) : IsTimes (-f) := by
  convert (of_isMult (.const (-1)) fun _ => isFn_one.neg).mul a using 1; ext; simp

protected theorem sub (a : IsTimes f) (b : IsTimes f') : IsTimes (f - f') := sub_eq_add_neg f f' ▸ a.add b.neg

protected theorem sum {s : Finset α} {f : α → σ → H → P → Cl} (h : ∀ a ∈ s, IsTimes (f a)) : IsTimes (∑ a ∈ s, f a) :=
  Finset.sum_induction _ _ (fun _ _ => IsTimes.add) .zero h

protected theorem prod {s : Finset α} {f : α → σ → H → P → Cl} (h : ∀ a ∈ s, IsTimes (f a)) : IsTimes (∏ a ∈ s, f a) :=
  Finset.prod_induction _ _ (fun _ _ => IsTimes.mul) .one h

protected theorem pow (a : IsTimes f) (n : ℕ) : IsTimes (f ^ n) := by simpa using IsTimes.prod (s := .range n) fun _ _ => a

protected theorem ite [DecidablePred (· ∈ Z)] (m : MeasurableSet Z) (a : IsTimes f) : IsTimes fun i g z => if g ∈ Z then f i g z else 0 where
  isFn i g := by split; exacts [a.isFn i g, isFn_zero]
  bdd R g := by split; exacts [a.bdd R g, by simp]
  step R t := by
    filter_upwards [a.step R t, (isStep_mem m).fine] with Y a e g m x n
    simp only [e g m x n]; split; exacts [a g m x n, by simp]

protected theorem comp (a : IsTimes f) {u : H' → H} (c : Continuous u) (m : Measurable u) {φ : P' → P} (k : IsFn ⊥ φ) :
    IsTimes fun i g z => f i (u g) (φ z) where
  isFn i _ := (a.isFn i _).comp k
  bdd R _ := ((a.isMult _).comp k).le R
  step R t := by
    obtain ⟨R', r⟩ := k.exists_mapsTo R
    filter_upwards [(tendsto_image_fine c m).eventually (a.step R' t)] with Z h g m x n
    exact (h _ ⟨g, m, rfl⟩ _ ⟨x, n, rfl⟩).mono fun i h z m => h _ (r m)

end IsTimes

end SteinbergRankThree.Picard
