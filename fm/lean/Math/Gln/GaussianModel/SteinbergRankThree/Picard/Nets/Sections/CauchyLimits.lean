import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.LeafPointFunctions

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

section

variable {σ : Scale} {H : Type} [TopologicalSpace H] [MeasurableSpace H] {α κ : Type*} {C : Set H}

theorem exists_diagonal [Countable κ] (l : Filter α) [l.NeBot] (p : κ → α → σ → Prop) :
    ∃ a : σ → α, ∀ k, (∀ᶠ b in l, ∀ᶠ i in σ.𝒰, p k b i) → ∀ᶠ i in σ.𝒰, p k (a i) i := by
  classical
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat κ
  let Q (n : ℕ) (b : α) (i : σ) := ∀ k ∈ e ⁻¹' Iic n, (∀ᶠ b in l, ∀ᶠ i in σ.𝒰, p k b i) → p k b i
  have (n : ℕ) : ∃ b, ∀ᶠ i in σ.𝒰, Q n b i := Eventually.exists (f := l) <| by
    simp only [Q, ((finite_Iic n).preimage inj.injOn).eventually_all, eventually_imp_distrib_left]; exact fun _ _ h => h
  choose b h using this
  refine ⟨fun i => b (Nat.findGreatest (fun n => Q n (b n) i) (expo 1 i)), fun k t => ?_⟩
  filter_upwards [h (e k), (tendsto_exponent_atTop one_pos).eventually_ge_atTop (e k)] with i h l
  exact Nat.findGreatest_spec (P := fun n => Q n (b n) i) l h k (Nat.le_findGreatest l h) t

theorem exists_isStep [Nonempty α] {Q : H → α → Prop} (s : IsStep Q) (h : ∀ g, ∃ a, Q g a) : ∃ a : H → α, IsStep a ∧ ∀ g, Q g (a g) :=
  ⟨_, s.map Classical.epsilon, fun g => Classical.epsilon_spec (h g)⟩

theorem exists_isStep_of_fine [Nonempty H] {r : H → H → Prop} (h : ∀ᶠ Z in fine H, ∀ g ∈ Z, ∀ g' ∈ Z, r g g') (c : IsCompact C) :
    ∃ u : H → H, IsStep u ∧ ∀ g ∈ C, r g (u g) := by
  obtain ⟨S, m, h⟩ := h C c
  let Q (a : S → Prop) (x) := x ∈ C ∧ ∀ A, a A ↔ x ∈ A.1
  refine ⟨_, (IsStep.pi fun A : S => isStep_mem (m A A.2)).map fun a => Classical.epsilon (Q a), fun g k => ?_⟩
  have (x) (q : Q (g ∈ ·.1) x) : r g x := h {g, x} (pair_subset k q.1) (fun A a => by have := q.2 ⟨A, a⟩; grind) g (by simp) x (by simp)
  exact this _ (Classical.epsilon_spec ⟨g, k, fun _ => .rfl⟩)

end

variable [Datum] {σ : Scale} {P H : Type} [Leaf P] [TopologicalSpace H] [MeasurableSpace H] {α : Type*} {w : ℝ} {R R' : ℕ} {C : Set H} {η : ℝ≥0}

variable (σ) in
def bounded (w : ℝ) (R : ℕ) (τ : P → ℝ≥0) : AddSubgroup (σ → P → Cl) where
  carrier := {f | ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ τ z ^ expo w i}
  zero_mem' := by simp
  add_mem' a b := (a.and b).mono fun _ h z r => ultra_add (h.1 z r) (h.2 z r)
  neg_mem' := by simp

theorem mem_bounded {τ : P → ℝ≥0} {f} : f ∈ bounded σ w R τ ↔ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ τ z ^ expo w i := .rfl

theorem bounded_mono {ρ τ : P → ℝ≥0} (r : R ≤ R') (l : ∀ z ∈ region P R, ρ z ≤ τ z) : bounded σ w R' ρ ≤ bounded σ w R τ :=
  fun _ h => (mem_bounded.1 h).mono fun _ h z m => by grw [h z (region_mono r m), l z m]

theorem bounded_smul {τ : P → ℝ≥0} {ε : ℝ≥0} (r : R ≤ R') (l : ε ≤ η) : bounded σ w R' (ε • τ) ≤ bounded σ w R (η • τ) :=
  bounded_mono r fun _ _ => mul_le_mul' l le_rfl

theorem inv_ell_lt_one : (ℓ : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_ell

theorem inv_ell_pos : 0 < (ℓ : ℝ≥0)⁻¹ := inv_pos.2 ell_pos

variable {τ : H → P → ℝ≥0}

theorem exists_small (h : IsWeight fun _ : σ => τ) (o : 0 < w) (c : IsCompact C) (R t) :
    ∃ η > (0 : ℝ≥0), ∀ g ∈ C, ∀ f ∈ bounded σ w R (η • τ g), ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size t i := by
  obtain ⟨u, h⟩ := ((h.power (.expo w)).eventually_le R c).exists
  obtain ⟨n, l⟩ := exists_lt_nsmul o (u - t)
  refine ⟨_, pow_pos inv_ell_pos n, fun g m f b => ?_⟩
  filter_upwards [h, mem_bounded.1 b, eventually_exponent_nat_mul n w, inv_pow_exponent_le_size (s := n * w) (t := t - u) (by simp at l; linarith)] with i h b e l z r
  grw [b z r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, ← e, l, h g m z r, ← size_add, sub_add_cancel]

theorem exists_limit [Countable α] {l : Filter α} [l.NeBot] (o : 0 < w) (wt : IsWeight fun _ : σ => τ) {φ : α → H → σ → P → Cl}
    (fn : ∀ a g i, IsFn ⊥ (φ a g i)) (le : ∀ R g, ∀ᶠ a in l, φ a g ∈ bounded σ w R (τ g))
    (step : ∀ a R t, ∀ᶠ Z in fine H, ∀ g ∈ Z, ∀ g' ∈ Z, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖φ a g i z - φ a g' i z‖₊ ≤ size t i)
    (cauchy : ∀ C, IsCompact C → ∀ R, ∀ η > (0 : ℝ≥0), ∀ᶠ a in l, ∀ g ∈ C, ∀ᶠ b in l, φ b g - φ a g ∈ bounded σ w R (η • τ g)) :
    ∃ f : H → σ → P → Cl, IsTimes (fun i g => f g i) ∧ (∀ R g, f g ∈ bounded σ w R (τ g)) ∧
      ∀ R g, ∀ η > (0 : ℝ≥0), ∀ᶠ a in l, f g - φ a g ∈ bounded σ w R (η • τ g) := by
  have (g : H) : ∃ f : σ → P → Cl, (∀ i, IsFn ⊥ (f i)) ∧ ∀ a R (n : ℕ), (∀ᶠ b in l, φ b g - φ a g ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ ^ n • τ g)) →
      f - φ a g ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ ^ n • τ g) := by
    obtain ⟨d, h⟩ := exists_diagonal l fun (x : α × ℕ × ℕ) b (i : σ) =>
      ∀ z ∈ region P x.2.1, ‖φ b g i z - φ x.1 g i z‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ^ x.2.2 • τ g) z ^ expo w i
    exact ⟨fun i => φ (d i) g i, fun _ => fn _ _ _, by simpa only [mem_bounded, Pi.sub_apply, Prod.forall] using h⟩
  choose f isFn h using this
  have conv {C} (c : IsCompact C) (R) {η : ℝ≥0} (p : 0 < η) : ∀ᶠ a in l, ∀ g ∈ C, f g - φ a g ∈ bounded σ w R (η • τ g) :=
    let ⟨n, l⟩ := exists_pow_lt_of_lt_one p inv_ell_lt_one
    (cauchy C c R _ (pow_pos inv_ell_pos n)).mono fun a k g m => bounded_smul le_rfl l.le (h g a R n (k g m))
  have bdd (R g) : f g ∈ bounded σ w R (τ g) := by
    obtain ⟨a, h, k⟩ := ((conv (isCompact_singleton (x := g)) R one_pos).and (le R g)).exists
    specialize h g (mem_singleton g); rw [one_smul] at h
    simpa only [sub_add_cancel] using add_mem h k
  refine ⟨f, ⟨fun _ _ => isFn _ _, fun R g => ((wt.power (.expo w)).le R g).imp fun _ h =>
    (h.and (bdd R g)).mono fun _ h z r => (h.2 z r).trans (h.1 z r), fun R t => Bundles.fine_of_compact fun C c => ?_⟩, bdd,
    fun R g _ p => (conv (isCompact_singleton (x := g)) R p).mono fun _ h => h g rfl⟩
  obtain ⟨η, p, s⟩ := exists_small wt o c R t
  obtain ⟨a, k⟩ := (conv c R p).exists
  filter_upwards [step a R t] with Z h u g m x n
  filter_upwards [h g m x n, s g (u m) _ (k g (u m)), s x (u n) _ (k x (u n))] with i a b c z r
  simpa using ultra_sub (ultra_add (b z r) (a z r)) (c z r)

end SteinbergRankThree.Picard
