import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Sections
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.Main

namespace RamanujanBound.Formal.Trace
open TopologicalSpace Space Filter Module
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] [IsLocallyFinite k p] {𝔛 : Space k p} {N : ℕ}

theorem eventually_dual [DecidableEq 𝔛.Z] (J : 𝔛.Jacobian) (S : Finset 𝔛.Z) (pos : 0 < N) (x : S) : ∀ᶠ n : ℕ in atTop,
    ∀ L : Dual k (S → (Fin 𝔛.d → Fin N) → k), (∀ f ∈ 𝔛.deg ⊤ n, L (𝔛.jets S N f) = 0) → ∀ g, L (jet N (Pi.single x g)) = 0 := by
  obtain ⟨a, C, h⟩ := 𝔛.count {x.1}
  obtain ⟨a', C', h'⟩ := 𝔛.count S
  obtain ⟨w, w₁, w₂⟩ : ∃ w : ℕ, J.weight ≤ w ∧ -w ≤ J.weight := ⟨J.weight.natAbs, by omega⟩
  filter_upwards [eventually_ge_atTop (a + a' * N + 2 * w)] with n large L z g
  by_contra ne
  obtain ⟨j, lt⟩ := pow_unbounded_of_one_lt (C * a ^ (𝔛.d - 1) + C' * (n + 2 * w) ^ (𝔛.d - 1)) (Fact.out : p.Prime).one_lt
  have Q := NeZero.pos (p ^ j)
  obtain ⟨l, e, l₁, l₂⟩ : ∃ l : ℕ, (a * p ^ j : ℕ) + l = J.weight + (p ^ j : ℕ) * (n - J.weight) ∧ a' * (p ^ j * N) ≤ l ∧ l ≤ (n + 2 * w) * p ^ j := by
    generalize p ^ j = q at Q
    zify at Q large
    have : a' * (q * N) ≤ J.weight + q * (n - J.weight) - a * q := by nlinarith
    obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) this)
    refine ⟨l, ?_, ?_, ?_⟩ <;> zify <;> nlinarith
  have : finrank k ((𝔛.deg ⊤ (a * p ^ j : ℕ)).map (𝔛.jets {x.1} (p ^ j))) + finrank k ((𝔛.deg ⊤ l).map (𝔛.jets S (p ^ j * N))) ≤ _ :=
    finrank_le (AlgHom.pi fun y : S => 𝔛.taylor y) _ (factor J ·) j L ne
      (fun f (s : Small _ (𝔛.taylor x f)) => jet_eq_zero.2 fun y : ({x.1} : Finset _) =>
        show Small _ (𝔛.taylor y f) from (Finset.mem_singleton.1 y.2).symm ▸ s) _ _ fun f m g m' => by
        obtain ⟨t, m, e⟩ := exists_global_trace J j (mem_of_eq (SetLike.mul_mem_graded m m') (e.trans (by rw [Nat.cast_pow])))
        exact (congrArg (L ∘ jet N) (funext fun y : S => e y)).symm.trans (z t (by simpa using m))
  have c := h _ _ Q le_rfl
  have c' := h' _ _ (Nat.mul_pos Q pos) l₁
  have d := pow_sub_one_mul (show 𝔛.d ≠ 0 by have := 𝔛.d_eq; have := 𝔛.two_le; omega) (p ^ j)
  have b := Nat.mul_le_mul_left C' (Nat.pow_le_pow_left l₂ (𝔛.d - 1))
  rw [Fintype.card_coe] at this
  rw [Finset.card_singleton] at c
  rw [mul_pow] at b c
  linarith [Nat.mul_lt_mul_of_pos_right lt (pow_pos Q (𝔛.d - 1))]

theorem eventually_jets (J : 𝔛.Jacobian) (S : Finset 𝔛.Z) (pos : 0 < N) : ∀ᶠ n : ℕ in atTop, ∀ φ : 𝔛.Z → 𝔛.Series,
    ∃ f ∈ 𝔛.deg ⊤ n, ∀ x ∈ S, ∀ β : Fin 𝔛.d →₀ ℕ, (∀ i, β i < N) → (𝔛.taylor x f).coeff β = (φ x).coeff β := by
  classical
  filter_upwards [eventually_all.2 (eventually_dual J S pos)] with n h φ
  obtain ⟨f, m, e⟩ : (jet N fun x : S => φ x) ∈ (𝔛.deg ⊤ n).map (𝔛.jets S N) := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun L z => ?_
    rw [← Finset.univ_sum_single fun x : S => φ x, map_sum, map_sum]
    exact Finset.sum_eq_zero fun x _ => h x L (fun f m => (Submodule.mem_dualAnnihilator _).1 z _ ⟨f, m, rfl⟩) _
  exact ⟨f, m, fun x m β l => by simpa [jet, jets] using congrFun₂ e ⟨x, m⟩ fun i => ⟨β i, l i⟩⟩

theorem eventually_values (J : 𝔛.Jacobian) (S : Finset 𝔛.Z) (φ : 𝔛.Z → k) :
    ∀ᶠ n : ℕ in atTop, ∃ f ∈ 𝔛.deg ⊤ n, ∀ x ∈ S, 𝔛.ev (Opens.mem_top x) f = φ x :=
  (eventually_jets J S one_pos).mono fun _ h => let ⟨f, m, e⟩ := h fun x => .C (φ x); ⟨f, m, fun x m => by simpa using e x m 0⟩

end RamanujanBound.Formal.Trace
