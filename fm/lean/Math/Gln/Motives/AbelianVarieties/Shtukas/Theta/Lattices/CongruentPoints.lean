import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Measure

noncomputable section
namespace ShtukaTheory.Theta.Lattices
open Filter

theorem exists_uniform (S : Finset ℕ) {α : Type*} {P : AlgebraicPrime → α → Prop}
    (h : ∀ v : AlgebraicPrime, v.p ∈ S → ∃ (a : α) (H : OpenSubgroup GalQ), ∀ g ∈ H, P (g • v) a) :
    ∃ H : OpenSubgroup GalQ, ∀ v : AlgebraicPrime, v.p ∈ S → ∃ a, ∀ g ∈ H, P (g • v) a := by
  have : ∀ p ∈ S, ∀ᶠ H : OpenSubgroup GalQ in atBot, ∀ v : AlgebraicPrime, v.p = p → ∃ a, ∀ g ∈ H, P (g • v) a := by
    intro p hp
    by_cases e : ∃ u : AlgebraicPrime, u.p = p
    swap; · exact .of_forall fun _ v hv => (e ⟨v, hv⟩).elim
    obtain ⟨u, rfl⟩ := e
    choose a H k using fun g : GalQ => h (g • u) hp
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : GalQ => (· * g⁻¹) ⁻¹' (H g : Set GalQ))
      (fun g => (H g).isOpen.preimage (continuous_mul_const _)) fun g _ => Set.mem_iUnion.2 ⟨g, by simp⟩
    filter_upwards [t.eventually_all.2 fun g _ => eventually_le_atBot (H g)] with N le v hv
    obtain ⟨σ, rfl⟩ := AlgebraicPrime.exists_smul_eq hv.symm
    obtain ⟨g, hg, m⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ σ))
    refine ⟨a g, fun n hn => ?_⟩
    simpa [mul_smul] using k g (n * (σ * g⁻¹)) (mul_mem (le g hg hn) m)
  obtain ⟨H, k⟩ := (S.eventually_all.2 this).exists
  exact ⟨H, fun v hv => k _ hv v rfl⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {X : Family ℓ ι}

theorem nonempty_near (𝒞 : X.Curves) (x : X.Pt) (B : ℝ) : Nonempty (Near 𝒞 x B) := by
  have : Nonempty X.Pt := ⟨x⟩
  have pos : 0 < 𝒞.C⁻¹ := inv_pos.2 (one_pos.trans_le 𝒞.one_le)
  obtain ⟨π, hπ⟩ := 𝒞.exists_in x
  obtain ⟨p₁, int⟩ := 𝒞.int_eventually hπ
  obtain ⟨p₀, near⟩ := 𝒞.near x
  have inf : {p : ℕ | p.Prime ∧ p₀ < p ∧ p₁ < p}.Infinite := Set.infinite_of_forall_exists_gt fun a =>
    let ⟨p, le, hp⟩ := Nat.exists_infinite_primes (a + p₀ + p₁ + 1); ⟨p, ⟨hp, by omega, by omega⟩, by omega⟩
  obtain ⟨S, hS, card⟩ := inf.exists_subset_card_eq (⌈B⌉₊ + 1)
  have cpos : (0 : ℝ) < S.card := by rw [card]; positivity
  let w : Weight := ⟨fun v => if v.p ∈ S then (S.card : ℝ)⁻¹ else 0, fun _ => by positivity,
    (AlgebraicPrime.locConst_const _).simple_ite S,
    (AlgebraicPrime.integral_p (fun p hp => .inr (hS hp).1) fun _ => (S.card : ℝ)⁻¹).trans (by simp [cpos.ne'])⟩
  have mem {v} (h : w.d v ≠ 0) : v.p ∈ S := (ite_ne_right_iff.1 h).1
  obtain ⟨H, hH⟩ := exists_uniform S (P := fun v x' => X.h x' ≤ 𝒞.C ∧ X.Cong v 𝒞.C⁻¹ x' x) fun v hv => by
    obtain ⟨x', a, b⟩ := near v (hS hv).2.1
    obtain ⟨H, k⟩ := X.cong_open 0 pos b
    exact ⟨x', H, fun g hg => ⟨a, (k g hg).1⟩⟩
  let pt (v : AlgebraicPrime) := Classical.epsilon fun x' => ∀ g ∈ H, X.h x' ≤ 𝒞.C ∧ X.Cong (g • v) 𝒞.C⁻¹ x' x
  have spec {v : AlgebraicPrime} (h : v.p ∈ S) : X.h (pt v) ≤ 𝒞.C ∧ X.Cong v 𝒞.C⁻¹ (pt v) x :=
    Classical.epsilon_spec (hH v h) 1 H.one_mem
  have inv (g) (hg : g ∈ H) (v : AlgebraicPrime) : pt (g • v) = pt v := congrArg Classical.epsilon <| funext fun x' => propext
    ⟨fun k n hn => by simpa [mul_smul] using k (n * g⁻¹) (mul_mem hn (inv_mem hg)), fun k n hn => k (n * g) (mul_mem hn hg)⟩
  refine ⟨w, pt, ⟨H, fun g hg v _ => inv g hg v⟩, fun n => ?_, fun h => (spec (mem h)).1, fun h => (spec (mem h)).2,
    fun v => ?_, π, fun v h => int v (hS (mem h)).2.2⟩
  · obtain ⟨N, k⟩ := exists_uniform S (P := fun v A => padicMatrixToZModPow n (X.carry v (pt v) x).val = A) fun v hv => by
      obtain ⟨N, k⟩ := X.cong_open n pos (spec hv).2
      exact ⟨_, N ⊓ H, fun g hg => by rw [inv g hg.2, (k g hg.1).2]⟩
    refine ⟨N, fun g hg v hv => ?_⟩
    obtain ⟨A, e⟩ := k v (mem hv)
    exact (e g hg).trans (e 1 N.one_mem).symm
  · dsimp only [w]
    split_ifs
    · rw [inv_mul_le_one₀ cpos, card]; push_cast; linarith [Nat.le_ceil B]
    · simp

end ShtukaTheory.Theta.Lattices
