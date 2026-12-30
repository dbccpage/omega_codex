import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep.JSum
open Filter Matrix Asymptotics

theorem countP_family {I X : Type} [Fintype I] {u : I → X} {p : X → Prop} {_ : DecidablePred p} {q : I → Prop}
    (h : ∀ i, p (u i) ↔ q i) : (Finset.univ.val.map u).countP p = Nat.card {i // q i} := by
  rw [Multiset.countP_map, ← Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem sum_family {I X : Type} [Fintype I] (u : I → X → ℂ) {f : X → ℂ} (h : ∀ x, f x = ∑ i, u i x) :
    (Finset.univ.val.map u).sum = f :=
  funext fun x => (Finset.sum_apply x Finset.univ u).trans (h x).symm

variable {G : Type} [Group G]

theorem trace_eq_iff {d : ℕ} (T : G →* Mat d ℂ) (hT : Irred T) (ψ : G → ℂ) (hψ : ψ 1 = 1) :
    (∀ g, (T g).trace = ψ g) ↔ ∀ g, T g = ψ g • 1 := by
  constructor
  · intro h g
    obtain rfl : d = 1 := by simpa [hψ] using h 1
    ext i j
    simp [← h, Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.trace]
  · intro h g
    have : NeZero d := ⟨hT.1.ne'⟩
    have : IsSimpleModule ℂ (Fin d → ℂ) :=
      { eq_bot_or_eq_top := fun V => hT.2 V fun g x hx => by simpa [h, smul_mulVec] using V.smul_mem (ψ g) hx }
    obtain rfl : d = 1 := by simpa using isSimpleModule_iff_finrank_eq_one.1 this
    simp [h]

theorem exists_sum {I : Type} [Fintype I] {d : I → ℕ} (T : ∀ i, G →* Mat (d i) ℂ) :
    ∃ (n : ℕ) (ρ : G →* Mat n ℂ), ∀ g, (ρ g).trace = ∑ i, (T i g).trace := by
  classical
  let e := (Fintype.equivFin (Σ i, Fin (d i))).symm
  refine ⟨_, ⟨⟨fun g => (blockDiagonal' fun i => T i g).submatrix e e, ?_⟩, fun g h => ?_⟩, fun g => ?_⟩
  · simp [← Pi.one_def]
  · simp [blockDiagonal'_mul]
  · rw [← trace_blockDiagonal']
    exact e.sum_comp (blockDiagonal' fun i => T i g).diag

theorem cyclotomic_one {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ) (k : ℕ) :
    ι (cyclotomicCharacter Qbar ℓ (1 : AbsoluteGaloisRat).toRingEquiv).1 ^ k = 1 := by
  rw [show (1 : AbsoluteGaloisRat).toRingEquiv = 1 from rfl]
  simp

theorem isBigO_congr {P Q : ℕ → Prop} {_ : DecidablePred P} {_ : DecidablePred Q} {a b : ℕ → ℤ} {m m' : ℕ} {f : ℝ → ℝ} {c θ : ℝ}
    (hθ : 0 ≤ θ) (h : (fun x : ℝ => (∑ p ∈ Finset.Iic ⌊x⌋₊ with P p, a p * Real.log p) - m * f x / c)
      =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2)
    (hm : m = m') (M : ℕ) (he : ∀ p, M < p → (P p → Q p) ∧ (Q p → P p ∧ a p = b p)) :
    (fun x : ℝ => (∑ p ∈ Finset.Iic ⌊x⌋₊ with Q p, b p * Real.log p) - m' * f x / c)
      =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2 := by
  subst hm
  let u (p : ℕ) : ℝ := (if Q p then b p * Real.log p else 0) - if P p then a p * Real.log p else 0
  have ht : Tendsto (fun x : ℝ => x ^ (θ + 1 / 2) * Real.log x ^ 2) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).atTop_mul_atTop₀ ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop)
  have hc := ((isLittleO_const_id_atTop (∑ p ∈ Finset.Iic M, u p)).comp_tendsto ht).isBigO
  refine (h.add hc).congr' ?_ .rfl
  filter_upwards [tendsto_nat_floor_atTop.eventually_ge_atTop M] with x hx
  have e : ∑ p ∈ Finset.Iic M, u p = ∑ p ∈ Finset.Iic ⌊x⌋₊, u p := by
    refine Finset.sum_subset (Finset.Iic_subset_Iic.2 hx) fun p _ hp => ?_
    obtain ⟨h₁, h₂⟩ := he p (by simpa using hp)
    by_cases q : Q p
    · simp [u, q, h₂ q]
    · simp [u, q, mt h₁ q]
  rw [Function.comp_apply, e]
  simp only [u, Finset.sum_sub_distrib, Finset.sum_filter]
  ring

end MainClauses.IntegralRep.JSum
