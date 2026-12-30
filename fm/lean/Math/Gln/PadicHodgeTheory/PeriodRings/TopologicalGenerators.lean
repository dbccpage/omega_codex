import Gln.PadicHodgeTheory.PeriodRings.KummerTower

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K
local notation "𝐁" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

theorem pow_smul_eq {σ : GalK K} {x ω : 𝐂} (h : σ • x = ω * x) (hω : σ • ω = ω) (i : ℕ) :
    σ ^ i • x = ω ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_smul, ih, smul_mul', smul_pow', hω, h, pow_succ, mul_assoc]

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)
  (hμ : ∀ g ∈ U, ∀ ζ : CompletedAlgebraicClosure O K, ζ ^ p ^ 2 = 1 → g • ζ = ζ)

local notation "H" => Hin O U
local notation "H∞" => KummerTowerSubgroup U ϖ
local notation "π" n:max => sharp p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) (rt n ϖ)

theorem sharp_tiltRoot_succ_pow (n : ℕ) : π (n + 1) ^ p = π n := by rw [← map_pow, tiltRoot_succ_pow₂]

include hK

theorem IsKummer.exists_smul_eq {g : GalK K} {n : ℕ} {ζ : 𝐂} (h : g • π n = ζ * π n) :
    ∃ ω, ω ^ p = ζ ∧ g • π (n + 1) = ω * π (n + 1) :=
  ⟨g • π (n + 1) / π (n + 1), by
    rw [div_pow, ← smul_pow', sharp_tiltRoot_succ_pow, h, mul_div_cancel_right₀ _ (hK.sharp_tiltRoot_ne_zero n)],
    (div_mul_cancel₀ _ (hK.sharp_tiltRoot_ne_zero _)).symm⟩

include hμ

theorem IsKummer.exists_pow_smul {τ : GalK K} (hτ : τ ∈ U)
    (hη : IsPrimitiveRoot (sharp p 𝒪 𝐂 (rt 1 (kummerCocycle₄ ϖ τ))) p) (n : ℕ) {g : GalK K} (hg : g ∈ U) :
    ∃ k : ℕ, τ ^ k • π n = g • π n := by
  set ζ := sharp p 𝒪 𝐂 (rt 1 (kummerCocycle₄ ϖ τ))
  have hζ : ζ ^ p ^ 2 = 1 := by rw [sq, pow_mul, hη.pow_eq_one, one_pow]
  have move : ∀ j, τ ^ p ^ j • π (j + 1) = ζ * π (j + 1) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_one, ← sharp_smul, smul_tiltRoot, smul_eq_kummerCocycle_mul, map_mul, map_mul]
    | succ j ih =>
      obtain ⟨ω, hω, h⟩ := hK.exists_smul_eq ih
      rw [pow_succ, pow_mul, pow_smul_eq h (hμ _ (U.pow_mem hτ _) ω
        (by rw [sq, pow_mul, hω, hη.pow_eq_one])), hω]
  induction n with
  | zero => exact ⟨0, by simpa [rt] using (hK.fixed g hg).symm⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨ω, hω, h⟩ := hK.exists_smul_eq (g := (τ ^ k)⁻¹ * g) (n := n) (ζ := 1)
      (by rw [mul_smul, ← hk, inv_smul_smul, one_mul])
    have := NeZero.mk (Fact.out : p.Prime).ne_zero
    obtain ⟨i, -, rfl⟩ := hη.eq_pow_of_pow_eq_one hω
    refine ⟨k + p ^ n * i, ?_⟩
    rw [pow_add, mul_smul, pow_mul, pow_smul_eq (move n) (hμ _ (U.pow_mem hτ _) ζ hζ), ← h,
      mul_smul, smul_inv_smul]

theorem eq_zero_of_tau (c : GalK K → 𝐁) (hc : ContinuousOn c (H : Subgroup (GalK K)))
    (hm : ∀ g ∈ H, ∀ g' ∈ H, c (g * g') = c g + g • c g') {τ : GalK K} (hτ : τ ∈ H)
    (hη : IsPrimitiveRoot (sharp p 𝒪 𝐂 (rt 1 (kummerCocycle₄ ϖ τ))) p) (h0 : ∀ g ∈ H∞, c g = 0)
    (h1 : c τ = 0) : ∀ g ∈ H, c g = 0 := by
  intro g hg
  have hk : ∀ k : ℕ, c (τ ^ k) = 0 := fun k => by
    induction k with
    | zero => exact h0 _ (pow_zero τ ▸ one_mem _)
    | succ k ih => rw [pow_succ, hm _ (pow_mem hτ k) _ hτ, ih, h1, smul_zero, add_zero]
  refine norm_le_zero_iff.1 (le_of_forall_gt fun ε hε => ?_)
  obtain ⟨V, hV, e⟩ := continuousOn_iff'.1 hc _ (Metric.isOpen_ball (x := 0) (ε := ε))
  obtain ⟨n, hn⟩ := hK.exists_level hV fun x hx => (e.subset ⟨by simpa [h0 x hx], hx.1⟩).1
  obtain ⟨k, h⟩ := hK.exists_pow_smul hμ hτ.1 hη n hg.1
  have hx : (τ ^ k)⁻¹ * g ∈ H := mul_mem (inv_mem (pow_mem hτ k)) hg
  have := (e.symm.subset ⟨hn _ ⟨hx, MulAction.mem_stabilizer_iff.2
    (by rw [mul_smul, ← h, inv_smul_smul])⟩, hx⟩).1
  rw [← mul_inv_cancel_left (τ ^ k) g, hm _ (pow_mem hτ k) _ hx, hk, zero_add, norm_smul_tiltCompletion]
  simpa using this

end PeriodRingTheory
