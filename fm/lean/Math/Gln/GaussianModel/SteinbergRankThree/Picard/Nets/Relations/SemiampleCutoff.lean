import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.PoincareSeries

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Half Lam Set Filter
open Bundles (IsUnitFn)
open scoped NNReal

variable [Datum] {P Γ : Type} [Leaf P] [Group Γ] [MulAction Γ P] {ω ρ τ : P → ℝ≥0} {R : ℕ}

def SemiOn (R : ℕ) (ρ : P → ℝ≥0) : Prop := ∃ n > 0, NefOn ⊥ (region P R) (ρ ^ n)

theorem _root_.SteinbergRankThree.Half.NefOn.semiOn (h : NefOn ⊥ (region P R) ρ) : SemiOn R ρ := ⟨1, one_pos, by simpa using h⟩

theorem SemiOn.mul (h : SemiOn R ρ) (k : SemiOn R τ) : SemiOn R (ρ * τ) :=
  let ⟨m, p, a⟩ := h; let ⟨n, q, b⟩ := k
  ⟨m * n, Nat.mul_pos p q, by rw [mul_pow, pow_mul, pow_mul' τ]; exact (a.pow n).mul (b.pow m)⟩

theorem _root_.SteinbergRankThree.Picard.IsSemiample.npow (h : IsSemiample ρ) (n : ℕ) : IsSemiample (ρ ^ n) := fun R =>
  (h R).imp fun _ h => ⟨h.1, pow_right_comm ρ .. ▸ h.2.pow n⟩

theorem sup_nnnorm_eq {a b : Cl} {r : ℝ≥0} (h : ‖a - b‖₊ ≤ r) : r ⊔ ‖a‖₊ = r ⊔ ‖b‖₊ := by
  have x := IsUltrametricDist.nnnorm_add_le_max (a - b) b
  have y := IsUltrametricDist.nnnorm_add_le_max (-(a - b)) a
  rw [nnnorm_neg] at y; simp only [neg_sub, sub_add_cancel] at x y; order

theorem exists_semiample_sup (a : Ample ω) (R) {ε : ℝ≥0} (p : 0 < ε) : ∃ R', ∀ {β τ ρ : P → ℝ≥0} {m}, 0 < m → IsSemiample β → IsSemiample τ →
    SemiOn R' ρ → (∀ z ∈ region P R', ρ z ≤ β z * ω z ^ m) → (∀ z ∈ region P R, ε ^ m * (β z * ω z ^ m) ≤ τ z) →
      (∀ z ∉ region P R, β z * ω z ^ m ≤ τ z) → IsSemiample (τ ⊔ (region P R).indicator ρ) := by
  obtain ⟨c, c0, h⟩ := a.runge
  obtain ⟨R', K, le, h⟩ := h R ε p
  refine ⟨R', fun {β τ ρ m} m0 b t ⟨r, r0, n⟩ big near far S => ?_⟩
  obtain ⟨k, k0, b, t⟩ := b.exists_common t (S ⊔ R')
  obtain ⟨N, h⟩ := eventually_atTop.1 (h ⊥ _ {β ^ k} (region_mono le_sup_right) (by simpa using b))
  obtain ⟨M, e⟩ : ∃ M, M = k * (r * (N + 1)) := ⟨_, rfl⟩
  obtain ⟨s, fn, eq⟩ : NefOn ⊥ (region P R') (ρ ^ M) := by rw [e, mul_left_comm, pow_mul]; exact n.pow _
  have (f) (i : f ∈ s) := h (m * M) (by grw [e, ← show 1 ≤ m from m0, ← show 1 ≤ k from k0, ← show 1 ≤ r from r0]; omega) (β ^ M)
    (by rw [e, pow_mul]; exact pow_mem (Submonoid.subset_closure (by simp)) _) f ⟨fn f i, fun z u =>
      (Finset.le_sup (f := fun g : P → Cl => ‖g z‖₊) i).trans <| (eq u).trans_le (by grw [Pi.pow_apply, big z u]; simp [mul_pow, pow_mul])⟩
  choose! g x y using this
  have t : NefOn ⊥ (region P S) (τ ^ M) := by rw [e, pow_mul]; exact (t.subset (region_mono le_sup_left)).pow _
  refine ⟨M, by rw [e]; positivity, (t.sup (.finsetSup fun f i => (x f i).1.nefOn)).congr fun z u => ?_⟩
  simp only [Pi.sup_apply, Pi.pow_apply, Finset.sup_apply]
  by_cases v : z ∈ region P R
  · rw [indicator_of_mem v, (pow_left_mono M).map_max, ← Pi.pow_apply ρ, ← eq (region_mono le v)]
    have (f) (i : f ∈ s) := sup_nnnorm_eq (r := τ z ^ M) <| ((y f i).2 z v).trans (by grw [← near z v]; simp [mul_pow, pow_mul])
    refine eq_of_forall_ge_iff fun c => ?_
    simp only [maxNorm, sup_le_iff, Finset.sup_le_iff]
    exact and_congr_right fun l => forall₂_congr fun f i => by simpa [l] using congrArg (· ≤ c) (this f i).symm
  · simp only [indicator_of_notMem v, zero_le, sup_of_le_left, sup_eq_left, Finset.sup_le_iff]
    refine fun f i => ((x f i).2 z (region_mono le_sup_left u)).trans ?_
    beta_reduce; grw [← far z v, NNReal.rpow_le_one inf_le_left c0.le]; simp [mul_pow, pow_mul]

structure SemiampleCutoffUnit (p : Polarisation P Γ) (R : ℕ) where
  θ : P → Cl
  near : ℕ
  unit : IsUnitFn θ
  le : R ≤ near
  large : ∀ z ∈ region P R, ℓ * p.ω z ^ 2 ≤ ‖θ z‖₊
  small : ∀ z ∉ region P near, ℓ * ‖θ z‖₊ ≤ p.ω z ^ 2
  semiample : ∀ᶠ R' in atTop, ∀ {ν ρ : P → ℝ≥0} {m}, 0 < m → IsSemiample ν → SemiOn R' ρ → (∀ z ∈ region P R', ρ z ≤ ℓ ^ m * ν z) →
    IsSemiample (ν * p.ω ^ (2 * m) ⊔ (region P near).indicator fun z => ρ z * ‖θ z‖₊ ^ m)

theorem exists_unit (p : Polarisation P Γ) (R) : ∃ θ, IsUnitFn θ ∧ (∀ z ∈ region P R, ℓ * p.ω z ≤ ‖θ z‖₊) ∧
    ∀ n : ℕ, ∃ R', ∀ z ∉ region P R', ℓ ^ n * ‖θ z‖₊ ≤ p.ω z := by
  obtain ⟨θ, d, h⟩ := Bundles.exists_isDominantUnit p R
  have e z : ‖θ z‖₊ = ℓ ^ d z * p.ω z := by
    rw [← Bundles.rpow_logNorm (h.unit.ne_zero z), h.lg_eq, NNReal.rpow_add ell_pos.ne', Bundles.rpow_logb (p.pos z), mul_comm]
  refine ⟨θ, h.unit, fun z m => ?_, fun n => (h.bounded (-n)).imp fun _ k z m => ?_⟩
  · rw [e]; gcongr; simpa using Bundles.ell_rpow_strictMono.monotone (h.one_le z m)
  · rw [e, ← mul_assoc, ← NNReal.rpow_natCast, ← NNReal.rpow_add ell_pos.ne']
    exact mul_le_of_le_one_left' (NNReal.rpow_le_one_of_one_le_of_nonpos one_lt_ell.le (by linarith [not_le.1 (mt (k z) m)]))

instance (p : Polarisation P Γ) (R) : Nonempty (SemiampleCutoffUnit p R) := by
  obtain ⟨θ, u, large, small⟩ := exists_unit p R
  obtain ⟨b, B⟩ : ∃ b : ℕ, ∀ z, ‖θ z‖₊ ≤ ℓ ^ b * p.ω z := by
    obtain ⟨S, h⟩ := small 0
    obtain ⟨C, up⟩ := (domain_region ⊥ S).exists_le u.1.nefOn
    obtain ⟨c, c0, lo⟩ := (domain_region ⊥ S).exists_pos (p.ample.nef ⊥ S) fun z _ => p.pos z
    refine (pow_unbounded_of_one_lt (C / c ⊔ 1) one_lt_ell).imp fun b l z => ?_
    grw [← l]; by_cases m : z ∈ region P S
    · grw [up z m, ← lo z m, ← le_sup_left, div_mul_cancel₀ _ c0.ne']
    · grw [← le_sup_right]; simpa using h z m
  obtain ⟨S, small⟩ := small (b + 1)
  replace small z (m : z ∉ region P (R ⊔ S)) := small z (mt (region_mono le_sup_right ·) m)
  have l0 := ell_pos; have l1 := one_lt_ell.le
  obtain ⟨R', h⟩ := exists_semiample_sup p.ample (R ⊔ S) (ε := (ℓ ^ (b + 1) * ℓ ^ b)⁻¹) (by positivity)
  refine ⟨fun z => θ z ^ 2, R ⊔ S, u.pow 2, le_sup_left, fun z m => ?_, fun z m => ?_, (eventually_ge_atTop R').mono fun T le ν ρ m m0 n r k => ?_⟩
  · grw [nnnorm_pow, ← large z m, mul_pow, ← le_self_pow₀ l1 two_ne_zero]
  · grw [nnnorm_pow, ← small z m, mul_pow, ← pow_mul, ← le_self_pow₀ l1 (by omega)]
  refine h (β := fun z => (ℓ ^ (b + 1) * ‖θ z‖₊) ^ m * ν z) m0 (.mul (.npow ((Nef.ell (b + 1 : ℕ)).mul u.1.nef).semiample m) n)
    (n.mul ((p.ample.nef ⊥).pow _).semiample) (.mul (r.imp fun _ h => ⟨h.1, h.2.subset (region_mono le)⟩) ((u.pow 2).1.nefOn.pow m).semiOn)
    (fun z i => ?_) (fun z _ => ?_) fun z i => ?_
  · grw [k z (region_mono le i), nnnorm_pow, sq]; nth_grw 1 [B z]; exact le_of_eq (by ring)
  · grw [B z]; exact le_of_eq (by simp only [Pi.mul_apply, Pi.pow_apply, inv_pow]; field_simp; ring)
  · grw [small z i]; exact le_of_eq (by simp only [Pi.mul_apply, Pi.pow_apply]; ring)

end SteinbergRankThree.Picard.Relations
