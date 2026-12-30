import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ intMat)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsForm IsRootSystem law homAsPoint)

namespace LBettiCoord
open MainClauses.AbelianCuspForms
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_coord {n : ℕ} {M : Type} [Group M] (e : Multiplicative (Fin n → ℚ) →* M)
    (hker : ∀ x, e (.ofAdd x) = 1 ↔ ∀ i, ∃ a : ℤ, x i = a) (hrange : ∀ (y : M) (m : ℕ), y ^ ℓ ^ m = 1 → y ∈ Set.range e) :
    ∃ S : Coord ℓ n M, ∀ v : Fin n → ℚ, (∀ i, v i ∈ TateLatticeCoordinates.away ℓ) → S.p (.ofAdd fun i => (v i : ℚ_[ℓ])) = e (.ofAdd v) := by
  choose w hw hw' using TateLatticeCoordinates.exists_approx (ℓ := ℓ)
  have key : ∀ (x : Fin n → ℚ_[ℓ]) (v : Fin n → ℚ), (∀ i, v i ∈ TateLatticeCoordinates.away ℓ) → (∀ i, ‖x i - v i‖ ≤ 1) →
      e (.ofAdd fun i => w (x i)) = e (.ofAdd v) := fun x v hv hx => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, hker]
    refine fun i => TateLatticeCoordinates.int_of_norm (sub_mem (hw _) (hv i)) ?_
    have : (((fun i => w (x i)) - v : Fin n → ℚ) i : ℚ_[ℓ]) = (x i - v i) + -(x i - w (x i)) := by
      simp only [Pi.sub_apply]; push_cast; ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le (hx i) (by rw [norm_neg]; exact hw' _))
  let p : Multiplicative (Fin n → ℚ_[ℓ]) →* M := MonoidHom.mk' (fun x => e (.ofAdd fun i => w (x.toAdd i))) fun x y => by
    rw [← map_mul, ← ofAdd_add]
    refine key _ _ (fun i => add_mem (hw _) (hw _)) fun i => ?_
    have : (x * y).toAdd i - (((fun i => w (x.toAdd i)) + fun i => w (y.toAdd i) : Fin n → ℚ) i : ℚ) =
        (x.toAdd i - w (x.toAdd i)) + (y.toAdd i - w (y.toAdd i)) := by
      simp only [Pi.add_apply, toAdd_mul]; push_cast; ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le (hw' _) (hw' _))
  have hp : ∀ x : Fin n → ℚ_[ℓ], p (.ofAdd x) = e (.ofAdd fun i => w (x i)) := fun _ => rfl
  have hpow : ∀ (v : Fin n → ℚ) (m : ℕ), e (.ofAdd v) ^ ℓ ^ m = 1 ↔ ∀ i, ∃ a : ℤ, (ℓ : ℚ) ^ m * v i = a := fun v m => by
    rw [← map_pow, ← ofAdd_nsmul, hker]
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  refine ⟨⟨p, fun x => ⟨fun h i => ?_, fun h => ?_⟩, fun y => ⟨?_, ?_⟩⟩, fun v hv => key _ v hv fun i => by simp⟩
  · obtain ⟨a, ha⟩ := (hker _).1 ((hp x).symm.trans h) i
    have : x i = (x i - w (x i)) + (a : ℚ_[ℓ]) := by rw [show w (x i) = a from ha]; push_cast; ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le (hw' _) (Padic.norm_int_le_one a))
  · rw [hp, key x 0 (fun _ => zero_mem _) (by simpa using h), ofAdd_zero, map_one]
  · rintro ⟨x, rfl⟩
    choose k a hk using fun i => hw (x.toAdd i)
    refine ⟨∑ i, k i, (hpow _ _).2 fun i => ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact ⟨ℓ ^ d * a i, by push_cast; rw [hd, ← hk i]; ring⟩
  · rintro ⟨m, hm⟩
    obtain ⟨v, rfl⟩ := hrange y m hm
    exact ⟨.ofAdd fun i => (v.toAdd i : ℚ_[ℓ]), key _ v.toAdd (fun i => ⟨m, (hpow v.toAdd m).1 hm i⟩) fun i => by simp⟩

theorem exists_cpt {g : ℕ} {M : Type} [Group M] (period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g) (e : Multiplicative (E g) →* M)
    (hs : Function.Surjective e) (hker : ∀ a, e (.ofAdd (period a)) = 1 ↔ ∀ i, ∃ k : ℤ, a i = k) :
    ∃ S : Coord ℓ (g + g) M, ∀ (a : HomologyBasisIndex g → ℤ) (j : ℕ),
      cpt S (fun i => a i / ℓ ^ j) = e (.ofAdd (period fun i => a i / ℓ ^ j)) := by
  have hl : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hl' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  let q : Multiplicative (Fin (g + g) → ℚ) →* M :=
    MonoidHom.mk' (fun x => e (.ofAdd (period fun i => (x.toAdd (finSumFinEquiv i) : ℝ)))) fun x y => by
      rw [← map_mul, ← ofAdd_add, ← map_add]
      congr 3
      funext i
      simp
  have hq : ∀ x : Fin (g + g) → ℚ, q (.ofAdd x) = e (.ofAdd (period fun i => (x (finSumFinEquiv i) : ℝ))) := fun _ => rfl
  have hq' : ∀ (a : HomologyBasisIndex g → ℤ) (j : ℕ), q (.ofAdd fun i => a (finSumFinEquiv.symm i) / ℓ ^ j) =
      e (.ofAdd (period fun i => a i / ℓ ^ j)) := fun a j => by
    rw [hq]
    congr 3
    funext i
    simp
  refine (exists_coord (ℓ := ℓ) q (fun x => ?_) fun y m hy => ?_).imp fun S hS a j => ?_
  rotate_right
  · rw [← hq', ← hS _ fun i => ⟨j, a (finSumFinEquiv.symm i), by field_simp⟩]
    refine congrArg (fun x => S.p (.ofAdd x)) (funext fun i => ?_)
    simp
  · rw [hq, hker]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · obtain ⟨k, hk⟩ := h (finSumFinEquiv.symm i)
      rw [Equiv.apply_symm_apply] at hk
      exact ⟨k, by exact_mod_cast hk⟩
    · obtain ⟨k, hk⟩ := h (finSumFinEquiv i)
      exact ⟨k, by rw [hk]; simp⟩
  · obtain ⟨w, rfl⟩ := hs y
    obtain ⟨a, ha⟩ := period.surjective w.toAdd
    have hw : w = .ofAdd (period a) := by rw [ha]; rfl
    rw [hw, ← map_pow, ← ofAdd_nsmul, ← map_nsmul, hker] at hy
    choose k hk using hy
    refine ⟨_, (hq' k m).trans ?_⟩
    rw [hw]
    congr 3
    funext i
    rw [← hk i]
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    field_simp

theorem p_appr {g : ℕ} {M : Type} [Group M] (S : Coord ℓ (g + g) M) (m : ℕ) (a : HomologyBasisIndex g → ℤ_[ℓ]) :
    S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • fun i => (a (finSumFinEquiv.symm i) : ℚ_[ℓ]))) =
      cpt S fun i => (((a i).appr m : ℤ) : ℚ_[ℓ]) / ℓ ^ m := by
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine (TateLatticeCoordinates.p_eq_iff S _ _).2 fun i => ?_
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec m (a (finSumFinEquiv.symm i)))
  have h := congrArg (fun t : ℤ_[ℓ] => (t : ℚ_[ℓ])) hw
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at h
  refine le_of_eq_of_le (congrArg norm (?_ : _ = (w : ℚ_[ℓ]))) w.2
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Int.cast_natCast]
  field_simp
  linear_combination -h

theorem toZModPow_eq (m : ℕ) (z : ℤ_[ℓ]) : PadicInt.toZModPow m z = (z.appr m : ℕ) := rfl

theorem dvd_value {g : ℕ} (m c : ℕ) (t : ℤ) (ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (a b : HomologyBasisIndex g → ℤ_[ℓ])
    (h : ‖((a ⬝ᵥ ((t : ℤ_[ℓ]) • intMat ℤ_[ℓ] ψ) *ᵥ b : ℤ_[ℓ]) : ℚ_[ℓ]) - c‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖) :
    ((ℓ ^ m : ℕ) : ℤ) ∣ t * ((fun i => ((a i).appr m : ℤ)) ⬝ᵥ ψ *ᵥ fun i => ((b i).appr m : ℤ)) - c := by
  have h₁ : ‖(a ⬝ᵥ ((t : ℤ_[ℓ]) • intMat ℤ_[ℓ] ψ) *ᵥ b - c : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-m : ℤ) := by
    rw [← Padic.norm_p_pow, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast]
    exact h
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at h₁
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h₁]
  simp only [mulVec, dotProduct, map_sub, map_sum, map_mul, map_natCast, map_intCast, Matrix.smul_apply, map_apply, smul_eq_mul,
    toZModPow_eq m (a _), toZModPow_eq m (b _), Finset.mul_sum]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem exp_eq (n c : ℕ) (N : ℤ) (hn : n ≠ 0) (h : (n : ℤ) ∣ N - c) :
    Complex.exp (2 * Real.pi * Complex.I * N / n) = Complex.exp (2 * Real.pi * Complex.I / n) ^ c := by
  obtain ⟨k, hk⟩ := h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  rw [sub_eq_iff_eq_add.1 hk]
  push_cast
  field_simp
  ring

theorem reindex_value {g : ℕ} (Ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) (a b : HomologyBasisIndex g → ℤ_[ℓ]) :
    (fun i => (a (finSumFinEquiv.symm i) : ℚ_[ℓ])) ⬝ᵥ reindex finSumFinEquiv finSumFinEquiv (Ψ.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) *ᵥ
      (fun i => (b (finSumFinEquiv.symm i) : ℚ_[ℓ])) = ((a ⬝ᵥ Ψ *ᵥ b : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  change _ = PadicInt.Coe.ringHom (a ⬝ᵥ Ψ *ᵥ b)
  simp only [mulVec, dotProduct, map_sum, map_mul, reindex_apply, submatrix_apply]
  refine Fintype.sum_equiv finSumFinEquiv.symm _ _ fun i => ?_
  congr 1
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j => rfl

end LBettiCoord

theorem bettiCoord (ℓ : ℕ) [Fact ℓ.Prime] (_ : HomomorphismMatrix ℓ) : LBettiCoord ℓ := by
  intro g B u
  obtain ⟨S, hS⟩ := LBettiCoord.exists_cpt (ℓ := ℓ) u.period u.e u.surjective u.ker
  refine ⟨S, hS, ?_⟩
  rintro 𝓛 d ε ψ ⟨ψ', -, h', hP⟩ h
  obtain rfl : ψ = ψ' := by
    ext i j
    have := (h (Pi.single i 1) (Pi.single j 1)).symm.trans (h' _ _)
    simpa using this
  refine ⟨fun i j => PadicInt.norm_le_one _, fun m c a b ha hb hc => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a' : HomologyBasisIndex g → ℤ_[ℓ], a = fun i => (a' (finSumFinEquiv.symm i) : ℚ_[ℓ]) :=
    ⟨fun i => ⟨a (finSumFinEquiv i), ha _⟩, funext fun i => by simp⟩
  obtain ⟨b, rfl⟩ : ∃ b' : HomologyBasisIndex g → ℤ_[ℓ], b = fun i => (b' (finSumFinEquiv.symm i) : ℚ_[ℓ]) :=
    ⟨fun i => ⟨b (finSumFinEquiv i), hb _⟩, funext fun i => by simp⟩
  have hm : 0 < ℓ ^ m := pow_pos (Fact.out : ℓ.Prime).pos m
  rw [LBettiCoord.reindex_value, show (ε * d : ℤ_[ℓ]) = (ε * d : ℤ) by simp] at hc
  have hv := hP (ℓ ^ m) (fun i => (a i).appr m) (fun i => (b i).appr m) hm
  rw [LBettiCoord.exp_eq _ c _ hm.ne' (LBettiCoord.dvd_value m c _ ψ a b hc)] at hv
  rw [LBettiCoord.p_appr, LBettiCoord.p_appr, hS, hS]
  simpa only [Nat.cast_pow] using hv

end AbelianMotives.ClassicalResults₂.VersalFamily
