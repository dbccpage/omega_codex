import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.IsogenyToConjugate
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.WeilPairingGalois

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ intMat Family DeligneModule IsPrimeOver IsFrob intMat_mul)
open VersalFamily (E)

namespace Isog
variable {g : ℕ}

theorem eq_one_of_lt {w : AbsoluteValue Qbar ℝ} (u : IsNonarchimedean w) {η : Qbar} {m : ℕ} (hη : η ^ m = 1)
    (hm : ¬ w m < 1) (h : w (η - 1) < 1) : η = 1 := by
  have le : w η ≤ 1 := by simpa using (u (η - 1) 1).trans (max_le h.le w.map_one.le)
  have pow (n : ℕ) : w (η ^ n - 1) < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show η ^ (n + 1) - 1 = η * (η ^ n - 1) + (η - 1) by ring]
      refine (u _ _).trans_lt (max_lt ?_ h)
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) le).trans_lt ih
  have sum (n : ℕ) : w (∑ i ∈ Finset.range n, η ^ i - n) < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (u _ _).trans_lt (max_lt ih (pow n))
  by_contra n
  have z := geom_sum_mul η m
  rw [hη, sub_self, mul_eq_zero, sub_eq_zero] at z
  have := sum m
  rw [z.resolve_right n, zero_sub, w.map_neg] at this
  exact hm this

theorem not_lt_one {r m : ℕ} {w : AbsoluteValue Qbar ℝ} (hw : IsPrimeOver r w) (h : r.Coprime m) : ¬ w m < 1 := fun l => by
  have int (a : ℤ) : w a ≤ 1 := hw.ultra.apply_intCast_le_one (by simp) w.map_one w.map_neg
  have mul (a : ℤ) {y : Qbar} (hy : w y < 1) : w (a * y) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left (w.nonneg _) (int a)).trans_lt hy
  have hr : w r < 1 := by
    rw [hw.apply_eq]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hw.prime.one_lt)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (a : Qbar) * r + b * m = 1 := by exact_mod_cast e
  have := (hw.ultra _ _).trans_lt (max_lt (mul a hr) (mul b l))
  rw [e, w.map_one] at this
  exact lt_irrefl _ this

theorem cyclotomic_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {r q : ℕ} {w : AbsoluteValue Qbar ℝ} {τ : GalQ} (hw : IsPrimeOver r w)
    (ne : r ≠ ℓ) (h : IsFrob w q τ) : (cyclotomicCharacter Qbar ℓ τ.toRingEquiv : ℤ_[ℓ]) = q := by
  have pos := hℓ.out.pos
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ ^ n)
  have one : w ζ = 1 := by
    have := congrArg w hζ.1
    rwa [map_pow, w.map_one, pow_eq_one_iff_of_nonneg (w.nonneg _) (by positivity)] at this
  have n0 : ζ ^ q ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by positivity))
  have h1 : τ ζ = ζ ^ q := by
    refine (div_eq_one_iff_eq n0).1 (eq_one_of_lt hw.ultra (m := ℓ ^ n) ?_
      (not_lt_one hw (((Nat.coprime_primes hw.prime hℓ.out).2 ne).pow_right n)) ?_)
    · rw [div_pow, ← map_pow, pow_right_comm, hζ.1, map_one, one_pow, div_one]
    · rw [div_sub_one n0, map_div₀, map_pow, one, one_pow, div_one]
      exact h ζ one.le
  have h3 : τ ζ = ζ ^ ((cyclotomicCharacter Qbar ℓ τ.toRingEquiv : ℤ_[ℓ]).toZModPow n).val :=
    cyclotomicCharacter.spec ℓ τ.toRingEquiv ζ hζ.1
  have h4 := ((hζ.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq).1 (h3.symm.trans h1)
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at h4
  simpa using h4

theorem IsComplexLinear₂.norm_sq {π : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g} {f J ψ : Mx g ℝ} (h : IsComplexLinear₂ π f J)
    (hψ : ∀ a b, (inner ℂ (π a) (π b)).im = a ⬝ᵥ ψ *ᵥ b) (a) : ‖π (f *ᵥ a)‖ ^ 2 = a ⬝ᵥ (fᵀ * ψ * f) *ᵥ J *ᵥ a := by
  have k := hψ (f *ᵥ a) (f *ᵥ J *ᵥ a)
  rw [h, inner_smul_right, Complex.I_mul_im] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a fᵀ, vecMul_transpose, ← k]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

theorem map_intMat {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k') (A : Mx g ℤ) :
    φ.mapMatrix (intMat k A) = intMat k' A := by
  ext i l; simp

theorem map_form {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k') (A : Mx g k) (ψ : Mx g ℤ) :
    φ.mapMatrix (Aᵀ * intMat k ψ * A) = (φ.mapMatrix A)ᵀ * intMat k' ψ * φ.mapMatrix A := by
  rw [map_mul, map_mul, map_intMat]
  rfl

end Isog
open Isog

theorem fFrobenius (ℓ : ℕ) [Fact ℓ.Prime] (hI : FIsogeny ℓ) (hT : ATrace) : FFrobenius ℓ := by
  intro X g p P j D e x f r k w τ S hg B pair T tr hP cm keep mv hw ne int fr
  obtain ⟨u, s, hu, -, cu, hs⟩ := hI g p (X g) P j D e x f τ S 1 B T hP cm keep mv one_pos
  obtain ⟨hx, hf, sim⟩ := cm
  have cx : IsComplexLinear₂ ((X g).period (e ∘ x)) (intMat ℝ f) (aeval (intMat ℝ D.F) j) := sim.complex
  have cu : IsComplexLinear₂ ((X g).period (e ∘ τ ∘ x)) (intMat ℝ u) (aeval (intMat ℝ D.F) j) := cu
  let ι : Mx g ℤ_[ℓ] →+* Mx g ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix
  have hs : ι (S * intMat ℤ_[ℓ] f) = intMat ℚ_[ℓ] u * aeval (intMat ℚ_[ℓ] D.F) s := hs
  obtain ⟨a, ha, sa⟩ := hT g D.F P ℚ_[ℓ] (aeval (intMat ℚ_[ℓ] D.F) s) hP D.root (aeval_mem_adjoin_singleton _ _) fun i => by
    have adj : D.F ^ i * u.adjugate * u = u.det • D.F ^ i := by
      rw [mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one]
    have e₁ : f * (D.F ^ i * u.adjugate) * u = f * (u.det • D.F ^ i) := by rw [mul_assoc, adj]
    have e₂ : (u.det • D.F ^ i) * D.F = D.F * (u.det • D.F ^ i) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, pow_mul_comm']
    obtain ⟨L, hL⟩ := IsComplexLinear₂.exists_linear (A := intMat ℝ (f * (D.F ^ i * u.adjugate))) (isUnit_intMat ℝ hu) cu <| by
      rw [cast_eq ℝ e₁]
      exact cx.mul (mul_aeval (cast_eq ℝ e₂) j)
    obtain ⟨t, ht⟩ := tr r k w τ x e S _ L hw ne hx int fr mv hL
    rw [intMat_mul, mul_assoc, trace_mul_comm, mul_assoc] at ht
    have h₁ : (ι (intMat ℤ_[ℓ] (D.F ^ i * u.adjugate) * (S * intMat ℤ_[ℓ] f))).trace = t :=
      ((AddMonoidHom.map_trace PadicInt.Coe.ringHom _).symm.trans (congrArg _ ht)).trans (map_intCast _ t)
    have h₂ : intMat ℚ_[ℓ] (u.det • D.F ^ i) = u.det • intMat ℚ_[ℓ] D.F ^ i :=
      (map_zsmul (Int.castRingHom ℚ_[ℓ]).mapMatrix _ _).trans (congrArg _ (map_pow _ _ _))
    rw [map_mul, hs, map_intMat, ← mul_assoc, ← intMat_mul, adj, h₂, smul_mul_assoc, trace_smul, zsmul_eq_mul] at h₁
    refine ⟨t / u.det, ?_⟩
    have : (u.det : ℚ_[ℓ]) ≠ 0 := Int.cast_ne_zero.2 hu
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff this, mul_comm, h₁]
  have hθ : ι (S * intMat ℤ_[ℓ] f) = (Rat.castHom ℚ_[ℓ]).mapMatrix (intMat ℚ u * a) := by
    rw [map_mul (Rat.castHom ℚ_[ℓ]).mapMatrix, map_intMat, hs, sa]
    rfl
  have aF : a * intMat ℚ D.F = intMat ℚ D.F * a := by
    obtain ⟨q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ ha
    exact (mul_aeval rfl q).symm
  have cθ : IsComplexLinear₂ ((X g).period (e ∘ τ ∘ x)) ((Rat.castHom ℝ).mapMatrix (intMat ℚ u * a)) (aeval (intMat ℝ D.F) j) := by
    have := congrArg (Rat.castHom ℝ).mapMatrix aF
    rw [map_mul, map_mul, map_intMat] at this
    rw [map_mul, map_intMat]
    exact cu.mul (mul_aeval this j)
  obtain ⟨ψ, -, hψ⟩ := B.principal (hx.map e)
  obtain ⟨ψ', -, hψ'⟩ := B.principal ((hx.gal τ).map e)
  have gal := lGalPairing ℓ X g hg B pair τ hx
  rw [cyclotomic_eq hw ne fr] at gal
  obtain ⟨c, -, pair⟩ := pair
  have p₁ := pair e hg hx hψ
  have p₂ := pair e hg (hx.gal τ) hψ'
  have hc : c e ≠ 0 := fun z => by
    have : Nonempty (HomologyBasisIndex g) := ⟨.inl ⟨0, hg⟩⟩
    have b := B.isUnit_betti hx e
    have := (((isUnit_transpose _).2 b).mul ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℤ_[ℓ]))).mul b
    rw [p₁, z, zero_smul] at this
    exact not_isUnit_zero this
  have s₁ : Sᵀ * intMat ℤ_[ℓ] ψ' * S = (r ^ k) • intMat ℤ_[ℓ] ψ := by
    refine smul_right_injective _ hc ?_
    have mv : (X g).gal τ x * (X g).betti x e = (X g).betti (τ ∘ x) e * S := mv
    calc c e • (Sᵀ * intMat ℤ_[ℓ] ψ' * S)
        = ((X g).betti (τ ∘ x) e * S)ᵀ * J (Fin g) ℤ_[ℓ] * ((X g).betti (τ ∘ x) e * S) := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← p₂]
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = ((X g).betti x e)ᵀ * (((X g).gal τ x)ᵀ * J (Fin g) ℤ_[ℓ] * (X g).gal τ x) * (X g).betti x e := by
          rw [← mv]
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = c e • (r ^ k) • intMat ℤ_[ℓ] ψ := by
          rw [gal, Matrix.mul_smul, Matrix.smul_mul, p₁, Nat.cast_smul_eq_nsmul, smul_comm]
  have s₂ : (S * intMat ℤ_[ℓ] f)ᵀ * intMat ℤ_[ℓ] ψ' * (S * intMat ℤ_[ℓ] f) =
      (r ^ k) • ((intMat ℤ_[ℓ] f)ᵀ * intMat ℤ_[ℓ] ψ * intMat ℤ_[ℓ] f) := by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← s₁]
    simp only [transpose_mul, Matrix.mul_assoc]
  have s₃ : (intMat ℚ u * a)ᵀ * intMat ℚ ψ' * (intMat ℚ u * a) = (r ^ k) • ((intMat ℚ f)ᵀ * intMat ℚ ψ * intMat ℚ f) := by
    have inj : Function.Injective ((Rat.castHom ℚ_[ℓ]).mapMatrix : Mx g ℚ →+* Mx g ℚ_[ℓ]) :=
      Matrix.map_injective (Rat.castHom ℚ_[ℓ]).injective
    have := congrArg ι s₂
    rw [map_form, map_nsmul, map_form, map_intMat] at this
    refine inj ?_
    rw [map_form, map_nsmul, map_form, map_intMat, ← hθ]
    exact this
  have s₄ := congrArg (Rat.castHom ℝ).mapMatrix s₃
  rw [map_form, map_nsmul, map_form, map_intMat] at s₄
  refine ⟨intMat ℚ u * a, ?_, ⟨cθ, fun b => ?_⟩, hθ⟩
  · have := ((isUnit_move B hx mv).mul (hf.map (Int.castRingHom ℤ_[ℓ]).mapMatrix)).map ι
    have : IsUnit ((Rat.castHom ℚ_[ℓ]).mapMatrix (intMat ℚ u * a)) := hθ ▸ this
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero, _root_.map_ne_zero] at this
    exact (isUnit_iff_isUnit_det _).2 this.isUnit
  · have l := sim.length b
    rw [one_mul] at l
    refine (cθ.norm_sq hψ' b).trans ?_
    rw [s₄, ← l, cx.norm_sq hψ, smul_mulVec, dotProduct_smul, nsmul_eq_mul, Nat.cast_pow]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
