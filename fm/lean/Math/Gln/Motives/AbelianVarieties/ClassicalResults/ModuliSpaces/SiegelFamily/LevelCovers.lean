import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix MvPolynomial
open AppellHumbert₂ (E Period)

namespace LevelCoverClosure
variable {g : ℕ}

def dg (g : ℕ) {R : Type} [CommRing R] (c : R) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) R := fromBlocks (c • 1) 0 0 1

theorem dg_transpose_mul_J_mul_dg {R : Type} [CommRing R] (c : R) : (dg g c)ᵀ * J (Fin g) R * dg g c = c • J (Fin g) R := by
  simp [dg, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]

theorem intMat_diagonalMatrix {R : Type} [CommRing R] (c : ℤ) : intMat R (dg g c) = dg g (c : R) := by
  ext (i | i) (k | k) <;> simp only [dg, Matrix.map_apply, fromBlocks_apply₁₁, Matrix.smul_apply] <;> simp [one_apply]

theorem dg_mul_dg₃ {R : Type} [CommRing R] {c c' y : R} {N : ℕ} (h : c * c' = 1 + N * y) :
    dg g c * dg g c' = 1 + N • fromBlocks (y • 1) 0 0 0 := by
  simp only [dg, fromBlocks_multiply, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, smul_smul, h]
  ext (i | i) (k | k) <;> simp [one_apply, -nsmul_eq_mul, Matrix.smul_apply]
  split_ifs <;> simp

theorem intMat_form (R : Type) [CommRing R] {T ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} (h : Tᵀ * ψ * T = J (Fin g) ℤ) :
    (intMat R T)ᵀ * intMat R ψ * intMat R T = J (Fin g) R := by
  rw [← map_J (Fin g) (Int.castRingHom R), ← h]
  change _ = intMat R _
  rw [intMat_mul, intMat_mul]
  rfl

theorem std_chg {Ω : Period g} {T ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ}
    (hψ : ∀ a b, (inner ℂ (Ω a) (Ω b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) (h : Tᵀ * ψ * T = J (Fin g) ℤ) : Std (chg Ω T) := by
  intro a b
  rw [chg, chg, hψ, ← intMat_form ℝ h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

theorem alternating {Ω : Period g} {ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ}
    (hψ : ∀ a b, (inner ℂ (Ω a) (Ω b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) : ψᵀ = -ψ := by
  ext i k
  have h₁ := hψ (Pi.single i 1) (Pi.single k 1)
  have h₂ := hψ (Pi.single k 1) (Pi.single i 1)
  rw [← inner_conj_symm, Complex.conj_im, h₂] at h₁
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply, Matrix.map_apply] at h₁
  have : -ψ k i = ψ i k := by exact_mod_cast h₁
  simp [← this]

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_inverse (c : ℤ_[ℓ]) (j : ℕ) : ∃ c' : ℤ, IsUnit c → ∃ y, c * c' = 1 + (ℓ ^ j : ℕ) * y := by
  by_cases h : IsUnit c
  · obtain ⟨b, hb⟩ := h.exists_right_inv
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec j b)
    refine ⟨PadicInt.appr b j, fun _ => ⟨-(c * y), ?_⟩⟩
    push_cast
    linear_combination hb - c * hy
  · exact ⟨0, fun k => absurd k h⟩

theorem exists_symplectic_mul_congr (hSp : SymplecticStrongApproximation) (hg : 0 < g) {j : ℕ} {γ s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} {c : ℤ_[ℓ]} {c' : ℤ}
    (hc : IsUnit c → ∃ y, c * c' = 1 + (ℓ ^ j : ℕ) * y) (u : IsUnit γ)
    (h : γᵀ * J (Fin g) ℤ_[ℓ] * γ = c • J (Fin g) ℤ_[ℓ]) (hs : s ∈ symplecticGroup (Fin g) ℤ_[ℓ]) :
    ∃ σ ∈ symplecticGroup (Fin g) ℤ, ∃ w, γ * intMat ℤ_[ℓ] (σ * dg g c') = s + ℓ ^ j • w := by
  obtain ⟨δ, hδ⟩ := u.exists_right_inv
  have k : c • (δᵀ * J (Fin g) ℤ_[ℓ] * δ) = J (Fin g) ℤ_[ℓ] := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]
    calc _ = (γ * δ)ᵀ * J (Fin g) ℤ_[ℓ] * (γ * δ) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by simp [hδ]
  have uc : IsUnit c := by
    have := congrFun (congrFun k (.inr ⟨0, hg⟩)) (.inl ⟨0, hg⟩)
    rw [Matrix.smul_apply, smul_eq_mul] at this
    exact IsUnit.of_mul_eq_one _ (this.trans (by simp [J]))
  obtain ⟨y, hy⟩ := hc uc
  obtain ⟨σ, hσ, w, hw⟩ := hSp ℓ g j (δ * s * dg g c) <| by
    rw [SymplecticGroup.mem_iff'] at hs ⊢
    rw [← uc.smul_left_cancel, ← dg_transpose_mul_J_mul_dg (g := g) c]
    conv_rhs => rw [← hs, ← k]
    simp only [transpose_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨σ, hσ, s * fromBlocks (y • 1) 0 0 0 + γ * w * dg g (c' : ℤ_[ℓ]), ?_⟩
  rw [intMat_mul, hw, intMat_diagonalMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (δ * s), dg_mul_dg₃ hy,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hδ]
  simp only [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, smul_add, Matrix.mul_smul, Matrix.smul_mul, add_assoc,
    Matrix.mul_assoc]

theorem norm_le_of_congr (s w : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) (j : ℕ) (a : HomologyBasisIndex g → ℤ) :
    ‖(s.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => (a l : ℚ_[ℓ]) / ℓ ^ j) -
      (s + ℓ ^ j • w).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => (a l : ℚ_[ℓ]) / ℓ ^ j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have n : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  convert show ‖PadicInt.Coe.ringHom (∑ k, -(w i k * (a k : ℤ_[ℓ])))‖ ≤ 1 from PadicInt.norm_le_one _ using 2
  simp only [Pi.sub_apply, mulVec, dotProduct, coe_eq, Matrix.map_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
  simp only [map_add, map_mul, map_neg, map_intCast, map_natCast, Nat.cast_pow, map_pow]
  field_simp
  ring

theorem congr_of_norm_le {A s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} {j : ℕ}
    (h : ∀ k, ‖(A.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => (Pi.single (M := fun _ => ℤ) k 1 l : ℤ) / ℓ ^ j) -
      s.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => (Pi.single (M := fun _ => ℤ) k 1 l : ℤ) / ℓ ^ j‖ ≤ 1) :
    ∃ w, A = s + ℓ ^ j • w := by
  have this (i k : HomologyBasisIndex g) : ∃ y, A i k - s i k = ℓ ^ j * y := by
    refine Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ j).1 ?_)
    simpa using norm_sub_le_of_torsion i k (h k)
  choose w hw using this
  refine ⟨of w, ?_⟩
  ext1 i k
  rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, of_apply, Nat.cast_pow, ← hw, add_sub_cancel]

variable {X : Family ℓ g} {d : ℕ} (M : Model X d) (e : Qbar →+* ℂ)

theorem aeval_comp_map (x : Fin X.m → Qbar) :
    e.comp (aeval x : MvPolynomial (Fin X.m) ℚ →ₐ[ℚ] Qbar).toRingHom =
      (aeval (e ∘ x) : MvPolynomial (Fin X.m) ℚ →ₐ[ℚ] ℂ).toRingHom :=
  RingHom.ext fun f => (Family.aeval_comp e x f).symm

theorem algebraic {x : Fin X.m → Qbar} (hx : X.IsPointOfBase x) (j a k) : ∃ y, e y = (M.tor j).w ⟨e ∘ x, hx.map e⟩ a k := by
  obtain ⟨Q, hQ, h⟩ := (M.tor j).integral k
  refine (IsAlgClosed.splits (Q.map (aeval x).toRingHom)).mem_range_of_isRoot (hQ.map _).ne_zero ?_
  rw [Polynomial.map_map, aeval_comp_map, Polynomial.IsRoot, Polynomial.eval_map]
  exact h ⟨e ∘ x, hx.map e⟩ a

theorem same_tors (B : Basic' X) {x : Fin X.m → Qbar} (hx : X.IsPointOfBase x) {j : ℕ} {U : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {s w}
    (h : X.betti x e * intMat ℤ_[ℓ] U = s + ℓ ^ j • w) (a : HomologyBasisIndex g → ℤ) :
    Same (e ∘ X.torsion x (s.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => (a l : ℚ_[ℓ]) / ℓ ^ j))
      ((M.fr ⟨e ∘ x, hx.map e⟩).tors (ℓ ^ j) (U *ᵥ a)) := by
  refine (((B.same_torsion hx).2 (norm_le_of_congr s w j a)).map e).trans ?_
  rw [← h, ShtukaTheory.Abelian.coe_mul, ← mulVec_mulVec, show (intMat ℤ_[ℓ] U).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] U from rfl,
    intMat_mulVec_div]
  refine (B.betti_torsion e _ j hx).trans ?_
  rw [Frame.tors, M.period, Nat.cast_pow]
  exact M.theta ⟨e ∘ x, hx.map e⟩ _

theorem same_gal {x : Fin X.m → Qbar} (hx : X.IsPointOfBase x) {j : ℕ} {a a' : HomologyBasisIndex g → ℤ} {y y' : Fin (M.tor j).κ → Qbar}
    {P P' : Fin (X.n + 1) → Qbar} (hy : e ∘ y = (M.tor j).w ⟨e ∘ x, hx.map e⟩ a)
    (hy' : e ∘ y' = (M.tor j).w ⟨e ∘ x, hx.map e⟩ a')
    (hP : Same (e ∘ P) ((M.fr ⟨e ∘ x, hx.map e⟩).tors (ℓ ^ j) a))
    (hP' : Same (e ∘ P') ((M.fr ⟨e ∘ x, hx.map e⟩).tors (ℓ ^ j) a'))
    (τ : Qbar →+* Qbar) (h : τ ∘ x = x) (h' : τ ∘ y = y') : Same (τ ∘ P) P' := by
  obtain ⟨r, p, hp⟩ := (M.tor j).toPoint
  obtain ⟨h₁, k, i, h₂⟩ := hp ⟨e ∘ x, hx.map e⟩ a
  have h₃ := (hp ⟨e ∘ x, hx.map e⟩ a').1 k
  have h₁ := h₁ k
  simp only [← hy, ← hy', ← Sum.comp_elim, Family.aeval_comp] at h₁ h₂ h₃
  have s₁ : Same (fun i => aeval (Sum.elim x y) (p k i)) P :=
    .of_map e (Same.trans ⟨Function.ne_iff.2 ⟨i, h₂⟩, h₁⟩ hP.symm)
  have s₂ := s₁.map τ
  have q : (τ ∘ fun i => aeval (Sum.elim x y) (p k i)) = fun i => aeval (Sum.elim x y') (p k i) := by
    ext i
    rw [Function.comp_apply, ← Family.aeval_comp, Sum.comp_elim, h, h']
  rw [q] at s₂
  exact s₂.symm.trans (.of_map e (Same.trans ⟨((Same.refl s₂.1).map e).1, h₃⟩ hP'.symm))

def ideal {m k : ℕ} {ι : Type} (ε : Fin k → ι) (V : Set (Fin m ⊕ ι → ℂ)) : Ideal (MvPolynomial (Fin m ⊕ Fin k) Qbar) :=
  (vanishingIdeal ℂ V).comap (eval₂Hom (C.comp e) (MvPolynomial.X ∘ Sum.map id ε))

theorem mem_ideal {m k : ℕ} {ι : Type} {ε : Fin k → ι} {V : Set (Fin m ⊕ ι → ℂ)} {F} :
    F ∈ ideal e ε V ↔ ∀ p ∈ V, eval₂Hom e (p ∘ Sum.map id ε) F = 0 := by
  rw [ideal, Ideal.mem_comap, mem_vanishingIdeal_iff]
  refine forall₂_congr fun p _ => ?_
  have : (aeval p : MvPolynomial _ ℂ →ₐ[ℂ] ℂ).toRingHom.comp (eval₂Hom (C.comp e) (MvPolynomial.X ∘ Sum.map id ε)) =
      eval₂Hom e (p ∘ Sum.map id ε) := ringHom_ext (by simp) (by simp)
  rw [← this]
  rfl

theorem eval_inl {m k : ℕ} {ι : Type} (ε : Fin k → ι) (z : Fin m → ℂ) (w : ι → ℂ) (G : MvPolynomial (Fin m) Qbar) :
    eval₂Hom e (Sum.elim z w ∘ Sum.map id ε) ((rename Sum.inl : MvPolynomial (Fin m) Qbar →ₐ[Qbar] _).toRingHom G) =
      eval₂ e z G :=
  eval₂_rename e Sum.inl (Sum.elim z w ∘ Sum.map id ε) G

theorem integral {j k : ℕ} {ι : Type} (v : ι → HomologyBasisIndex g → ℤ) (ε : Fin k → ι × Fin (M.tor j).κ) :
    ((Ideal.Quotient.mk (ideal e ε (M.level j v))).comp
      (rename Sum.inl : MvPolynomial (Fin X.m) Qbar →ₐ[Qbar] _).toRingHom).IsIntegral := by
  intro F
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective F
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [← rename_C Sum.inl]
    exact RingHom.isIntegralElem_map _
  | add p q hp hq =>
    rw [map_add]
    exact hp.add _ hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul _ ?_
    rcases i with i | i
    · rw [← rename_X Sum.inl]
      exact RingHom.isIntegralElem_map _
    obtain ⟨Q, hQ, h⟩ := (M.tor j).integral (ε i).2
    refine ⟨Q.map (MvPolynomial.map (algebraMap ℚ Qbar)), hQ.map _, ?_⟩
    rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem, mem_ideal]
    rintro _ ⟨z, m, T, -, rfl⟩
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert h z (T *ᵥ v (ε i).1) using 2
    · exact ringHom_ext' (Subsingleton.elim _ _) (by simp)
    · simp

end LevelCoverClosure
open LevelCoverClosure

theorem level : AppellHumbertInputs → StRealise → SymplecticStrongApproximation → StRadical → StPrime → StLevel := by
  rintro ⟨-, -, -, -, hSy, -⟩ hRe hSp hRa hPr ℓ _ X g d hg M hne B ⟨c, -, hc⟩ j
  have e : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
  have hd : 0 < d := lt_of_lt_of_le two_pos M.two
  obtain ⟨c', hc'⟩ := exists_inverse (c e) j
  let v : HomologyBasisIndex g → HomologyBasisIndex g → ℤ := fun i => dg g c' *ᵥ Pi.single i 1
  have ε := (Fintype.equivFin (HomologyBasisIndex g × Fin (M.tor j).κ)).symm
  have basis (z : Pts (X g)) : ∃ ψ T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, IsUnit T ∧ Tᵀ * ψ * T = J (Fin g) ℤ ∧
      ∀ a b, (inner ℂ ((M.fr z).Ω a) ((M.fr z).Ω b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b := by
    obtain ⟨ψ, h, hψ⟩ := (M.fr z).principal
    obtain ⟨T, u, hT⟩ := hSy g ψ (alternating hψ) (h ▸ isUnit_one)
    exact ⟨ψ, T, (isUnit_iff_isUnit_det _).2 u, hT, hψ⟩
  have point (x : Fin (X g).m → Qbar) (s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : ∃ y : HomologyBasisIndex g → Fin (M.tor j).κ → Qbar,
      ∀ hx : (X g).IsPointOfBase x, s ∈ symplecticGroup (Fin g) ℤ_[ℓ] → ∃ m T w, (M.fr ⟨e ∘ x, hx.map e⟩).Realises m T ∧
        (X g).betti x e * intMat ℤ_[ℓ] (T * dg g c') = s + ℓ ^ j • w ∧
        ∀ i, e ∘ y i = (M.tor j).w ⟨e ∘ x, hx.map e⟩ (T *ᵥ v i) := by
    by_cases hx : (X g).IsPointOfBase x
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    by_cases hs : s ∈ symplecticGroup (Fin g) ℤ_[ℓ]
    swap
    · exact ⟨0, fun _ h => absurd h hs⟩
    obtain ⟨ψ, T, u, hT, hψ⟩ := basis ⟨e ∘ x, hx.map e⟩
    have k := hc e hg hx (ψ := ψ) (by simpa only [M.period] using hψ)
    obtain ⟨σ, hσ, w, hw⟩ := exists_symplectic_mul_congr hSp hg hc' (γ := (X g).betti x e * intMat ℤ_[ℓ] T)
      ((B.isUnit_betti hx e).mul (u.map (Int.castRingHom ℤ_[ℓ]).mapMatrix)) (by
        conv_rhs => rw [← intMat_form ℤ_[ℓ] hT, ← Matrix.smul_mul, ← Matrix.mul_smul, ← k]
        simp only [transpose_mul, Matrix.mul_assoc]) hs
    obtain ⟨m, -, hm, -⟩ := hRe g _ d (M.fr ⟨e ∘ x, hx.map e⟩) (T * σ) hd
      (u.mul ((isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det hσ))) <| std_chg hψ <| by
        rw [← SymplecticGroup.mem_iff'.1 hσ, ← hT]
        simp only [transpose_mul, Matrix.mul_assoc]
    choose y hy using fun i k => algebraic M e hx j ((T * σ) *ᵥ v i) k
    refine ⟨y, fun _ _ => ⟨m, T * σ, w, hm, ?_, fun i => funext (hy i)⟩⟩
    rw [← hw, Matrix.mul_assoc, Matrix.mul_assoc, ← intMat_mul]
  choose y hy using point
  have := hPr ℓ g d (X g) M hne j (HomologyBasisIndex g) v
  refine ⟨_, ideal e ε (M.level j v), fun x s k => y x s (ε k).1 (ε k).2, Ideal.comap_isPrime _ _, ?_,
    integral M e v ε, fun x hx s hs => ⟨fun F hF => ?_, fun τ hτ h => ?_⟩⟩
  · ext G
    rw [Ideal.mem_comap, mem_ideal, hRa _ _ e G M.radical]
    refine ⟨fun h z hz => ?_, ?_⟩
    · obtain ⟨ψ, T, u, hT, hψ⟩ := basis ⟨z, hz⟩
      obtain ⟨m, -, hm, -⟩ := hRe g _ d (M.fr ⟨z, hz⟩) T hd u (std_chg hψ hT)
      have := h _ ⟨⟨z, hz⟩, m, T, hm, rfl⟩
      rwa [eval_inl] at this
    · rintro h _ ⟨z, m, T, -, rfl⟩
      rw [eval_inl]
      exact h z.1 z.2
  · obtain ⟨m, T, w, hm, -, h⟩ := hy x s hx hs
    have := (mem_ideal e).1 hF _ ⟨⟨e ∘ x, hx.map e⟩, m, T, hm, rfl⟩
    rw [← map_eq_zero e, map_aeval]
    convert this using 3
    ext (i | i)
    · rfl
    · exact congrFun (h (ε i).1) (ε i).2
  · obtain ⟨-, T, w, -, hw, hT⟩ := hy x 1 hx (one_mem _)
    obtain ⟨-, T', w', -, hw', hT'⟩ := hy x s hx hs
    refine congr_of_norm_le fun i => (B.same_torsion hx).1 ?_
    have s₁ := same_tors M e B hx hw (Pi.single i 1)
    have s₂ := same_tors M e B hx hw' (Pi.single i 1)
    rw [← mulVec_mulVec] at s₁ s₂
    rw [ShtukaTheory.Abelian.coe_one, one_mulVec] at s₁
    have s₃ := B.gal_torsion τ (fun l => (Pi.single (M := fun _ => ℤ) i 1 l : ℤ) / ℓ ^ j) hx
    rw [hτ] at s₃
    refine s₃.symm.trans (same_gal M e hx (hT i) (hT' i) s₁ s₂ (τ : Qbar →+* Qbar) hτ (funext fun k => ?_))
    simpa using congrFun h (ε.symm (i, k))

end AbelianMotives.ClassicalResults₂.SiegelFamily
