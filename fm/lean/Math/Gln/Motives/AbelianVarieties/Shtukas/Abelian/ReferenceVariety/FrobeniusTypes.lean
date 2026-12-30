import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.FrobeniusTypes.EigenvaluePairs
import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Polynomial Module

variable (ℓ : ℕ) [Fact ℓ.Prime]

namespace Types

def toPadic : Qbar →+* PadicAlgCl ℓ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] PadicAlgCl ℓ)

theorem padic_injective : Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ]]
  exact (algebraMap ℚ_[ℓ] _).injective.comp (IsFractionRing.injective _ _)

theorem exists_radical {P : ℤ[X]} (h : P.Monic) :
    ∃ (Q : ℤ[X]) (n : ℕ), Q.Monic ∧ (Q.map (Int.castRingHom ℚ)).Separable ∧ Q ∣ P ∧ P ∣ Q ^ n := by
  obtain ⟨r, n, s, a, b⟩ := exists_squarefree_dvd_pow_of_ne_zero (h.map (algebraMap ℤ ℚ)).ne_zero
  have m := monic_normalize s.ne_zero
  have k := normalize_associated r
  obtain ⟨Q, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ h (k.dvd.trans a)
  rw [m, map_one, mul_one] at e
  rw [← e] at m k
  have i : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  replace m := monic_of_injective i m
  refine ⟨Q, n, m, PerfectField.separable_iff_squarefree.2 (s.squarefree_of_dvd k.dvd),
    (map_dvd_map _ i m).1 (k.dvd.trans a), (map_dvd_map _ i h).1 ?_⟩
  rw [Polynomial.map_pow]
  exact b.trans (pow_dvd_pow_of_dvd k.symm.dvd n)

theorem count_small {P : ℤ[X]} {v : AlgebraicPrime} {g : ℕ} (hq : v.p.Prime) (m : P.Monic) (card : (P.aroots Qbar).card = 2 * g)
    (weil : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = v.p) (slopes : Slopes v.p 1 P) :
    (P.aroots Qbar).countP (v.abs · < 1) = g := by
  have prod : (P.aroots Qbar).prod = P.coeff 0 := by
    have := (IsAlgClosed.splits (P.map (algebraMap ℤ Qbar))).coeff_zero_eq_prod_roots_of_monic (m.map _)
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← aroots_def, card] at this
    simpa using this.symm
  have (S : Multiset Qbar) (h : ∀ a ∈ S, aeval a P = 0) :
      ‖toC S.prod‖ ^ 2 = v.p ^ S.card ∧ v.abs S.prod = (v.p : ℝ)⁻¹ ^ S.countP (v.abs · < 1) := by
    have lt : (v.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      rw [Multiset.forall_mem_cons] at h
      simp only [Multiset.prod_cons, map_mul, norm_mul, mul_pow, ih h.2, weil _ (aeval_toC_eq_zero h.1), Multiset.countP_cons]
      rcases slopes v rfl a h.1 with e | e <;> simp [e, lt, pow_succ']
  obtain ⟨a, b⟩ := this _ fun a => (mem_roots m).1
  rw [prod] at a b
  rw [card, pow_mul', map_intCast, Complex.norm_intCast, sq_abs] at a
  have a : P.coeff 0 ^ 2 = (v.p ^ g) ^ 2 := by exact_mod_cast a
  have : v.abs (P.coeff 0) = (v.p : ℝ)⁻¹ ^ g := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 a with e | e <;> simp [e, AlgebraicPrime.abs_p hq]
  exact pow_right_injective₀ (by simpa using hq.pos) (by simpa using hq.ne_one) (b.symm.trans this)

theorem countP_product {ι : Type} (S T : Multiset ι) (p r : ι → Prop) [DecidablePred p] [DecidablePred r] :
    ((S ×ˢ T).countP fun z => p z.1 ∧ r z.2) = S.countP p * T.countP r := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.cons_product, Multiset.countP_add, ih, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    by_cases h : p a <;> simp [h, add_mul, add_comm]

variable {ℓ} {n : Type} [Fintype n] [DecidableEq n] {F F' : Matrix n n ℤ_[ℓ]} {P : ℤ[X]}

theorem trace_pow (h : F.charpoly = P.map (Int.castRingHom _)) (i : ℕ) :
    algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (F ^ i).trace = toPadic ℓ ((P.aroots Qbar).map (· ^ i)).sum := by
  have := Weights.Rep.eigs_pow (F.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).toLin' i
  simp only [Weights.Rep.eigs, ← Matrix.toLin'_pow, Matrix.charpoly_toLin'] at this
  rw [AddMonoidHom.map_trace, Matrix.map_pow, Matrix.trace_eq_sum_roots_charpoly, this, Matrix.charpoly_map, h,
    Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _), aroots_eq (toPadic ℓ)]
  simp [map_multiset_sum]

theorem mul_eq_natCast_comm {q : ℕ} (hq : q ≠ 0) (h : F * F' = q) : F' * F = q := by
  have det : F.det ≠ 0 := left_ne_zero_of_mul (b := F'.det) <| by
    simp [← Matrix.det_mul, h, ← Matrix.diagonal_natCast, hq]
  refine (Matrix.isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero det).left).left ?_
  simp only [← mul_assoc, h, Nat.cast_comm]

end Types
open ShtukaTheory.Abelian.Reference.Types

theorem exists_type (k : ℕ) : ∃ C : ℕ, ∀ (O : Type) [Ring O] [Algebra ℤ_[ℓ] O] [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (tr : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]), (∀ x y, tr (x * y) = tr (y * x)) →
    (∀ x, (∀ y, tr (x * y) = 0) → x = 0) → ∀ (q : ℕ) (P : ℤ[X]) (F F' : O), q.Prime → Abelian.Ordinary q P →
    P.natDegree ≤ k → F * F' = q → F' * F = q → aeval F P = 0 →
    (∀ m n : ℕ, Speed.IsRat (Speed.biTrace ℤ_[ℓ] (F ^ m) (F ^ n))) → ∃ t, Speed.Ordinary ℤ_[ℓ] C q F F' t := by
  refine ⟨3 * k, fun O _ _ _ _ tr comm nd q P F F' hq hP deg mul mul' root rat => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v : AlgebraicPrime, v.p = q := ⟨_, AlgebraicPrime.base_p (.inr hq)⟩
  replace comm := biTrace_comm tr comm nd
  let t (M : Multiset (Qbar × Qbar)) := M.countP fun z => v.abs z.1 < 1 ∧ ¬ v.abs z.2 < 1
  have le (M) : t M + t (M.map Prod.swap) ≤ M.card := by
    induction M using Multiset.induction_on with
    | empty => simp [t]
    | cons z M ih =>
      simp only [t, Multiset.map_cons, Multiset.countP_cons, Multiset.card_cons, Prod.fst_swap, Prod.snd_swap] at ih ⊢
      split_ifs <;> first | omega | tauto
  obtain ⟨M, h, le⟩ : ∃ M, Pairs ℤ_[ℓ] (toPadic ℓ) P F M ∧ 2 * t M ≤ finrank ℤ_[ℓ] O := by
    obtain ⟨M, h⟩ := Pairs.exists (R := ℤ_[ℓ]) hP root (toPadic ℓ)
    have := (le M).trans h.card.ge
    rcases le_total (t M) (t (M.map Prod.swap)) with l | l
    exacts [⟨M, h, by omega⟩, ⟨_, h.swap comm, by omega⟩]
  exact ⟨_, h.ordinary (padic_injective ℓ) hq hP deg mul mul' root rat comm rfl le⟩

theorem type_matrix (g : ℕ) : ∃ C : ℕ, ∀ (q : ℕ) (P : ℤ[X]) (F F' : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]), q.Prime → F * F' = q →
    Module.End.IsSemisimple (Matrix.toLin' (F.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) → F.charpoly = P.map (Int.castRingHom _) →
    (∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = q) → Slopes q 1 P → Speed.Ordinary ℤ_[ℓ] C q F F' (g ^ 2) := by
  refine ⟨3 * (2 * g), fun q P F F' hq mul ss char weil slopes => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v : AlgebraicPrime, v.p = q := ⟨_, AlgebraicPrime.base_p (.inr hq)⟩
  have m : P.Monic := monic_of_injective (f := Int.castRingHom ℤ_[ℓ]) Int.cast_injective (char ▸ F.charpoly_monic)
  have deg : P.natDegree = 2 * g := by
    rw [← m.natDegree_map (Int.castRingHom ℤ_[ℓ]), ← char]; simp [two_mul]
  have card : (P.aroots Qbar).card = 2 * g := by rw [IsAlgClosed.card_roots_eq_natDegree, m.natDegree_map, deg]
  obtain ⟨Q, n, mQ, sep, QP, PQ⟩ := exists_radical m
  have hQ : Abelian.Ordinary v.p Q := by
    refine ⟨mQ, sep, fun z h => weil z (aeval_eq_zero_of_dvd_aeval_eq_zero QP h), fun a hv h => ?_⟩
    obtain ⟨w, e, rfl⟩ := hv.exists_algebraicPrime
    simpa using slopes w e a (aeval_eq_zero_of_dvd_aeval_eq_zero QP h)
  have root : aeval F Q = 0 := by
    have nil : IsNilpotent (aeval F Q) := by
      obtain ⟨c, e⟩ := PQ
      have := F.aeval_self_charpoly
      rw [char, ← algebraMap_int_eq, aeval_map_algebraMap] at this
      exact ⟨n, by rw [← map_pow, e, map_mul, this, zero_mul]⟩
    let j : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] →+* End ℚ_[ℓ] (HomologyBasisIndex g → ℚ_[ℓ]) :=
      Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp PadicInt.Coe.ringHom.mapMatrix
    have inj : Function.Injective j := Matrix.toLinAlgEquiv'.injective.comp (Matrix.map_injective Subtype.val_injective)
    refine (map_eq_zero_iff j inj).1 (End.eq_zero_of_isNilpotent_isSemisimple (nil.map j) ?_)
    rw [← aeval_hom, ← aeval_map_algebraMap ℚ_[ℓ]]
    exact ss.aeval _
  have h : Pairs ℤ_[ℓ] (toPadic ℓ) Q F (P.aroots Qbar ×ˢ P.aroots Qbar) := by
    have r {a} (h : a ∈ P.aroots Qbar) : aeval a Q = 0 :=
      eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow]; exact aeval_eq_zero_of_dvd_aeval_eq_zero PQ ((Types.mem_roots m).1 h))
    refine ⟨fun z h => (Multiset.mem_product.1 h).imp r r, fun i j => ?_⟩
    rw [biTrace_matrix, map_mul, trace_pow char, trace_pow char, ← map_mul]
    simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def,
      Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  refine h.ordinary (padic_injective ℓ) hq hQ (deg ▸ natDegree_le_of_dvd QP m.ne_zero) mul
    (mul_eq_natCast_comm hq.ne_zero mul) root (fun i j => ?_) (by simp [biTrace_matrix, mul_comm]) ?_ ?_
  · choose s hs using power_sum m
    have (i : ℕ) : (F ^ i).trace = s i := padic_injective ℓ (by rw [trace_pow char, hs, map_intCast, map_intCast])
    exact ⟨1, s i * s j, by simp [biTrace_matrix, this]⟩
  · have a := count_small hq m card weil slopes
    have b := (P.aroots Qbar).card_eq_countP_add_countP (v.abs · < 1)
    rw [countP_product _ _ (v.abs · < 1) (¬ v.abs · < 1), sq]
    congr 1
    omega
  · simp [finrank_matrix]
    nlinarith

end ShtukaTheory.Abelian.Reference
