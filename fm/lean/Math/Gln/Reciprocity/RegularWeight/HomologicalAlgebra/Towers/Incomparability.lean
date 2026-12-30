import Mathlib.RingTheory.Ideal.GoingUp
import Gln.ForMathlib.Compatibility.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SupportPrimesIncomparable

section
variable {A T : Type} [CommRing A] [CommRing T] [Algebra A T] (M : Type) [AddCommGroup M] [Module T M]
  [Module A M] [IsScalarTower A T M] [Module.Finite A M]

theorem incomp (P Q : Ideal T) [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P < Q)
    (hker : ∀ t : T, (∀ v : M, t • v = 0) → t ∈ P) :
    P.comap (algebraMap A T) < Q.comap (algebraMap A T) := by
  let g : T →ₐ[A] Module.End A M := Algebra.lsmul A A M
  let J : Ideal T := RingHom.ker g
  have hJP : J ≤ P := by
    intro t ht
    apply hker t
    intro v
    have h0 : g t = 0 := ht
    have := LinearMap.congr_fun h0 v
    simpa [g] using this
  have hJQ : J ≤ Q := hJP.trans hPQ.le
  obtain ⟨t, htQ, htP⟩ := Set.exists_of_ssubset hPQ
  have hint : IsIntegral A (Ideal.Quotient.mk J t) := by
    rw [← isIntegral_algHom_iff (Ideal.kerLiftAlg g) (Ideal.kerLiftAlg_injective g)]
    have e : Ideal.kerLiftAlg g (Ideal.Quotient.mk J t) = g t := Ideal.kerLiftAlg_mk g t
    rw [e]
    obtain ⟨f, hf, hf0⟩ := LinearMap.exists_monic_and_aeval_eq_zero A (g t)
    exact ⟨f, hf, by rw [← Polynomial.aeval_def]; exact hf0⟩
  have hPm : (P.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hJP)
  have hle : P.map (Ideal.Quotient.mk J) ≤ Q.map (Ideal.Quotient.mk J) := Ideal.map_mono hPQ.le
  have hmem : Ideal.Quotient.mk J t ∈ ((Q.map (Ideal.Quotient.mk J) : Ideal (T ⧸ J)) : Set (T ⧸ J)) \
      (P.map (Ideal.Quotient.mk J) : Set (T ⧸ J)) := by
    refine ⟨Ideal.mem_map_of_mem _ htQ, fun h => htP ?_⟩
    have h2 : t ∈ (P.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := h
    rwa [Ideal.comap_map_mk hJP] at h2
  have key := CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) hle hmem hint
  have hc : ∀ X : Ideal T, J ≤ X → (X.map (Ideal.Quotient.mk J)).comap (algebraMap A (T ⧸ J)) =
      X.comap (algebraMap A T) := by
    intro X hX
    rw [IsScalarTower.algebraMap_eq A T (T ⧸ J), ← Ideal.comap_comap, Ideal.Quotient.algebraMap_eq, Ideal.comap_map_mk hX]
  rwa [hc P hJP, hc Q hJQ] at key

end

end SupportPrimesIncomparable
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformizerSaturationFinite

variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup L] [Module O L]

theorem nz_form {ϖ : O} (hϖ : Irreducible ϖ) {c : O} (hc : c ≠ 0) : ∃ (n : ℕ) (w : Oˣ), c = w * ϖ ^ n := by
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc hϖ
  obtain ⟨w, hw⟩ := hn.symm
  exact ⟨n, w, by rw [← hw, mul_comm]⟩

theorem pow_cancel {ϖ : O} (ht : ∀ x : L, ϖ • x = 0 → x = 0) (k : ℕ) (x : L) (h : ϖ ^ k • x = 0) : x = 0 := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih => exact ih x (ht _ (by rw [← mul_smul, ← pow_succ']; exact h))

theorem smul_cancel {ϖ : O} (hϖ : Irreducible ϖ) (ht : ∀ x : L, ϖ • x = 0 → x = 0) {c : O} (hc : c ≠ 0) {x : L}
    (h : c • x = 0) : x = 0 := by
  obtain ⟨n, w, rfl⟩ := nz_form hϖ hc
  apply pow_cancel ht n
  rw [mul_smul] at h
  have h2 : ((↑w⁻¹ : O) * ↑w) • ϖ ^ n • x = 0 := by rw [mul_smul, h, smul_zero]
  rwa [Units.inv_mul, one_smul] at h2

theorem noZero {ϖ : O} (hϖ : Irreducible ϖ) (ht : ∀ x : L, ϖ • x = 0 → x = 0) : NoZeroSMulDivisors O L :=
  ⟨fun {c x} h => by
    by_cases hc : c = 0
    · exact Or.inl hc
    · exact Or.inr (smul_cancel hϖ ht hc h)⟩

def PowSaturation₂ (ϖ : O) (S : Submodule O L) : Submodule O L where
  carrier := {x | ∃ k : ℕ, ϖ ^ k • x ∈ S}
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [smul_add, pow_add]
    exact S.add_mem (by rw [mul_comm, mul_smul]; exact S.smul_mem _ hk) (by rw [mul_smul]; exact S.smul_mem _ hl)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨k, hk⟩
    exact ⟨k, by rw [smul_comm]; exact S.smul_mem _ hk⟩

theorem mem_sat {ϖ : O} {S : Submodule O L} {x : L} : x ∈ PowSaturation₂ ϖ S ↔ ∃ k : ℕ, ϖ ^ k • x ∈ S := Iff.rfl

theorem le_sat (ϖ : O) (S : Submodule O L) : S ≤ PowSaturation₂ ϖ S := fun x hx => ⟨0, by simpa using hx⟩

theorem sat_sat {ϖ : O} {S : Submodule O L} (k : ℕ) (x : L) (h : ϖ ^ k • x ∈ PowSaturation₂ ϖ S) : x ∈ PowSaturation₂ ϖ S := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j + k, by rw [pow_add, mul_smul]; exact hj⟩

theorem sat_finite {ϖ : O} (ht : ∀ x : L, ϖ • x = 0 → x = 0) (S : Submodule O L) (hS : S.FG) (c : ℕ)
    (hc : ∀ x ∈ PowSaturation₂ ϖ S, ϖ ^ c • x ∈ S) : Module.Finite O (PowSaturation₂ ϖ S) := by
  haveI : IsNoetherian O S := isNoetherian_of_fg_of_noetherian S hS
  let φ : PowSaturation₂ ϖ S →ₗ[O] S := LinearMap.codRestrict S ((ϖ ^ c) • (PowSaturation₂ ϖ S).subtype) (fun x => hc x.1 x.2)
  refine Module.Finite.of_injective φ (fun x y h => ?_)
  have h1 : ϖ ^ c • (x : L) = ϖ ^ c • (y : L) := congrArg Subtype.val h
  apply Subtype.ext
  have h2 : ϖ ^ c • ((x : L) - y) = 0 := by rw [smul_sub, h1, sub_self]
  exact sub_eq_zero.mp (pow_cancel ht c _ h2)

end UniformizerSaturationFinite
end Classicality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace AdicSeparatedQuotient
open UniformizerSaturationFinite IsLocalRing

variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup L] [Module O L]

theorem mem_pow {ϖ : O} (hϖ : Irreducible ϖ) (E : ℕ) (x : O) :
    x ∈ (maximalIdeal O ^ E • ⊤ : Submodule O O) ↔ ϖ ^ E ∣ x := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem sep_quot [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ) (ht : ∀ x : L, ϖ • x = 0 → x = 0)
    (hsep : ∀ x : L, (∀ k : ℕ, ∃ x', x = ϖ ^ k • x') → x = 0) (Λ : Submodule O L) [Module.Finite O Λ]
    (hsat : ∀ (k : ℕ) (x : L), ϖ ^ k • x ∈ Λ → x ∈ Λ) (v : L) (hv : ∀ E : ℕ, ∃ z : L, v - ϖ ^ E • z ∈ Λ) :
    v ∈ Λ := by
  haveI := noZero hϖ ht
  haveI : Module.Free O Λ := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis O Λ
  choose z hz using hv
  obtain ⟨l, hl⟩ : ∃ l : ℕ → Λ, ∀ E, (l E : L) = v - ϖ ^ E • z E := ⟨fun E => ⟨_, hz E⟩, fun E => rfl⟩
  have hdiff : ∀ E E', E ≤ E' → ∃ y : Λ, l E - l E' = ϖ ^ E • y := by
    intro E E' hE
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hE
    have e1 : ((l E : L) - l (E + d)) = ϖ ^ E • (ϖ ^ d • z (E + d) - z E) := by
      rw [hl, hl]; module
    have hy : ϖ ^ E • (ϖ ^ d • z (E + d) - z E) ∈ Λ := by
      rw [← e1]; exact Λ.sub_mem (l E).2 (l (E + d)).2
    refine ⟨⟨_, hsat E _ hy⟩, ?_⟩
    apply Subtype.ext
    rw [Submodule.coe_sub, e1, Submodule.coe_smul]
  have hcauchy : ∀ i, ∃ c : O, ∀ E, ϖ ^ E ∣ b.repr (l E) i - c := by
    intro i
    obtain ⟨c, hc⟩ := IsPrecomplete.prec (I := maximalIdeal O) (M := O) inferInstance
      (f := fun E => b.repr (l E) i) (fun {m n} hmn => by
        rw [SModEq.sub_mem, mem_pow hϖ]
        obtain ⟨y, hy⟩ := hdiff m n hmn
        have e2 : b.repr (l m) i - b.repr (l n) i = ϖ ^ m * b.repr y i := by
          rw [← Finsupp.sub_apply, ← map_sub, hy, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [e2]; exact dvd_mul_right _ _)
    exact ⟨c, fun E => (mem_pow hϖ E _).mp (SModEq.sub_mem.mp (hc E))⟩
  choose c hc using hcauchy
  obtain ⟨l0, hl0⟩ : ∃ l0 : Λ, l0 = ∑ i, c i • b i := ⟨_, rfl⟩
  have key : v - (l0 : L) = 0 := by
    apply hsep
    intro E
    choose d hd using fun i => hc i E
    refine ⟨z E + ((∑ i, d i • b i : Λ) : L), ?_⟩
    have h1 : l E - l0 = ϖ ^ E • ∑ i, d i • b i := by
      conv_lhs => rw [← b.sum_repr (l E)]
      rw [hl0, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul, hd i, mul_smul]
    have h1' : (l E : L) - l0 = ϖ ^ E • ((∑ i, d i • b i : Λ) : L) := by
      rw [← Submodule.coe_sub, h1, Submodule.coe_smul]
    rw [hl] at h1'
    rw [smul_add, ← h1']
    abel
  rw [sub_eq_zero.mp key]
  exact l0.2

end AdicSeparatedQuotient
end Classicality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SaturationBound₂
open UniformizerSaturationFinite AdicSeparatedQuotient IsLocalRing

variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup L] [Module O L]

theorem bound [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ) (ht : ∀ x : L, ϖ • x = 0 → x = 0)
    (hsep : ∀ x : L, (∀ k : ℕ, ∃ x', x = ϖ ^ k • x') → x = 0) (s : Finset L) :
    ∃ c : ℕ, ∀ x ∈ PowSaturation₂ ϖ (Submodule.span O (s : Set L)), ϖ ^ c • x ∈ Submodule.span O (s : Set L) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hx
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, pow_zero, one_smul] at hk ⊢
    exact pow_cancel ht k x hk
  | @insert v s hvs ih =>
    obtain ⟨c', hc'⟩ := ih
    set S' := Submodule.span O (s : Set L) with hS'
    haveI hfin : Module.Finite O (PowSaturation₂ ϖ S') := sat_finite ht S' (Submodule.fg_span s.finite_toSet) c' hc'
    rw [Finset.coe_insert]
    by_cases hv : ∀ E : ℕ, ∃ z : L, v - ϖ ^ E • z ∈ PowSaturation₂ ϖ S'
    · have hvΛ := sep_quot hϖ ht hsep (PowSaturation₂ ϖ S') (fun k x h => sat_sat k x h) v hv
      refine ⟨c', fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := hx
      obtain ⟨o, s', hs', he⟩ := Submodule.mem_span_insert.mp hk
      have hx : x ∈ PowSaturation₂ ϖ S' := sat_sat k x (by
        rw [he]; exact (PowSaturation₂ ϖ S').add_mem ((PowSaturation₂ ϖ S').smul_mem o hvΛ) (le_sat ϖ S' hs'))
      exact Submodule.span_mono (Set.subset_insert _ _) (hc' x hx)
    · push_neg at hv
      obtain ⟨E, hE⟩ := hv
      refine ⟨E + c', fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := hx
      obtain ⟨o, s', hs', he⟩ := Submodule.mem_span_insert.mp hk
      have hx : ∃ o' : O, ϖ ^ E • x - o' • v ∈ PowSaturation₂ ϖ S' := by
        by_cases ho : o = 0
        · refine ⟨0, ?_⟩
          rw [zero_smul, sub_zero]
          apply (PowSaturation₂ ϖ S').smul_mem
          exact ⟨k, by rw [he, ho, zero_smul, zero_add]; exact hs'⟩
        obtain ⟨j, w, rfl⟩ := nz_form hϖ ho
        rcases le_or_gt k j with hkj | hjk
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
          have hm : x - ((w : O) * ϖ ^ d) • v ∈ PowSaturation₂ ϖ S' := ⟨k, by
            have e1 : ϖ ^ k • (x - ((w : O) * ϖ ^ d) • v) = ϖ ^ k • x - ((w : O) * ϖ ^ (k + d)) • v := by module
            rw [e1, he, add_sub_cancel_left]; exact hs'⟩
          refine ⟨ϖ ^ E * ((w : O) * ϖ ^ d), ?_⟩
          have e2 : ϖ ^ E • x - (ϖ ^ E * ((w : O) * ϖ ^ d)) • v = ϖ ^ E • (x - ((w : O) * ϖ ^ d) • v) := by module
          rw [e2]; exact (PowSaturation₂ ϖ S').smul_mem _ hm
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
          have hy : ϖ ^ (d + 1) • x - (w : O) • v ∈ PowSaturation₂ ϖ S' := ⟨j, by
            have e1 : ϖ ^ j • (ϖ ^ (d + 1) • x - (w : O) • v) = ϖ ^ (j + d + 1) • x - ((w : O) * ϖ ^ j) • v := by
              module
            rw [e1, he, add_sub_cancel_left]; exact hs'⟩
          have hdE : d + 1 < E := by
            by_contra hc
            push_neg at hc
            obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_le hc
            rw [he'] at hy
            apply hE ((↑w⁻¹ : O) • ϖ ^ e • x)
            have hw : (↑w⁻¹ : O) * w = 1 := Units.inv_mul w
            have e3 : v - ϖ ^ E • ((↑w⁻¹ : O) • ϖ ^ e • x) = (-(↑w⁻¹ : O)) • (ϖ ^ (E + e) • x - (w : O) • v) := by
              conv_lhs => rw [show v = ((↑w⁻¹ : O) * w) • v by rw [hw, one_smul]]
              module
            rw [e3]; exact (PowSaturation₂ ϖ S').smul_mem _ hy
          obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hdE.le
          refine ⟨ϖ ^ e * (w : O), ?_⟩
          have e4 : ϖ ^ (d + 1 + e) • x - (ϖ ^ e * (w : O)) • v = ϖ ^ e • (ϖ ^ (d + 1) • x - (w : O) • v) := by module
          rw [e4]; exact (PowSaturation₂ ϖ S').smul_mem _ hy
      obtain ⟨o', hm⟩ := hx
      refine Submodule.mem_span_insert.mpr ⟨ϖ ^ c' * o', ϖ ^ c' • (ϖ ^ E • x - o' • v), hc' _ hm, by module⟩

theorem sat_fin [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ) (ht : ∀ x : L, ϖ • x = 0 → x = 0)
    (hsep : ∀ x : L, (∀ k : ℕ, ∃ x', x = ϖ ^ k • x') → x = 0) (s : Finset L) :
    Module.Finite O (PowSaturation₂ ϖ (Submodule.span O (s : Set L))) := by
  obtain ⟨c, hc⟩ := bound hϖ ht hsep s
  exact sat_finite ht _ (Submodule.fg_span s.finite_toSet) c hc

end SaturationBound₂
end Classicality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DeterminantRowDivisibility
open UniformizerSaturationFinite Module

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem det_rows {n s : ℕ} (f : Fin s ↪ Fin n) (d : O) (A B : Matrix (Fin n) (Fin n) O)
    (h : ∀ i j, i ∉ Set.range f → A i j = d * B i j) : d ^ (n - s) ∣ A.det := by
  classical
  let D : Matrix (Fin n) (Fin n) O := Matrix.diagonal fun i => if i ∈ Set.range f then 1 else d
  let B' : Matrix (Fin n) (Fin n) O := fun i j => if i ∈ Set.range f then A i j else B i j
  have hA : A = D * B' := by
    ext i j
    show A i j = ((Matrix.diagonal (fun i => if i ∈ Set.range f then (1 : O) else d) : Matrix (Fin n) (Fin n) O) * B') i j
    rw [Matrix.diagonal_mul]
    simp only [B']
    split_ifs with hi
    · rw [one_mul]
    · exact h i j hi
  have hD : D.det = d ^ (Finset.univ.filter fun i => i ∉ Set.range f).card := by
    simp only [D, Matrix.det_diagonal]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hc : n - s ≤ (Finset.univ.filter fun i => i ∉ Set.range f).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n => i ∈ Set.range f)
    have h2 : (Finset.univ.filter fun i : Fin n => i ∈ Set.range f).card ≤ s := by
      calc _ ≤ (Finset.univ.map f).card := Finset.card_le_card (fun i hi => by
              obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hi).2
              exact Finset.mem_map_of_mem f (Finset.mem_univ j))
        _ = s := by simp
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [hA, Matrix.det_mul, hD]
  exact Dvd.dvd.mul_right (pow_dvd_pow d hc) _

theorem det_dvd {P : Type} [AddCommGroup P] [Module O P] [Module.Free O P] [Module.Finite O P] {ϖ : O}
    (hϖ : Irreducible ϖ) (Λ : Submodule O P) (hsat : ∀ (k : ℕ) (x : P), ϖ ^ k • x ∈ Λ → x ∈ Λ) (a g : ℕ)
    (y : Fin g → P) (T : Λ →ₗ[O] Λ)
    (hT : ∀ x : Λ, ∃ (c : Fin g → O) (x' : P), (T x : P) = ∑ k, c k • y k + ϖ ^ a • x') :
    ϖ ^ (a * (finrank O Λ - g)) ∣ LinearMap.det T := by
  classical
  obtain ⟨n, S⟩ := Submodule.smithNormalForm (Module.Free.chooseBasis O P) Λ
  have hmem : ∀ i, S.bM (S.f i) ∈ Λ := by
    intro i
    have hne : S.a i ≠ 0 := by
      intro h0
      have h1 := S.snf i
      rw [h0, zero_smul] at h1
      exact S.bN.ne_zero i (Subtype.ext h1)
    obtain ⟨j, w, hw⟩ := nz_form hϖ hne
    apply hsat j
    have e1 : ϖ ^ j • S.bM (S.f i) = (↑w⁻¹ : O) • (S.bN i : P) := by
      rw [S.snf i, hw, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e1]; exact Λ.smul_mem _ (S.bN i).2
  let e0 : Fin n → Λ := fun i => ⟨S.bM (S.f i), hmem i⟩
  have hli : LinearIndependent O e0 := by
    apply LinearIndependent.of_comp Λ.subtype
    exact S.bM.linearIndependent.comp S.f S.f.injective
  have hsp : ⊤ ≤ Submodule.span O (Set.range e0) := by
    intro x _
    rw [← S.bN.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h3 : S.bN i = S.a i • e0 i := Subtype.ext (by rw [S.snf i]; rfl)
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let e : Basis (Fin n) O Λ := Basis.mk hli hsp
  have he : ∀ i, e i = e0 i := fun i => Basis.mk_apply hli hsp i
  have hrank : finrank O Λ = n := by rw [finrank_eq_card_basis e, Fintype.card_fin]
  let π : P →ₗ[O] Λ := ∑ i, (S.bM.coord (S.f i)).smulRight (e i)
  have hπ0 : π ∘ₗ Λ.subtype = LinearMap.id := by
    refine e.ext fun j => ?_
    simp only [π, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      Submodule.subtype_apply, he, e0, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
      S.f.injective.eq_iff, LinearMap.id_apply]
    simp
  have hπ : ∀ x : Λ, π x = x := fun x => LinearMap.congr_fun hπ0 x
  let z : Fin g → Λ := fun k => π (y k)
  obtain ⟨s, S2⟩ := Submodule.smithNormalForm e (Submodule.span O (Set.range z))
  have hs : s ≤ g := by
    have h4 := finrank_range_le_card (R := O) z
    rw [Set.finrank, finrank_eq_card_basis S2.bN, Fintype.card_fin, Fintype.card_fin] at h4
    exact h4
  choose c x' hcx using hT
  have hrow : ∀ i j, i ∉ Set.range S2.f → LinearMap.toMatrix S2.bM S2.bM T i j =
      ϖ ^ a * S2.bM.repr (π (x' (S2.bM j))) i := by
    intro i j hi
    rw [LinearMap.toMatrix_apply]
    have h5 : T (S2.bM j) = (∑ k, c (S2.bM j) k • z k) + ϖ ^ a • π (x' (S2.bM j)) := by
      rw [← hπ (T (S2.bM j)), hcx, map_add, map_sum, map_smul]
      simp only [map_smul, z]
    have h6 : (∑ k, c (S2.bM j) k • z k) ∈ Submodule.span O (Set.range z) :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have h7 := S2.repr_eq_zero_of_notMem_range ⟨_, h6⟩ hi
    rw [h5, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only at h7
    rw [h7, zero_add]
  have h8 := det_rows S2.f (ϖ ^ a) _ _ hrow
  rw [LinearMap.det_toMatrix, ← pow_mul] at h8
  rw [hrank]
  exact (pow_dvd_pow ϖ (Nat.mul_le_mul_left a (by omega))).trans h8

end DeterminantRowDivisibility
end Classicality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace EigenspaceDeterminantValuation
open UniformizerSaturationFinite Module

variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup L] [Module O L]

theorem det_val {M : Type} [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M]
    (T : M →ₗ[O] M) (μ : O) (N : ℕ) (h : (T - μ • LinearMap.id : Module.End O M) ^ N = 0) :
    LinearMap.det T = μ ^ finrank O M := by
  classical
  have hn : IsNilpotent (T - μ • LinearMap.id) := ⟨N, h⟩
  have hc := hn.charpoly_eq_X_pow_finrank
  rw [LinearMap.charpoly_def] at hc
  have e1 := Matrix.eval_charpoly (LinearMap.toMatrix (Module.Free.chooseBasis O M) (Module.Free.chooseBasis O M)
    (T - μ • LinearMap.id)) (-μ)
  rw [hc, Polynomial.eval_pow, Polynomial.eval_X] at e1
  have e2 : Matrix.scalar _ (-μ) - LinearMap.toMatrix (Module.Free.chooseBasis O M) (Module.Free.chooseBasis O M)
      (T - μ • LinearMap.id) = -LinearMap.toMatrix (Module.Free.chooseBasis O M) (Module.Free.chooseBasis O M) T := by
    rw [map_sub, map_smul, LinearMap.toMatrix_id, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, neg_smul]
    abel
  rw [e2, Matrix.det_neg, LinearMap.det_toMatrix, ← Module.finrank_eq_card_chooseBasisIndex, neg_pow] at e1
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) e1).symm

def subEig (t : L →ₗ[O] L) (μ : O) : Module.End O L := t - μ • LinearMap.id

theorem subEig_apply (t : L →ₗ[O] L) (μ : O) (x : L) : subEig t μ x = t x - μ • x := by
  simp [subEig]

section chain
variable (t : L →ₗ[O] L) (μ : O) (m : ℕ → L) (h0 : t (m 0) = μ • m 0)
  (hl : ∀ l, t (m (l + 1)) = μ • (m (l + 1) + m l))
include h0 hl

theorem kill (l : ℕ) : ((subEig t μ) ^ (l + 1)) (m l) = 0 := by
  induction l with
  | zero => rw [zero_add, pow_one, subEig_apply, h0, sub_self]
  | succ l ih =>
    rw [pow_succ, Module.End.mul_apply]
    have : subEig t μ (m (l + 1)) = μ • m l := by
      rw [subEig_apply, hl, smul_add, add_sub_cancel_left]
    rw [this, map_smul, ih, smul_zero]

theorem kill_lt (j k : ℕ) (hjk : j < k) : ((subEig t μ) ^ k) (m j) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  rw [show j + d + 1 = d + (j + 1) by omega, pow_add, Module.End.mul_apply, kill t μ m h0 hl, map_zero]

theorem top_chain (k : ℕ) : ((subEig t μ) ^ k) (m k) = μ ^ k • m 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have : subEig t μ (m (k + 1)) = μ • m k := by
      rw [subEig_apply, hl, smul_add, add_sub_cancel_left]
    rw [this, map_smul, ih, smul_smul, pow_succ']

theorem indep [NoZeroSMulDivisors O L] (hμ : μ ≠ 0) (hm0 : m 0 ≠ 0) (n : ℕ) (c : ℕ → O)
    (hc : ∑ i ∈ Finset.range n, c i • m i = 0) : ∀ i < n, c i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Finset.sum_range_succ] at hc
    have h1 := congrArg ((subEig t μ) ^ n) hc
    rw [map_add, map_sum, map_smul, top_chain t μ m h0 hl, map_zero] at h1
    rw [Finset.sum_eq_zero (fun i hi => by rw [map_smul, kill_lt t μ m h0 hl i n (Finset.mem_range.mp hi), smul_zero]),
      zero_add, smul_smul] at h1
    have hcn : c n = 0 := by
      rcases smul_eq_zero.mp h1 with h2 | h2
      · exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hμ)
      · exact absurd h2 hm0
    rw [hcn, zero_smul, add_zero] at hc
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | h3
    · exact ih hc i h3
    · rw [h3]; exact hcn

theorem kill_span [DecidableEq L] (N : ℕ) (x : L) (hx : x ∈ Submodule.span O (((Finset.range N).image m : Finset L) : Set L)) :
    ((subEig t μ) ^ N) x = 0 := by
  have : Submodule.span O (((Finset.range N).image m : Finset L) : Set L) ≤ LinearMap.ker ((subEig t μ) ^ N) := by
    rw [Submodule.span_le]
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact kill_lt t μ m h0 hl i N (Finset.mem_range.mp hi)
  exact this hx

theorem stable_span [DecidableEq L] (N : ℕ) (x : L) (hx : x ∈ Submodule.span O (((Finset.range N).image m : Finset L) : Set L)) :
    t x ∈ Submodule.span O (((Finset.range N).image m : Finset L) : Set L) := by
  have : Submodule.span O (((Finset.range N).image m : Finset L) : Set L) ≤
      (Submodule.span O (((Finset.range N).image m : Finset L) : Set L)).comap t := by
    rw [Submodule.span_le]
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have hmem : ∀ j < N, m j ∈ Submodule.span O (((Finset.range N).image m : Finset L) : Set L) := fun j hj =>
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
    have hiN := Finset.mem_range.mp hi
    rw [SetLike.mem_coe, Submodule.mem_comap]
    cases i with
    | zero => rw [h0]; exact Submodule.smul_mem _ _ (hmem 0 hiN)
    | succ i => rw [hl]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem _ hiN) (hmem i (by omega)))
  exact this hx

end chain

end EigenspaceDeterminantValuation
end Classicality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace JordanStatementProof
open UniformizerSaturationFinite SaturationBound₂ DeterminantRowDivisibility EigenspaceDeterminantValuation Module IsLocalRing

theorem noInfiniteJordanChain_holds : T.NoInfiniteJordanChain := by
  intro O L _ _ _ _ _ _ ϖ v a h g t y m hϖ hha ht hsep hcomp h0 hl
  classical
  by_contra hm0
  haveI := noZero hϖ ht
  set μ : O := ϖ ^ h * v with hμdef
  have hμ : μ ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) v.ne_zero
  set N := a * g + 1 with hN
  set sM : Finset L := (Finset.range N).image m with hsM
  set sP : Finset L := sM ∪ Finset.univ.image y with hsP
  set Λ := PowSaturation₂ ϖ (Submodule.span O (sM : Set L)) with hΛ
  set Λp := PowSaturation₂ ϖ (Submodule.span O (sP : Set L)) with hΛp
  have hle : Λ ≤ Λp := by
    rintro x ⟨k, hk⟩
    exact ⟨k, Submodule.span_mono (by rw [hsP, Finset.coe_union]; exact Set.subset_union_left) hk⟩
  haveI : Module.Finite O Λp := sat_fin hϖ ht hsep sP
  haveI : Module.Free O Λp := Module.free_of_finite_type_torsion_free'
  have htΛ : ∀ x ∈ Λ, t x ∈ Λ := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [← map_smul]; exact stable_span t μ m h0 hl N _ hk⟩
  set Λ' : Submodule O Λp := Λ.comap Λp.subtype with hΛ'
  haveI : IsNoetherian O Λp := inferInstance
  haveI : Module.Finite O Λ' := Module.IsNoetherian.finite O Λ'
  haveI : Module.Free O Λ' := Module.free_of_finite_type_torsion_free'
  have hsat' : ∀ (k : ℕ) (x : Λp), ϖ ^ k • x ∈ Λ' → x ∈ Λ' := fun k x hx => sat_sat k (x : L) hx
  let T : Λ' →ₗ[O] Λ' :=
    { toFun := fun x => ⟨⟨t x.1.1, hle (htΛ _ (Submodule.mem_comap.mp x.2))⟩, htΛ _ (Submodule.mem_comap.mp x.2)⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hTx : ∀ x : Λ', (((T x : Λp)) : L) = t ((x : Λp) : L) := fun x => rfl
  have hpow : ∀ n (x : Λ'), ((((T - μ • LinearMap.id : Module.End O Λ') ^ n) x : Λp) : L) =
      ((subEig t μ) ^ n) ((x : Λp) : L) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      congr 1
      all_goals (rw [subEig_apply]; try simp)
  have hnil : (T - μ • LinearMap.id : Module.End O Λ') ^ N = 0 := by
    refine LinearMap.ext fun x => Subtype.ext (Subtype.ext ?_)
    rw [hpow, LinearMap.zero_apply]
    simp only [ZeroMemClass.coe_zero]
    obtain ⟨k, hk⟩ : ((x : Λp) : L) ∈ Λ := x.2
    have h1 := kill_span t μ m h0 hl N _ hk
    rw [map_smul] at h1
    exact pow_cancel ht k _ h1
  have hdet := det_val T μ N hnil
  have hyP : ∀ k, y k ∈ Λp := fun k => le_sat _ _ (Submodule.subset_span (by simp [hsP]))
  let y' : Fin g → Λp := fun k => ⟨y k, hyP k⟩
  have hT : ∀ x : Λ', ∃ (c : Fin g → O) (x' : Λp), (T x : Λp) = ∑ k, c k • y' k + ϖ ^ a • x' := by
    intro x
    obtain ⟨c, x'', hx⟩ := hcomp ((x : Λp) : L)
    have hx'' : x'' ∈ Λp := by
      apply sat_sat a
      have e1 : ϖ ^ a • x'' = t ((x : Λp) : L) - ∑ k, c k • y k := by rw [hx]; abel
      rw [e1]
      exact Λp.sub_mem (hle (htΛ _ x.2)) (Λp.sum_mem fun k _ => Λp.smul_mem _ (hyP k))
    refine ⟨c, ⟨x'', hx''⟩, Subtype.ext ?_⟩
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, y']
    exact hx
  have hdvd := det_dvd hϖ Λ' hsat' a g y' T hT
  rw [hdet] at hdvd
  have hmΛ : ∀ i : Fin N, m i ∈ Λ := fun i =>
    le_sat _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.2, rfl⟩)))
  have hr : N ≤ finrank O Λ' := by
    let f : Fin N → Λ' := fun i => ⟨⟨m i, hle (hmΛ i)⟩, hmΛ i⟩
    have hli : LinearIndependent O f := by
      apply LinearIndependent.of_comp (Λp.subtype ∘ₗ Λ'.subtype)
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h2 := indep t μ m h0 hl hμ hm0 N (fun j => if hj : j < N then c ⟨j, hj⟩ else 0) (by
        rw [← hc, ← Fin.sum_univ_eq_sum_range (fun j => (if hj : j < N then c ⟨j, hj⟩ else 0) • m j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [f, j.2]) i i.2
      simpa [i.2] using h2
    simpa using hli.fintype_card_le_finrank
  rw [hμdef, mul_pow, ← pow_mul, ← Units.val_pow_eq_pow_val, Units.dvd_mul_right,
    pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit] at hdvd
  have e2 : a * (finrank O Λ' - g) + a * g = a * finrank O Λ' := by
    have hg : g ≤ a * g := Nat.le_mul_of_pos_left g (by omega)
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  have e3 : (h + 1) * finrank O Λ' ≤ a * finrank O Λ' := Nat.mul_le_mul_right _ hha
  nlinarith

end JordanStatementProof
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LimitAdicSeparated
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem smul_cohomologyUltraproduct_eq_zero_of_eventually (T : ComplexTower₂ R) (i j : ℕ) (b : ∀ n, R n)
    (h : ∀ᶠ n in (U : Filter ℕ), ∀ j' (v : (T.X n i).X j'), b n • v = 0) (z : T.UltraproductCohomology₂ U j i) : b • z = 0 := by
  refine ChangeOfWeight.Pk.up_kill (U := U) (H := R) (X := fun n => ComplexCohomology (T.X n i) j) b ?_ z
  filter_upwards [h] with n hn
  intro v
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    have hw : b n • w = 0 := Subtype.ext (hn j w.1)
    show (b n • (Submodule.Quotient.mk w : (T.X n i).H j)) = 0
    rw [← Submodule.Quotient.mk_smul, hw, Submodule.Quotient.mk_zero]

theorem lim_kill (T : ComplexTower₂ R) (q : ℕ) (b : ∀ n, R n)
    (h : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j' (v : (T.X n i).X j'), b n • v = 0) (x : T.L U q) : b • x = 0 :=
  Subtype.ext (funext fun i => smul_cohomologyUltraproduct_eq_zero_of_eventually T i q b (h i) (x.1 i))

theorem lim_sep (T : ComplexTower₂ R) (q : ℕ) (b : ∀ n, R n) (hN : T.Nil U b) (z : T.L U q)
    (hz : ∀ k : ℕ, ∃ y : T.L U q, z = b ^ k • y) : z = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨e, he⟩ := hN i
  obtain ⟨y, rfl⟩ := hz e
  show b ^ e • y.1 i = 0
  exact smul_cohomologyUltraproduct_eq_zero_of_eventually T i q (b ^ e) (by filter_upwards [he] with n hn; intro j' v; rw [Pi.pow_apply]; exact hn j' v) (y.1 i)

end LimitAdicSeparated
end Classicality
end
end
