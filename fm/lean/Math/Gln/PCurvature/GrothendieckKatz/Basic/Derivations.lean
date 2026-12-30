import Mathlib

noncomputable section
open Polynomial

namespace GrothendieckKatz

theorem exists_simple_root {R S : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing S]
    [Algebra R S] (hi : Function.Injective (algebraMap R S)) {z : S} (h : IsAlgebraic R z) :
    ∃ Q : R[X], aeval z Q = 0 ∧ aeval z (derivative Q) ≠ 0 := by
  obtain ⟨Q, h0, hQ⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, Q.natDegree < n := ⟨_, Nat.lt_succ_self _⟩
  induction n generalizing Q with
  | zero => omega
  | succ n ih =>
    by_cases hd : aeval z (derivative Q) = 0
    · have hpos := natDegree_pos_of_aeval_root h0 hQ ((injective_iff_map_eq_zero _).1 hi)
      have hlt := natDegree_derivative_lt hpos.ne'
      exact ih (derivative Q) (fun e => hpos.ne' (natDegree_eq_zero_of_derivative_eq_zero e)) hd
        (by omega)
    · exact ⟨Q, hQ, hd⟩

variable {k : Type} [Field k]

theorem derivation_aeval {R S N : Type} [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Module k N] (δ : Derivation k S N) {z : S} {Q : R[X]}
    (h : aeval z Q = 0) : ∑ i ∈ Q.support, z ^ i • δ (algebraMap R S (Q.coeff i)) +
      aeval z (derivative Q) • δ z = 0 := by
  have e : δ (aeval z Q) = 0 := by rw [h, map_zero]
  refine Eq.trans ?_ e
  rw [derivative_apply, aeval_def z Q, eval₂_eq_sum, sum_def, sum_def, map_sum, map_sum,
    Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_mul, map_pow, aeval_C, aeval_X,
    map_natCast]
  module

theorem exists_extension {S : Type} (T : Type) [CommRing S] [CommRing T] [Algebra k S]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] [Algebra.FormallyEtale S T]
    (D : Derivation k S S) :
    ∃ D' : Derivation k T T, ∀ s, D' (algebraMap S T s) = algebraMap S T (D s) := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale k S T
  refine ⟨(h.lift (Algebra.linearMap S T ∘ₗ D.liftKaehlerDifferential)).compDer
    (KaehlerDifferential.D k T), fun s => ?_⟩
  change h.lift (Algebra.linearMap S T ∘ₗ D.liftKaehlerDifferential)
    (KaehlerDifferential.D k T (algebraMap S T s)) = _
  rw [← KaehlerDifferential.map_D k k S T, h.lift_eq]
  simp

variable {L : Type} [Field L] [Algebra k L] {d : ℕ} {x : Fin d → L}

def IsDual (x : Fin d → L) (D : Fin d → Derivation k L L) : Prop :=
  ∀ i j, D i (x j) = if i = j then 1 else 0

theorem IsDual.aeval {D : Fin d → Derivation k L L} (hD : IsDual x D) (i : Fin d)
    (f : MvPolynomial (Fin d) k) :
    D i (MvPolynomial.aeval x f) = MvPolynomial.aeval x (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    rcases eq_or_ne i j with rfl | h
    · simp [hf, hD i i]
    · simp [hf, hD i j, h, MvPolynomial.pderiv_X_of_ne h.symm]

theorem IsDual.map {M : Type} [Field M] [Algebra k M] {D : Fin d → Derivation k L L}
    (hD : IsDual x D) (j : L →+* M) {D' : Fin d → Derivation k M M}
    (h : ∀ i z, D' i (j z) = j (D i z)) : IsDual (fun i => j (x i)) D' := by
  intro i l
  rw [h, hD i l, apply_ite j, map_one, map_zero]

theorem derivation_mem (D : Derivation k L L) {s : Set L} {T : Subalgebra ℤ L}
    (h : ∀ z ∈ s, z ∈ T ∧ D z ∈ T) {z : L} (hz : z ∈ Algebra.adjoin ℤ s) : z ∈ T ∧ D z ∈ T := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap r => exact ⟨T.algebraMap_mem r, by simp⟩
  | add a b _ _ ha hb => exact ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  | mul a b _ _ ha hb =>
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    rw [Derivation.leibniz]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)

variable [CharZero k]

theorem exists_extension_field (M : Type) [Field M] [Algebra k M] [Algebra L M]
    [IsScalarTower k L M] [Algebra.IsAlgebraic L M] (D : Derivation k L L) :
    ∃ D' : Derivation k M M, ∀ z, D' (algebraMap L M z) = algebraMap L M (D z) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := Algebra.FormallyEtale.of_isSeparable L M
  exact exists_extension M D

variable (k L) in
theorem exists_basis [Algebra.EssFiniteType k L] :
    ∃ (d : ℕ) (x : Fin d → L), IsTranscendenceBasis k x := by
  obtain ⟨s, hs, -⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  exact ⟨_, _, (isTranscendenceBasis_equiv s.equivFin.symm).2 hs⟩

variable (hx : IsTranscendenceBasis k x)
include hx

theorem exists_tower : ∃ (K : Type) (_ : Field K) (_ : Algebra (MvPolynomial (Fin d) k) K)
    (_ : Algebra K L) (_ : Algebra (MvPolynomial (Fin d) k) L),
    IsFractionRing (MvPolynomial (Fin d) k) K ∧ IsScalarTower k (MvPolynomial (Fin d) k) L ∧
    IsScalarTower (MvPolynomial (Fin d) k) K L ∧ Algebra.IsAlgebraic K L ∧ CharZero K ∧
    ∀ f, algebraMap (MvPolynomial (Fin d) k) L f = MvPolynomial.aeval x f := by
  have := hx.isAlgebraic
  let aP : Algebra (MvPolynomial (Fin d) k) L := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) k) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hx.1
  have : Algebra.IsAlgebraic (MvPolynomial (Fin d) k) L :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq hx.1.aevalEquiv (RingHom.id L)
      hx.1.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun f => hx.1.algebraMap_aevalEquiv f)
  let aK := FractionRing.liftAlgebra (MvPolynomial (Fin d) k) L
  have ht := FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin d) k) L
  have hi := IsFractionRing.injective (MvPolynomial (Fin d) k)
    (FractionRing (MvPolynomial (Fin d) k))
  exact ⟨FractionRing (MvPolynomial (Fin d) k), inferInstance, inferInstance, aK, aP, inferInstance,
    IsScalarTower.of_algebraMap_eq fun c => ((MvPolynomial.aeval x).commutes c).symm, ht,
    Algebra.IsAlgebraic.extendScalars hi, charZero_of_injective_algebraMap hi, fun _ => rfl⟩

theorem exists_dual : ∃ D : Fin d → Derivation k L L, IsDual x D := by
  obtain ⟨K, _, _, _, _, _, _, _, _, _, e⟩ := exists_tower hx
  have := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FormallyEtale (MvPolynomial (Fin d) k) K :=
    .of_isLocalization (nonZeroDivisors (MvPolynomial (Fin d) k))
  have := Algebra.FormallyEtale.comp (MvPolynomial (Fin d) k) K L
  choose D hD using fun i : Fin d => exists_extension L (MvPolynomial.pderiv (R := k) i)
  refine ⟨D, fun i j => ?_⟩
  rw [← MvPolynomial.aeval_X (R := k) x j, ← e, hD]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, MvPolynomial.pderiv_X_of_ne h.symm]

theorem exists_root (z : L) : ∃ Q : (Algebra.adjoin k (Set.range x))[X],
    aeval z Q = 0 ∧ aeval z (derivative Q) ≠ 0 := by
  have : CharZero (Algebra.adjoin k (Set.range x)) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  exact exists_simple_root Subtype.val_injective (hx.isAlgebraic.isAlgebraic z)

section Module
variable {N : Type} [AddCommGroup N] [Module L N] [Module k N]

theorem derivation_ext {δ δ' : Derivation k L N} (h : ∀ i, δ (x i) = δ' (x i)) : δ = δ' := by
  ext z
  obtain ⟨Q, h0, h1⟩ := exists_root hx z
  have hc : ∀ a : Algebra.adjoin k (Set.range x), δ (algebraMap _ L a) = δ' (algebraMap _ L a) :=
    fun a => Derivation.eqOn_adjoin (by rintro _ ⟨i, rfl⟩; exact h i) a.2
  have e := derivation_aeval δ h0
  simp only [hc] at e
  exact smul_right_injective N h1 (add_left_cancel (e.trans (derivation_aeval δ' h0).symm))

theorem chain_rule [IsScalarTower k L N] {D : Fin d → Derivation k L L} (hD : IsDual x D)
    (δ : Derivation k L N) (z : L) : δ z = ∑ i, D i z • δ (x i) := by
  obtain ⟨δ', h⟩ : ∃ δ' : Derivation k L N, ∀ z, δ' z = ∑ i, D i z • δ (x i) :=
    ⟨∑ i, (LinearMap.toSpanSingleton L N (δ (x i))).compDer (D i), fun z =>
      map_sum (AddMonoidHom.mk' (fun e : Derivation k L N => e z) fun _ _ => rfl) _ _⟩
  have e : δ = δ' := derivation_ext hx fun j => by simp [h, hD _ j]
  rw [← h, e]

end Module

theorem lie_dual {D : Fin d → Derivation k L L} (hD : IsDual x D) (i j : Fin d) : ⁅D i, D j⁆ = 0 :=
  derivation_ext hx fun l => by
    rw [Derivation.commutator_apply, hD i l, hD j l]
    split_ifs <;> simp

theorem exists_stable (D : Derivation k L L) {u : Set L} (hu : u.Finite) :
    ∃ R : Subalgebra ℤ L, R.FG ∧ u ⊆ R ∧ ∀ z ∈ R, D z ∈ R := by
  let P : Set L → Prop := fun u => ∃ s : Set L, s.Finite ∧ u ⊆ s ∧
    ∀ T : Subalgebra ℤ L, (∀ i, D (x i) ∈ T) → s ⊆ T → ∀ z ∈ s, D z ∈ T
  have fin : ∀ u : Set L, u.Finite → (∀ z ∈ u, P {z}) → P u := by
    intro u hu h
    have := hu.to_subtype
    choose s h1 h2 h3 using fun z : u => h z.1 z.2
    refine ⟨⋃ z, s z, Set.finite_iUnion h1, fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, h2 _ rfl⟩,
      fun T hT hs z hz => ?_⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hz
    exact h3 w T hT ((Set.subset_iUnion s w).trans hs) z hw
  have key : ∀ (u : Set L) (z w : L), u.Finite → (∀ a ∈ u, P {a}) →
      (∀ T : Subalgebra ℤ L, (∀ i, D (x i) ∈ T) → (∀ a ∈ u, a ∈ T ∧ D a ∈ T) → z ∈ T → w ∈ T →
        D z ∈ T ∧ D w ∈ T) → P {z} := by
    intro u z w hu hP h
    obtain ⟨s, h1, h2, h3⟩ := fin u hu hP
    refine ⟨insert z (insert w s), (h1.insert w).insert z, by simp, fun T hT hs => ?_⟩
    rw [Set.insert_subset_iff, Set.insert_subset_iff] at hs
    have h4 := h3 T hT hs.2.2
    have h5 := h T hT (fun a ha => ⟨hs.2.2 (h2 ha), h4 a (h2 ha)⟩) hs.1 hs.2.1
    rintro a (rfl | rfl | ha)
    exacts [h5.1, h5.2, h4 a ha]
  have two : ∀ a b z : L, P {a} → P {b} → z ∈ Algebra.adjoin ℤ {a, b} → P {z} :=
    fun a b z ha hb hz => key {a, b} z z (Set.toFinite _)
      (by rintro c (rfl | rfl) <;> assumption)
      fun T _ h _ _ => ⟨(derivation_mem D h hz).2, (derivation_mem D h hz).2⟩
  have poly : ∀ z ∈ Algebra.adjoin k (Set.range x), P {z} := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact key ∅ _ (x i) Set.finite_empty (fun _ h => h.elim) fun T h _ _ _ => ⟨h i, h i⟩
    | algebraMap r =>
      exact key ∅ _ 0 Set.finite_empty (fun _ h => h.elim) fun T _ _ _ _ => by simp
    | add a b _ _ ha hb =>
      exact two a b _ ha hb
        (add_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))
    | mul a b _ _ ha hb =>
      exact two a b _ ha hb
        (mul_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))
  have every : ∀ z, P {z} := by
    intro z
    obtain ⟨Q, h0, h1⟩ := exists_root hx z
    refine key (algebraMap _ L '' Set.range Q.coeff) z (aeval z (derivative Q))⁻¹
      (Q.finite_range_coeff.image _) (by rintro _ ⟨a, -, rfl⟩; exact poly a.1 a.2)
      fun T _ h hz hw => ?_
    have hc := fun i => h (algebraMap _ L (Q.coeff i)) ⟨_, ⟨i, rfl⟩, rfl⟩
    have hDz : D z ∈ T := by
      rw [← inv_smul_smul₀ h1 (D z), eq_neg_of_add_eq_zero_right (derivation_aeval D h0)]
      exact mul_mem hw (neg_mem (sum_mem fun i _ => mul_mem (pow_mem hz i) (hc i).2))
    have hm : aeval z (derivative Q) ∈ Algebra.adjoin ℤ {a | a ∈ T ∧ D a ∈ T} := by
      rw [aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, coeff_derivative, map_mul, ← Nat.cast_succ, map_natCast]
      exact mul_mem (mul_mem (Algebra.subset_adjoin (hc _)) (natCast_mem _ _))
        (pow_mem (Algebra.subset_adjoin (s := {a | a ∈ T ∧ D a ∈ T}) ⟨hz, hDz⟩) i)
    refine ⟨hDz, ?_⟩
    rw [Derivation.leibniz_inv]
    exact mul_mem (neg_mem (pow_mem hw 2)) (derivation_mem D (fun _ h => h) hm).2
  obtain ⟨s, h1, h2, h3⟩ := fin (u ∪ Set.range fun i => D (x i)) (hu.union (Set.finite_range _))
    fun z _ => every z
  have hs : s ⊆ Algebra.adjoin ℤ s := Algebra.subset_adjoin
  exact ⟨Algebra.adjoin ℤ s, Subalgebra.fg_def.2 ⟨s, h1, rfl⟩, fun z hz => hs (h2 (Or.inl hz)),
    fun z hz => (derivation_mem D (fun a ha =>
      ⟨hs ha, h3 _ (fun i => hs (h2 (Or.inr ⟨i, rfl⟩))) hs a ha⟩) hz).2⟩

end GrothendieckKatz
