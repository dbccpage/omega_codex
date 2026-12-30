import Gln.PCurvature.GrothendieckKatz.Cover.Etale
import Gln.PCurvature.GrothendieckKatz.Cover.Normal

noncomputable section

open Polynomial
open scoped Matrix

namespace GrothendieckKatz

namespace PicardVessiot

variable {k S M M' : Type} [Field k] [CommRing S] [Algebra k S] [Field M] [Algebra k M]
  [Algebra S M] [Field M'] [Algebra k M'] [Algebra S M']

theorem extends_smul {D : Derivation k S S} {D' : Derivation k M M} (h : Extends D D') (s : S)
    (x : M) : D' (s • x) = s • D' x + D s • x := by
  rw [Algebra.smul_def, Derivation.leibniz, h s, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
    Algebra.smul_def, mul_comm x]

variable (k) in
def IsStable (N : Submodule S M) : Prop :=
  ∀ (D : Derivation k S S) (D' : Derivation k M M), Extends D D' → ∀ x ∈ N, D' x ∈ N

theorem isStable_span {s : Set M} (h : ∀ (D : Derivation k S S) (D' : Derivation k M M),
    Extends D D' → ∀ x ∈ s, D' x ∈ Submodule.span S s) : IsStable k (Submodule.span S s) := by
  intro D D' hD x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h D D' hD x hx
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul a x hx ih =>
    rw [extends_smul hD]
    exact add_mem (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hx)

theorem isStable_one : IsStable k (1 : Submodule S M) := by
  rw [Submodule.one_eq_span]
  exact isStable_span (by simp)

theorem IsStable.sup {N N' : Submodule S M} (h : IsStable k N) (h' : IsStable k N') :
    IsStable k (N ⊔ N') := by
  intro D D' hD z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add]
  exact Submodule.add_mem_sup (h D D' hD x hx) (h' D D' hD y hy)

theorem IsStable.mul {N N' : Submodule S M} (h : IsStable k N) (h' : IsStable k N') :
    IsStable k (N * N') := by
  intro D D' hD z hz
  refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) fun x y hx hy => ?_
  · rw [Derivation.leibniz]
    exact add_mem (Submodule.mul_mem_mul hx (h' D D' hD y hy))
      (Submodule.mul_mem_mul_rev (h D D' hD x hx) hy)
  · simpa only [map_add] using add_mem hx hy

theorem IsStable.adjoin {s : Set M} (h : IsStable k (Submodule.span S s)) :
    IsStable k (Algebra.adjoin S s).toSubmodule := by
  intro D D' hD x hx
  rw [Subalgebra.mem_toSubmodule] at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.span_le_adjoin S s (h D D' hD x (Submodule.subset_span hx))
  | algebraMap a =>
    rw [hD a]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

variable (k S M) in
def differentiallyFinite : Subalgebra S M where
  carrier := {x | ∃ N : Submodule S M, N.FG ∧ IsStable k N ∧ x ∈ N}
  mul_mem' := fun ⟨N, hN, h, hx⟩ ⟨N', hN', h', hy⟩ =>
    ⟨N * N', hN.mul hN', h.mul h', Submodule.mul_mem_mul hx hy⟩
  add_mem' := fun ⟨N, hN, h, hx⟩ ⟨N', hN', h', hy⟩ =>
    ⟨N ⊔ N', hN.sup hN', h.sup h', Submodule.add_mem_sup hx hy⟩
  algebraMap_mem' s :=
    ⟨1, ⟨{1}, by simp [Submodule.one_eq_span]⟩, isStable_one, Submodule.algebraMap_mem s⟩

section Entries

variable {n : ℕ} {A : Derivation k S S → Matrix (Fin n) (Fin n) S} {Z : Matrix (Fin n) (Fin n) M}

def entries (Z : Matrix (Fin n) (Fin n) M) : Set M :=
  Set.range fun ij : Fin n × Fin n => Z ij.1 ij.2

theorem map_derivation_inv (D : Derivation k M M) (hZ : IsUnit Z.det) :
    Z⁻¹.map D = -(Z⁻¹ * Z.map D * Z⁻¹) := by
  have leibniz : Z⁻¹ * Z.map D + Z⁻¹.map D * Z = (Z⁻¹ * Z).map D := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
  have constant : (Z⁻¹ * Z).map D = 0 := by
    ext i j
    simp [Z.nonsing_inv_mul hZ, Matrix.one_apply, apply_ite D]
  rw [eq_neg_of_add_eq_zero_left (leibniz.trans constant), Matrix.neg_mul, neg_neg,
    Z.mul_nonsing_inv_cancel_right _ hZ]

theorem isStable_span_entries (hZ : IsFundamental A Z) :
    IsStable k (Submodule.span S (entries Z)) := by
  refine isStable_span ?_
  rintro D D' hD _ ⟨⟨i, j⟩, rfl⟩
  change Z.map D' i j ∈ _
  rw [hZ.2 D D' hD, Matrix.mul_apply]
  refine sum_mem fun l _ => ?_
  rw [mul_comm, Matrix.map_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, l), rfl⟩)

theorem isStable_span_entries_inv (hZ : IsFundamental A Z) :
    IsStable k (Submodule.span S (entries Z⁻¹)) := by
  refine isStable_span ?_
  rintro D D' hD _ ⟨⟨i, j⟩, rfl⟩
  change Z⁻¹.map D' i j ∈ _
  rw [map_derivation_inv D' hZ.1, hZ.2 D D' hD, Z.nonsing_inv_mul_cancel_left _ hZ.1,
    Matrix.neg_apply, Matrix.mul_apply]
  refine neg_mem (sum_mem fun l _ => ?_)
  rw [Matrix.map_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, j), rfl⟩)

theorem IsStable.entry_mem (h : IsStable k (Submodule.span S (entries Z))) (i j : Fin n) :
    Z i j ∈ differentiallyFinite k S M :=
  ⟨_, Submodule.fg_span (Set.finite_range _), h, Submodule.subset_span ⟨(i, j), rfl⟩⟩

end Entries

theorem integralClosure_le (T : Subalgebra S M) [IsIntegrallyClosed T]
    (hT : Subfield.closure (T.toSubring : Set M) = ⊤) : integralClosure S M ≤ T := by
  have : IsFractionRing T M := .of_field T M fun z => by
    obtain ⟨x, hx, y, hy, h⟩ := Subfield.mem_closure_iff.1 (hT.ge (Subfield.mem_top z))
    rw [Subring.closure_eq] at hx hy
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h.symm⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := T)).1 (IsIntegral.tower_top hx)
  exact y.2

variable [CharZero k] [IsDomain S] [FaithfulSMul S M] [Algebra.IsAlgebraic S M]

theorem extends_algHom_apply {D : Derivation k S S} {D₁ : Derivation k M M}
    {D₂ : Derivation k M' M'} (h₁ : Extends D D₁) (h₂ : Extends D D₂) (f : M →ₐ[S] M') (x : M) :
    D₂ (f x) = f (D₁ x) := by
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  obtain ⟨Q, hQ, hQ'⟩ := exists_simple_root (FaithfulSMul.algebraMap_injective S M)
    (Algebra.IsAlgebraic.isAlgebraic x)
  have e₁ := congrArg f (derivation_aeval D₁ hQ)
  have e₂ := derivation_aeval D₂ (z := f x) (Q := Q) (by rw [aeval_algHom_apply, hQ, map_zero])
  simp only [h₁ _, smul_eq_mul, map_add, map_sum, map_mul, map_pow, f.commutes, map_zero] at e₁
  simp only [h₂ _, smul_eq_mul, aeval_algHom_apply] at e₂
  exact mul_left_cancel₀ ((_root_.map_ne_zero f).2 hQ') (add_left_cancel (e₂.trans e₁.symm))

variable [IsScalarTower k S M]

variable (M) in
theorem exists_extends (D : Derivation k S S) : ∃ D' : Derivation k M M, Extends D D' := by
  let _ := FractionRing.liftAlgebra S M
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  have : Algebra.IsAlgebraic (FractionRing S) M := .extendScalars (IsFractionRing.injective S _)
  have : Algebra.FormallyEtale S (FractionRing S) := .of_isLocalization (nonZeroDivisors S)
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing S) M
  have := Algebra.FormallyEtale.comp S (FractionRing S) M
  exact exists_extension M D

theorem IsStable.exists_lift {T : Subalgebra S M} (h : IsStable k T.toSubmodule)
    (D : Derivation k S S) : ∃ D' : Derivation k T T, Extends D D' := by
  obtain ⟨D', hD⟩ := exists_extends M D
  let δ : T →ₗ[k] T :=
    { toFun := fun x => ⟨D' x, h D D' hD x x.2⟩
      map_add' := fun x y => Subtype.ext (D'.map_add x y)
      map_smul' := fun c x => Subtype.ext (D'.map_smul c x) }
  exact ⟨.mk' δ fun x y => Subtype.ext (D'.leibniz x y), fun s => Subtype.ext (hD s)⟩

theorem map_mem_differentiallyFinite (f : M →ₐ[S] M') {x : M}
    (hx : x ∈ differentiallyFinite k S M) : f x ∈ differentiallyFinite k S M' := by
  obtain ⟨N, hN, h, hx⟩ := hx
  refine ⟨N.map f.toLinearMap, hN.map _, ?_, x, hx, rfl⟩
  rintro D D₂ h₂ _ ⟨y, hy, rfl⟩
  obtain ⟨D₁, h₁⟩ := exists_extends M D
  exact ⟨D₁ y, h D D₁ h₁ y hy, (extends_algHom_apply h₁ h₂ f y).symm⟩

variable [Algebra.Smooth k S]

theorem mem_differentiallyFinite_of_map [FaithfulSMul S M'] [Algebra.IsAlgebraic S M']
    (f : M' →ₐ[S] M) {x : M'} (hx : f x ∈ differentiallyFinite k S M) :
    x ∈ differentiallyFinite k S M' := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨N, hN, h, hx⟩ := hx
  refine ⟨N.comap f.toLinearMap, Submodule.fg_of_fg_map_injective f.toLinearMap
    f.toRingHom.injective (hN.of_le (Submodule.map_comap_le _ _)), fun D D₁ h₁ y hy => ?_, hx⟩
  obtain ⟨D₂, h₂⟩ := exists_extends M D
  change f (D₁ y) ∈ N
  rw [← extends_algHom_apply h₁ h₂]
  exact h D D₂ h₂ _ hy

theorem mem_range_of_differentiallyFinite [IsFractionRing S M] {x : M}
    (hx : x ∈ differentiallyFinite k S M) : x ∈ Set.range (algebraMap S M) := by
  obtain ⟨N, hN, h, hx⟩ := hx
  have htop : (1 : Submodule S M).colon N = ⊤ := by
    refine eq_top_of_derivation_stable k ?_ fun D a ha => ?_
    · obtain ⟨a, h0, ha⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors S) hN
      exact (Submodule.ne_bot_iff _).2 ⟨a,
        Submodule.mem_colon.2 fun y hy => Submodule.mem_one.2 (ha y hy), nonZeroDivisors.ne_zero h0⟩
    · obtain ⟨D', hD⟩ := exists_extends M D
      rw [Submodule.mem_colon] at ha ⊢
      intro y hy
      rw [eq_sub_of_add_eq' (extends_smul hD a y).symm]
      exact sub_mem (isStable_one D D' hD _ (ha y hy)) (ha _ (h D D' hD y hy))
  simpa using Submodule.mem_colon.1 ((Ideal.eq_top_iff_one _).1 htop) x hx

theorem minpoly_mem_lifts (K : Type) [Field K] [Algebra k K] [Algebra S K] [IsScalarTower k S K]
    [IsFractionRing S K] [Algebra K M] [IsScalarTower S K M] [Algebra.IsAlgebraic K M] {x : M}
    (hx : x ∈ differentiallyFinite k S M) : minpoly K x ∈ lifts (algebraMap S K) := by
  let Ω := AlgebraicClosure M
  have : Algebra.IsAlgebraic S K := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  have : Algebra.IsAlgebraic S Ω := .trans S M Ω
  have : FaithfulSMul S Ω := .trans S M Ω
  have h : (minpoly K x).map (algebraMap K Ω) ∈
      lifts (algebraMap (differentiallyFinite k S Ω) Ω) := by
    refine (IsAlgClosed.splits _).mem_lift_of_roots_mem_range
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _) _ fun a ha => ?_
    obtain ⟨f, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := K) Ω x).ge
      (mem_rootSet'.2 (mem_aroots'.1 ha))
    exact ⟨⟨f x, map_mem_differentiallyFinite (f.restrictScalars S) hx⟩, rfl⟩
  rw [lifts_iff_coeff_lifts] at h ⊢
  intro i
  obtain ⟨c, hc⟩ := h i
  refine mem_range_of_differentiallyFinite (k := k)
    (mem_differentiallyFinite_of_map (IsScalarTower.toAlgHom S K Ω) ?_)
  rw [IsScalarTower.toAlgHom_apply, ← coeff_map, ← hc]
  exact c.2

theorem isIntegral_of_differentiallyFinite {x : M} (hx : x ∈ differentiallyFinite k S M) :
    IsIntegral S x := by
  let _ := FractionRing.liftAlgebra S M
  have : Algebra.IsAlgebraic (FractionRing S) M := .extendScalars (IsFractionRing.injective S _)
  obtain ⟨Q, hQ, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic
    (minpoly_mem_lifts (FractionRing S) hx) (minpoly.monic (Algebra.IsIntegral.isIntegral x))
  refine ⟨Q, hmonic, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap (FractionRing S), hQ, minpoly.aeval]

end PicardVessiot

open PicardVessiot

variable {k S M : Type} [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
  [Algebra.Smooth k S] [Field M] [Algebra k M] [Algebra S M] [IsScalarTower k S M]
  [FaithfulSMul S M] [Algebra.IsAlgebraic S M] {n : ℕ}
  {A : Derivation k S S → Matrix (Fin n) (Fin n) S} {Z : Matrix (Fin n) (Fin n) M}

theorem IsFundamental.isIntegral (hZ : IsFundamental A Z) :
    (∀ i j, IsIntegral S (Z i j)) ∧ IsIntegral S Z.det⁻¹ := by
  refine ⟨fun i j => isIntegral_of_differentiallyFinite ((isStable_span_entries hZ).entry_mem i j),
    ?_⟩
  rw [← Ring.inverse_eq_inv, ← Matrix.det_nonsing_inv]
  exact IsIntegral.det fun i j =>
    isIntegral_of_differentiallyFinite ((isStable_span_entries_inv hZ).entry_mem i j)

theorem IsFundamental.finite_etale (hZ : IsFundamental A Z)
    (hM : ∀ F : Subfield M, (∀ s, algebraMap S M s ∈ F) → (∀ i j, Z i j ∈ F) → F = ⊤) :
    Module.Finite S (integralClosure S M) ∧ Algebra.Etale S (integralClosure S M) := by
  let T := Algebra.adjoin S (entries Z)
  have hint : ∀ x ∈ entries Z, IsIntegral S x :=
    Set.forall_mem_range.2 fun ij => hZ.isIntegral.1 ij.1 ij.2
  have hfinite : Module.Finite S T :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) hint
  have : FaithfulSMul S T := .tower_bot S T M
  have hetale : Algebra.Etale S T :=
    etale_of_derivations_extend k (isStable_span_entries hZ).adjoin.exists_lift
  have : Algebra.Smooth k T := .comp k S T
  have : IsIntegrallyClosed T := isIntegrallyClosed_of_smooth k T
  have hT : Subfield.closure (T.toSubring : Set M) = ⊤ :=
    hM _ (fun s => Subfield.subset_closure (T.algebraMap_mem s))
      fun i j => Subfield.subset_closure (Algebra.subset_adjoin (R := S) ⟨(i, j), rfl⟩)
  rw [(integralClosure_le T hT).antisymm (Algebra.adjoin_le hint)]
  exact ⟨hfinite, hetale⟩

end GrothendieckKatz
