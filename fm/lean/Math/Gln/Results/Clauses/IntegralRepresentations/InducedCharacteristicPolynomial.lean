import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements
import Gln.Results.Clauses.IntegralRepresentations.CompositionSeries
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.Towers
import Gln.Results.Clauses.IntegralRepresentations.InducedCharacter

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial
open scoped Classical

open MatrixCompositionSeries Matrix in
theorem induce_closed : St_induce_closed := by
  intro G _ _ _ H _ ℓ r _ R hH
  have := Fintype.ofFinite (G ⧸ H)
  let e : (G ⧸ H) × Fin r ≃ Fin (r * H.index) := Fintype.equivFinOfCardEq (by simp [Subgroup.index, mul_comm])
  let φ := (compRingEquiv (G ⧸ H) (Fin r) (PadicAlgCl ℓ)).trans (reindexAlgEquiv (PadicAlgCl ℓ) (PadicAlgCl ℓ) e).toRingEquiv
  refine ⟨⟨φ.toMonoidHom.comp (blocksHom R.toMonoidHom), continuous_matrix fun i j => ?_⟩, fun g => ?_, fun g hg => ?_⟩
  · exact ((continuous_extendZero R.toMonoidHom hH R.continuous).comp
      (f := fun g => (e.symm i).1.out⁻¹ * g * (e.symm j).1.out) (by fun_prop)).matrix_elem (e.symm i).2 (e.symm j).2
  · refine (e.symm.sum_comp fun p => blocks R.toMonoidHom g p.1 p.1 p.2 p.2).trans ?_
    rw [induced, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.out⁻¹ * g * x.out ∈ H <;> simp [blocks, extendZero, h, Matrix.trace]
  · exact (congrArg φ (blocks_eq_one R.toMonoidHom hg)).trans φ.map_one

namespace InducedCharpoly

section
variable {L : Type} [Field L]

def powerSum (P : L[X]) (m : ℕ) : L := (P.roots.map (· ^ m)).sum

lemma powerSum_prod {I : Type} (s : Multiset I) (P : I → L[X]) (h : ∀ i ∈ s, (P i).Monic) (m : ℕ) :
    powerSum (s.map P).prod m = (s.map fun i => powerSum (P i) m).sum := by
  rw [powerSum, roots_multiset_prod _ (by simpa using fun i hi => (h i hi).ne_zero), Multiset.map_bind, Multiset.sum_bind,
    Multiset.map_map]
  rfl

variable [IsAlgClosed L]

lemma powerSum_charpoly {A : Type} [Field A] (φ : A →+* L) {n : ℕ} (M : Mat n A) (m : ℕ) :
    powerSum (M.charpoly.map φ) m = φ (M ^ m).trace := by
  rw [powerSum, ← Matrix.charpoly_map, ← trace_pow L, ← Matrix.map_pow, AddMonoidHom.map_trace]

variable [CharZero L]

lemma eq_of_powerSum {P Q : L[X]} (hP : P.Monic) (hQ : Q.Monic) (h : ∀ m, powerSum P m = powerSum Q m) : P = Q := by
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP, newton L _ _ h, ← (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ]

lemma powerSum_X_pow_sub {f : ℕ} (hf : 0 < f) (a : L) (m : ℕ) : powerSum (X ^ f - C a) m = f * if f ∣ m then a ^ (m / f) else 0 := by
  have : NeZero f := ⟨hf.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L f
  obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hf
  have e : powerSum (X ^ f - C (α ^ f)) m = (∑ i ∈ Finset.range f, (ζ ^ m) ^ i) * α ^ m := by
    rw [powerSum, ← nthRoots, hζ.nthRoots_eq rfl, Multiset.map_map, Finset.sum_mul]
    exact Finset.sum_congr (s₁ := Finset.range f) rfl fun i _ => by simp only [Function.comp]; ring
  split_ifs with h
  · rw [e, (hζ.pow_eq_one_iff_dvd m).2 h, ← pow_mul, Nat.mul_div_cancel' h]
    simp
  · rw [e, geom_sum_eq ((hζ.pow_eq_one_iff_dvd m).not.2 h), pow_right_comm, hζ.pow_eq_one]
    simp

lemma powerSum_expand {f : ℕ} (hf : 0 < f) {P : L[X]} (hP : P.Monic) (m : ℕ) :
    powerSum (expand L f P) m = f * if f ∣ m then powerSum P (m / f) else 0 := by
  have e : expand L f P = (P.roots.map fun a => X ^ f - C a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP]
    simp [map_multiset_prod]
  rw [e, powerSum_prod _ _ fun a _ => monic_X_pow_sub_C a hf.ne']
  simp only [powerSum_X_pow_sub hf, Multiset.sum_map_mul_left]
  split_ifs <;> simp [powerSum]

end

section
variable {F : Type} [Field F] [Finite F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

lemma forall_pow_eq_iff (m : ℕ) : (∀ x : F, x ^ p ^ m = x) ↔ Nat.log p (Nat.card F) ∣ m := by
  let _ := ZMod.algebra F p
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Nat.log_pow hp.out.one_lt,
    ← FiniteField.orderOf_frobeniusAlgHom (ZMod p) F, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff]
  simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom]

lemma exists_pow {D : Type} [CommRing D] [IsDomain D] (φ ψ : F →+* D) : ∃ m : ℕ, ∀ x, ψ x = φ x ^ p ^ m := by
  let _ := ZMod.algebra F p
  obtain ⟨g, hg⟩ := InducedCharacter.exists_smul (G := F ≃ₐ[ZMod p] F) (fun _ => IsLocallyConstant.of_discrete _) φ ψ fun x hx => by
    obtain ⟨a, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ZMod p) x).2 hx
    exact RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap (ZMod p) F)) (ψ.comp (algebraMap _ _))) a
  obtain ⟨m, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).2 g
  exact ⟨m, fun x => by simp [hg, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]⟩

end

section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime] {v : Place K}

lemma degree_spec (hv : LiesOver v p) : 0 < Nat.log p (norm v) ∧ p ^ Nat.log p (norm v) = norm v := by
  obtain ⟨f, hf, h⟩ := BPlaces.norm_eq_pow v p hp.out hv
  rw [h, Nat.log_pow hp.out.one_lt]
  exact ⟨hf, rfl⟩

omit [NumberField K] in
lemma charP_residue (hv : LiesOver v p) : CharP (𝓞 K ⧸ v.asIdeal) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hv)

end

open InducedCharacter
attribute [local instance] InducedCharacter.isGalois

variable {𝔓 : Ideal (𝓞 Qbar)} {p : ℕ} {τ : AbsoluteGaloisRat}

lemma red_pow (hτ : ∀ x, τ • x - x ^ p ∈ 𝔓) (m : ℕ) (g : AbsoluteGaloisRat) (x) : red 𝔓 (τ ^ m * g) x = red 𝔓 g x ^ p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' τ, pow_succ p, pow_mul, ← ih, red_apply, red_apply, mul_assoc, mul_smul, ← map_pow]
    exact Ideal.Quotient.eq.2 (hτ _)

variable (k : IntermediateField ℚ Qbar)

lemma redOn_pow (hτ : ∀ x, τ • x - x ^ p ∈ 𝔓) (m : ℕ) (g : AbsoluteGaloisRat) (x) : redOn k 𝔓 (τ ^ m * g) x = redOn k 𝔓 g x ^ p ^ m :=
  red_pow hτ m g _

lemma mem_ker (h𝔓 : (p : 𝓞 Qbar) ∈ 𝔓) (g : AbsoluteGaloisRat) : (p : 𝓞 k) ∈ RingHom.ker (redOn k 𝔓 g) := by
  simpa using Ideal.Quotient.eq_zero_iff_mem.2 h𝔓

variable [𝔓.IsPrime] [hp : Fact p.Prime] (h𝔓 : (p : 𝓞 Qbar) ∈ 𝔓)

def place (g : AbsoluteGaloisRat) : Place k :=
  ⟨RingHom.ker (redOn k 𝔓 g), RingHom.ker_isPrime _, fun h => hp.out.ne_zero (by simpa [h] using mem_ker k h𝔓 g)⟩

variable {k}

lemma mem_place (g : AbsoluteGaloisRat) (x) : x ∈ (place k h𝔓 g).asIdeal ↔ redOn k 𝔓 g x = 0 := Iff.rfl

lemma place_liesOver (g : AbsoluteGaloisRat) : LiesOver (place k h𝔓 g) p := mem_ker k h𝔓 g

variable [NumberField k]

lemma exists_place {v : Place k} (hv : LiesOver v p) : ∃ g, place k h𝔓 g = v := by
  obtain ⟨_, 𝔔, h𝔔, hl, -⟩ := (sub_facts places frobenius k).frob v
  have hm := Ideal.mem_of_liesOver 𝔔 v.asIdeal
  obtain ⟨g, hg⟩ := transitive hp.out 𝔓 𝔔 h𝔓 (by simpa using (hm _).1 hv)
  refine ⟨g, ?_⟩
  ext x
  rw [mem_place, redOn_apply, Ideal.Quotient.eq_zero_iff_mem, hg, hm]

variable (hu : (ofSub k).Unram p) (hτ : ∀ x, τ • x - x ^ p ∈ 𝔓)
include hu hτ

lemma mem_iff_dvd (g : AbsoluteGaloisRat) (m : ℕ) : g⁻¹ * τ ^ m * g ∈ k.fixingSubgroup ↔ Nat.log p (norm (place k h𝔓 g)) ∣ m := by
  let _ := Ideal.Quotient.field (place k h𝔓 g).asIdeal
  have := charP_residue (place_liesOver (k := k) h𝔓 g)
  rw [mul_assoc, ← redOn_eq_iff k 𝔓 hu h𝔓, norm_eq_card, ← forall_pow_eq_iff, Ideal.Quotient.mk_surjective.forall, RingHom.ext_iff]
  refine forall_congr' fun x => ?_
  rw [← map_pow, Ideal.Quotient.eq, mem_place, map_sub, map_pow, sub_eq_zero, redOn_pow k hτ, eq_comm]

lemma place_eq_iff (g g' : AbsoluteGaloisRat) : place k h𝔓 g' = place k h𝔓 g ↔ ∃ m : ℕ, τ ^ m • (g : AbsoluteGaloisRat ⧸ k.fixingSubgroup) = g' := by
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, ← redOn_eq_iff k 𝔓 hu h𝔓, RingHom.ext_iff, redOn_pow k hτ]
  constructor
  · intro h
    let _ := Ideal.Quotient.field (place k h𝔓 g).asIdeal
    have := charP_residue (place_liesOver (k := k) h𝔓 g)
    obtain ⟨m, hm⟩ := exists_pow (p := p) (Ideal.Quotient.lift (place k h𝔓 g).asIdeal (redOn k 𝔓 g) fun _ hx => hx)
      (Ideal.Quotient.lift (place k h𝔓 g).asIdeal (redOn k 𝔓 g') fun _ hx => by rwa [← h] at hx)
    exact ⟨m, fun x => (hm (Ideal.Quotient.mk _ x)).symm⟩
  · rintro ⟨m, hm⟩
    ext x
    rw [mem_place, mem_place, ← hm, pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero)]

lemma card_fibre [Fintype (AbsoluteGaloisRat ⧸ k.fixingSubgroup)] {v : Place k} (hv : LiesOver v p) :
    Finset.card {x : AbsoluteGaloisRat ⧸ k.fixingSubgroup | place k h𝔓 x.out = v} = Nat.log p (norm v) := by
  obtain ⟨g, rfl⟩ := exists_place h𝔓 hv
  have hpos := (degree_spec hv).1
  have e : Function.minimalPeriod (τ • ·) (g : AbsoluteGaloisRat ⧸ k.fixingSubgroup) = Nat.log p (norm (place k h𝔓 g)) :=
    Nat.dvd_right_iff_eq.1 fun m => by
      rw [← mem_iff_dvd h𝔓 hu hτ, ← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, eq_comm, MulAction.Quotient.smul_coe, QuotientGroup.eq,
        smul_eq_mul, mul_assoc]
  rw [← e] at hpos ⊢
  simp only [place_eq_iff h𝔓 hu hτ, QuotientGroup.out_eq']
  refine Finset.card_eq_of_bijective (fun m _ => τ ^ m • (g : AbsoluteGaloisRat ⧸ k.fixingSubgroup)) (fun x hx => ?_)
    (fun m _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, m, rfl⟩)
    fun i j hi hj h => Function.iterate_injOn_Iio_minimalPeriod hi hj (by simpa only [smul_iterate] using h)
  obtain ⟨-, m, rfl⟩ := Finset.mem_filter.1 hx
  exact ⟨_, Nat.mod_lt m hpos, MulAction.pow_smul_mod_minimalPeriod ..⟩

lemma frob (g : AbsoluteGaloisRat) : (ofSub k).Frob (place k h𝔓 g) ⟨_, (mem_iff_dvd h𝔓 hu hτ g _).2 dvd_rfl⟩ := by
  refine ⟨RingHom.ker (red 𝔓 g), RingHom.ker_isPrime _, ⟨rfl⟩, fun z => ?_⟩
  rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]
  conv_rhs => rw [← (degree_spec (place_liesOver (k := k) h𝔓 g)).2, ← red_pow hτ]
  rw [red_apply, red_apply, smul_smul]
  simp only [mul_assoc, mul_inv_cancel_left]

include h𝔓 in
lemma induced_pow {A L : Type} [Field A] [Field L] (φ : A →+* L) (χ : k.fixingSubgroup → A) (a : Place k → ℕ → L)
    (ha : ∀ v σ j, LiesOver v p → (ofSub k).Frob v σ → φ (χ (σ ^ j)) = a v j) (m : ℕ) :
    φ (induced k.fixingSubgroup χ (τ ^ m)) = ∑ v ∈ (BPlaces.finite_over (K := k) hp.out).toFinset,
      Nat.log p (norm v) * if Nat.log p (norm v) ∣ m then a v (m / Nat.log p (norm v)) else 0 := by
  have := Subgroup.quotient_finite_of_isOpen _ k.fixingSubgroup_isOpen
  have := Fintype.ofFinite (AbsoluteGaloisRat ⧸ k.fixingSubgroup)
  rw [induced, finsum_eq_sum_of_fintype, map_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun x : AbsoluteGaloisRat ⧸ k.fixingSubgroup => place k h𝔓 x.out)
    fun x _ => (BPlaces.finite_over (K := k) hp.out).mem_toFinset.2 (place_liesOver h𝔓 x.out)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv : LiesOver v p := by simpa using hv
  rw [Finset.sum_eq_card_nsmul, card_fibre h𝔓 hu hτ hv, nsmul_eq_mul]
  intro x hx
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hx
  by_cases h : Nat.log p (norm (place k h𝔓 x.out)) ∣ m
  · rw [dite_eq_left ((mem_iff_dvd h𝔓 hu hτ _ m).2 h), ite_eq_left h, ← ha _ _ _ hv (frob h𝔓 hu hτ _)]
    refine congrArg (fun σ => φ (χ σ)) (Subtype.ext ?_)
    have e (b : AbsoluteGaloisRat) (j : ℕ) : (x.out⁻¹ * b * x.out) ^ j = x.out⁻¹ * b ^ j * x.out := by
      simpa only [inv_inv] using conj_pow (a := x.out⁻¹) (b := b) (i := j)
    rw [Subgroup.coe_pow, e, ← pow_mul, Nat.mul_div_cancel' h]
  · rw [dite_eq_right ((mem_iff_dvd h𝔓 hu hτ _ m).not.2 h), ite_eq_right h, map_zero]

end InducedCharpoly

open InducedCharpoly in
theorem induced_charpoly : St_induced_charpoly := by
  rintro k _ A _ _ d N p T R' P τ hp hu ⟨𝔓, _, h𝔓, hτ⟩ hR hP
  have := Fact.mk hp
  let φ := algebraMap A (AlgebraicClosure A)
  have hS := BPlaces.finite_over (K := k) hp
  have hm (v) (hv : v ∈ hS.toFinset) : ((P v).map φ).Monic := by
    obtain ⟨σ, hσ⟩ := (sub_facts places frobenius k).frob v
    exact hP v σ (hS.mem_toFinset.1 hv) hσ ▸ (T σ).charpoly_monic.map φ
  have hf (v) (hv : v ∈ hS.toFinset) := (degree_spec (p := p) (hS.mem_toFinset.1 hv)).1
  have he (v hv) := (hm v hv).expand (hf v hv)
  apply map_injective φ φ.injective
  rw [finprod_mem_eq_finite_toFinset_prod _ hS, Polynomial.map_prod]
  simp only [map_expand]
  refine eq_of_powerSum ((R' τ).charpoly_monic.map φ) (monic_prod_of_monic _ _ he) fun m => ?_
  rw [powerSum_charpoly, ← map_pow, hR, induced_pow h𝔓 hu hτ φ _ (fun v => powerSum ((P v).map φ))
    (fun v σ j hv hσ => by rw [← hP v σ hv hσ, powerSum_charpoly, map_pow]), Finset.prod_eq_multiset_prod, powerSum_prod _ _ he]
  exact Finset.sum_congr rfl fun v hv => (powerSum_expand (hf v hv) (hm v hv) m).symm

end MainClauses.IntegralRep
