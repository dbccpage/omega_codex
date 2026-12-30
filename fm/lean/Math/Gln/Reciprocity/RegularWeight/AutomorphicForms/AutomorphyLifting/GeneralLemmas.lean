import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.Algebra.Patching.ExtendingPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open DerivedPatching (cc)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.IrreducibleSpanTraces
variable {l : ℕ} [Fact l.Prime]

theorem irr_span {m : ℕ} (R : Rep m (Ol l)) {H H' : Subgroup G} (hle : H' ≤ H)
    (h : Submodule.span (Ql l) ((fun g => (gen R g).val) '' (H' : Set G)) = ⊤) : Irr H (gen R) := by
  intro V hV
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have key : ∀ M : Matrix (Fin m) (Fin m) (Ql l), M *ᵥ v ∈ V := by
    intro M
    have hM : M ∈ Submodule.span (Ql l) ((fun g => (gen R g).val) '' (H' : Set G)) := h ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hV g (hle hg) v hv
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mulVec]; exact V.add_mem hx hy
    | smul a x _ hx => rw [Matrix.smul_mulVec]; exact V.smul_mem a hx
  rw [eq_top_iff]
  intro w _
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; exact hv0 (funext fun j => by_contra fun hj => hc ⟨j, hj⟩)
  have e : (Matrix.of fun a b => if b = i then w a / v i else 0) *ᵥ v = w := by
    ext a; simp [Matrix.mulVec, dotProduct, hi]
  rw [← e]; exact key _

theorem card_eq_frob {k : Fld} {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal) (hl : (l : Zb) ∉ P)
    (hl' : (l : Zb) ∉ P') {φ : G} (h : IsFrob k P φ) (h' : IsFrob k P' φ) :
    Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Nat.card (𝓞 k ⧸ P'.under (𝓞 k)) := by
  set a := Nat.card (𝓞 k ⧸ P.under (𝓞 k))
  set b := Nat.card (𝓞 k ⧸ P'.under (𝓞 k))
  have hlt : a + b < l ^ (a + b) := Nat.lt_pow_self (Fact.out : l.Prime).one_lt
  have e := (FiniteLevelCharacter.cyclotomicCharModPow_frobenius hP hl h (a + b)).symm.trans (FiniteLevelCharacter.cyclotomicCharModPow_frobenius hP' hl' h' (a + b))
  rw [ZMod.natCast_eq_natCast_iff'] at e
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e

omit [Fact l.Prime] in
theorem prime_not_mem_of_not_over {L : Fld} [NumberField L] {w : Pl L} {P : Ideal Zb} (hw : TameTaylorWilesSystems.Ov w P) (h : w ∉ UnitaryTraceFormula.ovP L l) :
    (l : Zb) ∉ P := by
  intro hP; apply h
  show ((l : ℕ) : 𝓞 L) ∈ w.asIdeal
  rw [← hw.2, Ideal.under, Ideal.mem_comap, map_natCast]; exact hP

theorem card_quotient_under_eq_absNorm {L : Fld} [NumberField L] {w : Pl L} {P : Ideal Zb} (hw : TameTaylorWilesSystems.Ov w P) :
    Nat.card (𝓞 L ⧸ P.under (𝓞 L)) = Ideal.absNorm w.asIdeal := by
  rw [hw.2, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem absNorm_eq_of_common_frobenius {L : Fld} [NumberField L] {w w' : Pl L} {P P' : Ideal Zb} (hw : TameTaylorWilesSystems.Ov w P) (hw' : TameTaylorWilesSystems.Ov w' P')
    (hl : w ∉ UnitaryTraceFormula.ovP L l) (hl' : w' ∉ UnitaryTraceFormula.ovP L l) {φ : G} (h : IsFrob L P φ) (h' : IsFrob L P' φ) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm w'.asIdeal := by
  rw [← card_quotient_under_eq_absNorm hw, ← card_quotient_under_eq_absNorm hw']
  exact card_eq_frob hw.1 hw'.1 (prime_not_mem_of_not_over hw hl) (prime_not_mem_of_not_over hw' hl') h h'

theorem fin_norm (L : Fld) [NumberField L] (N : ℕ) : {w : Pl L | Ideal.absNorm w.asIdeal = N}.Finite :=
  (Ideal.finite_setOfPred_absNorm_eq N).preimage fun a _ b _ e => IsDedekindDomain.HeightOneSpectrum.ext e

theorem one_lt_norm {L : Fld} [NumberField L] (w : Pl L) : 1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega

theorem ndvd {N k : ℕ} (h1 : 1 < N) (hk : N ≤ k) : ¬ l ^ k ∣ N - 1 := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  have : k < l ^ k := Nat.lt_pow_self (Fact.out : l.Prime).one_lt
  omega

theorem ex_lim {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (s : ℕ → OE E) :
    ∃ x : OE E, Tendsto (fun n => (s n : Ql l)) (U : Filter ℕ) (nhds (x : Ql l)) := by
  obtain ⟨x, hx, h⟩ := (LocalLiftingRing.isCompact_coefficientRing fd).ultrafilter_le_nhds (U.map fun n => (s n : Ql l)) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' fun n => (s n).2))
  exact ⟨⟨x, hx⟩, h⟩

theorem eq_trace_frobenius_inv_of_tVal {L : Fld} [NumberField L] {m : ℕ} (hm : 0 < m) {R : Rep m (Ol l)} {w : Pl L} {c : Ql l}
    (h : IsHeckeEigenvalueOfRep R w 1 c) {P : Ideal Zb} {φ : G} (hw : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob L P φ) :
    c = (gen R φ⁻¹).val.trace := by
  have e := h P φ hw hφ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]
  simpa using e

end NormFunctor.IrreducibleSpanTraces

namespace NormFunctor.CoB

theorem int_top {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (h : (g.comp f).IsIntegral) : g.IsIntegral := fun x => by
  obtain ⟨p, hp, e⟩ := h x
  exact ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩

theorem iso_of {O B : Type} [CommRing O] [CommRing B] [Algebra O B] (I P Q : Ideal B)
    (hfin : Module.Finite O (B ⧸ I)) (hIP : I ≤ P) [hP : P.IsPrime] (hPQ : P ≤ Q)
    (hQ : Q.comap (algebraMap O B) = ⊥) : P = Q := by
  have hf : Module.Finite O (B ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ O hIP).toLinearMap (Ideal.Quotient.factor_surjective hIP)
  have : Algebra.IsIntegral O (B ⧸ P) := Algebra.IsIntegral.of_finite O _
  refine le_antisymm hPQ fun x hx => ?_
  by_contra hxP
  have hb : ((⊥ : Ideal (B ⧸ P))).IsPrime := Ideal.isPrime_bot
  have lt := CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff (R := O) (I := (⊥ : Ideal (B ⧸ P)))
    (J := Q.map (Ideal.Quotient.mk P)) bot_le (x := Ideal.Quotient.mk P x)
    ⟨Ideal.mem_map_of_mem _ hx, fun h => hxP (Ideal.Quotient.eq_zero_iff_mem.1 h)⟩
    (Algebra.IsIntegral.isIntegral _)
  have e : (Q.map (Ideal.Quotient.mk P)).comap (algebraMap O (B ⧸ P)) = ⊥ := by
    rw [eq_bot_iff]; intro o ho
    rw [Ideal.mem_comap, ← Ideal.Quotient.mk_algebraMap, Ideal.mem_quotient_iff_mem hPQ] at ho
    rw [← hQ]; exact ho
  rw [e] at lt
  exact absurd lt not_lt_bot

theorem fin_comp {S P B : Type} [CommRing S] [CommRing P] [CommRing B] (σ : S →+* P) (𝔓 : Ideal P)
    (h : ((Ideal.Quotient.mk 𝔓).comp σ).Finite) (π : P →+* B) (hπ : 𝔓 ≤ RingHom.ker π)
    (hs : Function.Surjective π) : (π.comp σ).Finite := by
  have e : π.comp σ = (Ideal.Quotient.lift 𝔓 π hπ).comp ((Ideal.Quotient.mk 𝔓).comp σ) := by
    ext a; rfl
  rw [e]
  exact (RingHom.Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ _ hs)).comp h

theorem dom_of {P B : Type} [CommRing P] [CommRing B] (π : P →+* B) (hs : Function.Surjective π) (x : Ideal P)
    (hx : x.IsPrime) (hk : RingHom.ker π = x) : IsDomain B := by
  have : (RingHom.ker π).IsPrime := hk ▸ hx
  exact (RingHom.quotientKerEquivOfSurjective hs).symm.toMulEquiv.isDomain

theorem dim_of {P B : Type} [CommRing P] [CommRing B] (π : P →+* B) (hs : Function.Surjective π) (x : Ideal P)
    (hk : RingHom.ker π = x) : ringKrullDim (B ⧸ (⊥ : Ideal B)) = ringKrullDim (P ⧸ x) := by
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot B), ← hk]
  exact (ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs)).symm

theorem ext_y {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (hψ : ψ.IsIntegral)
    (y₀ : A →+* Ql l) (hk : RingHom.ker ψ ≤ RingHom.ker y₀) : ∃ y : B →+* Ql l, y.comp ψ = y₀ := by
  obtain ⟨y, hy, -⟩ := NormFunctor.IntegralPointExtension.ext_pt ψ hψ y₀ ⊥ (by rwa [← RingHom.ker_eq_comap_bot])
  exact ⟨y, hy⟩

end NormFunctor.CoB

end
