import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Module.ZMod
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.IntegersDiscreteValuation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.FiniteQuotientContinuity
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.CompletedIntegers
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.TwistedLatticeFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelLemma
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
section

open Polynomial

namespace IntegralDuality.FiniteGroupEndomorphismPower

theorem irr_dvd {F : Type} [Field F] [Fintype F] (f : F[X]) (hf : Irreducible f) (N : ℕ)
    (hN : f.natDegree ∣ N) : f ∣ X ^ (Fintype.card F) ^ N - X := by
  have : Fact (Irreducible f) := ⟨hf⟩
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  have : Module.Finite F (AdjoinRoot f) := pb.finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite F
  let _ : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot f) = Fintype.card F ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), pb.finrank, AdjoinRoot.powerBasis_dim]
  obtain ⟨m, hm⟩ := hN
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hm, pow_mul, ← hcard,
    FiniteField.pow_card_pow, sub_self]

theorem dvd_pow {F : Type} [Field F] (q : F[X]) (D : ℕ)
    (hq : ∀ f : F[X], Irreducible f → f.natDegree ≤ D → f ∣ q) :
    ∀ n, ∀ p : F[X], p ≠ 0 → p.natDegree ≤ n → n ≤ D → p ∣ q ^ p.natDegree := by
  intro n
  induction n with
  | zero =>
    intro p hp h0 _
    have hu : IsUnit p := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp]
      norm_cast
      omega
    exact hu.dvd
  | succ n ih =>
    intro p hp hn hD
    by_cases hu : IsUnit p
    · exact hu.dvd
    obtain ⟨f, hf, g, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hp
    have hg : g ≠ 0 := right_ne_zero_of_mul hp
    have hdeg := Polynomial.natDegree_mul hf.ne_zero hg
    have hfpos := Irreducible.natDegree_pos hf
    rw [hdeg] at hn ⊢
    have h1 : g ∣ q ^ g.natDegree := ih g hg (by omega) (by omega)
    have h2 : f ∣ q := hq f hf (by omega)
    calc f * g ∣ q * q ^ g.natDegree := mul_dvd_mul h2 h1
      _ = q ^ (g.natDegree + 1) := by ring
      _ ∣ q ^ (f.natDegree + g.natDegree) := pow_dvd_pow _ (by omega)

theorem endo_nil {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module (ZMod l) V]
    [Module.Finite (ZMod l) V] (c : ℕ) (hc : Module.finrank (ZMod l) V < c)
    (S : Module.End (ZMod l) V) : (S ^ l ^ c.factorial - S) ^ c = 0 := by
  set q : (ZMod l)[X] := X ^ l ^ c.factorial - X with hqdef
  have hq : ∀ f : (ZMod l)[X], Irreducible f → f.natDegree ≤ Module.finrank (ZMod l) V → f ∣ q := by
    intro f hf hd
    have := irr_dvd f hf c.factorial (Nat.dvd_factorial (Irreducible.natDegree_pos hf) (by omega))
    rwa [ZMod.card] at this
  have hχ := dvd_pow q _ hq _ S.charpoly S.charpoly_monic.ne_zero le_rfl
    (by rw [LinearMap.charpoly_natDegree])
  rw [LinearMap.charpoly_natDegree] at hχ
  obtain ⟨r, hr⟩ := hχ.trans (pow_dvd_pow q hc.le)
  have := congrArg (aeval S) hr
  rw [map_mul, LinearMap.aeval_self_charpoly, zero_mul] at this
  simpa [q, map_pow, map_sub] using this

theorem add_nil {l : ℕ} [Fact l.Prime] {H : Type} [AddCommGroup H] [Module (ZMod l) H]
    [Module.Finite (ZMod l) H] (c : ℕ) (hc : Module.finrank (ZMod l) H < c) (T : AddMonoid.End H) :
    (T ^ l ^ c.factorial - T) ^ c = 0 := by
  let φ : AddMonoid.End H →+* Module.End (ZMod l) H :=
    { toFun := fun f => AddMonoidHom.toZModLinearMap l f
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply AddMonoidHom.toZModLinearMap_injective l
  have := endo_nil c hc (φ T)
  change φ _ = φ 0
  rw [map_zero, map_pow, map_sub, map_pow]
  exact this

theorem lin_end (l : ℕ) [hl : Fact l.Prime] (H : Type) [AddCommGroup H] [Finite H] (c : ℕ)
    (hk : ∀ h : H, l • h = 0) (hc : Nat.card H ≤ c) (T : AddMonoid.End H) :
    (T ^ l ^ c.factorial - T) ^ c = 0 := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  let _ : Module (ZMod l) H := AddCommGroup.zmodModule hk
  let _ : Fintype H := Fintype.ofFinite H
  have : Module.Finite (ZMod l) H := Module.Finite.of_finite
  have hcard : Nat.card H = l ^ Module.finrank (ZMod l) H := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod l), ZMod.card]
  exact @add_nil l hl H _ _ this c (lt_of_lt_of_le (Nat.lt_pow_self hl.out.one_lt) (by rw [← hcard]; exact hc)) T

end IntegralDuality.FiniteGroupEndomorphismPower
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace HeckeFinitenessDatum

structure NormalLevelGroupDatum : Type 1 where
  Γ : Type
  𝒢 : Type
  Y : Type
  [gΓ : Group Γ]
  [g𝒢 : Group 𝒢]
  [mY : MulAction Γ Y]
  ι : Γ →* 𝒢
  K : Subgroup 𝒢
  Kp : Subgroup 𝒢
  K' : Subgroup 𝒢
  Γ' : Subgroup Γ
  e : 𝒢 →* 𝒢
  𝒮 : InvariantDownwardFamily Γ Y
  D : ℕ
  sp : SPartProjection ι K Kp Γ' e
  wa : ∀ g, ∃ γ, e (ι γ * g) ∈ K
  geo : HasGeo (ι.comp Γ'.subtype) Kp (𝒮.comap Γ'.subtype id fun _ _ => rfl) D
  ne : Nonempty Y
  le : K' ≤ K
  nrm : (K'.subgroupOf K).Normal
  fi : K'.relIndex K ≠ 0
  ker : ∀ k ∈ K, e k = 1 → k ∈ K'
  Γ₂ : Subgroup Γ'
  mem₂ : ∀ γ : Γ', γ ∈ Γ₂ ↔ e (ι γ) ∈ K'
  geo₂ : HasGeo ((ι.comp Γ'.subtype).comp Γ₂.subtype) Kp
    ((𝒮.comap Γ'.subtype id fun _ _ => rfl).comap Γ₂.subtype id fun _ _ => rfl) D
attribute [instance] NormalLevelGroupDatum.gΓ NormalLevelGroupDatum.g𝒢 NormalLevelGroupDatum.mY

def KerSh {𝒢 Λ M : Type} [Group 𝒢] [CommRing Λ] [AddCommGroup M] [Module Λ M] (e : 𝒢 →* 𝒢) (K : Subgroup 𝒢)
    (Z : 𝒢 →₀ Module.End Λ M) : Prop :=
  ∃ s : Finset 𝒢, (∀ h ∈ s, e h = 1) ∧ (∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ K → h = h') ∧
    (∀ k ∈ K, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ K) ∧ Z = ∑ h ∈ s, Finsupp.single h 1

def TorsionEndomorphismNilpotence : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [AddCommGroup H] [Finite H] (c : ℕ),
  (∀ h : H, l • h = 0) → Nat.card H ≤ c → ∀ T : AddMonoid.End H, (T ^ l ^ c.factorial - T) ^ c = 0

def TrB : Prop := ∀ (l : ℕ) [Fact l.Prime] (G : NormalLevelGroupDatum), ∃ f > 0, ∀ (Λ M : Type) [CommRing Λ] [AddCommGroup M] [Module Λ M]
  (κ : Representation Λ G.K M), Finite M → (∀ m : M, l • m = 0) → (∀ k : G.K, G.e k.1 = 1 → κ k = 1) →
  (∀ k : G.K, k.1 ∈ G.K' → ∃ m : ℕ, κ k ^ l ^ m = 1) → ∃ e₀ : ℕ,
  ∀ (T : Type) [CommRing T] [Algebra Λ T] (𝓜 : Rep.{0} T G.Γ) (ev : 𝓜.V →+ (G.𝒢 → M)) (t : T)
    (Z : G.𝒢 →₀ Module.End Λ M), AutomorphicCohomology.IsInducedFunctionModule G.ι G.K κ 𝓜 ev → AutomorphicCohomology.KerOp 𝓜 ev t Z → KerSh G.e G.K Z →
    ∀ j (v : Classicality.ComplexCohomology (Classicality.cyC (InvariantDownwardFamily.all : InvariantDownwardFamily G.Γ G.Y) InvariantDownwardFamily.emp 𝓜) j), (t ^ l ^ f - t) ^ e₀ • v = 0

def PrincipalCongruenceImageIsPGroup : Prop := ∀ (L : Fld) [NumberField L] (l : ℕ) [Fact l.Prime] (w : Pl L) (d : ℕ), (l : 𝓞 L) ∈ w.asIdeal →
  ∀ (G : Type) [Group G] [Finite G] (φ : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d 1 →* G), IsPGroup l φ.range

def CohomologyIdentification : Prop := Classicality.T.SmFin → PrincipalCongruenceImageIsPGroup → ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L]
  (J₀ : LvJ L Rank.r), ∃ G : NormalLevelGroupDatum, ∀ (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)]
    (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : Classicality.GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L))
    (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool),
    0 < Rank.r → X.Ok J₀ → Classicality.GeneralLinearGlobalData 𝒬 J₀ ix → IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n, Λ.κ n = 0 ∨ (l : OE E) ^ n ∈ X.I ^ Λ.κ n) → ∀ x, Classicality.RootHeckeOperators X ix x →
    ∀ a : FiniteCoefficientModule (OE E) X.PG.Δ, (∀ v : a.X, X.ϖ • v = 0) → (∀ v : a.X, l • v = 0) ∧
    ∃ κ : Representation (OE E) G.K a.X, (∀ k : G.K, G.e k.1 = 1 → κ k = 1) ∧
      (∀ k : G.K, k.1 ∈ G.K' → ∃ m : ℕ, κ k ^ l ^ m = 1) ∧ ∀ᶠ n in (U : Filter ℕ),
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra (OE E) T) (𝓜 : Rep.{0} T G.Γ) (ev : 𝓜.V →+ (G.𝒢 → a.X)) (t : T)
        (Z : G.𝒢 →₀ Module.End (OE E) a.X), AutomorphicCohomology.IsInducedFunctionModule G.ι G.K κ 𝓜 ev ∧ AutomorphicCohomology.KerOp 𝓜 ev t Z ∧ KerSh G.e G.K Z ∧
        ∀ j, ∃ β : Classicality.ComplexCohomology (Classicality.cyC (Y := Classicality.GLLines L Rank.r) InvariantDownwardFamily.all InvariantDownwardFamily.emp (Classicality.indRep X.PG (X.Pk.𝒟.F n) a)) j ≃+
          Classicality.ComplexCohomology (Classicality.cyC (InvariantDownwardFamily.all : InvariantDownwardFamily G.Γ G.Y) InvariantDownwardFamily.emp 𝓜) j, ∀ v, β (x n • v) = t • β v

theorem tr_poly {R S A B : Type} [CommRing R] [CommRing S] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B]
    (β : A ≃+ B) (r : R) (s : S) (h : ∀ v, β (r • v) = s • β v) (N e : ℕ) (v : A) :
    β ((r ^ N - r) ^ e • v) = (s ^ N - s) ^ e • β v := by
  have hp : ∀ k : ℕ, ∀ v, β (r ^ k • v) = s ^ k • β v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih => intro v; rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, h]
  have hd : ∀ v, β ((r ^ N - r) • v) = (s ^ N - s) • β v := by
    intro v; rw [sub_smul, sub_smul, map_sub, hp, h]
  induction e generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, hd]

set_option maxHeartbeats 1000000 in
theorem hkFin_of (hsm : Classicality.T.SmFin) (hB : TrB) (hC : CohomologyIdentification) (hD : PrincipalCongruenceImageIsPGroup) : HeckeNilpotenceProperty.HeckeNilpotentOnFiniteModules := by
  unfold HeckeNilpotenceProperty.HeckeNilpotentOnFiniteModules
  intro _ l _ L _ _ J₀
  obtain ⟨G, hG⟩ := hC hsm hD l L J₀
  obtain ⟨f, hf, hfB⟩ := hB l G
  refine ⟨f, hf, ?_⟩
  intro E q U _ Λ 𝒬 X S ix hr hok hgl hgood hw hκ x hx a ha
  obtain ⟨hl, κ, h1, h2, hev⟩ := hG E q U Λ 𝒬 X S ix hr hok hgl hgood hw hκ x hx a ha
  obtain ⟨e₀, he₀⟩ := hfB (OE E) a.X κ a.fin hl h1 h2
  refine ⟨e₀, hev.mono fun n hn => ?_⟩
  obtain ⟨T, _, _, 𝓜, ev, t, Z, hI, hK, hZ, hβ⟩ := hn
  intro j v
  obtain ⟨β, hβ⟩ := hβ j
  have h2 := he₀ T 𝓜 ev t Z hI hK hZ j (β v)
  have h3 := tr_poly β (x n) t hβ (l ^ f) e₀ v
  rw [h2] at h3
  have h4 : (x ^ l ^ f - x) n = x n ^ l ^ f - x n := by rw [Pi.sub_apply, Pi.pow_apply]
  rw [h4]
  exact β.injective (h3.trans (map_zero β).symm)

end HeckeFinitenessDatum
end IntegralDuality
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
noncomputable section
namespace IntegralDuality
namespace DeepCongruenceKernel

section cong
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cong_pows {m : ℕ} {g : Matrix ι ι (Fv F v)} (hg : SymplecticTransfer.Cong v m g) : ∀ i : ℕ, SymplecticTransfer.Cong v m (g ^ i)
  | 0 => by rw [pow_zero]; exact SymplecticTransfer.Cong.one m
  | i + 1 => by rw [pow_succ]; exact (cong_pows hg i).mul hg

theorem cong_pow_l {l m : ℕ} (hl : ‖(l : Fv F v)‖ ≤ (SymplecticTransfer.qv v)⁻¹) (hm : 1 ≤ m) {g : Matrix ι ι (Fv F v)}
    (hg : SymplecticTransfer.Cong v m g) : SymplecticTransfer.Cong v (m + 1) (g ^ l) := by
  have hq0 := SymplecticTransfer.inv_residueCard_pos₂ v
  have hq1 := SymplecticTransfer.inv_residueCard_lt_one₂ v
  have hr0 : 0 ≤ (SymplecticTransfer.qv v)⁻¹ ^ m := (pow_pos hq0 m).le
  have hrq : (SymplecticTransfer.qv v)⁻¹ ^ m ≤ (SymplecticTransfer.qv v)⁻¹ := by
    simpa using pow_le_pow_of_le_one hq0.le hq1.le hm
  have hs : ∑ i ∈ Finset.range l, g ^ i = ∑ i ∈ Finset.range l, (g ^ i - 1) + l • (1 : Matrix ι ι (Fv F v)) := by
    rw [Finset.sum_sub_distrib]; simp
  have key : g ^ l - 1 = (∑ i ∈ Finset.range l, (g ^ i - 1)) * (g - 1) + l • (g - 1) := by
    rw [← geom_sum_mul, hs, add_mul, smul_mul_assoc, one_mul]
  have hY : ∀ a b, ‖(∑ i ∈ Finset.range l, (g ^ i - 1)) a b‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m := fun a b => by
    rw [Matrix.sum_apply]
    exact SymplecticTransfer.norm_sum_le_of_le_local _ _ hr0 fun i _ => cong_pows hg i a b
  intro a b
  rw [key, Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, pow_succ]
  refine SymplecticTransfer.norm_add_le_of_le_local ?_ ?_
  · exact (SymplecticTransfer.norm_mul_entry_le_nonarchimedean hr0 hr0 hY hg a b).trans (mul_le_mul_of_nonneg_left hrq hr0)
  · rw [norm_mul, mul_comm]
    exact mul_le_mul (hg a b) hl (norm_nonneg _) hr0

variable {d : ℕ}

theorem pow_prime_mem_principalCongruence_succ {l m : ℕ} (hl : ‖(l : Fv F v)‖ ≤ (SymplecticTransfer.qv v)⁻¹) (hm : 1 ≤ m) {g : GL (Fin d) (Fv F v)}
    (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v d m) : g ^ l ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v d (m + 1) := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (by omega)] at *
  rw [Units.val_pow_eq_pow_val]
  exact cong_pow_l hl hm hg

theorem pow_prime_pow_mem_congruenceSubgroup {l : ℕ} (hl : ‖(l : Fv F v)‖ ≤ (SymplecticTransfer.qv v)⁻¹) {g : GL (Fin d) (Fv F v)}
    (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v d 1) : ∀ k : ℕ, g ^ l ^ k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v d (k + 1)
  | 0 => by simpa using hg
  | k + 1 => by rw [pow_succ, pow_mul]; exact pow_prime_mem_principalCongruence_succ hl (by omega) (pow_prime_pow_mem_congruenceSubgroup hl hg k)

theorem norm_l_le {l : ℕ} (hw : (l : 𝓞 F) ∈ v.asIdeal) : ‖(l : Fv F v)‖ ≤ (SymplecticTransfer.qv v)⁻¹ := by
  rw [← SymplecticTransfer.norm_lt_one_iff]
  have h := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) (l : 𝓞 F)).2 hw
  simpa using h

end cong

theorem dvd_of_nrm {L : Fld} [NumberField L] {w : Pl L} {l : ℕ} (hl : (l : Fv L w) ≠ 0) (m : ℕ)
    (y : w.adicCompletionIntegers L) (h : ‖(y : Fv L w)‖ ≤ ‖(l : Fv L w)‖ ^ m) :
    (l : w.adicCompletionIntegers L) ^ m ∣ y := by
  have hp : (l : Fv L w) ^ m ≠ 0 := pow_ne_zero m hl
  have hz : (y : Fv L w) / (l : Fv L w) ^ m ∈ w.adicCompletionIntegers L := by
    rw [SymplecticTransfer.mem_int_iff, norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity)
  refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
  show (y : Fv L w) = (((l : w.adicCompletionIntegers L) ^ m : w.adicCompletionIntegers L) : Fv L w) *
    ((y : Fv L w) / (l : Fv L w) ^ m)
  rw [show (((l : w.adicCompletionIntegers L) ^ m : w.adicCompletionIntegers L) : Fv L w) = (l : Fv L w) ^ m by simp,
    mul_div_cancel₀ _ hp]

theorem integralGLInclusion_sub_one_apply {L : Fld} [NumberField L] {w : Pl L} {N : ℕ} (g : GL (Fin N) (w.adicCompletionIntegers L)) (i k) :
    ((CompletedIntegersAdicComplete.integralGLInclusion w N g).val - 1) i k = (((g.val - 1) i k : w.adicCompletionIntegers L) : Fv L w) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, CompletedIntegersAdicComplete.integralGLInclusion_val, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem deep_ker (sm : Classicality.T.SmFin) {L : Fld} [NumberField L] {w : Pl L} {d l : ℕ} (hl : l.Prime)
    (hw : (l : 𝓞 L) ∈ w.asIdeal) {G : Type} [Group G] [Finite G] (φ : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d 1 →* G) :
    ∃ M, ∀ x (hx : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d 1), x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d M → φ ⟨x, hx⟩ = 1 := by
  set B := φ.ker.map (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d 1).subtype
  have hBA : B.relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d 1) ≠ 0 := by
    have e : B.subgroupOf (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d 1) = φ.ker := by
      ext a
      rw [Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨b, hb, e⟩
        rwa [← Subtype.ext e]
      · intro h; exact ⟨a, h, rfl⟩
    rw [Subgroup.relIndex, e]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hAK : (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d 1).relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin d)) ≠ 0 := by
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact Subgroup.FiniteIndex.index_ne_zero
  have hBK : B.relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin d)) ≠ 0 := Subgroup.relIndex_ne_zero_trans hBA hAK
  have hrg : (CompletedIntegersAdicComplete.integralGLInclusion w d).range ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin d) := by
    rintro _ ⟨g, rfl⟩; exact CompletedIntegersAdicComplete.integralGLInclusion_mem_integralGL g
  have hH : (B.comap (CompletedIntegersAdicComplete.integralGLInclusion w d)).relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right, Subgroup.index_comap]
    exact fun h => hBK (Subgroup.relIndex_eq_zero_of_le_right hrg h)
  have hl0 : (l : Fv L w) ≠ 0 := by exact_mod_cast hl.ne_zero
  obtain ⟨m, hm⟩ := sm (w.adicCompletionIntegers L) (Fin d) l ⊤ (B.comap (CompletedIntegersAdicComplete.integralGLInclusion w d)) hl
    (CompletedIntegersAdicComplete.isAdicComplete_adicCompletionIntegers₂ w l hw hl.ne_zero) (fun _ _ => trivial) hH
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 hl0) m) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
  refine ⟨M, fun x hx hxM => ?_⟩
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff] at hxM
  obtain ⟨g, rfl⟩ := CompletedIntegersAdicComplete.exists_integralGLInclusion_eq hxM.1
  have hc := hxM.2
  obtain ⟨a, ha, e⟩ := hm g fun i k => dvd_of_nrm hl0 m _
    (by rw [← integralGLInclusion_sub_one_apply]; exact (hc i k).trans hM.le)
  have e' : a = ⟨_, hx⟩ := Subtype.ext e
  rw [← e']; exact ha

end DeepCongruenceKernel

theorem principalCongruenceImageIsPGroup_of (hsm : Classicality.T.SmFin) : HeckeFinitenessDatum.PrincipalCongruenceImageIsPGroup := by
  intro L _ l hlp w d hw G _ _ φ
  have hl := hlp.out
  obtain ⟨M, hM⟩ := DeepCongruenceKernel.deep_ker hsm hl hw φ
  rintro ⟨_, x, rfl⟩
  refine ⟨M, Subtype.ext ?_⟩
  have hp : (x ^ l ^ M).1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w d M := by
    rw [Subgroup.coe_pow]
    have h2 := DeepCongruenceKernel.pow_prime_pow_mem_congruenceSubgroup (DeepCongruenceKernel.norm_l_le hw) x.2 M
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at h2 ⊢
    exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ M) h2
  have h1 := hM _ (x ^ l ^ M).2 hp
  simp only [Subtype.coe_eta] at h1
  simpa [map_pow] using h1

end IntegralDuality

end
end
section

open CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace KernelIdealTransfer
variable {Λ 𝒢 : Type} [CommRing Λ] [Group 𝒢]

def zKer (Λ : Type) [CommRing Λ] (s : Finset 𝒢) : MonoidAlgebra Λ 𝒢 := ∑ h ∈ s, MonoidAlgebra.single h 1

theorem sub_mem_ideal (Kp : Subgroup 𝒢) (g k : 𝒢) (hk : k ∈ Kp) :
    MonoidAlgebra.single (g * k) (1 : Λ) - MonoidAlgebra.single g 1 ∈ (ArithmeticGroupCohomology.Level.triv Λ Kp).ideal := by
  have h1 : MonoidAlgebra.single k (1 : Λ) - MonoidAlgebra.single 1 ((ArithmeticGroupCohomology.Level.triv Λ Kp).χ ⟨k, hk⟩).val ∈
      (ArithmeticGroupCohomology.Level.triv Λ Kp).ideal := Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  have hχ : ((ArithmeticGroupCohomology.Level.triv Λ Kp).χ ⟨k, hk⟩).val = (1 : Λ) := rfl
  rw [hχ] at h1
  have h2 := (ArithmeticGroupCohomology.Level.triv Λ Kp).ideal.mul_mem_left (MonoidAlgebra.single g 1) h1
  simpa [ArithmeticGroupCohomology.Level.triv, mul_sub, MonoidAlgebra.single_mul_single, MonoidHom.one_apply, Units.val_one] using h2

theorem zKer_mem_hecke (Kp : Subgroup 𝒢) (s : Finset 𝒢) (H1 : ∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ Kp → h = h')
    (H2 : ∀ k ∈ Kp, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ Kp) : zKer Λ s ∈ (ArithmeticGroupCohomology.Level.triv Λ Kp).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have H2' : ∀ h, ∃ h', h ∈ s → h' ∈ s ∧ (k.1 * h)⁻¹ * h' ∈ Kp := fun h => by
      by_cases hh : h ∈ s
      · obtain ⟨h', hh', hx⟩ := H2 k.1 k.2 h hh; exact ⟨h', fun _ => ⟨hh', hx⟩⟩
      · exact ⟨h, fun c => absurd c hh⟩
    choose σ hσ using H2'
    have hinj : ∀ a₁ (h₁ : a₁ ∈ s) a₂ (h₂ : a₂ ∈ s), σ a₁ = σ a₂ → a₁ = a₂ := by
      intro a₁ h₁ a₂ h₂ he
      refine H1 a₁ h₁ a₂ h₂ ?_
      have := Kp.mul_mem ((hσ a₁ h₁).2) (Kp.inv_mem ((hσ a₂ h₂).2))
      rw [he] at this
      convert this using 1
      group
    have hsum : ∑ h ∈ s, MonoidAlgebra.single (σ h) (1 : Λ) = ∑ h ∈ s, MonoidAlgebra.single h 1 := by
      refine Finset.sum_bij (fun a _ => σ a) (fun a ha => (hσ a ha).1) (fun a₁ h₁ a₂ h₂ => hinj a₁ h₁ a₂ h₂) ?_
        (fun _ _ => rfl)
      intro b hb
      obtain ⟨a, ha, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun a _ => σ a) (fun a ha => (hσ a ha).1)
        (fun a₁ a₂ h₁ h₂ => hinj a₁ h₁ a₂ h₂) le_rfl b hb
      exact ⟨a, ha, hab.symm⟩
    have hexp : (MonoidAlgebra.single k.1 (1 : Λ) - MonoidAlgebra.single 1 ((ArithmeticGroupCohomology.Level.triv Λ Kp).χ k).val) * zKer Λ s =
        ∑ h ∈ s, (MonoidAlgebra.single (k.1 * h) (1 : Λ) - MonoidAlgebra.single (σ h) 1) := by
      have hχ : ((ArithmeticGroupCohomology.Level.triv Λ Kp).χ k).val = (1 : Λ) := rfl
      rw [hχ, Finset.sum_sub_distrib, hsum, zKer, sub_mul, Finset.mul_sum, Finset.mul_sum]
      simp [MonoidAlgebra.single_mul_single]
    rw [hexp]
    refine Ideal.sum_mem _ fun h hh => ?_
    have := sub_mem_ideal (Λ := Λ) Kp (k.1 * h) _ (hσ h hh).2
    rw [mul_inv_cancel_left] at this
    have := (ArithmeticGroupCohomology.Level.triv Λ Kp).ideal.neg_mem this
    rwa [neg_sub] at this
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hx

def zKerPolynomialAction (Kp : Subgroup 𝒢) (s : Finset 𝒢) (hz : zKer Λ s ∈ (ArithmeticGroupCohomology.Level.triv Λ Kp).hecke) :
    (ArithmeticGroupCohomology.Level.triv Λ Kp).Act (Polynomial Λ) where
  op p := Polynomial.aeval (zKer Λ s) p
  mem p := Algebra.adjoin_le (Set.singleton_subset_iff.2 hz) (Polynomial.aeval_mem_adjoin_singleton Λ (zKer Λ s))
  add s t := by simp
  mul s t := by simp
  alg s := by simp

theorem zKerPolynomialAction_op (Kp : Subgroup 𝒢) (s : Finset 𝒢) (hz : zKer Λ s ∈ (ArithmeticGroupCohomology.Level.triv Λ Kp).hecke) (p : Polynomial Λ) :
    (zKerPolynomialAction Kp s hz).op p = Polynomial.aeval (zKer Λ s) p := rfl

theorem kernelSet_conditions_of_sPart {Γ : Type} [Group Γ] {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢}
    (hS : SPartProjection ι K Kp Γ' e) {s : Finset 𝒢} (he : ∀ h ∈ s, e h = 1) (H1 : ∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ K → h = h')
    (H2 : ∀ k ∈ K, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ K) :
    (∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ Kp → h = h') ∧ (∀ k ∈ Kp, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ Kp) := by
  have hKKp : ∀ x ∈ K, x ∈ Kp := fun x hx => (hS.memP x).2 (K.mul_mem (K.inv_mem (hS.eK x hx)) hx)
  refine ⟨fun h hh h' hh' hp => H1 h hh h' hh' ?_, fun k hk h hh => ?_⟩
  · have := (hS.memP _).1 hp
    simpa [he h hh, he h' hh'] using this
  · set k' := (e k)⁻¹ * k with hk'
    have hk'K : k' ∈ K := (hS.memP k).1 hk
    obtain ⟨h', hh', hx⟩ := H2 k' hk'K h hh
    refine ⟨h', hh', ?_⟩
    have hcomm : e k⁻¹ * h' = h' * e k⁻¹ := hS.comm k⁻¹ h' (he h' hh')
    have heq : (k * h)⁻¹ * h' = ((k' * h)⁻¹ * h') * (e k)⁻¹ := by
      rw [← map_inv, mul_assoc, ← hcomm, hk']
      simp only [map_inv]
      group
    have hek : (e k)⁻¹ ∈ Kp := (hS.memP _).2 (by rw [map_inv, hS.idem, inv_inv, mul_inv_cancel]; exact K.one_mem)
    rw [heq]
    exact Kp.mul_mem (hKKp _ hx) hek

open HeckeFinitenessDatum


abbrev sPartPullbackRep (G : NormalLevelGroupDatum) {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] (κ : Representation Λ G.K M) :
    Representation Λ G.Γ' M := κ.comp (ExactSequenceFiniteness.sPartHom G.sp)

theorem finsupp_sum_sh {𝒢 Λ M : Type} [Group 𝒢] [CommRing Λ] [AddCommGroup M] [Module Λ M] (s : Finset 𝒢)
    (u : 𝒢 → M) : (∑ h ∈ s, Finsupp.single h (1 : Module.End Λ M)).sum (fun h A => A (u h)) = ∑ h ∈ s, u h := by
  rw [← Finsupp.sum_finset_sum_index (fun _ => by simp) (fun _ _ _ => by simp)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  rfl

theorem transfer (hK : AutomorphicCohomology.ShK) (hC : Cmp) (G : NormalLevelGroupDatum) {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (κ : Representation Λ G.K M) (hκ : ∀ k : G.K, G.e k.1 = 1 → κ k = 1) {T : Type} [CommRing T] [Algebra Λ T]
    (𝓜 : Rep.{0} T G.Γ) (ev : 𝓜.V →+ (G.𝒢 → M)) (t : T) (Z : G.𝒢 →₀ Module.End Λ M) (hI : AutomorphicCohomology.IsInducedFunctionModule G.ι G.K κ 𝓜 ev)
    (hKer : AutomorphicCohomology.KerOp 𝓜 ev t Z) (hZ : KerSh G.e G.K Z) :
    ∃ (s : Finset G.𝒢) (H1 : ∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ G.Kp → h = h')
      (H2 : ∀ k ∈ G.Kp, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ G.Kp), ∀ j,
      ∃ E : ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily G.Γ G.Y) InvariantDownwardFamily.emp 𝓜) j ≃+
        AutomorphicCohomology.coefficientCohomology (zKerPolynomialAction G.Kp s (zKer_mem_hecke (Λ := Λ) G.Kp s H1 H2)) (sPartPullbackRep G κ) (G.ι.comp G.Γ'.subtype) j,
        ∀ v, E (t • v) = (Polynomial.X : Polynomial Λ) • E v := by
  obtain ⟨s, he, H1, H2, rfl⟩ := hZ
  obtain ⟨H1', H2'⟩ := kernelSet_conditions_of_sPart G.sp he H1 H2
  have hz := zKer_mem_hecke (Λ := Λ) G.Kp s H1' H2'
  refine ⟨s, H1', H2', fun j => ?_⟩
  obtain ⟨b, hbv, hb⟩ := hK Λ T (Polynomial Λ) G.Γ G.𝒢 M G.Y G.ι G.K G.Kp G.Γ' G.e κ 𝓜 ev (zKerPolynomialAction G.Kp s hz) (sPartPullbackRep G κ)
    G.𝒮 G.sp G.wa hI hκ (fun γ h => rfl)
  obtain ⟨β, -, hβ⟩ := (hb j).1
  have htb : ∀ x, b (t • x) = (Polynomial.X : Polynomial Λ) • b x := fun x => ArithmeticGroupCohomology.Fn.ext fun g => by
    rw [hbv, hKer, finsupp_sum_sh, ArithmeticGroupCohomology.Fn.smul_val, zKerPolynomialAction_op, Polynomial.aeval_X, zKer, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [ArithmeticGroupCohomology.transl_single, one_smul, hbv, map_mul, he h hh, mul_one, mul_assoc]
  have hbij := hC G.Γ G.Y T InvariantDownwardFamily.all InvariantDownwardFamily.all 𝓜 G.ne j
  let e1 : ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily G.Γ G.Y) InvariantDownwardFamily.emp 𝓜) j ≃ₗ[T] groupCohomology 𝓜 j :=
    (hcRel InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜 j).trans (LinearEquiv.ofBijective _ hbij).symm
  refine ⟨e1.toAddEquiv.trans β, fun v => ?_⟩
  exact (congrArg β (e1.map_smul t v)).trans (hβ t _ htb _)

end KernelIdealTransfer
end IntegralDuality
end
end
section

namespace IntegralDuality

theorem torsionEndomorphismNilpotence_holds : IntegralDuality.HeckeFinitenessDatum.TorsionEndomorphismNilpotence :=
  fun l _ H _ _ c hk hc T => IntegralDuality.FiniteGroupEndomorphismPower.lin_end l H c hk hc T

end IntegralDuality

end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace NormalFiniteIndexLevel

def levelOneCongruenceSubgroup (L : Fld) [NumberField L] (m l : ℕ) (J : LvJ L m) : Subgroup (GLa L m) :=
  prodGL J ⊓ ⨅ w ∈ UnitaryTraceFormula.ovP L l, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1).comap (localComponentGL w)

def LevelNormalFiniteIndex : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (J : LvJ L m) (S : Finset (Pl L)),
  0 < m → IsHyperspecialOutsideLevel l J S → ((levelOneCongruenceSubgroup L m l J).subgroupOf (prodGL J)).Normal ∧ (levelOneCongruenceSubgroup L m l J).relIndex (prodGL J) ≠ 0

def KpL : Prop := HeckeFinitenessDatum.PrincipalCongruenceImageIsPGroup → ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (J : LvJ L m)
  (S : Finset (Pl L)), 0 < m → IsHyperspecialOutsideLevel l J S → ∀ (G : Type) [Group G] [Finite G] (φ : prodGL J →* G),
  (∀ k : prodGL J, (∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w k.1 = 1) → φ k = 1) → ∀ k : prodGL J, k.1 ∈ levelOneCongruenceSubgroup L m l J → ∃ e : ℕ, φ k ^ l ^ e = 1

def OpE : Prop := TwistedLatticeFiltration.OcE → ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r)
  (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : Classicality.AuxiliaryLocalData L l q U)
  (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : Classicality.GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool),
  0 < Rank.r → X.Ok J₀ → Classicality.GeneralLinearGlobalData 𝒬 J₀ ix → IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
  ∀ (M : ModuleCat.{0} (OE E)), Finite M → (∀ v : M, X.ϖ • v = 0) → ∀ n, 1 ≤ n → ∀ (i : Fin q) (k : ℕ) (y : 𝒬.WeylInvariantLevelRing X.I n),
  𝒬.IsElementarySymmetricInvariant X.I n i k y → ∃ s : Finset (GLa L Rank.r), (∀ h ∈ s, ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w h = 1) ∧
    (∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ prodGL J₀ → h = h') ∧ (∀ k ∈ prodGL J₀, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ prodGL J₀) ∧
    ∀ (v : ((X.Pk.𝒟.F n).obj M).V) (z : Classicality.AdelicGLBiSet L Rank.r), X.Pk.g n M (y • v) z = ∑ h ∈ s, X.Pk.g n M v (h⁻¹ • z)

def OpT : Prop := LevelLemmaSplit.OperatorActsAsMultiset → ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r)
  (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : Classicality.AuxiliaryLocalData L l q U)
  (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : Classicality.GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool),
  0 < Rank.r → X.Ok J₀ → Classicality.GeneralLinearGlobalData 𝒬 J₀ ix → IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
  ∀ (M : ModuleCat.{0} (OE E)), Finite M → (∀ v : M, X.ϖ • v = 0) → ∀ n, 1 ≤ n → ∀ (j : 𝒬.I n) (w : Pl L) (k : ℕ),
  ix n j = (w, k, true) → 0 < k → ∃ s : Finset (GLa L Rank.r), (∀ h ∈ s, ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w h = 1) ∧
    (∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ prodGL J₀ → h = h') ∧ (∀ k ∈ prodGL J₀, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ prodGL J₀) ∧
    ∀ (v : ((X.Pk.𝒟.F n).obj M).V) (z : Classicality.AdelicGLBiSet L Rank.r),
      X.Pk.g n M (𝒬.tW X.I n (MvPolynomial.X j) • v) z = ∑ h ∈ s, X.Pk.g n M v (h⁻¹ • z)

def principalCongruenceArithmeticSubgroup (L : Fld) [NumberField L] (m l : ℕ) (J : LvJ L m) : Subgroup (NormFunctor.levelArithmeticSubgroup l J) :=
  ⨅ w ∈ UnitaryTraceFormula.ovP L l, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1).comap ((localComponentGL w).comp ((ArithmeticGroupCohomology.rationalToAdelicGL₅ L m).comp (NormFunctor.levelArithmeticSubgroup l J).subtype))

def GeoSub : Prop := ∀ (Γ 𝒢 Y : Type) [Group Γ] [Group 𝒢] [MulAction Γ Y] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (𝒮 : InvariantDownwardFamily Γ Y)
  (n : ℕ) (Γ₂ : Subgroup Γ), HasGeo ι K 𝒮 n → Γ₂.FiniteIndex → HasGeo (ι.comp Γ₂.subtype) K (𝒮.comap Γ₂.subtype id fun _ _ => rfl) n

def GroupDatumNonempty : Prop := Nonempty HeckeFinitenessDatum.NormalLevelGroupDatum

end NormalFiniteIndexLevel
end IntegralDuality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL prodGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open IntegralDuality.NormalFiniteIndexLevel (levelOneCongruenceSubgroup)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace InducedPermutationAction

section induced
variable {K G : Type} [Group K] [Group G] (H : Subgroup K) (ψ : H →* G)

abbrev IndF : Type := {f : K → G // ∀ (y : K) (h : H), f (y * h) = f y * ψ h}

def leftTranslateInduced (x : K) (f : IndF H ψ) : IndF H ψ := ⟨fun y => f.1 (x⁻¹ * y), fun y h => by show f.1 _ = f.1 _ * _; rw [← mul_assoc]; exact f.2 _ h⟩

theorem leftTranslateInduced_mul (x x' : K) (f : IndF H ψ) : leftTranslateInduced H ψ (x * x') f = leftTranslateInduced H ψ x (leftTranslateInduced H ψ x' f) :=
  Subtype.ext (funext fun y => by simp [leftTranslateInduced, mul_assoc])

theorem leftTranslateInduced_one (f : IndF H ψ) : leftTranslateInduced H ψ 1 f = f := Subtype.ext (funext fun y => by simp [leftTranslateInduced])

def inducedPermutationRep : K →* Equiv.Perm (IndF H ψ) where
  toFun x := ⟨leftTranslateInduced H ψ x, leftTranslateInduced H ψ x⁻¹, fun f => by rw [← leftTranslateInduced_mul, inv_mul_cancel, leftTranslateInduced_one],
    fun f => by rw [← leftTranslateInduced_mul, mul_inv_cancel, leftTranslateInduced_one]⟩
  map_one' := Equiv.ext fun f => leftTranslateInduced_one H ψ f
  map_mul' x x' := Equiv.ext fun f => leftTranslateInduced_mul H ψ x x' f

theorem out_mem (y : K) : ((QuotientGroup.mk y : K ⧸ H).out)⁻¹ * y ∈ H := by
  have : (QuotientGroup.mk ((QuotientGroup.mk y : K ⧸ H).out) : K ⧸ H) = QuotientGroup.mk y := by simp
  exact QuotientGroup.eq.1 this

def fBase : IndF H ψ := ⟨fun y => ψ ⟨_, out_mem H y⟩, fun y h => by
  rw [← map_mul]; show ψ _ = ψ _; congr 1; apply Subtype.ext
  have : (QuotientGroup.mk (y * h) : K ⧸ H) = QuotientGroup.mk y := QuotientGroup.eq.2 (by simp)
  simp only [Subgroup.coe_mul, this, mul_assoc]⟩

theorem ind_fin [Finite G] [H.FiniteIndex] : Finite (IndF H ψ) := by
  have : Finite (K ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine Finite.of_injective (fun f : IndF H ψ => fun q : K ⧸ H => f.1 q.out) fun f g e => Subtype.ext (funext fun y => ?_)
  have e1 := congrFun e (QuotientGroup.mk y)
  have h1 := f.2 (QuotientGroup.mk y : K ⧸ H).out ⟨_, out_mem H y⟩
  have h2 := g.2 (QuotientGroup.mk y : K ⧸ H).out ⟨_, out_mem H y⟩
  simp only [mul_inv_cancel_left] at h1 h2
  rw [h1, h2]; simp only at e1; rw [e1]

theorem exists_pow_prime_pow_eq_one_of_finiteIndex [Finite G] [H.FiniteIndex] (l : ℕ)
    (hK : ∀ (G' : Type) [Group G'] [Finite G'] (χ : K →* G') (x : K), ∃ e : ℕ, χ x ^ l ^ e = 1)
    (h : H) : ∃ e : ℕ, ψ h ^ l ^ e = 1 := by
  have := ind_fin H ψ
  obtain ⟨e, he⟩ := hK _ (inducedPermutationRep H ψ) h
  refine ⟨e, ?_⟩
  rw [← map_pow] at he
  have h1 := congrArg (fun σ : Equiv.Perm (IndF H ψ) => (σ (fBase H ψ)).1 ((h : K) ^ l ^ e)) he
  simp only [Equiv.Perm.coe_one, id] at h1
  have h2 := (fBase H ψ).2 1 (h ^ l ^ e)
  simp only [one_mul, map_pow] at h2
  change (fBase H ψ).1 (((h : K) ^ l ^ e)⁻¹ * (h : K) ^ l ^ e) = _ at h1
  rw [inv_mul_cancel] at h1
  have h3 : (fBase H ψ).1 1 * ψ h ^ l ^ e = (fBase H ψ).1 1 * 1 := by rw [mul_one, ← h2]; simpa using h1.symm
  exact mul_left_cancel h3
end induced

section level
variable {L : Fld} [NumberField L] {m l : ℕ} {J : LvJ L m} {S : Finset (Pl L)}
theorem mem_principalLevelSubgroup {g : GLa L m} : g ∈ levelOneCongruenceSubgroup L m l J ↔ g ∈ prodGL J ∧ ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 := by
  simp [levelOneCongruenceSubgroup, Subgroup.mem_iInf]

theorem levelOne_eq_principalCongruenceSubgroupGL (w : Pl L) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) 1 := UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL 1

theorem j_le (hJ : IsHyperspecialOutsideLevel l J S) (w : Pl L) : J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := (hJ.lev.1 w).2

theorem principalLevelSubgroup_normal (hJ : IsHyperspecialOutsideLevel l J S) : ((levelOneCongruenceSubgroup L m l J).subgroupOf (prodGL J)).Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  rw [mem_principalLevelSubgroup] at hn ⊢
  refine ⟨mul_mem (mul_mem g.2 hn.1) (inv_mem g.2), fun w hw => ?_⟩
  have hg : localComponentGL w (g : GLa L m) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := j_le hJ w (NormFunctor.LocalComponentCommutation.mem_prod.1 g.2 w)
  have := SymplecticTransfer.principalCongruenceSubgroupGL_conj hg ((levelOne_eq_principalCongruenceSubgroupGL w) ▸ hn.2 w hw)
  rw [levelOne_eq_principalCongruenceSubgroupGL]
  simpa [map_mul, map_inv] using this⟩

theorem placesOver_finite₂ (hJ : IsHyperspecialOutsideLevel l J S) : (UnitaryTraceFormula.ovP L l).Finite := S.finite_toSet.subset fun w hw => hJ.ell w hw

theorem principalCongruence_comap_relIndex_ne_zero (hJ : IsHyperspecialOutsideLevel l J S) (w : Pl L) :
    ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1).comap (localComponentGL w)).relIndex (prodGL J) ≠ 0 := by
  rw [Subgroup.relIndex_comap, levelOne_eq_principalCongruenceSubgroupGL]
  have h0 : (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) 1).relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hle : (prodGL J).map (localComponentGL w) ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) :=
    Subgroup.map_le_iff_le_comap.2 fun g hg => Subgroup.mem_comap.2 (j_le hJ w (NormFunctor.LocalComponentCommutation.mem_prod.1 hg w))
  exact mt (Subgroup.relIndex_eq_zero_of_le_right hle) h0

theorem relIndex_kP_ne_zero (hJ : IsHyperspecialOutsideLevel l J S) : (levelOneCongruenceSubgroup L m l J).relIndex (prodGL J) ≠ 0 := by
  have := (placesOver_finite₂ hJ).to_subtype
  unfold levelOneCongruenceSubgroup
  rw [Subgroup.inf_relIndex_left, iInf_subtype']
  exact Subgroup.relIndex_iInf_ne_zero fun w => principalCongruence_comap_relIndex_ne_zero hJ w.1

variable [Fact l.Prime] {G : Type} [Group G] [Finite G]

theorem compactSpace_principalCongruence (w : Pl L) : CompactSpace (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1) :=
  isCompact_iff_compactSpace.1 ((levelOne_eq_principalCongruenceSubgroupGL w) ▸ SymplecticTransfer.principalCongruenceSubgroupGL_compact 1)

theorem finiteIndex_subgroupOf_principalCongruence (hJ : IsHyperspecialOutsideLevel l J S) (w : Pl L) : ((J w).subgroupOf (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1)).FiniteIndex := by
  have := compactSpace_principalCongruence (m := m) w
  have := Subgroup.quotient_finite_of_isOpen ((J w).subgroupOf (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1))
    ((hJ.lev.1 w).1.preimage continuous_subtype_val)
  exact Subgroup.finiteIndex_of_finite_quotient

def localCongruenceInclusion (w : Pl L) : (J w).subgroupOf (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1) →* prodGL J :=
  MonoidHom.codRestrict ((localToAdelicGL w).comp ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1).subtype.comp ((J w).subgroupOf (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1)).subtype))
    (prodGL J) fun h => NormFunctor.LocalComponentCommutation.loc_mem (Subgroup.mem_subgroupOf.1 h.2)

theorem exists_local_pow_prime_pow_eq_one (hD : HeckeFinitenessDatum.PrincipalCongruenceImageIsPGroup) (hJ : IsHyperspecialOutsideLevel l J S) (φ : prodGL J →* G) {w : Pl L} (hw : w ∈ UnitaryTraceFormula.ovP L l)
    {x : GL (Fin m) (Fv L w)} (hx : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1) (hxJ : x ∈ J w) :
    ∃ e : ℕ, φ ⟨localToAdelicGL w x, NormFunctor.LocalComponentCommutation.loc_mem hxJ⟩ ^ l ^ e = 1 := by
  have := finiteIndex_subgroupOf_principalCongruence hJ (m := m) w
  have hK : ∀ (G' : Type) [Group G'] [Finite G'] (χ : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 →* G') (y : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1),
      ∃ e : ℕ, χ y ^ l ^ e = 1 := fun G' _ _ χ y => by
    obtain ⟨e, he⟩ := hD L l w m hw G' χ ⟨χ y, y, rfl⟩
    exact ⟨e, by simpa using congrArg Subtype.val he⟩
  exact exists_pow_prime_pow_eq_one_of_finiteIndex ((J w).subgroupOf (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1)) (φ.comp (localCongruenceInclusion w)) l hK
    ⟨⟨x, hx⟩, Subgroup.mem_subgroupOf.2 hxJ⟩

theorem mul_pow_pow_add_eq_one_of_commute {a b : G} (hc : Commute a b) {e f : ℕ} (ha : a ^ l ^ e = 1) (hb : b ^ l ^ f = 1) :
    (a * b) ^ l ^ (e + f) = 1 := by
  rw [hc.mul_pow, pow_add, pow_mul, ha, one_pow, mul_comm (l ^ e), pow_mul, hb, one_pow, one_mul]

theorem exists_pow_prime_pow_eq_one_of_support (hD : HeckeFinitenessDatum.PrincipalCongruenceImageIsPGroup) (hJ : IsHyperspecialOutsideLevel l J S) (φ : prodGL J →* G)
    (hφ : ∀ k : prodGL J, (∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w k.1 = 1) → φ k = 1) (T : Finset (Pl L)) :
    ∀ k : prodGL J, (∀ w ∈ UnitaryTraceFormula.ovP L l, w ∉ T → localComponentGL w k.1 = 1) →
      (∀ w ∈ T, w ∈ UnitaryTraceFormula.ovP L l ∧ localComponentGL w k.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1) → ∃ e : ℕ, φ k ^ l ^ e = 1 := by
  induction T using Finset.induction_on with
  | empty => exact fun k h1 _ => ⟨0, by rw [hφ k fun w hw => h1 w hw (Finset.notMem_empty w)]; simp⟩
  | insert w T hwT ih =>
    intro k h1 h2
    obtain ⟨hw, hkw⟩ := h2 w (Finset.mem_insert_self w T)
    have hJw : localComponentGL w k.1 ∈ J w := NormFunctor.LocalComponentCommutation.mem_prod.1 k.2 w
    set a : prodGL J := ⟨localToAdelicGL w (localComponentGL w k.1), NormFunctor.LocalComponentCommutation.loc_mem hJw⟩ with ha
    obtain ⟨e, he⟩ := exists_local_pow_prime_pow_eq_one hD hJ φ hw hkw hJw
    have hca : ∀ v, v ≠ w → localComponentGL v (a⁻¹ * k).1 = localComponentGL v k.1 := fun v hv => by
      simp [a, NormFunctor.LocalComponentCommutation.cmp_loc_ne hv]
    have hcw : localComponentGL w (a⁻¹ * k).1 = 1 := by simp [a, NormFunctor.LocalComponentCommutation.cmp_loc]
    obtain ⟨f, hf⟩ := ih (a⁻¹ * k) (fun v hv hvT => by
        by_cases e : v = w
        · subst e; exact hcw
        · rw [hca v e]; exact h1 v hv fun h => (Finset.mem_insert.1 h).elim e hvT)
      (fun v hv => by
        have hvw : v ≠ w := fun e => hwT (e ▸ hv)
        rw [hca v hvw]; exact h2 v (Finset.mem_insert_of_mem hv))
    have hcomm : Commute a (a⁻¹ * k) := Subtype.ext (NormFunctor.LocalComponentCommutation.comm_of hcw (localComponentGL w k.1)).eq.symm
    have hk : k = a * (a⁻¹ * k) := by group
    rw [hk, map_mul]
    exact ⟨_, mul_pow_pow_add_eq_one_of_commute (hcomm.map φ) he hf⟩

theorem exists_pow_prime_pow_eq_one_of_principalLevel (hD : HeckeFinitenessDatum.PrincipalCongruenceImageIsPGroup) (hJ : IsHyperspecialOutsideLevel l J S) (φ : prodGL J →* G)
    (hφ : ∀ k : prodGL J, (∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w k.1 = 1) → φ k = 1) (k : prodGL J) (hk : k.1 ∈ levelOneCongruenceSubgroup L m l J) :
    ∃ e : ℕ, φ k ^ l ^ e = 1 :=
  exists_pow_prime_pow_eq_one_of_support hD hJ φ hφ (S.filter (· ∈ UnitaryTraceFormula.ovP L l)) k
    (fun w hw hwT => absurd (Finset.mem_filter.2 ⟨hJ.ell w hw, hw⟩) hwT)
    (fun w hw => ⟨(Finset.mem_filter.1 hw).2, (mem_principalLevelSubgroup.1 hk).2 w (Finset.mem_filter.1 hw).2⟩)
end level

end InducedPermutationAction
end IntegralDuality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality

theorem levelNormalFiniteIndex_holds : NormalFiniteIndexLevel.LevelNormalFiniteIndex := fun L _ _ m l _ J S hm hJ => ⟨InducedPermutationAction.principalLevelSubgroup_normal hJ, InducedPermutationAction.relIndex_kP_ne_zero hJ⟩

theorem kpL : NormalFiniteIndexLevel.KpL := fun hD L _ _ m l _ J S hm hJ G _ _ φ hφ k hk => InducedPermutationAction.exists_pow_prime_pow_eq_one_of_principalLevel hD hJ φ hφ k hk

end IntegralDuality

end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq localToAdelicGL localComponentGL prodGL transl)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace SphericalPrimePowerAnnihilation
set_option linter.unusedSectionVars false

theorem transl_multisetSum_one {𝒢 N : Type} [Group 𝒢] [AddCommGroup N] (X : Multiset 𝒢) (F : 𝒢 → N) :
    transl N (NormFunctor.opS ℤ X) F 1 = (X.map F).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [NormFunctor.opS]
  | cons a X ih =>
    rw [NormFunctor.opS, Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, Pi.add_apply,
      ArithmeticGroupCohomology.transl_single, one_smul, one_mul, Multiset.map_cons, Multiset.sum_cons, ← NormFunctor.opS, ih]

theorem sum_eq_of_ideal {𝒢 N : Type} [Group 𝒢] [AddCommGroup N] {K : Subgroup 𝒢} (F : 𝒢 → N)
    (hF : ∀ g, ∀ k ∈ K, F (g * k) = F g) {X Y : Multiset 𝒢}
    (h : NormFunctor.opS ℤ X - NormFunctor.opS ℤ Y ∈ (Level.triv ℤ K).ideal) : (X.map F).sum = (Y.map F).sum := by
  have hs : F ∈ (Level.triv ℤ K).sub N := fun k g => by
    rw [hF g k.1 k.2]; exact (one_smul ℤ (F g)).symm
  have := congrFun ((Level.triv ℤ K).mem_sub.1 hs _ h) 1
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, transl_multisetSum_one, transl_multisetSum_one, Pi.zero_apply, sub_eq_zero] at this
  exact this
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m : ℕ}

theorem loc_inj (w : Pl L) : Function.Injective (localToAdelicGL (ι := Fin m) w) :=
  Function.LeftInverse.injective (g := localComponentGL w) fun x => NormFunctor.LocalComponentCommutation.cmp_loc w x

def localCosetRepEmbedding (w : Pl L) : (GL (Fin m) (Fv L w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) ↪ GLa L m :=
  ⟨fun c => localToAdelicGL w c.out, (loc_inj w).comp Quotient.out_injective⟩

def sphericalCosetReps (m : ℕ) (w : Pl L) (k : ℕ) : Finset (GLa L m) :=
  (NormFunctor.LocalComponentCommutation.finite_orbit_integralGL_tk (m := m) w k).toFinset.map (localCosetRepEmbedding w)

theorem sphericalMultiset_eq_val (w : Pl L) (k : ℕ) : NormFunctor.sphX m w k = (sphericalCosetReps m w k).val := by
  rw [NormFunctor.sphX, dif_pos (NormFunctor.LocalComponentCommutation.finite_orbit_integralGL_tk w k), sphericalCosetReps, Finset.map_val]; rfl

theorem sum_sphericalCosetReps {N : Type} [AddCommMonoid N] (w : Pl L) (k : ℕ) (F : GLa L m → N) :
    ((NormFunctor.sphX m w k).map F).sum = ∑ h ∈ sphericalCosetReps m w k, F h := by
  rw [sphericalMultiset_eq_val, Finset.sum_eq_multiset_sum]

theorem mem_sphericalCosetReps {w : Pl L} {k : ℕ} {h : GLa L m} (hh : h ∈ sphericalCosetReps m w k) :
    ∃ c ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k : GL (Fin m) (Fv L w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)),
      h = localToAdelicGL w c.out := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hh
  exact ⟨c, (Set.Finite.mem_toFinset _).1 hc, rfl⟩

theorem sphericalCosetReps_component_eq_one {w : Pl L} {k : ℕ} {h : GLa L m} (hh : h ∈ sphericalCosetReps m w k) {w' : Pl L} (hw : w' ≠ w) :
    localComponentGL w' h = 1 := by
  obtain ⟨c, -, rfl⟩ := mem_sphericalCosetReps hh
  exact NormFunctor.LocalComponentCommutation.cmp_loc_ne hw _

theorem mem_prod {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {g : GLa L m} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem sphericalCosetReps_distinct {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {w : Pl L} (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (k : ℕ) :
    ∀ h ∈ sphericalCosetReps m w k, ∀ h' ∈ sphericalCosetReps m w k, h⁻¹ * h' ∈ prodGL J → h = h' := by
  intro h hh h' hh' hp
  obtain ⟨c, -, rfl⟩ := mem_sphericalCosetReps hh
  obtain ⟨c', -, rfl⟩ := mem_sphericalCosetReps hh'
  have h1 := mem_prod.1 hp w
  rw [map_mul, map_inv, NormFunctor.LocalComponentCommutation.cmp_loc, NormFunctor.LocalComponentCommutation.cmp_loc, hJ] at h1
  have h2 : (QuotientGroup.mk c.out : GL (Fin m) (Fv L w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) = QuotientGroup.mk c'.out :=
    QuotientGroup.eq.2 h1
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h2
  rw [h2]

theorem sphericalCosetReps_stable {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {w : Pl L} (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (k : ℕ) :
    ∀ g ∈ prodGL J, ∀ h ∈ sphericalCosetReps m w k, ∃ h' ∈ sphericalCosetReps m w k, (g * h)⁻¹ * h' ∈ prodGL J := by
  intro g hg h hh
  obtain ⟨c, hc, rfl⟩ := mem_sphericalCosetReps hh
  have hgw : localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := hJ ▸ mem_prod.1 hg w
  set kw : SymplecticTransfer.IntegralGLSubgroup w (Fin m) := ⟨localComponentGL w g, hgw⟩
  have hc' : kw • c ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k : GL (Fin m) (Fv L w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) := by
    obtain ⟨a, ha⟩ := hc
    exact ⟨kw * a, by simp only at ha ⊢; rw [mul_smul, ha]⟩
  refine ⟨localToAdelicGL w (kw • c).out, Finset.mem_map.2 ⟨kw • c, (Set.Finite.mem_toFinset _).2 hc', rfl⟩, mem_prod.2 fun u => ?_⟩
  by_cases hu : u = w
  · subst hu
    rw [map_mul, map_inv, map_mul, NormFunctor.LocalComponentCommutation.cmp_loc, NormFunctor.LocalComponentCommutation.cmp_loc, hJ]
    have e : (QuotientGroup.mk (kw • c).out : GL (Fin m) (Fv L u) ⧸ SymplecticTransfer.IntegralGLSubgroup u (Fin m)) = QuotientGroup.mk (localComponentGL u g * c.out) := by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    exact QuotientGroup.eq.1 e.symm
  · rw [map_mul, map_inv, map_mul, NormFunctor.LocalComponentCommutation.cmp_loc_ne hu, NormFunctor.LocalComponentCommutation.cmp_loc_ne hu, mul_one, mul_one]
    exact inv_mem (mem_prod.1 hg u)


theorem prime_pow_nsmul_eq_zero_of_smul_eq_zero {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [Algebra ℤ_[l] (OE E)] {ϖ : OE E}
    (hO : Classicality.CoefficientRingConditions l (OE E) E ϖ) (M : Type) [AddCommGroup M] [Module (OE E) M] (hM : ∀ v : M, ϖ • v = 0) (n : ℕ)
    (hn : 1 ≤ n) (x : M) : (l ^ n) • x = 0 := by
  have h1 : (l : OE E) ∈ Ideal.span {ϖ} := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hO.irr]; exact hO.pm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 h1
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Nat.cast_smul_eq_nsmul (OE E), Nat.cast_pow, ← hu, pow_succ, mul_smul, mul_smul, hM, smul_zero, smul_zero]

end SphericalPrimePowerAnnihilation

theorem opT_of (h : LevelLemmaSplit.OperatorActsAsMultiset) : NormalFiniteIndexLevel.OpT := by
  intro _ _ l _ L _ _ J₀ E q U _ Λ 𝒬 X S ix hr hX hG hJ hS M hfin hϖ n hn j w k hix hk
  have heta : ∀ a (v : M), X.η a • v = 0 := fun a v => by
    obtain ⟨c, hc⟩ := hX.eta a
    rw [hc, mul_comm, mul_smul, hϖ, smul_zero]
  have hl : ∀ v : Classicality.CoefficientReduction Λ (Ideal.span {X.ϖ}) n M, (l ^ n) • v = 0 := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | H x =>
      change (l ^ n) • (Submodule.Quotient.mk x : M ⧸ (Ideal.span {X.ϖ} ^ Λ.κ n • ⊤ : Submodule (OE E) M)) = 0
      rw [← Submodule.Quotient.mk_smul, SphericalPrimePowerAnnihilation.prime_pow_nsmul_eq_zero_of_smul_eq_zero hX.coefficientConditions M hϖ n hn x, Submodule.Quotient.mk_zero]
  have hop := (h Λ Rank.r 𝒬 (Ideal.span {X.ϖ}) (GLq L Rank.r) (Classicality.AdelicGLBiSet L Rank.r) X.η (Classicality.cStd (OE E) q Rank.r) X.Pk n M
    hr hfin heta hl).1 j
  obtain ⟨hov, hJw, -, -, hid⟩ := hG.ops n j
  rw [hix] at hov hJw hid
  simp only [if_true] at hid
  rw [← NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl] at hid
  refine ⟨SphericalPrimePowerAnnihilation.sphericalCosetReps Rank.r w k, fun x hx u hu => SphericalPrimePowerAnnihilation.sphericalCosetReps_component_eq_one hx (fun e => hov (e ▸ hu)),
    SphericalPrimePowerAnnihilation.sphericalCosetReps_distinct hJw k, SphericalPrimePowerAnnihilation.sphericalCosetReps_stable hJw k, fun v z => ?_⟩
  rw [hop, ← SphericalPrimePowerAnnihilation.sum_sphericalCosetReps]
  refine SphericalPrimePowerAnnihilation.sum_eq_of_ideal (K := (𝒬.D n).lev ⊥) (fun y => X.Pk.g n M v (y⁻¹ • z)) (fun y x hx => ?_) hid
  have hK : x⁻¹ ∈ 𝒬.K := inv_mem (Subgroup.mem_inf.1 hx).1
  rw [mul_inv_rev, mul_smul]
  exact ((X.Pk.g_inj n M hfin heta).2 _).1 ⟨v, rfl⟩ _ hK _

end IntegralDuality
end
end
