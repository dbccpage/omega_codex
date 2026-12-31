import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.CoefficientBaseChange
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelwiseDescent
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section

open ChangeOfWeight MvPolynomial IsDedekindDomain NumberField CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientChangeSpanning
open OrbitSumCoeffChange CoeffRingBaseChange
def Spn {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') {d : ℕ} (e : Fin d → S') : Prop :=
  ∀ y, ∃ x : Fin d → S, y = ∑ k, e k * g (x k)
section
variable {S S' : Type} [CommRing S] [CommRing S'] {g : S →+* S'} {d : ℕ} {e : Fin d → S'}
theorem spanning_mvPolynomial_map (σ : Type) (h : Spn g e) : Spn (MvPolynomial.map (σ := σ) g) fun k => C (e k) := by
  intro y
  induction y using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨x, rfl⟩ := h a
    refine ⟨fun k => monomial u (x k), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_monomial, C_mul_monomial]
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨x', rfl⟩ := hq
    exact ⟨x + x', by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]⟩
theorem spanning_quotientMap {I : Ideal S} {I' : Ideal S'} (hI : I ≤ I'.comap g) (h : Spn g e) :
    Spn (Ideal.quotientMap I' g hI) fun k => Ideal.Quotient.mk I' (e k) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨fun k => Ideal.Quotient.mk I (x k), by simp only [map_sum, map_mul, Ideal.quotientMap_mk]⟩
theorem coefE_algebraMap_mul {q m M : ℕ} (c : S) (x : LevelLaurentRing S q m M) (p) : laurentCoeff (algebraMap S (LevelLaurentRing S q m M) c * x) p = c * laurentCoeff x p := by
  rw [← Algebra.smul_def]; rfl
theorem coefE_fin_sum {q m M : ℕ} (x : Fin d → LevelLaurentRing S q m M) (p) : laurentCoeff (∑ k, x k) p = ∑ k, laurentCoeff (x k) p :=
  map_sum (⟨⟨fun y : LevelLaurentRing S q m M => laurentCoeff y p, rfl⟩, fun a b => laurentCoeff_add₂ a b p⟩ : LevelLaurentRing S q m M →+ S) x Finset.univ
theorem spanning_mapCoeffInvariants {q m M : ℕ} (h : Spn g e) (e' : Fin d → InvariantRing (LevelLaurentRing S' q m M) (NormFunctor.WQ q m))
    (he : ∀ k, InvariantRing.val _ _ (e' k) = algebraMap S' _ (e k)) : Spn (mapCoeffInvariants (q := q) (m := m) (M := M) g) e' := by
  intro y
  choose s₀ hs₀ using h
  let s : Fin d → S' → S := fun k c => if c = 0 then 0 else s₀ c k
  have hs0 : ∀ k, s k 0 = 0 := fun k => by simp [s]
  have hgs : ∀ c, c = ∑ k, e k * g (s k c) := fun c => by
    by_cases h : c = 0
    · simp [s, h]
    · simp only [s, h, if_false]; exact hs₀ c
  let x : Fin d → LevelLaurentRing S q m M := fun k => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (s k) (hs0 k) (laurentCoeff (InvariantRing.val _ _ y)))
  have hx : ∀ k p, laurentCoeff (x k) p = s k (laurentCoeff (InvariantRing.val _ _ y) p) := fun k p => Finsupp.mapRange_apply (hf := hs0 k)
  have hinv : ∀ k, ∀ w : NormFunctor.WQ q m, w • x k = x k := fun k w => ext_laurentCoeff fun p => by
    rw [laurentCoeff_smul, hx, hx, ← laurentCoeff_perm_of_invariant y w, AddEquiv.apply_symm_apply]
  refine ⟨fun k => ⟨x k, hinv k⟩, ?_⟩
  have hi : Function.Injective (InvariantRing.val (LevelLaurentRing S' q m M) (NormFunctor.WQ q m)) := fun _ _ h => Subtype.ext h
  refine hi (ext_laurentCoeff fun p => ?_)
  rw [map_sum, coefE_fin_sum]
  refine (hgs _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_mul, he, coefE_algebraMap_mul, ← hx]
  exact congrArg _ (laurentCoeff_mapCoeffLaurent g (x k) p).symm
end
theorem spanning_mapP (σ : Type) {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (ρ : ∀ n, R n →+* R' n) {d : ℕ}
    (e : ∀ n, Fin d → R' n) (h : ∀ n, Spn (ρ n) (e n)) : Spn (piMvPolynomialMap σ ρ) fun k n => C (e n k) := by
  intro y
  choose x hx using fun n => spanning_mvPolynomial_map σ (h n) (y n)
  refine ⟨fun k n => x n k, funext fun n => ?_⟩
  rw [Finset.sum_apply]
  exact hx n

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] {J : Ideal A} {J' : Ideal A'} {J'' : Ideal A''}
theorem on_inv {R R' : Type} [CommRing R] [CommRing R'] (g g' : R →+* R') (u : Rˣ) (h : g u = g' u) : g (u⁻¹ : Rˣ) = g' (u⁻¹ : Rˣ) :=
  left_inv_eq_right_inv (a := g u) (by rw [← map_mul, u.inv_mul, map_one]) (by rw [h, ← map_mul, u.mul_inv, map_one])
theorem isCoeffBaseChange_unique {f : A →+* A'} {ρ ρ₂ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} (h : 𝒬.IsCoeffBaseChange J J' f ρ) (h₂ : 𝒬.IsCoeffBaseChange J J' f ρ₂) : ρ = ρ₂ := by
  funext n
  obtain ⟨g, a1, a2, a3, a4⟩ := h n
  obtain ⟨g', b1, b2, b3, b4⟩ := h₂ n
  have hT : g.comp (algebraMap (𝒬.T J n) (𝒬.R J n)) = g'.comp (algebraMap (𝒬.T J n) (𝒬.R J n)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => (a3 i).trans (b3 i).symm
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (a2 a).trans (b2 a).symm
  let S : Subalgebra (𝒬.T J n) (𝒬.R J n) := { g.eqLocus g' with algebraMap_mem' := fun t => RingHom.congr_fun hT t }
  have hS : S = ⊤ := DiamondLaurentGeneration.subAll (T := 𝒬.T J n) (ι := PlaceRankIndex q m) (M := l ^ n) S (fun z => (a4 z).1.trans (b4 z).1.symm)
    (fun z => on_inv g g' (𝒬.δ J n z) ((a4 z).1.trans (b4 z).1.symm)) (fun z => (a4 z).2.trans (b4 z).2.symm)
    fun z => on_inv g g' (𝒬.t J n z) ((a4 z).2.trans (b4 z).2.symm)
  refine RingHom.ext fun x => Subtype.ext ?_
  have hx : InvariantRing.val _ _ x ∈ S := hS ▸ Algebra.mem_top
  exact (a1 x).trans (Eq.trans hx (b1 x).symm)
theorem isCoeffBaseChange_comp {f : A →+* A'} {f' : A' →+* A''} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} {ρ' : ∀ n, 𝒬.WeylInvariantLevelRing J' n →+* 𝒬.WeylInvariantLevelRing J'' n}
    (h : 𝒬.IsCoeffBaseChange J J' f ρ) (h' : 𝒬.IsCoeffBaseChange J' J'' f' ρ') : 𝒬.IsCoeffBaseChange J J'' (f'.comp f) fun n => (ρ' n).comp (ρ n) := fun n => by
  obtain ⟨g, a1, a2, a3, a4⟩ := h n
  obtain ⟨g', b1, b2, b3, b4⟩ := h' n
  refine ⟨g'.comp g, fun x => ?_, fun a => ?_, fun i => ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, b1, a1]
  · rw [RingHom.comp_apply, RingHom.comp_apply, a2, b2]
  · rw [RingHom.comp_apply, a3, b3]
  · rw [RingHom.comp_apply, (a4 z).1, (b4 z).1]
  · rw [RingHom.comp_apply, (a4 z).2, (b4 z).2]
theorem spn_baseChange_of_spn {f : A →+* A'} (hJ : J ≤ J'.comap f) {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} (h : 𝒬.IsCoeffBaseChange J J' f ρ) {d : ℕ} {e : Fin d → A'}
    (he : Spn f e) (n : ℕ) (s : A' →+* 𝒬.WeylInvariantLevelRing J' n) (hs : ∀ a, InvariantRing.val _ _ (s a) = 𝒬.o J' n a) : Spn (ρ n) fun k => s (e k) := by
  rw [isCoeffBaseChange_unique h (isCoeffBaseChange_rhoM 𝒬 f hJ)]
  exact spanning_mapCoeffInvariants (spanning_mvPolynomial_map _ (spanning_quotientMap (pow_le_comap_pow f hJ _) he)) _ fun k => hs (e k)
theorem bc_s {f : A →+* A'} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} (h : 𝒬.IsCoeffBaseChange J J' f ρ) (n : ℕ) (s : A →+* 𝒬.WeylInvariantLevelRing J n)
    (hs : ∀ a, InvariantRing.val _ _ (s a) = 𝒬.o J n a) (s' : A' →+* 𝒬.WeylInvariantLevelRing J' n) (hs' : ∀ a, InvariantRing.val _ _ (s' a) = 𝒬.o J' n a) (a : A) :
    ρ n (s a) = s' (f a) := by
  obtain ⟨g, a1, a2, -⟩ := h n
  refine Subtype.ext ?_
  exact (a1 _).trans ((congrArg g (hs a)).trans ((a2 a).trans (hs' _).symm))
variable {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {O O' : Type} [CommRing O] [CommRing O'] [Algebra O A] [Algebra O' A]
theorem cochainPackage_val_s {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) :
    InvariantRing.val _ _ (Pk.𝒟.s n a) = 𝒬.o J n a := by
  rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
theorem cls_cast {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P P' : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (e : P = P') (h : IsElim 𝒞 ℰ M (𝒬.δ J) P)
    (h' : IsElim 𝒞 ℰ M (𝒬.δ J) P') : eliminationClass h' = eliminationClass h := by
  subst e; rfl
theorem recast {η η' : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O' q m} (Pk : CochainPackage 𝒬 J Γ Z η c)
    (hη : η' = η) (hP : 𝒬.P J η c = 𝒬.P J η c') : ∃ Pk' : CochainPackage 𝒬 J Γ Z η' c', Pk'.𝒟 = Pk.𝒟 := by
  subst hη
  have hE : IsElim Pk.𝒞 Pk.ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η' c') := hP ▸ Pk.hE
  refine ⟨⟨Pk.𝒞, Pk.e, Pk.hC, Pk.ℰ, hE, Pk.𝒟, Pk.s, Pk.i, Pk.hD, ?_, Pk.g, Pk.g_inj, ?_⟩, rfl⟩
  · rw [cls_cast hP Pk.hE hE]; exact Pk.weylOperator₃
  · rw [cls_cast hP Pk.hE hE]; exact Pk.g_val
theorem p_std (η : Fin q → A) : 𝒬.P J η (cStd O q m) = 𝒬.P J η (cStd O' q m) := by
  funext n z
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold cStd
  split_ifs
  · simp [GlobalLevelData.laurentToHecke]
  · rw [map_zero, map_zero]
theorem eqv_std (O : Type) [CommRing O] (q m : ℕ) : Eqv (cStd O q m) := by
  intro n w z a
  unfold cStd
  have h1 : (w • z).1 = z.1 := rfl
  rw [h1]
  split_ifs
  · rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y
    simp only [Pi.single_apply, inv_smul_eq_iff]
  · simp
end CoefficientChangeSpanning
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def LocHalf : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (O E : Type) [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] (LA : LocalDataAtPrime l O E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)), IsLocA LA pa κa →
  ∀ w₀ ∈ UnitaryTraceFormula.ovP L l, ∃ (Lc : LocalDataAtPrime l O E) (pv : Lc.V → AdelicSymplecticBasics.Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (v₀ : Lc.V) (I : LocalDataIso LA Lc.dbl),
    IsLoc Lc pv κ ∧ pv v₀ = w₀ ∧ 2 * Fintype.card Lc.V = Fintype.card LA.V ∧ ∑ v, Lc.d v = Fintype.card (AutomorphicRepresentationsGL.CP L) ∧
    (∀ v : Lc.dbl.V, Lc.d v.1 = LA.d (I.pv v)) ∧
    (∀ v, ∃ h : pa (I.pv (v, false)) = pv v, ∀ x, κ v (I.fk (v, false) x) = h ▸ κa _ x) ∧
    ∀ v, ∃ h : cP (pa (I.pv (v, true))) = pv v, ∀ x, κ v (I.fk (v, true) x) = UnitaryLift.cL h (κa _ x)
def LocExA : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L], (∀ w ∈ UnitaryTraceFormula.ovP L l, cP w ≠ w) →
  ∀ (E : Cf l), FiniteDimensional ℚ_[l] E → (∀ (σ : L →+* Ql l) x, σ x ∈ E) →
  ∃ (LA : LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)) (eb : LA.Emb ≃ (L →+* Ql l)),
    IsLocA LA pa κa ∧ (∀ v, LA.d v = Module.finrank ℚ_[l] (LA.K v)) ∧
    ∀ e (x : L), eb e x = (LA.τ e ((κa (LA.pl e)).symm (algebraMap L (Fv L (pa (LA.pl e))) x)) : Ql l)
def LocExAOf : Prop := LocEx → LocExA
end T
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace HalfSetOfPlaces
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L]

theorem conjPlace_mem_placesOver₃ {w : AdelicSymplecticBasics.Pl L} (h : w ∈ UnitaryTraceFormula.ovP L l) : cP w ∈ UnitaryTraceFormula.ovP L l := (UnitarySimilitudeShimura.E.nat_mem_cPl w l).2 h

def cLe {w u : AdelicSymplecticBasics.Pl L} (h : cP w = u) : Fv L w ≃+* Fv L u where
  toFun := UnitaryLift.cL h
  invFun := UnitaryLift.cL (show cP u = w by rw [← h, UnitaryLift.conjPlace_conjPlace₆])
  left_inv := UnitaryLift.cL_cL' _ _
  right_inv := UnitaryLift.cL_cL' _ _
  map_mul' := map_mul _
  map_add' := map_add _

theorem cLe_apply {w u : AdelicSymplecticBasics.Pl L} (h : cP w = u) (x : Fv L w) : cLe h x = UnitaryLift.cL h x := rfl

theorem v_cLe {w u : AdelicSymplecticBasics.Pl L} (h : cP w = u) (x : Fv L w) : Valued.v (cLe h x) = Valued.v x :=
  DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA L) h x

variable {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {LA : LocalDataAtPrime l O E}
  {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} (hA : IsLocA LA pa κa)
include hA

def sg (v : LA.V) : LA.V := ((hA.mem _).1 (conjPlace_mem_placesOver₃ ((hA.mem _).2 ⟨v, rfl⟩))).choose

theorem pa_sg_eq_cP_pa (v : LA.V) : pa (sg hA v) = cP (pa v) :=
  ((hA.mem _).1 (conjPlace_mem_placesOver₃ ((hA.mem _).2 ⟨v, rfl⟩))).choose_spec.symm

theorem placeInvolution_involutive (v : LA.V) : sg hA (sg hA v) = v := hA.inj (by rw [pa_sg_eq_cP_pa hA, pa_sg_eq_cP_pa hA, UnitaryLift.conjPlace_conjPlace₆])

theorem placeInvolution_ne (v : LA.V) : sg hA v ≠ v := fun h => hA.spl v (by rw [← pa_sg_eq_cP_pa hA v, h])

theorem cP_pa_sg_eq_pa (v : LA.V) : cP (pa (sg hA v)) = pa v := by rw [pa_sg_eq_cP_pa hA, UnitaryLift.conjPlace_conjPlace₆]

def cc (v : LA.V) : LA.K (sg hA v) ≃+* LA.K v := (κa (sg hA v)).trans ((cLe (cP_pa_sg_eq_pa hA v)).trans (κa v).symm)

theorem κa_cc (v : LA.V) (x : LA.K (sg hA v)) : κa v (cc hA v x) = UnitaryLift.cL (cP_pa_sg_eq_pa hA v) (κa _ x) :=
  (κa v).apply_symm_apply _

theorem cc_mem (v : LA.V) (x : LA.K (sg hA v)) : cc hA v x ∈ LA.Ov v ↔ x ∈ LA.Ov (sg hA v) := by
  rw [hA.int, hA.int]
  simp only [cc, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  rw [v_cLe]

theorem cc_ϖ (v : LA.V) : cc hA v (LA.ϖ (sg hA v) : LA.K (sg hA v)) = LA.ϖ v := by
  simp only [cc, RingEquiv.trans_apply]
  rw [RingEquiv.symm_apply_eq, hA.cj (sg hA v) v (cP_pa_sg_eq_pa hA v)]
  rfl

def ca (v : LA.V) : LA.K (sg hA v) ≃ₐ[ℚ_[l]] LA.K v :=
  AlgEquiv.ofRingEquiv (f := cc hA v) fun q => AlgebraMembership.map_alg (LA.Ov (sg hA v)) (LA.Ov v) (LA.bs _) (LA.bs v)
    (LA.int _) (LA.int v) (cc hA v).toRingHom (cc_mem hA v) q

theorem placeComparisonMap_apply (v : LA.V) (x) : ca hA v x = cc hA v x := rfl

def IsHalf (S : Set LA.V) : Prop := ∀ v, v ∈ S ↔ sg hA v ∉ S

theorem half_ex (u₀ : LA.V) : ∃ S, IsHalf hA S ∧ u₀ ∈ S := by
  let r := Fintype.equivFin LA.V
  refine ⟨{v | v = u₀ ∨ (sg hA v ≠ u₀ ∧ r v < r (sg hA v))}, fun v => ?_, Or.inl rfl⟩
  have hv : (r v).1 ≠ (r (sg hA v)).1 := fun h => placeInvolution_ne hA v (r.injective (Fin.ext h)).symm
  simp only [Set.mem_ofPred_eq, placeInvolution_involutive]
  rcases eq_or_ne v u₀ with h1 | h1 <;> rcases eq_or_ne (sg hA v) u₀ with h2 | h2
  · exact absurd (h2.trans h1.symm) (placeInvolution_ne hA v)
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp only [h1, h2, false_or, ne_eq, not_false_eq_true, true_and, Fin.lt_def]
    omega
end HalfSetOfPlaces
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LocalPlaceEmbeddings
open HalfSetOfPlaces LocalDatumRestriction
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L]
  {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {LA : LocalDataAtPrime l O E}
  {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} (hA : IsLocA LA pa κa) {S : Set LA.V} (hS : IsHalf hA S)
include hA hS

theorem auxElement_mem {u : LA.V} (h : u ∉ S) : sg hA u ∈ S := (hS _).2 (by rwa [placeInvolution_involutive])

def halfProdBoolEquivPlaces : S × Bool ≃ LA.V where
  toFun p := bif p.2 then sg hA p.1.1 else p.1.1
  invFun u := if h : u ∈ S then (⟨u, h⟩, false) else (⟨sg hA u, auxElement_mem hA hS h⟩, true)
  left_inv := by
    rintro ⟨⟨v, hv⟩, b⟩
    cases b
    · simp [hv]
    · have h : sg hA v ∉ S := (hS v).1 hv
      simp [h, placeInvolution_involutive]
  right_inv u := by
    by_cases h : u ∈ S
    · simp [h]
    · simp [h, placeInvolution_involutive]

theorem exists_mu : ∃ μ : ∀ u : S, {e // LA.pl e = u.1} ≃ {e // LA.pl e = sg hA u.1}, ∀ u e (y : ∀ w, LA.K w),
    y u.1 = ca hA u.1 (y (sg hA u.1)) → LA.τ (μ u e).1 (y (LA.pl (μ u e).1)) = LA.τ e.1 (y (LA.pl e.1)) := by
  have := fun u : S => EmbeddingMatching.emb_match LA u.1 (sg hA u.1) (placeInvolution_ne hA u.1).symm (ca hA u.1)
  exact ⟨fun u => (this u).choose, fun u => (this u).choose_spec⟩

def eA : {e // LA.pl e ∈ S} ≃ Σ u : S, {e // LA.pl e = u.1} where
  toFun e := ⟨⟨LA.pl e.1, e.2⟩, ⟨e.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
  left_inv e := rfl
  right_inv := by
    rintro ⟨⟨u, hu⟩, ⟨e, he⟩⟩
    obtain rfl : LA.pl e = u := he
    rfl

def eB : {e // LA.pl e ∉ S} ≃ Σ u : S, {e // LA.pl e = sg hA u.1} where
  toFun e := ⟨⟨sg hA (LA.pl e.1), auxElement_mem hA hS e.2⟩, ⟨e.1, (placeInvolution_involutive hA _).symm⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact (hS _).1 p.1.2⟩
  left_inv e := rfl
  right_inv := by
    rintro ⟨⟨u, hu⟩, ⟨e, he⟩⟩
    have h : u = sg hA (LA.pl e) := by rw [he, placeInvolution_involutive]
    subst h
    rfl

variable (μ : ∀ u : S, {e // LA.pl e = u.1} ≃ {e // LA.pl e = sg hA u.1})

def mE : {e // LA.pl e ∈ S} ≃ {e // LA.pl e ∉ S} :=
  eA.trans ((Equiv.sigmaCongrRight μ).trans (eB hA hS).symm)

theorem mE_coe_eq (e : {e // LA.pl e ∈ S}) : (mE hA hS μ e).1 = (μ ⟨LA.pl e.1, e.2⟩ ⟨e.1, rfl⟩).1 := rfl

theorem pl_mE_eq_sg_pl (e : {e // LA.pl e ∈ S}) : LA.pl (mE hA hS μ e).1 = sg hA (LA.pl e.1) := (μ ⟨LA.pl e.1, e.2⟩ ⟨e.1, rfl⟩).2

def halfProdBoolEquivEmbeddings : {e // LA.pl e ∈ S} × Bool ≃ LA.Emb :=
  (Equiv.prodComm _ _).trans ((Equiv.boolProdEquivSum _).trans ((Equiv.sumCongr (Equiv.refl _) (mE hA hS μ)).trans
    (Equiv.sumCompl fun e => LA.pl e ∈ S)))

theorem halfProdBoolEquivEmbeddings_false (e) : halfProdBoolEquivEmbeddings hA hS μ (e, false) = e.1 := rfl
theorem halfProdBoolEquivEmbeddings_true (e) : halfProdBoolEquivEmbeddings hA hS μ (e, true) = (mE hA hS μ e).1 := rfl

def doubleHalfIso (hμ : ∀ u e (y : ∀ w, LA.K w), y u.1 = ca hA u.1 (y (sg hA u.1)) →
    LA.τ (μ u e).1 (y (LA.pl (μ u e).1)) = LA.τ e.1 (y (LA.pl e.1))) : LocalDataIso LA (res LA S).dbl where
  pv := halfProdBoolEquivPlaces hA hS
  fk p := match p with
    | (v, false) => RingEquiv.refl _
    | (v, true) => cc hA v.1
  ov := by
    rintro ⟨v, b⟩ x
    cases b
    · exact Iff.rfl
    · exact cc_mem hA v.1 x
  un := by
    rintro ⟨v, b⟩
    cases b
    · rfl
    · exact cc_ϖ hA v.1
  em := halfProdBoolEquivEmbeddings hA hS μ
  pl := by
    rintro ⟨e, b⟩
    cases b
    · rfl
    · exact pl_mE_eq_sg_pl hA hS μ e
  ta := by
    rintro ⟨e, b⟩ x
    cases b
    · rfl
    · have hne : LA.pl (mE hA hS μ e).1 ≠ LA.pl e.1 := fun h => placeInvolution_ne hA _ ((pl_mE_eq_sg_pl hA hS μ e).symm.trans h)
      have hne' : sg hA (LA.pl e.1) ≠ LA.pl e.1 := placeInvolution_ne hA _
      have := hμ ⟨LA.pl e.1, e.2⟩ ⟨e.1, rfl⟩ (Function.update x (LA.pl e.1) (cc hA (LA.pl e.1) (x (sg hA (LA.pl e.1)))))
        (by dsimp only; rw [Function.update_self, Function.update_of_ne hne']; rfl)
      rw [← mE_coe_eq hA hS μ e, Function.update_of_ne hne, Function.update_self] at this
      exact this.symm
end LocalPlaceEmbeddings
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def TensorEqProdCompletions : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (O E : Type) [CommRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[l] E] (LA : LocalDataAtPrime l O E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)),
  IsLocA LA pa κa → ∀ S : Set LA.V, (∀ v v', pa v' = cP (pa v) → (v ∈ S ↔ v' ∉ S)) →
  ∃ b : Fin (Fintype.card (AutomorphicRepresentationsGL.CP L)) → L, (∀ i, star (b i) = b i) ∧ (∀ x : L, star x = x → ∃! c : Fin _ → ℚ, x = ∑ i, c i • b i) ∧
    ∀ y : ∀ v : S, LA.K v, ∃! c : Fin _ → ℚ_[l], y = ∑ i, c i • fun v : S => (κa v).symm (algebraMap L _ (b i))
end T
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

noncomputable section
namespace Classicality
namespace LocalHalfDegree
open LocalDatumRestriction HalfSetOfPlaces LocalPlaceEmbeddings

theorem finrank_of_uniq {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] [Module ℚ_[l] M] {n : ℕ} (f : Fin n → M)
    (h : ∀ y : M, ∃! c : Fin n → ℚ_[l], y = ∑ i, c i • f i) : Module.finrank ℚ_[l] M = n := by
  have hli : LinearIndependent ℚ_[l] f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨c, -, hc⟩ := h 0
    have h1 := hc g hg.symm
    have h2 := hc 0 (by simp)
    rw [h1, ← h2]; rfl
  have hsp : ⊤ ≤ Submodule.span ℚ_[l] (Set.range f) := by
    intro y _
    obtain ⟨c, hc, -⟩ := h y
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

theorem d_eq {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] (LA : LocalDataAtPrime l O E)
    (v : LA.V) : LA.d v = Module.finrank ℚ_[l] (LA.K v) := by
  rw [Module.finrank_eq_card_basis (LA.bs v), Fintype.card_fin]

theorem locHalf_of (hB : T.TensorEqProdCompletions) : T.LocHalf := by
  intro l _ L _ _ O E _ _ _ _ LA pa κa hA w₀ hw₀
  obtain ⟨u₀, hu₀⟩ := (hA.mem w₀).1 hw₀
  obtain ⟨S, hS, hu₀S⟩ := half_ex hA u₀
  obtain ⟨μ, hμ⟩ := exists_mu hA hS
  have hS' : ∀ v v', pa v' = cP (pa v) → (v ∈ S ↔ v' ∉ S) := by
    intro v v' h
    have : v' = sg hA v := hA.inj (by rw [h, pa_sg_eq_cP_pa hA])
    rw [this]; exact hS v
  obtain ⟨b, hb1, hb2, hb3⟩ := hB l L O E LA pa κa hA S hS'
  have hloc : IsLoc (res LA S) (fun v => pa v.1) (fun v => κa v.1) := by
    refine ⟨fun a c h => Subtype.ext (hA.inj h), fun w => ⟨fun hw => ?_, ?_⟩, ?_, fun v x => hA.int v.1 x, ⟨b, hb1, hb2, hb3⟩⟩
    · obtain ⟨u, rfl⟩ := (hA.mem w).1 hw
      by_cases h : u ∈ S
      · exact ⟨⟨u, h⟩, Or.inl rfl⟩
      · exact ⟨⟨sg hA u, auxElement_mem hA hS h⟩, Or.inr (by dsimp only; rw [pa_sg_eq_cP_pa hA, UnitaryLift.conjPlace_conjPlace₆])⟩
    · rintro ⟨v, rfl | rfl⟩
      · exact (hA.mem _).2 ⟨v.1, rfl⟩
      · exact (hA.mem _).2 ⟨sg hA v.1, (pa_sg_eq_cP_pa hA v.1).symm⟩
    · intro v v' h
      have : v'.1 = sg hA v.1 := hA.inj (by rw [← h, pa_sg_eq_cP_pa hA])
      exact (hS v.1).1 v.2 (this ▸ v'.2)
  have hfin : ∀ v, Module.Finite ℚ_[l] (LA.K v) := fun v => Module.Finite.of_basis (LA.bs v)
  have hfree : ∀ v, Module.Free ℚ_[l] (LA.K v) := fun v => Module.Free.of_basis (LA.bs v)
  refine ⟨res LA S, fun v => pa v.1, fun v => κa v.1, ⟨u₀, hu₀S⟩, doubleHalfIso hA hS μ hμ, hloc, hu₀.symm, ?_, ?_, ?_,
    fun v => ⟨rfl, fun x => rfl⟩, fun v => ⟨cP_pa_sg_eq_pa hA v.1, fun x => κa_cc hA v.1 x⟩⟩
  · have h1 := Fintype.card_congr (halfProdBoolEquivPlaces hA hS)
    rw [Fintype.card_prod, Fintype.card_bool] at h1
    rw [← h1, mul_comm]
    exact congrArg (· * 2) (Fintype.card_congr' rfl)
  · have h1 := finrank_of_uniq _ hb3
    rw [Module.finrank_pi_fintype] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun v _ => d_eq LA v.1
  · rintro ⟨v, c⟩
    cases c
    · rfl
    · show LA.d v.1 = LA.d (sg hA v.1)
      rw [d_eq, d_eq]
      exact ((ca hA v.1).toLinearEquiv.finrank_eq).symm
end LocalHalfDegree
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace PlacesOverPrimeNonempty
open HalfSetOfPlaces
variable {l : ℕ} [hl : Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L]

theorem not_unit : ¬ IsUnit (l : 𝓞 L) := by
  intro h
  have h1 := h.map (Algebra.norm ℤ (S := 𝓞 L))
  rw [show (l : 𝓞 L) = algebraMap ℤ (𝓞 L) (l : ℤ) by simp, Algebra.norm_algebraMap] at h1
  have hpos : 0 < Module.finrank ℤ (𝓞 L) := Module.finrank_pos
  rw [isUnit_pow_iff hpos.ne', Int.isUnit_iff] at h1
  have := hl.out.two_le
  omega

theorem placesOver_nonempty₂ : ∃ w, w ∈ UnitaryTraceFormula.ovP L l := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(l : 𝓞 L)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_unit)
  have hlM : (l : 𝓞 L) ∈ M := hle (Ideal.mem_span_singleton_self _)
  refine ⟨⟨M, hM.isPrime, fun hb => ?_⟩, hlM⟩
  rw [hb, Ideal.mem_bot] at hlM
  have : ((l : 𝓞 L) : L) = 0 := by rw [hlM]; simp
  simp at this
  exact hl.out.ne_zero this
end PlacesOverPrimeNonempty
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open scoped Classical

noncomputable section
namespace Classicality
namespace LocalDataConstruction
open HalfSetOfPlaces
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L]
  {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E}

def paD (pv : Lc.V → AdelicSymplecticBasics.Pl L) (p : Lc.dbl.V) : AdelicSymplecticBasics.Pl L := bif p.2 then cP (pv p.1) else pv p.1

def κD (pv : Lc.V → AdelicSymplecticBasics.Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) : ∀ p, Lc.dbl.K p ≃+* Fv L (paD pv p) := fun p =>
  match p with
  | (v, false) => κ v
  | (v, true) => (κ v).trans (cLe rfl)

variable {pv : Lc.V → AdelicSymplecticBasics.Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

theorem isLocA (hloc : IsLoc Lc pv κ) : IsLocA Lc.dbl (paD pv) (κD pv κ) where
  inj := by
    rintro ⟨v, b⟩ ⟨v', b'⟩ h
    cases b <;> cases b' <;> simp only [paD, cond_true, cond_false] at h
    · rw [hloc.inj h]
    · exact absurd h.symm (hloc.sep v' v)
    · exact absurd h (hloc.sep v v')
    · rw [hloc.inj (show pv v = pv v' by rw [← UnitaryLift.conjPlace_conjPlace₆ (pv v), h, UnitaryLift.conjPlace_conjPlace₆])]
  mem w := by
    rw [hloc.mem w]
    constructor
    · rintro ⟨v, h | h⟩
      · exact ⟨(v, false), h⟩
      · exact ⟨(v, true), h⟩
    · rintro ⟨⟨v, b⟩, h⟩
      cases b
      · exact ⟨v, Or.inl h⟩
      · exact ⟨v, Or.inr h⟩
  spl := by
    rintro ⟨v, b⟩
    cases b
    · exact hloc.sep v v
    · show cP (cP (pv v)) ≠ cP (pv v)
      rw [UnitaryLift.conjPlace_conjPlace₆]; exact (hloc.sep v v).symm
  int := by
    rintro ⟨v, b⟩ x
    cases b
    · exact hloc.int v x
    · show x ∈ Lc.Ov v ↔ Valued.v (cLe (rfl : cP (pv v) = _) (κ v x)) ≤ 1
      rw [v_cLe]; exact hloc.int v x
  cj := by
    rintro ⟨v, b⟩ ⟨v', b'⟩ h
    cases b <;> cases b' <;> simp only [paD, cond_true, cond_false] at h
    · exact absurd h (hloc.sep v v')
    · obtain rfl : v = v' := hloc.inj (by rw [← UnitaryLift.conjPlace_conjPlace₆ (pv v), h, UnitaryLift.conjPlace_conjPlace₆])
      rfl
    · obtain rfl : v = v' := hloc.inj (by rw [← h, UnitaryLift.conjPlace_conjPlace₆])
      exact (UnitaryLift.cL_cL' (rfl : cP (pv v) = cP (pv v)) _ _).symm
    · exact absurd (show cP (pv v') = pv v by rw [← UnitaryLift.conjPlace_conjPlace₆ (pv v), h]) (hloc.sep v' v)
end LocalDataConstruction
end Classicality
end
end
