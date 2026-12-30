import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.DegreeOnePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.InverseFrobeniusTraces
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

def FrS (k : Fld) [NumberField k] [IsCMField k] (S : Set (Pl k)) : Set G :=
  {g | ∃ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u) (φ : G), (u ∉ S ∧ cP u ≠ u) ∧ IsFrob k v.P φ ∧ g = φ⁻¹}

theorem inverseFrobenii_subset_gal {S : Set (Pl k)} : FrS k S ⊆ Gal k := by
  rintro _ ⟨u, v, φ, -, h, rfl⟩
  exact inv_mem h.1

open UnitaryTraceFormula.GaloisLimitDegreeOne UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg in
theorem gal_subset_closure_inverseFrobenii {S : Set (Pl k)} (fS : S.Finite) : (Gal k : Set G) ⊆ closure (FrS k S) := by
  obtain ⟨B', hB'⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := k) fS
  refine (dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) B').trans (closure_mono ?_)
  rintro g ⟨P, hP, o, dec, φ, hφ, rfl⟩
  exact ⟨_, ⟨P, hP, rfl⟩, φ, ⟨fun h => hB' P hP o h, not_inert hP dec _ rfl⟩, hφ, rfl⟩

theorem tr_frob {S : Finset (Pl k)} {lam : Pl k → Multiset ℂ} {c : Ix (n + 1) S → Ol p} {ρ : Rep (n + 1) (Ol p)}
    (hc : IsEv ι lam c) {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (hu : u ∉ S) (hs : cP u ≠ u) {φ : G} (hφ : IsFrob k v.P φ)
    (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P ρ (NormalizedHeckePolynomial (n + 1) u (lam u))) :
    (ρ φ⁻¹).val.trace = c (⟨u, hu, hs⟩, ⟨1, by omega⟩) := by
  refine Subtype.ext (ι.injective ?_)
  have t := Crystallinity.CrystallineDefiniteCongruences.tr_ev ι (Nat.succ_pos n) (hc (⟨u, hu, hs⟩, ⟨1, by omega⟩)).1 (hF.2 φ hφ)
  rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr] at t
  rw [(hc _).2]
  exact t

theorem cong {S : Finset (Pl k)} {lam : Pl k → Multiset ℂ} {a : Ix (n + 1) S → Ol p} {r : Rep (n + 1) (Ol p)}
    (hE : IsEv ι lam a)
    (hr : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) u (lam u)))
    {J : Type} {lam' : J → Pl k → Multiset ℂ} {b : J → Ix (n + 1) S → Ol p} {ρ : J → Rep (n + 1) (Ol p)}
    (hj : ∀ j, IsEv ι (lam' j) (b j))
    (hρ : ∀ j (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial (n + 1) u (lam' j u)))
    {m : ℕ} (hq : ∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q)
    (Q : MvPolynomial (FrS k (S : Set (Pl k))) (Ol p))
    (hQ : ∀ j, MvPolynomial.eval (fun g : FrS k (S : Set (Pl k)) => (ρ j g).val.trace) Q = 0) :
    (p : Ol p) ^ m ∣ MvPolynomial.eval (fun g : FrS k (S : Set (Pl k)) => (r g).val.trace) Q := by
  have key : ∀ g : FrS k (S : Set (Pl k)), ∃ x : Ix (n + 1) S, ∀ (lam : Pl k → Multiset ℂ) (c : Ix (n + 1) S → Ol p)
      (σ : Rep (n + 1) (Ol p)), IsEv ι lam c →
      (∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P σ (NormalizedHeckePolynomial (n + 1) u (lam u))) →
      (σ g).val.trace = c x := by
    rintro ⟨_, u, v, φ, ⟨h1, h2⟩, h3, rfl⟩
    have h1' : u ∉ S := fun h => h1 (Finset.mem_coe.2 h)
    exact ⟨_, fun lam c σ hc hF => tr_frob ι hc v h1' h2 h3 (hF u v h1' h2)⟩
  choose F hF using key
  have e : ∀ (lam : Pl k → Multiset ℂ) (c : Ix (n + 1) S → Ol p) (σ : Rep (n + 1) (Ol p)), IsEv ι lam c →
      (∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P σ (NormalizedHeckePolynomial (n + 1) u (lam u))) →
      MvPolynomial.eval (fun g : FrS k (S : Set (Pl k)) => (σ g).val.trace) Q =
        MvPolynomial.eval c (MvPolynomial.rename F Q) := fun lam c σ hc hF' => by
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun x => MvPolynomial.eval x Q) (funext fun g => hF g lam c σ hc hF')
  rw [e lam a r hE hr]
  exact hq _ fun j => by rw [← e (lam' j) (b j) (ρ j) (hj j) (hρ j)]; exact hQ j
end FramedDeformation.CrystallineBox.InverseFrobeniusTraces
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.DefiniteFamilyMember
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem member (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (hCW : CrystallineAnyWeight) (ι : Ql p ≃+* ℂ) (hB : IsLargeCMField k (n + 1)) (hn : 0 < n)
    {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {lo hi : ℤ} (hlh : ∀ τ, lo ≤ l.a τ (Fin.last n) ∧ l.a τ 0 + n ≤ hi)
    {S : Finset (Pl k)} (hSp : ∀ x ∈ ovP k p, x ∈ S)
    {w w₀ : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hcw : cP w ≠ w) (h0c : cP w₀ ≠ w₀)
    {Y' : Submodule ℂ D.M.Y} {lam' : Pl k → Multiset ℂ} (i1 : IsIrreducibleSubrepresentation D.M Y') (i2 : IsSphericalAtInertPlaces D.q D.M Y')
    (sc : ∃ ρ, IsSplitLocalComponent D.q D.M Y' w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) (off : D.Off Y' S lam') (tw : ∃ ρ, IsSplitLocalComponent D.q D.M Y' w ρ ∧ ρ.Sph) :
    ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ AutomorphyLifting.X.IsCrystallineWeightsIn (n + 1) lo hi k v.P σ ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' u)) := by
  obtain ⟨ρ₀, a₀, s₀⟩ := sc
  obtain ⟨Pi, hc, hs, hl⟩ := (hU k n hB l D Y' i1 i2).2 ⟨w₀, ρ₀, h0c, a₀, s₀⟩
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨σ, h1, h2, -, h4⟩ := hG k p ι (n + 1) Pi (Nat.succ_pos n) rc
  have sat : ∀ u, u ∉ S → cP u ≠ u → (Pi.loc u).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc u) = lam' u := fun u hu hc' => by
    obtain ⟨ρ, a, b, e⟩ := off u (fun q => hu (Finset.mem_coe.1 q)) hc'
    obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hc' a (hl u hc')) b
    exact ⟨s', e'.trans e⟩
  have Pw : (Pi.loc w).Sph := by
    obtain ⟨ρ, a, b⟩ := tw
    exact (AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hcw a (hl w hcw)) b).1
  have fN : {x : Pl k | ¬ (Pi.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi)
  have ae : ∀ᶠ x in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k x, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat (Pi.loc x))) := by
    refine eventually_cofinite.2 ((fN.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).subset fun x hx => ?_)
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact hx fun v' => h4 x v' q.2 q.1
  obtain ⟨c1, M, hM, hb⟩ := hCW k p ι n Pi l.a σ hn rc hc.2.2 h1 h2 ae w v hw Pw
  refine ⟨σ, h1, ⟨c1, M, hM, fun j hj x hx => ?_⟩, fun u v' hu hc' => ?_⟩
  · obtain ⟨q1, q2⟩ := hb j hj x hx
    obtain ⟨t1, t2⟩ := hlh (ι.toRingHom.comp (j.comp (algebraMap k Qb)))
    exact ⟨t1.trans q1, q2.trans t2⟩
  · obtain ⟨s', e⟩ := sat u hu hc'
    rw [← e]
    exact h4 u v' (fun q => hu (hSp u q)) s'
end FramedDeformation.CrystallineBox.DefiniteFamilyMember
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.CrystallineBox

theorem crystallineDefiniteGroupOf_holds : CrystallineDefiniteGroupOf := by
  intro I hL hU hFE hG hCW hCL k _ _ p _ ι n l D Y r lo hi hn hB hsp irr sph hr sr hae hlh w v hw ⟨ρw, aw, sw⟩
    ⟨w₀, h0, w0w, w0c⟩
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB.1.1
  have hcw : cP w ≠ w := hsp w hw
  have hlo : lo ≤ hi := by
    obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
    obtain ⟨t1, t2⟩ := hlh τ
    have := l.anti τ (Fin.zero_le (Fin.last n))
    omega
  let Bad : Set (Pl k) := {x | cP x ≠ x ∧ ¬ ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph}
  have fB : Bad.Finite := AttachedGaloisRepresentation.bad_fin I hL D irr sph
  have fE := eventually_cofinite.1 hae
  set B0 : Set (Pl k) := Bad ∪ ovP k p ∪ {x | ¬ ∀ (v : UnitarySimilitudeShimura.Over k x) ρ, cP x ≠ x → IsSplitLocalComponent D.q D.M Y x ρ → ρ.Sph →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat ρ))} with hB0
  have fB0 : B0.Finite := (fB.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).union fE
  have fA := fB0.union (fB0.image (conjPlace k))
  let S : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ S ↔ x ∈ B0 ∪ conjPlace k '' B0 := fun x => by simp only [S, Set.Finite.mem_toFinset]
  have cS : ∀ x ∈ S, cP x ∈ S := fun x q₀ => by
    rcases (mS x).1 q₀ with q | ⟨y, q, rfl⟩
    · exact (mS _).2 (.inr ⟨x, q, rfl⟩)
    · refine (mS _).2 (.inl ?_)
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  have sub0 : ∀ x ∈ B0, x ∈ S := fun x q => (mS x).2 (.inl q)
  have hSp : ∀ x ∈ ovP k p, x ∈ S := fun x q => sub0 x (.inl (.inr q))
  have good : ∀ x, x ∉ S → cP x ≠ x → (∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph) ∧
      ∀ (v : UnitarySimilitudeShimura.Over k x) ρ, IsSplitLocalComponent D.q D.M Y x ρ → ρ.Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat ρ)) :=
    fun x hx hc => by
    refine ⟨by_contra fun q => hx (sub0 x (.inl (.inl ⟨hc, q⟩))), fun v' ρ a b => ?_⟩
    by_contra q
    exact hx (sub0 x (.inr fun h => q (h v' ρ hc a b)))
  let lam : Pl k → Multiset ℂ := fun x => if h : ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph then AutomorphicTensorProduct.sat h.choose else 0
  have hlam : ∀ x, cP x ≠ x → ∀ ρ, IsSplitLocalComponent D.q D.M Y x ρ → ρ.Sph → lam x = AutomorphicTensorProduct.sat ρ := fun x hc ρ a b => by
    have h : ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph := ⟨ρ, a, b⟩
    simp only [lam, dif_pos h]
    exact (AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D irr hc a h.choose_spec.1) b).2
  have off : D.Off Y S lam := fun x hx hc => by
    obtain ⟨ρ, a, b⟩ := (good x (fun q => hx (Finset.mem_coe.2 q)) hc).1
    exact ⟨ρ, a, b, (hlam x hc ρ a b).symm⟩
  have hrS : ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (lam u)) :=
    fun u v' hu hc => by
    obtain ⟨⟨ρ, a, b⟩, f⟩ := good u hu hc
    rw [hlam u hc ρ a b]
    exact f v' ρ a b
  let T : Finset (Pl k) := {w, cP w}
  have mT : ∀ x, x ∈ T ↔ x = w ∨ x = cP w := fun x => by simp [T]
  have hT : ∀ x ∈ T, ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph := fun x hx => by
    rcases (mT x).1 hx with e | e
    · exact e ▸ ⟨ρw, aw, sw⟩
    · obtain ⟨ρ', a', -, b', -⟩ := AttachedGaloisRepresentation.loc_conj hL D rfl hcw aw
      exact e ▸ ⟨ρ', a', b'.2 sw⟩
  have Tc : ∀ x ∈ T, x ∈ ovP k p ∧ cP x ∈ T := fun x hx => by
    rcases (mT x).1 hx with e | e
    · exact ⟨e ▸ hw, (mT _).2 (.inr (by rw [e]))⟩
    · exact ⟨e ▸ AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hw, (mT _).2 (.inl (by rw [e, cc]))⟩
  obtain ⟨a, ha, hm⟩ := hFE k p ι n l l D D Y S T lam w₀ unr (fun x hx => ⟨hsp x hx, hSp x hx⟩) h0
    (fun e => ((mT _).1 e).elim w0w w0c) cS Tc (fun _ _ _ _ => rfl) irr sph off hT
  refine hCL p (n + 1) lo hi k v.P r hlo v.max ((UnitarySimilitudeShimura.Cg.nat_over v _).1 hw) hr sr fun m => ?_
  obtain ⟨J, fJ, Y', lam', b, h1, h2⟩ := hm m
  have hj : ∀ j, ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ AutomorphyLifting.X.IsCrystallineWeightsIn (n + 1) lo hi k v.P σ ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' j u)) := fun j => by
    obtain ⟨i1, i2, sc, o, tT, -⟩ := h1 j
    exact DefiniteFamilyMember.member I hU hG hCW ι hB hn D hlh hSp v hw hcw (hsp w₀ h0) i1 i2 sc o (tT w ((mT _).2 (.inl rfl)))
  choose σ q1 q2 q3 using hj
  exact ⟨J, fJ, σ, InverseFrobeniusTraces.FrS k (S : Set (Pl k)), InverseFrobeniusTraces.inverseFrobenii_subset_gal, InverseFrobeniusTraces.gal_subset_closure_inverseFrobenii S.finite_toSet,
    fun j => ⟨q1 j, q2 j⟩, fun Q hQ => InverseFrobeniusTraces.cong ι ha hrS (fun j => (h1 j).2.2.2.2.2) q3 h2 Q hQ⟩
end FramedDeformation.CrystallineBox
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.DefiniteBoxFamilyMember
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem member (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (hCW : CrystallineAnyWeight) (ι : Ql p ≃+* ℂ) (hB : IsLargeCMField k (n + 1)) (hn : 0 < n)
    {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
    {S : Finset (Pl k)} (hSp : ∀ x ∈ ovP k p, x ∈ S)
    {w w₀ : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hcw : cP w ≠ w) (h0c : cP w₀ ≠ w₀)
    {Y' : Submodule ℂ D.M.Y} {lam' : Pl k → Multiset ℂ} (i1 : IsIrreducibleSubrepresentation D.M Y') (i2 : IsSphericalAtInertPlaces D.q D.M Y')
    (sc : ∃ ρ, IsSplitLocalComponent D.q D.M Y' w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) (off : D.Off Y' S lam') (tw : ∃ ρ, IsSplitLocalComponent D.q D.M Y' w ρ ∧ ρ.Sph) :
    ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ _root_.Crystallinity.IsCrystallineInWeightRange ι l.a v.P σ ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' u)) := by
  obtain ⟨ρ₀, a₀, s₀⟩ := sc
  obtain ⟨Pi, hc, hs, hl⟩ := (hU k n hB l D Y' i1 i2).2 ⟨w₀, ρ₀, h0c, a₀, s₀⟩
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨σ, h1, h2, -, h4⟩ := hG k p ι (n + 1) Pi (Nat.succ_pos n) rc
  have sat : ∀ u, u ∉ S → cP u ≠ u → (Pi.loc u).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc u) = lam' u := fun u hu hc' => by
    obtain ⟨ρ, a, b, e⟩ := off u (fun q => hu (Finset.mem_coe.1 q)) hc'
    obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hc' a (hl u hc')) b
    exact ⟨s', e'.trans e⟩
  have Pw : (Pi.loc w).Sph := by
    obtain ⟨ρ, a, b⟩ := tw
    exact (AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hcw a (hl w hcw)) b).1
  have fN : {x : Pl k | ¬ (Pi.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi)
  have ae : ∀ᶠ x in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k x, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat (Pi.loc x))) := by
    refine eventually_cofinite.2 ((fN.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).subset fun x hx => ?_)
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact hx fun v' => h4 x v' q.2 q.1
  refine ⟨σ, h1, hCW k p ι n Pi l.a σ hn rc hc.2.2 h1 h2 ae w v hw Pw, fun u v' hu hc' => ?_⟩
  · obtain ⟨s', e⟩ := sat u hu hc'
    rw [← e]
    exact h4 u v' (fun q => hu (hSp u q)) s'
end FramedDeformation.CrystallineBox.DefiniteBoxFamilyMember
namespace FramedDeformation.CrystallineBox

theorem crystallineDefiniteBoxOf_holds : CrystallineDefiniteBoxOf := by
  intro I hL hU hFE hG hCW hCL k _ _ p _ ι n l D Y r hn hB hsp irr sph hr sr hae w v hw ⟨ρw, aw, sw⟩
    ⟨w₀, h0, w0w, w0c⟩
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB.1.1
  have hcw : cP w ≠ w := hsp w hw
  let Bad : Set (Pl k) := {x | cP x ≠ x ∧ ¬ ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph}
  have fB : Bad.Finite := AttachedGaloisRepresentation.bad_fin I hL D irr sph
  have fE := eventually_cofinite.1 hae
  set B0 : Set (Pl k) := Bad ∪ ovP k p ∪ {x | ¬ ∀ (v : UnitarySimilitudeShimura.Over k x) ρ, cP x ≠ x → IsSplitLocalComponent D.q D.M Y x ρ → ρ.Sph →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat ρ))} with hB0
  have fB0 : B0.Finite := (fB.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).union fE
  have fA := fB0.union (fB0.image (conjPlace k))
  let S : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ S ↔ x ∈ B0 ∪ conjPlace k '' B0 := fun x => by simp only [S, Set.Finite.mem_toFinset]
  have cS : ∀ x ∈ S, cP x ∈ S := fun x q₀ => by
    rcases (mS x).1 q₀ with q | ⟨y, q, rfl⟩
    · exact (mS _).2 (.inr ⟨x, q, rfl⟩)
    · refine (mS _).2 (.inl ?_)
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  have sub0 : ∀ x ∈ B0, x ∈ S := fun x q => (mS x).2 (.inl q)
  have hSp : ∀ x ∈ ovP k p, x ∈ S := fun x q => sub0 x (.inl (.inr q))
  have good : ∀ x, x ∉ S → cP x ≠ x → (∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph) ∧
      ∀ (v : UnitarySimilitudeShimura.Over k x) ρ, IsSplitLocalComponent D.q D.M Y x ρ → ρ.Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat ρ)) :=
    fun x hx hc => by
    refine ⟨by_contra fun q => hx (sub0 x (.inl (.inl ⟨hc, q⟩))), fun v' ρ a b => ?_⟩
    by_contra q
    exact hx (sub0 x (.inr fun h => q (h v' ρ hc a b)))
  let lam : Pl k → Multiset ℂ := fun x => if h : ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph then AutomorphicTensorProduct.sat h.choose else 0
  have hlam : ∀ x, cP x ≠ x → ∀ ρ, IsSplitLocalComponent D.q D.M Y x ρ → ρ.Sph → lam x = AutomorphicTensorProduct.sat ρ := fun x hc ρ a b => by
    have h : ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph := ⟨ρ, a, b⟩
    simp only [lam, dif_pos h]
    exact (AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D irr hc a h.choose_spec.1) b).2
  have off : D.Off Y S lam := fun x hx hc => by
    obtain ⟨ρ, a, b⟩ := (good x (fun q => hx (Finset.mem_coe.2 q)) hc).1
    exact ⟨ρ, a, b, (hlam x hc ρ a b).symm⟩
  have hrS : ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (lam u)) :=
    fun u v' hu hc => by
    obtain ⟨⟨ρ, a, b⟩, f⟩ := good u hu hc
    rw [hlam u hc ρ a b]
    exact f v' ρ a b
  let T : Finset (Pl k) := {w, cP w}
  have mT : ∀ x, x ∈ T ↔ x = w ∨ x = cP w := fun x => by simp [T]
  have hT : ∀ x ∈ T, ∃ ρ, IsSplitLocalComponent D.q D.M Y x ρ ∧ ρ.Sph := fun x hx => by
    rcases (mT x).1 hx with e | e
    · exact e ▸ ⟨ρw, aw, sw⟩
    · obtain ⟨ρ', a', -, b', -⟩ := AttachedGaloisRepresentation.loc_conj hL D rfl hcw aw
      exact e ▸ ⟨ρ', a', b'.2 sw⟩
  have Tc : ∀ x ∈ T, x ∈ ovP k p ∧ cP x ∈ T := fun x hx => by
    rcases (mT x).1 hx with e | e
    · exact ⟨e ▸ hw, (mT _).2 (.inr (by rw [e]))⟩
    · exact ⟨e ▸ AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hw, (mT _).2 (.inl (by rw [e, cc]))⟩
  obtain ⟨a, ha, hm⟩ := hFE k p ι n l l D D Y S T lam w₀ unr (fun x hx => ⟨hsp x hx, hSp x hx⟩) h0
    (fun e => ((mT _).1 e).elim w0w w0c) cS Tc (fun _ _ _ _ => rfl) irr sph off hT
  refine hCL k p ι n l.a r w v unr hw l.anti l.cj hr sr fun m => ?_
  obtain ⟨J, fJ, Y', lam', b, h1, h2⟩ := hm m
  have hj : ∀ j, ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ _root_.Crystallinity.IsCrystallineInWeightRange ι l.a v.P σ ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S → cP u ≠ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' j u)) := fun j => by
    obtain ⟨i1, i2, sc, o, tT, -⟩ := h1 j
    exact DefiniteBoxFamilyMember.member I hU hG hCW ι hB hn D hSp v hw hcw (hsp w₀ h0) i1 i2 sc o (tT w ((mT _).2 (.inl rfl)))
  choose σ q1 q2 q3 using hj
  exact ⟨J, fJ, σ, InverseFrobeniusTraces.FrS k (S : Set (Pl k)), InverseFrobeniusTraces.inverseFrobenii_subset_gal, InverseFrobeniusTraces.gal_subset_closure_inverseFrobenii S.finite_toSet,
    fun j => ⟨q1 j, q2 j⟩, fun Q hQ => InverseFrobeniusTraces.cong ι ha hrS (fun j => (h1 j).2.2.2.2.2) q3 h2 Q hQ⟩
end FramedDeformation.CrystallineBox
end
end
