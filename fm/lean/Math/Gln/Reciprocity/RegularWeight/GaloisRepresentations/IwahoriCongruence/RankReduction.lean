import Gln.Reciprocity.RegularWeight.TraceFormula.IwahoriPlace.LocalTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.RefinementRoots
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.NilpotentPolynomials
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitSupercuspidal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorsCommute
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.SplitExtensionsRankOne
import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.SolubleChainField
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.CharpolyRankStep
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.FrobeniusCharpolyIsobaricSum EichlerShimuraIwahori.CharpolyWeightDeformation
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem cPol_directSum_character (I : SpectralInputs) (hU : Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : FsI) (hLim : TracePolynomialIdentityLimit) (hB : UnitarySimilitudeShimura.Base k E₀) (hBn2 : IsLargeCMField k (n + 1 + 1))
    (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {L l0 : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) {μ χ : Hecke k} {R : Finset (Pl k)}
    {u w : Pl k} {Pi : Cusp k (Fin (n + 1))} {α : Fin (n + 1) → ℂ}
    (he : ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧ (∃ (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1 + 1)) w)) (α' : Fin (n + 1 + 1) → ℂ),
        IsSplitLocalComponent DL.q DL.M Y w ρ ∧ HasIwahoriEigenvector ρ α' ∧ ms α' = twistedParameterSum μ (n + 1) 1 w (ms α) (AutomorphicTensorProduct.sat (χ.cusp.loc w))) ∧
      ∀ x, cP x ≠ x → x ∉ R → cP x ∉ R → x ≠ u → x ≠ cP u → x ≠ w → x ≠ cP w → (Pi.loc x).Sph → (χ.cusp.loc x).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y x ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (χ.cusp.loc x)))
    (rcχ : χ.cusp.IsRegularAlgebraicConjSelfDual) {ν : G → (Ol p)ˣ}
    (hν : AtS ι E₀ (ovP k p ∪ ↑R) (fun x => {(SymplecticTransfer.qv x : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc x (SymplecticTransfer.unif x) : ℂ))⁻¹}) (r1 ν))
    {rj : Rep (n + 1) (Ol p)} (hrG : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rj)
    (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hcw : cP w ≠ w) (χw : (χ.cusp.loc w).Sph) {w₀ : Pl k} (h0 : w₀ ∈ ovP k p)
    (ih : PolAt ι l0.a v w₀) (wR : w ∉ R) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) :
    HasCharpolyAtPrime ι k v.P rj (NormalizedHeckePolynomial (n + 1) w (ms α)) := by
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  obtain ⟨Y, y1, y2, ⟨ρ, α', hLoc, hIw, e⟩, y3⟩ := he
  obtain ⟨D0⟩ := ex_df I l0
  obtain ⟨c', hc', -, -, Fc⟩ := hGW k p ι 1 χ.cusp one_pos rcχ
  set B : Set (Pl k) := ovP k p ∪ ↑R ∪ {u} ∪ {w} ∪ {x | ¬ (Pi.loc x).Sph} ∪ {x | ¬ (χ.cusp.loc x).Sph} with hBd
  have fB : B.Finite := ((((finite_placesOver₄.union R.finite_toSet).union (Set.finite_singleton u)).union
    (Set.finite_singleton w)).union (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi))).union
    (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))
  have nB : ∀ {x}, x ∉ B → x ∉ ovP k p ∧ x ∉ (R : Set (Pl k)) ∧ x ≠ u ∧ x ≠ w ∧ (Pi.loc x).Sph ∧
      (χ.cusp.loc x).Sph := fun {x} h => by
    simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at h
    tauto
  have fA := fB.union (fB.image (conjPlace k))
  let A : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ A ↔ x ∈ B ∪ conjPlace k '' B := fun x => by simp only [A, Set.Finite.mem_toFinset]
  have mem : ∀ {x}, x ∉ (A : Set (Pl k)) → x ∉ ovP k p ∧ x ∉ R ∧ cP x ∉ R ∧ x ≠ u ∧ x ≠ cP u ∧ x ≠ w ∧ x ≠ cP w ∧
      (Pi.loc x).Sph ∧ (χ.cusp.loc x).Sph := fun {x} h => by
    have h' : x ∉ A := fun q => h (Finset.mem_coe.2 q)
    have a := nB fun q => h' ((mS x).2 (.inl q))
    have b := nB fun q => h' ((mS x).2 (.inr ⟨_, q, cc x⟩))
    exact ⟨a.1, fun q => a.2.1 (Finset.mem_coe.2 q), fun q => b.2.1 (Finset.mem_coe.2 q), a.2.2.1,
      fun q => b.2.2.1 (by rw [q, cc]), a.2.2.2.1, fun q => b.2.2.2.1 (by rw [q, cc]), a.2.2.2.2.1, a.2.2.2.2.2⟩
  have off : DL.Off Y (A : Set (Pl k)) fun x => twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (χ.cusp.loc x)) :=
    fun x hx hs => by
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mem hx
      exact y3 x hs m2 m3 m4 m5 m6 m7 m8 m9
  have ats := HeckePolynomialIsobaricSum.attachedOutside_box (ι := ι) (E₀ := E₀) (S := (A : Set (Pl k))) (Pi := Pi) (χ := χ) (μ := μ) hrG.1 hrG.2.1 hc'
    hν.1 (fun x v' hx hs => hrG.2.2 x v' (fun q => q.elim (mem hx).1 fun y => y (mem hx).2.2.2.2.2.2.2.1) hs)
    (fun x v' hx hs => Fc x v' (mem hx).1 (mem hx).2.2.2.2.2.2.2.2)
    (fun x v' hx hs => by
      have := hν.2.2 x v' (fun q => q.elim (mem hx).1 fun y => (mem hx).2.1 (Finset.mem_coe.1 y)) hs
      simpa [UnitaryTraceFormula.NormalizedHeckePolynomial] using this)
    (fun x hx hs => (mem hx).2.2.2.2.2.2.2.2)
  have hd := charpoly_weight_deformation I hU hGW hFs hLim ι DL D0 v hB hBn2 hsp y1 y2 A.finite_toSet off ats hw hcw h0 hLoc hIw ih
  rw [e] at hd
  have F := hν.2.2 w v (fun q => q.elim hw fun y => wR (Finset.mem_coe.1 y)) hspw
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_singleton, Multiset.prod_singleton] at F
  have e0 : ((SymplecticTransfer.qv w : ℂ) ^ ((((1 : ℕ) : ℂ) - 1) / 2)) = 1 := by norm_num
  rw [e0, one_mul] at F
  exact cPol_HP_of_spherical hd (Fc w v hw χw) F χw

theorem polarised_rank_reduction_step (I : SpectralInputs) (hU : Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : FsI) (hLim : TracePolynomialIdentityLimit) (ex3 : ExistsTwoCharactersOfWeight) (hB : UnitarySimilitudeShimura.Base k E₀) (unr : UnitaryLift.Unr k)
    (hBn2 : IsLargeCMField k (n + 1 + 1)) (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {L l0 : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L)
    {l' : AlgebraicWeight₂ (A0 k n)} {l₁ : AlgebraicWeight₂ (A0 k 0)} {μ : Hecke k} {R : Finset (Pl k)} (hR : UnrOff μ R) {ν : G → (Ol p)ˣ} {a}
    (hνc : LocalCoefficients.IsRChar ι (AttachedGaloisRepresentation.kap μ) a ν) {w : Pl k}
    (hev : ∀ (Pi : Cusp k (Fin (n + 1))) (P₁ : Cusp k (Fin (0 + 1))), Coh l'.a Pi → SphIn Pi → Coh l₁.a P₁ → SphIn P₁ →
      ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (Pi.loc u).Sph → (P₁.loc u).Sph → ∀ α : Fin (n + 1) → ℂ, w ≠ u → w ≠ cP u →
        HasIwahoriEigenvector (Pi.loc w) α → (P₁.loc w).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
          (∃ (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1 + 1)) w)) (α' : Fin (n + 1 + 1) → ℂ), IsSplitLocalComponent DL.q DL.M Y w ρ ∧ HasIwahoriEigenvector ρ α' ∧
            ms α' = twistedParameterSum μ (n + 1) 1 w (ms α) (AutomorphicTensorProduct.sat (P₁.loc w))) ∧
          ∀ x, cP x ≠ x → x ∉ R → cP x ∉ R → x ≠ u → x ≠ cP u → x ≠ w → x ≠ cP w → (Pi.loc x).Sph → (P₁.loc x).Sph →
            ∃ ρ, IsSplitLocalComponent DL.q DL.M Y x ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (P₁.loc x)))
    (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hcw : cP w ≠ w) (wR : w ∉ R) (cwR : cP w ∉ R) (hspw : UnitarySimilitudeShimura.SplitE E₀ w)
    {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) (ih : PolAt ι l0.a v w₀) : PolAt ι l'.a v w₀ := by
  intro Pi rj α hc' hs' hsc hα hr hss hF
  have hat : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rj :=
    ⟨hr, hss, fun u v' hu _ => hF u v' (fun q => hu (.inl q)) (by_contra fun q => hu (.inr q))⟩
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have fN : {x : Pl k | ¬ (Pi.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi)
  have fF : ((R : Set (Pl k)) ∪ conjPlace k '' (R : Set (Pl k)) ∪ {w, cP w} ∪ {x | ¬ (Pi.loc x).Sph}).Finite :=
    ((R.finite_toSet.union (R.finite_toSet.image _)).union (by simp)).union fN
  obtain ⟨u, hu, hu'⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff fF).nonempty
  have hu : cP u ≠ u := hu
  have uR : u ∉ R := fun q => hu' (.inl (.inl (.inl q)))
  have cuR : cP u ∉ R := fun q => hu' (.inl (.inl (.inr ⟨_, q, cc u⟩)))
  have wu : w ≠ u := fun q => hu' (.inl (.inr (by simp [q])))
  have wcu : w ≠ cP u := fun q => hu' (.inl (.inr (by simp [q, cc])))
  have Pu : (Pi.loc u).Sph := by
    by_contra q
    exact hu' (.inr q)
  obtain ⟨χ, χ', c1, c1', s1, s1', hT, hne⟩ := ex3 k unr ({w, cP w, u, cP u} : Finset (Pl k)) l₁.a w
    (fun τ i => by rw [l₁.cj, Subsingleton.elim i.rev i]) (by simp) hcw
  have hν := Crystallinity.TwistedDualForm.attached_char_inv_mul_norm_half (E₀ := E₀) hνc (Set.subset_union_left) (Set.subset_union_right) hR
  exact cPol_directSum_character I hU hGW hFs hLim hB hBn2 hsp DL
    (hev Pi χ.cusp hc' hs' c1 s1 u hu uR cuR Pu (hT u (by simp)).1 α wu wcu hα (hT w (by simp)).1)
    ⟨⟨_, c1.2.2⟩, c1.2.1⟩ hν hat v hw hcw (hT w (by simp)).1 h0 ih wR hspw

end EichlerShimuraIwahori.CharpolyRankStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.CharpolyRankDescent
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.CharpolyRankStep
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem polynomialAt_down (I : SpectralInputs) (hU : Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : FsI) (hLim : TracePolynomialIdentityLimit) (ex3 : ExistsTwoCharactersOfWeight) (hMU : CharactersUnramifiedAtPlaces) (hEG : EvGI)
    (n0 : 0 < n) (hB : UnitarySimilitudeShimura.Base k E₀) (hBn2 : IsLargeCMField k (n + 1 + 1)) (h3 : 3 ≤ Fintype.card (AutomorphicRepresentationsGL.CP k))
    (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p)
    (hspw : UnitarySimilitudeShimura.SplitE E₀ w) {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) {l0 : AlgebraicWeight₂ (A0 k (n + 1))} (ih : PolAt ι l0.a v w₀) :
    ∃ l' : AlgebraicWeight₂ (A0 k n), PolAt ι l'.a v w₀ := by
  have unr : UnitaryLift.Unr k := hBn2.1.1
  have hcw : cP w ≠ w := EichlerShimuraIwahori.FrobeniusTraceCongruence.split_ne hspw
  obtain ⟨μ, R, hμ, hR, hd⟩ := hMU k unr ({w, cP w} : Finset (Pl k))
  have wR : w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  have cwR : cP w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  obtain ⟨ν, a, hνc⟩ := Crystallinity.TwistedDualForm.ex_nu ι hμ
  obtain ⟨k₀, hk₀, hEv⟩ := hEG n n0
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  obtain ⟨i₀, i₁, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card (AutomorphicRepresentationsGL.CP k) by omega)
  obtain ⟨f, pos, fa, -, f0, f1, sg⟩ := ex_pos (n := n) (M := n + 1) k₀ hk₀ (fun _ _ => 0) ∅ i₀ i₁
    (Set.notMem_empty _) (Set.notMem_empty _) (by omega) (fun i hi => (Set.notMem_empty i hi).elim)
    (UnitaryTraceFormula.centralSignProduct W μ (n + 1) 1) (sign_eq_one_or_neg_one W μ _ _)
  obtain ⟨L, hLw⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) f fa
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i => sub (f i) {pos i}ᶜ (n + 1)) fun i => sub_anti (fa i) _
  obtain ⟨l₁, hl₁⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i => sub (f i) {pos i} 1) fun i a b h =>
    le_of_eq (congrArg _ (Fin.ext (by have := a.2; have := b.2; omega)))
  obtain ⟨DL⟩ := ex_df I L
  have ap0 : IsArithmeticProgressionAt k₀ (wt L) i₀ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f0 j⟩
  have ap1 : IsArithmeticProgressionAt k₀ (wt L) i₁ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f1 j⟩
  exact ⟨l', polarised_rank_reduction_step I hU hGW hFs hLim ex3 hB unr hBn2 hsp DL (l' := l') (l₁ := l₁) hR hνc
    (fun Pi P₁ e s e1 s1 u hu uR cuR su s1u β wu wcu hβ s1w => hEv k hBn2 h3 l' l₁ L DL i₀ i₁ pos W ne ap0 ap1
      (fun i => by rw [hl', hLw]) (fun i => by rw [hl₁, hLw]) Pi P₁ e s e1 s1 μ R hμ hR sg u hu uR cuR su s1u
      w β hcw wR cwR wu wcu hβ s1w)
    v hw hcw wR cwR hspw h0 ih⟩

end EichlerShimuraIwahori.CharpolyRankDescent
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.WeightProgressionFamily

theorem sub_congr {N a : ℕ} {f g : Fin N → ℤ} {S : Finset (Fin N)} (h : ∀ j ∈ S, f j = g j) :
    UnitaryTraceFormula.sub f S a = UnitaryTraceFormula.sub g S a := by
  funext i
  unfold UnitaryTraceFormula.sub
  split_ifs with hc
  · rw [h _ (Finset.orderEmbOfFin_mem S hc i)]
  · rfl

theorem sub_single {N : ℕ} (f : Fin N → ℤ) (s : Fin N) : UnitaryTraceFormula.sub f {s} 1 0 = f s + ((N : ℤ) - 1 - (s : ℕ)) := by
  unfold UnitaryTraceFormula.sub
  rw [dif_pos (Finset.card_singleton s)]
  simp [Finset.orderEmbOfFin_singleton]

theorem prog_anti (N k₀ : ℕ) (hk : 1 ≤ k₀) : Antitone fun j : Fin N => (0 : ℤ) - ((k₀ : ℤ) - 1) * (j : ℕ) :=
  fun a b h => by
    have : ((a : ℕ) : ℤ) ≤ (b : ℕ) := by exact_mod_cast h
    have : (0 : ℤ) ≤ (k₀ : ℤ) - 1 := by omega
    simp only
    nlinarith

theorem wtFam {C : Type} [Fintype C] [DecidableEq C] (n k₀ : ℕ) (hk : 1 ≤ k₀) (i₀ i₁ i₂ : C) (h02 : i₂ ≠ i₀)
    (h12 : i₂ ≠ i₁) (e : ℂ) (he : e = 1 ∨ e = -1) :
    ∃ (f : Fin (n + 1 + 1) → C → Fin (n + 1 + 1) → ℤ) (pos : C → Fin (n + 1 + 1)),
      (∀ t i, Antitone (f t i)) ∧ (∀ t j, f t i₀ j = 0 - ((k₀ : ℤ) - 1) * (j : ℕ)) ∧
      (∀ t j, f t i₁ j = 0 - ((k₀ : ℤ) - 1) * (j : ℕ)) ∧ e * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1 ∧
      (∀ t t' i, UnitaryTraceFormula.sub (f t i) {pos i}ᶜ (n + 1) = UnitaryTraceFormula.sub (f t' i) {pos i}ᶜ (n + 1)) ∧
      ∀ t t', UnitaryTraceFormula.sub (f t i₂) {pos i₂} 1 0 = UnitaryTraceFormula.sub (f t' i₂) {pos i₂} 1 0 → t = t' := by
  have pa := prog_anti (n + 1 + 1) k₀ hk
  rcases he with rfl | rfl
  · refine ⟨fun t i j => if i = i₀ ∨ i = i₁ then 0 - ((k₀ : ℤ) - 1) * (j : ℕ) else
      if i = i₂ ∧ j = 0 then ((t : ℕ) : ℤ) else 0, fun _ => 0, fun t i => ?_, fun t j => by simp,
      fun t j => by simp, by simp, fun t t' i => sub_congr fun j hj => ?_, fun t t' h => ?_⟩
    · by_cases c : i = i₀ ∨ i = i₁
      · simp only [c, if_true]; exact pa
      · intro a b hab
        simp only [c, if_false]
        have : (a : ℕ) ≤ b := hab
        split_ifs with h1 h2 h2 <;> first | exact le_rfl | positivity |
          (exfalso; exact h2 ⟨h1.1, Fin.ext (by have := h1.2; simp only [Fin.ext_iff, Fin.val_zero] at this ⊢; omega)⟩)
    · simp only [Finset.mem_compl, Finset.mem_singleton] at hj
      simp [hj]
    · rw [sub_single, sub_single] at h
      simp [h02, h12] at h
      exact Fin.ext (by omega)
  · refine ⟨fun t i j => if i = i₀ ∨ i = i₁ then 0 - ((k₀ : ℤ) - 1) * (j : ℕ) else
      if i = i₂ then (if (j : ℕ) = 0 then ((n + 2 : ℕ) : ℤ) else if (j : ℕ) = 1 then ((t : ℕ) : ℤ) else 0) else 0,
      fun i => if i = i₂ then 1 else 0, fun t i => ?_, fun t j => by simp, fun t j => by simp, ?_,
      fun t t' i => sub_congr fun j hj => ?_, fun t t' h => ?_⟩
    · by_cases c : i = i₀ ∨ i = i₁
      · simp only [c, if_true]; exact pa
      · intro a b hab
        simp only [c, if_false]
        have : (a : ℕ) ≤ b := hab
        have : (t : ℕ) < n + 2 := t.2
        split_ifs <;> omega
    · rw [Finset.prod_eq_single i₂ (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · by_cases c : i = i₂
      · subst c
        simp only [if_true, Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff, Fin.val_one] at hj
        simp [hj, h02, h12]
      · simp [c]
    · rw [sub_single, sub_single] at h
      simp [h02, h12] at h
      exact Fin.ext (by omega)

end EichlerShimuraIwahori.WeightProgressionFamily
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.TraceFunctionalTransversal
open EichlerShimuraIwahori.CharpolyOfTraceLimit

section
variable {l : ℕ} [Fact l.Prime] {k : Fld} {N : ℕ}

theorem good_of_psi (r : Rep N (Ol l)) (a : ℕ → Ol l) (φ : G) (hφ : φ ∈ Gal k) (c : Fin N → Ol l) (hc : ∀ i, c i ≠ 0)
    (ha : ∀ i ≤ N, a i ≠ 0) (hr : IsRep (Gal k) r) (Mem : Rep N (Ol l) → (ℕ → Ol l) → Prop)
    (Ψ : MvPolynomial (Gal k ⊕ ℕ) (Ol l))
    (hΨ : ∀ ρ b, IsRep (Gal k) ρ → Mem ρ b → ¬ Good φ c ρ b →
      MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) Ψ = 0)
    (hΨr : MvPolynomial.eval (Sum.elim (fun g : Gal k => (r g).val.trace) a) Ψ ≠ 0)
    (hcl : ∀ Q : MvPolynomial (Gal k ⊕ ℕ) (Ol l), (∀ ρ b, IsRep (Gal k) ρ → Mem ρ b →
      MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) Q = 0) →
      MvPolynomial.eval (Sum.elim (fun g : Gal k => (r g).val.trace) a) Q = 0) :
    Good φ c r a := by
  refine ⟨ha, ?_⟩
  have hi : φ⁻¹ ∈ Gal k := (Gal k).inv_mem hφ
  have hg : ∀ j, φ⁻¹ ^ j ∈ Gal k := fun j => (Gal k).pow_mem hi j
  have hdet : (gen r φ⁻¹).val.det ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det (gen r φ⁻¹)).ne_zero
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
  refine charpoly_eq_prod_of_trace_pow₂ _ hdet (rootsL c a) (lam_ne c a hc ha) fun j hj => ?_
  have h0 := hcl (Ψ * trPoly c ⟨φ⁻¹ ^ j, hg j⟩ j) fun ρ b hρ hm => by
    rw [map_mul]
    by_cases hgd : Good φ c ρ b
    · have e := eval_trPoly_eq_prod_pow_mul_trace_sub c ρ b ⟨φ⁻¹ ^ j, hg j⟩ j hgd.1
      rw [gen_pow (Gal k) ρ hρ.1 φ⁻¹ hi j, trace_pow_of_charpoly_eq_prod _ _ hgd.2 j, sub_self, mul_zero] at e
      rw [show MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) (trPoly c ⟨φ⁻¹ ^ j, hg j⟩ j) = 0 from
        Subtype.ext e, mul_zero]
    · rw [hΨ ρ b hρ hm hgd, zero_mul]
  rw [map_mul] at h0
  have h1 := (mul_eq_zero.1 h0).resolve_left hΨr
  have e := eval_trPoly_eq_prod_pow_mul_trace_sub c r a ⟨φ⁻¹ ^ j, hg j⟩ j ha
  rw [h1, map_zero, gen_pow (Gal k) r hr.1 φ⁻¹ hi j] at e
  have hD : (∏ i : Fin N, (a i : Ql l)) ^ j ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => coe_ne (ha i i.2.le))
  exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left hD)
end

theorem exists_finite_galois_transversal (k L : Fld) (hL : FiniteDimensional ℚ L) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ Gal k) ∧ ∀ g ∈ Gal k, ∃ t ∈ T, t⁻¹ * g ∈ Gal L := by
  classical
  let res : G → (L →ₐ[ℚ] Qb) := fun g => (g : Qb →ₐ[ℚ] Qb).comp L.val
  have ex : ∀ f : L →ₐ[ℚ] Qb, ∃ t : G, (f ∈ res '' (Gal k : Set G)) → t ∈ Gal k ∧ res t = f := fun f => by
    by_cases h : f ∈ res '' (Gal k : Set G)
    · obtain ⟨t, ht, e⟩ := h
      exact ⟨t, fun _ => ⟨ht, e⟩⟩
    · exact ⟨1, fun q => (h q).elim⟩
  choose pick hpick using ex
  refine ⟨Finset.univ.filter (fun f => f ∈ res '' (Gal k : Set G)) |>.image pick, fun t ht => ?_, fun g hg => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ht
    exact (hpick f (Finset.mem_filter.1 hf).2).1
  · have hm : res g ∈ res '' (Gal k : Set G) := ⟨g, hg, rfl⟩
    refine ⟨pick (res g), Finset.mem_image.2 ⟨res g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩, ?_⟩
    obtain ⟨-, e⟩ := hpick _ hm
    show (pick (res g))⁻¹ * g ∈ L.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 : (pick (res g)) x = g x := congrArg (fun f : L →ₐ[ℚ] Qb => f ⟨x, hx⟩) e
    rw [AlgEquiv.mul_apply, ← h1]
    exact AlgEquiv.symm_apply_apply _ _

end EichlerShimuraIwahori.TraceFunctionalTransversal
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.DirectSumTraceFunctional
open EichlerShimuraIwahori.CharpolyOfTraceLimit EichlerShimuraIwahori.TraceFunctionalTransversal EichlerShimuraIwahori.MonomialNonvanishingStatements

theorem trace_blk {A : Type} [CommRing A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (U : Matrix (Fin 1) (Fin 1) A) :
    (_root_.UnitaryTraceFormula.HeckePolynomialLimits.blk M U).trace = M.trace + U 0 0 := by
  simp [Matrix.trace, Fin.sum_univ_castSucc]

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem trace_generic_directSum (R₁ : _root_.AutomorphyLiftingStatement.Rep (n + 1) (_root_.AutomorphyLiftingStatement.Ol p)) (c' : _root_.AutomorphyLiftingStatement.Rep 1 (_root_.AutomorphyLiftingStatement.Ol p)) (g : _root_.CharactersWithLocalConditions.G) :
    (_root_.AutomorphyLiftingStatement.gen (_root_.UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter R₁ c') g).val.trace = (_root_.AutomorphyLiftingStatement.gen R₁ g).val.trace + (_root_.AutomorphyLiftingStatement.gen c' g).val 0 0 := by
  rw [UnitaryTraceFormula.HeckePolynomialLimits.generic_directSumWithCharacter_val, trace_blk]

theorem trace_eq_zero_iff_generic_trace_eq_zero (ρ : _root_.AutomorphyLiftingStatement.Rep (n + 1) (_root_.AutomorphyLiftingStatement.Ol p)) (g : _root_.CharactersWithLocalConditions.G) : (ρ g).val.trace = 0 ↔ (_root_.AutomorphyLiftingStatement.gen ρ g).val.trace = 0 := by
  rw [_root_.EichlerShimuraIwahori.CharpolyOfTraceLimit.tr_gen]
  exact ⟨fun h => by rw [h, map_zero], fun h => _root_.Subtype.ext (by simpa using h)⟩

theorem psi_ex (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) {k : _root_.CharactersWithLocalConditions.Fld} [NumberField k] (B : Finset ℕ) (hq : (n + 1 + 1).Prime)
    (R₁ : _root_.AutomorphyLiftingStatement.Rep (n + 1) (_root_.AutomorphyLiftingStatement.Ol p)) (c' : _root_.AutomorphyLiftingStatement.Rep 1 (_root_.AutomorphyLiftingStatement.Ol p)) (c : _root_.CharactersWithLocalConditions.G → (_root_.AutomorphyLiftingStatement.Ol p)ˣ) (hc' : ∀ g, (_root_.AutomorphyLiftingStatement.gen c' g).val 0 0 = ((c g : _root_.AutomorphyLiftingStatement.Ol p) : _root_.AutomorphyLiftingStatement.Ql p))
    (hR : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal k) R₁) (hS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (_root_.CharactersWithLocalConditions.Gal k) (_root_.AutomorphyLiftingStatement.gen R₁)) (hcH : IsHom (_root_.CharactersWithLocalConditions.Gal k) c)
    (hne : ∀ L : _root_.CharactersWithLocalConditions.Fld, FiniteDimensional ℚ L → ∀ v : Fin (n + 1) → _root_.AutomorphyLiftingStatement.Ql p,
      (∀ h ∈ _root_.CharactersWithLocalConditions.Gal L ⊓ _root_.CharactersWithLocalConditions.Gal k, (_root_.AutomorphyLiftingStatement.gen R₁ h).val *ᵥ v = ((c h : _root_.AutomorphyLiftingStatement.Ol p) : _root_.AutomorphyLiftingStatement.Ql p) • v) → v = 0) :
    ∃ Ψ : MvPolynomial (_root_.CharactersWithLocalConditions.Gal k ⊕ ℕ) (_root_.AutomorphyLiftingStatement.Ol p),
      (∀ ρ : _root_.AutomorphyLiftingStatement.Rep (n + 1 + 1) (_root_.AutomorphyLiftingStatement.Ol p), _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal k) ρ → (∀ P : Ideal _root_.CharactersWithLocalConditions.Zb, P.IsMaximal → _root_.AutomorphyLiftingStatement.Off B P → Unram k P ρ) →
        MonomialRepresentationLines.IsMonomialRep k ρ → ∀ b, MvPolynomial.eval (_root_.Sum.elim (fun g : _root_.CharactersWithLocalConditions.Gal k => (ρ g).val.trace) b) Ψ = 0) ∧
      ∀ a, MvPolynomial.eval (_root_.Sum.elim (fun g : _root_.CharactersWithLocalConditions.Gal k => (_root_.UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter R₁ c' g).val.trace) a) Ψ ≠ 0 := by
  classical
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨L, fL, gL, hL⟩ := hK k B (n + 1 + 1) p fk hq
  have hLk : _root_.CharactersWithLocalConditions.Gal L ≤ _root_.CharactersWithLocalConditions.Gal k := IntermediateField.fixingSubgroup_antitone gL.1
  obtain ⟨T, hT, hTg⟩ := exists_finite_galois_transversal k L fL
  have nv := hV k L (n + 1) p R₁ c fk fL gL hR hS hcH (fun v hv => hne L fL v fun h hh => hv h hh.1)
  have ex : ∀ t : _root_.CharactersWithLocalConditions.G, ∃ h : _root_.CharactersWithLocalConditions.G, t ∈ _root_.CharactersWithLocalConditions.Gal k → h ∈ _root_.CharactersWithLocalConditions.Gal L ∧
      (_root_.AutomorphyLiftingStatement.gen R₁ (t * h)).val.trace + ((c (t * h) : _root_.AutomorphyLiftingStatement.Ol p) : _root_.AutomorphyLiftingStatement.Ql p) ≠ 0 := fun t => by
    by_cases ht : t ∈ _root_.CharactersWithLocalConditions.Gal k
    · obtain ⟨h, hh, e⟩ := nv t ht
      exact ⟨h, fun _ => ⟨hh, e⟩⟩
    · exact ⟨1, fun q => (ht q).elim⟩
  choose hf hhf using ex
  have mem : ∀ t ∈ T, t * hf t ∈ _root_.CharactersWithLocalConditions.Gal k := fun t ht => (_root_.CharactersWithLocalConditions.Gal k).mul_mem (hT t ht) (hLk ((hhf t (hT t ht)).1))
  refine ⟨∏ t ∈ T.attach, _root_.MvPolynomial.X (Sum.inl ⟨t.1 * hf t.1, mem t.1 t.2⟩), fun ρ hρ hu hm b => ?_, fun a => ?_⟩
  · obtain ⟨g₀, hg₀, h0⟩ := hL ρ hρ hu hm
    obtain ⟨t, ht, htg⟩ := hTg g₀ hg₀
    rw [map_prod]
    refine Finset.prod_eq_zero (i := ⟨t, ht⟩) (Finset.mem_attach _ _) ?_
    simp only [MvPolynomial.eval_X, Sum.elim_inl]
    have hx : (t⁻¹ * g₀)⁻¹ * hf t ∈ _root_.CharactersWithLocalConditions.Gal L := (_root_.CharactersWithLocalConditions.Gal L).mul_mem ((_root_.CharactersWithLocalConditions.Gal L).inv_mem htg) (hhf t (hT t ht)).1
    have e := h0 _ hx
    rw [show g₀ * ((t⁻¹ * g₀)⁻¹ * hf t) = t * hf t by group] at e
    exact (trace_eq_zero_iff_generic_trace_eq_zero ρ _).2 e
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun t _ => ?_
    simp only [MvPolynomial.eval_X, Sum.elim_inl]
    intro e
    have e2 := (trace_eq_zero_iff_generic_trace_eq_zero (n := n + 1) (_root_.UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter R₁ c') _).1 e
    rw [trace_generic_directSum, hc'] at e2
    exact (hhf t.1 (hT t.1 t.2)).2 e2

end EichlerShimuraIwahori.DirectSumTraceFunctional
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.TraceFunctionalLimit
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.CharpolyOfTraceLimit EichlerShimuraIwahori.HeckeRootPowerCriterion EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.CharpolyAdicLimit EichlerShimuraIwahori.CharpolyWeightDeformation EichlerShimuraIwahori.TraceFunctionalTransversal EichlerShimuraIwahori.DirectSumTraceFunctional EichlerShimuraIwahori.SupercuspidalApproximants EichlerShimuraIwahori.FrobeniusTraceCongruence₂ EichlerShimuraIwahori.MonomialNonvanishingStatements
variable {k : _root_.CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lim_psi (I : SpectralInputs) (hU : _root_.UnitaryTraceFormula.Up) (hG : WeakGaloisRepresentationsOfCuspForms) (hFs2 : FsI2) (hLim : TracePolynomialIdentityLimit) (hPM : SupercuspidalApproximantCharpoly) (hPLC : PlaceSplittingProperties)
    (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) (ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ) {E₀ : _root_.CharactersWithLocalConditions.Fld}
    {l l' : _root_.UnitaryTraceFormula.AlgebraicWeight₂ (A0 k (n + 1))} (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') {Y : Submodule ℂ D.M.Y} {S : Set (_root_.AdelicSymplecticBasics.Pl k)} {lam : _root_.AdelicSymplecticBasics.Pl k → Multiset ℂ}
    {R₁ : _root_.AutomorphyLiftingStatement.Rep (n + 1) (_root_.AutomorphyLiftingStatement.Ol p)} {c' : _root_.AutomorphyLiftingStatement.Rep 1 (_root_.AutomorphyLiftingStatement.Ol p)} {c : _root_.CharactersWithLocalConditions.G → (_root_.AutomorphyLiftingStatement.Ol p)ˣ} {w : _root_.AdelicSymplecticBasics.Pl k} (v : _root_.UnitarySimilitudeShimura.Over k w) {w₀ : _root_.AdelicSymplecticBasics.Pl k}
    {ρ : _root_.AutomorphicComparison.Rp (GLv (Fin (n + 1 + 1)) w)} {α : Fin (n + 1 + 1) → ℂ} (hb : _root_.UnitarySimilitudeShimura.Base k E₀) (hB : _root_.UnitaryTraceFormula.IsLargeCMField k (n + 1 + 1))
    (hsp : ∀ u ∈ ovP k p, _root_.UnitaryLift.cP (E := k) u ≠ u) (irr : _root_.UnitaryBaseChange.IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (fS : S.Finite)
    (off : D.Off Y S lam) (ats : _root_.UnitaryTraceFormula.AtS ι E₀ S lam (_root_.UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter R₁ c'))
    (hw : w ∉ ovP k p) (hcw : _root_.UnitaryLift.cP w ≠ w) (h0 : w₀ ∈ ovP k p) (lw : IsSplitLocalComponent D.q D.M Y w ρ) (sw : HasIwahoriEigenvector ρ α)
    (hpr : (n + 1 + 1).Prime) (hod : Odd (n + 1 + 1)) (hnp : n + 1 + 1 ≠ p)
    (hc' : ∀ g, (_root_.AutomorphyLiftingStatement.gen c' g).val 0 0 = ((c g : _root_.AutomorphyLiftingStatement.Ol p) : _root_.AutomorphyLiftingStatement.Ql p)) (hR : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal k) R₁) (hS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (_root_.CharactersWithLocalConditions.Gal k) (_root_.AutomorphyLiftingStatement.gen R₁))
    (hcH : IsHom (_root_.CharactersWithLocalConditions.Gal k) c) (hne : ∀ L : _root_.CharactersWithLocalConditions.Fld, FiniteDimensional ℚ L → ∀ x : Fin (n + 1) → _root_.AutomorphyLiftingStatement.Ql p,
      (∀ h ∈ _root_.CharactersWithLocalConditions.Gal L ⊓ _root_.CharactersWithLocalConditions.Gal k, (_root_.AutomorphyLiftingStatement.gen R₁ h).val *ᵥ x = ((c h : _root_.AutomorphyLiftingStatement.Ol p) : _root_.AutomorphyLiftingStatement.Ql p) • x) → x = 0) :
    HasCharpolyAtPrime ι k v.P (_root_.UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter R₁ c') (_root_.UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1 + 1) w (_root_.EichlerShimuraIwahori.ms α)) := by
  obtain ⟨S₁, cS, hSp, hS', hwS⟩ := ex_S1 (p := p) S fS w
  obtain ⟨B, -, -, hBS⟩ := (hPLC.2.2.1 k).2.2.2.2 (S₁ : Set (_root_.AdelicSymplecticBasics.Pl k)) S₁.finite_toSet
  obtain ⟨Ψ, hΨ, hΨr⟩ := psi_ex hK hV B hpr R₁ c' c hc' hR hS hcH hne
  have unr : _root_.UnitaryLift.Unr k := hB.1.1
  have off₁ : D.Off Y (S₁ : Set (_root_.AdelicSymplecticBasics.Pl k)) lam := fun x hx hc => off x (fun q => hx (Finset.mem_coe.2 (hS' x q))) hc
  have hrS : ∀ (x : _root_.AdelicSymplecticBasics.Pl k) (v' : _root_.UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P (_root_.UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter R₁ c') (_root_.UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1 + 1) x (lam x)) :=
    fun x v' hx hsx => ats.2.2 x v' (fun q => hx (hS' x q)) hsx
  intro φ hφ
  let Mem : _root_.AutomorphyLiftingStatement.Rep (n + 1 + 1) (_root_.AutomorphyLiftingStatement.Ol p) → (ℕ → _root_.AutomorphyLiftingStatement.Ol p) → Prop := fun σ b =>
    _root_.EichlerShimuraIwahori.CharpolyOfTraceLimit.Good φ (cPow (n + 1 + 1) (Ideal.absNorm w.asIdeal)) σ b ∨
      ((∀ P : Ideal _root_.CharactersWithLocalConditions.Zb, P.IsMaximal → _root_.AutomorphyLiftingStatement.Off B P → Unram k P σ) ∧ MonomialRepresentationLines.IsMonomialRep k σ)
  obtain ⟨u, hu, L⟩ := EichlerShimuraIwahori.CharpolyAdicLimitRefined.lim_core2 hLim ι hb D' S₁ ats.1 hrS
    (hFs2 k p ι (n + 1) l l' D D' Y S₁ lam w₀ w ρ α unr (fun x hx => ⟨hsp x hx, hSp x hx⟩) h0 cS hwS hw hcw irr sph
      off₁ lw sw) Mem
    fun Y' lam' α' u' i1 i2 scA off' loc hu' => memberM I hU hG hPM hPLC ι hB D' hSp B
      (fun x v' q => hBS x v' q) v hw hcw h0 hsp hpr hod hnp i1 i2 scA off' loc hu' φ hφ
  have ha : ∀ i ≤ n + 1 + 1, _root_.EichlerShimuraIwahori.FrobeniusTraceCongruence₂.trunc (n + 1) u i ≠ 0 := fun i hi e =>
    _root_.EichlerShimuraIwahori.IwahoriPolynomialFrobeniusNilpotent.uEigenvalue_ne_zero₂ w α sw.1 (fundamentalCoweight (n + 1 + 1) i) (by rw [← hu i hi, e]; simp)
  have g := good_of_psi (_root_.UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter R₁ c') (_root_.EichlerShimuraIwahori.FrobeniusTraceCongruence₂.trunc (n + 1) u) φ hφ.1 _ (cPow_ne_zero (absNorm_place_ne_zero w)) ha ats.1 Mem Ψ
    (fun σ b hσ hm hng => hm.elim (fun q => (hng q).elim) fun q => hΨ σ hσ q.1 q.2 b) (hΨr _) L
  exact (_root_.EichlerShimuraIwahori.HeckeRootPowerCriterion.good_iff ι w α sw.1 (_root_.EichlerShimuraIwahori.FrobeniusTraceCongruence₂.trunc (n + 1) u) hu φ _).2 g

end EichlerShimuraIwahori.TraceFunctionalLimit
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.TraceFunctionalIsobaricSum
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.FrobeniusCharpolyIsobaricSum EichlerShimuraIwahori.MonomialNonvanishingStatements
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : _root_.CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ} {E₀ : _root_.CharactersWithLocalConditions.Fld} {n : ℕ}

theorem box_psi (I : SpectralInputs) (hU : _root_.UnitaryTraceFormula.Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs2 : FsI2) (hLim : TracePolynomialIdentityLimit) (hPM : SupercuspidalApproximantCharpoly) (hPLC : PlaceSplittingProperties)
    (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) (hB : _root_.UnitarySimilitudeShimura.Base k E₀) (hBn2 : _root_.UnitaryTraceFormula.IsLargeCMField k (n + 1 + 1))
    (hsp : ∀ u ∈ ovP k p, _root_.UnitaryLift.cP (E := k) u ≠ u) {L : _root_.UnitaryTraceFormula.AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) {μ χ : Hecke k} {R : Finset (_root_.AdelicSymplecticBasics.Pl k)}
    {u w : _root_.AdelicSymplecticBasics.Pl k} {Pi : _root_.AutomorphicRepresentationsGL.Cusp k (Fin (n + 1))} {α : Fin (n + 1) → ℂ}
    (he : ∃ Y, _root_.UnitaryBaseChange.IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧ (∃ (ρ : _root_.AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1 + 1)) w)) (α' : Fin (n + 1 + 1) → ℂ),
        IsSplitLocalComponent DL.q DL.M Y w ρ ∧ HasIwahoriEigenvector ρ α' ∧ _root_.EichlerShimuraIwahori.ms α' = _root_.UnitaryTraceFormula.twistedParameterSum μ (n + 1) 1 w (_root_.EichlerShimuraIwahori.ms α) (_root_.AutomorphicTensorProduct.sat (χ.cusp.loc w))) ∧
      ∀ x, _root_.UnitaryLift.cP x ≠ x → x ∉ R → _root_.UnitaryLift.cP x ∉ R → x ≠ u → x ≠ _root_.UnitaryLift.cP u → x ≠ w → x ≠ _root_.UnitaryLift.cP w → (Pi.loc x).Sph → (χ.cusp.loc x).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y x ρ ∧ ρ.Sph ∧ _root_.AutomorphicTensorProduct.sat ρ = _root_.UnitaryTraceFormula.twistedParameterSum μ (n + 1) 1 x (_root_.AutomorphicTensorProduct.sat (Pi.loc x)) (_root_.AutomorphicTensorProduct.sat (χ.cusp.loc x)))
    {c0 : _root_.AutomorphyLiftingStatement.Rep 1 (_root_.AutomorphyLiftingStatement.Ol p)} (hc0 : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal k) c0)
    (Fc : ∀ x (v' : _root_.UnitarySimilitudeShimura.Over k x), x ∉ ovP k p → UnitarySimilitudeShimura.SplitE E₀ x → (χ.cusp.loc x).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P c0 (_root_.UnitaryTraceFormula.NormalizedHeckePolynomial 1 x (_root_.AutomorphicTensorProduct.sat (χ.cusp.loc x)))) {ν : _root_.CharactersWithLocalConditions.G → (_root_.AutomorphyLiftingStatement.Ol p)ˣ}
    (hν : _root_.UnitaryTraceFormula.AtS ι E₀ (ovP k p ∪ ↑R) (fun x => {(_root_.SymplecticTransfer.qv x : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc x (_root_.SymplecticTransfer.unif x) : ℂ))⁻¹}) (_root_.WeilDeligneTheory.r1 ν))
    {rj : _root_.AutomorphyLiftingStatement.Rep (n + 1) (_root_.AutomorphyLiftingStatement.Ol p)} (hrG : _root_.UnitaryTraceFormula.AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => _root_.AutomorphicTensorProduct.sat (Pi.loc x)) rj)
    (v : _root_.UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hcw : _root_.UnitaryLift.cP w ≠ w) (χw : (χ.cusp.loc w).Sph) {w₀ : _root_.AdelicSymplecticBasics.Pl k} (h0 : w₀ ∈ ovP k p)
    (wR : w ∉ R) (hspw : UnitarySimilitudeShimura.SplitE E₀ w)
    (hpr : (n + 1 + 1).Prime) (hod : Odd (n + 1 + 1)) (hnp : n + 1 + 1 ≠ p) {c : _root_.CharactersWithLocalConditions.G → (_root_.AutomorphyLiftingStatement.Ol p)ˣ}
    (hcv : ∀ g, (_root_.AutomorphyLiftingStatement.gen (_root_.TensorProductLifting.tw c0 (ν ^ (n + 1))) g).val 0 0 = ((c g : _root_.AutomorphyLiftingStatement.Ol p) : _root_.AutomorphyLiftingStatement.Ql p)) (hcH : IsHom (_root_.CharactersWithLocalConditions.Gal k) c)
    (hne : ∀ L : _root_.CharactersWithLocalConditions.Fld, FiniteDimensional ℚ L → ∀ x : Fin (n + 1) → _root_.AutomorphyLiftingStatement.Ql p,
      (∀ h ∈ _root_.CharactersWithLocalConditions.Gal L ⊓ _root_.CharactersWithLocalConditions.Gal k, (_root_.AutomorphyLiftingStatement.gen (_root_.TensorProductLifting.tw rj ν) h).val *ᵥ x = ((c h : _root_.AutomorphyLiftingStatement.Ol p) : _root_.AutomorphyLiftingStatement.Ql p) • x) → x = 0) :
    HasCharpolyAtPrime ι k v.P rj (_root_.UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (_root_.EichlerShimuraIwahori.ms α)) := by
  have cc : ∀ x : _root_.AdelicSymplecticBasics.Pl k, _root_.UnitaryLift.cP (_root_.UnitaryLift.cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  obtain ⟨Y, y1, y2, ⟨ρ, α', hLoc, hIw, e⟩, y3⟩ := he
  set B : Set (_root_.AdelicSymplecticBasics.Pl k) := ovP k p ∪ ↑R ∪ {u} ∪ {w} ∪ {x | ¬ (Pi.loc x).Sph} ∪ {x | ¬ (χ.cusp.loc x).Sph} with hBd
  have fB : B.Finite := ((((finite_placesOver₄.union R.finite_toSet).union (Set.finite_singleton u)).union
    (Set.finite_singleton w)).union (eventually_cofinite.1 (_root_.BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi))).union
    (eventually_cofinite.1 (_root_.BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))
  have nB : ∀ {x}, x ∉ B → x ∉ ovP k p ∧ x ∉ (R : Set (_root_.AdelicSymplecticBasics.Pl k)) ∧ x ≠ u ∧ x ≠ w ∧ (Pi.loc x).Sph ∧
      (χ.cusp.loc x).Sph := fun {x} h => by
    simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at h
    tauto
  have fA := fB.union (fB.image (conjPlace k))
  let A : Finset (_root_.AdelicSymplecticBasics.Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ A ↔ x ∈ B ∪ conjPlace k '' B := fun x => by simp only [A, Set.Finite.mem_toFinset]
  have mem : ∀ {x}, x ∉ (A : Set (_root_.AdelicSymplecticBasics.Pl k)) → x ∉ ovP k p ∧ x ∉ R ∧ _root_.UnitaryLift.cP x ∉ R ∧ x ≠ u ∧ x ≠ _root_.UnitaryLift.cP u ∧ x ≠ w ∧ x ≠ _root_.UnitaryLift.cP w ∧
      (Pi.loc x).Sph ∧ (χ.cusp.loc x).Sph := fun {x} h => by
    have h' : x ∉ A := fun q => h (Finset.mem_coe.2 q)
    have a := nB fun q => h' ((mS x).2 (.inl q))
    have b := nB fun q => h' ((mS x).2 (.inr ⟨_, q, cc x⟩))
    exact ⟨a.1, fun q => a.2.1 (Finset.mem_coe.2 q), fun q => b.2.1 (Finset.mem_coe.2 q), a.2.2.1,
      fun q => b.2.2.1 (by rw [q, cc]), a.2.2.2.1, fun q => b.2.2.2.1 (by rw [q, cc]), a.2.2.2.2.1, a.2.2.2.2.2⟩
  have off : DL.Off Y (A : Set (_root_.AdelicSymplecticBasics.Pl k)) fun x => _root_.UnitaryTraceFormula.twistedParameterSum μ (n + 1) 1 x (_root_.AutomorphicTensorProduct.sat (Pi.loc x)) (_root_.AutomorphicTensorProduct.sat (χ.cusp.loc x)) :=
    fun x hx hs => by
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mem hx
      exact y3 x hs m2 m3 m4 m5 m6 m7 m8 m9
  have ats := HeckePolynomialIsobaricSum.attachedOutside_box (ι := ι) (E₀ := E₀) (S := (A : Set (_root_.AdelicSymplecticBasics.Pl k))) (Pi := Pi) (χ := χ) (μ := μ) hrG.1 hrG.2.1 hc0
    hν.1 (fun x v' hx hs => hrG.2.2 x v' (fun q => q.elim (mem hx).1 fun y => y (mem hx).2.2.2.2.2.2.2.1) hs)
    (fun x v' hx hs => Fc x v' (mem hx).1 hs (mem hx).2.2.2.2.2.2.2.2)
    (fun x v' hx hs => by
      have := hν.2.2 x v' (fun q => q.elim (mem hx).1 fun y => (mem hx).2.1 (Finset.mem_coe.1 y)) hs
      simpa [_root_.UnitaryTraceFormula.NormalizedHeckePolynomial] using this)
    (fun x hx hs => (mem hx).2.2.2.2.2.2.2.2)
  have hd := EichlerShimuraIwahori.TraceFunctionalLimit.lim_psi I hU hGW hFs2 hLim hPM hPLC hK hV ι DL DL v hB hBn2 hsp y1 y2 A.finite_toSet off ats hw hcw h0
    hLoc hIw hpr hod hnp hcv (_root_.Crystallinity.CrystallineTwistLimits.rep_tw hrG.1 hν.1) (Crystallinity.TowerInductionStep.semi_tw (Crystallinity.TowerInductionStep.tw_isTw rj _ ν) hrG.2.1) hcH hne
  rw [e] at hd
  have F := hν.2.2 w v (fun q => q.elim hw fun y => wR (Finset.mem_coe.1 y)) hspw
  simp only [_root_.UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_singleton, Multiset.prod_singleton] at F
  have e0 : ((_root_.SymplecticTransfer.qv w : ℂ) ^ ((((1 : ℕ) : ℂ) - 1) / 2)) = 1 := by norm_num
  rw [e0, one_mul] at F
  exact cPol_HP_of_spherical hd (Fc w v hw hspw χw) F χw


end EichlerShimuraIwahori.TraceFunctionalIsobaricSum
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.TwistedCharacterValues
open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld}

theorem frobeniusHecke_character_of_spherical {χ : Hecke k} {a : (k →+* ℂ) → ℤ} {θ : G → (Ol p)ˣ} (hθ : LocalCoefficients.IsRChar ι χ a θ) (x : Pl k)
    (v' : UnitarySimilitudeShimura.Over k x) (hx : x ∉ ovP k p) (hs : (χ.cusp.loc x).Sph) :
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P (r1 θ) (NormalizedHeckePolynomial 1 x (AutomorphicTensorProduct.sat (χ.cusp.loc x))) := by
  rw [UnitaryTraceFormula.AttachedGaloisRepresentation.satake_character_eq_singleton hs]
  have e0 : ((SymplecticTransfer.qv x : ℂ) ^ ((((1 : ℕ) : ℂ) - 1) / 2)) = 1 := by norm_num
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_singleton, Multiset.prod_singleton, e0, one_mul]
  refine UnitaryTraceFormula.CMHeckeCharacter.frob_w ι θ hθ.rc v'.max (fun c => hx ?_) v'.ov ((UnitaryTraceFormula.AttachedGaloisRepresentation.sph_iff χ x).1 hs)
  show (p : 𝓞 k) ∈ x.asIdeal
  rw [v'.ov, Ideal.mem_comap]
  simpa using c

theorem generic_twist_rankOne_entry (θ ν : G → (Ol p)ˣ) (m : ℕ) (g : G) :
    (gen (TensorProductLifting.tw (r1 θ) (ν ^ m)) g).val 0 0 = ((((ν ^ m) g * θ g : (Ol p)ˣ) : Ol p) : Ql p) := by
  rw [Crystallinity.CrystallineWeightTwist.gen_tw]
  simp [LocalCoefficients.Gal.gen_r1]

theorem hom_c {θ ν : G → (Ol p)ˣ} (hθ : IsHom (Gal k) θ) (hν : IsHom (Gal k) ν) (m : ℕ) :
    IsHom (Gal k) fun g => (ν ^ m) g * θ g := fun a ha b hb => by
  simp only [Pi.pow_apply, hθ a ha b hb, hν a ha b hb, mul_pow]
  ac_rfl

end EichlerShimuraIwahori.TwistedCharacterValues
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.CharpolyTopRankStep
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.WeightProgressionFamily EichlerShimuraIwahori.TraceFunctionalIsobaricSum EichlerShimuraIwahori.TwistedCharacterValues EichlerShimuraIwahori.MonomialNonvanishingStatements
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : _root_.CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ} {E₀ : _root_.CharactersWithLocalConditions.Fld} {n : ℕ}

theorem top_step (I : SpectralInputs) (hU : _root_.UnitaryTraceFormula.Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs2 : FsI2) (hLim : TracePolynomialIdentityLimit) (hPM : SupercuspidalApproximantCharpoly) (hPLC : PlaceSplittingProperties)
    (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) (hC : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.ChoiceC) (hF : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.DistinctInfinityTypeCharactersDiffer) (ex3 : ExistsTwoCharactersOfWeight) (hMU : CharactersUnramifiedAtPlaces) (hEG : EvGI)
    (n0 : 0 < n) (hB : _root_.UnitarySimilitudeShimura.Base k E₀) (hBn2 : _root_.UnitaryTraceFormula.IsLargeCMField k (n + 1 + 1)) (h3 : 3 ≤ _root_.Fintype.card (AutomorphicRepresentationsGL.CP k))
    (hsp : ∀ u ∈ ovP k p, _root_.UnitaryLift.cP (E := k) u ≠ u) {w : _root_.AdelicSymplecticBasics.Pl k} (v : _root_.UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p)
    (hspw : UnitarySimilitudeShimura.SplitE E₀ w) {w₀ : _root_.AdelicSymplecticBasics.Pl k} (h0 : w₀ ∈ ovP k p) (hpr : (n + 1 + 1).Prime) (hod : Odd (n + 1 + 1))
    (hnp : n + 1 + 1 ≠ p) : ∃ l' : _root_.UnitaryTraceFormula.AlgebraicWeight₂ (A0 k n), PolAt ι l'.a v w₀ := by
  classical
  have unr : _root_.UnitaryLift.Unr k := hBn2.1.1
  have hcw : _root_.UnitaryLift.cP w ≠ w := EichlerShimuraIwahori.FrobeniusTraceCongruence.split_ne hspw
  obtain ⟨μ, R, hμ, hR, hd⟩ := hMU k unr ({w, _root_.UnitaryLift.cP w} : Finset (_root_.AdelicSymplecticBasics.Pl k))
  have wR : w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  have cwR : _root_.UnitaryLift.cP w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  obtain ⟨ν, a, hνc⟩ := _root_.Crystallinity.TwistedDualForm.ex_nu ι hμ
  obtain ⟨k₀, hk₀, hEv⟩ := hEG n n0
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  obtain ⟨i₀, i₁, i₂, n01, n02, n12⟩ := Fintype.two_lt_card_iff.1 (show 2 < _root_.Fintype.card (AutomorphicRepresentationsGL.CP k) by omega)
  obtain ⟨f, pos, fa, f0, f1, sg, fsub, finj⟩ := wtFam n k₀ hk₀ i₀ i₁ i₂ (_root_.Ne.symm n02) (_root_.Ne.symm n12)
    (UnitaryTraceFormula.centralSignProduct W μ (n + 1) 1) (sign_eq_one_or_neg_one W μ _ _)
  choose L hL using fun t => exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) (f t) (fa t)
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i => _root_.UnitaryTraceFormula.sub (f 0 i) {pos i}ᶜ (n + 1)) fun i => sub_anti (fa 0 i) _
  choose l₁ hl₁ using fun t => exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i => _root_.UnitaryTraceFormula.sub (f t i) {pos i} 1) fun i a b h =>
    le_of_eq (congrArg _ (_root_.Fin.ext (by have := a.2; have := b.2; omega)))
  let DL : ∀ t, DefiniteUnitaryForms₂ (L t) := fun t => (ex_df I (L t)).some
  have ap0 : ∀ t, IsArithmeticProgressionAt k₀ (_root_.UnitaryTraceFormula.wt (L t)) i₀ := fun t => ⟨0, k₀, le_rfl, fun j => by rw [hL t]; exact f0 t j⟩
  have ap1 : ∀ t, IsArithmeticProgressionAt k₀ (_root_.UnitaryTraceFormula.wt (L t)) i₁ := fun t => ⟨0, k₀, le_rfl, fun j => by rw [hL t]; exact f1 t j⟩
  refine ⟨l', fun Pi σ α hc' hs' hsc hα hr hss hFr => ?_⟩
  have hat : _root_.UnitaryTraceFormula.AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => _root_.AutomorphicTensorProduct.sat (Pi.loc x)) σ :=
    ⟨hr, hss, fun u v' hu _ => hFr u v' (fun q => hu (.inl q)) (by_contra fun q => hu (.inr q))⟩
  have cc : ∀ x : _root_.AdelicSymplecticBasics.Pl k, _root_.UnitaryLift.cP (_root_.UnitaryLift.cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have fN : {x : _root_.AdelicSymplecticBasics.Pl k | ¬ (Pi.loc x).Sph}.Finite := eventually_cofinite.1 (_root_.BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi)
  have fF : ((R : Set (_root_.AdelicSymplecticBasics.Pl k)) ∪ conjPlace k '' (R : Set (_root_.AdelicSymplecticBasics.Pl k)) ∪ {w, _root_.UnitaryLift.cP w} ∪ {x | ¬ (Pi.loc x).Sph}).Finite :=
    ((R.finite_toSet.union (R.finite_toSet.image _)).union (by simp)).union fN
  obtain ⟨u, hu, hu'⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff fF).nonempty
  have hu : _root_.UnitaryLift.cP u ≠ u := hu
  have uR : u ∉ R := fun q => hu' (.inl (.inl (.inl q)))
  have cuR : _root_.UnitaryLift.cP u ∉ R := fun q => hu' (.inl (.inl (.inr ⟨_, q, cc u⟩)))
  have wu : w ≠ u := fun q => hu' (.inl (.inr (by simp [q])))
  have wcu : w ≠ _root_.UnitaryLift.cP u := fun q => hu' (.inl (.inr (by simp [q, cc])))
  have Pu : (Pi.loc u).Sph := by
    by_contra q
    exact hu' (.inr q)
  choose χ χ' c1 c1' s1 s1' hT hne using fun t => ex3 k unr ({w, _root_.UnitaryLift.cP w, u, _root_.UnitaryLift.cP u} : Finset (_root_.AdelicSymplecticBasics.Pl k)) (l₁ t).a w
    (fun τ i => by rw [(l₁ t).cj, _root_.Subsingleton.elim i.rev i]) (by simp) hcw
  choose θ hθ using fun t => LocalCoefficients.rChar (χ t) (fun τ => (l₁ t).a τ 0) (_root_.LocalCoefficients.alg_of_wt (c1 t).2.2) ι
  have ane : ∀ t t', t ≠ t' → (fun τ => (l₁ t).a τ 0) ≠ (fun τ => (l₁ t').a τ 0) := fun t t' htt e => by
    have e2 := congrFun e (AutomorphicRepresentationsGL.coE i₂)
    have q1 : (l₁ t).a (AutomorphicRepresentationsGL.coE i₂) 0 = _root_.UnitaryTraceFormula.sub (f t i₂) {pos i₂} 1 0 := congrFun (congrFun (hl₁ t) i₂) 0
    have q2 : (l₁ t').a (AutomorphicRepresentationsGL.coE i₂) 0 = _root_.UnitaryTraceFormula.sub (f t' i₂) {pos i₂} 1 0 := congrFun (congrFun (hl₁ t') i₂) 0
    exact htt (finj t t' (q1.symm.trans (e2.trans q2)))
  obtain ⟨t, ht⟩ := hC k (n + 1) p (_root_.TensorProductLifting.tw σ ν) (fun t g => (ν ^ (n + 1)) g * θ t g) fun i j hij L' fL => by
    obtain ⟨h, hh, hn⟩ := hF k p ι (χ i) (χ j) _ _ (θ i) (θ j) (hθ i) (hθ j) (ane i j hij) L' fL
    exact ⟨h, hh, fun e => hn (mul_left_cancel e)⟩
  have hν := Crystallinity.TwistedDualForm.attached_char_inv_mul_norm_half (E₀ := E₀) hνc (Set.subset_union_left) (Set.subset_union_right) hR
  exact box_psi I hU hGW hFs2 hLim hPM hPLC hK hV hB hBn2 hsp (DL t)
    (hEv k hBn2 h3 l' (l₁ t) (L t) (DL t) i₀ i₁ pos W n01 (ap0 t) (ap1 t)
      (fun i => by rw [hl', hL t]; exact fsub 0 t i) (fun i => by rw [hl₁ t, hL t])
      Pi (χ t).cusp hc' hs' (c1 t) (s1 t) μ R hμ hR sg u hu uR cuR Pu (hT t u (by simp)).1
      w α hcw wR cwR wu wcu hα (hT t w (by simp)).1)
    (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => (hθ t).ch) (fun x v' hx _ hs => frobeniusHecke_character_of_spherical (hθ t) x v' hx hs) hν hat v hw hcw
    (hT t w (by simp)).1 h0 wR hspw hpr hod hnp (fun g => generic_twist_rankOne_entry (θ t) ν (n + 1) g)
    (hom_c (hθ t).ch.1 hνc.ch.1 (n + 1)) ht

end EichlerShimuraIwahori.CharpolyTopRankStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.CharpolyBaseFieldCase
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.CharpolyWeightDeformation EichlerShimuraIwahori.CharpolyRankDescent EichlerShimuraIwahori.CharpolyTopRankStep EichlerShimuraIwahori.MonomialNonvanishingStatements
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : _root_.CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : _root_.AutomorphyLiftingStatement.Ql p ≃+* ℂ} {E₀ : _root_.CharactersWithLocalConditions.Fld} {n : ℕ}

theorem cPol_rank_reduction_step (I : SpectralInputs) (hDn : Down) (hU : _root_.UnitaryTraceFormula.Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : _root_.EichlerShimuraIwahori.FsI) (hLim : TracePolynomialIdentityLimit) (hB : _root_.UnitarySimilitudeShimura.Base k E₀) (hBn : _root_.UnitaryTraceFormula.IsLargeCMField k (n + 1))
    (hsp : ∀ u ∈ ovP k p, _root_.UnitaryLift.cP (E := k) u ≠ u) {P : _root_.AutomorphicRepresentationsGL.Cusp k (Fin (n + 1))} {l l' : _root_.UnitaryTraceFormula.AlgebraicWeight₂ (A0 k n)} {S : Set (_root_.AdelicSymplecticBasics.Pl k)}
    {r : _root_.AutomorphyLiftingStatement.Rep (n + 1) (_root_.AutomorphyLiftingStatement.Ol p)} (hc : _root_.UnitaryTraceFormula.Coh l.a P) (hs : SphIn P) (fS : S.Finite)
    (hat : _root_.UnitaryTraceFormula.AtS ι E₀ S (fun w => _root_.AutomorphicTensorProduct.sat (P.loc w)) r) {w : _root_.AdelicSymplecticBasics.Pl k} (v : _root_.UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p) (hcw : _root_.UnitaryLift.cP w ≠ w)
    {w₀ : _root_.AdelicSymplecticBasics.Pl k} (h0 : w₀ ∈ ovP k p) {α : Fin (n + 1) → ℂ} (hα : HasIwahoriEigenvector (P.loc w) α) (he : PolAt ι l'.a v w₀) :
    HasCharpolyAtPrime ι k v.P r (_root_.UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (_root_.EichlerShimuraIwahori.ms α)) := by
  obtain ⟨D⟩ := ex_df I l
  obtain ⟨D'⟩ := ex_df I l'
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBn l D P hc hs
  have fN : {x : _root_.AdelicSymplecticBasics.Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (_root_.BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  have off : D.Off Y (S ∪ {x | ¬ (P.loc x).Sph}) fun x => _root_.AutomorphicTensorProduct.sat (P.loc x) := fun x hx hcx => by
    have : (P.loc x).Sph := by
      by_contra q
      exact hx (.inr q)
    exact ⟨P.loc x, bc.2.2 x hcx, this, rfl⟩
  have hat' : _root_.UnitaryTraceFormula.AtS ι E₀ (S ∪ {x | ¬ (P.loc x).Sph}) (fun x => _root_.AutomorphicTensorProduct.sat (P.loc x)) r :=
    attached_of_split_congr hat fun x hx _ => ⟨fun q => hx (.inl q), rfl⟩
  exact charpoly_weight_deformation I hU hGW hFs hLim ι D D' v hB hBn hsp irr sph (fS.union fN) off hat' hw hcw h0 (bc.2.2 w hcw) hα he

theorem cPol_base_case_odd_prime (I : SpectralInputs) (hDn : Down) (hU : _root_.UnitaryTraceFormula.Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : _root_.EichlerShimuraIwahori.FsI) (hFs2 : FsI2) (hLim : TracePolynomialIdentityLimit) (hPM : SupercuspidalApproximantCharpoly)
    (hPLC : PlaceSplittingProperties) (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) (hC : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.ChoiceC) (hF : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.DistinctInfinityTypeCharactersDiffer) (ex3 : ExistsTwoCharactersOfWeight) (hMU : CharactersUnramifiedAtPlaces) (hEG : EvGI)
    {q : ℕ} (hq : q.Prime) (hqo : Odd q) (hqp : q ≠ p) (h5 : 5 ≤ q) (hB : _root_.UnitarySimilitudeShimura.Base k E₀) (hBq : _root_.UnitaryTraceFormula.IsLargeCMField k q)
    (hsp : ∀ u ∈ ovP k p, _root_.UnitaryLift.cP (E := k) u ≠ u) (n0 : 0 < n) (hnq : n + 1 < q) {P : _root_.AutomorphicRepresentationsGL.Cusp k (Fin (n + 1))}
    {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {S : Set (_root_.AdelicSymplecticBasics.Pl k)} {r : _root_.AutomorphyLiftingStatement.Rep (n + 1) (_root_.AutomorphyLiftingStatement.Ol p)} (hc : _root_.UnitaryTraceFormula.Coh a P) (hs : SphIn P)
    (fS : S.Finite) (hat : _root_.UnitaryTraceFormula.AtS ι E₀ S (fun w => _root_.AutomorphicTensorProduct.sat (P.loc w)) r) {w : _root_.AdelicSymplecticBasics.Pl k} (v : _root_.UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p)
    (hspw : UnitarySimilitudeShimura.SplitE E₀ w) {α : Fin (n + 1) → ℂ} (hα : HasIwahoriEigenvector (P.loc w) α) : HasCharpolyAtPrime ι k v.P r (_root_.UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (_root_.EichlerShimuraIwahori.ms α)) := by
  have h3 : 3 ≤ _root_.Fintype.card (AutomorphicRepresentationsGL.CP k) := by
    have := hBq.2.1
    omega
  have hcw : _root_.UnitaryLift.cP w ≠ w := EichlerShimuraIwahori.FrobeniusTraceCongruence.split_ne hspw
  obtain ⟨w₀, h0⟩ := IwahoriRelationOddRank.ex_w0 ι hBq.2.2
  have down : ∀ d m, m + 1 + d + 1 = q → 0 < m → ∃ l' : _root_.UnitaryTraceFormula.AlgebraicWeight₂ (A0 k m), PolAt ι l'.a v w₀ := by
    intro d
    induction d with
    | zero =>
      intro m hm m0
      have e : m + 1 + 1 = q := by omega
      subst e
      exact _root_.EichlerShimuraIwahori.CharpolyTopRankStep.top_step I hU hGW hFs2 hLim hPM hPLC hK hV hC hF ex3 hMU hEG m0 hB hBq h3 hsp v hw hspw h0 hq hqo hqp
    | succ d ih =>
      intro m hm m0
      obtain ⟨l0, h⟩ := ih (m + 1) (by omega) (Nat.succ_pos m)
      exact polynomialAt_down I hU hGW hFs hLim ex3 hMU hEG m0 hB (residualFieldCondition_of_le (by omega) hBq) h3 hsp v hw hspw h0 h
  obtain ⟨l', he⟩ := down (q - n - 2) n (by omega) n0
  obtain ⟨l, hl⟩ := _root_.EichlerShimuraIwahori.IwahoriRelationOddRank.ex_l I hc
  exact cPol_rank_reduction_step I hDn hU hGW hFs hLim hB (residualFieldCondition_of_le (by omega) hBq) hsp (l' := l') (by rw [hl]; exact hc) hs fS hat v hw
    hcw h0 hα he

end EichlerShimuraIwahori.CharpolyBaseFieldCase
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.CharpolyTowerDescent
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.MonomialNonvanishingStatements
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius EichlerShimuraIwahori.IwahoriTowerStepData EichlerShimuraIwahori.IwahoriRelationOfFrobenius EichlerShimuraIwahori.IwahoriTowerDescent
variable {p : ℕ} [Fact p.Prime]

theorem cPol_descend_of_splitAt {ι : Ql p ≃+* ℂ} {N : ℕ} {k K : Fld} [NumberField k] {P : Ideal Zb} [P.IsMaximal]
    {r : _root_.AutomorphyLiftingStatement.Rep N (Ol p)} {H : ℂ[X]} (s : SplitAt P k K)
    (c : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Nat.card (𝓞 K ⧸ P.under (𝓞 K))) (h : HasCharpolyAtPrime ι K P r H) : HasCharpolyAtPrime ι k P r H :=
  fun φ hφ => h φ ⟨s ⟨frob_Dec hφ, hφ.1⟩, by rw [← c]; exact hφ.2⟩

section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : _root_.AutomorphyLiftingStatement.Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb} {q₀ : ℝ} {H₀ : ℂ[X]} {l : ℕ}

theorem charpolyRelation_descend_of_splitAt (hL : PlaceSplittingProperties) {k k' : Fld} [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k'] (hQ : Q.IsMaximal)
    {Pi : Cusp k (Fin (n + 1))} {a} {Pi' : Cusp k' (Fin (n + 1))} {a'} (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a)
    (S' : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi' a') (sa : SplitAt Q k k') (h : HasCharpolyAtPrime ι k' Q r H₀) : HasCharpolyAtPrime ι k Q r H₀ := by
  have : Q.IsMaximal := hQ
  have c1 := S.card hL hQ
  have c2 := S'.card hL hQ
  exact cPol_descend_of_splitAt sa (by exact_mod_cast c1.trans c2.symm) h

theorem charpolyRelation_last_field (I : SpectralInputs) (hDn : Down) (hU : _root_.UnitaryTraceFormula.Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : _root_.EichlerShimuraIwahori.FsI) (hFs2 : FsI2) (hLim : TracePolynomialIdentityLimit) (hPM : SupercuspidalApproximantCharpoly)
    (hL : PlaceSplittingProperties) (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) (hC : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.ChoiceC) (hF : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.DistinctInfinityTypeCharactersDiffer) (ex3 : ExistsTwoCharactersOfWeight) (hMU : CharactersUnramifiedAtPlaces) (hEG : EvGI)
    (hT : ∀ l ∈ T, l.Prime) {q : ℕ} (hq : q.Prime) (hqo : Odd q) (hqp : q ≠ p) (h5 : 5 ≤ q) (hnq : n + 1 < q)
    {K E₀ : Fld} [NumberField K] [IsCMField K]
    {Pi : Cusp K (Fin (n + 1))} {a : (K →+* ℂ) → Fin (n + 1) → ℤ} (S : IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a)
    (hG : _root_.UnitaryTraceFormula.Gd K E₀ q p) (hS : SphIn Pi) (rq : ∃ (m : ℕ) (x : _root_.CharactersWithLocalConditions.Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m)
    (deg : 2 * q + 8 ≤ Module.finrank ℚ K) (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) (hD : _root_.CharactersWithLocalConditions.Dec Q ≤ Gal E₀)
    (pos : 0 < n) : HasCharpolyAtPrime ι K Q r H₀ := by
  have bl : IsLargeBaseField K E₀ q p := hL.1 K E₀ q p _root_.Fact.out hG rq deg
  have coh : _root_.UnitaryTraceFormula.Coh a Pi := ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.racsdc, S.racsdc.2, S.weight⟩
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 K).1 Q hQ
  have fS' := finite_places_over_primes (K := K) hT
  have at' : _root_.UnitaryTraceFormula.AtS ι E₀ {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal} (fun w => _root_.AutomorphicTensorProduct.sat (Pi.loc w)) r :=
    ⟨S.isrep, S.semis, fun w v hw hE => (S.frob w v (_root_.Crystallinity.ResidualFieldFrobenius.off_of hL v fun l hl hm => hw ⟨l, hl, hm⟩)).2⟩
  have wS : UnitarySimilitudeShimura.SplitE E₀ w := (hL.2.1 K E₀ w v hG.iq hG.le).1 (hv ▸ hD)
  have wo : w ∉ ovP K p := fun h => hp (hv ▸ ((hL.2.2.1 K).2.2.2.1 w v p).1 h)
  obtain ⟨⟨α, hα, hH⟩, -⟩ := S.iwQ w v hv
  have := EichlerShimuraIwahori.CharpolyBaseFieldCase.cPol_base_case_odd_prime I hDn hU hGW hFs hFs2 hLim hPM hL hK hV hC hF ex3 hMU hEG hq hqo hqp h5 bl.1
    (Crystallinity.TowerInductionStep.residualFieldCondition_of_le (by omega) bl.2.1) bl.2.2 pos hnq coh hS fS' at' v wo wS hα
  rw [hH, hv] at this
  exact this

theorem charpoly_of_tower_induction (I : SpectralInputs) (hDn : Down) (hU : _root_.UnitaryTraceFormula.Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : _root_.EichlerShimuraIwahori.FsI) (hFs2 : FsI2) (hLim : TracePolynomialIdentityLimit) (hPM : SupercuspidalApproximantCharpoly)
    (hL : PlaceSplittingProperties) (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) (hC : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.ChoiceC) (hF : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.DistinctInfinityTypeCharactersDiffer) (ex3 : ExistsTwoCharactersOfWeight) (hMU : CharactersUnramifiedAtPlaces) (hEG : EvGI)
    (hQF : _root_.UnitaryTraceFormula.QuadraticStepExistence) (hLoc : NonPolarizableAndCovers.IwahoriRefinements) (hT : ∀ l ∈ T, l.Prime) {q : ℕ} (hq : q.Prime) (hqo : Odd q) (hqp : q ≠ p)
    (h5 : 5 ≤ q) (hnq : n + 1 < q) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) (hD : _root_.CharactersWithLocalConditions.Dec Q ≤ Gal E₀) (hl : (l : Zb) ∈ Q) (hlp : l.Prime) (pos : 0 < n)
    (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ),
      IwahoriTowerStep₂ ι n r T Q q₀ H₀ Pi a → _root_.UnitaryTraceFormula.Gd k E₀ q p → SphIn Pi →
      2 * q + 8 ≤ 2 ^ (j + 2) * Module.finrank ℚ k → HasCharpolyAtPrime ι k Q r H₀ := by
  induction j with
  | zero =>
    intro k _ _ Pi a S hG hS hd
    obtain ⟨k₁, i1, i2, P₁, h, S₁, G₁, t₁, d₁, -, sa₁⟩ := exists_iwahoriTowerStep_real_quadratic hL hQF hLoc hT S hG hS hQ hl hlp
    obtain ⟨k₂, j1, j2, P₂, h', S₂, G₂, t₂, d₂, rq, sa₂⟩ := exists_iwahoriTowerStep_real_quadratic hL hQF hLoc hT S₁ G₁ t₁ hQ hl hlp
    have e4 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e4] at hd
    have := charpolyRelation_last_field I hDn hU hGW hFs hFs2 hLim hPM hL hK hV hC hF ex3 hMU hEG hT hq hqo hqp h5 hnq S₂ G₂ t₂ rq
      (by rw [d₂, d₁]; omega) hQ hp hD pos
    exact charpolyRelation_descend_of_splitAt hL hQ S S₁ sa₁ (charpolyRelation_descend_of_splitAt hL hQ S₁ S₂ sa₂ this)
  | succ j ih =>
    intro k _ _ Pi a S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, -, sa⟩ := exists_iwahoriTowerStep_real_quadratic hL hQF hLoc hT S hG hS hQ hl hlp
    have := ih k' Pi' _ S' G' s' (by
      rw [dg]
      calc _ ≤ _ := hd
        _ = _ := by ring)
    exact charpolyRelation_descend_of_splitAt hL hQ S S' sa this

end
end EichlerShimuraIwahori.CharpolyTowerDescent
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori.IwahoriCharpolyAssembly
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.MonomialNonvanishingStatements
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius EichlerShimuraIwahori.IwahoriTowerStepData EichlerShimuraIwahori.IwahoriRelationOfFrobenius EichlerShimuraIwahori.IwahoriTowerDescent EichlerShimuraIwahori.CharpolyTowerDescent

theorem hp_one {k : Fld} [NumberField k] (w : Pl k) (α : Fin 1 → ℂ) :
    _root_.UnitaryTraceFormula.NormalizedHeckePolynomial 1 w (ms α) = X - C ((_root_.SymplecticTransfer.qv w : ℂ) ^ ((((1 : ℕ) : ℂ) - 1) / 2) * α 0) := by
  simp [_root_.UnitaryTraceFormula.NormalizedHeckePolynomial, ms]

theorem charpolyFrobeniusIwahori_of_eichlerShimura₂ (I : SpectralInputs) (hDn : Down) (hUp : _root_.UnitaryTraceFormula.Up) (hGW : WeakGaloisRepresentationsOfCuspForms) (hFs : _root_.EichlerShimuraIwahori.FsI) (hFs2 : FsI2) (hLim : TracePolynomialIdentityLimit) (hPM : SupercuspidalApproximantCharpoly)
    (hL : PlaceSplittingProperties) (hK : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.MonoKill) (hV : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.NonVan) (hC : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.ChoiceC) (hF : _root_.EichlerShimuraIwahori.MonomialNonvanishingStatements.DistinctInfinityTypeCharactersDiffer) (ex3 : ExistsTwoCharactersOfWeight) (hMU : CharactersUnramifiedAtPlaces) (hEG : EvGI)
    (hQF : _root_.UnitaryTraceFormula.QuadraticStepExistence) (hLoc : NonPolarizableAndCovers.IwahoriRefinements) (hCS : ConjugateSelfDualPolarisation) (hEs : EichlerShimuraIwahoriAnyRank) : CharpolyFrobeniusIwahori := by
  intro k _ _ p _ ι n Pi r rc rep ss fr w v α hw hcw hα
  have hI := hEs k p ι n Pi r rc rep ss fr w v α hw hcw hα
  refine ⟨?_, hI.2⟩
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · refine EichlerShimuraIwahori.FrobeniusCharpolyStability.cPol_of_iwN_of_natDegree_eq_one ?_ ?_ hI
    · rw [_root_.EichlerShimuraIwahori.IwahoriCharpolyAssembly.hp_one]; exact natDegree_X_sub_C _
    · rw [_root_.EichlerShimuraIwahori.IwahoriCharpolyAssembly.hp_one]; exact monic_X_sub_C _
  obtain ⟨Nq, hqge, hq⟩ := Nat.exists_infinite_primes (n + p + 6)
  have h5 : 5 ≤ Nq := by omega
  have hqo : Odd Nq := hq.odd_of_ne_two (by omega)
  have hqp : Nq ≠ p := by omega
  have hnq : n + 1 < Nq := by omega
  obtain ⟨a, wt⟩ := rc.1
  have hfin := (hCS k p ι (n + 1) Pi r (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  obtain ⟨Tl, hTl1, hTl2, -⟩ := (hL.2.2.1 k).2.2.2.2 {w} (Set.finite_singleton w)
  obtain ⟨l, hlT, hlw⟩ := hTl2 w rfl
  have hlp := hTl1 l hlT
  have hlQ : (l : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v l).1 hlw
  have hpv : (p : Zb) ∉ v.P := fun h => hw (((hL.2.2.1 k).2.2.2.1 w v p).2 h)
  have S : IwahoriTowerStep₂ ι n r T v.P (_root_.SymplecticTransfer.qv w) (_root_.UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (EichlerShimuraIwahori.ms α)) Pi a := by
    refine ⟨rc, wt, rep, ss, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact ⟨⟨α, hα, rfl⟩, rfl⟩
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (insert l (Finset.range (Nq + 3))) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  have hD0 := q.spl l (by simp) hlp v.P v.max hlQ
  have sa : SplitAt v.P k k' := q.at' _ hD0
  obtain ⟨hle, Pi', S', sp⟩ := exists_iwahoriTowerStep_baseChange hL hLoc hT1 S q sa v.max
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : _root_.CharactersWithLocalConditions.Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : _root_.UnitaryTraceFormula.Gd k' (IntermediateField.adjoin ℚ {δ}) Nq p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l' hl' hor Q hQ' hlQ'
    refine q.spl l' ?_ hl' Q hQ' hlQ'
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, _root_.Finset.mem_range]
      left; right; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l', hl', hlw'⟩ := S.cov hL _ hn
    let v' : _root_.UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l' : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l').1 hlw'
    have h8 := q.spl l' (by simp [hl']) (hT1 l' hl') v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * Nq + 8 ≤ 2 ^ (2 * Nq + 8 + 2) * Module.finrank ℚ k' := by
    have h1 : 2 * Nq + 8 < 2 ^ (2 * Nq + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * Nq + 8) ≤ 2 ^ (2 * Nq + 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * Nq + 8 ≤ 2 ^ (2 * Nq + 8 + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact charpolyRelation_descend_of_splitAt hL v.max S S' sa
    (charpoly_of_tower_induction I hDn hUp hGW hFs hFs2 hLim hPM hL hK hV hC hF ex3 hMU hEG hQF hLoc hT1 hq hqo hqp h5 hnq v.max hpv hD0 hlQ
      hlp pos (2 * Nq + 8) k' Pi' _ S' gd sph hd)

end EichlerShimuraIwahori.IwahoriCharpolyAssembly
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori

theorem charpolyIwahori_of_supercuspidalApproximant (hG : IwahoriCharpolyStatements.EvGI) (hFs2 : FsI2) : SpectralInputs → QuadraticStepExistence → PlaceSplittingProperties → ConjugateSelfDualPolarisation → WeakGaloisRepresentationsOfCuspForms → RefinementsAsMultisets → NonPolarizableAndCovers.IwahoriRefinements → Up → Down →
    TracePolynomialIdentityLimit → FsI → EvI → EichlerShimuraIwahoriAnyRank → ApproximantFrobeniusCharpoly.SupercuspidalApproximantCharpoly → CharpolyFrobeniusIwahori :=
  fun I hQF hL hCS hGW _ hLoc hU hDn hLim hFs _ hEs hPM =>
    IwahoriCharpolyAssembly.charpolyFrobeniusIwahori_of_eichlerShimura₂ I hDn hU hGW hFs hFs2 hLim hPM hL MonoKill NonVan ChoiceC farC_holds existsTwoCharactersOfWeight_holds UnitaryTraceFormula.mU2 hG hQF hLoc hCS hEs

theorem iwahoriCharpolyReductionImplication_of_evGI (hG : IwahoriCharpolyStatements.EvGI) (hFs2 : FsI2) : IwahoriCharpolyStatements.IwahoriCharpolyReductionImplication :=
  fun I hQF hL hCS hGW hIS hLoc hU hDn hLim hFs hEv hEs hP =>
    charpolyIwahori_of_supercuspidalApproximant hG hFs2 I hQF hL hCS hGW hIS hLoc hU hDn hLim hFs hEv hEs
      fun k _ _ p _ ι n P r ha _ _ w v α hw hcw hα => hP k p ι n P r ha w v α hw hcw hα

end EichlerShimuraIwahori
end
end
