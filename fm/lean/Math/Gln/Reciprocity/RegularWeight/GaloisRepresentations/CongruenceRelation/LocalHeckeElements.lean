import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.LinearFormProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.HeckeElementsLocal
theorem pow_bd {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G κ κ' : Type} [Fintype κ] [Fintype κ']
    (τ : G → Matrix κ κ ℂ) (τ' : G → Matrix κ' κ' ℂ) {X : Set G} (hX : X.Finite) :
    ∃ b : ℕ, ∀ g ∈ X, (∀ a c, ‖ι.symm ((p : ℂ) ^ b * τ g a c)‖ ≤ 1) ∧ ∀ a c, ‖ι.symm ((p : ℂ) ^ b * τ' g a c)‖ ≤ 1 := by
  have l1 : ‖(p : Ql p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨r, r0, hr⟩ := (hX.image fun g => fun x : κ × κ => ι.symm (τ g x.1 x.2)).isBounded.exists_pos_norm_le
  obtain ⟨r', r0', hr'⟩ := (hX.image fun g => fun x : κ' × κ' => ι.symm (τ' g x.1 x.2)).isBounded.exists_pos_norm_le
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 (add_pos r0 r0')) l1
  have key : ∀ z : ℂ, ‖ι.symm z‖ ≤ r + r' → ‖ι.symm ((p : ℂ) ^ b * z)‖ ≤ 1 := fun z hz => by
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans ((lt_div_iff₀ (add_pos r0 r0')).1 hb).le
  refine ⟨b, fun g hg => ⟨fun a c => key _ ?_, fun a c => key _ ?_⟩⟩
  · exact ((norm_le_pi_norm (fun x : κ × κ => ι.symm (τ g x.1 x.2)) (a, c)).trans (hr _ ⟨g, hg, rfl⟩)).trans
      (le_add_of_nonneg_right r0'.le)
  · exact ((norm_le_pi_norm (fun x : κ' × κ' => ι.symm (τ' g x.1 x.2)) (a, c)).trans (hr' _ ⟨g, hg, rfl⟩)).trans
      (le_add_of_nonneg_left r0.le)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
theorem pG_eq_one_of_mem_JJ_of_ne {S : Finset (Pl E)} (x : Ix (n + 1) S) :
    ∀ g ∈ HeckeCosetImages q S x, ∀ u, u ≠ x.1.1 → u ≠ cP x.1.1 → pG q u g = 1 := fun g hg u h1 h2 => by
  unfold HeckeCosetImages at hg
  split_ifs at hg
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
    exact pG_jG_eq_one_of_ne q x.1.2.2 h1 h2 _
  · simp at hg
end EichlerShimuraIwahori.HeckeElementsLocal
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
set_option maxHeartbeats 800000 in
open Crystallinity.HeckeEigenvalueField₂ EichlerShimuraIwahori.HeckeElementsLocal in
theorem fSX : SpectralExpansionImplication := by
  intro h0 hl lr _ car k _ _ p _ ι n l l' D D' Y S T lam w₀ _ hp hw₀ wT Sc hT hi hY sY off
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  have qq : D.q.e = D'.q.e := D.qe.trans D'.qe.symm
  unfold IsSphericalAtInertPlaces at sY
  unfold DefiniteUnitaryForms₂.Off IsSplitLocalComponent at off
  rw [qq] at sY off
  set q := D'.q
  set R := S \ T with eR
  have hR : ∀ {w}, w ∈ R ↔ w ∈ S ∧ w ∉ T := Finset.mem_sdiff
  have Sc' : ∀ w ∈ R, cP w ∈ R := fun w hw => hR.2
    ⟨Sc w (hR.1 hw).1, fun h => (hR.1 hw).2 (conjPlace_conjPlace_eq_self w ▸ (hT _ h).2)⟩
  obtain ⟨y, yY, y0, hy⟩ := glob q os D.tr.1 hY sY R Sc' fun w a b => (off w a b).imp fun ρ h => ⟨h.1, h.2.1⟩
  have hk := hecke_eigenvalue_eq_satake₂ q Sc' os hl lr D.af hY yY hy off
  obtain ⟨τ, τ', t1, t3, s1, s3, t2, hA⟩ := exists_local_intertwiner_mulVec_ne_zero ι l l' q D'.qe T hi {g | ∀ w ∈ ovP k p, w ∉ T → pG q w g = 1}
    fun g hg => hg
  have hc := (lat (A0 k n) n.succ_pos hs).cpt
  have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
  have e' : τ'.comp rationalUnitaryInclusion = l'.ρ := MonoidHom.ext s1
  have hU : ∀ g ∈ SphericalVectorFixers q R, g ∈ LocalHarmonicAnalysis.stab D.M.π y ∧ g ∈ U1 q := fun g hg => ⟨hy g hg, hg.elim (fun h => h.1) (sph_U1 q)⟩
  have hA' : ∀ v : (∀ i, Fin (l.d i)) → ℂ, v ≠ 0 → ∃ A : Matrix (∀ i, Fin (l'.d i)) (∀ i, Fin (l.d i)) ℂ,
      A *ᵥ v ≠ 0 ∧ (∀ g ∈ SphericalVectorFixers q R, A * τ g = τ' g * A) ∧ ∀ x, ∀ g ∈ HeckeCosetImages q R x, A * τ g = τ' g * A := fun v v0 =>
    (hA v v0).imp fun A h => ⟨h.1,
      fun g hg => h.2 g fun w o c => hg.elim (fun a => a.2 w (hR.2 ⟨(hp w o).2, c⟩)) fun a => sph_one q a (hp w o).1,
      fun x g hg => h.2 g fun w o c => pG_eq_one_of_mem_JJ q Sc' x g hg w (hR.2 ⟨(hp w o).2, c⟩)⟩
  have fX : {x : Ix (n + 1) R | x.1.1 ∈ T}.Finite :=
    ((T.finite_toSet.prod (Set.finite_univ (α := Fin (n + 1 + 1)))).preimage
      (f := fun x : Ix (n + 1) R => (x.1.1, x.2)) fun x _ z _ e => by
        simp only [Prod.mk.injEq] at e; exact Prod.ext (Subtype.ext e.1) e.2).subset fun x hx => ⟨hx, trivial⟩
  obtain ⟨b, hb⟩ := pow_bd ι τ τ' (fX.biUnion fun x _ => (HeckeCosetImages q R x).finite_toSet)
  let cst : Ix (n + 1) R → ℂ := fun x => if x.1.1 ∈ T then (p : ℂ) ^ b else 1
  have hJ : ∀ x, ∀ g ∈ HeckeCosetImages q R x, (∀ a c, ‖ι.symm (cst x * τ g a c)‖ ≤ 1) ∧ ∀ a c, ‖ι.symm (cst x * τ' g a c)‖ ≤ 1 :=
    fun x g hg => by
      by_cases hxT : x.1.1 ∈ T
      · simp only [cst, if_pos hxT]
        exact hb g (Set.mem_biUnion (x := x) hxT hg)
      · have e := t2 g fun w o => by
          by_cases wT' : w ∈ T
          · exact pG_eq_one_of_mem_JJ_of_ne q x g hg w (fun h => hxT (h ▸ wT')) fun h => hxT (by
              have := (hT w wT').2; rwa [h, conjPlace_conjPlace_eq_self] at this)
          · exact pG_eq_one_of_mem_JJ q Sc' x g hg w (hR.2 ⟨(hp w o).2, wT'⟩)
        simp only [cst, if_neg hxT, one_mul, e.1, e.2]
        constructor <;> intro a c <;> rw [Matrix.one_apply] <;> split_ifs <;> simp
  obtain ⟨α, a1, a2⟩ := TwistedTranslationSum.coreX (ι := ι) hc t3 s3 (F := D.i y) (fun γ g => by rw [t1]; exact fo.1 γ g) F0
    (LocalHarmonicAnalysis.stab D.M.π y) (D.tr.1.1 y) (fun u hu g => by rw [← D.af.2.2, show D.M.π u y = y from hu]) (U1 q) (U1_cpt q SA)
    (U1_open q SA) (SphericalVectorFixers q R) hU (HeckeCosetImages q R) hA' cst hJ _ (fun x => (hk x).2) (PP q D'.M R w₀) (fun W oW uW k₀ => by
      simp only [e', s1]
      exact lev q Sc' os hl lr car SA hs (rat_inj q D'.qe) D'.af D'.tr.1 Fact.out hw₀ (hp _ hw₀).1
        (hR.2 ⟨(hp _ hw₀).2, wT⟩) W oW uW k₀)
  refine ⟨b, α, fun x => ⟨(hk x).1, a1 x⟩, fun m => ?_⟩
  obtain ⟨J, _, Z, bb, b1, b2⟩ := a2 m
  refine ⟨J, inferInstance, fun j => (Z j).1, fun j => (Z j).2, bb, fun j => ?_, b2⟩
  obtain ⟨s, ⟨c1, c2, c3, c4, c5⟩, e⟩ := b1 j
  exact ⟨c1, c2, c3, c4, fun x => ⟨(c5 x).1, by rw [e x, (c5 x).2]⟩⟩
end EichlerShimuraIwahori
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
open AutomorphyLifting.X (IsCrystallineWeightsIn)
open Crystallinity (IsPlaceOfEmbedding Free)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusTraceCongruence
open UnitarySimilitudeShimura (hpoly qw)
open HeckePolynomialCongruence

variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

def SplitInverseFrobeniusElements (k : Fld) [NumberField k] [IsCMField k] (E₀ : Fld) (R : Set (Pl k)) : Set G :=
  {g | ∃ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u) (φ : G), (u ∉ R ∧ UnitarySimilitudeShimura.SplitE E₀ u) ∧ IsFrob k v.P φ ∧ g = φ⁻¹}

theorem splitInverseFrobeniusElements_subset {E₀ : Fld} {R : Set (Pl k)} : SplitInverseFrobeniusElements k E₀ R ⊆ Gal k := by
  rintro _ ⟨u, v, φ, -, h, rfl⟩
  exact inv_mem h.1

theorem splitInverseFrobeniusElements_dense {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base k E₀) {R : Set (Pl k)} (fR : R.Finite) :
    (Gal k : Set G) ⊆ closure (SplitInverseFrobeniusElements k E₀ R) := UnitaryTraceFormula.HeckePolynomialLimits.dens hB fR

theorem split_ne {E₀ : Fld} {u : Pl k} (h : UnitarySimilitudeShimura.SplitE E₀ u) : cP u ≠ u := fun e => by
  obtain ⟨x, hx, -, hn⟩ := h
  exact hn (by rw [show conjPlace k u = u from e]; exact hx)

theorem tr_frob {b : ℕ} {T S : Finset (Pl k)} {lam : Pl k → Multiset ℂ} {c : Ix (n + 1) S → Ol p}
    {ρ : Rep (n + 1) (Ol p)} (hc : IsScaledHeckeEigenvalue ι b T lam c) {u : Pl k} (v : UnitarySimilitudeShimura.Over k u) (hu : u ∉ S) (hs : cP u ≠ u)
    (huT : u ∉ T) {φ : G} (hφ : IsFrob k v.P φ) (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P ρ (NormalizedHeckePolynomial (n + 1) u (lam u))) :
    (ρ φ⁻¹).val.trace = c (⟨u, hu, hs⟩, ⟨1, by omega⟩) := by
  refine Subtype.ext (ι.injective ?_)
  have t := Crystallinity.CrystallineDefiniteCongruences.tr_ev ι (Nat.succ_pos n) (hc (⟨u, hu, hs⟩, ⟨1, by omega⟩)).1 (hF.2 φ hφ)
  rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr] at t
  rw [(hc _).2, if_neg huT, one_mul]
  exact t

def coordW {A : Type} [Zero A] {S : Finset (Pl k)} {w : Pl k} (hw : w ∉ S ∧ cP w ≠ w) (c : Ix (n + 1) S → A) : ℕ → A :=
  fun j => if h : j < n + 2 then c (⟨w, hw⟩, ⟨j, h⟩) else 0

theorem eval_coeff {S : Finset (Pl k)} {w : Pl k} (hw : w ∉ S ∧ cP w ≠ w) (c : Ix (n + 1) S → Ol p) (e : ℕ) :
    MvPolynomial.eval c ((hpoly (n + 1) (qw w) (coordW hw MvPolynomial.X)).coeff e) =
      (hpoly (n + 1) (qw w) (coordW hw c)).coeff e := by
  rw [← Polynomial.coeff_map, hpoly_map]
  congr 3
  funext j
  unfold coordW
  split_ifs <;> simp

theorem cong {E₀ : Fld} {b m : ℕ} {S₁ T : Finset (Pl k)} (hT : ∀ x ∈ T, x ∈ S₁) {w : Pl k}
    (hw : w ∉ S₁ \ T ∧ cP w ≠ w) {lam : Pl k → Multiset ℂ} {a : Ix (n + 1) (S₁ \ T) → Ol p} {r : Rep (n + 1) (Ol p)}
    (hE : IsScaledHeckeEigenvalue ι b T lam a)
    (hr : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) u (lam u)))
    {J : Type} {lam' : J → Pl k → Multiset ℂ} {c : J → Ix (n + 1) (S₁ \ T) → Ol p} {ρ : J → Rep (n + 1) (Ol p)}
    (hj : ∀ j, IsScaledHeckeEigenvalue ι b T (lam' j) (c j))
    (hρ : ∀ j (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial (n + 1) u (lam' j u)))
    (hq : ∀ Q, (∀ j, MvPolynomial.eval (c j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q)
    (Q : MvPolynomial (SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) ⊕ ℕ) (Ol p))
    (hQ : ∀ j, MvPolynomial.eval (Sum.elim (fun g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) => (ρ j g).val.trace)
      fun e => (hpoly (n + 1) (qw w) (coordW hw (c j))).coeff e) Q = 0) :
    (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim (fun g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) => (r g).val.trace)
      fun e => (hpoly (n + 1) (qw w) (coordW hw a)).coeff e) Q := by
  have key : ∀ g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)), ∃ x : Ix (n + 1) (S₁ \ T), ∀ (lam : Pl k → Multiset ℂ)
      (c : Ix (n + 1) (S₁ \ T) → Ol p) (σ : Rep (n + 1) (Ol p)), IsScaledHeckeEigenvalue ι b T lam c →
      (∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P σ (NormalizedHeckePolynomial (n + 1) u (lam u))) →
      (σ g).val.trace = c x := by
    rintro ⟨_, u, v, φ, ⟨h1, h2⟩, h3, rfl⟩
    have h1' : u ∉ S₁ := fun h => h1 (Finset.mem_coe.2 h)
    have h1'' : u ∉ S₁ \ T := fun h => h1' (Finset.mem_sdiff.1 h).1
    have hu : u ∉ T := fun h => h1' (hT u h)
    exact ⟨_, fun lam c σ hc hF => tr_frob ι hc v h1'' (split_ne h2) hu h3 (hF u v h1' h2)⟩
  choose F hF using key
  let B : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) ⊕ ℕ → MvPolynomial (Ix (n + 1) (S₁ \ T)) (Ol p) :=
    Sum.elim (fun g => MvPolynomial.X (F g)) fun e => (hpoly (n + 1) (qw w) (coordW hw MvPolynomial.X)).coeff e
  have e : ∀ (lam : Pl k → Multiset ℂ) (c : Ix (n + 1) (S₁ \ T) → Ol p) (σ : Rep (n + 1) (Ol p)), IsScaledHeckeEigenvalue ι b T lam c →
      (∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P σ (NormalizedHeckePolynomial (n + 1) u (lam u))) →
      MvPolynomial.eval (Sum.elim (fun g : SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)) => (σ g).val.trace)
        fun e => (hpoly (n + 1) (qw w) (coordW hw c)).coeff e) Q = MvPolynomial.eval c (MvPolynomial.bind₁ B Q) := by
    intro lam c σ hc hF'
    rw [show MvPolynomial.eval c (MvPolynomial.bind₁ B Q) = MvPolynomial.eval (fun i => MvPolynomial.eval c (B i)) Q from
      MvPolynomial.eval₂Hom_bind₁ _ _ _ _]
    refine congrArg (fun x => MvPolynomial.eval x Q) (funext fun i => ?_)
    rcases i with g | e
    · simp [B, hF g lam c σ hc hF']
    · simp only [B, Sum.elim_inr]
      exact (eval_coeff hw c e).symm
  rw [e lam a r hE hr]
  exact hq _ fun j => by rw [← e (lam' j) (c j) (ρ j) (hj j) (hρ j)]; exact hQ j
end EichlerShimuraIwahori.FrobeniusTraceCongruence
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
open AutomorphyLifting.X (IsCrystallineWeightsIn)
open Crystallinity (IsPlaceOfEmbedding Free)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CongruenceRelationMember
open UnitarySimilitudeShimura (hpoly qw)
open HeckePolynomialCongruence FrobeniusTraceCongruence

variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem member (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (hCW : FramedDeformation.CrystallineBox.CrystallineAnyWeight) (L : Laws p) (ι : Ql p ≃+* ℂ) (hB : IsLargeCMField k (n + 1))
    (hn : 0 < n) {E₀ : Fld} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {lo hi : ℤ}
    (hlh : ∀ τ, lo ≤ l.a τ (Fin.last n) ∧ l.a τ 0 + n ≤ hi) {S₁ T : Finset (Pl k)} (hSp : ∀ x ∈ ovP k p, x ∈ S₁)
    {w w₀ : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hwT : w ∈ T) (hwI : w ∉ S₁ \ T ∧ cP w ≠ w) (h0c : cP w₀ ≠ w₀)
    (hE : EichlerShimuraSupercuspidal ι E₀ l.a v w₀) {b : ℕ} {Y' : Submodule ℂ D.M.Y} {lam' : Pl k → Multiset ℂ}
    {c : Ix (n + 1) (S₁ \ T) → Ol p} (i1 : IsIrreducibleSubrepresentation D.M Y') (i2 : IsSphericalAtInertPlaces D.q D.M Y')
    (sc : ∃ ρ, IsSplitLocalComponent D.q D.M Y' w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) (off : D.Off Y' (S₁ \ T : Finset (Pl k)) lam')
    (hc : IsScaledHeckeEigenvalue ι b T lam' c) :
    ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ IsCrystallineWeightsIn (n + 1) lo hi k v.P σ ∧
      FrobeniusSumKillsDcrisAt v σ (n + 2) (fun e => (((hpoly (n + 1) (qw w) (coordW hwI c)).coeff e : Ol p) : Ql p)) ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' u)) := by
  obtain ⟨ρ₀, a₀, s₀⟩ := sc
  obtain ⟨Pi, hc', hs, hl⟩ := (hU k n hB l D Y' i1 i2).2 ⟨w₀, ρ₀, h0c, a₀, s₀⟩
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
  obtain ⟨σ, h1, h2, -, h4⟩ := hG k p ι (n + 1) Pi (Nat.succ_pos n) rc
  have sat : ∀ u, u ∉ S₁ \ T → cP u ≠ u → (Pi.loc u).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc u) = lam' u := fun u hu hc' => by
    obtain ⟨ρ, a, b, e⟩ := off u (fun q => hu (Finset.mem_coe.1 q)) hc'
    obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hc' a (hl u hc')) b
    exact ⟨s', e'.trans e⟩
  have Pw := sat w hwI.1 hwI.2
  have sc0 : AutomorphicRepresentationsGL.SC (Pi.loc w₀) := AttachedGaloisRepresentation.sc_tr s₀ (AttachedGaloisRepresentation.uniq I D i1 h0c a₀ (hl w₀ h0c)) (hl w₀ h0c).1
  have fN : {x : Pl k | ¬ (Pi.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi)
  have ae : ∀ᶠ x in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k x, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat (Pi.loc x))) := by
    refine eventually_cofinite.2 ((fN.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).subset fun x hx => ?_)
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact hx fun v' => h4 x v' q.2 q.1
  obtain ⟨c1, M, hM, hb⟩ := hCW k p ι n Pi l.a σ hn rc hc'.2.2 h1 h2 ae w v hw Pw.1
  have ats : AtS ι E₀ (ovP k p ∪ {u | ¬ (Pi.loc u).Sph}) (fun u => AutomorphicTensorProduct.sat (Pi.loc u)) σ := by
    refine ⟨h1, h2, fun u v' hu _ => h4 u v' (fun q => hu (.inl q)) (by_contra fun q => hu (.inr q))⟩
  have es := hE Pi σ hc' hs sc0 Pw.1 ats
  rw [Pw.2] at es
  have card : (lam' w).card = n + 1 := (hc (⟨w, hwI⟩, 0)).1
  refine ⟨σ, h1, ⟨c1, M, hM, fun j hj x hx => ?_⟩, (polynomialKillsDcrisAt_iff_frobeniusSumKillsDcrisAt ι L v σ card (b := b) fun i hi => ?_).1 es,
    fun u v' hu hsu => ?_⟩
  · obtain ⟨q1, q2⟩ := hb j hj x hx
    obtain ⟨t1, t2⟩ := hlh (ι.toRingHom.comp (j.comp (algebraMap k Qb)))
    exact ⟨t1.trans q1, q2.trans t2⟩
  · have hi' : i < n + 2 := by omega
    simp only [coordW, dif_pos hi']
    rw [(hc _).2, if_pos hwT]
  · have hu' : u ∉ S₁ \ T := fun q => hu (Finset.mem_sdiff.1 q).1
    obtain ⟨s', e⟩ := sat u hu' (split_ne hsu)
    rw [← e]
    exact h4 u v' (fun q => hu (hSp u q)) s'
end EichlerShimuraIwahori.CongruenceRelationMember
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
open AutomorphyLifting.X (IsCrystallineWeightsIn)
open Crystallinity (IsPlaceOfEmbedding Free)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
open UnitarySimilitudeShimura (hpoly qw)

theorem dOF : CongruenceRelationImplication := by
  intro I hL hU hG hFX hCW hLim hModuleSystemLawsStatement k _ _ p _ ι E₀ n l l' D D' Y S lam r w v w₀ ρ hn hB0 hB hsp irr sph fS off ats
    hw h0 w0w w0c hwt lw sw hE
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB.1.1
  have hcw : cP w ≠ w := hsp w hw
  set B0 : Set (Pl k) := S ∪ ovP k p with hB0'
  have fB0 : B0.Finite := fS.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))
  have fA := fB0.union (fB0.image (conjPlace k))
  let S₁ : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ S₁ ↔ x ∈ B0 ∪ conjPlace k '' B0 := fun x => by simp only [S₁, Set.Finite.mem_toFinset]
  have cS : ∀ x ∈ S₁, cP x ∈ S₁ := fun x q₀ => by
    rcases (mS x).1 q₀ with q | ⟨y, q, rfl⟩
    · exact (mS _).2 (.inr ⟨x, q, rfl⟩)
    · refine (mS _).2 (.inl ?_)
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  have sub0 : ∀ x ∈ B0, x ∈ S₁ := fun x q => (mS x).2 (.inl q)
  have hSp : ∀ x ∈ ovP k p, x ∈ S₁ := fun x q => sub0 x (.inr q)
  have hS : ∀ x ∈ S, x ∈ S₁ := fun x q => sub0 x (.inl q)
  let T : Finset (Pl k) := {w, cP w}
  have mT : ∀ x, x ∈ T ↔ x = w ∨ x = cP w := fun x => by simp [T]
  have Tc : ∀ x ∈ T, x ∈ ovP k p ∧ cP x ∈ T := fun x hx => by
    rcases (mT x).1 hx with e | e
    · exact ⟨e ▸ hw, (mT _).2 (.inr (by rw [e]))⟩
    · exact ⟨e ▸ AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hw, (mT _).2 (.inl (by rw [e, cc]))⟩
  have hT : ∀ x ∈ T, x ∈ S₁ := fun x hx => hSp x (Tc x hx).1
  obtain ⟨ρ', a', -, b', -⟩ := AttachedGaloisRepresentation.loc_conj hL D rfl hcw lw
  let lam₁ : Pl k → Multiset ℂ := fun x => if x = w then AutomorphicTensorProduct.sat ρ else if x = cP w then AutomorphicTensorProduct.sat ρ' else lam x
  have lw₁ : lam₁ w = AutomorphicTensorProduct.sat ρ := by simp [lam₁]
  have lo₁ : ∀ x, x ∉ T → lam₁ x = lam x := fun x hx => by
    have h1 : x ≠ w := fun e => hx ((mT x).2 (.inl e))
    have h2 : x ≠ cP w := fun e => hx ((mT x).2 (.inr e))
    simp [lam₁, h1, h2]
  have off₁ : D.Off Y (S₁ \ T : Finset (Pl k)) lam₁ := fun x hx hc => by
    by_cases e1 : x = w
    · subst e1
      exact ⟨ρ, lw, sw, lw₁.symm⟩
    by_cases e2 : x = cP w
    · subst e2
      exact ⟨ρ', a', b'.2 sw, by simp [lam₁, hcw]⟩
    have xT : x ∉ T := fun q => ((mT x).1 q).elim e1 e2
    have xS : x ∉ S := fun q => hx (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hS x q, xT⟩))
    obtain ⟨σ, q1, q2, q3⟩ := off x xS hc
    exact ⟨σ, q1, q2, q3.trans (lo₁ x xT).symm⟩
  obtain ⟨b, a, ha, hm⟩ := hFX k p ι n l l' D D' Y S₁ T lam₁ w₀ unr (fun x hx => ⟨hsp x hx, hSp x hx⟩) h0
    (fun e => ((mT _).1 e).elim w0w w0c) cS Tc
    (fun i x hi hx => ((mT x).1 hx).elim (fun e => hwt i (.inl (e ▸ hi))) fun e => hwt i (.inr (e ▸ hi))) irr sph off₁
  have hwT : w ∈ T := (mT w).2 (.inl rfl)
  have hwI : w ∉ S₁ \ T ∧ cP w ≠ w := ⟨fun q => (Finset.mem_sdiff.1 q).2 hwT, hcw⟩
  let lo : ℤ := -∑ τ, |l'.a τ (Fin.last n)|
  let hi : ℤ := ∑ τ, |l'.a τ 0| + n
  have hlh : ∀ τ, lo ≤ l'.a τ (Fin.last n) ∧ l'.a τ 0 + n ≤ hi := fun τ => by
    have q1 := Finset.single_le_sum (f := fun τ => |l'.a τ (Fin.last n)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ τ)
    have q2 := Finset.single_le_sum (f := fun τ => |l'.a τ 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
    have q3 := neg_abs_le (l'.a τ (Fin.last n))
    have q4 := le_abs_self (l'.a τ 0)
    simp only [lo, hi] at q1 q2 ⊢
    constructor <;> linarith
  have hlo : lo ≤ hi := by
    have q1 : 0 ≤ ∑ τ, |l'.a τ (Fin.last n)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have q2 : 0 ≤ ∑ τ, |l'.a τ 0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [lo, hi]
    omega
  have hrS : ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (lam₁ u)) := fun u v' hu hsu => by
    rw [lo₁ u fun q => hu (hT u q)]
    exact ats.2.2 u v' (fun q => hu (hS u q)) hsu
  have lim := hLim p (n + 1) (n + 2) lo hi k w v r (fun e => (hpoly (n + 1) (qw w) (FrobeniusTraceCongruence.coordW hwI a)).coeff e) hlo
    ((UnitarySimilitudeShimura.Cg.nat_over v _).1 hw) ats.1 ats.2.1 fun m => by
    obtain ⟨J, fJ, Y', lam', c, h1, h2⟩ := hm m
    have hj := fun j => CongruenceRelationMember.member I hU hG hCW (hModuleSystemLawsStatement p) ι hB hn D' hlh hSp v hw hwT hwI (hsp w₀ h0) hE
      (h1 j).1 (h1 j).2.1 (h1 j).2.2.1 (h1 j).2.2.2.1 (h1 j).2.2.2.2
    choose σ q1 q2 q3 q4 using hj
    exact ⟨J, fJ, σ, fun j e => (hpoly (n + 1) (qw w) (FrobeniusTraceCongruence.coordW hwI (c j))).coeff e,
      FrobeniusTraceCongruence.SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)), FrobeniusTraceCongruence.splitInverseFrobeniusElements_subset, FrobeniusTraceCongruence.splitInverseFrobeniusElements_dense hB0 S₁.finite_toSet,
      fun j => ⟨q1 j, q2 j, q3 j⟩,
      fun Q hQ => FrobeniusTraceCongruence.cong ι hT hwI ha hrS (fun j => (h1 j).2.2.2.2) q4 h2 Q hQ⟩
  have card : (lam₁ w).card = n + 1 := (ha (⟨w, hwI⟩, 0)).1
  rw [← lw₁]
  refine (HeckePolynomialCongruence.polynomialKillsDcrisAt_iff_frobeniusSumKillsDcrisAt ι (hModuleSystemLawsStatement p) v r card (b := b) (t := FrobeniusTraceCongruence.coordW hwI a) fun i hi => ?_).2 lim
  have hi' : i < n + 2 := by omega
  simp only [FrobeniusTraceCongruence.coordW, dif_pos hi']
  rw [(ha _).2, if_pos hwT]
end EichlerShimuraIwahori
end
end
