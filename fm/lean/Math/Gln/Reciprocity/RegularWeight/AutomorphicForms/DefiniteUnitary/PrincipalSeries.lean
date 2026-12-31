import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.UnlinkedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
section

open scoped Matrix Classical NumberField Kronecker
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace FramedDeformation
namespace AtFPs
open _root_.TameTaylorWilesSystems
open _root_.TameTaylorWilesSystems.S1
noncomputable section

theorem ps_sys (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : _root_.BaseChangeAndInduction.Glob) {l a : ℕ} [Fact l.Prime]
    (ι : _root_.AutomorphyLiftingStatement.Ql l ≃+* ℂ) (K : Fld) [NumberField K]
    (ha1 : 0 < a) (π : _root_.AutomorphicRepresentationsGL.Cusp K (Fin a)) (R : _root_.AutomorphyLiftingStatement.Rep a (Ol l))
    (hcont : IsRep (_root_.CharactersWithLocalConditions.Gal K) R) (hc : _root_.AutomorphyLifting.E.LocalGlobalCompatibleEveryRank π ι R)
    (w : _root_.TameTaylorWilesSystems.Pl K) (P : Ideal Zb) (hw : _root_.TameTaylorWilesSystems.Ov w P) (hl : (l : Zb) ∉ P) (hs : _root_.PolarisedDeformation.Spl K P)
    {M : Type} [AddCommGroup M] [Module (_root_.AutomorphyLiftingStatement.Ql l) M] (τ : Representation (_root_.AutomorphyLiftingStatement.Ql l) (_root_.TameTaylorWilesSystems.Gv w a) M)
    (W : Submodule (_root_.AutomorphyLiftingStatement.Ql l) M)
    (hW : W ≤ _root_.Submodule.span (_root_.AutomorphyLiftingStatement.Ql l) {f | ∃ φ : (π.loc w).Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ ((π.loc w).π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    (ϖ : (_root_.TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin a → _root_.TameTaylorWilesSystems.Fv w → _root_.AutomorphyLiftingStatement.Ql l) (u : ℕ → _root_.AutomorphyLiftingStatement.Ql l)
    (hϖ : _root_.TameTaylorWilesSystems.Unif ϖ) (hχ : ∀ j, IsTameChar w (χ j)) (f : M)
    (hf : f ∈ W ⊓ _root_.TameTaylorWilesSystems.Iso τ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (chB w (fun i => i.val) χ)) (hf0 : f ≠ 0)
    (hu : ∀ j ≤ a, u j ≠ 0 ∧ _root_.TameTaylorWilesSystems.hkR τ (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (_root_.TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (chB w (fun i => i.val) χ)
      (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f)
    (hunl0 : ∀ i j : Fin a, i ≠ j → (∃ z, _root_.Valued.v z = 1 ∧ χ i z ≠ χ j z) ∨
      (Ideal.absNorm w.asIdeal : _root_.AutomorphyLiftingStatement.Ql l) * ((Ideal.absNorm w.asIdeal : _root_.AutomorphyLiftingStatement.Ql l) ^ i.val * u (i + 1) / u i) ≠
        (Ideal.absNorm w.asIdeal : _root_.AutomorphyLiftingStatement.Ql l) ^ j.val * u (j + 1) / u j) :
    PSg w P R ϖ χ fun i => (Ideal.absNorm w.asIdeal : _root_.AutomorphyLiftingStatement.Ql l) ^ i.val * u (i + 1) / u i := by
  have hunl1 : ∀ i j : Fin a, i ≠ j → (∃ t : (_root_.TameTaylorWilesSystems.Fv w)ˣ, _root_.Valued.v (t : _root_.TameTaylorWilesSystems.Fv w) = 1 ∧ χ i t ≠ χ j t) ∨
      (Ideal.absNorm w.asIdeal : _root_.AutomorphyLiftingStatement.Ql l) * ((Ideal.absNorm w.asIdeal : _root_.AutomorphyLiftingStatement.Ql l) ^ i.val * u (i + 1) / u i) ≠
        (Ideal.absNorm w.asIdeal : _root_.AutomorphyLiftingStatement.Ql l) ^ j.val * u (j + 1) / u j := fun i j hij =>
    (hunl0 i j hij).imp (fun ⟨z, hz, hne⟩ => by
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz
      exact ⟨Units.mk0 z hz0, hz, hne⟩) _root_.id
  have hP := hw.1
  obtain rfl : (_root_.PolarisedDeformation.pt K P hP).v = w := place_eq_of_over hw hP
  set x := _root_.PolarisedDeformation.pt K P hP
  obtain ⟨hgood, -⟩ := hG K a π x.v ha1
  obtain ⟨y, hy, hy0, hyu⟩ := _root_.TameTaylorWilesSystems.S1.eig_vec hF hU ι (π.loc x.v) hgood τ W hW χ hχ ϖ hϖ u hf hf0
    (fun j hj => (hu j hj).2)
  obtain ⟨ξ, hξc, hξs, hξu, hξϖ⟩ := hJ x a (π.loc x.v) (fun i t => ι (χ i t)) ϖ (fun j => ι (u j))
    hgood (fun i => _root_.TameTaylorWilesSystems.S1.tame_map ι (hχ i)) hϖ y hy hy0
    (fun j hj => ⟨fun e => (hu j hj).1 (ι.injective (e.trans (map_zero ι).symm)), hyu j hj⟩)
  have hunl : ∀ i j, ξ i ≠ ξ j * _root_.BaseChangeAndInduction.nu x 1 := _root_.LocalGlobalTorsion.IwahoriEigenvector.unl x ξ (fun i t => ι (χ i t)) ϖ _ _ hϖ hξu hξϖ
    (fun i j hij => (hunl1 i j hij).imp (fun ⟨t, ht, hne⟩ => ⟨t, ht, fun e => hne (ι.injective e)⟩) fun hne e => hne
      (ι.injective (by simp only [map_mul, map_div₀, map_pow, map_natCast]; exact e)))
  obtain ⟨hfin, htr⟩ := ((hc.2 P hP hl).2 hs).2 ξ hξc hξs hunl
  let ξ' : Fin a → (_root_.TameTaylorWilesSystems.Fv x.v)ˣ →* (_root_.AutomorphyLiftingStatement.Ql l)ˣ := fun i =>
    (_root_.Units.map ι.symm.toRingHom.toMonoidHom).comp (ξ i * _root_.BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2))
  have hξ'v : ∀ i t, ((ξ' i t : (_root_.AutomorphyLiftingStatement.Ql l)ˣ) : _root_.AutomorphyLiftingStatement.Ql l) =
      ι.symm ((ξ i t : ℂ) * (_root_.BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ)) := fun i t => by simp [ξ']
  have hps := hL l a K x.v P R ϖ ξ' χ hw (isRep_mono hcont inf_le_right) hϖ
    hχ (fun i t ht => by
      have h1 : (_root_.BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ) = 1 := by
        rw [show _root_.BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t = 1 from WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ ht]; simp
      erw [hξ'v, hξu i t ht, h1, mul_one, RingEquiv.symm_apply_apply])
    hfin (fun g hg t ht => by
      obtain ⟨hW', ht'⟩ := rc_unit hP t ht
      subst ht'
      have h := htr ⟨g, hW'⟩
      apply ι.injective
      rw [h, _root_.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [hξ'v, RingEquiv.apply_symm_apply]
      simp only [_root_.WeilDeligneTheory.chQ, _root_.WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hW']
      simp [_root_.MonoidHom.mul_apply]
      rfl)
  convert hps using 1
  funext i
  erw [hξ'v, nu_pi x hϖ]
  have h := hξϖ i
  have e : (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-((1 - (a : ℂ)) / 2)) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) := by congr 1; ring
  rw [e, h]
  simp [map_div₀]
  rfl

end
end AtFPs
end FramedDeformation
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.AutomorphicFormSpan
open _root_.TameTaylorWilesSystems (Fac AlgebraicForms₃ IsAdmissibleOpenLevel Gd Ov Apart Gv)

variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem mem_algebraicForms_iff {Γ : Type} [Group Γ] {n : Type} [Fintype n] [DecidableEq n] {Δ U : Subgroup Γ}
    {τ : Γ → Matrix n n (Ql l)} {f : Γ → n → Ql l} :
    f ∈ AlgebraicForms₃ Δ U τ ↔ (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ U, ∀ x, τ u *ᵥ f (x * u) = f x := Iff.rfl

theorem algebraicForms_congr {Γ : Type} [Group Γ] {n : Type} [Fintype n] [DecidableEq n] {Δ U U' : Subgroup Γ}
    {τ τ' : Γ → Matrix n n (Ql l)} (hU : U = U') (h : ∀ u ∈ U, τ u = τ' u) : AlgebraicForms₃ Δ U τ = AlgebraicForms₃ Δ U' τ' := by
  subst hU
  ext f
  rw [mem_algebraicForms_iff, mem_algebraicForms_iff]
  exact ⟨fun hf => ⟨hf.1, fun u hu x => by rw [← h u hu]; exact hf.2 u hu x⟩,
    fun hf => ⟨hf.1, fun u hu x => by rw [h u hu]; exact hf.2 u hu x⟩⟩

theorem disj {T : Finset (Ideal Zb)} {Q₀ Q : Finset (_root_.TameTaylorWilesSystems.Pl K)}
    (hT : _root_.TameTaylorWilesSystems.S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q₀) (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w) : Disjoint Q₀ Q := by
  rw [Finset.disjoint_left]
  intro w h0 h1
  obtain ⟨P, o⟩ := _root_.TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
  exact (hT P o.1 ((hQ w h1) P o).1).2.2 w h0 o

def jJ (Q : Finset (_root_.TameTaylorWilesSystems.Pl K)) (J₀ J : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)) :
    ∀ w : _root_.TameTaylorWilesSystems.Pl K, Subgroup (Gv w a) := fun w => if w ∈ Q then J w else J₀ w

def eta (Q : Finset (_root_.TameTaylorWilesSystems.Pl K)) (η : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gv w a → Ql l) :
    ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gv w a → Ql l := fun w => if w ∈ Q then η w else fun _ => 1


section lev
variable {T₀ T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ} {Q₀ Q : Finset (_root_.TameTaylorWilesSystems.Pl K)}
  {J₀ J : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}

theorem levJ_eq_levJ_union (D₀ : Fac (PolarisedDeformation.kp K) K T₀ a Γ U) (D' : Fac (PolarisedDeformation.kp K) K T a Γ (D₀.levelAtPlaces Q₀ J₀))
    (hp : D'.p = D₀.p) (hdis : Disjoint Q₀ Q) : D'.levelAtPlaces Q J = D₀.levelAtPlaces (Q₀ ∪ Q) (jJ Q J₀ J) := by
  ext u
  simp only [Fac.levelAtPlaces, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, hp, Finset.mem_union, jJ]
  constructor
  · rintro ⟨⟨hu, h0⟩, h1⟩
    refine ⟨hu, fun w hw => ?_⟩
    by_cases hq : w ∈ Q
    · rw [if_pos hq]; exact h1 w hq
    · rw [if_neg hq]; exact h0 w (hw.resolve_right hq)
  · rintro ⟨hu, h⟩
    refine ⟨⟨hu, fun w hw => ?_⟩, fun w hw => ?_⟩
    · have hq : w ∉ Q := Finset.disjoint_left.1 hdis hw
      have := h w (Or.inl hw)
      rwa [if_neg hq] at this
    · have := h w (Or.inr hw)
      rwa [if_pos hw] at this

theorem prod_eta (η : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gv w a → Ql l) (hdis : Disjoint Q₀ Q) (p : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gv w a) :
    ∏ w ∈ Q₀ ∪ Q, eta Q η w (p w) = ∏ w ∈ Q, η w (p w) := by
  rw [Finset.prod_union hdis, Finset.prod_eq_one (fun w hw => by simp [eta, Finset.disjoint_left.1 hdis hw]),
    one_mul]
  exact Finset.prod_congr rfl fun w hw => by simp [eta, hw]

theorem sJ_eq_sJ_union {n : Type} [Fintype n] [DecidableEq n] (D₀ : Fac (PolarisedDeformation.kp K) K T₀ a Γ U)
    (D' : Fac (PolarisedDeformation.kp K) K T a Γ (D₀.levelAtPlaces Q₀ J₀)) (hp : D'.p = D₀.p) (hdis : Disjoint Q₀ Q) (Δ : Subgroup Γ)
    (τ' τ₀ : Γ → Matrix n n (Ql l)) (hτ : ∀ u ∈ U, τ' u = τ₀ u) (η : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gv w a → Ql l) :
    D'.CharacterIsotypicForms Δ τ' Q J η = D₀.CharacterIsotypicForms Δ τ₀ (Q₀ ∪ Q) (jJ Q J₀ J) (eta Q η) := by
  unfold Fac.CharacterIsotypicForms
  refine algebraicForms_congr (levJ_eq_levJ_union D₀ D' hp hdis) fun u hu => ?_
  have hU : u ∈ U := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).1
  rw [hp, prod_eta η hdis (fun w => D₀.p w u⁻¹), hτ u hU]

theorem admJ_union (hT : _root_.TameTaylorWilesSystems.S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q₀) (hG0 : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) ∅ w)
    (h0 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q₀ J₀ (fun _ _ => (1 : Ql l))) {η : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gv w a → Ql l}
    (h1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ (Q₀ ∪ Q) (jJ Q J₀ J) (eta Q η) := by
  refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
  · by_cases hq : w ∈ Q
    · obtain ⟨g, hJ, h1', hm, hc⟩ := h1.1 w hq
      simp only [jJ, eta, if_pos hq]
      exact ⟨hG0 w g, hJ, h1', hm, hc⟩
    · have hw0 : w ∈ Q₀ := (Finset.mem_union.1 hw).resolve_right hq
      simpa [jJ, eta, hq] using h0.1 w hw0
  · rcases Finset.mem_union.1 hw with a0 | a1 <;> rcases Finset.mem_union.1 hw' with b0 | b1
    · exact h0.2 w a0 w' b0 hne
    · exact _root_.TameTaylorWilesSystems.S1.apart_Q' hT (h1.1 w' b1).1 a0
    · exact _root_.TameTaylorWilesSystems.S1.apart_Q hT (h1.1 w a1).1 b0
    · exact h1.2 w a1 w' b1 hne

end lev

theorem sJ_le_iSup_inf_of {T₀ T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ} {Q₀ : Finset (_root_.TameTaylorWilesSystems.Pl K)}
    {J₀ : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)} {n : Type} [Fintype n] [DecidableEq n]
    (D₀ : Fac (PolarisedDeformation.kp K) K T₀ a Γ U) (D' : Fac (PolarisedDeformation.kp K) K T a Γ (D₀.levelAtPlaces Q₀ J₀)) (hp : D'.p = D₀.p)
    (Δ : Subgroup Γ) (τ' τ₀ : Γ → Matrix n n (Ql l)) (hτ : ∀ u ∈ U, τ' u = τ₀ u)
    (hT : _root_.TameTaylorWilesSystems.S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q₀) (hG0 : ∀ w : _root_.TameTaylorWilesSystems.Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) ∅ w)
    (h0 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q₀ J₀ (fun _ _ => (1 : Ql l))) {X Y : Type} (V : X → Submodule (Ql l) (Γ → n → Ql l))
    (V' : Y → Submodule (Ql l) (Γ → n → Ql l)) (e : Y ≃ X) (he : ∀ y, V' y = V (e y))
    (hspan : ∀ Q J η, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η → D₀.CharacterIsotypicForms Δ τ₀ Q J η ≤ ⨆ x, V x ⊓ D₀.CharacterIsotypicForms Δ τ₀ Q J η) :
    ∀ Q J η, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η → D'.CharacterIsotypicForms Δ τ' Q J η ≤ ⨆ y, V' y ⊓ D'.CharacterIsotypicForms Δ τ' Q J η := by
  intro Q J η hA
  have hdis := disj hT fun w hw => (hA.1 w hw).1
  rw [sJ_eq_sJ_union D₀ D' hp hdis Δ τ' τ₀ hτ η]
  refine (hspan _ _ _ (admJ_union hT hG0 h0 hA)).trans (iSup_le fun x => le_iSup_of_le (e.symm x) ?_)
  rw [he, e.apply_symm_apply]

end FramedDeformation.AutomorphicFormSpan
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.AtFSys

theorem tr_eq {l a : ℕ} [Fact l.Prime] {F L : Fld} [NumberField L] {T T' : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U U' : Subgroup Γ} (D : TameTaylorWilesSystems.Fac F L T a Γ U) (D' : TameTaylorWilesSystems.Fac F L T' a Γ U') (hi : D.i = D'.i) (w : TameTaylorWilesSystems.Pl L)
    (ι : Type) : D.tr w (Ql l) ι = D'.tr w (Ql l) ι := by
  ext h f x
  simp [_root_.TameTaylorWilesSystems.Fac.tr, hi]

section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  {𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅} (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) {T : Finset (Ideal Zb)} {U : Subgroup 𝒢.Γ}
  (D' : TameTaylorWilesSystems.Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ U)

theorem isotypic_local_components (hi : D'.i = 𝒢.D.i) (hG0 : ∀ w : TameTaylorWilesSystems.Pl K, _root_.TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) T w → _root_.TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w)
    (hnl : ∀ w : TameTaylorWilesSystems.Pl K, _root_.TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) T w → ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) (y : 𝒟.X) (hx : 𝒟.gd y)
    (w : TameTaylorWilesSystems.Pl K) (hw : _root_.TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) T w) :
    𝒟.V y ≤ Submodule.span (Ql l)
        {f | ∃ φ : ((𝒟.π y).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l),
          (∀ z, φ z ∈ 𝒟.V y) ∧ (∀ h z, φ (((𝒟.π y).loc w).π h z) = D'.tr w (Ql l) _ h (φ z)) ∧
          ∃ z, f = φ z} := by
  have hwl : (l : 𝓞 K) ∉ w.asIdeal := fun h => by
    obtain ⟨P', o⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    exact hnl w hw P' o ((TameTaylorWilesSystems.ReducedTraces.natCast_mem_iff_of_over o l).2 h)
  have hact : ∀ h, 𝒢.D.act 𝒟.ξ w h = D'.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h := fun h => by
    rw [tr_eq D' 𝒢.D hi]
    exact AutomorphyLifting.X.AutomorphicFormAnyWeight.act_tr 𝒢.D 𝒟.ξ w h (𝒟.ξ1 w (hG0 w hw) hwl h)
  have := 𝒟.loc y w hx (hG0 w hw)
  simpa only [hact] using this

end

def sysF {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
    {𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅} (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) {T : Finset (Ideal Zb)} {Q₀ : Finset (TameTaylorWilesSystems.Pl K)}
    {J₀ : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)} (D' : TameTaylorWilesSystems.Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q₀ J₀))
    (hi : D'.i = 𝒢.D.i) (hp : D'.p = 𝒢.D.p) {E : Cf l}
    {τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)}
    (hτ : ∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j)
    (𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ) (e : 𝒜.X ≃ 𝒟.X) (he : ∀ x, 𝒜.V x = 𝒟.V (e x) ∧ 𝒜.r x = 𝒟.r (e x))
    (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hSph : FramedDeformation.AtSSt.SphericalHeckeConstituentsPosRank) (hJ : TameTaylorWilesSystems.T.Jac) (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob)
    (ha : 0 < a) (hFd : PolarisedDeformation.Fd K)
    (h0 : TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q₀ J₀ (fun _ _ => (1 : Ql l))) (hT : _root_.TameTaylorWilesSystems.S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q₀)
    (hG0 : ∀ w : TameTaylorWilesSystems.Pl K, _root_.TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) T w → _root_.TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w)
    (hnl : ∀ w : TameTaylorWilesSystems.Pl K, _root_.TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) T w → ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) :
    FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) D' 𝒢.Δ E τ ι where
  X := 𝒜.X
  V := 𝒜.V
  r := 𝒜.r
  rep := 𝒜.rep
  inv := 𝒜.inv
  small := 𝒜.small
  stab := 𝒜.stab
  span := 𝒜.span
  spanJ := by
    have hτ' : ∀ u ∈ 𝒢.U, (fun g => (τ g).map ((↑) : OE E → Ql l)) u = 𝒢.τ 𝒟.ξ u :=
      fun u hu => Matrix.ext fun i j => hτ u hu i j
    exact FramedDeformation.AutomorphicFormSpan.sJ_le_iSup_inf_of 𝒢.D D' hp 𝒢.Δ _ _ hτ' hT hG0 h0 𝒟.V 𝒜.V e (fun x => (he x).1) 𝒟.span
  cont := 𝒜.cont
  pol := 𝒜.pol
  inert := 𝒜.inert
  sph := 𝒜.sph
  sphK := fun x w P hirr hw hOv hne ϖ φ hϖ hφ k hk f hf => by
    have hx : 𝒟.gd (e x) := 𝒟.up (e x) (by rw [← (he x).2]; exact hirr)
    have h1 := hSph l a K ι wt 𝒢 𝒟 (e x) w P hFd ha hx (hG0 w hw) hOv (hnl w hw P hOv)
      (by rw [← (he x).1, ← tr_eq D' 𝒢.D hi]; exact hne) ϖ φ hϖ hφ k hk f
      (by rw [← (he x).1, ← tr_eq D' 𝒢.D hi]; exact hf)
    rw [tr_eq D' 𝒢.D hi, (he x).2]
    exact h1
  ps := fun x w P ϖ χ u hirr hw hOv hϖ hχ f hf hf0 hu hdist => by
    have hx : 𝒟.gd (e x) := 𝒟.up (e x) (by rw [← (he x).2]; exact hirr)
    have hcmp : _root_.AutomorphyLifting.E.LocalGlobalCompatibleEveryRank (𝒟.π (e x)) ι (𝒟.r (e x)) :=
      (hGal l a K ι (𝒟.π (e x)) ha hFd (𝒟.mem _ hx).conjSelfDual₂ ⟨wt, (𝒟.mem _ hx).wt⟩).2 (𝒟.r (e x))
        (𝒟.att _ hx) (𝒟.ss _)
    have hW := isotypic_local_components 𝒟 D' hi hG0 hnl (e x) hx w hw
    rw [← (he x).1] at hW
    rw [(he x).2]
    exact FramedDeformation.AtFPs.ps_sys TameTaylorWilesSystems.finIdx (TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx) hJ hL hG ι K ha (𝒟.π (e x)) (𝒟.r (e x)) (𝒟.cont _)
      hcmp w P hOv (hnl w hw P hOv) (hw P hOv).2 _ (𝒜.V x) hW ϖ χ u hϖ hχ f hf hf0 hu hdist
  π x := 𝒟.π (e x)
  irreducible_attached x hirr := by
    have hx : 𝒟.gd (e x) := 𝒟.up (e x) (by rw [← (he x).2]; exact hirr)
    refine ⟨(𝒟.mem _ hx).conjSelfDual₂, ⟨wt, (𝒟.mem _ hx).wt⟩, ?_⟩
    rw [(he x).2]
    exact 𝒟.att _ hx
  loc x w hirr hw := by
    have hx : 𝒟.gd (e x) := 𝒟.up (e x) (by rw [← (he x).2]; exact hirr)
    have hW := isotypic_local_components 𝒟 D' hi hG0 hnl (e x) hx w hw
    rw [← (he x).1] at hW
    exact hW

end FramedDeformation.AtFSys
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

theorem FramedDeformation.sysFOf_holds (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hSph : FramedDeformation.AtSSt.SphericalHeckeConstituentsPosRank) (hJ : TameTaylorWilesSystems.T.Jac) (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces)
    (hG : BaseChangeAndInduction.Glob) : FramedDeformation.AtNSt.SysFOf := by
  intro l a _ K _ ι wt 𝒢 𝒟 T Q₀ J₀ D' E τ 𝒜 e hi hp hτ he ha1 _ hFd _ _ h0 hT hG0 hnl
  exact ⟨FramedDeformation.AtFSys.sysF 𝒟 D' hi hp hτ 𝒜 e he hGal hSph hJ hL hG (lt_trans zero_lt_one ha1) hFd h0 hT hG0 hnl,
    e, he⟩

end
