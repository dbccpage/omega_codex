import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.ChartsGaloisGroups
import Gln.Results.AllFields.Lifts.WeilDeligneParameters
import Gln.Results.AllFields.BlockLifts.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open LocalLanglandsTheory (SU2)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open WeilDeligneDictionary (ptOf FinPar)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (nrm)
open CharactersWithLocalConditions (Gal mem_Gal)
open AutomorphicRepresentationsGL (plE)
open WeilDeligneTheory (weil)

namespace FinitePlaceParameters
variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {ψ : ∀ i, Fam (E i) (n i)} {v : Pl F} {ι : AlgebraicClosure F →+* (lf v).Kb} (C : Chart F E n) {A : ∀ i, AutomorphicTensorProduct.Isob (C.K i)} (S : BlockLifts.Splitting C.k A n)

omit [NumberField F] [∀ i, NumberField (E i)] in
theorem parameters : Nonempty (Lift.Parameters C.k S.f) :=
  have ⟨_, _, _, _, _, h, _⟩ := exactLifts.2
  (h C.k _ _ S.f fun j => ⟨C.le _, S.isSplitting.1 j⟩).2.2.1

theorem bridge (l : Lift.Parameters C.k S.f) (H : ∀ i, Has (C.τ i) (ψ i) (A i)) (o : IsOver v ι) :
    ∃ (θ : (lf v).W ≃* (ptOf C.σ v).W) (g : Gal C.k) (Λ : (lf v).W × SU2 →* LGroup ℂ F E n),
      (∀ p, Λ p = C.Φ (⟨1, g⟩ * S.β (FunctorialOperations.normTwistFinite S.x l (plE C.σ v) (θ p.1, p.2)) * (⟨1, g⟩ : FunctorialOperations.ComplexLGroup C.k C.K n)⁻¹)) ∧
      (∀ w, WeilDeligneTheory.deg C.k (ptOf C.σ v).P (θ w) = LocalCorrespondence.LF.deg w) ∧ Places E ι ∧ (∃ a l N, Built ψ ι Λ a l N) ∧
      ∀ m (V : LocalCorrespondence.WD (lf v) m) φ (μ : (ptOf C.σ v).W × SU2 →* GL (Fin m) ℂ), FinPar C.σ v V φ → IsSemisimple μ →
        (∀ p, (μ p).val.trace = FunctorialOperations.character (ptOf C.σ v) φ p.1 p.2.val) → IsJacobsonMorozovForm (nrm (1 / 2)) V.ρ V.N fun p => μ (θ p.1, p.2) := by
  have par := ((BlockLifts.result.2.2.1 C.k s C.K C.le A n).1 S l).1
  obtain ⟨c, ι₀, h, ext, alg⟩ := pre C.σ v
  obtain ⟨g₀, hg⟩ := LocalCorrespondence.emb (lf v) ι₀ (ι.comp C.J.toRingHom)
  replace hg (z) : ι₀ z = ι (C.J (g₀ z)) := hg z
  lift g₀ to Gal C.k using mem_Gal.2 fun a ha => C.J.injective (ι.injective (by rw [← hg, alg ⟨a, ha⟩, C.lies ⟨a, ha⟩, o])) with g
  let M := h.toModel₂ LocalCorrespondence.Fin0.dw3
  have eq (w z) : ι₀ ((M.θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι₀ z) := M.eq w z
  let b : FunctorialOperations.ComplexLGroup C.k C.K n := ⟨1, g⟩
  let Λ : (lf v).W × SU2 →* LGroup ℂ F E n :=
    C.Φ.toMonoidHom.comp ((MulAut.conj b).toMonoidHom.comp ((S.β.comp (BlockLifts.twisted S l (plE C.σ v))).comp (M.θ.toMonoidHom.prodMap (.id _))))
  have hΛ (p) : Λ p = C.Φ (b * S.β (FunctorialOperations.normTwistFinite S.x l (plE C.σ v) (M.θ p.1, p.2)) * b⁻¹) := rfl
  have P : Places E ι := fun i t => by
    obtain ⟨u₁, w, e₁, -, ov⟩ := LGroupGaloisRepresentations.SatakeAux.exists_rep (C.le i) (plE C.σ v) (g⁻¹ • (C.emb i).symm t)
    obtain ⟨u, rfl⟩ := (plE (C.τ i)).surjective w
    obtain ⟨c', ι', h', -, alg'⟩ := pre (C.τ i) u
    obtain ⟨e, he⟩ := ext_of_pre h h' ov
    have key (y : C.K i) : ι (t (C.τ i y)) = ι₀ (u₁.1 y) :=
      (congrArg ι ((C.eq_emb_iff i (g * u₁) t).2 ((Equiv.symm_apply_eq _).1 (inv_smul_eq_iff.1 e₁)) y)).trans (hg _).symm
    refine ⟨u, e, (C.τ i).surjective.forall.2 fun y => ?_, fun w fix => ?_⟩
    · rw [key, he, ← alg']
      exact congrArg ι' (u₁.1.symm_apply_apply y)
    have mem : u₁.1⁻¹ * M.θ w * u₁.1⁻¹⁻¹ ∈ (ptOf (C.τ i) u).W := (ov.eqW weil).ge ⟨(ov.memW weil).2
      ((congrArg (· ∈ (ptOf C.σ v).W) (show u₁.1⁻¹⁻¹ * (u₁.1⁻¹ * M.θ w * u₁.1⁻¹⁻¹) * u₁.1⁻¹ = M.θ w by group)).mpr (M.θ w).2),
      mem_Gal.2 fun y hy => u₁.1.symm_apply_eq.2 (ι₀.injective ((eq w (u₁.1 y)).trans (by rw [← key ⟨y, hy⟩, fix])))⟩
    exact ⟨_, ((WeilDeligneDictionary.Fin1.ovFact _ _ e M (h'.toModel₂ LocalCorrespondence.Fin0.dw3) _ ⟨C.le i, ov.mem, he⟩).2.2 _ w).2 (congrArg Subtype.val ((h'.toModel₂ LocalCorrespondence.Fin0.dw3).θ.apply_symm_apply ⟨_, mem⟩))⟩
  refine ⟨M.θ, g, Λ, hΛ, M.deg, P, build P (fun i t u e th => ?_) fun p => C.J.surjective.forall.2 fun z => ?_, fun m V φ μ f ss tr => jm_model_of_trace_eq M V μ ss ?_⟩
  · obtain ⟨c', ι', h', ext', alg'⟩ := pre (C.τ i) u
    obtain ⟨s', hs⟩ := LocalCorrespondence.emb (lf u) (e.up ι₀) ι'
    obtain ⟨u₀, rfl⟩ := inv_surjective s'
    replace hs (z) : e.b (ι₀ z) = ι' (u₀⁻¹ z) := hs z
    have key (y : C.K i) : t (C.τ i y) = C.J (g.1 (u₀ y)) := ι.injective (e.b.injective (by
      rw [th, ← hg, hs, ← alg']
      exact congrArg ι' (u₀.symm_apply_apply y).symm))
    lift u₀ to Gal C.k using mem_Gal.2 fun a ha => g.1.injective (C.J.injective ((key (AutomorphicRepresentationsGL.incl (C.le i) ⟨a, ha⟩)).symm.trans (by
      rw [C.comm, t.commutes, mem_Gal.1 g.2 a ha, C.lies ⟨a, ha⟩]))) with u₁
    let M' := h'.toModel₂ LocalCorrespondence.Fin0.dw3
    obtain ⟨ov, -, im⟩ := WeilDeligneDictionary.Fin1.ovFact _ _ e M M' _ ⟨C.le i, inv_mem u₁.2, hs⟩
    obtain ⟨μ, ss, tr, val⟩ := entry_model S l par (plE C.σ v) i u₁ (plE (C.τ i) u) ov
    have fp : M'.par ((ψ i).fin u) = LocalLanglandsTheory.finiteParameter (ptOf (C.τ i) u) (A i) := (H i).1 u M' rfl ext'
    refine ⟨_, jm_model_of_trace_eq M' _ μ ss fun p => (tr p).trans (congrArg (FunctorialOperations.character _ · _ _) fp.symm), fun w' w m => ⟨?_, fun d => (val _ _ d ((im w' w).1 m)).trans ?_⟩⟩
    · refine (WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M _ w).symm.trans (.trans ?_ (((WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M' _ w').symm.trans (ov.nrm weil _ (M'.θ w').2)).symm))
      rw [(im w' w).1 m]
      exact congrArg _ (by group)
    · refine .trans ?_ (C.left _ i (g * u₁) t key).symm
      show _ = 1 * (S.β (FunctorialOperations.normTwistFinite S.x l (plE C.σ v) (M.θ w, d))).left i (g⁻¹ * (g * u₁) : Gal C.k) * 1⁻¹
      rw [inv_mul_cancel_left, inv_one, mul_one, one_mul]
  · rw [hΛ, C.right]
    show ι (C.J (g.1 ((S.β (FunctorialOperations.normTwistFinite S.x l (plE C.σ v) (M.θ p.1, p.2))).right.1 (g.1⁻¹ z)))) = _
    rw [right_twist, ← hg]
    exact (eq _ _).trans (congrArg p.1.1.1 ((hg _).trans (congrArg (fun y => ι (C.J y)) (g.1.apply_symm_apply z))))
  · have fp : M.par V = φ := f M rfl ext
    exact fun p => (tr p).trans (congrArg (FunctorialOperations.character _ · _ _) fp.symm)
end FinitePlaceParameters
open FinitePlaceParameters

theorem st_fin (no : St_normal) (ch : St_chart) : St_fin := fun a ε rec L F _ _ s E _ _ _ n C ψ A S H v => by
  obtain ⟨l⟩ := parameters C S
  refine ⟨⟨?_, fun ι o => ?_⟩, fun m r χ Y alg hY _ lf ι l' N' o h => ?_⟩
  · obtain ⟨c, ι₀, -, -, e⟩ := pre C.σ v
    exact ⟨ι₀.comp C.J.symm.toRingHom, C.σ.surjective.forall.2 fun y => (congrArg ι₀ (C.J.symm_apply_eq.2 (C.lies y).symm)).trans (e y)⟩
  · obtain ⟨θ, g, Λ, -, -, P, ⟨_, l₀, N₀, B⟩, -⟩ := bridge C S l H o
    exact ⟨⟨l₀, N₀, B.isFin⟩, fun _ _ _ _ => unique P⟩
  obtain ⟨θ, g, Λ, hΛ, -, P, ⟨_, l₀, N₀, B⟩, J⟩ := bridge C S l H o
  obtain ⟨_, _, _, al, _⟩ := lGroups.2
  have ss := no C.k _ _ (fun _ => C.le _) _ m _ S.x _ (BlockLifts.twisted S l (plE C.σ v)) ((al C.k _ _ (fun _ => C.le _) _ m _).1 (S.isBlockEmbedding.algebraic alg)) fun p =>
    ⟨l.fin _ p, WeilDeligneTheory.deg C.k (ptOf C.σ v).P p.1 * Real.log (ptOf C.σ v).q, by rw [ofReal_mul, ofReal_intCast]; rfl⟩
  have J' := J m (χ.fin v) _ _ (hY.1 v) (semisimple_conj (r (C.Φ ⟨1, g⟩)) ss) fun p =>
    (trace_units_conj (r (C.Φ ⟨1, g⟩)) _).trans (((lf l).1 _ p).trans (FunctorialOperations.characterAt_ptV Y _ _ _))
  refine lift P B ((((ch a ε rec L F s E n).2.2 C).2.2 m r).2.1.2 alg) ((congrArg (IsJacobsonMorozovForm _ _ _) (funext fun p => ?_)).mpr J') h
  rw [hΛ, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  rfl

end SectionsAndComplements.Close.FunctorialLifts
