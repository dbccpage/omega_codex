import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.Rationality
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AutomorphicGaloisRepresentations
open St World

theorem isConstantSignCharacter_one (k : Fld) [NumberField k] : IsConstantSignCharacter k (1 : AbsGaloisRat → ℂˣ) :=
  ⟨fun a _ b _ => by simp, ⟨k, inferInstance, le_rfl, fun g _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem oddGaloisRep_of (L : W0.Laws) : SignApproximation.AttachedIrreducibleRep := by
  intro hirr p _ k ι π n hH
  obtain ⟨hC, hrk, ha, hreg, polarization_condition⟩ := hH
  obtain ⟨_, hCM⟩ := id hC
  have hk : Nice k := ⟨inferInstance, Or.inr hCM⟩
  have hkF : IsTotallyRealOrCM k := Or.inr hCM
  obtain ⟨ρ, h1, h2, h3, h4⟩ :=
    L.gal k hk p ι π ((n : ℤ) - 1) n hrk ha hreg (fun _ => ⟨1, isConstantSignCharacter_one k, polarization_condition⟩)
  refine ⟨ρ, h1, h3, ?_, h4⟩
  have hpos : 0 < n := hrk ▸ (L.bas k hk π).1
  obtain ⟨φ, hc, hs, hi⟩ := L.up k n π hkF hrk
  let f : RamanujanSelberg.Form k := ⟨n, hpos, φ, hc⟩
  have hsat : HasSatakeAlmostEverywhere φ := GaloisAlmostEverywhereTransfer.satake_almostEverywhere_of_spherical (L.bas k hk π).2.1 hs
  have hreg' : UnitaryTraceFormula.RegAlgTw f 0 := by
    intro τ
    obtain ⟨j, rfl⟩ := GaloisAlmostEverywhereTransfer.ext_emb k τ
    refine ⟨W0.inf π j, hi j, ?_, fun z hz => ?_⟩
    · have := hreg j
      rwa [GaloisAlmostEverywhereTransfer.infinityType_singleton_eq] at this
    · obtain ⟨m, hm⟩ := ha j z (by rwa [GaloisAlmostEverywhereTransfer.infinityType_singleton_eq])
      exact ⟨-m, by rw [hm]; push_cast; ring⟩
  have hAtt : AttachedAlmostEverywhere ι f.φ 0 ρ := by
    obtain ⟨B1, hB1⟩ := h4
    obtain ⟨B2, hB2⟩ := (L.bas k hk π).2.1
    refine ⟨B1 ∪ B2, fun P v hP hO hv => ⟨W0.sat π P,
      hs P v hP hv (hB2 P hP (fun q hq => hO q (Finset.mem_union_right _ hq))), fun f' hf => ?_⟩⟩
    rw [hB1 P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) f' hf, GaloisAlmostEverywhereTransfer.satake_singleton₂]
    simp only [heckePoly, GaloisAlmostEverywhereTransfer.place_norm_eq_qN hv, f, sub_zero]
  exact hirr p k ι f 0 hkF hreg' hsat ρ h1 h2 hAtt

end RegularReciprocity.AutomorphicGaloisRepresentations
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

def ExistsStableLattice₂ : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : DworkFamily.St.Fld) (R : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ql l)), AutomorphicRepresentationsGL.IsRepQ (CharactersWithLocalConditions.Gal k) R →
  ∃ ρ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) ρ ∧ AutomorphyLiftingStatement.Iso (CharactersWithLocalConditions.Gal k) R (AutomorphyLiftingStatement.gen ρ)

theorem mem_integers_iff_norm_le_one₁₂ {l : ℕ} [Fact l.Prime] (x : AutomorphyLiftingStatement.Ql l) : x ∈ AutomorphyLiftingStatement.Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem norm_coe_integers_le_one₄ {l : ℕ} [Fact l.Prime] (x : AutomorphyLiftingStatement.Ol l) : ‖(x : AutomorphyLiftingStatement.Ql l)‖ ≤ 1 :=
  (mem_integers_iff_norm_le_one₁₂ _).1 x.2

theorem tr_gen' {l n : ℕ} [Fact l.Prime] (ρ : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l)) (g : CharactersWithLocalConditions.G) :
    (AutomorphyLiftingStatement.gen ρ g).val.trace = (((ρ g).val.trace : AutomorphyLiftingStatement.Ol l) : AutomorphyLiftingStatement.Ql l) :=
  (AddMonoidHom.map_trace (algebraMap (AutomorphyLiftingStatement.Ol l) (AutomorphyLiftingStatement.Ql l)) (ρ g).val).symm

theorem tr_int (hL : ExistsStableLattice₂) {p n : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (hr : DworkFamily.St.IsRep F ρ) :
    ∀ g ∈ DworkFamily.St.Gal F, ‖(ρ g).val.trace‖ ≤ 1 := by
  obtain ⟨ρ', -, X, hX⟩ := hL p n F ρ hr
  intro g hg
  have e := congrArg (fun M : GL (Fin n) (AutomorphyLiftingStatement.Ql p) => M.val.trace) (hX g hg)
  have e2 : ((X * ρ g * X⁻¹ : GL (Fin n) (AutomorphyLiftingStatement.Ql p)) : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ql p)).trace = (ρ g).val.trace := by
    rw [Units.val_mul, Matrix.trace_mul_comm, Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  rw [← e2, ← (show _ = _ from e), tr_gen']
  exact norm_coe_integers_le_one₄ _

theorem norm_p_eq {p : ℕ} [Fact p.Prime] : ‖(p : AutomorphyLiftingStatement.Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p)), norm_algebraMap', Padic.norm_p]

theorem lift_poly {p : ℕ} [Fact p.Prime] {σ : Type} (Q : MvPolynomial σ (AutomorphyLiftingStatement.Ql p)) (h : ∀ e, ‖Q.coeff e‖ ≤ 1) :
    ∃ Q0 : MvPolynomial σ (AutomorphyLiftingStatement.Ol p), MvPolynomial.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) Q0 = Q := by
  rw [← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro x hx
  obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
  exact ⟨⟨Q.coeff e, (mem_integers_iff_norm_le_one₁₂ _).2 (h e)⟩, rfl⟩

theorem eval_lift {p : ℕ} [Fact p.Prime] {σ : Type} (Q0 : MvPolynomial σ (AutomorphyLiftingStatement.Ol p)) (x : σ → AutomorphyLiftingStatement.Ol p) :
    MvPolynomial.eval (fun i => (x i : AutomorphyLiftingStatement.Ql p)) (MvPolynomial.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) Q0) =
      ((MvPolynomial.eval x Q0 : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) := by
  rw [MvPolynomial.eval_map]
  change _ = algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p) _
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

theorem trFam_const (hL : ExistsStableLattice₂) {p n : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (hr : DworkFamily.St.IsRep F ρ) :
    TrFam F (fun _ => Unit) (fun _ _ g => (ρ g).val) (fun g => (ρ g).val) := by
  refine ⟨fun _ _ => tr_int hL hr, tr_int hL hr, fun m k g Q hg hc hQ => ?_⟩
  rw [hQ ()]
  simp only [norm_zero]
  positivity

theorem trFam_of_bound {p d : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {J : ℕ → Type}
    {rs : ∀ m, J m → DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)}
    {Λ : Type} (a : Λ → AutomorphyLiftingStatement.Ol p) (b : ∀ m, J m → Λ → AutomorphyLiftingStatement.Ol p) (t : ∀ m, J m → CharactersWithLocalConditions.G → AutomorphyLiftingStatement.Ol p)
    (T : CharactersWithLocalConditions.Gal F → AutomorphyLiftingStatement.Ol p) (ht : ∀ m j, ∀ g ∈ DworkFamily.St.Gal F, (rs m j g).trace = (t m j g : AutomorphyLiftingStatement.Ql p))
    (hT : ∀ g (hg : g ∈ DworkFamily.St.Gal F), (r g).trace = (T ⟨g, hg⟩ : AutomorphyLiftingStatement.Ql p))
    (hb : ∀ m, ∃ ε > 0, ∀ Q : MvPolynomial (Λ ⊕ CharactersWithLocalConditions.Gal F) (AutomorphyLiftingStatement.Ol p),
      (∀ j, ‖((MvPolynomial.eval (Sum.elim (b m j) fun g : CharactersWithLocalConditions.Gal F => t m j g) Q : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)‖ < ε) →
        ‖((MvPolynomial.eval (Sum.elim a T) Q : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)‖ ≤ ‖(p : AutomorphyLiftingStatement.Ql p)‖ ^ m) :
    TrFam F J rs r := by
  refine ⟨fun m j g hg => by rw [ht m j g hg]; exact norm_coe_integers_le_one₄ _, fun g hg => by rw [hT g hg]; exact norm_coe_integers_le_one₄ _,
    fun m k g Q hg hc hQ => ?_⟩
  obtain ⟨Q0, rfl⟩ := lift_poly Q hc
  obtain ⟨ε, e0, he⟩ := hb m
  let f : Fin k → Λ ⊕ CharactersWithLocalConditions.Gal F := fun i => Sum.inr ⟨g i, hg i⟩
  have h := he (MvPolynomial.rename f Q0) fun j => by
    have e := hQ j
    rw [show (fun a => (rs m j (g a)).trace) = fun a => ((t m j (g a) : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) from
      funext fun a => ht m j (g a) (hg a), eval_lift] at e
    rw [MvPolynomial.eval_rename]
    show ‖((MvPolynomial.eval (fun a => t m j (g a)) Q0 : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)‖ < ε
    exact (congrArg norm e).trans_lt (by simpa using e0)
  rw [MvPolynomial.eval_rename, norm_p_eq] at h
  have e3 : (fun a => (r (g a)).trace) = fun a => ((T ⟨g a, hg a⟩ : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) :=
    funext fun a => hT (g a) (hg a)
  rw [e3, eval_lift]
  exact h

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

theorem eval_twist {p k : ℕ} [Fact p.Prime] (Q0 : MvPolynomial (Fin k) (AutomorphyLiftingStatement.Ol p)) (u : Fin k → AutomorphyLiftingStatement.Ol p)
    (x : Fin k → AutomorphyLiftingStatement.Ql p) :
    MvPolynomial.eval x (MvPolynomial.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p))
      (MvPolynomial.bind₁ (fun a => MvPolynomial.C (u a) * MvPolynomial.X a) Q0)) =
    MvPolynomial.eval (fun a => (u a : AutomorphyLiftingStatement.Ql p) * x a) (MvPolynomial.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) Q0) := by
  rw [MvPolynomial.map_bind₁]
  change MvPolynomial.eval₂Hom (RingHom.id _) x _ = MvPolynomial.eval₂Hom (RingHom.id _) _ _
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext a
  simp

theorem trFam_twist {p d : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {J : ℕ → Type}
    {rs : ∀ m, J m → DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)}
    (θ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p) (hθ : ∀ g ∈ DworkFamily.St.Gal F, ‖θ g‖ ≤ 1) (h : TrFam F J rs r) :
    TrFam F J (fun m i g => θ g • rs m i g) (fun g => θ g • r g) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun m i g hg => ?_, fun g hg => ?_, fun m k g Q hg hc hQ => ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, norm_mul]
    exact mul_le_one₀ (hθ g hg) (norm_nonneg _) (h1 m i g hg)
  · rw [Matrix.trace_smul, smul_eq_mul, norm_mul]
    exact mul_le_one₀ (hθ g hg) (norm_nonneg _) (h2 g hg)
  obtain ⟨Q0, rfl⟩ := lift_poly Q hc
  let u : Fin k → AutomorphyLiftingStatement.Ol p := fun a => ⟨θ (g a), (mem_integers_iff_norm_le_one₁₂ _).2 (hθ (g a) (hg a))⟩
  let Q1 := MvPolynomial.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p))
    (MvPolynomial.bind₁ (fun a => MvPolynomial.C (u a) * MvPolynomial.X a) Q0)
  have hc1 : ∀ e, ‖Q1.coeff e‖ ≤ 1 := fun e => by
    simp only [Q1, MvPolynomial.coeff_map]
    exact norm_coe_integers_le_one₄ _
  have key : ∀ y : Fin k → AutomorphyLiftingStatement.Ql p, MvPolynomial.eval y Q1 =
      MvPolynomial.eval (fun a => θ (g a) * y a) (MvPolynomial.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) Q0) :=
    fun y => eval_twist Q0 u y
  have := h3 m k g Q1 hg hc1 fun i => by
    rw [key]
    have e := hQ i
    simp only [Matrix.trace_smul, smul_eq_mul] at e
    exact e
  rw [key] at this
  simpa only [Matrix.trace_smul, smul_eq_mul] using this

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation
variable {p d : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld}

theorem mulR_twist {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} (θ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p) (h1 : θ 1 = 1)
    (hm : ∀ a ∈ DworkFamily.St.Gal F, ∀ b ∈ DworkFamily.St.Gal F, θ (a * b) = θ a * θ b) (hr : IsMultiplicativeOnGalois F r) :
    IsMultiplicativeOnGalois F (fun g => θ g • r g) := by
  refine ⟨by simp [h1, hr.1], fun a ha b hb => ?_⟩
  simp only [hm a ha b hb, hr.2 a ha b hb, smul_mul_smul_comm]

theorem irreducible_matrixRep_twist {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} (θ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p)
    (h0 : ∀ g ∈ DworkFamily.St.Gal F, θ g ≠ 0) (hr : IsIrreducibleOnGalois F r) : IsIrreducibleOnGalois F (fun g => θ g • r g) := by
  intro V hV
  refine hr V fun g hg v hv => ?_
  have := V.smul_mem (θ g)⁻¹ (hV g hg v hv)
  rwa [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (h0 g hg), one_smul] at this

theorem pairing_matrixRep_twist {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} {c : DworkFamily.St.AbsGaloisRat} {χ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p}
    {X : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} (θ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p) (hX : IsPairingWithMultiplier F r c χ X) :
    IsPairingWithMultiplier F (fun g => θ g • r g) c (fun g => θ g * θ (c * g * c) * χ g) X := by
  intro g hg
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hX g hg, smul_smul]
  ring_nf

theorem smul_directSum_char (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) (ψ θ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p) :
    (fun g => θ g • directSumCharacter r ψ g) = directSumCharacter (fun g => θ g • r g) (fun g => θ g * ψ g) := by
  funext g
  ext i j
  simp only [directSumCharacter, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = a
  generalize finSumFinEquiv.symm j = b
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem trace_directSum_char (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) (ψ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p) (g : DworkFamily.St.AbsGaloisRat) :
    (directSumCharacter r ψ g).trace = (r g).trace + ψ g := by
  simp only [directSumCharacter, Matrix.trace, Fin.sum_univ_castSucc, Matrix.diag_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  have e1 : ∀ i : Fin d, finSumFinEquiv.symm (Fin.castSucc i) = Sum.inl i := fun i =>
    finSumFinEquiv_symm_apply_castAdd i
  have e2 : finSumFinEquiv.symm (Fin.last d) = (Sum.inr 0 : Fin d ⊕ Fin 1) := finSumFinEquiv_symm_last
  simp [e1, e2]

theorem contOn_twist_sum {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} {ψ θ : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p}
    (hr : ContinuousOn r (DworkFamily.St.Gal F)) (hψ : ContinuousOn ψ (DworkFamily.St.Gal F)) (hθ : ContinuousOn θ (DworkFamily.St.Gal F))
    (h0 : ∀ g ∈ DworkFamily.St.Gal F, θ g ≠ 0) :
    ContinuousOn (fun g => ((θ g)⁻¹ • directSumCharacter r ψ g).trace) (DworkFamily.St.Gal F) := by
  simp only [Matrix.trace_smul, trace_directSum_char, smul_eq_mul]
  exact (hθ.inv₀ h0).mul ((Continuous.matrix_trace continuous_id).comp_continuousOn hr |>.add hψ)

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

def InnerG : Prop := St.GaloisRepresentationIrreducible → ∀ n : ℕ, ∃ k₀ M : ℕ, ForAllPrimes fun p _ => ∀ (L : DworkFamily.St.Fld) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (π : W0.C L)
  (ρ : DworkFamily.St.Rep p n), IsGoodCMField M p L → SymmetricPairingHypotheses p L ι π n ρ → Even n → IsAdmissibleForm k₀ L π → ∀ c, St.IsComplexConjugationElement c →
    ∃ ψ θ χ' : DworkFamily.St.AbsGaloisRat → AutomorphyLiftingStatement.Ql p, IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧
      (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧ θ 1 = 1 ∧
      (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, θ (a * b) = θ a * θ b) ∧ (∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1) ∧
      (∀ g ∈ DworkFamily.St.Gal L, θ g * θ (c * g * c) * χ' g = cyclotomicMultiplier p n g) ∧
      ∃ (K : ℕ → Type) (R : ∀ m', K m' → DworkFamily.St.AbsGaloisRat → Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p)),
        TrFam L K R (fun g => (θ g)⁻¹ • directSumCharacter (fun g => (ρ g).val) ψ g) ∧
        ∀ m' k, IsMultiplicativeOnGalois L (R m' k) ∧ IsIrreducibleOnGalois L (R m' k) ∧ ∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p), X.det ≠ 0 ∧
          IsPairingWithMultiplier L (R m' k) c χ' X

theorem trFam_congr {p d : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {J : ℕ → Type}
    {rs : ∀ m, J m → DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} {r r' : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)}
    (e : ∀ g ∈ DworkFamily.St.Gal F, r g = r' g) (h : TrFam F J rs r) : TrFam F J rs r' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun g hg => e g hg ▸ h2 g hg, fun m k g Q hg hc hQ => ?_⟩
  have := h3 m k g Q hg hc hQ
  rwa [show (fun a => (r (g a)).trace) = fun a => (r' (g a)).trace from funext fun a => by rw [e _ (hg a)]] at this

theorem congIn_of (hI : InnerG) : CongIn := by
  intro hirr n
  obtain ⟨k₀, M, h⟩ := hI hirr n
  refine ⟨k₀, M, fun p _ L ι π ρ hG hH he hE c hc => ?_⟩
  obtain ⟨ψ, θ, χ', hψ, hψc, h1, hm, hn, hχ, K, R, hf, hR⟩ := h p L ι π ρ hG hH he hE c hc
  have h0 : ∀ g ∈ DworkFamily.St.Gal L, θ g ≠ 0 := fun g hg e => by simpa [e] using hn g hg
  refine ⟨ψ, hψ, hψc, K, fun m' k g => θ g • R m' k g, ?_, fun m' k => ?_⟩
  · refine trFam_congr (fun g hg => ?_) (trFam_twist θ (fun g hg => (hn g hg).le) hf)
    simp only [smul_smul, mul_inv_cancel₀ (h0 g hg), one_smul]
  · obtain ⟨hM, hI', X, hX, hP⟩ := hR m' k
    refine ⟨mulR_twist θ h1 hm hM, irreducible_matrixRep_twist θ h0 hI', X, hX, fun g hg => ?_⟩
    exact (pairing_matrixRep_twist θ hP g hg).trans (congrArg (· • X) (hχ g hg))

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped Matrix Classical Topology
open Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

def LimP : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup CharactersWithLocalConditions.G) (Λ : Type) (a : Λ → AutomorphyLiftingStatement.Ol l) (J : ℕ → Type)
  [∀ m, Fintype (J m)] (t : ∀ m, J m → CharactersWithLocalConditions.G → AutomorphyLiftingStatement.Ol l) (b : ∀ m, J m → Λ → AutomorphyLiftingStatement.Ol l) (D : Set CharactersWithLocalConditions.G)
  (P : CharactersWithLocalConditions.G → MvPolynomial Λ (AutomorphyLiftingStatement.Ol l)), D ⊆ H → (H : Set CharactersWithLocalConditions.G) ⊆ closure D →
  (∀ m j, ContinuousOn (fun g => (t m j g : AutomorphyLiftingStatement.Ql l)) H) →
  (∀ m Q, (∀ j, MvPolynomial.eval (b m j) Q = 0) → ((l : AutomorphyLiftingStatement.Ol l) ^ m) ∣ MvPolynomial.eval a Q) →
  (∀ d ∈ D, ∀ m j, t m j d = MvPolynomial.eval (b m j) (P d)) → ∀ (E' : IntermediateField ℚ_[l] (AutomorphyLiftingStatement.Ql l))
  [FiniteDimensional ℚ_[l] E'], (∀ d ∈ D, ((MvPolynomial.eval a (P d) : AutomorphyLiftingStatement.Ol l) : AutomorphyLiftingStatement.Ql l) ∈ E') →
  ∃ T : H → AutomorphyLiftingStatement.Ol l, ∀ m, ∃ ε > 0, ∀ Q : MvPolynomial (Λ ⊕ H) (AutomorphyLiftingStatement.Ol l),
    (∀ j, ‖((MvPolynomial.eval (Sum.elim (b m j) fun g : H => t m j g) Q : AutomorphyLiftingStatement.Ol l) : AutomorphyLiftingStatement.Ql l)‖ < ε) →
      ‖((MvPolynomial.eval (Sum.elim a T) Q : AutomorphyLiftingStatement.Ol l) : AutomorphyLiftingStatement.Ql l)‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ m

theorem norm_p_lt {p : ℕ} [Fact p.Prime] : ‖(p : AutomorphyLiftingStatement.Ql p)‖ < 1 := by
  rw [norm_p_eq]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem eq_of_small {p : ℕ} [Fact p.Prime] {x : AutomorphyLiftingStatement.Ql p} (h : ∀ m : ℕ, ‖x‖ ≤ ‖(p : AutomorphyLiftingStatement.Ql p)‖ ^ m) : x = 0 :=
  norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt) h)

theorem lim_props {p : ℕ} [Fact p.Prime] {H : Subgroup CharactersWithLocalConditions.G} {Λ : Type} {a : Λ → AutomorphyLiftingStatement.Ol p} {J : ℕ → Type}
    [∀ m, Fintype (J m)] {t : ∀ m, J m → CharactersWithLocalConditions.G → AutomorphyLiftingStatement.Ol p} {b : ∀ m, J m → Λ → AutomorphyLiftingStatement.Ol p} {D : Set CharactersWithLocalConditions.G}
    {P : CharactersWithLocalConditions.G → MvPolynomial Λ (AutomorphyLiftingStatement.Ol p)} (hD : D ⊆ H) (ht : ∀ m j, ContinuousOn (fun g => (t m j g : AutomorphyLiftingStatement.Ql p)) H)
    (hP : ∀ d ∈ D, ∀ m j, t m j d = MvPolynomial.eval (b m j) (P d)) (T : H → AutomorphyLiftingStatement.Ol p)
    (hT : ∀ m, ∃ ε > 0, ∀ Q : MvPolynomial (Λ ⊕ H) (AutomorphyLiftingStatement.Ol p),
      (∀ j, ‖((MvPolynomial.eval (Sum.elim (b m j) fun g : H => t m j g) Q : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)‖ < ε) →
        ‖((MvPolynomial.eval (Sum.elim a T) Q : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)‖ ≤ ‖(p : AutomorphyLiftingStatement.Ql p)‖ ^ m) :
    (∀ d (hd : d ∈ D), T ⟨d, hD hd⟩ = MvPolynomial.eval a (P d)) ∧ Continuous fun g => (T g : AutomorphyLiftingStatement.Ql p) := by
  constructor
  · intro d hd
    have key : ∀ m, ‖((T ⟨d, hD hd⟩ : AutomorphyLiftingStatement.Ql p) - (MvPolynomial.eval a (P d) : AutomorphyLiftingStatement.Ql p))‖ ≤ ‖(p : AutomorphyLiftingStatement.Ql p)‖ ^ m := by
      intro m
      obtain ⟨ε, e0, he⟩ := hT m
      have := he (MvPolynomial.X (Sum.inr ⟨d, hD hd⟩) - MvPolynomial.rename Sum.inl (P d)) fun j => by
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename, Sum.elim_inr, Function.comp_def,
          Sum.elim_inl]
        rw [← hP d hd m j, sub_self]
        simpa using e0
      simpa [MvPolynomial.eval_rename, Function.comp_def] using this
    exact Subtype.val_injective (sub_eq_zero.1 (eq_of_small key))
  · refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε' e' => ?_
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one e' (norm_p_lt (p := p))
    obtain ⟨δ, d0, hδ⟩ := hT m
    have hc : ∀ j, Continuous fun x : H => (t m j x : AutomorphyLiftingStatement.Ql p) := fun j =>
      (ht m j).domRestrict
    filter_upwards [eventually_all.2 fun j => Metric.tendsto_nhds.1 ((hc j).tendsto g) δ d0] with x hx
    have := hδ (MvPolynomial.X (Sum.inr x) - MvPolynomial.X (Sum.inr g)) fun j => by
      simpa [dist_eq_norm] using hx j
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (by simpa using this) hm

theorem trFam_of_limit (hLim : LimP) {p d : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} {Λ : Type} {a : Λ → AutomorphyLiftingStatement.Ol p}
    {J : ℕ → Type} [∀ m, Fintype (J m)] {rs : ∀ m, J m → DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)}
    {r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)} (t : ∀ m, J m → CharactersWithLocalConditions.G → AutomorphyLiftingStatement.Ol p) (b : ∀ m, J m → Λ → AutomorphyLiftingStatement.Ol p)
    (D : Set CharactersWithLocalConditions.G) (P : CharactersWithLocalConditions.G → MvPolynomial Λ (AutomorphyLiftingStatement.Ol p)) (hD : D ⊆ CharactersWithLocalConditions.Gal F)
    (hcl : (CharactersWithLocalConditions.Gal F : Set CharactersWithLocalConditions.G) ⊆ closure D) (ht : ∀ m j, ∀ g ∈ DworkFamily.St.Gal F, (rs m j g).trace = (t m j g : AutomorphyLiftingStatement.Ql p))
    (htc : ∀ m j, ContinuousOn (fun g => (t m j g : AutomorphyLiftingStatement.Ql p)) (CharactersWithLocalConditions.Gal F))
    (hdiv : ∀ m Q, (∀ j, MvPolynomial.eval (b m j) Q = 0) → ((p : AutomorphyLiftingStatement.Ol p) ^ m) ∣ MvPolynomial.eval a Q)
    (hP : ∀ d ∈ D, ∀ m j, t m j d = MvPolynomial.eval (b m j) (P d)) (E' : IntermediateField ℚ_[p] (AutomorphyLiftingStatement.Ql p))
    [FiniteDimensional ℚ_[p] E'] (hE : ∀ d ∈ D, ((MvPolynomial.eval a (P d) : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) ∈ E')
    (hr : ContinuousOn (fun g => (r g).trace) (CharactersWithLocalConditions.Gal F))
    (hrD : ∀ g ∈ D, (r g).trace = ((MvPolynomial.eval a (P g) : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p)) : TrFam F J rs r := by
  obtain ⟨T, hT⟩ := hLim p (CharactersWithLocalConditions.Gal F) Λ a J t b D P hD hcl htc hdiv hP E' hE
  obtain ⟨h1, h2⟩ := lim_props hD htc hP T hT
  have img : Subtype.val '' {x : CharactersWithLocalConditions.Gal F | (x : CharactersWithLocalConditions.G) ∈ D} = D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, hD hy⟩, hy, rfl⟩
  have dn : Dense {x : CharactersWithLocalConditions.Gal F | (x : CharactersWithLocalConditions.G) ∈ D} := Subtype.dense_iff.2 (by convert hcl using 2)
  have eq := Continuous.ext_on dn hr.domRestrict h2 fun x hx => by
    simp only [Set.domRestrict_apply]
    rw [hrD _ hx]
    exact congrArg Subtype.val (h1 _ hx).symm
  exact trFam_of_bound a b t T ht (fun g hg => congrFun eq ⟨g, hg⟩) hT

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped Matrix Classical Polynomial
open Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace

theorem trace_of_charpoly {p n : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {M : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ql p)}
    (s : Multiset ℂ) (h : M.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom) :
    M.trace = ι.symm s.sum := by
  have e : ((s.map fun z => X - C z).prod).map ι.symm.toRingHom =
      ((s.map ι.symm).map fun z => X - C z).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, h, e, Polynomial.multiset_prod_X_sub_C_nextCoeff, neg_neg]
  rw [← RingEquiv.coe_toRingHom, map_multiset_sum]

theorem trace_inv_frobenius_of_matches {p n : ℕ} [Fact p.Prime] {k : DworkFamily.St.Fld} (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {A : W0.I k} {w : ℤ}
    {ρ : DworkFamily.St.Rep p n} (h : World.FrobeniusSatakeMatch (W := W0) ι A w ρ) :
    AEv fun P => ∀ f, IsFrob k P f → (ρ f⁻¹).val.trace =
      ι.symm (((World.satI (W := W0) A P).map fun z => (Real.sqrt (DworkFamily.St.qN k P) : ℂ) ^ w * z).sum) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun P hP hO f hf => trace_of_charpoly ι _ ?_⟩
  rw [hB P hP hO f hf, Multiset.map_map]
  rfl

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical Polynomial
open Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

theorem trace_eq_sum_of_charpoly_eq {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Matrix (Fin n) (Fin n) (Ql p)) (s : Multiset ℂ)
    (h : M.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom) : M.trace = ι.symm s.sum := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, h, nextCoeff_map_eq, multiset_prod_X_sub_C_nextCoeff]
  simp

theorem tr_frob {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L : Fld} {π : W0.C L} {ρ : DworkFamily.St.Rep p n}
    (h : World.FrobeniusSatakeMatch (W := W0) ι {π} ((n : ℤ) - 1) ρ) :
    AEv fun P => ∀ f, DworkFamily.St.IsFrob L P f → (ρ f⁻¹).val.trace = FrT ι π n P 1 := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun P hP hoff f hf => ?_⟩
  have e' : (ρ f⁻¹).val.charpoly = ((((World.satI (W := W0) {π} P).map fun z =>
      (Real.sqrt (DworkFamily.St.qN L P) : ℂ) ^ ((n : ℤ) - 1) * z).map fun z => X - C z).prod).map ι.symm.toRingHom := by
    rw [Multiset.map_map]; exact hB P hP hoff f hf
  rw [trace_eq_sum_of_charpoly_eq ι _ _ e', FrT]
  simp

theorem frob_in (B : Basic) (p : ℕ) [Fact p.Prime] {L : Fld} (hL : IsFiniteOverRat L) {U : Set DworkFamily.St.AbsGaloisRat} (hU : IsClopen U)
    (hUL : U ⊆ DworkFamily.St.Gal L) {g : DworkFamily.St.AbsGaloisRat} (hgU : g ∈ U) (B' : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ DworkFamily.St.Off B' P ∧ ∃ f, DworkFamily.St.IsFrob L P f ∧ f⁻¹ ∈ U := by
  by_contra h
  push Not at h
  have hc : Continuous (U.indicator fun _ => (1 : Ql p)) := hU.continuous_indicator continuous_const
  have := B.dense p L (U.indicator fun _ => (1 : Ql p)) (fun _ => 0) hL hc.continuousOn continuousOn_const
    ⟨B', fun P hP hoff f hf => by simp [Set.indicator_of_notMem (h P hP hoff f hf)]⟩ g (hUL hgU)
  simp [Set.indicator_of_mem hgU] at this

theorem lip {p : ℕ} [Fact p.Prime] {k : ℕ} (Q : MvPolynomial (Fin k) (Ql p)) (hQ : ∀ e, ‖Q.coeff e‖ ≤ 1)
    (x y : Fin k → Ql p) (hx : ∀ t, ‖x t‖ ≤ 1) (hy : ∀ t, ‖y t‖ ≤ 1) (δ : ℝ) (hδ : ∀ t, ‖x t - y t‖ ≤ δ) (hδ0 : 0 ≤ δ) :
    ‖MvPolynomial.eval x Q - MvPolynomial.eval y Q‖ ≤ δ := by
  obtain ⟨Q0, rfl⟩ := LatticeLimitTrace.lift_poly Q hQ
  clear hQ
  suffices H : ‖MvPolynomial.eval x (MvPolynomial.map (algebraMap (Ol p) (Ql p)) Q0) -
      MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) Q0)‖ ≤ δ ∧
      ‖MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) Q0)‖ ≤ 1 from H.1
  induction Q0 using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C, MvPolynomial.eval_C, sub_self, norm_zero]
    exact ⟨hδ0, LatticeLimitTrace.norm_coe_integers_le_one₄ a⟩
  | add q r hq hr =>
    simp only [map_add, MvPolynomial.eval_add]
    refine ⟨?_, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq.2 hr.2)⟩
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq.1 hr.1)
  | mul_X q t hq =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    refine ⟨?_, ?_⟩
    · have e : MvPolynomial.eval x (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q) * x t -
          MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q) * y t =
          (MvPolynomial.eval x (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q) -
            MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q)) * x t +
          MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q) * (x t - y t) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; nlinarith [hq.1, hx t, norm_nonneg (x t), norm_nonneg (MvPolynomial.eval x (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q) -
            MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q))]
      · rw [norm_mul]; nlinarith [hq.2, hδ t, norm_nonneg (x t - y t), norm_nonneg (MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q))]
    · rw [norm_mul]; nlinarith [hq.2, hy t, norm_nonneg (y t), norm_nonneg (MvPolynomial.eval y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) q))]

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def SplitDense : Prop := ForAllPrimes fun p _ => ∀ (L : Fld), IsCMNumberField₂ L → ∀ U : Set DworkFamily.St.AbsGaloisRat, IsClopen U → U ⊆ DworkFamily.St.Gal L →
  ∀ g ∈ U, ∀ B' : Finset ℕ, ∃ P : Ideal Zb, P.IsMaximal ∧ DworkFamily.St.Off B' P ∧
    (∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L P) ∧ ∃ f, DworkFamily.St.IsFrob L P f ∧ f⁻¹ ∈ U

theorem nbhd (B : Basic) {p : ℕ} [Fact p.Prime] {L : Fld} (hL : IsFiniteOverRat L) {I : Type} [Finite I] (u : I → DworkFamily.St.AbsGaloisRat → Ql p)
    (hu : ∀ i, ContinuousOn (u i) (DworkFamily.St.Gal L)) {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set DworkFamily.St.AbsGaloisRat, IsClopen U ∧ U ⊆ DworkFamily.St.Gal L ∧ g ∈ U ∧ ∀ x ∈ U, ∀ i, ‖u i x - u i g‖ < δ := by
  have oL : IsOpen (DworkFamily.St.Gal L : Set DworkFamily.St.AbsGaloisRat) := (B.gal.2.1 L hL).1
  have hS : ∀ i, {x | ‖u i x - u i g‖ < δ} ∈ nhds g := fun i => by
    have := ((hu i).continuousAt (oL.mem_nhds hg)).preimage_mem_nhds (Metric.ball_mem_nhds (u i g) hδ)
    simpa [Metric.ball, dist_eq_norm] using this
  have hW : (DworkFamily.St.Gal L : Set DworkFamily.St.AbsGaloisRat) ∩ ⋂ i, {x | ‖u i x - u i g‖ < δ} ∈ nhds g :=
    Filter.inter_mem (oL.mem_nhds hg) (Filter.iInter_mem.2 hS)
  obtain ⟨V, hVW, hVo, hgV⟩ := mem_nhds_iff.1 hW
  have h1 : (1 : DworkFamily.St.AbsGaloisRat) ∈ (fun x => g * x) ⁻¹' V := by simpa using hgV
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hVo.preimage (continuous_const_mul g)) h1
  have hHc : IsClopen (H.toOpenSubgroup : Set DworkFamily.St.AbsGaloisRat) := H.toOpenSubgroup.isClopen
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (H.toOpenSubgroup : Set DworkFamily.St.AbsGaloisRat), hHc.preimage (continuous_const_mul g⁻¹), ?_, ?_, ?_⟩
  · intro x hx
    have : g * (g⁻¹ * x) ∈ V := hH hx
    simp only [mul_inv_cancel_left] at this
    exact (hVW this).1
  · simp only [Set.mem_preimage, inv_mul_cancel]
    exact H.toOpenSubgroup.one_mem
  · intro x hx i
    have : g * (g⁻¹ * x) ∈ V := hH hx
    simp only [mul_inv_cancel_left] at this
    exact Set.mem_iInter.1 (hVW this).2 i

theorem oLs_of (B : Basic) (hLat : LatticeLimitTrace.ExistsStableLattice₂) (hSD : SplitDense) : OLs := by
  intro p _ L ι n π ρ B0 J πs ρs hL hJ hrep hunr hmt hmem hcong
  have hfd : IsFiniteOverRat L := by obtain ⟨_, _⟩ := hL; infer_instance
  refine ⟨fun m i g hg => LatticeLimitTrace.tr_int hLat (hmem m i).1 g hg, fun g hg => LatticeLimitTrace.tr_int hLat hrep g hg, ?_⟩
  intro m k g Q hg hc hQ
  have : Fintype (J m) := Fintype.ofFinite _
  obtain ⟨ε, hε, hcg⟩ := hcong m
  have hp0 : (0 : ℝ) < ((p : ℝ)⁻¹) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  set δ := min (ε / 2) (((p : ℝ)⁻¹) ^ m) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) hp0
  let u : Option (J m) → DworkFamily.St.AbsGaloisRat → Ql p := fun o x => match o with
    | none => (ρ x).val.trace
    | some i => (ρs m i x).val.trace
  have hu : ∀ o, ContinuousOn (u o) (DworkFamily.St.Gal L) := by
    intro o
    cases o with
    | none => exact (continuous_id.matrix_trace).comp_continuousOn hrep.2
    | some i => exact (continuous_id.matrix_trace).comp_continuousOn (hmem m i).1.2
  choose U hUc hUL hgU hUd using fun t => nbhd B hfd u hu (hg t) hδ
  obtain ⟨Bρ, hBρ⟩ := tr_frob hmt
  choose Bi hBi using fun i : J m => tr_frob (hmem m i).2.2
  set B' : Finset ℕ := B0 ∪ Bρ ∪ Finset.univ.biUnion Bi
  choose P hPm hPoff hPspl f hf hfU using fun t => hSD p L hL (U t) (hUc t) (hUL t) (g t) (hgU t) B'
  have off0 : ∀ t, DworkFamily.St.Off B0 (P t) := fun t l hl hp => hPoff t l (by simp [B', hl]) hp
  have offρ : ∀ t, DworkFamily.St.Off Bρ (P t) := fun t l hl hp => hPoff t l (by simp [B', hl]) hp
  have offi : ∀ i t, DworkFamily.St.Off (Bi i) (P t) := fun i t l hl hp =>
    hPoff t l (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hl⟩)) hp
  have hfL : ∀ t, (f t)⁻¹ ∈ DworkFamily.St.Gal L := fun t => hUL t (hfU t)
  have hmemQ : ∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs m i) n (P t) 1) Q‖ < ε := by
    intro i
    have e1 : (fun t => FrT ι (πs m i) n (P t) 1) = fun t => (ρs m i (f t)⁻¹).val.trace :=
      funext fun t => (hBi i (P t) (hPm t) (offi i t) (f t) (hf t)).symm
    rw [e1]
    have e0 : MvPolynomial.eval (fun a => (ρs m i (g a)).val.trace) Q = 0 := hQ i
    have hl := lip Q hc (fun t => (ρs m i (f t)⁻¹).val.trace) (fun a => (ρs m i (g a)).val.trace)
      (fun t => LatticeLimitTrace.tr_int hLat (hmem m i).1 _ (hfL t)) (fun t => LatticeLimitTrace.tr_int hLat (hmem m i).1 _ (hg t)) δ
      (fun t => (hUd t _ (hfU t) (some i)).le) hδ.le
    rw [e0, sub_zero] at hl
    calc _ ≤ δ := hl
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith
  have hπ := hcg k P (fun _ => 1) Q (fun t => ⟨hPm t, off0 t, hPspl t⟩) hc hmemQ
  have e2 : (fun t => FrT ι π n (P t) 1) = fun t => (ρ (f t)⁻¹).val.trace :=
    funext fun t => (hBρ (P t) (hPm t) (offρ t) (f t) (hf t)).symm
  rw [e2] at hπ
  have hl := lip Q hc (fun a => (ρ (g a)).val.trace) (fun t => (ρ (f t)⁻¹).val.trace)
    (fun t => LatticeLimitTrace.tr_int hLat hrep _ (hg t)) (fun t => LatticeLimitTrace.tr_int hLat hrep _ (hfL t)) δ
    (fun t => by rw [norm_sub_rev]; exact (hUd t _ (hfU t) none).le) hδ.le
  show ‖MvPolynomial.eval (fun a => (ρ (g a)).val.trace) Q‖ ≤ _
  have e3 : MvPolynomial.eval (fun a => (ρ (g a)).val.trace) Q =
      (MvPolynomial.eval (fun a => (ρ (g a)).val.trace) Q - MvPolynomial.eval (fun t => (ρ (f t)⁻¹).val.trace) Q) +
        MvPolynomial.eval (fun t => (ρ (f t)⁻¹).val.trace) Q := by ring
  rw [e3]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hl.trans (min_le_right _ _)) hπ)

end RegularReciprocity.SignApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

def ILs : Prop := ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (d : ℕ) (r : DworkFamily.St.AbsGaloisRat → Matrix (Fin d) (Fin d) (Ql p))
  (tgt : Ideal Zb → Ql p) (B : Finset ℕ) (J : ℕ → Type) (πs : ∀ m, J m → W0.C L) (ρs : ∀ m, J m → DworkFamily.St.Rep p d),
  IsCMNumberField₂ L → (∀ m, Finite (J m)) → ContinuousOn (fun g => (r g).trace) (DworkFamily.St.Gal L) →
  (∀ g ∈ DworkFamily.St.Gal L, ‖(r g).trace‖ ≤ 1) →
  (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f → (r f⁻¹).trace = tgt P) →
  (∀ m i, DworkFamily.St.IsRep L (ρs m i) ∧ World.FrobeniusSatakeMatch (W := W0) ι {πs m i} ((d : ℤ) - 1) (ρs m i)) →
  (∀ m, ∃ ε > (0 : ℝ), ∀ (k : ℕ) (P : Fin k → Ideal Zb) (Q : MvPolynomial (Fin k) (Ql p)),
      (∀ t, (P t).IsMaximal ∧ DworkFamily.St.Off B (P t) ∧ ∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L (P t)) →
      (∀ e, ‖Q.coeff e‖ ≤ 1) →
      (∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs m i) d (P t) 1) Q‖ < ε) →
      ‖MvPolynomial.eval (fun t => tgt (P t)) Q‖ ≤ ((p : ℝ)⁻¹) ^ m) →
  TrFam L J (fun m i g => (ρs m i g).val) r

theorem iLs_of (B : Basic) (hLat : ExistsStableLattice₂) (hSD : SplitDense) : ILs := by
  intro p _ L ι d r tgt B0 J πs ρs hL hJ hrc hri htg hmem hcong
  have hfd : IsFiniteOverRat L := by obtain ⟨_, _⟩ := hL; infer_instance
  refine ⟨fun m i g hg => tr_int hLat (hmem m i).1 g hg, hri, ?_⟩
  intro m k g Q hg hc hQ
  have : Fintype (J m) := Fintype.ofFinite _
  obtain ⟨ε, hε, hcg⟩ := hcong m
  have hp0 : (0 : ℝ) < ((p : ℝ)⁻¹) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  set δ := min (ε / 2) (((p : ℝ)⁻¹) ^ m) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) hp0
  let u : Option (J m) → DworkFamily.St.AbsGaloisRat → Ql p := fun o x => match o with
    | none => (r x).trace
    | some i => (ρs m i x).val.trace
  have hu : ∀ o, ContinuousOn (u o) (DworkFamily.St.Gal L) := by
    intro o
    cases o with
    | none => exact hrc
    | some i => exact (continuous_id.matrix_trace).comp_continuousOn (hmem m i).1.2
  choose U hUc hUL hgU hUd using fun t => nbhd B hfd u hu (hg t) hδ
  choose Bi hBi using fun i : J m => tr_frob (hmem m i).2
  set B' : Finset ℕ := B0 ∪ Finset.univ.biUnion Bi
  choose P hPm hPoff hPspl f hf hfU using fun t => hSD p L hL (U t) (hUc t) (hUL t) (g t) (hgU t) B'
  have off0 : ∀ t, DworkFamily.St.Off B0 (P t) := fun t l hl hp => hPoff t l (by simp [B', hl]) hp
  have offi : ∀ i t, DworkFamily.St.Off (Bi i) (P t) := fun i t l hl hp =>
    hPoff t l (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hl⟩)) hp
  have hfL : ∀ t, (f t)⁻¹ ∈ DworkFamily.St.Gal L := fun t => hUL t (hfU t)
  have hmemQ : ∀ i, ‖MvPolynomial.eval (fun t => FrT ι (πs m i) d (P t) 1) Q‖ < ε := by
    intro i
    have e1 : (fun t => FrT ι (πs m i) d (P t) 1) = fun t => (ρs m i (f t)⁻¹).val.trace :=
      funext fun t => (hBi i (P t) (hPm t) (offi i t) (f t) (hf t)).symm
    rw [e1]
    have e0 : MvPolynomial.eval (fun a => (ρs m i (g a)).val.trace) Q = 0 := hQ i
    have hl := lip Q hc (fun t => (ρs m i (f t)⁻¹).val.trace) (fun a => (ρs m i (g a)).val.trace)
      (fun t => tr_int hLat (hmem m i).1 _ (hfL t)) (fun t => tr_int hLat (hmem m i).1 _ (hg t)) δ
      (fun t => (hUd t _ (hfU t) (some i)).le) hδ.le
    rw [e0, sub_zero] at hl
    calc _ ≤ δ := hl
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith
  have hπ := hcg k P Q (fun t => ⟨hPm t, off0 t, hPspl t⟩) hc hmemQ
  have e2 : (fun t => tgt (P t)) = fun t => (r (f t)⁻¹).trace :=
    funext fun t => (htg (P t) (hPm t) (off0 t) (f t) (hf t)).symm
  rw [e2] at hπ
  have hl := lip Q hc (fun a => (r (g a)).trace) (fun t => (r (f t)⁻¹).trace)
    (fun t => hri _ (hg t)) (fun t => hri _ (hfL t)) δ
    (fun t => by rw [norm_sub_rev]; exact (hUd t _ (hfU t) none).le) hδ.le
  show ‖MvPolynomial.eval (fun a => (r (g a)).trace) Q‖ ≤ _
  have e3 : MvPolynomial.eval (fun a => (r (g a)).trace) Q =
      (MvPolynomial.eval (fun a => (r (g a)).trace) Q - MvPolynomial.eval (fun t => (r (f t)⁻¹).trace) Q) +
        MvPolynomial.eval (fun t => (r (f t)⁻¹).trace) Q := by ring
  rw [e3]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hl.trans (min_le_right _ _)) hπ)

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

def TwistedSumFrobeniusTrace {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} (π : W0.C L) (n : ℕ) (vψ vθ : Ideal Zb → Ql p) (P : Ideal Zb)
    (N : ℕ) : Ql p :=
  (vθ P)⁻¹ ^ N * (FrT ι π n P N + vψ P ^ N)

def IAs : Prop := ∀ n : ℕ, ∃ k₀ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  Even n → IsAdmissibleForm k₀ L π → ∀ c, St.IsComplexConjugationElement c → ∃ (ψ θ : DworkFamily.St.AbsGaloisRat → Ql p) (vψ vθ : Ideal Zb → Ql p) (B : Finset ℕ),
    IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧ (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
    θ 1 = 1 ∧ (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, θ (a * b) = θ a * θ b) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1 ∧ ‖ψ g‖ = 1) ∧
    (∀ g ∈ DworkFamily.St.Gal L, θ g * θ (c * g * c) * (DworkFamily.St.eps p g)⁻¹ ^ n = cyclotomicMultiplier p n g) ∧
    ContinuousOn ψ (DworkFamily.St.Gal L) ∧ ContinuousOn θ (DworkFamily.St.Gal L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f → ψ f⁻¹ = vψ P ∧ θ f⁻¹ = vθ P) ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L), (∀ i, AutomorphicPairingHypotheses L (πs i) (n + 1)) ∧
      ∃ ε > (0 : ℝ), ∀ (k : ℕ) (P : Fin k → Ideal Zb) (N : Fin k → ℕ) (Q : MvPolynomial (Fin k) (Ql p)),
        (∀ s, (P s).IsMaximal ∧ DworkFamily.St.Off B (P s) ∧
          ∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L (P s)) →
        (∀ e, ‖Q.coeff e‖ ≤ 1) →
        (∀ i, ‖MvPolynomial.eval (fun s => FrT ι (πs i) (n + 1) (P s) (N s)) Q‖ < ε) →
        ‖MvPolynomial.eval (fun s => TwistedSumFrobeniusTrace ι π n vψ vθ (P s) (N s)) Q‖ ≤ ((p : ℝ)⁻¹) ^ m

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation

theorem tr_box {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L : Fld} {π : W0.C L} {ρ : DworkFamily.St.Rep p n}
    {ψ θ : DworkFamily.St.AbsGaloisRat → Ql p} {vψ vθ : Ideal Zb → Ql p} {P : Ideal Zb} {f : DworkFamily.St.AbsGaloisRat}
    (hρ : (ρ f⁻¹).val.trace = FrT ι π n P 1) (hψ : ψ f⁻¹ = vψ P) (hθ : θ f⁻¹ = vθ P) :
    ((θ f⁻¹)⁻¹ • directSumCharacter (fun g => (ρ g).val) ψ f⁻¹).trace = TwistedSumFrobeniusTrace ι π n vψ vθ P 1 := by
  rw [Matrix.trace_smul, trace_directSum_char, hρ, hψ, hθ, TwistedSumFrobeniusTrace, smul_eq_mul]
  simp

theorem tr_box_le (hLat : ExistsStableLattice₂) {p n : ℕ} [Fact p.Prime] {L : Fld} {ρ : DworkFamily.St.Rep p n} (hr : DworkFamily.St.IsRep L ρ)
    {ψ θ : DworkFamily.St.AbsGaloisRat → Ql p} (hn : ∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1 ∧ ‖ψ g‖ = 1) :
    ∀ g ∈ DworkFamily.St.Gal L, ‖((θ g)⁻¹ • directSumCharacter (fun g => (ρ g).val) ψ g).trace‖ ≤ 1 := by
  intro g hg
  rw [Matrix.trace_smul, trace_directSum_char, smul_eq_mul, norm_mul, norm_inv, (hn g hg).1, inv_one, one_mul]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (tr_int hLat hr g hg) (hn g hg).2.le)


theorem innerG_of (hA : IAs) (hG : AttachedIrreducibleRep) (hX : ExX) (hL : ILs) (hLat : ExistsStableLattice₂) : InnerG := by
  intro hirr n
  obtain ⟨k₀, M, h⟩ := hA n
  refine ⟨k₀, M, fun p _ L ι π ρ hGd hH he hE c hc => ?_⟩
  obtain ⟨hF, hrk, halg, hreg, polarization_condition, hrep, hunr, hI, hmt⟩ := hH
  obtain ⟨ψ, θ, vψ, vθ, B, hψ, hψc, h1, hm, hn, hχ, hψo, hθo, hfr, hfam⟩ :=
    h p L ι π hGd ⟨hF, hrk, halg, hreg, polarization_condition⟩ he hE c hc
  choose J hJ πs hπs ε hε hcong using hfam
  have hρ : ∀ m (i : J m), ∃ r : DworkFamily.St.Rep p (n + 1), DworkFamily.St.IsRep L r ∧ St.IsUnramifiedAlmostEverywhere L r ∧ St.Irr L r ∧
      World.FrobeniusSatakeMatch (W := W0) ι {πs m i} (((n + 1 : ℕ) : ℤ) - 1) r := fun m i => hG hirr p L ι (πs m i) (n + 1) (hπs m i)
  choose ρs hρs using hρ
  obtain ⟨Bρ, hBρ⟩ := tr_frob hmt
  have h0 : ∀ g ∈ DworkFamily.St.Gal L, θ g ≠ 0 := fun g hg e => by simpa [e] using (hn g hg).1
  refine ⟨ψ, θ, fun g => (DworkFamily.St.eps p g)⁻¹ ^ n, hψ, hψc, h1, hm, fun g hg => (hn g hg).1, hχ, J,
    fun m i g => (ρs m i g).val, ?_, fun m i => ?_⟩
  · refine hL p L ι (n + 1) _ (fun P => TwistedSumFrobeniusTrace ι π n vψ vθ P 1) (B ∪ Bρ) J πs ρs hF (fun m => hJ m)
      (contOn_twist_sum hrep.2 hψo hθo h0) (tr_box_le hLat hrep hn) ?_ (fun m i => ⟨(hρs m i).1, (hρs m i).2.2.2⟩) ?_
    · intro P hP hoff f hf
      have o1 : DworkFamily.St.Off B P := fun l hl hp => hoff l (Finset.mem_union_left _ hl) hp
      have o2 : DworkFamily.St.Off Bρ P := fun l hl hp => hoff l (Finset.mem_union_right _ hl) hp
      obtain ⟨a, b⟩ := hfr P hP o1 f hf
      exact tr_box (hBρ P hP o2 f hf) a b
    · intro m
      refine ⟨ε m, hε m, fun k P Q hP hc' hQ => ?_⟩
      exact hcong m k P (fun _ => 1) Q (fun s => ⟨(hP s).1,
        fun l hl hp => (hP s).2.1 l (Finset.mem_union_left _ hl) hp, (hP s).2.2⟩) hc' hQ
  · have hHj : SymmetricPairingHypotheses p L ι (πs m i) (n + 1) (ρs m i) := by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hπs m i
      exact ⟨a1, a2, a3, a4, a5, (hρs m i).1, (hρs m i).2.1, (hρs m i).2.2.1, (hρs m i).2.2.2⟩
    obtain ⟨X, hXp⟩ := hX p L ι (πs m i) (n + 1) (ρs m i) hHj c hc
    refine ⟨mulR_of_rep le_rfl (hρs m i).1, (hρs m i).2.2.1, X.val,
      ((Matrix.isUnit_iff_isUnit_det _).mp X.isUnit).ne_zero, fun g hg => ?_⟩
    have := hXp g hg
    simpa using this

theorem congIn_of_IAs (hA : IAs) (hG : AttachedIrreducibleRep) (hX : ExX) (hL : ILs) (hLat : ExistsStableLattice₂) : CongIn :=
  congIn_of (innerG_of hA hG hX hL hLat)

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def IhFam : Prop := ∀ n : ℕ, ∃ k₀ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  Even n → IsAdmissibleForm k₀ L π → ∀ c, St.IsComplexConjugationElement c → ∃ (ψ θ : DworkFamily.St.AbsGaloisRat → Ql p) (vψ vθ : Ideal Zb → Ql p) (B : Finset ℕ),
    IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧ (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
    θ 1 = 1 ∧ (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, θ (a * b) = θ a * θ b) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1 ∧ ‖ψ g‖ = 1) ∧
    (∀ g ∈ DworkFamily.St.Gal L, θ g * θ (c * g * c) * (DworkFamily.St.eps p g)⁻¹ ^ n = cyclotomicMultiplier p n g) ∧
    ContinuousOn ψ (DworkFamily.St.Gal L) ∧ ContinuousOn θ (DworkFamily.St.Gal L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f → ψ f⁻¹ = vψ P ∧ θ f⁻¹ = vθ P) ∧
    ∃ (I : Type) (a : I → Ol p) (R : Ideal Zb → ℕ → MvPolynomial I ℤ),
    (∀ P N, Adm B L P → TwistedSumFrobeniusTrace ι π n vψ vθ P N = MvPolynomial.eval (fun x => (a x : Ql p)) ((R P N).map (Int.castRingHom _))) ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L) (b : J → I → Ol p), (∀ i, AutomorphicPairingHypotheses L (πs i) (n + 1)) ∧
      (∀ i P N, Adm B L P →
        FrT ι (πs i) (n + 1) P N = MvPolynomial.eval (fun x => (b i x : Ql p)) ((R P N).map (Int.castRingHom _))) ∧
      (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ (∀ x, (a x : Ql p) ∈ E') ∧
        ∀ i x, (b i x : Ql p) ∈ E') ∧
      ∀ Q : MvPolynomial I (Ol p), (∀ i, MvPolynomial.eval (b i) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q

theorem iAs_of_fam (hF : IhFam) (hL : LatticeCongruenceContinuous) : IAs := by
  intro n
  obtain ⟨k₀, M, hM⟩ := hF n
  refine ⟨k₀, M, fun p _ L ι π hG hA he hE c hc => ?_⟩
  obtain ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, I, a, R, hRa, hfam⟩ := hM p L ι π hG hA he hE c hc
  refine ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun m => ?_⟩
  obtain ⟨J, hJ, πs, b, hJs, hRb, ⟨E', hE', ha, hb⟩, hcg⟩ := hfam m
  obtain ⟨ε, hε, hε'⟩ := hL p I J a b E' hE' ha hb m hcg
  refine ⟨J, hJ, πs, hJs, ε, hε, fun k P N Q hP hQ hi => ?_⟩
  have hQ0 : Q ∈ Set.range (MvPolynomial.map (Ol p).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    have : Q.coeff e ∈ Ol p := by
      rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
      simpa using hQ e
    exact ⟨⟨_, this⟩, rfl⟩
  obtain ⟨Q0, rfl⟩ := hQ0
  have key : ∀ (c' : I → Ol p) (F : Ideal Zb → ℕ → Ql p),
      (∀ t, F (P t) (N t) = MvPolynomial.eval (fun x => (c' x : Ql p)) ((R (P t) (N t)).map (Int.castRingHom _))) →
      MvPolynomial.eval (fun t => F (P t) (N t)) (Q0.map (Ol p).subtype) =
        ((MvPolynomial.eval c' (MvPolynomial.bind₁ (fun t => (R (P t) (N t)).map (Int.castRingHom (Ol p))) Q0) : Ol p) :
          Ql p) := by
    intro c' F hF
    rw [coe_eval_bind (fun t => R (P t) (N t)) c' Q0]
    rw [show (fun t => F (P t) (N t)) = _ from funext hF]
  rw [key a (fun P N => TwistedSumFrobeniusTrace ι π n vψ vθ P N) (fun t => hRa _ _ (hP t))]
  refine hε' _ fun i => ?_
  rw [← key (b i) (fun P N => FrT ι (πs i) (n + 1) P N) (fun t => hRb i _ _ (hP t))]
  exact hi i

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeFamilyApproximation
open RegularReciprocity.SignApproximation

def HkV (L : Fld) (π : W0.C L) (n : ℕ) (P : Ideal Zb) (k : ℕ) : ℂ :=
  (Real.sqrt (DworkFamily.St.qN L P) : ℂ) ^ (k * (n - k)) * (World.satI (W := W0) {π} P).esymm k

def HeckeEigenvalueFamily : Prop := ∀ n k₀ : ℕ, ∃ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  SphericalAtInertPlaces L π → Even n → ∃ (B : Finset ℕ) (I : Type) (a : I → Ol p) (v : Ideal Zb → ℕ → I),
    (∀ P, Adm B L P → (World.satI (W := W0) {π} P).card = n ∧ ∀ k ≤ n, ι (a (v P k) : Ql p) = HkV L π n P k) ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L) (b : J → I → Ol p),
      (∀ i, AutomorphicPairingHypotheses L (πs i) n ∧ LatticeLimitTrace.IsAdmissibleForm k₀ L (πs i)) ∧
      (∀ i P, Adm B L P → (World.satI (W := W0) {πs i} P).card = n ∧
        ∀ k ≤ n, ι (b i (v P k) : Ql p) = HkV L (πs i) n P k) ∧
      (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ (∀ x, (a x : Ql p) ∈ E') ∧
        ∀ i x, (b i x : Ql p) ∈ E') ∧
      ∀ Q : MvPolynomial I (Ol p), (∀ i, MvPolynomial.eval (b i) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q

def NewtonPowerSumIntegral : Prop := ∀ n N : ℕ, ∃ G : MvPolynomial ℕ ℤ, ∀ s : Multiset ℂ, s.card = n →
  MvPolynomial.eval (fun i => s.esymm i) (G.map (Int.castRingHom ℂ)) = (s.map (· ^ N)).sum

theorem esymm_map_mul (s : Multiset ℂ) (d : ℂ) (i : ℕ) : (s.map (fun z => d * z)).esymm i = d ^ i * s.esymm i := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, (Multiset.mem_powersetCard.1 ht).2,
    Multiset.map_id']

theorem pow_split (q j t : ℕ) : ((Real.sqrt q : ℝ) : ℂ) ^ ((j + t) * (j + 1)) =
    ((q : ℂ) ^ ((j + 1) * (j + 1 - 1) / 2)) * ((Real.sqrt q : ℝ) : ℂ) ^ ((j + 1) * (j + t + 1 - (j + 1))) := by
  have hs : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have e : (j + 1) * (j + 1 - 1) / 2 * 2 = (j + 1) * j := by
    rw [Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self j).two_dvd)
  rw [← hs, ← pow_mul, mul_comm 2, e, ← pow_add]
  congr 1
  rw [show j + t + 1 - (j + 1) = t by omega]
  ring

def NewtonPowerSumPoly (L : Fld) (n : ℕ) {I : Type} (v : Ideal Zb → ℕ → I) (P : Ideal Zb) (G : MvPolynomial ℕ ℤ) : MvPolynomial I ℤ :=
  MvPolynomial.bind₁ (fun i => if i ≤ n then MvPolynomial.C ((DworkFamily.St.qN L P : ℤ) ^ (i * (i - 1) / 2)) *
    MvPolynomial.X (v P i) else 0) G

theorem esymm_eq (s : Multiset ℂ) (q n : ℕ) (hc : s.card = n) (i : ℕ) :
    (s.map (fun z => ((Real.sqrt q : ℝ) : ℂ) ^ ((n : ℤ) - 1) * z)).esymm i =
      if i ≤ n then (q : ℂ) ^ (i * (i - 1) / 2) * (((Real.sqrt q : ℝ) : ℂ) ^ (i * (n - i)) * s.esymm i) else 0 := by
  rw [esymm_map_mul]
  split_ifs with h
  · rcases i with _ | j
    · simp
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, n' = j + t := ⟨n' - j, by omega⟩
      rw [show (((j + t + 1 : ℕ) : ℤ) - 1) = ((j + t : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul,
        pow_split, mul_assoc]
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]
    simp

theorem ι_eval {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {I : Type} (c : I → Ol p) (Φ : MvPolynomial I ℤ) :
    ι (MvPolynomial.eval (fun x => (c x : Ql p)) (Φ.map (Int.castRingHom _))) =
      MvPolynomial.aeval (fun x => ι (c x : Ql p)) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp_all
  | mul_X f i hf => simp_all

theorem key_fr {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} (π' : W0.C L) (n N : ℕ) (P : Ideal Zb) {I : Type}
    (v : Ideal Zb → ℕ → I) (c : I → Ol p) (G : MvPolynomial ℕ ℤ)
    (hG : ∀ s : Multiset ℂ, s.card = n → MvPolynomial.eval (fun i => s.esymm i) (G.map (Int.castRingHom ℂ)) = (s.map (· ^ N)).sum)
    (hc : (World.satI (W := W0) {π'} P).card = n) (hv : ∀ k ≤ n, ι (c (v P k) : Ql p) = HkV L π' n P k) :
    FrT ι π' n P N = MvPolynomial.eval (fun x => (c x : Ql p)) ((NewtonPowerSumPoly L n v P G).map (Int.castRingHom _)) := by
  apply ι.injective
  rw [ι_eval, NewtonPowerSumPoly, MvPolynomial.aeval_bind₁, FrT, ι.apply_symm_apply]
  set s := World.satI (W := W0) {π'} P
  have e : (fun i => MvPolynomial.aeval (fun x => ι (c x : Ql p)) (if i ≤ n then
      MvPolynomial.C ((DworkFamily.St.qN L P : ℤ) ^ (i * (i - 1) / 2)) * MvPolynomial.X (v P i) else 0)) =
      fun i => (s.map (fun z => ((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ) ^ ((n : ℤ) - 1) * z)).esymm i := by
    funext i
    rw [esymm_eq s _ n hc]
    split_ifs with h
    · simp [hv i h, HkV, s]
    · simp
  rw [e, MvPolynomial.aeval_def, algebraMap_int_eq, ← MvPolynomial.eval_map, hG _ (by rw [Multiset.card_map, hc]), Multiset.map_map]
  rfl

theorem newtonPowerSumIntegral_holds : NewtonPowerSumIntegral := by
  intro n N
  obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_surjective ℤ (σ := Fin n) (n := n) (by simp)
    ⟨MvPolynomial.psum (Fin n) ℤ N, MvPolynomial.psum_isSymmetric _ _ N⟩
  have hv := congrArg Subtype.val hg
  rw [MvPolynomial.esymmAlgHom_apply] at hv
  refine ⟨MvPolynomial.rename (fun i : Fin n => (i : ℕ) + 1) g, fun s hc => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = s := Quot.exists_rep s
  change (l : Multiset ℂ).card = n at hc
  rw [Multiset.coe_card] at hc
  subst hc
  have hs : (Finset.univ.val.map l.get : Multiset ℂ) = (l : Multiset ℂ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [MvPolynomial.map_rename, MvPolynomial.eval_rename]
  have e1 : ((fun i : ℕ => (l : Multiset ℂ).esymm i) ∘ fun i : Fin l.length => (i : ℕ) + 1) =
      fun i : Fin l.length => MvPolynomial.aeval l.get (MvPolynomial.esymm (Fin l.length) ℤ ((i : ℕ) + 1)) := by
    funext i
    simp [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  rw [e1, MvPolynomial.eval_map, ← algebraMap_int_eq, ← MvPolynomial.aeval_def]
  have hc := congrArg (fun φ => φ g) (MvPolynomial.comp_aeval (R := ℤ)
    (f := fun i : Fin l.length => MvPolynomial.esymm (Fin l.length) ℤ ((i : ℕ) + 1)) (MvPolynomial.aeval (R := ℤ) l.get))
  simp only [AlgHom.comp_apply] at hc
  rw [← hc, hv]
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  rw [← hs, Multiset.map_map]
  rfl

theorem heckeFamilyOfForm_of (hH : HeckeEigenvalueFamily) (hN : NewtonPowerSumIntegral) : HeckeFamilyOfForm := by
  intro n k₀
  obtain ⟨M, hM⟩ := hH n k₀
  refine ⟨M, fun p _ L ι π hG' hA hS he => ?_⟩
  obtain ⟨B, I, a, v, ha, hfam⟩ := hM p L ι π hG' hA hS he
  choose G hG using hN n
  refine ⟨B, I, a, fun P N => NewtonPowerSumPoly L n v P (G N), fun P N hP => key_fr ι π n N P v a (G N) (hG N) (ha P hP).1 (ha P hP).2,
    fun m => ?_⟩
  obtain ⟨J, hJ, πs, b, h1, h2, h3, h4⟩ := hfam m
  exact ⟨J, hJ, πs, b, h1, fun i P N hP => key_fr ι (πs i) n N P v (b i) (G N) (hG N) (h2 i P hP).1 (h2 i P hP).2, h3, h4⟩

end RegularReciprocity.HeckeFamilyApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def BoxM {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} (π : W0.C L) (n : ℕ) (vψ vθ : Ideal Zb → Ql p) (P : Ideal Zb) :
    Multiset ℂ :=
  ((World.satI (W := W0) {π} P).map fun z => (ι (vθ P))⁻¹ * ((Real.sqrt (DworkFamily.St.qN L P) : ℂ) ^ ((n : ℤ) - 1) * z)) +
    {(ι (vθ P))⁻¹ * ι (vψ P)}

def InnerHeckeFamily : Prop := ∀ n : ℕ, ∃ k₀ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  Even n → IsAdmissibleForm k₀ L π → ∀ c, St.IsComplexConjugationElement c → ∃ (ψ θ : DworkFamily.St.AbsGaloisRat → Ql p) (vψ vθ : Ideal Zb → Ql p) (B : Finset ℕ),
    IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧ (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
    θ 1 = 1 ∧ (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, θ (a * b) = θ a * θ b) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1 ∧ ‖ψ g‖ = 1) ∧
    (∀ g ∈ DworkFamily.St.Gal L, θ g * θ (c * g * c) * (DworkFamily.St.eps p g)⁻¹ ^ n = cyclotomicMultiplier p n g) ∧
    ContinuousOn ψ (DworkFamily.St.Gal L) ∧ ContinuousOn θ (DworkFamily.St.Gal L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f → ψ f⁻¹ = vψ P ∧ θ f⁻¹ = vθ P) ∧
    ∃ (I : Type) (a : I → Ol p) (v : Ideal Zb → ℕ → I),
    (∀ P, Adm B L P → (World.satI (W := W0) {π} P).card = n ∧ ∀ k ≤ n + 1,
      ((DworkFamily.St.qN L P : ℂ)) ^ (k * (k - 1) / 2) * ι (a (v P k) : Ql p) = (BoxM ι π n vψ vθ P).esymm k) ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Finite J) (πs : J → W0.C L) (b : J → I → Ol p), (∀ i, AutomorphicPairingHypotheses L (πs i) (n + 1)) ∧
      (∀ i P, Adm B L P → (World.satI (W := W0) {πs i} P).card = n + 1 ∧
        ∀ k ≤ n + 1, ι (b i (v P k) : Ql p) = HkV L (πs i) (n + 1) P k) ∧
      (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ (∀ x, (a x : Ql p) ∈ E') ∧
        ∀ i x, (b i x : Ql p) ∈ E') ∧
      ∀ Q : MvPolynomial I (Ol p), (∀ i, MvPolynomial.eval (b i) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q

theorem boxM_card {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} (π : W0.C L) (n : ℕ) (vψ vθ : Ideal Zb → Ql p)
    (P : Ideal Zb) (h : (World.satI (W := W0) {π} P).card = n) : (BoxM ι π n vψ vθ P).card = n + 1 := by
  simp [BoxM, h]

theorem twistedSumFrobeniusTrace_eq_sum_pow {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} (π : W0.C L) (n N : ℕ) (vψ vθ : Ideal Zb → Ql p)
    (P : Ideal Zb) : ι (TwistedSumFrobeniusTrace ι π n vψ vθ P N) = ((BoxM ι π n vψ vθ P).map (· ^ N)).sum := by
  simp only [TwistedSumFrobeniusTrace, FrT, BoxM, map_mul, map_pow, map_inv₀, map_add, ι.apply_symm_apply, Multiset.map_add,
    Multiset.map_map, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton, Function.comp_def, mul_pow]
  simp only [Multiset.sum_map_mul_left]
  ring


theorem key_box {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} (π : W0.C L) (n N : ℕ) (vψ vθ : Ideal Zb → Ql p)
    (P : Ideal Zb) {I : Type} (v : Ideal Zb → ℕ → I) (c : I → Ol p) (G : MvPolynomial ℕ ℤ)
    (hG : ∀ s : Multiset ℂ, s.card = n + 1 →
      MvPolynomial.eval (fun i => s.esymm i) (G.map (Int.castRingHom ℂ)) = (s.map (· ^ N)).sum)
    (hc : (World.satI (W := W0) {π} P).card = n)
    (hv : ∀ k ≤ n + 1, (DworkFamily.St.qN L P : ℂ) ^ (k * (k - 1) / 2) * ι (c (v P k) : Ql p) = (BoxM ι π n vψ vθ P).esymm k) :
    TwistedSumFrobeniusTrace ι π n vψ vθ P N = MvPolynomial.eval (fun x => (c x : Ql p)) ((NewtonPowerSumPoly L (n + 1) v P G).map (Int.castRingHom _)) := by
  apply ι.injective
  rw [ι_eval, NewtonPowerSumPoly, MvPolynomial.aeval_bind₁, twistedSumFrobeniusTrace_eq_sum_pow]
  have e : (fun i => MvPolynomial.aeval (fun x => ι (c x : Ql p)) (if i ≤ n + 1 then
      MvPolynomial.C ((DworkFamily.St.qN L P : ℤ) ^ (i * (i - 1) / 2)) * MvPolynomial.X (v P i) else 0)) =
      fun i => (BoxM ι π n vψ vθ P).esymm i := by
    funext i
    split_ifs with h
    · rw [← hv i h]
      simp
    · have hcard := boxM_card ι π n vψ vθ P hc
      simp only [map_zero, Multiset.esymm]
      rw [Multiset.powersetCard_eq_empty _ (by omega)]
      simp
  rw [e, MvPolynomial.aeval_def, algebraMap_int_eq, ← MvPolynomial.eval_map, hG _ (boxM_card ι π n vψ vθ P hc)]

theorem ihFam_of (hH : InnerHeckeFamily) (hN : NewtonPowerSumIntegral) : IhFam := by
  intro n
  obtain ⟨k₀, M, h⟩ := hH n
  refine ⟨k₀, M, fun p _ L ι π hG' hA he hE c hc => ?_⟩
  obtain ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, I, a, v, ha, hfam⟩ := h p L ι π hG' hA he hE c hc
  choose G hG using hN (n + 1)
  refine ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, I, a, fun P N => NewtonPowerSumPoly L (n + 1) v P (G N),
    fun P N hP => key_box ι π n N vψ vθ P v a (G N) (hG N) (ha P hP).1 (ha P hP).2, fun m => ?_⟩
  obtain ⟨J, hJ, πs, b, h1, h2, h3, h4⟩ := hfam m
  exact ⟨J, hJ, πs, b, h1, fun i P N hP => key_fr ι (πs i) (n + 1) N P v (b i) (G N) (hG N) (h2 i P hP).1 (h2 i P hP).2,
    h3, h4⟩

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def cfN {L : Fld} [NumberField L] (π : W0.C L) {N : ℕ} (h : W0.rk π = N) : AutomorphicRepresentationsGL.Cusp L (Fin N) :=
  cast (congrArg (fun N => AutomorphicRepresentationsGL.Cusp L (Fin N)) h) π.π.1.2

def DefiniteGroupHeckeFamily : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (m : ℕ)
  (l l' : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 k m)) (D : UnitaryTraceFormula.DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y) (S : Finset (AdelicSymplecticBasics.Pl k)) (lam : AdelicSymplecticBasics.Pl k → Multiset ℂ),
  UnitaryTraceFormula.IsLargeCMField k (m + 1) → UnitaryLift.Unr k → (∀ w ∈ UnitaryTraceFormula.ovP k p, UnitaryLift.cP w ≠ w ∧ w ∈ S) → (∀ w ∈ S, UnitaryLift.cP w ∈ S) →
  UnitaryBaseChange.IsIrreducibleSubrepresentation D.M Y → UnitaryTraceFormula.IsSphericalAtInertPlaces D.q D.M Y → D.Off Y S lam →
  ∃ a : UnitaryTraceFormula.Ix (m + 1) S → Ol p, UnitaryTraceFormula.IsEv ι lam a ∧ ∀ M : ℕ, ∃ (J : Type) (_ : Fintype J)
    (Pi' : J → AutomorphicRepresentationsGL.Cusp k (Fin (m + 1))) (b : J → UnitaryTraceFormula.Ix (m + 1) S → Ol p),
    (∀ j, UnitaryTraceFormula.Coh l'.a (Pi' j) ∧ UnitaryTraceFormula.SphIn (Pi' j) ∧ UnitaryTraceFormula.IsEv ι (fun w => AutomorphicTensorProduct.sat ((Pi' j).loc w)) (b j)) ∧
    (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ (∀ x, (a x : Ql p) ∈ E') ∧
      ∀ j x, (b j x : Ql p) ∈ E') ∧
    ∀ Q : MvPolynomial (UnitaryTraceFormula.Ix (m + 1) S) (Ol p), (∀ j, MvPolynomial.eval (b j) Q = 0) → (p : Ol p) ^ M ∣ MvPolynomial.eval a Q

def DescentToDefiniteGroup : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (m : ℕ) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 k m)) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin (m + 1))),
  UnitaryTraceFormula.IsLargeCMField k (m + 1) → UnitaryTraceFormula.Coh l.a Pi → UnitaryTraceFormula.SphIn Pi → ∃ (D : UnitaryTraceFormula.DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y), UnitaryBaseChange.IsIrreducibleSubrepresentation D.M Y ∧ UnitaryTraceFormula.IsSphericalAtInertPlaces D.q D.M Y ∧
    ∀ w, UnitaryLift.cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent D.q D.M Y w (Pi.loc w)

def WgA : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (m : ℕ) (l : UnitaryTraceFormula.Wt k (m + 1)), (∀ i, Antitone (l i)) →
  ∃ l' : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 k m), UnitaryTraceFormula.wt l' = l

def ToW : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (m : ℕ) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L m)) (Pi : AutomorphicRepresentationsGL.Cusp L (Fin (m + 1))),
  UnitaryTraceFormula.Coh l.a Pi → ∃ (π : W0.C L) (h : W0.rk π = m + 1), cfN π h = Pi ∧ AutomorphicPairingHypotheses L π (m + 1)

def CohomologicalOfAutomorphicCM : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (m : ℕ) (π : W0.C L) (h : W0.rk π = m + 1),
  AutomorphicPairingHypotheses L π (m + 1) → ∃ l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L m), UnitaryTraceFormula.Coh l.a (cfN π h)

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def HeckeEigenvalueFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L : Fld) [NumberField L] [NumberField.IsCMField L] (m : ℕ)
  (π : W0.C L) (h : W0.rk π = m + 1) (S : Finset (AdelicSymplecticBasics.Pl L)) (b : UnitaryTraceFormula.Ix (m + 1) S → Ol p),
  UnitaryTraceFormula.IsEv ι (fun w => AutomorphicTensorProduct.sat ((HeckeEigenvalueInterpolation.cfN π h).loc w)) b → ∀ (P : Ideal Zb) (hP : P.IsMaximal)
  (hS : TensorDualLaws.pl L P hP ∉ S) (hc : UnitaryLift.cP (TensorDualLaws.pl L P hP) ≠ TensorDualLaws.pl L P hP) (k : ℕ) (hk : k ≤ m + 1),
  (World.satI (W := W0) {π} P).card = m + 1 ∧
    ι (b ⟨⟨TensorDualLaws.pl L P hP, hS, hc⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩ : Ql p) = HkV L π (m + 1) P k


def IhEv : Prop := ∀ n : ℕ, ∃ k₀ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  Even n → IsAdmissibleForm k₀ L π → ∀ c, St.IsComplexConjugationElement c → ∃ (ψ θ : DworkFamily.St.AbsGaloisRat → Ql p) (vψ vθ : Ideal Zb → Ql p) (B : Finset ℕ),
    IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧ (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
    θ 1 = 1 ∧ (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, θ (a * b) = θ a * θ b) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1 ∧ ‖ψ g‖ = 1) ∧
    (∀ g ∈ DworkFamily.St.Gal L, θ g * θ (c * g * c) * (DworkFamily.St.eps p g)⁻¹ ^ n = cyclotomicMultiplier p n g) ∧
    ContinuousOn ψ (DworkFamily.St.Gal L) ∧ ContinuousOn θ (DworkFamily.St.Gal L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f → ψ f⁻¹ = vψ P ∧ θ f⁻¹ = vθ P) ∧
    ∃ (_ : NumberField L) (_ : NumberField.IsCMField L) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L n)) (D : UnitaryTraceFormula.DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y)
      (S : Finset (AdelicSymplecticBasics.Pl L)) (lam : AdelicSymplecticBasics.Pl L → Multiset ℂ),
      UnitaryTraceFormula.IsLargeCMField L (n + 1) ∧ UnitaryLift.Unr L ∧ (∀ w ∈ UnitaryTraceFormula.ovP L p, UnitaryLift.cP w ≠ w ∧ w ∈ S) ∧ (∀ w ∈ S, UnitaryLift.cP w ∈ S) ∧
      UnitaryBaseChange.IsIrreducibleSubrepresentation D.M Y ∧ UnitaryTraceFormula.IsSphericalAtInertPlaces D.q D.M Y ∧ D.Off Y S lam ∧
      ∀ P (hP : Adm B L P), TensorDualLaws.pl L P hP.1 ∉ S ∧ UnitaryLift.cP (TensorDualLaws.pl L P hP.1) ≠ TensorDualLaws.pl L P hP.1 ∧
        (World.satI (W := W0) {π} P).card = n ∧ ∀ k ≤ n + 1,
          (DworkFamily.St.qN L P : ℂ) ^ (k * (k - 1) / 2) * UnitaryTraceFormula.ev (TensorDualLaws.pl L P hP.1) (n + 1) k (lam (TensorDualLaws.pl L P hP.1)) =
            (BoxM ι π n vψ vθ P).esymm k

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

theorem eval_elim {p : ℕ} [Fact p.Prime] {X : Type} (c : X → Ol p) (Q : MvPolynomial (Option X) (Ol p)) :
    MvPolynomial.eval (fun o => Option.elim o 0 c) Q =
      MvPolynomial.eval c (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f o hf => cases o <;> simp [hf]

theorem innerHeckeFamily_of (hE : IhEv) (hF : HeckeEigenvalueInterpolation.DefiniteGroupHeckeFamily) (hT : HeckeEigenvalueInterpolation.ToW) (hK : HeckeEigenvalueFormula) : InnerHeckeFamily := by
  intro n
  obtain ⟨k₀, M, h⟩ := hE n
  refine ⟨k₀, M, fun p _ L ι π hG hA he hEv c hc => ?_⟩
  obtain ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, nf, cm, l, D, Y, S, lam, hBs, hU, hov, hsym, hirr, hsph,
    hoff, hbox⟩ := h p L ι π hG hA he hEv c hc
  obtain ⟨a, ha, hfam⟩ := hF L p ι n l l D Y S lam hBs hU hov hsym hirr hsph hoff
  let v : Ideal Zb → ℕ → Option (UnitaryTraceFormula.Ix (n + 1) S) := fun P k =>
    if h : ∃ hP : P.IsMaximal, TensorDualLaws.pl L P hP ∉ S ∧ UnitaryLift.cP (TensorDualLaws.pl L P hP) ≠ TensorDualLaws.pl L P hP ∧ k ≤ n + 1 then
      some ⟨⟨TensorDualLaws.pl L P h.1, h.2.1, h.2.2.1⟩, ⟨k, Nat.lt_succ_of_le h.2.2.2⟩⟩ else none
  have hv : ∀ P (hP : Adm B L P) k (hk : k ≤ n + 1), v P k =
      some ⟨⟨TensorDualLaws.pl L P hP.1, (hbox P hP).1, (hbox P hP).2.1⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩ :=
    fun P hP k hk => dif_pos ⟨hP.1, (hbox P hP).1, (hbox P hP).2.1, hk⟩
  refine ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, Option (UnitaryTraceFormula.Ix (n + 1) S), fun o => Option.elim o 0 a, v,
    fun P hP => ⟨(hbox P hP).2.2.1, fun k hk => ?_⟩, fun m => ?_⟩
  · rw [hv P hP k hk]
    simp only [Option.elim]
    rw [(ha _).2]
    exact (hbox P hP).2.2.2 k hk
  · obtain ⟨J, fJ, Pi', b, hj, ⟨E', hE', haE, hbE⟩, hcg⟩ := hfam m
    choose πs hh hπs using fun j => hT L n l (Pi' j) (hj j).1
    refine ⟨J, (by have := fJ; infer_instance), πs, fun j o => Option.elim o 0 (b j), fun j => (hπs j).2,
      fun i P hP => ?_, ⟨E', hE', fun o => ?_, fun j o => ?_⟩, fun Q hQ => ?_⟩
    · have hb : UnitaryTraceFormula.IsEv ι (fun w => AutomorphicTensorProduct.sat ((HeckeEigenvalueInterpolation.cfN (πs i) (hh i)).loc w)) (b i) := by
        rw [(hπs i).1]
        exact (hj i).2.2
      refine ⟨(hK p ι L n (πs i) (hh i) S (b i) hb P hP.1 (hbox P hP).1 (hbox P hP).2.1 0 (Nat.zero_le _)).1,
        fun k hk => ?_⟩
      rw [hv P hP k hk]
      exact (hK p ι L n (πs i) (hh i) S (b i) hb P hP.1 (hbox P hP).1 (hbox P hP).2.1 k hk).2
    · cases o with
      | none => simp [E'.zero_mem]
      | some x => exact haE x
    · cases o with
      | none => simp [E'.zero_mem]
      | some x => exact hbE j x
    · rw [eval_elim]
      exact hcg _ fun j => by rw [← eval_elim]; exact hQ j

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def SplitP : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (P : Ideal Zb) (hP : P.IsMaximal),
  DworkFamily.St.IsSplitInCMField L P → UnitaryLift.cP (TensorDualLaws.pl L P hP) ≠ TensorDualLaws.pl L P hP

def FinitePlacesOverPrime : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (p : ℕ) [Fact p.Prime], (UnitaryTraceFormula.ovP k p).Finite

theorem sat_cast {L : Fld} [NumberField L] {N N' : ℕ} (h : N = N') (P : AutomorphicRepresentationsGL.Cusp L (Fin N)) (v : AdelicSymplecticBasics.Pl L) :
    AutomorphicTensorProduct.sat ((cast (congrArg (fun N => AutomorphicRepresentationsGL.Cusp L (Fin N)) h) P).loc v) = AutomorphicTensorProduct.sat (P.loc v) := by
  subst h; rfl

theorem sph_cast {L : Fld} [NumberField L] {N N' : ℕ} (h : N = N') (P : AutomorphicRepresentationsGL.Cusp L (Fin N)) (v : AdelicSymplecticBasics.Pl L) :
    ((cast (congrArg (fun N => AutomorphicRepresentationsGL.Cusp L (Fin N)) h) P).loc v).Sph ↔ (P.loc v).Sph := by
  subst h; rfl

theorem satake_singleton_of_rank_eq {L : Fld} [NumberField L] (π : W0.C L) {N : ℕ} (h : W0.rk π = N) (P : Ideal Zb) (hP : P.IsMaximal) :
    World.satI (W := W0) {π} P = AutomorphicTensorProduct.sat ((cfN π h).loc (TensorDualLaws.pl L P hP)) := by
  rw [TensorDualLaws.satake_eq_satake_toI _ P hP, TensorDualLaws.toI_singleton, AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  exact (sat_cast h π.π.1.2 _).symm

theorem exB {k : Fld} [NumberField k] {T : Set (AdelicSymplecticBasics.Pl k)} (hT : T.Finite) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, DworkFamily.St.Off B P → TensorDualLaws.pl k P hP ∉ T := by
  refine ⟨hT.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors, fun P hP hO hv => ?_⟩
  have hv' : TensorDualLaws.pl k P hP ∈ hT.toFinset := hT.mem_toFinset.2 hv
  have hmem : ((Ideal.absNorm (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal : ℕ) : Zb) ∈ P := by
    have := Ideal.absNorm_mem (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal
    have h3 : algebraMap (𝓞 k) Zb (Ideal.absNorm (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal : 𝓞 k) ∈ P := this
    rwa [map_natCast] at h3
  have hne : Ideal.absNorm (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact (WeilDeligneTheory.ptP k inferInstance P hP).v.ne_bot
  obtain ⟨q, hq, hqd, hqP⟩ := RegularAlgebraicWeight.prime_mem P hP _ hmem hne
  exact hO q (Finset.mem_biUnion.2 ⟨_, hv', Nat.mem_primeFactors.2 ⟨hq, hqd, hne⟩⟩) hq hqP

theorem sqrt_pow (q : ℝ) (hq : 0 < q) (m : ℕ) : ((Real.sqrt q : ℝ) : ℂ) ^ m = (q : ℂ) ^ ((m : ℂ) / 2) := by
  have e : (Real.sqrt q) ^ m = q ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1; ring
  rw [← Complex.ofReal_pow, e, Complex.ofReal_cpow hq.le]
  push_cast
  rfl

theorem qN_pos_of_isMaximal (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : 0 < DworkFamily.St.qN K P := by
  rw [← TensorDualLaws.absNorm_place_eq_qN P hP]
  exact Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (TensorDualLaws.pl K P hP).ne_bot)

theorem ev_eq {L : Fld} [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal) (N k : ℕ) (s : Multiset ℂ) :
    UnitaryTraceFormula.ev (TensorDualLaws.pl L P hP) N k s = (Real.sqrt (DworkFamily.St.qN L P) : ℂ) ^ (k * (N - k)) * s.esymm k := by
  rw [UnitaryTraceFormula.ev, show SymplecticTransfer.qv (TensorDualLaws.pl L P hP) = _ from RegularAlgebraicWeight.residueCard_eq_qN P hP, sqrt_pow _ (by exact_mod_cast qN_pos_of_isMaximal L P hP)]

theorem satI_esymm_at_split_place {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L : Fld} [NumberField L] [NumberField.IsCMField L] {m : ℕ}
    {π : W0.C L} (h : W0.rk π = m + 1) {S : Finset (AdelicSymplecticBasics.Pl L)} {b : UnitaryTraceFormula.Ix (m + 1) S → Ol p}
    (hb : UnitaryTraceFormula.IsEv ι (fun w => AutomorphicTensorProduct.sat ((cfN π h).loc w)) b) (P : Ideal Zb) (hP : P.IsMaximal)
    (hS : TensorDualLaws.pl L P hP ∉ S) (hc : UnitaryLift.cP (TensorDualLaws.pl L P hP) ≠ TensorDualLaws.pl L P hP) (k : ℕ) (hk : k ≤ m + 1) :
    (World.satI (W := W0) {π} P).card = m + 1 ∧
      ι (b ⟨⟨TensorDualLaws.pl L P hP, hS, hc⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩) = HkV L π (m + 1) P k := by
  obtain ⟨h1, h2⟩ := hb ⟨⟨TensorDualLaws.pl L P hP, hS, hc⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩
  refine ⟨by rw [satake_singleton_of_rank_eq π h P hP]; exact h1, ?_⟩
  rw [h2, HkV, satake_singleton_of_rank_eq π h P hP, ev_eq]

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

theorem exp_id (n k : ℕ) (hk : k ≤ n + 1) : 2 * (k * (k - 1) / 2) + k * (n + 1 - k) = k * n := by
  rw [Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)]
  rcases k with _ | j
  · simp
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    have e1 : n + 1 - (j + 1) = t := by omega
    have e2 : n = j + t := by omega
    rw [e1, e2, Nat.add_sub_cancel]
    ring

theorem esymm_map_sqrt_pow_mul (q : ℕ) (n k : ℕ) (hk : k ≤ n + 1) (lam : Multiset ℂ) :
    (q : ℂ) ^ (k * (k - 1) / 2) * (((Real.sqrt q : ℝ) : ℂ) ^ (k * (n + 1 - k)) * lam.esymm k) =
      (lam.map fun z => ((Real.sqrt q : ℝ) : ℂ) ^ n * z).esymm k := by
  rw [esymm_map_mul, ← mul_assoc]
  congr 1
  have hq : (q : ℂ) = ((Real.sqrt q : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  rw [hq, ← pow_mul, ← pow_add, ← pow_mul, exp_id n k hk, mul_comm k n]


def IhEvN : Prop := ∀ n : ℕ, ∃ k₀ M : ℕ, ForAllPrimes fun p _ => ∀ (L : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C L), IsGoodCMField M p L → AutomorphicPairingHypotheses L π n →
  Even n → IsAdmissibleForm k₀ L π → ∀ c, St.IsComplexConjugationElement c → ∃ (ψ θ : DworkFamily.St.AbsGaloisRat → Ql p) (vψ vθ : Ideal Zb → Ql p) (B : Finset ℕ),
    IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧ (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
    θ 1 = 1 ∧ (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, θ (a * b) = θ a * θ b) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1 ∧ ‖ψ g‖ = 1) ∧
    (∀ g ∈ DworkFamily.St.Gal L, θ g * θ (c * g * c) * (DworkFamily.St.eps p g)⁻¹ ^ n = cyclotomicMultiplier p n g) ∧
    ContinuousOn ψ (DworkFamily.St.Gal L) ∧ ContinuousOn θ (DworkFamily.St.Gal L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f → ψ f⁻¹ = vψ P ∧ θ f⁻¹ = vθ P) ∧
    ∃ (_ : NumberField L) (_ : NumberField.IsCMField L) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L n)) (D : UnitaryTraceFormula.DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y)
      (S : Finset (AdelicSymplecticBasics.Pl L)) (lam : AdelicSymplecticBasics.Pl L → Multiset ℂ),
      UnitaryTraceFormula.IsLargeCMField L (n + 1) ∧ UnitaryLift.Unr L ∧ (∀ w ∈ UnitaryTraceFormula.ovP L p, UnitaryLift.cP w ≠ w ∧ w ∈ S) ∧ (∀ w ∈ S, UnitaryLift.cP w ∈ S) ∧
      UnitaryBaseChange.IsIrreducibleSubrepresentation D.M Y ∧ UnitaryTraceFormula.IsSphericalAtInertPlaces D.q D.M Y ∧ D.Off Y S lam ∧
      ∀ P (hP : Adm B L P), TensorDualLaws.pl L P hP.1 ∉ S → (World.satI (W := W0) {π} P).card = n ∧
        BoxM ι π n vψ vθ P = (lam (TensorDualLaws.pl L P hP.1)).map fun z => ((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ) ^ n * z

theorem ihEv_of (hN : IhEvN) (hS : HeckeEigenvalueInterpolation.SplitP) : IhEv := by
  intro n
  obtain ⟨k₀, M, h⟩ := hN n
  refine ⟨k₀, M, fun p _ L ι π hG hA he hEv c hc => ?_⟩
  obtain ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, nf, cm, l, D, Y, S, lam, hBs, hU, hov, hsym, hirr, hsph,
    hoff, hbox⟩ := h p L ι π hG hA he hEv c hc
  obtain ⟨B', hB'⟩ := HeckeEigenvalueInterpolation.exB (k := L) (T := (S : Set (AdelicSymplecticBasics.Pl L))) S.finite_toSet
  have offL : ∀ P, DworkFamily.St.Off (B ∪ B') P → DworkFamily.St.Off B P := fun P h l hl hp => h l (Finset.mem_union_left _ hl) hp
  have offR : ∀ P, DworkFamily.St.Off (B ∪ B') P → DworkFamily.St.Off B' P := fun P h l hl hp => h l (Finset.mem_union_right _ hl) hp
  refine ⟨ψ, θ, vψ, vθ, B ∪ B', c1, c2, c3, c4, c5, c6, c7, c8, fun P hP ho f hf => c9 P hP (offL P ho) f hf, nf, cm, l,
    D, Y, S, lam, hBs, hU, hov, hsym, hirr, hsph, hoff, fun P hP => ?_⟩
  have hA1 : Adm B L P := ⟨hP.1, offL P hP.2.1, hP.2.2⟩
  have hnS : TensorDualLaws.pl L P hP.1 ∉ S := fun q => hB' P hP.1 (offR P hP.2.1) (Finset.mem_coe.2 q)
  obtain ⟨hcard, hbx⟩ := hbox P hA1 hnS
  refine ⟨hnS, hS L P hP.1 (hP.2.2 nf cm), hcard, fun k hk => ?_⟩
  rw [HeckeEigenvalueInterpolation.ev_eq, hbx]
  exact esymm_map_sqrt_pow_mul _ n k hk _

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def PolarisedCharacterGaloisData : Prop := ∀ (n p : ℕ) [Fact p.Prime] (L : Fld) [NumberField L] [NumberField.IsCMField L] (ι : Ql p ≃+* ℂ)
  (μ χ : AutomorphicRepresentationsGL.Hecke L) (wa : (L →+* ℂ) → Fin 1 → ℤ), IsCMNumberField₂ L → UnitaryLift.Unr L → UnitaryTraceFormula.IsSplittingCharacter μ → UnitaryTraceFormula.Coh wa χ.cusp → 1 ≤ n →
  ∀ c, St.IsComplexConjugationElement c → ∃ (ψ θ : DworkFamily.St.AbsGaloisRat → Ql p) (vψ vθ : Ideal Zb → Ql p) (B : Finset ℕ),
    IsMultiplicativeOnGalois L (fun g => Matrix.of fun _ _ : Fin 1 => ψ g) ∧ (∀ g ∈ DworkFamily.St.Gal L, ψ g * ψ (c * g * c) = cyclotomicMultiplier p n g) ∧
    θ 1 = 1 ∧ (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, θ (a * b) = θ a * θ b) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ‖θ g‖ = 1 ∧ ‖ψ g‖ = 1) ∧
    (∀ g ∈ DworkFamily.St.Gal L, θ g * θ (c * g * c) * (DworkFamily.St.eps p g)⁻¹ ^ n = cyclotomicMultiplier p n g) ∧
    ContinuousOn ψ (DworkFamily.St.Gal L) ∧ ContinuousOn θ (DworkFamily.St.Gal L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f → ψ f⁻¹ = vψ P ∧ θ f⁻¹ = vθ P) ∧
    ∀ P (hP : P.IsMaximal), DworkFamily.St.Off B P → DworkFamily.St.IsSplitInCMField L P →
      ι (vθ P) = ((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ)⁻¹ * ((μ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) ∧
      ι (vψ P) = ((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ) ^ (n - 1) * ((χ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) *
        (((μ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) ^ (n - 1))⁻¹

def EvenRankTransferForm : Prop := ∀ n : ℕ, Even n → ∃ k₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (L : Fld) [NumberField L] [NumberField.IsCMField L]
  (E₀ : Fld) (M : ℕ) (π : W0.C L) (hr : W0.rk π = n), UnitaryTraceFormula.Gd L E₀ M p → UnitaryTraceFormula.IsLargeBaseField L E₀ n p → IsAdmissibleForm k₀ L π →
  ∃ (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L n)) (D : UnitaryTraceFormula.DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y) (S : Finset (AdelicSymplecticBasics.Pl L)) (μ χ : AutomorphicRepresentationsGL.Hecke L)
    (wa : (L →+* ℂ) → Fin 1 → ℤ),
    UnitaryTraceFormula.IsLargeCMField L (n + 1) ∧ UnitaryLift.Unr L ∧ (∀ w ∈ UnitaryTraceFormula.ovP L p, UnitaryLift.cP w ≠ w ∧ w ∈ S) ∧ (∀ w ∈ S, UnitaryLift.cP w ∈ S) ∧
    UnitaryBaseChange.IsIrreducibleSubrepresentation D.M Y ∧ UnitaryTraceFormula.IsSphericalAtInertPlaces D.q D.M Y ∧ UnitaryTraceFormula.IsSplittingCharacter μ ∧ UnitaryTraceFormula.Coh wa χ.cusp ∧
    D.Off Y S (fun w => UnitaryTraceFormula.twistedParameterSum μ n 1 w (AutomorphicTensorProduct.sat ((HeckeEigenvalueInterpolation.cfN π hr).loc w)) {((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)}) ∧
    ∀ w ∉ S, UnitaryLift.cP w ≠ w → (AutomorphicTensorProduct.sat ((HeckeEigenvalueInterpolation.cfN π hr).loc w)).card = n

theorem box_alg (s x y : ℂ) (hs : s ≠ 0) (hx : x ≠ 0) (n : ℕ) (hn : 1 ≤ n) (sat : Multiset ℂ) :
    (sat.map fun z => (s⁻¹ * x)⁻¹ * (s ^ ((n : ℤ) - 1) * z)) + {(s⁻¹ * x)⁻¹ * (s ^ (n - 1) * y * (x ^ (n - 1))⁻¹)} =
      (sat.map (fun z => z * (x ^ 1)⁻¹) + ({y} : Multiset ℂ).map (fun z => z * (x ^ n)⁻¹)).map fun z => s ^ n * z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_singleton, Multiset.map_singleton]
  congr 1
  · refine Multiset.map_congr rfl fun z _ => ?_
    have e : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    simp only [Function.comp, e, zpow_natCast]
    field_simp
    ring
  · congr 1
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

theorem ihEvN_of (hC : PolarisedCharacterGaloisData) (hB : EvenRankTransferForm) (hS : HeckeEigenvalueInterpolation.SplitP) : IhEvN := by
  intro n
  by_cases he : Even n
  swap
  · exact ⟨0, 0, fun p _ L ι π _ _ h => absurd h he⟩
  obtain ⟨k₀, hk⟩ := hB n he
  refine ⟨k₀, n, fun p _ L ι π hG hA _ hEv c hc => ?_⟩
  obtain ⟨nf, cm, E₀, hGd, hBl⟩ := hG
  have hr : W0.rk π = n := hA.2.1
  obtain ⟨l, D, Y, S, μ, χ, wa, hBs, hU, hov, hsym, hirr, hsph, hμ, hχ, hoff, hcard⟩ :=
    hk p L E₀ n π hr hGd (hBl n le_rfl) hEv
  have n1 : 1 ≤ n := by obtain ⟨_, _, m, h, _⟩ := hEv; omega
  obtain ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, hv⟩ := hC n p L ι μ χ wa hA.1 hU hμ hχ n1 c hc
  refine ⟨ψ, θ, vψ, vθ, B, c1, c2, c3, c4, c5, c6, c7, c8, c9, nf, cm, l, D, Y, S, _, hBs, hU, hov, hsym, hirr, hsph,
    hoff, fun P hP hnS => ?_⟩
  have hsp := hS L P hP.1 (hP.2.2 nf cm)
  refine ⟨by rw [HeckeEigenvalueInterpolation.satake_singleton_of_rank_eq π hr P hP.1]; exact hcard _ hnS hsp, ?_⟩
  obtain ⟨e1, e2⟩ := hv P hP.1 hP.2.1 (hP.2.2 nf cm)
  have hq : ((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ) ≠ 0 := by
    have := HeckeEigenvalueInterpolation.qN_pos_of_isMaximal L P hP.1
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast this)).ne'
  rw [BoxM, HeckeEigenvalueInterpolation.satake_singleton_of_rank_eq π hr P hP.1, e1, e2]
  simp only [UnitaryTraceFormula.twistedParameterSum]
  exact box_alg _ _ _ hq (Units.ne_zero _) n n1 _

end RegularReciprocity.LatticeLimitTrace

end
end
