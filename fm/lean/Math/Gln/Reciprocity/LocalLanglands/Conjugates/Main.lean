import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.GelfandKazhdan

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open WeilDeligneTheory (Pt Par WeilDeligneRep₂ ptV)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC rationalityField IsIsomorphicRep)
open ReciprocityAllWeights.GaloisConjugates SymmetricPowerDeduction.Loc

section
variable {H : Type} [Group H] {γ : ℂ ≃+* ℂ} {ρ ρ' ρ₁ : Rp H}
theorem aut_iso (h : IsAutC γ ρ ρ') (e : IsIsomorphicRep ρ' ρ₁) : IsAutC γ ρ ρ₁ := by
  obtain ⟨f, a, b⟩ := h
  obtain ⟨e, c⟩ := e
  exact ⟨f.trans e.toAddEquiv, fun z y => (congrArg e (a z y)).trans (e.map_smul ..), fun g y => (congrArg e (b g y)).trans (c g _)⟩

theorem iso_of_aut (h : IsAutC γ ρ ρ') (h₁ : IsAutC γ ρ ρ₁) : IsIsomorphicRep ρ' ρ₁ := by
  obtain ⟨f, a, b⟩ := h
  obtain ⟨f₁, a₁, b₁⟩ := h₁
  refine ⟨(f.symm.trans f₁).toLinearEquiv fun z y => ?_, fun g y => ?_⟩
  · obtain ⟨y, rfl⟩ := f.surjective y
    obtain ⟨z, rfl⟩ := γ.surjective z
    rw [← a]
    simp [a₁]
  · obtain ⟨y, rfl⟩ := f.surjective y
    rw [← b]
    simp [b₁]

theorem fixes_rationalityField (h : IsAutC γ ρ ρ) : ∀ a ∈ rationalityField ρ, γ a = a := fixes_adjoin γ fun _ k => k γ h

theorem rationalityField_le (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (h : ∀ γ : ℂ ≃+* ℂ, (∀ a ∈ E, γ a = a) → IsAutC γ ρ ρ) : rationalityField ρ ≤ E :=
  fun a k => mem_of_fixed extension E fun γ fix => fixes_rationalityField (h γ fix) a k
end

section
variable {x : Pt} {γ : ℂ ≃+* ℂ} {n : ℕ}
theorem top_shift (t : ℝ) (φ : Multiset (WeilDeligneTheory.IrrF x × ℝ)) (j : ℕ) :
    top (shift (l := WeilDeligneTheory.locOf x) t φ) j = top φ j * WeilDeligneTheory.nrm x.k x.P t := by
  have q : (GaloisComparison.qq x.k x.P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans (WeilDeligneTheory.weil.phi x).2.2.1).ne'
  rw [top, top, ← Multiset.sum_map_mul_right]
  refine congrArg _ ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
  simp only [Function.comp_apply]
  split_ifs
  · funext g
    simp only [Pi.mul_apply, WeilDeligneTheory.nrm, mul_assoc, ← Complex.cpow_add _ _ q]
    congr 2
    push_cast
    ring
  · exact (zero_mul _).symm

theorem IsConjParameter.shift {φ φ' : Par x} (h : IsConjParameter γ φ φ') (m : ℕ) : IsConjParameter γ (shift (l := WeilDeligneTheory.locOf x) m φ) (shift (l := WeilDeligneTheory.locOf x) m φ') := fun j => by
  rw [top_shift, top_shift, h j]
  funext g
  simp only [Pi.mul_apply, Function.comp_apply, map_mul, WeilDeligneTheory.nrm]
  rw [Complex.ofReal_natCast, ← Int.cast_natCast m, ← Int.cast_mul, Complex.cpow_intCast, map_zpow₀, map_natCast]

theorem recTateNormalised_eq_shift (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) : recTateNormalised x ρ = shift (l := WeilDeligneTheory.locOf x) ((1 - (n : ℝ)) / 2) (AutomorphicRepresentationsGL.rec' x (Fin n) ρ) := by
  rw [recTateNormalised, AutomorphicRepresentationsGL.Lc.rec_tw LocalCoefficients.wlf (LocalCoefficients.Det.locP S) g, show (1 - (n : ℂ)) / 2 = ((1 - (n : ℝ)) / 2 : ℝ) by push_cast; rfl]
  exact AutomorphicRepresentationsGL.Red.twistParameter_real_eq_shift ..

theorem aut_iff (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (par : St_parameters) (all : St_all) (pos : 0 < n) {ρ ρ' : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (g' : ρ'.Good) :
    IsAutC γ ρ ρ' ↔ IsConjParameter γ (recTateNormalised x ρ) (recTateNormalised x ρ') := by
  refine ⟨all x γ n ρ ρ' pos g, fun h => ?_⟩
  have c := DefiniteUnitaryGroup.isConjugateRep_conjugate γ ρ
  have g₁ := DefiniteUnitaryGroup.good_aut c g
  have e := (par x).2.1 _ _ fun j => (all x γ n ρ _ pos g c j).trans (h j).symm
  rw [recTateNormalised_eq_shift S g₁, recTateNormalised_eq_shift S g'] at e
  refine aut_iso c (((LocalCoefficients.recs S).1 x).inj _ _ _ g₁ g' (Multiset.map_injective ?_ e))
  exact fun a b k => Prod.ext (Prod.mk.inj k).1 (add_right_cancel (Prod.mk.inj k).2)
end

theorem local_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (par : St_parameters) (all : St_all) (line : St_line) (new : St_newVector) : Local := fun x n ρ pos g => by
  refine ⟨recTateNormalised_eq_shift S g, ?_, fun γ => ⟨⟨_, DefiniteUnitaryGroup.isConjugateRep_conjugate γ ρ⟩, fun ρ' h => DefiniteUnitaryGroup.good_aut h g⟩, fun γ V ρ' e g' => ?_, fun h => ?_⟩
  · have d : parameterDim (recTateNormalised x ρ) = n := (((LocalCoefficients.recs S).1 x).dim _ _ (AutomorphicRepresentationsGL.Lc.good_tw g _)).trans (Fintype.card_fin n)
    have := (par x).2.2 (recTateNormalised x ρ)
    generalize recTateNormalised x ρ = φ at d this
    exact d ▸ this
  · have c := (par x).1 γ n V
    rw [aut_iff S par all pos g g', ← e]
    exact ⟨fun h => (par x).2.1 _ _ fun j => (c j).trans (h j).symm, fun h => h ▸ c⟩
  · obtain ⟨K, -, -, Φ, l⟩ := (new x n ρ pos g).1 h
    exact (line _ ρ K Φ g.2 l).2.2

theorem global_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (rc : AlgebraicFormsAreArithmetic) (par : St_parameters) (all : St_all) (loc : Local) (fin : St_finitePart)
    (ch : St_choices) (inf : St_infinity) (pure : St_pure) : Global := fun F _ r Q pos => ⟨ch F r Q pos, fun alg => by
  have C := fun Q => ch F r Q pos
  have A := rc F r _ pos ((C Q).algebraic.1 alg)
  have := A.finite
  have good (Q : Cusp F (Fin r)) (v) : (Q.loc v).Good := ((C Q).components v).1
  have form (γ Q') (k : IsConjugate γ (lTwist Q) (lTwist Q')) : IsConjugateForm γ Q Q' := by
    obtain ⟨P', -, b, c⟩ := A.conjugate γ
    obtain rfl := c _ k
    obtain ⟨m, h⟩ := b.finite
    have comp (v) : IsAutC γ (Q.loc v) (Q'.loc v) := by
      obtain ⟨V, e, e'⟩ := h v
      rw [aut_iff (x := ptV F v) S par all pos (good Q v) (good Q' v), ← (C Q).parameters, ← (C Q').parameters, ← e, ← e']
      exact ((par (ptV F v)).1 γ r V).shift m
    obtain ⟨i₁, i₂, i₃⟩ := inf F r γ Q Q' pos alg k
    exact ⟨(C Q').algebraic.2 b.algebraic, comp, fun ρ ρ' a a' => ((fin F r Q pos).2 ρ a).1 γ Q' ρ' a' comp, i₁, i₂, i₃, k, b⟩
  have conj (γ) : ∃ Q', IsConjugateForm γ Q Q' ∧ ∀ Q₁ : Cusp F (Fin r), (∀ᶠ v in cofinite, IsAutC γ (Q.loc v) (Q₁.loc v)) → Q₁ = Q' := by
    obtain ⟨P', a, -⟩ := A.conjugate γ
    obtain ⟨Q', rfl, -⟩ := (C P').onto
    exact ⟨Q', form γ Q' a, fun Q₁ h => BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ F r _ _ (h.mono fun v k => iso_of_aut k ((form γ Q' a).components v))⟩
  have stab (γ : ℂ ≃+* ℂ) : (∀ v, IsAutC γ (Q.loc v) (Q.loc v)) ↔ ∀ a ∈ heckeField (lTwist Q), γ a = a := by
    refine ⟨fun h => (A.stabiliser γ).1 ?_, fun h => (form γ Q ((A.stabiliser γ).2 h)).components⟩
    obtain ⟨Q', a, b⟩ := conj γ
    obtain rfl := b Q (.of_forall h)
    exact a.twist.1
  refine ⟨conj, A.finite, fun ρ a => ?_, ⟨le_antisymm (iSup_le fun v => rationalityField_le _ fun γ fix => (stab γ).2 fix v) ?_,
    fun v => (loc (ptV F v) r _ pos (good Q v)).model ((fin F r Q pos).1 v)⟩, ?_⟩
  · obtain ⟨up, down, model⟩ := (fin F r Q pos).2 ρ a
    have iff (γ) : IsAutC γ ρ ρ ↔ ∀ a ∈ heckeField (lTwist Q), γ a = a := ⟨fun h => (stab γ).1 (down γ h), fun h => up γ Q ρ a ((stab γ).2 h)⟩
    have e : rationalityField ρ = heckeField (lTwist Q) :=
      le_antisymm (rationalityField_le _ fun γ => (iff γ).2) fun z k => IntermediateField.subset_adjoin _ _ fun γ h => (iff γ).1 h z k
    exact ⟨e, e ▸ iff, model⟩
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨v, α, k, a, rfl⟩
    refine le_iSup (fun v => rationalityField (Q.loc v)) v (IntermediateField.subset_adjoin _ _ fun γ h => (map_eq_self_iff γ _).1 ?_ k)
    have L := loc (ptV F v) r _ pos (good Q v)
    obtain ⟨V, e⟩ := L.parameter
    obtain ⟨u, s⟩ := AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := ptV F v) (good (lTwist Q) v) a
    have p : AutomorphicRepresentationsGL.rec' (ptV F v) _ ((lTwist Q).loc v) = V.par := ((C Q).parameters v).trans e.symm
    rw [p] at u s
    have t := (unr_map (x := ptV F v) γ V u).2
    rw [((L.equivariant γ V _ e (good Q v)).1 h).trans e.symm] at t
    exact s.symm.trans (t.trans (congrArg _ s))
  · obtain ⟨w, a, b⟩ := pure F r _ pos ((C Q).algebraic.1 alg)
    exact ⟨w, a, fun v => (C Q).parameters v ▸ b v⟩⟩

end LocalLanglandsTheory.ConjugatesUnderAutComplex
