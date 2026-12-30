import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open MainClauses.ArithmeticGeometry.Lift (U)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open SemidirectProduct (rightHom inl)

namespace Core
section
variable {F : Candidate} {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

theorem exists_over {G : Type} [Group G] (φ : G →* LGroup k E n) (w : G →* Weil F k) (h : ∀ z, toGal F k (w z) = (φ z).right) :
    ∃ l : G →* Form F k E n, galois.comp l = φ ∧ rightHom.comp l = w :=
  ⟨LGroupGaloisRepresentations.Extend.pull h, MonoidHom.ext fun z => SemidirectProduct.ext rfl (h z), MonoidHom.ext fun _ => rfl⟩

theorem move {a : LGroup k E n} (one : a.right = 1) {b b' : Form F k E n} (e : galois b' = a * galois b * a⁻¹) (r : b.right = b'.right) :
    b' = inl a.left * b * (inl a.left)⁻¹ := by
  have i : galois (inl a.left : Form F k E n) = a := SemidirectProduct.ext rfl ((map_one (toGal F k)).trans one.symm)
  have j : galois b' = galois (inl a.left * b * (inl a.left)⁻¹) := by rw [map_mul, map_mul, map_inv, i, e]
  refine SemidirectProduct.ext (congrArg SemidirectProduct.left j :) ?_
  show b'.right = 1 * b.right * 1⁻¹
  rw [inv_one, mul_one, one_mul, r]

theorem isReal {e : Qb →+* ℂ} {ι : ℂˣ →* Weil F k} {j : Weil F k} (h : IsRealMap e ι j) : ComplexEmbedding.IsReal (along e 1 k) :=
  ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => (h.gal a).symm.trans (congrArg e ((IntermediateField.mem_fixingSubgroup_iff _ _).1 j.2 a a.2)))

theorem trace_same (C : St_conj) (hF : F.IsWeil) [NumberField k] [∀ i, NumberField (E i)] {m : ℕ} {r : Form F k E n →* U m} (hr : IsContinuous r)
    {a : LGroup k E n} (one : a.right = 1) (b b' : Form F k E n) (e : galois b' = a * galois b * a⁻¹) (S : Same b.right b'.right) :
    (r b').val.trace = (r b).val.trace := by
  have i : galois b = galois (⟨b.left, b'.right⟩ : Form F k E n) := SemidirectProduct.ext rfl (Subtype.ext S.1)
  rw [i] at e
  refine (congrArg (fun x => (r x).val.trace) (move one e rfl)).trans ?_
  show (r _).val.trace = _
  rw [map_mul, map_mul, map_inv, Lift.trace_conj]
  exact (C F hF k s E n m r hr _ _ _ S).symm
end

variable (S : LocalWeilMapsAgree) {F : Candidate} (hF : F.IsWeil) {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)}
include hF

theorem nonempty (P : Places) (H : LocalParameters F k f) : Nonempty (Parameters F k f) := by
  obtain ⟨-, -, -, pf, pi⟩ := (P.2 F hF).2 k
  choose ι hι using fun v : AutomorphicTensorProduct.Pl k => (pf _ (ptV k v).max).1
  choose l hl using fun v : AutomorphicTensorProduct.Pl k => (H.fin _ (ptV k v).max).1 _ (hι v)
  choose e he using fun w : InfinitePlace k => Transfer.Inf.lift w.embedding
  choose c hc using fun w : InfinitePlace k => (H.inf (e w)).1
  choose j hj using fun w : RP k => ((pi (e w.1)).2 _ (hc w.1).2).2.1 (by rw [he]; exact InfinitePlace.isReal_iff.1 w.2)
  choose J hJ using fun w : RP k => ((H.inf (e w.1)).2 _ (hc w.1)).1 _ (hj w)
  exact ⟨⟨l, fun v => (hl v).1, e, he, c, hc, J, fun w => (hJ w).1⟩⟩

include S

theorem localParameters (P : Places) (G : Lift.LocalParameters k f) : LocalParameters F k f where
  fin Q hQ := by
    refine ⟨fun ι hι => ?_, fun l l' h h' e => ?_⟩
    · obtain ⟨φ, hφ⟩ := (G.fin Q hQ).1
      obtain ⟨l, rfl, e⟩ := exists_over φ (ι.comp (MonoidHom.fst _ _)) fun g => Subtype.ext ((hι.gal g.1).trans (hφ g).1.symm)
      have e' (g) : (l g).right = ι g.1 := DFunLike.congr_fun e g
      exact ⟨l, ⟨hφ, ι, hι, e'⟩, e'⟩
    · obtain ⟨a, one, c⟩ := Lift.fin_conj Lift.s_unitary h.1 h'.1
      exact ⟨inl a.left, rfl, fun g => move one (c g) (e g)⟩
  inf e := by
    refine ⟨?_, fun l h => ⟨fun j hj => ?_, fun l' h' => ?_⟩⟩
    · obtain ⟨ι, hι, -⟩ := (((P.2 F hF).2 k).2.2.2.2 e).1
      obtain ⟨φ, hφ⟩ := (G.inf e).1
      obtain ⟨l, rfl, rfl⟩ := exists_over φ ι fun u => (Subtype.ext (IsInfMap.gal hι u)).trans (hφ u).1.symm
      exact ⟨l, hφ, hι⟩
    · obtain ⟨J, hJ⟩ := ((G.inf e).2 _ h.1).2.1 (isReal hj)
      have i : J = galois (⟨J.left, j⟩ : L F k f) :=
        SemidirectProduct.ext rfl (Subtype.ext (AlgEquiv.ext fun a => e.injective ((hJ.2.1 a).trans (hj.gal a).symm)))
      rw [i] at hJ
      exact ⟨⟨J.left, j⟩, ⟨hJ, hj⟩, rfl⟩
    · obtain ⟨a, one, c⟩ := Lift.inf_conj Lift.s_unitary h.1 h'.1
      exact ⟨inl a.left, rfl, fun u => move one (c u) (DFunLike.congr_fun (((S F hF k).2.2 e _ _).1 h.2 h'.2) u)⟩
  real e l l' J J' h h' j := by
    obtain ⟨a, one, c, c'⟩ := Lift.real_conj Lift.s_unitary h.1 h'.1
    exact ⟨inl a.left, rfl, move one c j, fun u => move one (c' u) (DFunLike.congr_fun (((S F hF k).2.2 e _ _).1 h.2.inf h'.2.inf) u)⟩

theorem isLift (C : St_conj) {D : Datum} (B : Base D) {Φ : Grp D k →* L F k f} {m : ℕ} {r : L F k f →* U m} {ρ : D.Z → LocalLanglandsTheory.Mat m} {Y : Isob k}
    (h : IsGlobal D Φ) (hr : IsContinuous r) (e : ∀ z : Grp D k, ρ z = (r (Φ z)).val) (c : Compatible Y D ρ) : IsLift (fun a => (r a).val) Y where
  fin P l g hP hl := by
    obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
    obtain ⟨l₀, h₀, z⟩ := h.1.fin p x
    obtain ⟨z, z1, z2⟩ := z g
    obtain ⟨a, one, d⟩ := Lift.fin_conj Lift.s_unitary h₀ hl.1
    obtain ⟨ι, hι, w⟩ := h.2.fin p x
    obtain ⟨ι', hι', w'⟩ := hl.2
    have t := (S F hF k).2.1 _ ι ι' hP hι hι' g.1
    rw [← w g.1 g.2 z z1, ← w' g] at t
    refine (trace_same C hF hr one (Φ z) (l g) ((d g).trans (by rw [z2]; rfl)) t).trans ?_
    rw [← e, z1, FunctorialOperations.characterAt_tempered _ _ _ c.temperedFin]
    exact c.fin p x g.2 g.1 g.1.2
  complex ε l u hl := by
    obtain ⟨x, rfl⟩ := B.weil.embOnto ε
    obtain ⟨l₀, h₀, z, -⟩ := h.1.inf x
    obtain ⟨z, z1, z2⟩ := z u
    obtain ⟨a, one, d⟩ := Lift.inf_conj Lift.s_unitary h₀ hl.1
    obtain ⟨ι, hι, w, -⟩ := h.2.inf x
    have t : (Φ z).right = (l u).right := (w u z z1).trans (DFunLike.congr_fun (((S F hF k).2.2 _ _ _).1 hι hl.2) u)
    refine (trace_same C hF hr one (Φ z) (l u) ((d u).trans (by rw [z2]; rfl)) (by rw [t]; exact ⟨rfl, fun _ _ _ _ => rfl⟩)).trans ?_
    rw [← e, z1, FunctorialityConsequences.along_one]
    exact c.complex x u
  real ε l J u hl := by
    obtain ⟨x, rfl⟩ := B.weil.embOnto ε
    have mem : x⁻¹ * D.j * x ∈ (Gal k).comap D.gal := by
      rw [Subgroup.mem_comap, FunctorialityConsequences.conj_eq D x _ hl.1.2.1]
      exact (galois J).right.2
    obtain ⟨j, hj⟩ : ∃ j : Grp D k, (j : D.Z) = x⁻¹ * D.j * x := ⟨⟨_, mem⟩, rfl⟩
    obtain ⟨l₀, -, z, h₀⟩ := h.1.inf x
    obtain ⟨z, z1, z2⟩ := z u
    obtain ⟨a, one, d, d'⟩ := Lift.real_conj Lift.s_unitary (h₀ j hj) hl.1
    obtain ⟨ι, -, w, w'⟩ := h.2.inf x
    have t := ((S F hF k).2.2 _ _ _).2 _ _ (w' j hj) hl.2 u
    rw [← w u z z1, ← map_mul (rightHom.comp Φ)] at t
    refine (trace_same C hF hr one (Φ (j * z)) (J * l u) ?_ t).trans ?_
    · rw [map_mul Φ, map_mul, map_mul, d, show galois (l u) = _ from d' u, z2, MonoidHom.comp_apply, MonoidHom.comp_apply]
      group
    · rw [← e, FunctorialityConsequences.along_one, ← c.real x u ((Transfer.Global.mem B _).2 mem), Subgroup.coe_mul, hj, z1]
      congr 2
      group

end Core

theorem s_core (H : Inputs) (P : Places) (S : LocalWeilMapsAgree) (C : St_conj) : St_core := by
  intro F hF k _ s E _ f hf
  have G := Core.localParameters S hF P (H.lifts.2 k s E f hf).1
  obtain ⟨l⟩ := Core.nonempty hF P G
  refine ⟨G, ⟨l⟩, fun m R Y Y' h h' => FunctorialOperations.eq_of_characterAt fun v σ hσ c => ?_, fun D hD => ⟨fun w hw => ?_, fun Φ m r ρ Y h hr e => ?_⟩⟩
  · exact (h.fin _ _ (⟨σ, hσ⟩, c) (ptV k v).max (l.isFin v)).symm.trans (h'.fin _ _ (⟨σ, hσ⟩, c) (ptV k v).max (l.isFin v))
  · obtain ⟨φ, hφ⟩ := Transfer.Global.exists_global (Pairs.base hD) (localGlobal.2 D hD).1 hf
    obtain ⟨Φ, rfl, rfl⟩ := Core.exists_over φ w fun z => Subtype.ext ((hw.gal z).trans (hφ.galois z).symm)
    exact ⟨Φ, ⟨hφ, hw⟩, fun _ => rfl⟩
  · have c : Continuous fun z => ((Φ z).left, (Φ z).right) := h.1.cont.prodMk h.2.cont
    exact ⟨Transfer.Global.isRep (Pairs.base hD) (r := r.comp Φ) (Continuous.comp hr c :) e, Core.isLift S hF C (Pairs.base hD) h hr e⟩

end SectionsAndComplements.Close.WeilForm
