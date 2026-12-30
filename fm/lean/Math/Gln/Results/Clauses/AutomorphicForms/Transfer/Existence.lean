import Gln.Results.Clauses.AutomorphicForms.Transfer.IntermediateStatements
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Assembly
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open BaseChangeAndInduction (pE ipI cjI twistOrbitSum ov)

variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {A A' : Isob k} {B B' : Isob K}

theorem pE_map_normTwist (A : Isob k) (x : ℝ) (τ) : pE (A.map (normTwist x)) τ = (pE A τ).map fun a => (a.1, a.2 + (x : ℂ)) :=
  (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs π.f x τ) (Multiset.map_bind ..).symm)

theorem bind_shift {α β : Type} (f : α → Multiset β) (x : ℝ) (φ : Multiset (α × ℝ)) :
    ((φ.bind fun a => (f a.1).map fun c => (c, a.2)).map fun a => (a.1, a.2 + x)) = (φ.map fun a => (a.1, a.2 + x)).bind fun a => (f a.1).map fun c => (c, a.2) := by
  simp only [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]

theorem IsBaseChange.zero : IsBaseChange h 0 0 := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem IsBaseChange.add (a : IsBaseChange h A B) (b : IsBaseChange h A' B') : IsBaseChange h (A + A') (B + B') where
  fin v w o := (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.fin v w o) (b.fin v w o)).trans
    ((Multiset.add_bind ..).symm.trans (congrArg (resP _ _ _) (Multiset.add_bind ..).symm)))
  real v w o := (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.real v w o) (b.real v w o)).trans (Multiset.add_bind ..).symm)
  complex τ := (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.complex τ) (b.complex τ)).trans (Multiset.add_bind ..).symm)

theorem IsBaseChange.twist (a : IsBaseChange h A B) (x : ℝ) : IsBaseChange h (A.map (normTwist x)) (B.map (normTwist x)) where
  fin v w o := by
    rw [(Grand.shift_twist B x).1, (Grand.shift_twist A x).1, a.fin v w o]
    exact bind_shift (restrictIndecomposable _ _ _) x _
  real v w o := by rw [(Grand.shift_twist B x).2.1, (Grand.shift_twist A x).2.1, a.real v w o]
  complex τ := by rw [pE_map_normTwist, pE_map_normTwist, a.complex]

theorem IsInduction.zero : IsInduction h 0 0 :=
  ⟨fun _ => (Finset.sum_eq_zero fun _ _ => rfl).symm, fun _ => by simp [realParameter, complexParameter, weilInductionComplexReal], fun _ => (Finset.sum_eq_zero fun _ _ => rfl).symm⟩

theorem IsInduction.add (a : IsInduction h B A) (b : IsInduction h B' A') : IsInduction h (B + B') (A + A') where
  fin v := (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.fin v) (b.fin v)).trans (Finset.sum_add_distrib.symm.trans
    (Finset.sum_congr rfl fun w _ => (Multiset.add_bind ..).symm.trans (congrArg (indP _ _ _) (Multiset.add_bind ..).symm))))
  real v := by
    refine (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.real v) (b.real v)).trans ?_)
    simp only [realParameter, complexParameter, weilInductionComplexReal, Multiset.add_bind, Finset.sum_add_distrib]
    abel
  complex τ := by
    refine (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.complex τ) (b.complex τ)).trans ?_)
    simp only [pE, Multiset.add_bind, Finset.sum_add_distrib]

theorem multiset_map_finset_sum₃ {ι α β : Type} (S : Finset ι) (F : ι → Multiset α) (f : α → β) : (∑ i ∈ S, F i).map f = ∑ i ∈ S, (F i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) F S

theorem IsInduction.twist (a : IsInduction h B A) (x : ℝ) : IsInduction h (B.map (normTwist x)) (A.map (normTwist x)) where
  fin v := by
    rw [(Grand.shift_twist A x).1, a.fin v]
    refine (multiset_map_finset_sum₃ ..).trans (Finset.sum_congr rfl fun w _ => ?_)
    exact (bind_shift (induceIndecomposable _ _ _) x _).trans (congrArg (indP _ _ _) ((Grand.shift_twist B x).1 w).symm)
  real v := by
    rw [(Grand.shift_twist A x).2.1, a.real v, Multiset.map_add, multiset_map_finset_sum₃, multiset_map_finset_sum₃]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ((Grand.shift_twist B x).2.1 w).symm) (Finset.sum_congr rfl fun w _ => ?_)
    rw [(Grand.shift_twist B x).2.2]
    simp [weilInductionComplexReal, Multiset.map_bind, Multiset.bind_map]
  complex τ := by
    rw [pE_map_normTwist, a.complex, multiset_map_finset_sum₃]
    simp only [pE_map_normTwist]

theorem all_sums (R : Isob k → Isob K → Prop) (z : R 0 0) (add : ∀ A A' B B', R A B → R A' B' → R (A + A') (B + B'))
    (tw : ∀ A B (x : ℝ), R A B → R (A.map (normTwist x)) (B.map (normTwist x))) (un : ∀ A, AutomorphicTensorProduct.Unit A → ∃ B, AutomorphicTensorProduct.Unit B ∧ R A B) (A) : ∃ B, R A B := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, z⟩
  | cons π A ih =>
    obtain ⟨B, r⟩ := ih
    obtain ⟨π₀, x, u, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
    have e' : π = normTwist x (cf π₀ π.2) := congrArg (cf · π.2) e
    obtain ⟨X, -, s⟩ := un {cf π₀ π.2} (Pairs.unit u)
    have := add _ _ _ _ (tw _ _ x s) r
    rw [Multiset.map_singleton, ← e', Multiset.singleton_add] at this
    exact ⟨_, this⟩

theorem tempered (G : LanglandsGroup) (u : AutomorphicTensorProduct.Unit A) : TemperedFin A :=
  G.elim fun D h => (((localGlobal.2 D h).2.1 k).1 A u).choose_spec.2.temperedFin

variable (F : St_fin) (J : St_inf)
include F J

theorem baseChange (G : LanglandsGroup) : BaseChange := fun k K _ _ h A => by
  have un (A : Isob k) (u : AutomorphicTensorProduct.Unit A) : ∃ B, AutomorphicTensorProduct.Unit B ∧ IsBaseChange h A B :=
    let ⟨B, u', a, b⟩ := (ofInterface G).2.baseChange k K h A u
    ⟨B, u', (F k K h A B).1 (tempered G u) (tempered G u') a, ((J.2 k K h A B).1 b).1, ((J.2 k K h A B).1 b).2⟩
  have w (B) (b : IsBaseChange h A B) : AutomorphicTensorProduct.WBC h A B := (F k K h A B).2.2.1 b.fin
  have one (B B') (b : AutomorphicTensorProduct.WBC h A B) (b' : AutomorphicTensorProduct.WBC h A B') : B = B' := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn K B B' ((b.and b').mono fun _ e => e.1.trans e.2.symm)
  obtain ⟨B₀, b₀⟩ := all_sums (IsBaseChange h) .zero (fun _ _ _ _ => .add) (fun _ _ x a => a.twist x) un A
  refine ⟨⟨B₀, b₀, fun B b => one _ _ (w B b) (w _ b₀)⟩, fun B => ⟨⟨w B, fun b => one _ _ (w _ b₀) b ▸ b₀⟩, fun b => ⟨((compatibilityPrerequisites_holds.inn.wops k K h A A B B).2 (w B b)).2.1, fun u => ?_⟩⟩⟩
  obtain ⟨X, u', c⟩ := un A u
  exact one _ _ (w _ c) (w B b) ▸ u'

theorem induction (G : LanglandsGroup) : Induction := fun k K _ _ h B => by
  have un (B : Isob K) (u : AutomorphicTensorProduct.Unit B) : ∃ A, AutomorphicTensorProduct.Unit A ∧ IsInduction h B A :=
    let ⟨A, u', a, b⟩ := (ofInterface G).2.induction k K h B u
    ⟨A, u', (F k K h A B).2.1 (tempered G u') (tempered G u) a, ((J.2 k K h A B).2.1 b).1, ((J.2 k K h A B).2.1 b).2⟩
  have w (A) (b : IsInduction h B A) : AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A := (F k K h A B).2.2.2.1 b.fin
  have one (A A') (b : AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A) (b' : AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A') : A = A' := (F k K h A B).2.2.2.2 A' b b'
  obtain ⟨A₀, b₀⟩ := all_sums (IsInduction h) .zero (fun _ _ _ _ => .add) (fun _ _ x a => a.twist x) un B
  refine ⟨⟨A₀, b₀, fun A b => one _ _ (w A b) (w _ b₀)⟩, fun A => ⟨⟨w A, fun b => one _ _ (w _ b₀) b ▸ b₀⟩, fun b => ⟨((compatibilityPrerequisites_holds.inn.wops k K h A A B B).1 (w A b)).2.1, fun u => ?_⟩⟩⟩
  obtain ⟨X, u', c⟩ := un B u
  exact one _ _ (w _ c) (w A b) ▸ u'

open LocalLanglandsTheory.Tr
variable {D : Datum} (b : Base D) {n m : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n} {r : D.Z → LocalLanglandsTheory.Mat m}
include b

theorem of_res (cA : Compatible A D ρ) (cB : Compatible B D ρ) : IsBaseChange h A B := by
  have i := (J.2 k K h A B).1 fun e u => by
    obtain ⟨x, rfl⟩ := b.weil.embOnto e
    rw [along_one, along_one]
    refine ⟨by rw [← cB.complex, cA.complex], fun re => ?_⟩
    have h' := (b.weil.real K (inc K) x).2 re
    rw [← cB.real x u h', cA.real x u (H_sub b h h')]
  refine ⟨(F k K h A B).1 cA.temperedFin cB.temperedFin fun P c σ hσ => ?_, i.1, i.2⟩
  by_cases hP : P.IsMaximal
  · obtain ⟨p, x, rfl⟩ := b.weil.onto P hP
    rw [← cB.fin p x c σ hσ, cA.fin p x c σ ((Ind.mem_sub h hP σ).1 hσ).1]
  · rw [finiteParameterCharacter_of_not_isMaximal _ hP, finiteParameterCharacter_of_not_isMaximal _ hP]

theorem of_ind (cA : Compatible A D ρ) (cB : Compatible B D r) {y : Emb k K → D.Z} (hy : ∀ t, D.gal (y t) = t.out)
    (e : ∀ g, D.H (inc k) g → (ρ g).trace = ∑ᶠ t, if D.H (inc K) ((y t)⁻¹ * g * y t) then (r ((y t)⁻¹ * g * y t)).trace else 0) : IsInduction h B A := by
  refine ((induction F J ⟨D, b.laws⟩ k K h B).2 A).1.2 ((F k K h A B).2.2.2.1 ((F k K h A B).2.1 cA.temperedFin cB.temperedFin fun P c σ hσ => ?_))
  by_cases hP : P.IsMaximal
  · obtain ⟨p, x, rfl⟩ := b.weil.onto P hP
    rw [← cA.fin p x c σ hσ, e _ (Ind.loc_gal b hσ c).2]
    refine finsum_congr fun t => ?_
    have mk := (Ind.mackey h hP (Ind.max_smul b.weil _ hP) t.out.2 σ).1
    have hH : D.H (inc K) ((y t)⁻¹ * D.loc p x σ c * y t) ↔ (t.out : GQ)⁻¹ * σ * t.out ∈ Gal K := by
      rw [((b.bridge K).2 D).1, map_mul, map_mul, map_inv, hy, (Ind.loc_gal b hσ c).1]
    have hP' : D.prime p (x * y t) = (t.out : GQ)⁻¹ • D.prime p x := by rw [b.weil.move, hy]
    by_cases j : (t.out : GQ)⁻¹ * σ * t.out ∈ Gal K
    · rw [if_pos (hH.2 j), ← b.weil.conjugation₂, hy, ← hP']
      exact cB.fin p _ c _ (by rw [hP']; exact mk.2 ⟨hσ, j⟩)
    · rw [if_neg fun h' => j (hH.1 h'), finiteParameterCharacter_eq_zero_of_notMem _ fun h' => j (mk.1 h').2]
  · rw [finiteParameterCharacter_of_not_isMaximal _ hP]
    refine (finsum_eq_zero_of_forall_eq_zero fun t => finiteParameterCharacter_of_not_isMaximal _ (fun j => hP ?_) _ _).symm
    have := Ind.max_smul b.weil (t.out : GQ) j
    rwa [smul_inv_smul] at this

omit F J in
theorem isRep_res (h : k ≤ K) (hρ : D.IsRep (inc k) ρ) : D.IsRep (inc K) ρ :=
  ⟨hρ.one, fun g g' a c => hρ.mul g g' (H_sub b h a) (H_sub b h c), fun g a => hρ.unitary g (H_sub b h a), hρ.cont.mono fun _ a => H_sub b h a⟩

theorem onTheGroup : TransferOnLanglandsGroup D := fun k K _ _ h A B n ρ uA uB hρ cA => by
  have C := (localGlobal.2 D b.laws).2.1
  refine ⟨⟨fun a => ?_, of_res F J b cA⟩, fun m r y hr cB hy => ⟨fun a => ?_, of_ind F J b cA cB hy⟩⟩
  · obtain ⟨X, ⟨-, c⟩, -⟩ := ((C K).2 _ ρ (isRep_res b h hρ)).1
    exact (baseChange F J ⟨D, b.laws⟩ k K h A).1.unique (of_res F J b cA c) a ▸ c
  · haveI : Finite (Emb k K) := Ind.finite_emb
    letI := Fintype.ofFinite (Emb k K)
    have bk := ((b.bridge k).2 D).1
    have bK := ((b.bridge K).2 D).1
    obtain ⟨R, hR, e⟩ := (b.reps k).ind K (inc K) (Emb k K) y m (fun g => (r g).trace) (b.weil.isOpen K (inc K))
      (fun g => H_sub b h) (fun t => (bk _).2 (by rw [hy]; exact t.out.2))
      (fun g hg => by
        have key : ∀ t : Emb k K, D.H (inc K) ((y t)⁻¹ * g) ↔ t = ((⟨D.gal g, (bk g).1 hg⟩ : Gal k) : Emb k K) := fun t => by
          rw [bK, map_mul, map_inv, hy]
          conv_rhs => rw [← QuotientGroup.out_eq' t, QuotientGroup.eq, Subgroup.mem_subgroupOf]
          rfl
        exact ⟨_, (key _).2 rfl, fun t ht => (key t).1 ht⟩) ⟨r, hr, fun _ _ => rfl⟩
    simp only [← finsum_eq_sum_of_fintype] at e
    obtain ⟨X, ⟨-, c⟩, -⟩ := ((C k).2 _ R hR).1
    obtain rfl := (induction F J ⟨D, b.laws⟩ k K h B).1.unique (of_ind F J b c cB hy e) a
    exact fun g hg => ((((C k).2 _ ρ hρ).2 X uA cA).2 _ R hR c g hg).trans (e g hg)

end MainClauses.ArithmeticGeometry.Transfer
