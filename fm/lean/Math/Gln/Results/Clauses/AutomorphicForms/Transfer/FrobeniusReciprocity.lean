import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.LocalFactorInductivity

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

theorem mem_placesOver₈ {v w} : w ∈ ov h v ↔ PlaceLiesOver₆ h v w := LocalLanglandsCorrespondence.CharacterInduction.ovF.symm

theorem IsInduction.linv (a : IsInduction h B A) (v s) : localLFactorInv A v s = ∏ w ∈ ov h v, localLFactorInv B w s :=
  let ⟨_, _, _, H⟩ := SolubleTowers.Cv.localFactorInductivity_holds k K h
  (congrArg (ParameterLFactorInv · s) (a.fin v)).trans ((H _ _ v (Grand.dim B)).2 s).1

theorem IsInduction.eps (a : IsInduction h B A) (v s) : localEpsilonFactor A v s = ∏ w ∈ ov h v, localLambdaFactor (ptV k v) (ptV K w) ^ AutomorphicTensorProduct.rank B * localEpsilonFactor B w s := by
  rw [localEpsilonFactor, a.fin, SolubleTowers.LocalFactorInductivity₂.eps_eq, SolubleTowers.LocalFactorInductivity₂.indFin_eq, SolubleTowers.LocalFactorInductivity₂.eps_sum]
  refine Finset.prod_congr rfl fun w o => (E.epsilon_induceParameter _root_.ClassFieldsTheory.deligne41 LocalCoefficients.wlf.psi (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator o) _ s).trans ?_
  rw [Grand.dim]
  rfl

theorem regroup {α β : Type} (f : α → β) (S : β → Finset α) (m : ∀ v w, w ∈ S v ↔ f w = v) {F : α → ℂ} {z : ℂ} (p : HasProd F z) : HasProd (fun v => ∏ w ∈ S v, F w) z :=
  HasProd.sigma (f := fun q : Σ v, {w // f w = v} => F q.2.1) ((Equiv.sigmaFiberEquiv f).hasProd_iff.2 p) fun v =>
    (Equiv.subtypeEquivRight (m v)).hasProd_iff.1 ((S v).hasProd F)

theorem IsInduction.hasProd (a : IsInduction h B A) {s z : ℂ} (p : HasProd (fun w => (LocalLanglandsTheory.localLFactorInv B w s)⁻¹) z) : HasProd (fun v => (LocalLanglandsTheory.localLFactorInv A v s)⁻¹) z := by
  have und (v w) : w ∈ ov h v ↔ AutomorphicTensorProduct.und h w = v := mem_placesOver₈.trans
    ⟨fun o => IsDedekindDomain.HeightOneSpectrum.ext ((BaseChangeAndInduction.below_spec _ w).trans o), fun e => e ▸ (BaseChangeAndInduction.below_spec _ w).symm⟩
  simp only [a.linv, ← Finset.prod_inv_distrib]
  exact regroup _ _ und p

theorem inductivity (J : St_inf) (G : LanglandsGroup) (ai : Induction) (H : GrandRiemannWithPoles) (R : GrandRiemannIsobaric) : InductivityOfLAndEpsilon := fun k K _ _ h B A a => by
  obtain ⟨sh, ep⟩ := (J.2 k K h A B).2.2 a
  have li : inverseArchimedeanLFactor A = inverseArchimedeanLFactor B := funext fun s => by rw [← ((s_arch s_gamma compatibilityPrerequisites_holds k).2 A).2.2.2.2, ← ((s_arch s_gamma compatibilityPrerequisites_holds K).2 B).2.2.2.2, sh]
  refine ⟨fun v => ⟨fun _ => mem_placesOver₈, fun s => ⟨a.linv v s, a.eps v s⟩⟩, sh, li, ep, fun u => ?_⟩
  have uA := (((ai k K h B).2 A).2 a).2 u
  obtain ⟨C, η, Λ, c, z⟩ := (H K B u).1
  have c' : Completes (LocalLanglandsTheory.localLFactorInv A) (shifts B) (poles B) C η Λ := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, fun s hs => a.hasProd (c.2.2.2.2.2 s hs)⟩
  have p : poles B = poles A := (H k A uA).2.1 _ _ _ _ _ c' fun s e j => by
    have := z s e
    rw [j] at this
    norm_num at this
  have e : epsilon A = epsilon B := funext fun s =>
    ((((ofInterface G).2.rootNumber k A uA).2.2 _ _ _ _ _ c').2 s).symm.trans ((((ofInterface G).2.rootNumber K B u).2.2 _ _ _ _ _ c).2 s)
  obtain ⟨Ξ, -, x, -⟩ := (R K B u).1.equation
  obtain ⟨C₁, η₁, c₁, n₁, e₁⟩ := (R k A uA).1.conductor
  obtain ⟨C₂, η₂, c₂, -, e₂⟩ := (R K B u).1.conductor
  refine ⟨p.symm, ⟨Ξ, ⟨x.1, x.2.1, fun s hs => ?_⟩, x⟩, e, C₁, c₁, ?_⟩
  · rw [li, ← p]
    exact ⟨(x.2.2 s hs).1, a.hasProd (x.2.2 s hs).2⟩
  · have t (s) := (e₁ s).symm.trans ((congrFun e s).trans (e₂ s))
    have t0 := t (1 / 2)
    have t1 := t (-1 / 2)
    norm_num at t0 t1
    rw [← t0] at t1
    rwa [ofReal_injective (mul_left_cancel₀ (norm_ne_zero_iff.1 (n₁.trans_ne one_ne_zero)) t1)]

theorem projection (a : IsBaseChange h A B') (b : IsInduction h B A') (v) : tensorParameterFinite A A' v = indFin h (tensorParameterFinite B' B) v := by
  rw [tensorParameterFinite, b.fin, SolubleTowers.LocalFactorInductivity₂.indFin_eq, SolubleTowers.LocalFactorInductivity₂.indFin_eq]
  have t (φ : Par (ptV k v)) (S : Finset (AutomorphicTensorProduct.Pl K)) (ψ : AutomorphicTensorProduct.Pl K → Par (ptV k v)) : tenP φ (∑ w ∈ S, ψ w) = ∑ w ∈ S, tenP φ (ψ w) := by
    induction S using Finset.induction_on with
    | empty => simp [tenP]
    | insert w S n ih => rw [Finset.sum_insert n, Finset.sum_insert n, ← ih]; simp [tenP, Multiset.bind_add]
  rw [t]
  refine Finset.sum_congr rfl fun w o => (tensor_induceParameter weil (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator o) _ _).trans ?_
  rw [tensorParameterFinite, a.fin v w (mem_placesOver₈.1 o)]
  rfl

theorem unitary_and_rec_eq_of_weakTensor (G : LanglandsGroup) (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') {Y : Isob k} (w : AutomorphicTensorProduct.IsWeakTensorProduct₂ A A' Y) : AutomorphicTensorProduct.Unit Y ∧ ∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A A' v := by
  obtain ⟨D, hD⟩ := id G
  have b := Pairs.base hD
  have cp := (localGlobal.2 D hD).1 k
  obtain ⟨ρ, hρ⟩ := (b.lawsA k).par A uA
  obtain ⟨ρ', hρ'⟩ := (b.lawsA k).par A' uA'
  obtain ⟨r, hr, e⟩ := (b.reps k).mul _ _ (fun g => (ρ g).trace) (fun g => (ρ' g).trace) ⟨ρ, hρ.2.1, fun _ _ => rfl⟩ ⟨ρ', hρ'.2.1, fun _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ := (b.lawsA k).aut _ r hr
  obtain rfl : Y = Z := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k Y Z ((w.and (((b.lawsA k).ten _ _ _ ρ ρ' r A A' Z hρ hρ' hr e hZ.1).1 hZ)).mono fun _ e => e.1.trans e.2.symm)
  refine ⟨hZ.1, fun v => ?_⟩
  have at' (X : Isob k) : finiteParameterCharacter X (ptV k v).P = boundedParameterCharacter (ptV k v) (finiteParameter (ptV k v) X) := (Small.at_pt (ptV k v) X).2.1
  refine j_tensor (ptV k v) _ _ _ (Pairs.bounded G uA v) (Pairs.bounded G uA' v) (Pairs.bounded G hZ.1 v) fun σ hσ c => ?_
  refine (congrFun₂ (at' Y) σ c).symm.trans (.trans ?_ (congrArg₂ (· * ·) (congrFun₂ (at' A) σ c) (congrFun₂ (at' A') σ c)))
  obtain ⟨p, x, j⟩ := b.weil.onto _ (ptV k v).max
  have hσ' : σ ∈ WW k (D.prime p x) := j ▸ hσ
  rw [← j, ← (cp Y _ r hZ).fin p x c σ hσ', ← (cp A _ ρ hρ).fin p x c σ hσ', ← (cp A' _ ρ' hρ').fin p x c σ hσ']
  exact e _ (Ind.loc_gal b hσ' c).2

theorem reciprocity (F : St_fin) (G : LanglandsGroup) (bc : BaseChange) (ai : Induction) (I' : InductivityOfLAndEpsilon) (P : GrandRiemannPairs) (Q : PolesOfProducts) : Reciprocity := by
  intro k K _ _ h A B' A' B a b
  have key (A : Isob k) (A' : Isob K) (a : IsBaseChange h A A') (Y Z) (y : ∀ w, finiteParameter (ptV K w) Y = tensorParameterFinite A' B w) (z : ∀ v, finiteParameter (ptV k v) Z = tensorParameterFinite A B' v) : IsInduction h Y Z :=
    ((ai k K h Y).2 Z).1.2 ((F k K h Z Y).2.2.2.1 fun v => by rw [z, projection a b, funext y])
  refine ⟨projection a b, fun uA uB => ?_⟩
  have uA' := (((bc k K h A).2 A').2 a).2 uA
  have uB' := (((ai k K h B).2 B').2 b).2 uB
  refine ⟨fun Y Z y z => key A A' a Y Z (unitary_and_rec_eq_of_weakTensor G uA' uB y).2 (unitary_and_rec_eq_of_weakTensor G uA uB' z).2, fun t => ?_, ?_⟩
  · obtain ⟨Y, u, -, y, -, -, n, -⟩ := P K A' B uA' uB
    obtain ⟨Z, -, -, z, -, -, n', -⟩ := P k A B' uA uB'
    rw [← n, ← n', ((I' k K h Y Z (key A A' a Y Z (fun w => (y w).1) fun v => (z v).1)).2.2.2.2 u).1]
  · have d : IsBaseChange h (dualI A) (dualI A') := ((bc k K h _).2 _).1.2 ((compatibilityPrerequisites_holds.inn.wops k K h A A A' A').2 (((bc k K h _).2 _).1.1 a)).2.2.1
    obtain ⟨⟨Y, u, y⟩, n⟩ := Q K _ B (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uA') uB
    obtain ⟨⟨Z, u', z⟩, n'⟩ := Q k _ B' (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uA) uB'
    have e := ((I' k K h Y Z (key _ _ d Y Z (unitary_and_rec_eq_of_weakTensor G (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uA') uB y).2 (unitary_and_rec_eq_of_weakTensor G (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uA) uB' z).2)).2.2.2.2 u).1
    have c (L : Fld) [NumberField L] (X X' : Isob L) : ((dualI X).map fun π => X'.count (normTwist (-((0 : ℝ) * I)) (contragredient π))).sum = ipI X X' := by
      refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => congrArg X'.count ?_))
      rw [ofReal_zero, zero_mul, neg_zero, LFunctionPoles.twist_zero]
      exact LFunctionPoles.dual_dual π
    rw [← c, ← c, ← n Y u y, ← n' Z u' z, e]

theorem ipI_self_eq_one_iff (X : Isob k) : ipI X X = 1 ↔ X.card = 1 := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have le : X.card ≤ ipI X X := by
      have := Multiset.card_nsmul_le_sum (s := X.map fun a => X.count a) (a := 1) fun y m => by
        obtain ⟨π, m', rfl⟩ := Multiset.mem_map.1 m
        exact Multiset.one_le_count_iff_mem.2 m'
      rwa [Multiset.card_map, smul_eq_mul, mul_one] at this
    have : X.card ≠ 0 := fun j => by
      rw [Multiset.card_eq_zero.1 j] at e
      exact zero_ne_one e
    omega
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 e
    simp [ipI]

theorem ipI_singleton_left (π : CF k) (X : Isob k) : ipI {π} X = X.count π := by simp [ipI]
theorem ipI_singleton_right₂ (π : CF k) (X : Isob k) : ipI X {π} = X.count π := by
  induction X using Multiset.induction_on with
  | empty => rfl
  | cons a X ih =>
    rw [Multiset.count_cons, ← ih, ipI, ipI, Multiset.map_cons, Multiset.sum_cons, Multiset.count_singleton, add_comm]
    exact congrArg _ (if_congr eq_comm rfl rfl)

theorem single (R : Isob k → Isob K → Prop) (ex : ∀ A, ∃! B, R A B) (z : R 0 0) (add : ∀ A A' B B', R A B → R A' B' → R (A + A') (B + B'))
    (ne : ∀ A, R A 0 → A = 0) (r : R A B) (c : B.card = 1) : ∃ π, A = {π} := by
  induction A using Multiset.induction_on with
  | empty => simp [(ex 0).unique r z] at c
  | cons π A _ =>
    obtain ⟨X, x, -⟩ := ex {π}
    obtain ⟨Y, y, -⟩ := ex A
    rw [(ex _).unique r (add _ _ _ _ x y), Multiset.card_add] at c
    have : X.card ≠ 0 := fun j => Multiset.singleton_ne_zero π (ne _ (Multiset.card_eq_zero.1 j ▸ x))
    rw [ne A (Multiset.card_eq_zero.1 (by omega : Y.card = 0) ▸ y)]
    exact ⟨π, rfl⟩

theorem cuspidality (bc : BaseChange) (ai : Induction) (R : Reciprocity) : CuspidalityCriterion := fun k K _ _ h => by
  refine ⟨fun A X A' u a x => ?_, fun B X B' u b x => ?_⟩
  · have e := ((R k K h A X A' A' a x).2 u ((((bc k K h A).2 A').2 a).2 u)).2.2
    refine ⟨fun c => ?_, fun ⟨π, j, c⟩ => by rw [← ipI_self_eq_one_iff, ← e, j, ipI_singleton_left, c]⟩
    obtain ⟨π, rfl⟩ := single (IsBaseChange h) (fun A => (bc k K h A).1) .zero (fun _ _ _ _ => .add)
      (fun A a => by_contra fun n => (GlobalCorrespondence₂.rank_pos.2 n).ne (((bc k K h A).2 0).2 a).1) a c
    exact ⟨π, rfl, by rw [← ipI_singleton_left, e, (ipI_self_eq_one_iff _).2 c]⟩
  · have e := ((R k K h B' B' X B x b).2 ((((ai k K h B).2 B').2 b).2 u) u).2.2
    refine ⟨fun c => ?_, fun ⟨π, j, c⟩ => by rw [← ipI_self_eq_one_iff, e, j, ipI_singleton_right₂, c]⟩
    have d : 0 < k.relfinrank K := by
      have := IntermediateField.finrank_bot_mul_relfinrank h
      exact Nat.pos_of_ne_zero fun j => (Module.finrank_pos (R := ℚ) (M := K)).ne' (by rw [← this, j, mul_zero])
    obtain ⟨π, rfl⟩ := single (IsInduction h) (fun A => (ai k K h A).1) .zero (fun _ _ _ _ => .add)
      (fun A a => by_contra fun n => (Nat.mul_pos (GlobalCorrespondence₂.rank_pos.2 n) d).ne (((ai k K h A).2 0).2 a).1) b c
    exact ⟨π, rfl, by rw [← ipI_singleton_right₂, ← e, (ipI_self_eq_one_iff _).2 c]⟩

end MainClauses.ArithmeticGeometry.Transfer
