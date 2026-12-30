import Gln.Results.AllFields.Covers.CharacterOfSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI dualI)
open Transfer (Grp IsBaseChange IsInduction)
open MainClauses.ArithmeticGeometry.Param (Iso)
open MainClauses.ArithmeticGeometry.AllSums.Core

variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ} {pos : D.Z → ℝ} {χ : Isob k →+ (D.Z → ℂ)}

theorem IsCharacter.eq_iff (C : IsCharacter D pos k χ) (G : Given D pos) {Y Y₀ : Isob k} {r : Rep D k n} (p : IsParameter Y r) {κ : Type} [Fintype κ] [DecidableEq κ] {F : D.Z → Matrix κ κ ℂ}
    (o : Polar ((Gal k).comap D.gal) pos F) (t : ∀ z ∈ (Gal k).comap D.gal, χ Y₀ z = (F z).trace) : Y = Y₀ ↔ Iso (mat r) F := by
  have e := ((C.iff _ _ _).1 p).2
  refine .trans ⟨fun j z m => (e z).symm.trans (j ▸ t z m), fun j => C.inj (funext fun z => ?_)⟩ ((G.1.1 _ _ _ _ _ _ G.2.2.2.1.add (C.polar _ _ p.1)).iso _ o).symm
  by_cases m : z ∈ (Gal k).comap D.gal
  · rw [e, j z m, t z m]
  · rw [C.off _ _ m, C.off _ _ m]

theorem Additive.inv {G : Type} [Group G] {pos : G → ℝ} (h : Additive pos) (g) : pos g⁻¹ = -pos g := by
  have a := h 1 1
  have b := h g g⁻¹
  rw [mul_one] at a
  rw [mul_inv_cancel] at b
  linarith

theorem operations (G : Given D pos) : Operations D k := fun n m l A B Y ρ τ r a b y => by
  obtain ⟨⟨χ, C⟩, J⟩ := G.2.2.2.2 k
  have O := globalCorrespondence.2.2 D G.2.2.1 k
  have add := G.2.2.2.1.add
  have ea := ((C.iff _ _ _).1 a).2
  have eb := ((C.iff _ _ _).1 b).2
  have L := G.1.1 _ _ (Fin m) _ _ _ add (C.polar _ _ a.1)
  have du : ∀ A : Isob k, ∀ z, χ (dualI A) z = χ A z⁻¹ := by
    refine induct _ (fun A A' p p' z => ?_) (fun A x p z => ?_) fun A u z => ?_
    · rw [show dualI (A + A') = dualI A + dualI A' from Multiset.map_add .., map_add, map_add, Pi.add_apply, Pi.add_apply, p, p']
    · have : dualI (A.map (normTwist x)) = (dualI A).map (normTwist (-x : ℝ)) :=
        (Multiset.map_map ..).trans (.trans (Multiset.map_congr rfl fun π _ => (Growth.dual_twist x π).trans (by rw [ofReal_neg]; rfl)) (Multiset.map_map ..).symm)
      rw [this, C.twist, C.twist, p, add.inv, neg_mul, mul_neg]
    · obtain ⟨s, p⟩ := exists_unitary O u rfl
      obtain ⟨s', p'⟩ := exists_unitary O (O.operations _ _ _ _ _ _ _ _ _ p p p).2.2.2.2.1 rfl
      rw [C.unitary _ _ _ p, C.unitary _ _ _ p', ((O.operations _ _ _ _ _ _ _ _ _ p p p').2.1.1 rfl).character, trace_transpose]
  have half (X : Isob k) (un : ∀ A, AutomorphicTensorProduct.Unit A → ∃ Z, ∀ z, χ Z z = χ A z * χ X z) : ∀ A, ∃ Z, ∀ z, χ Z z = χ A z * χ X z :=
    induct _ (fun A A' ⟨Z, p⟩ ⟨Z', p'⟩ => ⟨Z + Z', fun z => by rw [map_add, map_add, Pi.add_apply, Pi.add_apply, p, p', add_mul]⟩)
      (fun A x ⟨Z, p⟩ => ⟨Z.map (normTwist x), fun z => by rw [C.twist, C.twist, p, mul_assoc]⟩) un
  obtain ⟨Z, e⟩ := half B (fun X u => (half X (fun X' u' => by
    obtain ⟨s, p⟩ := exists_unitary O u rfl
    obtain ⟨s', p'⟩ := exists_unitary O u' rfl
    obtain ⟨Z, ⟨v, w⟩, -⟩ := (O.operations _ _ _ _ _ _ _ _ _ p' p p).2.2.2.2.2
    obtain ⟨t, q⟩ := exists_unitary O v rfl
    exact ⟨Z, fun z => by rw [C.unitary _ _ _ p, C.unitary _ _ _ p', C.unitary _ _ _ q, ((O.operations _ _ _ _ _ _ _ _ _ p' p q).2.2.1.1 w).character, trace_kronecker]⟩) B).imp
      fun _ j z => (j z).trans (mul_comm ..)) A
  have w : AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Z := by
    obtain ⟨f, hf⟩ := (J (AutomorphicTensorProduct.rank Z)).sums
    obtain ⟨t, ht⟩ := Quot.exists_rep (f ⟨Z, rfl⟩)
    have q := (hf ⟨Z, rfl⟩ t).1 ht.symm
    filter_upwards [(((J _).frobenius _ _).1 a).2, (((J _).frobenius _ _).1 b).2, (((J _).frobenius _ _).1 q).2] with v a' b' q'
    refine LocalLanglandsTheory.Dict.unr_inj (Pairs.base G.2.2.1).weil q' fun p x σ j c s => ?_
    rw [← ((C.iff _ _ _).1 q).2, e, ea, eb, a' p x σ j c s, b' p x σ j c s, AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
    refine congrArg _ (Multiset.map_congr rfl fun α _ => ?_)
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun β _ => (mul_pow ..).symm)
  have one (Y) (j : AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y) : Y = Z := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k Y Z ((j.and w).mono fun _ e => e.1.trans e.2.symm)
  exact ⟨C.eq_iff G y (L.sum _ (C.polar _ _ b.1)) fun z _ => by rw [map_add, Pi.add_apply, ea, eb, Param.character_sum],
    C.eq_iff G y L.dual fun z _ => by rw [du, ea, trace_transpose],
    .trans ⟨one Y, fun j => j ▸ w⟩ (C.eq_iff G y (L.tensor _ (C.polar _ _ b.1)) fun z _ => by rw [e, ea, eb, trace_kronecker]), Z, w, one⟩

theorem extensions (G : Given D pos) : Extensions D k := fun K _ h n m A B ρ τ a b => by
  obtain ⟨⟨χ, C⟩, -⟩ := G.2.2.2.2 k
  obtain ⟨⟨ψ, E⟩, -⟩ := G.2.2.2.2 K
  have O := globalCorrespondence.2.2 D G.2.2.1 k
  have O' := globalCorrespondence.2.2 D G.2.2.1 K
  obtain ⟨-, -, bc, ai, -⟩ := transfers_holds
  have add := G.2.2.2.1.add
  have ea := ((C.iff _ _ _).1 a).2
  have eb := ((E.iff _ _ _).1 b).2
  have le : (Gal K).comap D.gal ≤ (Gal k).comap D.gal := Subgroup.comap_mono (CharactersWithLocalConditions.Gal_anti h)
  refine ⟨?_, fun y hy => ?_⟩
  · obtain ⟨X, x, e⟩ := Transfer.all_sums (fun A X => IsBaseChange h A X ∧ ∀ z : Grp D K, ψ X z = χ A z) ⟨.zero, fun z => by rw [map_zero, map_zero]⟩
      (fun _ _ _ _ p q => ⟨p.1.add q.1, fun z => by rw [map_add, map_add, Pi.add_apply, Pi.add_apply, p.2, q.2]⟩)
      (fun _ _ t p => ⟨p.1.twist t, fun z => by rw [C.twist, E.twist, p.2]⟩) (fun A u => by
        obtain ⟨X, x, -⟩ := (bc k K h A).1
        have u' := (((bc k K h A).2 X).2 x).2 u
        obtain ⟨s, p⟩ := exists_unitary O u rfl
        obtain ⟨s', p'⟩ := exists_unitary O' u' rfl
        exact ⟨X, u', x, fun z => by rw [C.unitary _ _ _ p, E.unitary _ _ _ p']; exact (((O.extensions K h).2 _ _ _ _ _ _ p p').1.1 x).character z⟩) A
    refine .trans ⟨fun j z _ => ?_, fun j => ?_⟩ ((G.1.1 _ _ _ _ _ _ (fun g g' => add g.1 g'.1) ((G.1.1 _ _ Unit _ _ _ add (E.polar _ _ b.1)).restrict _ le_rfl)).iso _
      ((G.1.1 _ _ Unit _ _ _ add (C.polar _ _ a.1)).restrict _ le)).symm
    · rw [← ea, ← eb, ← e, (bc k K h A).1.unique j x]
    · obtain rfl : B = X := E.inj (funext fun z => by
        by_cases c : z ∈ (Gal K).comap D.gal
        · exact (eb z).trans ((j ⟨z, c⟩ trivial).trans ((ea z).symm.trans (e ⟨z, c⟩).symm))
        · rw [E.off _ _ c, E.off _ _ c])
      exact x
  have tr {d} (F : D.Z → LocalLanglandsTheory.Mat d) (z) : (of fun a b : Emb k K × Fin d => F ((y a.1)⁻¹ * z * y b.1) a.2 b.2).trace = ∑ t, (F ((y t)⁻¹ * z * y t)).trace :=
    Fintype.sum_prod_type' fun t i => F ((y t)⁻¹ * z * y t) i i
  obtain ⟨X, x, e⟩ := Transfer.all_sums (fun B X => IsInduction h B X ∧ ∀ z, χ X z = ∑ t, ψ B ((y t)⁻¹ * z * y t)) ⟨.zero, fun z => by simp⟩
    (fun _ _ _ _ p q => ⟨p.1.add q.1, fun z => by simp only [map_add, Pi.add_apply, p.2, q.2, Finset.sum_add_distrib]⟩)
    (fun _ _ t p => ⟨p.1.twist t, fun z => by
      rw [C.twist, p.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [E.twist, add, add, add.inv, neg_add_cancel_comm]⟩) (fun B u => by
      obtain ⟨X, x, -⟩ := (ai k K h B).1
      have u' := (((ai k K h B).2 X).2 x).2 u
      obtain ⟨s, p⟩ := exists_unitary O u' rfl
      obtain ⟨s', p'⟩ := exists_unitary O' u rfl
      refine ⟨X, u', x, fun z => ?_⟩
      simp only [C.unitary _ _ _ p, E.unitary _ _ _ p']
      exact (((((O.extensions K h).2 _ _ _ _ _ _ p p').2 y hy).1 x).character z).trans (tr _ z)) B
  refine .trans ⟨fun j => (ai k K h B).1.unique j x, fun j => j ▸ x⟩ (C.eq_iff G a ((G.1.1 _ _ _ _ _ _ add (E.polar _ _ b.1)).induced _ y le
    (fun t => by rw [Subgroup.mem_comap, hy]; exact t.out.2) fun g j => ?_) fun z _ => by simp only [e, eb, tr])
  have e (t : Emb k K) : g * y t ∈ (Gal K).comap D.gal ↔ (((⟨D.gal g, j⟩ : Gal k)⁻¹ : Gal k) : Emb k K) = t := by
    rw [Subgroup.mem_comap, map_mul, hy]
    conv_rhs => rw [← QuotientGroup.out_eq' t, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact .of_eq (congrArg (fun s : GQ => s * (t.out : GQ) ∈ Gal K) (_root_.inv_inv (D.gal g)).symm)
  exact ⟨_, (e _).2 rfl, fun t j => ((e t).1 j).symm⟩

theorem s_operations : St_operations := fun _ _ G _ _ => ⟨operations G, extensions G⟩

end MainClauses.ArithmeticGeometry.AllSums
