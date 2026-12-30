import Gln.Results.Clauses.GaloisRepresentations.LGroup.CyclicDescentReduction
import Gln.Results.Clauses.GaloisRepresentations.LGroup.DescentStatement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory Transfer Transfer.Desc
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob twI cf)
open BaseChangeAndInduction (cjI ipI twistOrbitSum)
open MainClauses.ArithmeticGeometry.Lift.UnitaryBrauerNesbitt
namespace Cyc
variable {D : Datum} (H : TransferHypotheses D) {k K : Fld} [NumberField k] [NumberField K] {d : ℕ} {s : GQ} {σ : K ≃+* K} {η : Hecke k} (C : CycExt k K d s σ η)
include H

theorem exists_isBaseChange_ge_of_minimal (g : Galois) (B : Isob K) (U : AutomorphicTensorProduct.Unit B) (b0 : B ≠ 0) (e : cjI σ B = B) (min : ∀ Y : Isob K, cjI σ Y = Y → ∀ π ∈ Y, π ∈ B → B ≤ Y) :
    ∃ Y, (∃ A, IsBaseChange C.le A Y) ∧ B ≤ Y ∧ AutomorphicTensorProduct.rank Y ≤ AutomorphicTensorProduct.rank B := by
  have b := Pairs.base H.laws
  have cp := (localGlobal.2 D H.laws).1
  obtain ⟨⟨A, hA, -⟩, hI⟩ := H.ai k K C.le B
  have uA := ((hI A).2 hA).2 U
  have bc := ((g k K C.le).2.2 (galOver C) _ _ U hA).1
  obtain ⟨j, hj⟩ : ∃ j, (aut C.le).card = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩⟩)
  rw [Finset.sum_congr rfl (g := fun _ => B) fun t ht => fixed_all C e ht, Finset.sum_const, hj] at bc
  obtain ⟨ρ, hρ⟩ := (b.lawsA K).par _ U
  obtain ⟨Q, hQ⟩ := (b.lawsA k).par _ uA
  obtain ⟨m, r, hr, er⟩ := mult b hρ j
  have tr := ((b.lawsA K).inj _ _ _ _ _ _ (GlobalCorrespondence₂.attached_of_compatible b cp hr.1 (res b C.le hQ.2.1) ((H.grp k K C.le _ _ _ Q uA hr.1 hQ.2.1 (cp k _ _ _ hQ)).1.1 bc)) hr).1 rfl
  obtain ⟨τ, hτ⟩ := Multiset.exists_mem_of_ne_zero (s := A) (by
    rintro rfl
    have := (H.bc k K C.le 0).1.unique bc .zero
    rw [succ_nsmul] at this
    exact b0 (add_eq_zero.1 this).2)
  have uτ := Pairs.unit (uA τ hτ)
  obtain ⟨A', eA⟩ := Multiset.exists_cons_of_mem hτ
  obtain ⟨Y, y, -⟩ := (H.bc k K C.le {τ}).1
  obtain ⟨Y', y', -⟩ := (H.bc k K C.le A').1
  have sum : Y + Y' = (j + 1) • B := (H.bc k K C.le A).1.unique (by rw [eA]; exact y.add y') bc
  obtain ⟨rk, uY⟩ := ((H.bc k K C.le {τ}).2 Y).2 y
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero (GlobalCorrespondence₂.rank_pos.1 (rk ▸ GlobalCorrespondence₂.rank_pos.2 (Multiset.singleton_ne_zero τ)))
  have le := min Y (conjugate_eq_of_isBaseChange C g y) π hπ (Multiset.mem_of_mem_nsmul (sum ▸ Multiset.mem_add.2 (.inl hπ)))
  refine ⟨Y, ⟨_, y⟩, le, rk.le.trans ?_⟩
  obtain ⟨B', rfl⟩ := Multiset.le_iff_exists_add.1 le
  obtain ⟨ρ', hρ'⟩ := (b.lawsA K).par B' fun π m => uY uτ π (Multiset.mem_add.2 (.inr m))
  obtain ⟨R, hR⟩ := (b.lawsA k).par _ uτ
  obtain ⟨t, ht, et⟩ := (b.reps K).add _ _ (fun g => (ρ g).trace) (fun g => (ρ' g).trace) ⟨ρ, hρ.2.1, fun _ _ => rfl⟩ ⟨ρ', hρ'.2.1, fun _ _ => rfl⟩
  have tr' := ((b.lawsA K).inj _ _ _ _ _ _ (GlobalCorrespondence₂.attached_of_compatible b cp (uY uτ) (res b C.le hR.2.1) ((H.grp k K C.le _ _ _ R uτ (uY uτ) hR.2.1 (cp k _ _ _ hR)).1.1 y))
    ((b.lawsA K).add _ _ _ ρ ρ' t _ _ hρ hρ' ht et)).1 rfl
  obtain ⟨z, hz⟩ := D.onto s
  let i : Grp D K →* Grp D k := Subgroup.inclusion fun x hx => CharactersWithLocalConditions.Gal_anti C.le hx
  let z' : Grp D k := ⟨z, show D.gal z ∈ Gal k from hz ▸ C.mem⟩
  let cj : Grp D K →* Grp D K :=
    { toFun := fun h => ⟨z⁻¹ * h * z, by
        show D.gal _ ∈ Gal K
        have := (galOver C).2 _ (inv_mem C.mem) _ h.2
        rwa [inv_inv, ← hz, ← map_inv, ← map_mul, ← map_mul] at this⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  refine dim_le i z' cj (fun _ => rfl) (fun y => ?_) (hom_u b hR.2.1) (hom_u b hρ.2.1) (hom_u b hρ'.2.1) (hom_irr b hR.2.1 ((GlobalCorrespondence₂.irr b hR).1 rfl))
    (GlobalCorrespondence₂.rank_pos.2 b0) (fun h => (tr' _ (mem b h)).trans (et _ (mem b h))) fun h => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℂ) ≠ 0) ?_
  · obtain ⟨l, hl⟩ := gen_nat C y.2
    refine ⟨l, ⟨(z ^ l)⁻¹ * y, show D.gal _ ∈ Gal K by rwa [map_mul, map_inv, map_pow, hz]⟩, Subtype.ext ?_⟩
    exact (mul_inv_cancel_left (z ^ l) y.1).symm
  · refine ((tr _ (mem b (cj h))).trans (er _ (mem b (cj h)))).symm.trans (.trans ?_ ((tr _ (mem b h)).trans (er _ (mem b h))))
    show (hom b hQ.2.1 (z'⁻¹ * i h * z')).trace = (hom b hQ.2.1 (i h)).trace
    rw [map_mul _ _ z', trace_mul_comm, ← map_mul, mul_inv_cancel_left]

theorem exists_isInduction_ge_of_minimal (c : Cyclic) (T : Isob k) (uτ : AutomorphicTensorProduct.Unit T) (t0 : T ≠ 0) (f : twI η T = T) (min : ∀ Y : Isob k, twI η Y = Y → ∀ π ∈ Y, π ∈ T → T ≤ Y) :
    ∃ Y, (∃ B, IsInduction C.le B Y) ∧ T ≤ Y ∧ AutomorphicTensorProduct.rank Y ≤ AutomorphicTensorProduct.rank T := by
  have b := Pairs.base H.laws
  have cp := (localGlobal.2 D H.laws).1
  obtain ⟨A', a, -⟩ := (H.bc k K C.le T).1
  have uA' := (((H.bc k K C.le T).2 A').2 a).2 uτ
  obtain ⟨c1, -⟩ := c k K d s σ η C T A' uτ a
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Transfer.ne_zero hξ hs)
  have o : twistOrbitSum η (m + 1) T = (m + 1) • T := by
    have (j : ℕ) : twI (η.pow j) T = T := by
      induction j with
      | zero => exact (Multiset.map_congr rfl fun π _ => congrArg (cf · π.2) (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one π.f fun x => by simp [Hecke.pow])).trans (Multiset.map_id' T)
      | succ j ih =>
        have : η.pow (j + 1 : ℕ) = (η.pow j).mul η := Hecke.ext' fun x => by simp [Hecke.pow, Hecke.mul, _root_.zpow_add_one]
        refine .trans ?_ ((congrArg (twI η) ih).trans f)
        rw [this]
        exact ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => congrArg (cf · π.2) (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw π.f _ _))).symm
    simp only [twistOrbitSum, this, Finset.sum_const, Finset.card_range]
  rw [o] at c1
  have bk := ((b.bridge k).2 D).1
  have bK := ((b.bridge K).2 D).1
  obtain ⟨R, hR⟩ := (b.lawsA k).par T uτ
  have hK := res b C.le hR.2.1
  have cA' := (H.grp k K C.le T A' _ R uτ uA' hR.2.1 (cp k _ _ R hR)).1.1 a
  obtain ⟨χ₀, h₀, -⟩ := C.eta
  obtain ⟨χ, hχ, nχ⟩ : ∃ χ : Reps.sub D (inc k) →* ℂˣ, (∀ g, χ g = 1 ↔ D.H (inc K) g) ∧ ∀ g, ‖(χ g : ℂ)‖ = 1 := by
    refine ⟨χ₀.comp ((D.gal.comp (Reps.sub D (inc k)).subtype).codRestrict (Gal k) fun g => (bk g).1 g.2), fun g => (h₀ _).trans (bK g).symm, fun g => ?_⟩
    refine Complex.norm_eq_one_of_pow_eq_one ?_ m.succ_ne_zero
    rw [MonoidHom.comp_apply, ← Units.val_pow_eq_pow_val, ← map_pow, (h₀ _).2 ((hξ _).1 ?_), Units.val_one]
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]
  haveI : Finite (Emb k K) := Ind.finite_emb
  letI := Fintype.ofFinite (Emb k K)
  choose y hy using fun t : Emb k K => D.onto (t.out : GQ)
  have yk (t) : y t ∈ Reps.sub D (inc k) := (bk _).2 (by rw [hy]; exact t.out.2)
  obtain ⟨n', r, hr, er⟩ := exists_attached_nsmul b hR m
  have e := ((H.grp k K C.le _ A' _ r hr.1 uA' hr.2.1 (cp k _ _ r hr)).2 _ R y hK cA' hy).1 c1
  obtain ⟨p, q, X, W, p0, x, w, xw, inv, dim⟩ := eigenframe (GlobalCorrespondence₂.rank_pos.2 t0) (Reps.hom hR.2.1)
    (fun g => (Reps.rep_inv hR.2.1 g.2).symm) χ nχ fun g n => by
      have := (er g g.2).symm.trans (e g g.2)
      rw [finsum_eq_zero_of_forall_eq_zero fun t => if_neg fun j => n ?_] at this
      · exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast m.succ_ne_zero)
      · have := (hχ ((⟨_, yk t⟩ : Reps.sub D (inc k))⁻¹ * g * ⟨_, yk t⟩)).2 j
        rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this
  have inv' (g) (hg : D.H (inc K) g) := inv ⟨g, Tr.H_sub b C.le hg⟩ ((hχ _).2 hg)
  obtain ⟨r₁, h₁, e₁⟩ := Reps.isChar_frame hK X x fun g hg => (inv' g hg).1
  obtain ⟨r₂, h₂, e₂⟩ := Reps.isChar_frame hK W w fun g hg => (inv' g hg).2
  obtain ⟨B, hB⟩ := (b.lawsA K).aut _ r₁ h₁
  obtain ⟨B', hB'⟩ := (b.lawsA K).aut _ r₂ h₂
  obtain rfl : A' = B + B' := ((b.lawsA K).inj _ _ R R _ _ (GlobalCorrespondence₂.attached_of_compatible b cp uA' hK cA') ((b.lawsA K).add _ _ _ r₁ r₂ R _ _ hB hB' hK fun g hg => by
    rw [e₁ g hg, e₂ g hg, ← trace_add, ← Matrix.mul_add, xw, Matrix.mul_one])).2 fun _ _ => rfl
  obtain ⟨A, i, -⟩ := (H.ai k K C.le B).1
  have uA := (((H.ai k K C.le B).2 A).2 i).2 hB.1
  obtain ⟨ρ, hρ⟩ := (b.lawsA k).par A uA
  have rk := ((H.grp k K C.le A B _ ρ uA hB.1 hρ.2.1 (cp k _ _ ρ hρ)).2 _ r₁ y h₁ (cp K _ _ r₁ hB) hy).1 i 1 Reps.H_one
  simp only [mul_one, inv_mul_cancel, if_pos (Reps.H_one (D := D) (ε := inc K)), hρ.2.1.one, h₁.one, trace_one, Fintype.card_fin, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at rk
  have le : AutomorphicTensorProduct.rank A ≤ AutomorphicTensorProduct.rank T := by
    refine le_trans (le_of_eq (by exact_mod_cast rk)) (dim (Emb k K) (fun t => ⟨_, yk t⟩) fun s t j => ?_)
    have := (bK _).1 ((hχ _).1 j)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hy, hy] at this
    rw [← QuotientGroup.out_eq' s, ← QuotientGroup.out_eq' t, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact this
  obtain ⟨τ, t, t'⟩ : ∃ τ ∈ A, τ ∈ T := by
    by_contra n
    have e1 := ((H.frob k K C.le _ _ _ _ a i).2 uτ hB.1).2.2
    obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero (GlobalCorrespondence₂.rank_pos.1 ((b.lawsA K).dim _ r₁ B hB ▸ p0))
    have : B.count π ≤ ipI (B + B') B := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl hπ)))
    rw [← e1, ipI, Multiset.sum_eq_zero fun l hl => by
      obtain ⟨τ, t, rfl⟩ := Multiset.mem_map.1 hl
      exact Multiset.count_eq_zero.2 fun j => n ⟨τ, j, t⟩] at this
    exact (Multiset.count_pos.2 hπ).not_ge this
  exact ⟨A, ⟨B, i⟩, min A (twist_eq_of_isInduction C i) τ t t', le⟩

end Cyc
open Cyc

theorem cyclicDescent (t : Transfers) : CyclicDescent := fun k K _ _ d s σ η C => by
  obtain ⟨-, -, bc, ai, -, fr, cu, -, g, c, -, -, ⟨D, h⟩, grp⟩ := t
  have H : TransferHypotheses D := ⟨h, bc, ai, (grp D h).1, fr, cu⟩
  have b := Pairs.base h
  refine ⟨fun B => ⟨fun ⟨_, a⟩ => conjugate_eq_of_isBaseChange C g a, ?_⟩, fun A => ⟨fun ⟨_, a⟩ => twist_eq_of_isInduction C a, ?_⟩⟩
  · exact of_unitary (fun B => ∃ A, IsBaseChange C.le A B) ⟨0, .zero⟩ (fun _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, x.add y⟩) (fun _ x ⟨_, y⟩ => ⟨_, y.twist x⟩)
      (fun _ u => AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u σ) (fun z π => congrArg (cf · π.2) (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.cusp_conj_twAbs π.f σ z)) (exists_isBaseChange_ge_of_minimal H C g) B
  · obtain ⟨ξ, hξ, hs⟩ := C.hom
    have uh : BaseChangeAndInduction.UH η := fun x => Complex.norm_eq_one_of_pow_eq_one
      (by rw [← Units.val_pow_eq_pow_val, BaseChangeAndInduction.eta_val_pow C, Units.val_one]) (Transfer.ne_zero hξ hs)
    exact of_unitary (fun A => ∃ B, IsInduction C.le B A) ⟨0, .zero⟩ (fun _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, x.add y⟩) (fun _ x ⟨_, y⟩ => ⟨_, y.twist x⟩)
      (fun π u => ((b.chars b.prerequisites₃).1 k η {π} uh (Pairs.unit u)).2.1 _ (Multiset.mem_singleton_self _))
      (fun z π => congrArg (cf · π.2) (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_comm π.f η z)) (exists_isInduction_ge_of_minimal H C c) A

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
