import Gln.Results.Clauses.AutomorphicForms.Transfer.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.Transfer.CliffordCyclicQuotient
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob cf)
open BaseChangeAndInduction (cjI)
open MainClauses.ArithmeticGeometry.Lift.UnitaryBrauerNesbitt

namespace Desc
variable {D : Datum} {k K : Fld} [NumberField k] [NumberField K] {n : ℕ}

theorem mem (b : Base D) (g : Grp D k) : D.H (inc k) g := (((b.bridge k).2 D).1 g).2 g.2
def subgroupElement (b : Base D) {g : D.Z} (h : D.H (inc k) g) : Grp D k := ⟨g, (((b.bridge k).2 D).1 g).1 h⟩
def hom (b : Base D) {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : D.IsRep (inc k) ρ) : Grp D k →* WeilDeligneTheory.Mat n ℂ where
  toFun g := ρ g
  map_one' := h.one
  map_mul' g g' := h.mul _ _ (mem b g) (mem b g')
theorem hom_u (b : Base D) {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : D.IsRep (inc k) ρ) : IsUnitaryMatrixRep (hom b h) := fun g =>
  left_inv_eq_right_inv (a := hom b h g) (h.unitary _ (mem b g)) (by rw [← map_mul, mul_inv_cancel, map_one])
theorem hom_irr (b : Base D) {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : D.IsRep (inc k) ρ) (i : LocalLanglandsTheory.Irreducible k D ρ) : Irred (hom b h) :=
  ⟨i.1, fun V hV => i.2 V fun _ hg => hV (subgroupElement b hg)⟩
theorem res (b : Base D) (hk : k ≤ K) {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : D.IsRep (inc k) ρ) : D.IsRep (inc K) ρ :=
  ⟨h.one, fun g g' a a' => h.mul g g' (Tr.H_sub b hk a) (Tr.H_sub b hk a'), fun g a => h.unitary g (Tr.H_sub b hk a), h.cont.mono fun _ a => Tr.H_sub b hk a⟩
omit [NumberField k] in
theorem sub {m : ℕ} {R : D.Z → LocalLanglandsTheory.Mat m} (h : D.IsRep (inc k) R) {X : Matrix (Fin m) (Fin n) ℂ} (x : Xᴴ * X = 1)
    (i : ∀ g, D.H (inc k) g → X * (Xᴴ * (R g * X)) = R g * X) : D.IsRep (inc k) fun g => Xᴴ * (R g * X) := by
  refine ⟨by rw [h.one, Matrix.one_mul, x], fun g g' a a' => ?_, fun g a => ?_, ?_⟩
  · simp only [h.mul g g' a a', Matrix.mul_assoc, i g' a']
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, i g a]
    rw [← Matrix.mul_assoc _ (R g), h.unitary g a, Matrix.one_mul, x]
  · exact (show Continuous fun M : LocalLanglandsTheory.Mat m => Xᴴ * (M * X) from continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const)).comp_continuousOn h.cont
theorem mult (b : Base D) {A : Isob k} {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : IsAttachedParameter A D ρ) (j : ℕ) :
    ∃ (m : ℕ) (r : D.Z → LocalLanglandsTheory.Mat m), IsAttachedParameter ((j + 1) • A) D r ∧ ∀ g, D.H (inc k) g → (r g).trace = (j + 1 : ℕ) * (ρ g).trace := by
  induction j with
  | zero => exact ⟨n, ρ, by rwa [zero_add, one_smul], fun g _ => by simp⟩
  | succ j ih =>
    obtain ⟨m, r, a, e⟩ := ih
    obtain ⟨r', hr, e'⟩ := (b.reps k).add _ _ (fun g => (r g).trace) (fun g => (ρ g).trace) ⟨r, a.2.1, fun _ _ => rfl⟩ ⟨ρ, h.2.1, fun _ _ => rfl⟩
    refine ⟨_, r', by rw [succ_nsmul]; exact (b.lawsA k).add _ _ _ _ _ _ _ _ a h hr e', fun g hg => ?_⟩
    rw [e' g hg, Pi.add_apply, e g hg]
    push_cast
    ring

variable {d : ℕ} {s : GQ} {σ : K ≃+* K} {η : Hecke k} (C : CycExt k K d s σ η)
include C
theorem galOver : GalOver k K := by
  obtain ⟨ξ, h, -⟩ := C.hom
  refine ⟨C.le, fun g hg x hx => ?_⟩
  have := (h ((⟨g, hg⟩ : Gal k) * (⟨x, CharactersWithLocalConditions.Gal_anti C.le hx⟩ : Gal k) * (⟨g, hg⟩ : Gal k)⁻¹)).1 (by
    rw [map_mul, map_mul, (h ⟨x, _⟩).2 hx, mul_one, map_inv, mul_inv_cancel])
  rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at this
theorem gen {g : GQ} (hg : g ∈ Gal k) : ∃ j : ℤ, (s ^ j)⁻¹ * g ∈ Gal K := by
  obtain ⟨ξ, h, e⟩ := C.hom
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (ξ ⟨g, hg⟩).toAdd
  refine ⟨j, ?_⟩
  have := (h (((⟨s, C.mem⟩ : Gal k) ^ j)⁻¹ * (⟨g, hg⟩ : Gal k))).1 (by
    rw [map_mul, map_inv, map_zpow, e, ← ofAdd_zsmul, zsmul_one, hj, ofAdd_toAdd, inv_mul_cancel])
  rwa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
theorem fixed {π : Cusp K (Fin n)} (e : π.cj σ = π) {t : K ≃ₐ[ℚ] K} (ht : t ∈ aut C.le) : π.cj t.toRingEquiv = π := by
  let P : Subgroup ((K ≃+* K) × GQ) :=
    { carrier := {p | (∀ a, (p.1 a : Qb) = p.2 a) ∧ π.cj p.1 = π}
      one_mem' := ⟨fun _ => rfl, BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one π⟩
      mul_mem' := fun {p q} x y => ⟨fun a => (x.1 (q.1 a)).trans (congrArg p.2 (y.1 a)), by
        show π.cj (p.1 * q.1) = π
        rw [← BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj, x.2, y.2]⟩
      inv_mem' := fun {p} x => ⟨fun a => p.2.injective (by
        show p.2 (p.1.symm a) = p.2 (p.2.symm a)
        rw [← x.1, RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]), by
        show π.cj p.1⁻¹ = π
        nth_rw 1 [← x.2]
        rw [BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_conj, mul_inv_cancel, BaseChangeAndInduction.TwistActionPoleCount.cusp_conj_one]⟩ }
  have l (a : K) : t.liftNormal Qb (a : Qb) = t a := t.liftNormal_commutes Qb a
  obtain ⟨j, hj⟩ := gen C (g := t.liftNormal Qb) ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha =>
    (l (incl C.le ⟨a, ha⟩)).trans (congrArg Subtype.val ((Finset.mem_filter.1 ht).2 ⟨a, ha⟩)))
  have p := zpow_mem (show (σ, s) ∈ P from ⟨C.res, e⟩) j
  have : t.toRingEquiv = σ ^ j := RingEquiv.ext fun a => Subtype.ext (by
    refine .trans ?_ (p.1 a).symm
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hj a a.2
    show (t a : Qb) = (s ^ j) a
    rw [← l]
    nth_rw 2 [← this]
    exact ((s ^ j).apply_symm_apply _).symm)
  rw [this]
  exact p.2
end Desc
open Desc

theorem exists_isBaseChange_iff_conj_eq (D : Datum) (H : TransferHypotheses D) (g : Galois) (c : Cyclic) (k K : Fld) [NumberField k] [NumberField K] (d s σ η) (C : CycExt k K d s σ η)
    (π : CF K) (u : π.f.Unitary) : (∃ τ : CF k, τ.f.Unitary ∧ IsBaseChange C.le {τ} {π}) ↔ π.f.cj σ = π.f := by
  have b := Pairs.base H.laws
  have cp := (localGlobal.2 D H.laws).1
  constructor
  · rintro ⟨τ, -, h⟩
    have := (g k K C.le).2.1 _ _ h (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => Subtype.ext
      ((C.res _).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 C.mem a a.2))⟩)
    have e : cf (π.f.cj σ) π.2 = π := Multiset.singleton_inj.1 this
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2
  intro e
  have U := Pairs.unit u
  obtain ⟨⟨A, hA, -⟩, hI⟩ := H.ai k K C.le {π}
  have uA := ((hI A).2 hA).2 U
  have bc := ((g k K C.le).2.2 (galOver C) _ _ U hA).1
  obtain ⟨j, hj⟩ : ∃ j, (aut C.le).card = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩⟩)
  rw [Finset.sum_congr rfl (g := fun _ => ({π} : Isob K)) fun t ht => by
    show ({cf (π.f.cj t.toRingEquiv) π.2} : Isob K) = {π}
    rw [fixed C e ht]
    rfl, Finset.sum_const, hj] at bc
  obtain ⟨ρ, hρ⟩ := (b.lawsA K).par _ U
  obtain ⟨R, hR⟩ := (b.lawsA k).par _ uA
  obtain ⟨m, r, hr, er⟩ := mult b hρ j
  have tr := ((b.lawsA K).inj _ _ _ _ _ _ (GlobalCorrespondence₂.attached_of_compatible b cp hr.1 (res b C.le hR.2.1) ((H.grp k K C.le _ _ _ R uA hr.1 hR.2.1 (cp k _ _ _ hR)).1.1 bc)) hr).1 rfl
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
  obtain ⟨X, x, j1, j2⟩ := frame i z' cj (fun _ => rfl) (fun y => by
      obtain ⟨l, hl⟩ := gen C y.2
      refine ⟨l, ⟨(z ^ l)⁻¹ * y, show D.gal _ ∈ Gal K by rwa [map_mul, map_inv, map_zpow, hz]⟩, Subtype.ext ?_⟩
      exact (mul_inv_cancel_left (z ^ l) y.1).symm)
    (hom_u b hR.2.1) (hom_u b hρ.2.1) (hom_irr b hρ.2.1 ((GlobalCorrespondence₂.irr b hρ).1 rfl)) j fun h => (tr _ (mem b h)).trans (er _ (mem b h))
  have q := sub hR.2.1 x fun y hy => j2 (subgroupElement b hy)
  obtain ⟨T, hT⟩ := (b.lawsA k).aut _ _ q
  obtain ⟨P, hP⟩ := (b.lawsA K).aut _ _ (res b C.le q)
  obtain rfl : P = {π} := ((b.lawsA K).inj _ _ _ _ _ _ hP hρ).2 fun y hy => by
    have : R y * X = X * ρ y := j1 (subgroupElement b hy)
    rw [this, ← Matrix.mul_assoc, x, Matrix.one_mul]
  have B := (H.grp k K C.le _ _ _ _ hT.1 U q (cp k _ _ _ hT)).1.2 (cp K _ _ _ hP)
  obtain ⟨τ, rfl⟩ := Multiset.card_eq_one.1 ((c k K d s σ η C _ _ hT.1 B).2.1.1 rfl).1
  exact ⟨τ, hT.1 τ (Multiset.mem_singleton_self τ), B⟩

end MainClauses.ArithmeticGeometry.Transfer
