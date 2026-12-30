import Gln.Results.Clauses.GaloisRepresentations.LGroup.DescentStatement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.RegularFunctions
import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence
import Gln.Results.Clauses.AutomorphicForms.Transfer.InfinitePlaces
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionAssembly

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory Transfer
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob cf)

namespace Extend

section
variable {H G E : Type} [Group H] [Group G] [Field E] {r n : ℕ} {res : H →* G} {ρ : G →* GL (Fin r) E}

theorem isImage (inj : Function.Injective res) [res.range.FiniteIndex] {τ : G →* GL (Fin n) E} (h : IsInduced res (ρ.comp res) τ) : PureGeometricRepresentations.IsImage ρ τ := by
  obtain ⟨e, he⟩ := h
  have := Fintype.ofFinite (G ⧸ res.range)
  let y : G ⧸ res.range := (1 : G)
  refine ⟨⟨⟨fun M => ∑ x : G ⧸ res.range, (ρ x.out).val * M.submatrix (fun a => e (x, a)) (fun b => e (y, b)) * (ρ y.out⁻¹).val, fun M N => ?_⟩, fun c M => ?_⟩, fun g => ?_⟩
  · simp only [submatrix_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  · simp only [submatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
  · have b (x) : (τ g).val.submatrix (fun a => e (x, a)) (fun b => e (y, b)) = System.Induce.ext res (ρ.comp res) (x.out⁻¹ * (g * y.out)) :=
      Matrix.ext fun a b => mul_assoc x.out⁻¹ g y.out ▸ he g x y a b
    show _ = ∑ x : G ⧸ res.range, (ρ x.out).val * (τ g).val.submatrix (fun a => e (x, a)) (fun b => e (y, b)) * (ρ y.out⁻¹).val
    rw [Finset.sum_eq_single ((g * y.out : G) : G ⧸ res.range)]
    · obtain ⟨s, hs⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((g * y.out : G) : G ⧸ res.range))
      rw [b, ← hs, System.Induce.ext_res inj, MonoidHom.comp_apply, hs, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel_left, mul_inv_cancel_right]
    · intro z _ k
      rw [b, System.Induce.ext_of_notMem fun m => k ((QuotientGroup.out_eq' z).symm.trans (QuotientGroup.eq.2 m)), Matrix.mul_zero, Matrix.zero_mul]
    · simp

theorem isSemisimple [CharZero E] [res.range.FiniteIndex] (h : IsSemisimple (ρ.comp res)) : IsSemisimple ρ := fun W hW => by
  obtain ⟨W', s, c⟩ := h W fun g => hW (res g)
  refine System.Clifford.maschke (System.Induce.act ρ) res.range hW ?_ c
  rintro _ ⟨g, rfl⟩
  exact s g
end

section
variable {N G Γ H : Type} [Group N] [Group G] [Group Γ] [Group H] {α : G →* MulAut N} {p : Γ →* G} {w : H →* Γ} {φ φ' : H →* N ⋊[α] G}

def pull (h : ∀ z, p (w z) = (φ z).right) : H →* N ⋊[α.comp p] Γ := MonoidHom.mk' (fun z => ⟨(φ z).left, w z⟩) fun a b =>
  SemidirectProduct.ext (by simp [h]) (map_mul w a b)

theorem pull_conj (h : ∀ z, p (w z) = (φ z).right) (h' : ∀ z, p (w z) = (φ' z).right) {a : N ⋊[α] G} (one : a.right = 1) (e : ∀ z, φ' z = a * φ z * a⁻¹) (z : H) :
    pull h' z = .inl a.left * pull h z * (.inl a.left)⁻¹ :=
  SemidirectProduct.ext (by simp [pull, e, one, h]) (by simp [pull])
end

theorem trace_conj {m : ℕ} (a b : Lift.U m) : (a * b * a⁻¹).val.trace = b.val.trace := by
  rw [Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {A : Isob k} {B : Isob K}

theorem exists_emb (a : IsBaseChange h A B) (τ : k →+* ℂ) : ∃ τ', BaseChangeAndInduction.pE A τ = BaseChangeAndInduction.pE B τ' := by
  obtain ⟨e, rfl⟩ := Transfer.Inf.lift τ
  exact ⟨along e 1 K, (a.complex (along e 1 K)).symm⟩

theorem unit (tr₀ : Transfers) (a : IsBaseChange h A B) (u : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit A := fun π m => by
  obtain ⟨D, hD⟩ := tr₀.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨π₀, x, u₀, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
  obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
  obtain ⟨τ', t⟩ := exists_emb a τ
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 (π.2.trans_eq (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π₀ τ).symm)
  have i := LocalLanglandsTheory.Inf.re_eq_zero_of_mem_pE_of_tempered (LocalLanglandsTheory.Inf.tempered (Pairs.base hD) {cf π₀ π.2} (Pairs.unit u₀)) τ b (Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _, hb⟩)
  have j := LocalLanglandsTheory.Inf.re_eq_zero_of_mem_pE_of_tempered (LocalLanglandsTheory.Inf.tempered (Pairs.base hD) B u) τ' (b.1, b.2 + x)
    (t ▸ Multiset.mem_bind.2 ⟨π, m, by rw [e, ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs]; exact Multiset.mem_map_of_mem _ hb⟩)
  obtain rfl : x = 0 := by simpa [i] using j
  rw [ofReal_zero, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero] at e
  exact e ▸ u₀

theorem algebraic (a : IsBaseChange h A B) (u : IsLAlgebraic B) : IsLAlgebraic A := fun π m τ z hz => by
  obtain ⟨τ', t⟩ := exists_emb a τ
  have : z ∈ isobaricInfinityType₂ B τ' := by
    rw [LocalLanglandsTheory.Inf.isobaricInfinityType_eq, ← t, ← LocalLanglandsTheory.Inf.isobaricInfinityType_eq]
    exact Multiset.mem_bind.2 ⟨π, m, hz⟩
  obtain ⟨π', m', hz'⟩ := Multiset.mem_bind.1 this
  exact u π' m' τ' z hz'

theorem group (tr₀ : Transfers) {D : Datum} (hD : D.IsLanglands) {n : ℕ} {r : D.Z → LocalLanglandsTheory.Mat n} (u : AutomorphicTensorProduct.Unit B) (i : D.IsRep (inc K) r) (c : Compatible B D r) :
    (∃ A, IsBaseChange h A B) ↔ ∃ ρ, D.IsRep (inc k) ρ ∧ ∀ g, D.H (inc K) g → ρ g = r g := by
  have b := Pairs.base hD
  have cA := (localGlobal.2 D hD).1
  have G := (tr₀.2.2.2.2.2.2.2.2.2.2.2.2.2 D hD).1 k K h
  have at' := Global.attached_of_trace_eq₂ b cA u i c.fin
  refine ⟨fun ⟨A, a⟩ => ?_, fun ⟨ρ, j, e⟩ => ?_⟩
  · obtain rfl : n = AutomorphicTensorProduct.rank A := ((b.lawsA K).dim _ _ _ at').trans (((tr₀.2.2.1 k K h A).2 B).2 a).1
    obtain ⟨ρ, t⟩ := (b.lawsA k).par A (unit tr₀ a u)
    have j := isRep_res b h t.2.1
    have tr := ((b.lawsA K).inj _ _ _ _ _ _ (Global.attached_of_trace_eq₂ b cA u j ((G A B _ ρ t.1 u t.2.1 (cA k _ _ _ t)).1.1 a).fin) at').1 rfl
    obtain ⟨R, cR, eR⟩ := Global.exists_hom b t.2.1
    obtain ⟨s, -, es⟩ := Global.exists_hom b j
    obtain ⟨s', -, es'⟩ := Global.exists_hom b i
    obtain ⟨T, hT⟩ := Lift.s_unitary _ _ s s' fun g => by rw [← es, ← es']; exact tr g ((Global.mem b _).2 g.2)
    obtain ⟨ρ', j', e'⟩ := FunctorialityConsequences.isRep b k ((MulAut.conj T).toMonoidHom.comp R) (show Continuous fun z => T * R z * T⁻¹ from (cR.const_mul T).mul_const T⁻¹)
    refine ⟨ρ', j', fun g hg => ?_⟩
    have m := (Global.mem b g).1 (LocalLanglandsTheory.Tr.H_sub b h hg)
    have m' := (Global.mem b g).1 hg
    rw [e' ⟨g, m⟩, es' ⟨g, m'⟩, hT, show s ⟨g, m'⟩ = R ⟨g, m⟩ from Subtype.ext ((es _).symm.trans (eR ⟨g, m⟩))]
    rfl
  · obtain ⟨A, t⟩ := (b.lawsA k).aut n ρ j
    obtain ⟨X, x⟩ := (b.lawsA K).aut n ρ (isRep_res b h j)
    obtain rfl := ((b.lawsA K).inj _ _ _ _ _ _ x at').2 fun g hg => by rw [e g hg]
    exact ⟨A, (G A X n ρ t.1 u j (cA k _ _ _ t)).1.2 (cA K _ _ _ x)⟩

variable {ℓ n : ℕ} [Fact ℓ.Prime] {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure k/k)}

theorem geometric (t : IsRestriction h res) {ρ : FunctorialOperations.Rep k ℓ n} (g : IsGeometric (ρ.comp res)) (s : IsSemisimple (ρ.comp res)) : IsGeometric ρ ∧ IsSemisimple ρ := by
  obtain ⟨m, τ, i⟩ := System.exists_induced t (ρ.comp res)
  have g' : IsGeometric τ := ⟨System.continuous_induced t g i, System.ramified_induced t g i, System.isDeRham_induced t g.deRham i⟩
  obtain ⟨_, _, hr⟩ := t
  have := System.Clifford.finiteIndex hr
  exact ⟨FunctorialOperations.Galois.geometric_image (isImage (System.Induce.injective hr) i) g', isSemisimple s⟩

theorem galois (tr₀ : Transfers) (rc : IsobaricReciprocity) (op : Operations) (t : IsRestriction h res) {j : Qb ≃ₐ[K] AlgebraicClosure K} {σ} {τ : FunctorialOperations.Rep K ℓ n} (c : FunctorialOperations.Corresponds j σ τ B) :
    (∃ A, IsBaseChange h A B) ↔ ∃ ρ : FunctorialOperations.Rep k ℓ n, ρ.comp res = τ := by
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) k⟩
  have f := rc.2 k (IsAlgClosure.equiv k CharactersWithLocalConditions.Qb (AlgebraicClosure k)) ℓ σ
  have f' := rc.2 K j ℓ σ
  have R := (op.2.1 k K h).2 res t ℓ σ
  have bc (A) := (tr₀.2.2.1 k K h A).2 B
  refine ⟨fun ⟨A, a⟩ => ?_, fun ⟨ρ, e⟩ => ?_⟩
  · obtain rfl : AutomorphicTensorProduct.rank A = n := ((bc A).2 a).1.symm.trans (f'.rank _ _ _ c.weak)
    obtain ⟨ρ, g, s, m⟩ := f.galois A (algebraic a c.algebraic)
    obtain ⟨g', s', i⟩ := R _ ρ g s
    obtain ⟨T, hT⟩ := (f'.representation_unique _ _ τ B g'.continuous s' c.geometric.continuous c.semisimple ((i A m B).2 ((bc A).1.1 a))).1 c.weak
    exact ⟨(MulAut.conj T).toMonoidHom.comp ρ, MonoidHom.ext fun x => (hT x).symm⟩
  · subst e
    obtain ⟨g, s⟩ := geometric t c.geometric c.semisimple
    obtain ⟨A, -, m⟩ := f.automorphic n ρ g s
    exact ⟨A, (bc A).1.2 (((R n ρ g s).2.2 A m B).1 c.weak)⟩

end Extend
open Extend

theorem extension (T : Transfers) (R : IsobaricReciprocity) (O : Operations) : Extension := fun _ _ _ _ _ _ => ⟨fun _ a => ⟨unit T a, algebraic a⟩, fun _ hD _ _ => group T hD,
  fun _ _ _ _ _ _ _ t c => ⟨Extend.galois T R O t c, fun _ e => geometric t (e ▸ c.geometric) (e ▸ c.semisimple)⟩⟩

theorem otherForms (G : Grand) : OtherForms := by
  intro D hD k _ s E _ f hf Γ _ _ w p cw hp m r cr
  have b := Pairs.base hD
  obtain ⟨cA, C, -⟩ := localGlobal.2 D hD
  have lies {φ} (g : IsGlobal D k f φ) (z) : p (w z) = (φ z).right := Subtype.ext ((hp z).trans (g.galois z).symm)
  have cont {φ} (g : IsGlobal D k f φ) : Continuous (r.comp (pull (lies g))) := cr.comp (g.cont.prodMk cw)
  obtain ⟨φ₀, g₀⟩ := Global.exists_global b cA hf
  obtain ⟨ρ₀, i₀, e₀⟩ := FunctorialityConsequences.isRep b k _ (cont g₀)
  obtain ⟨Y, a₀⟩ := (b.lawsA k).aut m ρ₀ i₀
  refine ⟨Y, ((b.lawsA k).dim _ _ _ a₀).symm, (G.2.2.2.1 k Y a₀.1).1, fun φ ρ g e => ?_⟩
  have i : D.IsRep (inc k) ρ := Global.isRep b (cont g) e
  obtain ⟨X, a⟩ := (b.lawsA k).aut m ρ i
  obtain ⟨u, one, hu⟩ := Global.unique_global b cA hf g₀ g
  obtain rfl := ((b.lawsA k).inj _ _ _ _ _ _ a a₀).2 fun z hz => by
    rw [e₀ ⟨z, (Global.mem b z).1 hz⟩, show ρ z = (r (pull (lies g) ⟨z, (Global.mem b z).1 hz⟩)).val from e ⟨z, _⟩, pull_conj (lies g₀) (lies g) one hu,
      map_mul, map_mul, map_inv, trace_conj]
    rfl
  have c := cA k _ _ _ a
  exact ⟨i, (((C k).2 m ρ i).2 X a.1 c).1, fun Y' => ⟨fun y => ((C k).2 m ρ i).1.unique y ⟨a.1, c⟩, fun y => y ▸ ⟨a.1, c⟩⟩⟩

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
