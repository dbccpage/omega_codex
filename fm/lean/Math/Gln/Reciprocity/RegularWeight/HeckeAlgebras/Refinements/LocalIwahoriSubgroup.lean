import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriValuedField
section

noncomputable section
namespace EichlerShimuraIwahori
namespace LocalResidueIwahori
open ChangeOfWeight.LocalMatrixDictionary
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LC : Classicality.LocalDataAtPrime p O E) (v : LC.V)

def integralUniformizer₂ : LC.Ov v := ⟨(LC.ϖ v : LC.K v), (LC.mem v).1⟩

abbrev ResRing : Type := LC.Ov v ⧸ Ideal.span {integralUniformizer₂ LC v}

def resSec : ResRing LC v → LC.Ov v := Function.surjInv Ideal.Quotient.mk_surjective

theorem mk_sec (a : ResRing LC v) : Ideal.Quotient.mk _ (resSec LC v a) = a :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective a

variable {LC v}
theorem mem_span_iff (x : LC.Ov v) :
    x ∈ Ideal.span {integralUniformizer₂ LC v} ↔ (x : LC.K v) * ((LC.ϖ v : LC.K v))⁻¹ ∈ LC.Ov v := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, rfl⟩
    have e : ((b * integralUniformizer₂ LC v : LC.Ov v) : LC.K v) * ((LC.ϖ v : LC.K v))⁻¹ = (b : LC.K v) := by
      show (b : LC.K v) * (LC.ϖ v : LC.K v) * ((LC.ϖ v : LC.K v))⁻¹ = _
      rw [mul_inv_cancel_right₀ (ϖ_ne LC v)]
    rw [e]; exact b.2
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    show (x : LC.K v) * ((LC.ϖ v : LC.K v))⁻¹ * (LC.ϖ v : LC.K v) = x
    rw [inv_mul_cancel_right₀ (ϖ_ne LC v)]

variable (LC v)
def localFieldDatum [Fintype (ResRing LC v)] : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData (LC.K v) where
  O := (LC.Ov v).toSubring
  ϖ := LC.ϖ v
  q := Fintype.card (ResRing LC v)
  rep := Finset.univ.image fun a : ResRing LC v => ((resSec LC v a : LC.Ov v) : LC.K v)
  ϖ_mem := (LC.mem v).1
  ϖ_inv := (LC.mem v).2
  val := fun x hx => by
    obtain ⟨k, u, h1, h2, h3⟩ := LC.fac v (Units.mk0 x hx)
    exact ⟨k, u, h1, h2, by rw [← Units.val_mul, ← h3]; rfl⟩
  rep_sub := fun r hr => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
    exact (resSec LC v a).2
  rep_card := by
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ]
    intro a b h
    have h' : resSec LC v a = resSec LC v b := Subtype.ext h
    rw [← mk_sec LC v a, ← mk_sec LC v b, h']
  rep_uniq := fun x hx => by
    refine ⟨((resSec LC v (Ideal.Quotient.mk _ ⟨x, hx⟩) : LC.Ov v) : LC.K v),
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have := (Ideal.Quotient.eq (I := Ideal.span {integralUniformizer₂ LC v})).1 (mk_sec LC v (Ideal.Quotient.mk _ ⟨x, hx⟩)).symm
      have h3 := (mem_span_iff _).1 this
      rw [Units.val_inv_eq_inv_val]; exact h3
    · rintro r ⟨hr, hr'⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      have h1 : (⟨x, hx⟩ : LC.Ov v) - resSec LC v a ∈ Ideal.span {integralUniformizer₂ LC v} :=
        (mem_span_iff _).2 (by rw [Units.val_inv_eq_inv_val] at hr'; exact hr')
      have h2 := (Ideal.Quotient.eq (I := Ideal.span {integralUniformizer₂ LC v})).2 h1
      rw [mk_sec] at h2
      rw [← h2]

theorem localFieldDatum_q_eq_card [Fintype (ResRing LC v)] : (localFieldDatum LC v).q = Nat.card (ResRing LC v) := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem mem_iwahoriSubgroup_iff [Fintype (ResRing LC v)] {m : ℕ} (g : GL (Fin m) (LC.K v)) :
    g ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum LC v) m ↔ IsIwahoriElement (LC.Ov v) ((LC.ϖ v : (LC.K v)ˣ) : LC.K v) g := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩ i j
    refine ⟨h1 i j, h2 i j, fun hij => ?_⟩
    have := h3 i j hij; rwa [Units.val_inv_eq_inv_val] at this
  · intro h
    have h' := isIwahoriElement_inv (ϖ_mem LC v) (ϖ_ne LC v) h
    refine ⟨⟨fun i j => (h i j).1, fun i j => (h i j).2.1⟩, fun i j hij => ?_, fun i j hij => ?_⟩
    · have := (h i j).2.2 hij
      show _ ∈ (LC.Ov v).toSubring
      rwa [Units.val_inv_eq_inv_val]
    · have := (h' i j).2.2 hij
      show _ ∈ (LC.Ov v).toSubring
      rwa [Units.val_inv_eq_inv_val]
end

end LocalResidueIwahori
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace SplittingAwayFromPlace
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori
open scoped Classical

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LC : Classicality.LocalDataAtPrime p O E) (m : ℕ) (v0 : LC.V)

abbrev GLAtOtherPlaces : Type := ∀ w : {w // w ≠ v0}, GL (Fin m) (LC.K w)

def split : LC.G m ≃* GL (Fin m) (LC.K v0) × GLAtOtherPlaces LC m v0 :=
  MulEquiv.mk (Equiv.piSplitAt v0 fun w => GL (Fin m) (LC.K w)) (fun _ _ => rfl)

theorem split_fst (x : LC.G m) : (split LC m v0 x).1 = x v0 := rfl
theorem split_snd (x : LC.G m) (w : {w // w ≠ v0}) : (split LC m v0 x).2 w = x w := rfl

def iwahoriAtOtherPlaces : Subgroup (GLAtOtherPlaces LC m v0) where
  carrier := {y | ∀ w : {w // w ≠ v0}, IsIwahoriElement (LC.Ov w.1) ((LC.ϖ w.1 : (LC.K w.1)ˣ) : LC.K w.1) (y w)}
  mul_mem' := fun ha hb w => isIwahoriElement_mul (ha w) (hb w)
  one_mem' := fun _ => isIwahoriElement_one
  inv_mem' := fun ha w => isIwahoriElement_inv (ϖ_mem LC w.1) (ϖ_ne LC w.1) (ha w)

theorem mem_iwahoriAtOtherPlaces (y : GLAtOtherPlaces LC m v0) : y ∈ iwahoriAtOtherPlaces LC m v0 ↔
    ∀ w : {w // w ≠ v0}, IsIwahoriElement (LC.Ov w.1) ((LC.ϖ w.1 : (LC.K w.1)ˣ) : LC.K w.1) (y w) :=
  Iff.rfl

theorem mem_iwahori_iff_split [Fintype (ResRing LC v0)] (x : LC.G m) : x ∈ LC.SemilocalIwahoriSubgroup m ↔
    (split LC m v0 x).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum LC v0) m ∧ (split LC m v0 x).2 ∈ iwahoriAtOtherPlaces LC m v0 := by
  rw [mem_iwahori_iff_isIwahoriElement]
  constructor
  · intro h
    exact ⟨(mem_iwahoriSubgroup_iff LC v0 _).2 (h v0), (mem_iwahoriAtOtherPlaces LC m v0 _).2 fun w => h w.1⟩
  · rintro ⟨h1, h2⟩ w
    by_cases hw : w = v0
    · subst hw; exact (mem_iwahoriSubgroup_iff LC w _).1 h1
    · exact (mem_iwahoriAtOtherPlaces LC m v0 _).1 h2 ⟨w, hw⟩

theorem map_eq [Fintype (ResRing LC v0)] {Gp : Type} [Group Gp] (IwG : Subgroup Gp) (g : LC.G m ≃* Gp)
    (hgK : ∀ x, g x ∈ IwG ↔ x ∈ LC.SemilocalIwahoriSubgroup m) :
    IwG.map (g.symm.trans (split LC m v0)).toMonoidHom = (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum LC v0) m).prod (iwahoriAtOtherPlaces LC m v0) := by
  ext ⟨a, b⟩
  rw [Subgroup.mem_map, Subgroup.mem_prod]
  constructor
  · rintro ⟨y, hy, e⟩
    have hx := (hgK (g.symm y)).1 (by rwa [MulEquiv.apply_symm_apply])
    rw [mem_iwahori_iff_split LC m v0] at hx
    have e' : split LC m v0 (g.symm y) = (a, b) := e
    rw [e'] at hx; exact hx
  · rintro ⟨h1, h2⟩
    refine ⟨g ((split LC m v0).symm (a, b)), (hgK _).2 ?_, ?_⟩
    · rw [mem_iwahori_iff_split LC m v0, MulEquiv.apply_symm_apply]; exact ⟨h1, h2⟩
    · show split LC m v0 (g.symm (g _)) = _
      rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]

theorem card_ne_one (v : LC.V) : Nat.card (ResRing LC v) ≠ 1 := by
  intro h
  have : Subsingleton (ResRing LC v) := (Nat.card_eq_one_iff_unique.1 h).1
  have h1 : Ideal.Quotient.mk (Ideal.span {integralUniformizer₂ LC v}) 1 = Ideal.Quotient.mk _ 0 := Subsingleton.elim _ _
  have h2 := (Ideal.Quotient.eq).1 h1
  rw [sub_zero, mem_span_iff] at h2
  apply uniformizer_inv_notMem_valuationRing LC v
  have e : ((1 : LC.Ov v) : LC.K v) = 1 := rfl
  rw [e, one_mul] at h2; exact h2
end

end SplittingAwayFromPlace
end EichlerShimuraIwahori
end
end
