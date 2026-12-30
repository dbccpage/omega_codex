import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Function
open scoped symmDiff

theorem map_sup_of_additive {𝔅 M ι : Type*} [BooleanAlgebra 𝔅] [AddCommGroup M] {m : 𝔅 → M}
    (h : ∀ {A B}, Disjoint A B → m (A ⊔ B) = m A + m B) {s : Finset ι} {B : ι → 𝔅} (d : (s : Set ι).PairwiseDisjoint B) :
    m (s.sup B) = ∑ i ∈ s, m (B i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using h (disjoint_bot_left (a := ⊥))
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sum_cons, ← ih (d.subset (by simp)),
      h (Finset.disjoint_sup_right.2 fun j hj => d (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hi).symm)]

namespace SetRules
variable {𝔅 ι : Type*} [BooleanAlgebra 𝔅] {A B : 𝔅}

section
variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {X Y : C} {e : 𝔅 → (X ⟶ X)} {e' : 𝔅 → (Y ⟶ Y)} (h : SetRules e)
include h

theorem bot : e ⊥ = 0 := by simpa using h.sup (disjoint_bot_left (a := ⊥))
@[reassoc] theorem idem (B : 𝔅) : e B ≫ e B = e B := by rw [← h.inf, inf_idem]
@[reassoc] theorem comm (A B : 𝔅) : e A ≫ e B = e B ≫ e A := by rw [← h.inf, inf_comm, h.inf]
@[reassoc] theorem disjoint (d : Disjoint A B) : e A ≫ e B = 0 := by rw [← h.inf, d.eq_bot, h.bot]
@[reassoc] theorem of_le (l : A ≤ B) : e A ≫ e B = e A := by rw [← h.inf, inf_of_le_left l]
@[reassoc] theorem of_ge (l : A ≤ B) : e B ≫ e A = e A := by rw [← h.inf, inf_of_le_right l]
theorem sdiff (A B : 𝔅) : e (A \ B) = e A - e (A ⊓ B) := by rw [eq_sub_iff_add_eq', ← h.sup disjoint_inf_sdiff, sup_inf_sdiff]
theorem compl (B : 𝔅) : e Bᶜ = 𝟙 X - e B := by simpa [h.top] using h.sdiff ⊤ B

theorem sum {s : Finset ι} {B : ι → 𝔅} (d : (s : Set ι).PairwiseDisjoint B) : e (s.sup B) = ∑ i ∈ s, e (B i) := map_sup_of_additive h.sup d

theorem map (F : C ⥤ D) [F.Additive] : SetRules fun B => F.map (e B) :=
  ⟨by simp [h.top], by simp [h.inf], fun d => by simp [h.sup d]⟩

theorem comp {𝔄 F : Type*} [BooleanAlgebra 𝔄] [FunLike F 𝔄 𝔅] [BoundedLatticeHomClass F 𝔄 𝔅] (σ : F) : SetRules fun B => e (σ B) :=
  ⟨by simp [h.top], by simp [h.inf], fun d => by simp [h.sup (d.map σ)]⟩

theorem of_mono (f : Y ⟶ X) [Mono f] (w : ∀ B, e' B ≫ f = f ≫ e B) : SetRules e' :=
  ⟨by simp [← cancel_mono f, w, h.top], by simp [← cancel_mono f, w, reassoc_of% w, h.inf], fun d => by simp [← cancel_mono f, w, h.sup d]⟩

theorem of_epi (f : X ⟶ Y) [Epi f] (w : ∀ B, e B ≫ f = f ≫ e' B) : SetRules e' :=
  have w (B) := (w B).symm
  ⟨by simp [← cancel_epi f, w, h.top], by simp [← cancel_epi f, w, reassoc_of% w, h.inf], fun d => by simp [← cancel_epi f, w, h.sup d]⟩

protected theorem biprod [HasBinaryBiproduct X Y] (h' : SetRules e') : SetRules fun B => biprod.map (e B) (e' B) :=
  ⟨by ext <;> simp [h.top, h'.top], fun _ _ => by ext <;> simp [h.inf, h'.inf], fun d => by ext <;> simp [h.sup d, h'.sup d]⟩

omit h in
protected theorem biproduct {X : ι → C} [HasBiproduct X] {e : ∀ i, 𝔅 → (X i ⟶ X i)} (h : ∀ i, SetRules (e i)) :
    SetRules fun B => biproduct.map fun i => e i B :=
  ⟨biproduct.hom_ext _ _ fun i => by simp [(h i).top], fun _ _ => biproduct.hom_ext _ _ fun i => by simp [(h i).inf],
    fun d => biproduct.hom_ext _ _ fun i => by simp [(h i).sup d]⟩
end

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {X : C} {e : 𝔅 → (X ⟶ X)} (h : SetRules e)
include h

theorem rank_top : rank (e ⊤) = len X := by rw [h.top, rank_id]
theorem rank_mono (l : A ≤ B) : rank (e A) ≤ rank (e B) := h.of_le l ▸ rank_comp_le_right ..
theorem rank_compl (B : 𝔅) : rank (e Bᶜ) = len X - rank (e B) := by rw [h.compl, rank_id_sub (h.idem B)]

theorem rank_sup (d : Disjoint A B) : rank (e (A ⊔ B)) = rank (e A) + rank (e B) := by
  rw [h.sup d, rank_add_of_orthogonal (e A) (e B) (h.idem A) (h.disjoint d) (h.disjoint d) (h.idem B)]

theorem rank_sum {s : Finset ι} {B : ι → 𝔅} (d : (s : Set ι).PairwiseDisjoint B) : rank (e (s.sup B)) = ∑ i ∈ s, rank (e (B i)) :=
  map_sup_of_additive (m := fun B => rank (e B)) h.rank_sup d

theorem rank_sub (A B : 𝔅) : rank (e A - e B) ≤ rank (e (A ∆ B)) := by
  rw [symmDiff_def, h.rank_sup disjoint_sdiff_sdiff]
  exact le_of_eq_of_le (by rw [h.sdiff, h.sdiff, inf_comm, sub_sub_sub_cancel_right]) (rank_sub_le ..)

end SetRules

namespace Colours
open MeasureTheory Pointwise
variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {A B : 𝒞}

theorem measurableSet (B : 𝒞) : MeasurableSet (B : Set Ω) := 𝒞.measurable _ B.2
theorem disjoint_coe : Disjoint (A : Set Ω) B ↔ Disjoint A B := by rw [disjoint_iff, disjoint_iff, Subtype.ext_iff]; rfl
@[simp] theorem mass_nonneg (B : 𝒞) : 0 ≤ 𝒞.mass B := ENNReal.toReal_nonneg
@[simp] theorem mass_top : 𝒞.mass ⊤ = 1 := probReal_univ
@[simp] theorem mass_bot : 𝒞.mass ⊥ = 0 := congrArg ENNReal.toReal (measure_empty (μ := 𝒞.μ))
@[gcongr] theorem mass_mono (l : A ≤ B) : 𝒞.mass A ≤ 𝒞.mass B := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono l)
@[simp] theorem mass_le_one (B : 𝒞) : 𝒞.mass B ≤ 1 := (mass_mono le_top).trans mass_top.le

theorem mass_sup (d : Disjoint A B) : 𝒞.mass (A ⊔ B) = 𝒞.mass A + 𝒞.mass B :=
  (congrArg ENNReal.toReal (measure_union (disjoint_coe.2 d) (measurableSet B))).trans (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))

theorem mass_sup_le (A B : 𝒞) : 𝒞.mass (A ⊔ B) ≤ 𝒞.mass A + 𝒞.mass B := by
  rw [← sup_sdiff_self, mass_sup disjoint_sdiff_self_right]; gcongr; exact sdiff_le

theorem mass_compl (B : 𝒞) : 𝒞.mass Bᶜ = 1 - 𝒞.mass B := by rw [eq_sub_iff_add_eq, ← mass_sup disjoint_compl_left, compl_sup_eq_top, mass_top]

theorem mass_sum {ι : Type*} {s : Finset ι} {B : ι → 𝒞} (d : (s : Set ι).PairwiseDisjoint B) : 𝒞.mass (s.sup B) = ∑ i ∈ s, 𝒞.mass (B i) :=
  map_sup_of_additive mass_sup d

variable {Γ : Type*} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] (γ : Γ)

variable (𝒞) in
def orderIso : 𝒞 ≃o 𝒞 := ⟨MulAction.toPerm γ, Set.smul_set_subset_smul_set_iff⟩

@[simp] theorem orderIso_apply (B : 𝒞) : 𝒞.orderIso γ B = γ • B := rfl
@[simp] theorem smul_top : γ • (⊤ : 𝒞) = ⊤ := (𝒞.orderIso γ).map_top
@[simp] theorem smul_bot : γ • (⊥ : 𝒞) = ⊥ := (𝒞.orderIso γ).map_bot
theorem smul_inf (A B : 𝒞) : γ • (A ⊓ B) = γ • A ⊓ γ • B := (𝒞.orderIso γ).map_inf A B
theorem smul_sup (A B : 𝒞) : γ • (A ⊔ B) = γ • A ⊔ γ • B := (𝒞.orderIso γ).map_sup A B
theorem smul_compl (B : 𝒞) : γ • Bᶜ = (γ • B)ᶜ := Subtype.ext Set.smul_set_compl
@[simp] theorem disjoint_smul : Disjoint (γ • A) (γ • B) ↔ Disjoint A B := disjoint_map_orderIso_iff (𝒞.orderIso γ)

end Colours
end RamanujanBound
