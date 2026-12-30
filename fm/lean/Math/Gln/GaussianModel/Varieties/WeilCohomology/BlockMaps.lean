import Gln.GaussianModel.Varieties.WeilCohomology.EmbeddedVarieties
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory CartesianMonoidalCategory RamanujanBound

variable {W X Y : Obj}

structure IsBlock (f : X ⟶ Y) (π : Y.S.ι → X.S.ι) : Prop where
  factor (j) : Y.S.factor j = X.S.factor (π j)
  moving (j) : Y.S.moving j = X.S.moving (π j)
  deg (j) : f.map.deg (Y.e.system j).deg = (X.e.system (π j)).deg
  val (j v w) : v.1 = w.1 → f.map.ring ((Y.e.system j).val v) = (X.e.system (π j)).val w

theorem degree_eq (X : Obj) (g) : X.e.degree g = ∑ i, g i • (X.e.system i).deg := by
  simp only [Embedded.system, ← map_zsmul, ← map_sum]; congr; ext; simp [Pi.single_apply]

theorem exists_block (π : Y.S.ι → X.S.ι) (a : ∀ j, Y.S.factor j = X.S.factor (π j)) (b : ∀ j, Y.S.moving j = X.S.moving (π j)) : ∃ f, IsBlock f π := by
  have h (i P) (h : P = X.S.factor i) : ∃ s : X.var.System P.Var, (∀ f ∈ P.eqs, MvPolynomial.aeval s.val f = 0) ∧ s.deg = (X.e.system i).deg ∧
      ∀ v w, Fin.val v = Fin.val w → s.val v = (X.e.system i).val w := by subst h; exact ⟨_, X.e.aeval_system i, rfl, fun _ _ h => Fin.ext h ▸ rfl⟩
  choose s z d v using fun j => h _ _ (a j)
  refine ⟨{ map := Y.e.lift s z, moderate := ⟨Fintype.card Y.S.ι, fun n _ => ?_⟩ }, a, b, fun j => (Y.e.lift_degree s z _).trans (by simp [Pi.single_apply, d]),
    fun j _ _ e => (Y.e.lift_reduce s z _).trans ((MvPolynomial.aeval_X ..).trans (v j _ _ e))⟩
  simp only [Embedded.unit, Embedded.lift_degree, d, Embedded.system, ← map_zsmul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  simp only [← map_sub, ← map_sum]
  refine X.e.generated (Finset.sum_nonneg (N := _ → ℤ) fun j _ i => ?_)
  obtain rfl | e := eq_or_ne i (π j)
  exacts [by simp; simp [Blocks.units, b], by simp [-Blocks.cast_units, e]]

theorem isBlock_fst (X Y : Obj) : IsBlock (fst X Y) .inl := ⟨fun _ => rfl, fun _ => rfl,
  fun j => Prod.ext (congrArg X.e.degree (funext fun i => congrFun (Sum.elim_single_zero j 1) (.inl i))) (map_zero Y.e.degree).symm,
  fun _ _ _ h => Fin.ext h ▸ (MvPolynomial.aeval_X (σ := (X.S.prod Y.S).Var) _ ⟨.inl _, _⟩ : X.e.prodReduce Y.e _ = _).symm⟩

theorem isBlock_snd (X Y : Obj) : IsBlock (snd X Y) .inr := ⟨fun _ => rfl, fun _ => rfl,
  fun j => Prod.ext (map_zero X.e.degree).symm (congrArg Y.e.degree (funext fun i => congrFun (Sum.elim_zero_single j 1) (.inr i))),
  fun _ _ _ h => Fin.ext h ▸ (MvPolynomial.aeval_X (σ := (X.S.prod Y.S).Var) _ ⟨.inr _, _⟩ : X.e.prodReduce Y.e _ = _).symm⟩

namespace IsBlock
variable {f : X ⟶ Y} {π : Y.S.ι → X.S.ι} (a : IsBlock f π)
include a

theorem comp {g : Y ⟶ W} {ρ} (b : IsBlock g ρ) : IsBlock (f ≫ g) (π ∘ ρ) := ⟨fun j => (b.factor j).trans (a.factor _), fun j => (b.moving j).trans (a.moving _),
  fun j => (congrArg f.map.deg (b.deg j)).trans (a.deg _), fun j v w h => (congrArg f.map.ring (b.val j v (v.cast (by rw [b.factor])) rfl)).trans (a.val _ _ w h)⟩

theorem lift {g : X ⟶ W} {ρ} (b : IsBlock g ρ) : IsBlock (lift f g) (Sum.elim π ρ) := by
  refine ⟨Sum.rec a.factor b.factor, Sum.rec a.moving b.moving, ?_, ?_⟩ <;> rintro (j | j)
  · exact (congrArg _ ((isBlock_fst Y W).deg j).symm).trans (((lift_fst f g).symm ▸ a).deg j)
  · exact (congrArg _ ((isBlock_snd Y W).deg j).symm).trans (((lift_snd f g).symm ▸ b).deg j)
  · exact fun v w h => (congrArg _ ((isBlock_fst Y W).val j v v rfl).symm).trans (((lift_fst f g).symm ▸ a).val j v w h)
  · exact fun v w h => (congrArg _ ((isBlock_snd Y W).val j v v rfl).symm).trans (((lift_snd f g).symm ▸ b).val j v w h)

omit a in
theorem eq_id {f : X ⟶ X} (a : IsBlock f id) : f = 𝟙 X := Hom.ext (X.e.hom_ext (fun v => a.val v.1 v.2 v.2 rfl) a.deg)

theorem isMap (b : π.Bijective) : ∃ σ : X.S.Iso Y.S, σ.IsMap f.map := by
  obtain ⟨e, rfl⟩ : ∃ e : _ ≃ _, ⇑e = π := ⟨.ofBijective π b, rfl⟩
  refine ⟨⟨e.symm, by simp [a.factor], by simp [a.moving]⟩, fun ⟨i, w⟩ => ?_, fun g => ?_⟩
  · have := a.val (e.symm i); rw [e.apply_symm_apply] at this; exact this _ w rfl
  · rw [degree_eq Y, degree_eq X, ← e.sum_comp]; simp [a.deg]

end IsBlock

abbrev Obj.part (X : Obj) (b : Bool) : Obj := ⟨Blocks.var ⟨fun i : {i // X.S.moving i = b} => X.S.factor i, fun _ => b⟩ Qbar⟩

theorem exists_split (X : Obj) : ∃ (f : X ⟶ X.part true ⊗ X.part false) (g : _) (π : _), IsBlock f π ∧ π.Bijective ∧ f ≫ g = 𝟙 X := by
  let e : (X.part true ⊗ X.part false).S.ι ≃ X.S.ι := (Equiv.sumCongr (.refl _) (.subtypeEquivRight (by simp))).trans (.sumCompl (X.S.moving · = true))
  obtain ⟨f, a⟩ := exists_block e (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (·.2.symm) (·.2.symm))
  obtain ⟨g, b⟩ := exists_block e.symm (by simp [a.factor]) (by simp [a.moving])
  exact ⟨f, g, e, a, e.bijective, (e.self_comp_symm ▸ a.comp b).eq_id⟩

end GaussianVarieties.Weil
