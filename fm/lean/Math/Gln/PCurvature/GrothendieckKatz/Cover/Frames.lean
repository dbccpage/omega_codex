import Gln.PCurvature.GrothendieckKatz.Cover.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module

namespace GrothendieckKatz

namespace Frames

open SheafOfModules

variable {C : Type} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{0}}
  {M : SheafOfModules.{0} R}

theorem strongRankCondition_end_unit (hR : ∀ (V : Cᵒᵖ) (a b : R.obj.obj V), a * b = b * a)
    (V : Cᵒᵖ) (hV : Nontrivial (R.obj.obj V)) :
    StrongRankCondition (CategoryTheory.End (unit R)) := by
  have comm (W : Cᵒᵖ) (f g : R.obj.obj W →ₗ[R.obj.obj W] R.obj.obj W) : f (g 1) = g (f 1) :=
    calc f (g 1) = g 1 * f 1 := by rw [← smul_eq_mul, ← f.map_smul, smul_eq_mul, mul_one]
      _ = g (f 1) := by rw [hR, ← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
  have comp_comm (f g : unit R ⟶ unit R) : g ≫ f = f ≫ g :=
    (unit R).unitHomEquiv.injective <| PresheafOfModules.sections_ext _ _ fun W =>
      comm W (f.val.app W).hom (g.val.app W).hom
  let _ : CommRing (CategoryTheory.End (unit R)) := { mul_comm := comp_comm }
  have : Nontrivial (CategoryTheory.End (unit R)) := ⟨1, 0, fun h => one_ne_zero (α := R.obj.obj V)
    (congrArg (fun f : unit R ⟶ unit R => ((unit R).unitHomEquiv f).val V) h)⟩
  exact commRing_strongRankCondition _

section Generators

variable [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  (σ τ : M.GeneratingSections)

def generator (i : σ.I) : unit R ⟶ M := M.unitHomEquiv.symm (σ.s i)

theorem generator_eq (i : σ.I) : generator σ i = ιFree i ≫ σ.π := by
  rw [← unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply, generator]

theorem eq_of_generator_comp {N : SheafOfModules.{0} R} {f g : M ⟶ N}
    (h : ∀ i, generator σ i ≫ f = generator σ i ≫ g) : f = g := by
  simp only [generator_eq, Category.assoc] at h
  exact (cancel_epi σ.π).mp (Cofan.IsColimit.hom_ext (isColimitFreeCofan σ.I) _ _ h)

theorem exists_generator_comp [IsIso σ.π] (a : σ.I → (unit R ⟶ unit R)) :
    ∃ f : M ⟶ unit R, ∀ i, generator σ i ≫ f = a i := by
  obtain ⟨f, hf⟩ : ∃ f : free σ.I ⟶ unit R, ∀ i, ιFree i ≫ f = a i :=
    ⟨_, Cofan.IsColimit.fac (isColimitFreeCofan σ.I) a⟩
  exact ⟨inv σ.π ≫ f, fun i => by rw [generator_eq, Category.assoc, IsIso.hom_inv_id_assoc, hf]⟩

def values : (M ⟶ unit R) →ₗ[CategoryTheory.End (unit R)] σ.I → CategoryTheory.End (unit R) where
  toFun f i := generator σ i ≫ f
  map_add' f g := funext fun i => Preadditive.comp_add _ _ _ (generator σ i) f g
  map_smul' a f := funext fun i => (Category.assoc (generator σ i) f a).symm

theorem values_injective : Function.Injective (values σ) :=
  fun _ _ h => eq_of_generator_comp σ (congrFun h)

theorem finite_of_isIso [StrongRankCondition (CategoryTheory.End (unit R))] [IsIso σ.π]
    [Finite τ.I] : Finite σ.I := by
  classical
  let e := LinearEquiv.ofBijective (values σ)
    ⟨values_injective σ, fun a => (exists_generator_comp σ a).imp fun _ h => funext h⟩
  exact ((Pi.linearIndependent_single_one σ.I (CategoryTheory.End (unit R))).map'
    (values τ ∘ₗ e.symm.toLinearMap)
    (LinearMap.ker_eq_bot_of_injective ((values_injective τ).comp e.symm.injective))).finite

theorem exists_basis [IsIso σ.π] [Finite σ.I] (V : Cᵒᵖ) :
    ∃ b : Basis σ.I (R.obj.obj V) (M.val.obj V), ∀ i, b i = (σ.s i).val V := by
  classical
  have := Fintype.ofFinite σ.I
  choose c hc using fun j => exists_generator_comp σ fun i => if i = j then 𝟙 _ else 0
  have total : ∑ j, c j ≫ generator σ j = 𝟙 M := eq_of_generator_comp σ fun i => by
    simp [Preadditive.comp_sum, ← Category.assoc, hc, CategoryTheory.ite_comp]
  let s (i : σ.I) : M.val.obj V := (σ.s i).val V
  let coord (j : σ.I) : M.val.obj V →ₗ[R.obj.obj V] R.obj.obj V := ((c j).val.app V).hom
  have dual (i j : σ.I) (a : R.obj.obj V) : coord j (a • s i) = if i = j then a else 0 := by
    have h := hc j i
    split_ifs at h ⊢ <;> exact congrArg (fun f : unit R ⟶ unit R => (f.val.app V).hom a) h
  have expand (m : M.val.obj V) : ∑ j, coord j m • s j = m :=
    let eval : (M ⟶ M) →+ M.val.obj V := .mk' (fun f => (f.val.app V).hom m) fun _ _ => rfl
    (map_sum eval (fun j => c j ≫ generator σ j) _).symm.trans (congrArg eval total)
  have independent : LinearIndependent (R.obj.obj V) s :=
    Fintype.linearIndependent_iff.mpr fun a ha j => by
      simpa only [map_sum, dual, map_zero, Fintype.sum_ite_eq'] using congrArg (coord j) ha
  exact ⟨.mk independent fun m _ => (_root_.Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨_, expand m⟩, Basis.mk_apply _ _⟩

end Generators

section Restriction

variable [HasPullbacks C] [∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
  [∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}] {U V : C}

def restrict (σ : (M.over U).GeneratingSections) (f : V ⟶ U) : (M.over V).GeneratingSections :=
  σ.map (overMap R f) (overMapUnitIso f).symm

theorem isIso_restrict (σ : (M.over U).GeneratingSections) [IsIso σ.π] (f : V ⟶ U) :
    IsIso (restrict σ f).π :=
  inferInstanceAs (IsIso (σ.map (overMap R f) (overMapUnitIso f).symm).π)

end Restriction

theorem exists_free_generators {X : Scheme.{0}} (E : SheafOfModules.{0} X.ringCatSheaf)
    (hfree : E.IsLocallyFree) (hfinite : E.IsFiniteType) (x : X) :
    ∃ (U : X.Opens) (σ : (E.over U).GeneratingSections),
      x ∈ U ∧ IsAffineOpen U ∧ IsIso σ.π ∧ Finite σ.I := by
  obtain ⟨p, hp⟩ := hfree
  obtain ⟨q, hq⟩ := hfinite
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ _).mp p.coversTop).exists_mem x
  obtain ⟨j, hj⟩ := ((Opens.coversTop_iff _ _).mp q.coversTop).exists_mem x
  obtain ⟨U, hU, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (U := p.X i ⊓ q.X j) ⟨hi, hj⟩
  let σ := restrict (V := U) (p.generators i) (homOfLE fun _ h => (hle h).1)
  let τ := restrict (V := U) (q.generators j) (homOfLE fun _ h => (hle h).2)
  have hσ : IsIso σ.π := isIso_restrict _ _
  have : Finite τ.I := (hq.isFiniteType j).finite
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have := strongRankCondition_end_unit (R := X.ringCatSheaf.over U)
    (fun V => mul_comm (G := Γ(X, V.unop.left))) (.op (Over.mk (𝟙 U))) (X.component_nontrivial U)
  exact ⟨U, σ, hx, hU, hσ, finite_of_isIso σ τ⟩

end Frames

variable {X : Scheme.{0}} {E : X.Modules}

theorem smooth_sections (k : Type) [Field k] [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    {U : X.Opens} (hU : IsAffineOpen U) : Algebra.Smooth k Γ(X, U) :=
  (RingHom.Smooth.propertyIsLocal.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv
    ((X ↘ Spec (.of k)).appLE ⊤ U le_top)).mpr
    ((X ↘ Spec (.of k)).smooth_appLE (isAffineOpen_top _) hU le_top)

variable (E) in
theorem exists_frame [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E] (x : X) :
    ∃ (U : X.Opens) (n : ℕ) (e : Basis (Fin n) Γ(X, U) Γ(E, U)),
      x ∈ U ∧ IsAffineOpen U ∧ IsFrame e := by
  obtain ⟨U, σ, hx, hU, hσ, hI⟩ := Frames.exists_free_generators E ‹_› ‹_› x
  obtain ⟨n, ⟨ι⟩⟩ := Finite.exists_equiv_fin σ.I
  have basis (V : X.Opens) (h : V ≤ U) : ∃ b : Basis σ.I Γ(X, V) Γ(E, V),
      ∀ i, b i = (σ.s i).val (.op (Over.mk (homOfLE h))) :=
    Frames.exists_basis σ (.op (Over.mk (homOfLE h)))
  choose b hb using basis
  refine ⟨U, n, (b U le_rfl).reindex ι, hx, hU, fun V h => ⟨(b V h).reindex ι, fun i => ?_⟩⟩
  let f : Over.mk (homOfLE h) ⟶ Over.mk (homOfLE (le_refl U)) := Over.homMk (homOfLE h) rfl
  rw [Basis.reindex_apply, Basis.reindex_apply]
  exact (hb V h _).trans (((σ.s _).property f.op).symm.trans
    (congrArg (E.presheaf.map (homOfLE h).op) (hb U le_rfl _).symm))

end GrothendieckKatz
