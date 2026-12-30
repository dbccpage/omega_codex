import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs

namespace RamanujanBound.Formal
open Module Submodule Function

variable {R M N P ι κ : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]

variable (R M) in
class Coherent : Prop where
  out {A : Submodule R M} : A.FG → FinitePresentation R A

theorem Coherent.finitePresentation [Coherent R M] [Module.Finite R M] : FinitePresentation R M :=
  have := Coherent.out (Module.Finite.fg_top (R := R) (M := M))
  .of_equiv topEquiv

instance [Module.Finite R M] [Coherent R N] (f : M →ₗ[R] N) : FinitePresentation R f.range := Coherent.out (fg_range f)

theorem fg_ker [Module.Finite R M] [Coherent R N] (f : M →ₗ[R] N) : f.ker.FG := by
  simpa using FinitePresentation.fg_ker f.rangeRestrict f.surjective_rangeRestrict

theorem Coherent.of_fg_ker (h : ∀ n (f : (Fin n → R) →ₗ[R] M), f.ker.FG) : Coherent R M where
  out {A} a := by
    obtain ⟨n, f, rfl⟩ := (fg_iff_exists_fin_linearMap R M).1 a
    exact finitePresentation_of_surjective f.rangeRestrict f.surjective_rangeRestrict (by simpa using h n f)

theorem Coherent.of_injective [Coherent R N] (f : M →ₗ[R] N) (h : Injective f) : Coherent R M :=
  .of_fg_ker fun _ g => LinearMap.ker_comp_of_ker_eq_bot g (LinearMap.ker_eq_bot.2 h) ▸ fg_ker (f ∘ₗ g)

instance [Coherent R M] (A : Submodule R M) : Coherent R A := .of_injective _ A.injective_subtype

theorem fg_inf_comap [Coherent R N] (f : M →ₗ[R] N) {A : Submodule R M} {B : Submodule R N} (a : A.FG) (b : B.FG) : (A ⊓ B.comap f).FG := by
  have := Module.Finite.of_fg a
  have := Module.Finite.of_fg b
  convert (fg_ker ((f ∘ₗ A.subtype).coprod (-B.subtype))).map (A.subtype ∘ₗ .fst R A B) using 1
  refine le_antisymm (fun x h => ⟨(⟨x, h.1⟩, ⟨f x, h.2⟩), by simp, rfl⟩) ?_
  rintro _ ⟨⟨x, y⟩, h, rfl⟩
  have h : f x = y := by simpa [add_neg_eq_zero] using h
  exact ⟨x.2, by simp [h]⟩

theorem fg_comap [Module.Finite R M] [Coherent R N] (f : M →ₗ[R] N) {B : Submodule R N} (h : B.FG) : (B.comap f).FG := by
  simpa using fg_inf_comap f Module.Finite.fg_top h

theorem fg_inf [Coherent R M] {A B : Submodule R M} (a : A.FG) (b : B.FG) : (A ⊓ B).FG := fg_inf_comap .id a b

theorem Coherent.quotient [Coherent R M] {A : Submodule R M} (h : A.FG) : Coherent R (M ⧸ A) := .of_fg_ker fun _ f => by
  obtain ⟨g, rfl⟩ := projective_lifting_property A.mkQ f A.mkQ_surjective
  simpa [LinearMap.ker_comp] using fg_comap g h

theorem Coherent.of_exact [Coherent R M] [Coherent R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Exact f g) (i : Injective f) : Coherent R N :=
  .of_fg_ker fun _ u => by
    have := Module.Finite.of_fg (fg_ker (g ∘ₗ u))
    have : Coherent R f.range := .of_injective _ (LinearEquiv.ofInjective f i).symm.injective
    have m : ∀ x ∈ (g ∘ₗ u).ker, u x ∈ f.range := fun x hx => (h _).1 hx
    have := (fg_ker (u.restrict m)).map (g ∘ₗ u).ker.subtype
    rwa [LinearMap.ker_restrict, map_comap_subtype, inf_of_le_right (LinearMap.ker_le_ker_comp ..)] at this

instance [Coherent R M] [Coherent R N] : Coherent R (M × N) := .of_exact (Exact.inl_snd (R := R)) LinearMap.inl_injective

instance [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Coherent R (M i)] : Coherent R (∀ i, M i) :=
  .of_fg_ker fun _ u => by
    have := Fintype.ofFinite ι
    have (s : Finset ι) : (s.inf fun i => (LinearMap.proj i ∘ₗ u).ker).FG := by
      induction s using Finset.cons_induction with
      | empty => exact Module.Finite.fg_top
      | cons i s _ ih => rw [Finset.inf_cons, inf_comm]; exact fg_inf_comap _ ih fg_bot
    convert this .univ using 1
    ext; simp [funext_iff]

theorem finite_of_exact [Module.Finite R M] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Exact f g) (r : g.range.FG) : Module.Finite R N :=
  ⟨fg_of_fg_map_of_fg_inf_ker g (by simpa) (by simp [h.linearMap_ker_eq])⟩

instance instFinitePresentationQuotientSubmoduleOfFiniteSubtypeMem [FinitePresentation R M] (A : Submodule R M) [Module.Finite R A] : FinitePresentation R (M ⧸ A) :=
  finitePresentation_of_surjective A.mkQ A.mkQ_surjective (by simpa using Submodule.FG.of_finite)

variable [IsRankRing R]

variable (R) in
theorem exists_smul_self [h : Projective R M] (x : M) : ∃ φ : M →ₗ[R] R, φ x • x = x := by
  classical
  obtain ⟨s, hs⟩ := h.out
  suffices ∀ (t : Finset M) (x : M), (∀ i ∉ t, s x i = 0) → ∃ φ : M →ₗ[R] R, φ x • x = x from this (s x).support x (by simp)
  intro t
  induction t using Finset.induction with
  | empty => exact fun x h => ⟨0, hs.injective (by ext i; simp [h i])⟩
  | insert i t _ ih =>
    intro x h
    obtain ⟨b, hb⟩ := IsRankRing.regular (s x i)
    obtain ⟨ψ, e⟩ := ih (x - (s x i * b) • x) fun j hj => by
      obtain rfl | n := eq_or_ne j i
      · simp [hb]
      · simp [h j (by simp [n, hj])]
    let φ : M →ₗ[R] R := (Finsupp.lapply i ∘ₗ s).smulRight b
    refine ⟨φ + (ψ ∘ₗ (.id - φ.smulRight x)).smulRight (1 - φ x), ?_⟩
    change (s x i * b + ψ (x - (s x i * b) • x) * (1 - s x i * b)) • x = x
    rw [add_smul, mul_smul (ψ _), sub_smul, one_smul, e, add_sub_cancel]

theorem exists_isProj [Projective R M] {A : Submodule R M} (h : A.FG) : ∃ f : M →ₗ[R] M, LinearMap.IsProj A f := by
  induction A, h using fg_sup_span_induction with
  | bot => exact ⟨0, by simp, by simp⟩
  | sup A x _ ih =>
    obtain ⟨f, m, i⟩ := ih
    obtain ⟨φ, e⟩ := exists_smul_self R (x - f x)
    let g := f + (φ ∘ₗ (.id - f)).smulRight (x - f x)
    have hg (y) : g y = f y + φ (y - f y) • (x - f x) := rfl
    have : A ⊔ (R ∙ x) ≤ LinearMap.eqLocus g .id :=
      sup_le (fun y hy => by simp [hg, i y hy]) ((span_singleton_le_iff_mem _ _).2 ((hg x).trans (by rw [e]; simp)))
    exact ⟨g, fun y => add_mem (mem_sup_left (m y)) (smul_mem _ _ (sub_mem (mem_sup_right (mem_span_singleton_self x)) (mem_sup_left (m x)))), this⟩

theorem exists_isCompl [Projective R M] {A : Submodule R M} (h : A.FG) : ∃ B, IsCompl A B :=
  let ⟨_, h⟩ := exists_isProj h; ⟨_, h.isCompl⟩

theorem projective_of_fg [Projective R M] {A : Submodule R M} (h : A.FG) : Projective R A :=
  let ⟨_, h⟩ := exists_isProj h; .of_split A.subtype h.codRestrict (LinearMap.ext h.codRestrict_apply_cod)

instance [Projective R M] : Coherent R M where
  out {A} a := have := projective_of_fg a; have := Module.Finite.of_fg a; finitePresentation_of_projective R A

variable (R M) in
theorem projective_of_finitePresentation [FinitePresentation R M] : Projective R M := by
  obtain ⟨n, f, s⟩ := Module.Finite.exists_fin' R M
  obtain ⟨B, c⟩ := exists_isCompl (FinitePresentation.fg_ker f s)
  let e := (f.quotKerEquivOfSurjective s).symm.trans (quotientEquivOfIsCompl _ _ c)
  have := Module.Finite.equiv e
  have := projective_of_fg (A := B) .of_finite
  exact .of_equiv e.symm

instance [FinitePresentation R M] : Coherent R M := have := projective_of_finitePresentation R M; inferInstance

instance [FinitePresentation R M] [Coherent R N] (f : M →ₗ[R] N) : FinitePresentation R f.ker := Coherent.out (fg_ker f)

theorem exists_linear_inner_inverse [Module.Finite R M] [Projective R N] (f : M →ₗ[R] N) : ∃ g : N →ₗ[R] M, ∀ x, f (g (f x)) = f x := by
  obtain ⟨_, h⟩ := exists_isProj (fg_range f)
  obtain ⟨g, e⟩ := projective_lifting_property f.rangeRestrict h.codRestrict f.surjective_rangeRestrict
  exact ⟨g, fun x => (congrArg Subtype.val (LinearMap.congr_fun e (f x))).trans (h.map_id _ ⟨x, rfl⟩)⟩

theorem exists_idempotent {I : Ideal R} (h : Submodule.FG I) : ∃ e, e * e = e ∧ I = R ∙ e := by
  obtain ⟨f, m, i⟩ := exists_isProj h
  have (a) (h : a ∈ I) : a * f 1 = a := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, i a h]
  exact ⟨f 1, this _ (m 1), le_antisymm (fun a h => mem_span_singleton.2 ⟨a, this a h⟩) ((span_singleton_le_iff_mem _ _).2 (m 1))⟩

theorem exists_matrix_inner_inverse [Fintype ι] [Fintype κ] (w : Matrix ι κ R) : ∃ x : Matrix κ ι R, w * x * w = w := by
  classical
  obtain ⟨g, e⟩ := exists_linear_inner_inverse w.toLinearMapRight'
  refine ⟨Matrix.toLinearMapRight'.symm g, Matrix.toLinearMapRight'.injective (LinearMap.ext fun x => ?_)⟩
  rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_mul, LinearEquiv.apply_symm_apply]
  exact e x

end RamanujanBound.Formal
