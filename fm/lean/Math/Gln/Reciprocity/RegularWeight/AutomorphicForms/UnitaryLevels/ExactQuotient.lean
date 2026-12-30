import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.Devissage
import Gln.Reciprocity.RegularWeight.Families.Classicality.CochainExactness
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.NoCompanionPoint
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace RelationQuotientExactness
open Classicality

section step
variable {R V₁ V₂ V₃ : Type} [CommRing R] [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup V₃] [Module R V₃]

theorem stepMem (f : V₁ →ₗ[R] V₂) (g : V₂ →ₗ[R] V₃) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (r N : R) (h2 : ∀ v : V₂, (r * N) • v = 0)
    (h3 : ∀ v : V₃, r • v = 0 → ∃ v', v = N • v') (x : V₁) (x₂ : V₂) (hx : f x = r • x₂) : ∃ u, x = r • u := by
  have h0 : r • g x₂ = 0 := by rw [← map_smul, ← hx]; exact hfg.apply_apply_eq_zero x
  obtain ⟨v₃, hv₃⟩ := h3 _ h0
  obtain ⟨v₂, rfl⟩ := hg v₃
  have : g (x₂ - N • v₂) = 0 := by rw [map_sub, map_smul, hv₃, sub_self]
  obtain ⟨u, hu⟩ := (hfg _).1 this
  refine ⟨u, hf ?_⟩
  rw [hx, map_smul, hu, smul_sub, smul_smul, h2, sub_zero]

theorem smulTop_le (f : V₁ →ₗ[R] V₂) (I : Ideal R) : (I • ⊤ : Submodule R V₁) ≤ (I • ⊤ : Submodule R V₂).comap f := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top

theorem map_smulTop (g : V₂ →ₗ[R] V₃) (hg : Function.Surjective g) (I : Ideal R) :
    (I • ⊤ : Submodule R V₂).map g = I • ⊤ := by
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hg]

theorem quoExact (f : V₁ →ₗ[R] V₂) (g : V₂ →ₗ[R] V₃) (hg : Function.Surjective g) (hfg : Function.Exact f g) (I : Ideal R)
    (hI : ∀ x, f x ∈ (I • ⊤ : Submodule R V₂) → x ∈ (I • ⊤ : Submodule R V₁)) :
    Function.Injective ((I • ⊤ : Submodule R V₁).mapQ _ f (smulTop_le f I)) ∧
    Function.Surjective ((I • ⊤ : Submodule R V₂).mapQ _ g (smulTop_le g I)) ∧
    Function.Exact ((I • ⊤ : Submodule R V₁).mapQ _ f (smulTop_le f I)) ((I • ⊤ : Submodule R V₂).mapQ _ g (smulTop_le g I)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]; exact hI x hx
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y => obtain ⟨x, rfl⟩ := hg y; exact ⟨Submodule.Quotient.mk x, rfl⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        rw [← map_smulTop g hg] at hy
        obtain ⟨i, hi, hgi⟩ := hy
        obtain ⟨u, hu⟩ := (hfg (y - i)).1 (by rw [map_sub, hgi, sub_self])
        refine ⟨Submodule.Quotient.mk u, ?_⟩
        rw [Submodule.mapQ_apply, hu, Submodule.Quotient.eq, sub_sub_cancel_left]
        exact Submodule.neg_mem _ hi
      · rintro ⟨x, hx⟩
        induction x using Submodule.Quotient.induction_on with
        | H x =>
          rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hx
          have := smulTop_le g I hx
          rw [Submodule.mem_comap, map_sub, hfg.apply_apply_eq_zero, zero_sub] at this
          exact (Submodule.neg_mem_iff _).1 this
end step

section ind
variable {R ι V V₁ V₂ V₃ : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup V₂] [Module R V₂] [AddCommGroup V₃] [Module R V₃] (δ : ι → Rˣ) (P y : ι → R) (M : ℕ)
def Ids (V : Type) [AddCommGroup V] [Module R V] : Prop := ∀ l (v : V), (y l * (1 + P l)) • v = v ∧ (δ l * y l) ^ M • v = v
def QuotientFirstExactness (V : Type) [AddCommGroup V] [Module R V] : Prop := ∀ (S : Set ι) (l : ι), l ∉ S →
  ∀ v : V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R V),
    ((δ l : R) * y l - 1) • v = 0 → ∃ v', v = (∑ i ∈ Finset.range M, ((δ l : R) * y l) ^ i) • v'
variable {δ P y M}

theorem rel_eq (h : Ids δ P y M V) (l : ι) (v : V) :
    ((δ l : R) - 1 - P l) • v = (1 + P l) • (((δ l : R) * y l - 1) • v) := by
  conv_rhs => rw [sub_smul, one_smul, smul_sub, smul_smul,
    show (1 + P l) * ((δ l : R) * y l) = (δ l : R) * (y l * (1 + P l)) by ring, mul_smul, (h l v).1]
  simp only [sub_smul, add_smul, one_smul]; abel

theorem rel_y (h : Ids δ P y M V) (l : ι) (v : V) :
    y l • (((δ l : R) - 1 - P l) • v) = ((δ l : R) * y l - 1) • v := by
  rw [smul_smul, show y l * ((δ l : R) - 1 - P l) = (δ l : R) * y l - y l * (1 + P l) by ring, sub_smul, (h l v).1,
    sub_smul, one_smul]

theorem rel_N (h : Ids δ P y M V) (l : ι) (v : V) :
    (((δ l : R) - 1 - P l) * ∑ i ∈ Finset.range M, ((δ l : R) * y l) ^ i) • v = 0 := by
  rw [mul_smul, rel_eq h, smul_smul ((δ l : R) * y l - 1), mul_geom_sum, sub_smul, (h l v).2, one_smul, sub_self, smul_zero]

theorem ids_quo (h : Ids δ P y M V) (N : Submodule R V) : Ids δ P y M (V ⧸ N) := fun l v => by
  induction v using Submodule.Quotient.induction_on with
  | H v => exact ⟨by rw [← Submodule.Quotient.mk_smul, (h l v).1], by rw [← Submodule.Quotient.mk_smul, (h l v).2]⟩

theorem mem_insert (I : Ideal R) (r : R) (v : V) :
    v ∈ ((Ideal.span {r} ⊔ I) • ⊤ : Submodule R V) ↔ ∃ u, v - r • u ∈ (I • ⊤ : Submodule R V) := by
  rw [Submodule.sup_smul, Submodule.mem_sup, Submodule.ideal_span_singleton_smul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ha
    exact ⟨u, by rwa [add_sub_cancel_left]⟩
  · rintro ⟨u, hu⟩
    exact ⟨r • u, (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨u, trivial, rfl⟩, _, hu, add_sub_cancel _ _⟩

theorem elimS_insert (S : Finset ι) (l : ι) :
    relationIdealOn δ P ↑(insert l S) = Ideal.span {(δ l : R) - 1 - P l} ⊔ relationIdealOn δ P ↑S := by
  unfold relationIdealOn; rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]

theorem quoInj (f : V₁ →ₗ[R] V₂) (g : V₂ →ₗ[R] V₃) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (h2 : Ids δ P y M V₂) (h3 : Ids δ P y M V₃) (k3 : QuotientFirstExactness δ P y M V₃) (S : Finset ι) :
    ∀ x, f x ∈ (relationIdealOn δ P ↑S • ⊤ : Submodule R V₂) → x ∈ (relationIdealOn δ P ↑S • ⊤ : Submodule R V₁) := by
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    have e : relationIdealOn δ P (↑(∅ : Finset ι)) = ⊥ := by simp [relationIdealOn]
    rw [e, Submodule.bot_smul, Submodule.mem_bot] at hx ⊢
    exact hf (by rw [hx, map_zero])
  | insert l S hl ih =>
    intro x hx
    rw [elimS_insert, mem_insert] at hx ⊢
    obtain ⟨x₂, hx₂⟩ := hx
    obtain ⟨hi, hs, he⟩ := quoExact f g hg hfg _ ih
    set I := relationIdealOn δ P ↑S
    have key := stepMem _ _ hi hs he ((δ l : R) - 1 - P l) (∑ i ∈ Finset.range M, ((δ l : R) * y l) ^ i)
      (fun v => by induction v using Submodule.Quotient.induction_on with
        | H v => rw [← Submodule.Quotient.mk_smul, rel_N h2, Submodule.Quotient.mk_zero])
      (fun v hv => k3 (↑S) l (by exact_mod_cast hl) v (by rw [← rel_y (ids_quo h3 _), hv, smul_zero]))
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk x₂)
      (by rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]; exact hx₂)
    obtain ⟨u, hu⟩ := key
    induction u using Submodule.Quotient.induction_on with
    | H u => exact ⟨u, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hu; exact hu⟩

end ind

end RelationQuotientExactness
end IntegralDuality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace QuotientNormIso
open Classicality IntegralDuality.RelationQuotientExactness

variable {R ι V : Type} [CommRing R] [AddCommGroup V] [Module R V] {δ : ι → Rˣ} {P y : ι → R} {M : ℕ}

def QuotientSecondExactness (δ : ι → Rˣ) (P y : ι → R) (M : ℕ) (V : Type) [AddCommGroup V] [Module R V] : Prop := ∀ (S : Set ι) (l : ι), l ∉ S →
  ∀ v : V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R V),
    (∑ i ∈ Finset.range M, ((δ l : R) * y l) ^ i) • v = 0 → ∃ v', v = ((δ l : R) * y l - 1) • v'

abbrev nm (δ : ι → Rˣ) (y : ι → R) (M : ℕ) (l : ι) : R := ∑ i ∈ Finset.range M, ((δ l : R) * y l) ^ i
abbrev nmS (δ : ι → Rˣ) (y : ι → R) (M : ℕ) (S : Finset ι) : R := ∏ l ∈ S, nm δ y M l

theorem delta_mul_smul_nm_smul (h : Ids δ P y M V) (l : ι) (v : V) : ((δ l : R) * y l) • (nm δ y M l • v) = nm δ y M l • v := by
  have e : ((δ l : R) * y l - 1) • (nm δ y M l • v) = 0 := by
    rw [smul_smul, mul_geom_sum, sub_smul, (h l v).2, one_smul, sub_self]
  rw [sub_smul, one_smul, sub_eq_zero] at e; exact e

theorem quo_zero_iff (N : Submodule R V) (x : V) : (Submodule.Quotient.mk x : V ⧸ N) = 0 ↔ x ∈ N :=
  Submodule.Quotient.mk_eq_zero N

theorem normIso (h : Ids δ P y M V) (k1 : QuotientFirstExactness δ P y M V) (k2 : QuotientSecondExactness δ P y M V) (S : Finset ι) :
    (∀ x : V, x ∈ (relationIdealOn δ P ↑S • ⊤ : Submodule R V) → nmS δ y M S • x = 0) ∧
    (∀ x : V, nmS δ y M S • x = 0 → x ∈ (relationIdealOn δ P ↑S • ⊤ : Submodule R V)) ∧
    (∀ v : V, (∀ l ∈ S, ((δ l : R) * y l) • v = v) → ∃ x, nmS δ y M S • x = v) ∧
    (∀ x : V, ∀ l ∈ S, ((δ l : R) * y l) • (nmS δ y M S • x) = nmS δ y M S • x) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : relationIdealOn δ P (↑(∅ : Finset ι)) = ⊥ := by simp [relationIdealOn]
    simp only [nmS, Finset.prod_empty, one_smul, e, Submodule.bot_smul, Submodule.mem_bot]
    exact ⟨fun x hx => hx, fun x hx => hx, fun v _ => ⟨v, rfl⟩, fun x l hl => by simp at hl⟩
  | insert l S hl ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hp : nmS δ y M (insert l S) = nm δ y M l * nmS δ y M S := Finset.prod_insert hl
    have hlS : l ∉ (↑S : Set ι) := by exact_mod_cast hl
    simp only [hp, elimS_insert, mem_insert]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x ⟨u, hu⟩
      have : x = ((δ l : R) - 1 - P l) • u + (x - ((δ l : R) - 1 - P l) • u) := by abel
      rw [mul_smul, this, smul_add, smul_add, i1 _ hu, smul_zero, add_zero, smul_comm (nmS δ y M S) ((δ l : R) - 1 - P l) u, ← mul_smul,
        mul_comm (nm δ y M l), rel_N h]
    · intro x hx
      rw [mul_smul, smul_comm] at hx
      have h1 := i2 _ hx
      obtain ⟨v', hv'⟩ := k2 (↑S) l hlS (Submodule.Quotient.mk x) (by
        rw [← Submodule.Quotient.mk_smul, quo_zero_iff]; exact h1)
      induction v' using Submodule.Quotient.induction_on with
      | H v' =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← rel_y h] at hv'
        rw [smul_comm (y l)] at hv'
        exact ⟨y l • v', hv'⟩
    · intro v hv
      obtain ⟨x₀, rfl⟩ := i3 v fun k hk => hv k (Finset.mem_insert_of_mem hk)
      have e0 : nmS δ y M S • (((δ l : R) * y l - 1) • x₀) = 0 := by
        rw [smul_comm, sub_smul, one_smul, hv l (Finset.mem_insert_self l S), sub_self]
      obtain ⟨x₁, hx₁⟩ := k1 (↑S) l hlS (Submodule.Quotient.mk x₀) (by
        rw [← Submodule.Quotient.mk_smul, quo_zero_iff]; exact i2 _ e0)
      induction x₁ using Submodule.Quotient.induction_on with
      | H x₁ =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hx₁
        refine ⟨x₁, ?_⟩
        rw [mul_smul, smul_comm, ← sub_eq_zero, ← smul_sub, ← neg_sub, smul_neg, i1 _ hx₁, neg_zero]
    · intro x k hk
      have e : (nm δ y M l * nmS δ y M S) • x = nm δ y M l • (nmS δ y M S • x) := mul_smul _ _ _
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [e]; exact delta_mul_smul_nm_smul h k _
      · rw [mul_comm (nm δ y M l), mul_smul (nmS δ y M S), i4 _ k hk]
end QuotientNormIso
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality IntegralDuality.RelationQuotientExactness
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace RelationQuotientFunctor

instance quoR_add {R Γ : Type} [CommRing R] [Group Γ] (𝔞 : Ideal R) : (idealQuotientRepFunctor 𝔞 : Rep.{0} R Γ ⥤ Rep.{0} R Γ).Additive where
  map_add {X Y f g} := Rep.hom_ext (Representation.IntertwiningMap.ext (Submodule.linearMap_qext _ rfl))

section ct
variable {A R Γ ι : Type} [CommRing A] [CommRing R] [Group Γ] {C : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {M : ℕ} {δ : ι → Rˣ}
  {Pl : ι → R}
theorem ids_of (ct : CTv C M δ Pl) : ∃ y : ι → R, ∀ X : ModuleCat.{0} A, Finite X →
    Ids δ Pl y M (C.obj X).V ∧ QuotientFirstExactness δ Pl y M (C.obj X).V ∧ QuotientNormIso.QuotientSecondExactness δ Pl y M (C.obj X).V := by
  obtain ⟨y, hy⟩ := ct
  exact ⟨y, fun X hX => ⟨(hy X hX).1, fun S l hl v => ((hy X hX).2 S l hl v).1, fun S l hl v => ((hy X hX).2 S l hl v).2⟩⟩
end ct

section px
variable {A Γ ι : Type} [CommRing A] [Group Γ] [Finite ι] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]

def quotientByRelationsAtS (𝒞 : PrimeToPFunctor A Γ U R) (M : ℕ → ℕ) (δ : ∀ n, ι → (R n)ˣ) (Pl : ∀ n, ι → R n) (S : Set ι)
    (ct : ∀ n, CTv (𝒞.F n) (M n) (δ n) (Pl n)) : PrimeToPFunctor A Γ U R where
  s := 𝒞.s
  I := 𝒞.I
  κ := 𝒞.κ
  lim := 𝒞.lim
  F n := 𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (δ n) (Pl n) S)
  add n := by have := 𝒞.add n; infer_instance
  smul n X _ _ a v := by
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      show Submodule.Quotient.mk (fm (𝒞.F n) _ v) = _
      rw [𝒞.smul]; rfl
  exact n X N L _ _ _ _ _ _ φ ψ hN hI hφ hψ hex := by
    obtain ⟨i, s, e⟩ := 𝒞.exact n X N L φ ψ hN hI hφ hψ hex
    obtain ⟨y, hy⟩ := ids_of (ct n)
    have hL : Finite L := Finite.of_surjective ψ hψ
    have hS : S.Finite := S.toFinite
    have hq := quoInj (fm (𝒞.F n) φ) (fm (𝒞.F n) ψ) i s e (hy _ hN).1 (hy _ hL).1 (hy _ hL).2.1 hS.toFinset
    rw [Set.Finite.coe_toFinset] at hq
    exact quoExact (fm (𝒞.F n) φ) (fm (𝒞.F n) ψ) s e _ hq
end px

end RelationQuotientFunctor
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality IntegralDuality.RelationQuotientExactness IntegralDuality.RelationQuotientFunctor IntegralDuality.FixedLevelDevissage Classicality.CoefficientFunctorKernelLift
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace QuotientCohomologyBijection

theorem homologyMap_injective_of_bijective {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (h : ∀ j, Function.Bijective (f.f j)) (j : ℕ) :
    Function.Injective (hm f j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨z, hz⟩ := v
    have h1 : f.f j z ∈ C'.B j :=
      (Submodule.Quotient.mk_eq_zero ((C'.B j).submoduleOf (LinearMap.ker (C'.d j)))).1 hx
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show z ∈ C.B j
    cases j with
    | zero =>
      have : f.f 0 z = 0 := (Submodule.mem_bot S).1 h1
      exact (Submodule.mem_bot S).2 ((h 0).1 (by rw [this, map_zero]))
    | succ k =>
      obtain ⟨c', hc⟩ := LinearMap.mem_range.1 h1
      obtain ⟨c, rfl⟩ := (h k).2 c'
      exact LinearMap.mem_range.2 ⟨c, (h (k + 1)).1 (by rw [f.comm, hc])⟩

theorem quoBij {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)
    (hf : Function.Bijective f) (I : Ideal R) : Function.Bijective ((I • ⊤ : Submodule R V).mapQ _ f (smulTop_le f I)) := by
  let e := LinearEquiv.ofBijective f hf
  refine ⟨?_, fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      have := smulTop_le e.symm.toLinearMap I hx
      rwa [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, show f x = e x from rfl, LinearEquiv.symm_apply_apply] at this
  · induction y using Submodule.Quotient.induction_on with
    | H y => obtain ⟨x, rfl⟩ := hf.2 y; exact ⟨Submodule.Quotient.mk x, rfl⟩

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
  [F.Additive]
theorem indBij {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (h : Function.Bijective (fm F φ.1)) :
    Function.Bijective (indMap P F φ).hom := by
  constructor
  · intro f f' e
    refine Subtype.ext (funext fun g => h.1 ?_)
    exact congrArg (fun w => (show IndS P F M' from w).1 g) e
  · intro f'
    obtain ⟨v, hv⟩ := ind_lift P F φ (show IndS P F M' from f') fun g => h.2 _
    exact ⟨(show Ind P F M from v), Subtype.ext (funext fun g => hv g)⟩
end

section top
variable {A Γ 𝒢 σ Y ι : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] [Finite ι] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)]

theorem topS_of_annihilated_modules (𝒞 : PrimeToPFunctor A Γ U R) (M : ℕ → ℕ) (δ : ∀ n, ι → (R n)ˣ) (Pl : ∀ n, ι → R n)
    (ct : ∀ n, CTv (𝒞.F n) (M n) (δ n) (Pl n)) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ)
    (hred : ∀ n (X : Type) [AddCommGroup X] [Module A X], Finite X →
      Function.Bijective (fm (𝒞.F n) (𝒞.I ^ 𝒞.κ n • ⊤ : Submodule A X).mkQ))
    (hη : ∀ n (S : Set ι) (a : FiniteCoefficientModule A P.Δ), IsFiniteKilledByIdealPow 𝒞 n a.X → (∀ x ∈ 𝒞.I, ∀ v : a.X, x • v = 0) → ∀ j, D < j →
      Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (δ n) (Pl n) S)) a)) j)) :
    QuotientCohomologyVanishesAbove 𝒞 P 𝒜 ℬ D δ Pl := by
  intro n S a j hj
  have hW := powStabF P a (𝒞.I ^ 𝒞.κ n)
  have hK : IsFiniteKilledByIdealPow 𝒞 n (stableQuotient a _ hW).X := ⟨(stableQuotient a _ hW).fin, (kill_iff _).2 fun x hx v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hx trivial)⟩
  have top := topLev (quotientByRelationsAtS 𝒞 M δ Pl S ct) P 𝒜 ℬ n D (fun b hb hI => hη n S b hb hI)
    (𝒞.κ n) (stableQuotient a _ hW) hK ((kill_iff _).1 hK.2) j hj
  have hb : Function.Bijective (fm (𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (δ n) (Pl n) S)) (stableQuotientMk a _ hW).1) :=
    quoBij _ (hred n a.X a.fin) _
  haveI : (𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (δ n) (Pl n) S)).Additive := (quotientByRelationsAtS 𝒞 M δ Pl S ct).add n
  have hu := indBij P _ (stableQuotientMk a _ hW) hb
  exact @Function.Injective.subsingleton _ _ _
    (homologyMap_injective_of_bijective _ (fun k => ⟨CochainTermwiseExactness.coefficientChangeMap_injective₂ 𝒜 ℬ _ hu.1 k, CochainTermwiseExactness.coefficientChangeMap_surjective 𝒜 ℬ _ hu.2 k⟩) j) top
end top

end QuotientCohomologyBijection
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ReductionBijection

theorem redBij {A : Type} [CommRing A] (I : Ideal A) (X : Type) [AddCommGroup X] [Module A X] :
    Function.Bijective ((moduleReductionFunctor I).map (ModuleCat.ofHom (I • ⊤ : Submodule A X).mkQ)).hom := by
  have hz : ∀ v ∈ (I • ⊤ : Submodule A (X ⧸ (I • ⊤ : Submodule A X))), v = 0 := fun v hv => by
    refine Submodule.smul_induction_on hv (fun r hr w _ => ?_) (fun x y hx hy => by rw [hx, hy, add_zero])
    induction w using Submodule.Quotient.induction_on with
    | H w => rw [← Submodule.Quotient.mk_smul]; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hr trivial)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      have h1 : (I • ⊤ : Submodule A X).mkQ x ∈ (I • ⊤ : Submodule A (X ⧸ (I • ⊤ : Submodule A X))) :=
        (Submodule.Quotient.mk_eq_zero _).1 hy
      have := hz _ h1
      rw [Submodule.mkQ_apply] at this
      exact this
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      induction y using Submodule.Quotient.induction_on with
      | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}

theorem homologyReduction_of (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : Type) [AddCommGroup X] [Module A X] :
    Function.Bijective (fm (𝒞.F n) (𝒞.I ^ 𝒞.κ n • ⊤ : Submodule A X).mkQ) := by
  rw [hC.I, hC.κ]
  have hb := redBij (J ^ Λ.κ n) X
  set φ : ModuleCat.of A X ⟶ ModuleCat.of A (X ⧸ (J ^ Λ.κ n • ⊤ : Submodule A X)) :=
    ModuleCat.ofHom (J ^ Λ.κ n • ⊤ : Submodule A X).mkQ
  have hn : ∀ x z, e n _ ((𝒞.F n).map φ |>.hom x) z = ((moduleReductionFunctor _).map φ).hom (e n (ModuleCat.of A X) x z) :=
    fun x z => hC.nat n φ x z
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine hC.inj n _ (funext fun z => hb.1 ?_)
    have := hn x z
    rw [show ((𝒞.F n).map φ).hom x = fm (𝒞.F n) (J ^ Λ.κ n • ⊤ : Submodule A X).mkQ x from rfl, hx, map_zero] at this
    rw [← this, map_zero]; rfl
  · intro x'
    choose f hf using fun z => hb.2 (e n _ x' z)
    obtain ⟨x, hx⟩ := ((hC.rng n (ModuleCat.of A X) f).2 fun k hk z => hb.1 (by
      rw [hf, hf]; exact (hC.rng n _ _).1 ⟨x', rfl⟩ k hk z))
    refine ⟨x, hC.inj n _ (funext fun z => ?_)⟩
    show e n _ (((𝒞.F n).map φ).hom x) z = _
    rw [hn, hx, hf]
end

end ReductionBijection
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory
open Classicality

noncomputable section
namespace IntegralDuality
namespace KilledModuleDevissage
section
variable {A : Type} [CommRing A]

theorem kill_iff (I : Ideal A) (Y : Type) [AddCommGroup Y] [Module A Y] :
    (I • ⊤ : Submodule A Y) = ⊥ ↔ ∀ a ∈ I, ∀ v : Y, a • v = 0 := by
  rw [eq_bot_iff, Submodule.smul_le]
  simp [Submodule.mem_bot]

theorem kill_mono {I I' : Ideal A} (h : I' ≤ I) {Y : Type} [AddCommGroup Y] [Module A Y] (hY : ∀ a ∈ I, ∀ v : Y, a • v = 0) :
    ∀ a ∈ I', ∀ v : Y, a • v = 0 := fun a ha v => hY a (h ha) v

theorem kill_sub (𝔞 : Ideal A) (j : ℕ) {Y : Type} [AddCommGroup Y] [Module A Y] (hY : ∀ a ∈ 𝔞 ^ (j + 1), ∀ v : Y, a • v = 0) :
    ∀ a ∈ 𝔞 ^ j, ∀ v : (𝔞 • ⊤ : Submodule A Y), a • v = 0 := by
  intro a ha ⟨v, hv⟩
  apply Subtype.ext
  show a • v = 0
  refine Submodule.smul_induction_on hv (fun r hr y _ => ?_) (fun x y hx hy => by rw [smul_add, hx, hy, add_zero])
  rw [smul_smul]
  exact hY _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hr) y

theorem kill_sub' (I : Ideal A) (𝔞 : Ideal A) {Y : Type} [AddCommGroup Y] [Module A Y] (hY : ∀ a ∈ I, ∀ v : Y, a • v = 0) :
    ∀ a ∈ I, ∀ v : (𝔞 • ⊤ : Submodule A Y), a • v = 0 :=
  fun a ha ⟨v, _⟩ => Subtype.ext (hY a ha v)

theorem kill_quo (I : Ideal A) {Y : Type} [AddCommGroup Y] [Module A Y] (S : Submodule A Y) (hY : ∀ a ∈ I, ∀ v : Y, a • v = 0) :
    ∀ a ∈ I, ∀ v : Y ⧸ S, a • v = 0 := by
  intro a ha v
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S v
  rw [← Submodule.Quotient.mk_smul, hY a ha x, Submodule.Quotient.mk_zero]

theorem kill_top (𝔞 : Ideal A) {Y : Type} [AddCommGroup Y] [Module A Y] : ∀ a ∈ 𝔞, ∀ v : Y ⧸ (𝔞 • ⊤ : Submodule A Y), a • v = 0 := by
  intro a ha v
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha Submodule.mem_top)
end

section
variable {A Γ : Type} [CommRing A] [Group Γ] {R R' : Type} [CommRing R] [CommRing R'] (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
  (F' : ModuleCat.{0} A ⥤ Rep.{0} R' Γ) (I 𝔞 : Ideal A)

def ExI (I : Ideal A) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) : Prop := ∀ (M N L : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup L] [Module A L] (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L), Finite N → (I • ⊤ : Submodule A N) = ⊥ →
    Function.Injective φ → Function.Surjective ψ → Function.Exact φ ψ →
    Function.Injective (fm F φ) ∧ Function.Surjective (fm F ψ) ∧ Function.Exact (fm F φ) (fm F ψ)

variable {F F' I 𝔞}

theorem step (hF : ExI I F) (hF' : ExI I F') (τ : ∀ X, (F.obj X).V →+ (F'.obj X).V)
    (hn : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ Y ((F.map f).hom v) = (F'.map f).hom (τ X v)) (j : ℕ)
    (h1 : ∀ X : ModuleCat.{0} A, Finite X → (∀ a ∈ I, ∀ v : X, a • v = 0) → (∀ a ∈ 𝔞, ∀ v : X, a • v = 0) → Function.Bijective (τ X))
    (hj : ∀ X : ModuleCat.{0} A, Finite X → (∀ a ∈ I, ∀ v : X, a • v = 0) → (∀ a ∈ 𝔞 ^ j, ∀ v : X, a • v = 0) → Function.Bijective (τ X))
    (Y : Type) [AddCommGroup Y] [Module A Y] (hY : Finite Y) (hI : ∀ a ∈ I, ∀ v : Y, a • v = 0)
    (hv : ∀ a ∈ 𝔞 ^ (j + 1), ∀ v : Y, a • v = 0) : Function.Bijective (τ (ModuleCat.of A Y)) := by
  let S := (𝔞 • ⊤ : Submodule A Y)
  have e := LinearMap.exact_subtype_mkQ S
  have hi : Function.Injective S.subtype := S.injective_subtype
  have hs : Function.Surjective S.mkQ := S.mkQ_surjective
  have hIY : (I • ⊤ : Submodule A Y) = ⊥ := (kill_iff I Y).2 hI
  obtain ⟨i1, s1, e1⟩ := hF S Y (Y ⧸ S) S.subtype S.mkQ hY hIY hi hs e
  obtain ⟨i2, s2, e2⟩ := hF' S Y (Y ⧸ S) S.subtype S.mkQ hY hIY hi hs e
  have fS : Finite S := Subtype.finite
  have fQ : Finite (Y ⧸ S) := Finite.of_surjective _ hs
  have bS := hj (ModuleCat.of A S) fS (kill_sub' I 𝔞 hI) (kill_sub 𝔞 j hv)
  have bQ := h1 (ModuleCat.of A (Y ⧸ S)) fQ (kill_quo I S hI) (kill_top 𝔞)
  exact ShortFiveLemma.short5 (fm F S.subtype).toAddMonoidHom (fm F S.mkQ).toAddMonoidHom (fm F' S.subtype).toAddMonoidHom
    (fm F' S.mkQ).toAddMonoidHom (τ (ModuleCat.of A S)) (τ (ModuleCat.of A Y)) (τ (ModuleCat.of A (Y ⧸ S)))
    i2 s1 e1 e2 (fun x => hn _ x) (fun y => hn _ y) bS bQ

theorem devis (hF : ExI I F) (hF' : ExI I F') (τ : ∀ X, (F.obj X).V →+ (F'.obj X).V)
    (hn : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ Y ((F.map f).hom v) = (F'.map f).hom (τ X v)) (k : ℕ) (hk : 𝔞 ^ k ≤ I)
    (h1 : ∀ X : ModuleCat.{0} A, Finite X → (∀ a ∈ I, ∀ v : X, a • v = 0) → (∀ a ∈ 𝔞, ∀ v : X, a • v = 0) → Function.Bijective (τ X))
    (X : ModuleCat.{0} A) (hX : Finite X) (hI : ∀ a ∈ I, ∀ v : X, a • v = 0) : Function.Bijective (τ X) := by
  have key : ∀ j, ∀ X : ModuleCat.{0} A, Finite X → (∀ a ∈ I, ∀ v : X, a • v = 0) → (∀ a ∈ 𝔞 ^ (j + 1), ∀ v : X, a • v = 0) →
      Function.Bijective (τ X) := by
    intro j
    induction j with
    | zero => intro X hX hI hv; exact h1 X hX hI (fun a ha v => hv a (by rw [zero_add, pow_one]; exact ha) v)
    | succ j ih => intro X hX hI hv; exact step hF hF' τ hn (j + 1) h1 ih X hX hI hv
  exact key k X hX hI (fun a ha v => hI a (hk (Ideal.pow_le_pow_right (Nat.le_succ k) ha)) v)
end
end KilledModuleDevissage
end IntegralDuality
end
end
