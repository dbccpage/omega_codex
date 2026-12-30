import Gln.Results.AllFields.FiniteOrderAutomorphisms.Statement
import Gln.AlgebraicGeometry.Flattening.NagataMain

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace MainClauses.ArithmeticGeometry.FiniteType

namespace Equivariant

variable {S P U : Scheme.{0}}

theorem exists_power (g : P ⟶ S) [IsProper g] (ι : Type) [Finite ι] : ∃ (Q : Scheme.{0}) (q : Q ⟶ S) (p : ι → (Q ⟶ P)), IsProper q ∧ (∀ i, p i ≫ g = q) ∧
    (∀ (T : Scheme.{0}) (t : T ⟶ S) (s : ι → (T ⟶ P)), (∀ i, s i ≫ g = t) → ∃ l, l ≫ q = t ∧ ∀ i, l ≫ p i = s i) ∧
    ∀ (T : Scheme.{0}) (l l' : T ⟶ Q), l ≫ q = l' ≫ q → (∀ i, l ≫ p i = l' ≫ p i) → l = l' := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨Q, q, p, h, w, lift, ext⟩ := ih
    refine ⟨Q, q, fun i => p (e.symm i), h, fun i => w _, fun T t s hs => ?_, fun T l l' a b => ext T l l' a fun i => ?_⟩
    · obtain ⟨l, a, b⟩ := lift T t (fun i => s (e i)) fun i => hs _
      exact ⟨l, a, fun i => (b _).trans (congrArg s (e.apply_symm_apply i))⟩
    · simpa only [e.symm_apply_apply] using b (e i)
  | h_empty =>
    exact ⟨S, 𝟙 S, PEmpty.elim, inferInstance, fun i => i.elim, fun T t _ _ => ⟨t, Category.comp_id t, fun i => i.elim⟩, fun T l l' a _ => by
      simpa only [Category.comp_id] using a⟩
  | h_option ih =>
    obtain ⟨Q, q, p, h, w, lift, ext⟩ := ih
    refine ⟨pullback q g, pullback.fst q g ≫ q, fun i => i.elim (pullback.snd q g) fun i => pullback.fst q g ≫ p i, inferInstance, ?_, fun T t s hs => ?_,
      fun T l l' a b => pullback.hom_ext (ext T _ _ ?_ fun i => ?_) (b none)⟩
    · rintro (_ | i)
      · exact pullback.condition.symm
      · exact (Category.assoc _ _ _).trans (congrArg _ (w i))
    · obtain ⟨l, a, b⟩ := lift T t (fun i => s (some i)) fun i => hs _
      refine ⟨pullback.lift l (s none) (a.trans (hs none).symm), (pullback.lift_fst_assoc _ _ _ _).trans a, ?_⟩
      rintro (_ | i)
      · exact pullback.lift_snd _ _ _
      · exact (pullback.lift_fst_assoc _ _ _ _).trans (b i)
    · rwa [Category.assoc, Category.assoc]
    · rw [Category.assoc, Category.assoc]
      exact b (some i)

theorem extend (h : U ⟶ P) (a : U ⟶ U) (σ : P ⟶ P) (w : a ≫ h = h ≫ σ) :
    ∃ b : h.image ⟶ h.image, b ≫ h.imageι = h.imageι ≫ σ ∧ a ≫ h.toImage = h.toImage ≫ b := by
  have e : h.imageι.ker = h.ker := h.ker.ker_subschemeι
  have le : h.imageι.ker ≤ (h.imageι ≫ σ).ker := by
    rw [Scheme.Hom.ker_comp, e, ← Scheme.Hom.ker_comp, ← w]
    exact a.le_ker_comp h
  refine ⟨_, IsClosedImmersion.lift_fac _ _ le, ?_⟩
  rw [← cancel_mono h.imageι, Category.assoc, Category.assoc, IsClosedImmersion.lift_fac, ← Category.assoc h.toImage, h.toImage_imageι, w]

theorem exists_action (j : U ⟶ P) (g : P ⟶ S) [IsOpenImmersion j] [IsProper g] [QuasiCompact (j ≫ g)] {Γ : Type} [Group Γ] [Finite Γ] (a : Γ → (U ⟶ U))
    (base : ∀ γ, a γ ≫ j ≫ g = j ≫ g) (one : a 1 = 𝟙 U) (mul : ∀ γ δ, a (γ * δ) = a δ ≫ a γ) :
    ∃ (X : Scheme.{0}) (i : U ⟶ X) (f : X ⟶ S) (b : Γ → (X ⟶ X)), IsOpenImmersion i ∧ IsProper f ∧ i ≫ f = j ≫ g ∧ (∀ γ, b γ ≫ f = f) ∧ b 1 = 𝟙 X ∧
      (∀ γ δ, b (γ * δ) = b δ ≫ b γ) ∧ ∀ γ, a γ ≫ i = i ≫ b γ := by
  obtain ⟨Q, q, p, _, w, lift, ext⟩ := exists_power g Γ
  obtain ⟨h, hq, hp⟩ := lift U (j ≫ g) (fun δ => a δ ≫ j) fun δ => (Category.assoc _ _ _).trans (base δ)
  choose σ σq σp using fun γ => lift Q q (fun δ => p (δ * γ)) fun δ => w _
  have comm (γ : Γ) : a γ ≫ h = h ≫ σ γ := ext U _ _ (by rw [Category.assoc, Category.assoc, σq, hq, base]) fun δ => by
    rw [Category.assoc, Category.assoc, σp, hp, hp, mul, Category.assoc]
  choose b hb hab using fun γ => extend h (a γ) (σ γ) (comm γ)
  have : IsImmersion (h ≫ p 1) := by
    rw [hp, one]
    infer_instance
  have := IsImmersion.of_comp h (p 1)
  have : QuasiCompact (h ≫ q) := by rwa [hq]
  have := QuasiCompact.of_comp h q
  have σ₁ : σ 1 = 𝟙 Q := ext Q _ _ (by rw [σq, Category.id_comp]) fun δ => by rw [σp, mul_one, Category.id_comp]
  have σ₂ (γ δ : Γ) : σ (γ * δ) = σ δ ≫ σ γ := ext Q _ _ (by rw [Category.assoc, σq, σq, σq]) fun η => by rw [Category.assoc, σp, σp, σp, mul_assoc]
  refine ⟨_, h.toImage, h.imageι ≫ q, b, inferInstance, inferInstance, by rw [← Category.assoc, h.toImage_imageι, hq], fun γ => ?_, ?_, fun γ δ => ?_, hab⟩
  · rw [← Category.assoc, hb, Category.assoc, σq]
  · rw [← cancel_mono h.imageι, hb, σ₁, Category.id_comp, Category.comp_id]
  · rw [← cancel_mono h.imageι, hb, σ₂, Category.assoc, hb, ← Category.assoc (b δ), hb, Category.assoc]

end Equivariant

theorem equivariantCompactifications (F : Type) [Field F] : EquivariantCompactifications F := by
  rintro U u ⟨_, _, _⟩ Γ _ _ a
  obtain ⟨P, j, g, _, _, rfl⟩ := FlatteningTheory.nagata _ U u
  obtain ⟨X, i, f, b, _, hf, w, base, one, mul, comm⟩ := Equivariant.exists_action j g (fun γ => (a γ).left) (fun γ => Over.w (a γ))
    (congrArg CommaMorphism.left a.map_one) fun γ δ => congrArg CommaMorphism.left (a.map_mul γ δ)
  let c : Γ →* End (Over.mk f) :=
    { toFun γ := Over.homMk (b γ) (base γ)
      map_one' := Over.OverMorphism.ext one
      map_mul' γ δ := Over.OverMorphism.ext (mul γ δ) }
  have keep (γ : Γ) (x : X) (hx : x ∈ i.opensRange) : b γ x ∈ i.opensRange := by
    obtain ⟨y, rfl⟩ := hx
    rw [← Scheme.Hom.comp_apply, ← comm, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  refine ⟨X, i, ‹_›, f, c, hf, w, fun γ => ⟨comm γ, c.isOfFinOrder (isOfFinOrder_of_finite γ), le_antisymm (fun x hx => ?_) (keep γ)⟩⟩
  have := keep γ⁻¹ (b γ x) hx
  rwa [← Scheme.Hom.comp_apply, ← mul, inv_mul_cancel, one] at this

end MainClauses.ArithmeticGeometry.FiniteType
