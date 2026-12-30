import Gln.Reciprocity.AllWeights.Schemes.Bertini.Hyperplane

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {O R : Type} [CommRing O] [CommRing R] {N : ℕ} {X : Scheme.{0}}

structure IsSection (e : X ⟶ Space O N) (ψ : O →+* R) (t : Fin (N + 1) → R) {X₁ Y : Scheme.{0}} (f₁ : X₁ ⟶ Spec (.of R)) (p : X₁ ⟶ X)
    (c : Y ⟶ X₁) : Prop where
  square : IsPullback p f₁ (e ≫ Space.π O N) (Spec.map (CommRingCat.ofHom ψ))
  ample : IsAmpleSection c
  cut : ∀ (B : Type) [CommRing B] (ρ : R →+* B) (g : Spec (.of B) ⟶ X₁) (a : Fin (N + 1) → B), HasCoords (B := .of B) (g ≫ p ≫ e) a →
    g ≫ f₁ = Spec.map (CommRingCat.ofHom ρ) → ∃ g' : Spec (.of (B ⧸ Ideal.span {∑ l, ρ (t l) * a l})) ⟶ Y,
      IsPullback g' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) c g

theorem exists_isSection (e : X ⟶ Space O N) [IsClosedImmersion e] (ψ : O →+* R) (t : Fin (N + 1) → R) :
    ∃ (X₁ Y : Scheme.{0}) (f₁ : X₁ ⟶ Spec (.of R)) (p : X₁ ⟶ X) (c : Y ⟶ X₁), IsSection e ψ t f₁ p c := by
  obtain ⟨m, hm, hc⟩ := Space.exists_isPullback ψ N
  obtain ⟨H, c₀, amp, cut₀⟩ := exists_hyperplane t
  refine ⟨pullback e m, pullback c₀ (pullback.snd e m), pullback.snd e m ≫ Space.π R N, pullback.fst e m,
    pullback.snd c₀ (pullback.snd e m), (IsPullback.of_hasPullback e m).paste_vert hm,
    amp.of_isPullback (IsPullback.of_hasPullback c₀ (pullback.snd e m)), fun B _ ρ g a ha hg => ?_⟩
  have ha' : HasCoords (B := .of B) (g ≫ pullback.snd e m) a := by
    rw [hc, Category.assoc, ← pullback.condition]
    exact ha
  obtain ⟨g₀, h₀⟩ := cut₀ B ρ (g ≫ pullback.snd e m) a ha' (by rw [Category.assoc]; exact hg)
  refine ⟨pullback.lift g₀ (_ ≫ g) (h₀.w.trans (Category.assoc _ _ _).symm), ?_⟩
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback c₀ (pullback.snd e m))
  rw [pullback.lift_fst]
  exact h₀

namespace HyperplaneSectionPoints

theorem factors_iff {B : Type} [CommRing B] {s : B} {X₁ Y : Scheme.{0}} {c : Y ⟶ X₁} {g : Spec (.of B) ⟶ X₁}
    {g' : Spec (.of (B ⧸ Ideal.span {s})) ⟶ Y} (h : IsPullback g' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) c g) :
    (∃ y, y ≫ c = g) ↔ s = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    have h1 := h.lift_snd y (𝟙 _) (by rw [hy, Category.id_comp])
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (h.lift y (𝟙 _) (by rw [hy, Category.id_comp]))
    rw [← hφ, ← Spec.map_comp, ← Spec.map_id] at h1
    have h2 : φ.hom (Ideal.Quotient.mk (Ideal.span {s}) s) = s := congrArg (fun f => f.hom s) (Spec.map_injective h1)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self s), map_zero] at h2
    exact h2.symm
  · intro hs
    let φ : B ⧸ Ideal.span {s} →+* B := Ideal.Quotient.lift _ (RingHom.id B) (by
      intro a ha
      rw [hs, Ideal.span_singleton_zero] at ha
      exact ha)
    refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ g', ?_⟩
    have h3 : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {s})) ≫ CommRingCat.ofHom φ = 𝟙 _ := rfl
    rw [Category.assoc, h.w, ← Category.assoc, ← Spec.map_comp, h3, Spec.map_id, Category.id_comp]

end HyperplaneSectionPoints

theorem IsSection.points {e : X ⟶ Space O N} [IsClosedImmersion e] {ψ : O →+* R} {t : Fin (N + 1) → R} {X₁ Y : Scheme.{0}}
    {f₁ : X₁ ⟶ Spec (.of R)} {p : X₁ ⟶ X} {c : Y ⟶ X₁} (h : IsSection e ψ t f₁ p c) {K : Type} [Field K] (ρ : O →+* K) :
    ∃ co : Points (e ≫ Space.π O N) ρ → Fin (N + 1) → K, (∀ x, co x ≠ 0) ∧ (∀ x y, x ≠ y → LinearIndependent K ![co x, co y]) ∧
      ∀ ρ₁ : R →+* K, ρ₁.comp ψ = ρ → Nat.card (Points (c ≫ f₁) ρ₁) = Nat.card {x // ∑ l, ρ₁ (t l) * co x l = 0} := by
  choose co hco using fun x : Points (e ≫ Space.π O N) ρ => exists_coords_field (x.1 ≫ e)
  have hne : ∀ x, co x ≠ 0 := fun x hx => by
    obtain ⟨i, hi⟩ := (hco x).unit
    exact hi.ne_zero (congrFun hx i)
  refine ⟨co, hne, fun x y hxy => ?_, fun ρ₁ hρ => ?_⟩
  · rw [LinearIndependent.pair_iff' (hne x)]
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hne y (by rw [← hu, zero_smul])
    have h1 := (hco x).scale (u := u) hu0.isUnit
    have h2 : (fun l => u * co x l) = co y := hu
    rw [h2] at h1
    have h3 := h1.ext (hco y) (by rw [Category.assoc, Category.assoc, x.2, y.2])
    exact hxy (Subtype.ext ((cancel_mono e).1 h3))
  · haveI := h.ample.1
    have hmap : Spec.map (CommRingCat.ofHom ρ₁) ≫ Spec.map (CommRingCat.ofHom ψ) = Spec.map (CommRingCat.ofHom ρ) := by
      rw [← Spec.map_comp, ← hρ]
      rfl
    have key : ∀ (x : Points (e ≫ Space.π O N) ρ) (g : Spec (.of K) ⟶ X₁), g ≫ p = x.1 → g ≫ f₁ = Spec.map (CommRingCat.ofHom ρ₁) →
        ((∃ y, y ≫ c = g) ↔ ∑ l, ρ₁ (t l) * co x l = 0) := fun x g h1 h2 => by
      obtain ⟨g', hg'⟩ := h.cut K ρ₁ g (co x) (by rw [← Category.assoc, h1]; exact hco x) h2
      exact HyperplaneSectionPoints.factors_iff hg'
    have base : ∀ y : Points (c ≫ f₁) ρ₁, (y.1 ≫ c) ≫ f₁ = Spec.map (CommRingCat.ofHom ρ₁) := fun y => by
      rw [Category.assoc]
      exact y.2
    let F₀ : Points (c ≫ f₁) ρ₁ → Points (e ≫ Space.π O N) ρ := fun y => ⟨(y.1 ≫ c) ≫ p, by
      rw [Category.assoc, h.square.w, ← Category.assoc, base, hmap]⟩
    let F : Points (c ≫ f₁) ρ₁ → {x // ∑ l, ρ₁ (t l) * co x l = 0} := fun y =>
      ⟨F₀ y, (key (F₀ y) (y.1 ≫ c) rfl (base y)).1 ⟨y.1, rfl⟩⟩
    refine Nat.card_eq_of_bijective F ⟨fun y y' hy => ?_, fun x => ?_⟩
    · have h1 : (y.1 ≫ c) ≫ p = (y'.1 ≫ c) ≫ p := congrArg (fun z => z.1.1) hy
      exact Subtype.ext ((cancel_mono c).1 (h.square.hom_ext h1 ((base y).trans (base y').symm)))
    · have w := x.1.2.trans hmap.symm
      obtain ⟨y, hy⟩ := (key x.1 (h.square.lift _ _ w) (h.square.lift_fst _ _ w) (h.square.lift_snd _ _ w)).2 x.2
      refine ⟨⟨y, by rw [← Category.assoc, hy, h.square.lift_snd]⟩, Subtype.ext (Subtype.ext ?_)⟩
      change (y ≫ c) ≫ p = x.1.1
      rw [hy, h.square.lift_fst]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
