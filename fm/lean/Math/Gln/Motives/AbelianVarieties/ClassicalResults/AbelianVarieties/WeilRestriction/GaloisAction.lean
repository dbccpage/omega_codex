import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.WeilRestriction

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian

namespace Action

theorem spec_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    spec g ≫ spec f = spec (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

theorem spec_comp_eq {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S} {g : S →+* T} {h : R →+* T}
    (e : ∀ x, g (f x) = h x) : spec g ≫ spec f = spec h :=
  (spec_comp f g).trans (congrArg spec (RingHom.ext e))

theorem spec_eq_id {R : Type} [CommRing R] {f : R →+* R} (e : ∀ x, f x = x) : spec f = 𝟙 _ :=
  (congrArg spec (RingHom.ext e : f = RingHom.id R)).trans (Spec.map_id _)

theorem product_ext {K L I : Type} [Field K] [Field L] {u : I → K →+* L} {A : AbelianVariety K}
    {Y : AbelianVariety L} {p : I → (Y.X.left ⟶ A.X.left)} (h : IsProduct u A Y p) {T : Scheme.{0}}
    {y z : T ⟶ Y.X.left} (h₀ : y ≫ Y.X.hom = z ≫ Y.X.hom) (h₁ : ∀ i, y ≫ p i = z ≫ p i) : y = z :=
  (h.lift T (z ≫ Y.X.hom) (fun i => z ≫ p i) fun i => by
    rw [Category.assoc, h.comm, Category.assoc]).unique ⟨h₀, h₁⟩ ⟨rfl, fun _ => rfl⟩

theorem origin_hom {K : Type} [Field K] (A : AbelianVariety K) : origin A ≫ A.X.hom = 𝟙 _ :=
  Over.w (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X)

theorem origin_comp {K L : Type} [Field K] [Field L] {u : K →+* L} {A : AbelianVariety K} {Y : AbelianVariety L}
    {q : Y.X.left ⟶ A.X.left} (comm : q ≫ A.X.hom = Y.X.hom ≫ spec u) (add : IsAdditive Y A q) :
    origin Y ≫ q = spec u ≫ origin A := by
  have w : (origin Y ≫ q) ≫ A.X.hom = spec u := by
    rw [Category.assoc, comm, ← Category.assoc, origin_hom, Category.id_comp]
  let x : Over.mk (spec u) ⟶ A.X := Over.homMk (origin Y ≫ q) w
  have h₁ : x * x = x := by
    apply Over.OverMorphism.ext
    have h := add _ (𝟙 _) (spec u) 1 1 x x rfl rfl
    rw [_root_.mul_one] at h
    exact h
  have h₂ : x = 1 := mul_left_cancel (h₁.trans (_root_.mul_one x).symm)
  let f : Over.mk (spec u) ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk (spec u) (Category.comp_id _)
  have h₃ : x = f ≫ 1 := h₂.trans (MonObj.comp_one f).symm
  exact congrArg (fun z => z.left) h₃

end Action
open _root_.AbelianMotives.ClassicalResults₂.WeilRes.Action

theorem stAction : StAction := by
  intro K K' L _ _ _ _ _ A Y p hp
  have ex (σ : Gal(L/K)) : ∃ y : Y.X.left ⟶ Y.X.left, y ≫ Y.X.hom = Y.X.hom ≫ spec (σ : L →+* L) ∧
      ∀ j, y ≫ p j = p ((σ : L →ₐ[K] L).comp j) :=
    (hp.lift _ _ (fun j => p ((σ : L →ₐ[K] L).comp j)) fun j => by
      rw [hp.comm, Category.assoc, spec_comp]
      rfl).exists
  choose r rh rp using ex
  refine ⟨r, ⟨?_, fun σ τ => ?_, rh⟩, rp, fun σ => ?_⟩
  · refine product_ext hp ?_ fun j => ?_
    · rw [rh, spec_eq_id (f := ((1 : Gal(L/K)) : L →+* L)) fun _ => rfl, Category.comp_id, Category.id_comp]
    · rw [rp, Category.id_comp]
      rfl
  · refine product_ext hp ?_ fun j => ?_
    · rw [rh, Category.assoc, rh, ← Category.assoc, rh, Category.assoc, spec_comp]
      rfl
    · rw [rp, Category.assoc, rp, rp]
      rfl
  · refine product_ext hp ?_ fun j => ?_
    · rw [Category.assoc, rh, ← Category.assoc, origin_hom, Category.assoc, origin_hom, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, rp, origin_comp (hp.comm _) (hp.additive _), Category.assoc,
        origin_comp (hp.comm _) (hp.additive _), ← Category.assoc, spec_comp]
      rfl

end AbelianMotives.ClassicalResults₂.WeilRes
