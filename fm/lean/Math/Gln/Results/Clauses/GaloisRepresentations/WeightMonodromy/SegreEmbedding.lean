import Gln.Reciprocity.AllWeights.Schemes.Bertini.SegreEmbedding

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime

namespace Segre

open SegreEmbedding (ext_near exists_shrink coords_comp)

variable {R : Type} [CommRing R] {n n' M : ℕ} {T : Scheme.{0}}

theorem exists_segre (σ : Fin (M + 1) ≃ Fin (n + 1) × Fin (n' + 1)) (p : T ⟶ Space R n) (q : T ⟶ Space R n') :
    ∃ μ : T ⟶ Space R M, μ ≫ Space.π R M = p ≫ Space.π R n ∧ ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (n + 1) → B) (b : Fin (n' + 1) → B),
      HasCoords (g ≫ p) a → HasCoords (g ≫ q) b → HasCoords (g ≫ μ) fun l => a (σ l).1 * b (σ l).2 := by
  have key : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (n + 1) → B) (b : Fin (n' + 1) → B), HasCoords (g ≫ p) a → HasCoords (g ≫ q) b →
      ∃ h : Spec B ⟶ Space R M, HasCoords h (fun l => a (σ l).1 * b (σ l).2) ∧ h ≫ Space.π R M = g ≫ p ≫ Space.π R n := by
    intro B g a b ha hb
    obtain ⟨i, hi⟩ := ha.unit
    obtain ⟨k, hk⟩ := hb.unit
    exact exists_of_coords _ (i := σ.symm (i, k)) (by simpa using hi.mul hk)
  have total : ∀ x : T, ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (h : Spec B ⟶ Space R M), IsOpenImmersion g ∧ x ∈ Set.range g ∧
      ∃ (a : Fin (n + 1) → B) (b : Fin (n' + 1) → B), HasCoords (g ≫ p) a ∧ HasCoords (g ≫ q) b ∧
        HasCoords h (fun l => a (σ l).1 * b (σ l).2) ∧ h ≫ Space.π R M = g ≫ p ≫ Space.π R n := by
    intro x
    obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near p x
    obtain ⟨C, φ, b, hj', hx', hb⟩ := exists_shrink q hj hx
    obtain ⟨h, hh⟩ := key C _ _ _ (coords_comp ha φ) hb
    exact ⟨C, _, h, hj', hx', _, _, coords_comp ha φ, hb, hh⟩
  obtain ⟨μ, hμ⟩ := exists_glue (X := T) (Y := Space R M) (fun B g h => ∃ (a : Fin (n + 1) → B) (b : Fin (n' + 1) → B), HasCoords (g ≫ p) a ∧ HasCoords (g ≫ q) b ∧
      HasCoords h (fun l => a (σ l).1 * b (σ l).2) ∧ h ≫ Space.π R M = g ≫ p ≫ Space.π R n)
    (by
      rintro B C φ g h ⟨a, b, ha, hb, hh, base⟩
      refine ⟨_, _, coords_comp ha φ, coords_comp hb φ, ?_, ?_⟩
      · simpa only [map_mul] using hh.comp φ
      · rw [Category.assoc, base, Category.assoc])
    (by
      rintro B g h h' ⟨a, b, ha, hb, hh, base⟩ ⟨a', b', ha', hb', hh', base'⟩
      obtain ⟨u, hu, hua⟩ := ha.exists_unit ha'
      obtain ⟨v, hv, hvb⟩ := hb.exists_unit hb'
      refine (hh.scale (hu.mul hv)).ext ?_ (base.trans base'.symm)
      have : (fun l => u * v * (a (σ l).1 * b (σ l).2)) = fun l => a' (σ l).1 * b' (σ l).2 := by
        funext l
        rw [hua, hvb]
        ring
      rw [this]
      exact hh')
    total
  refine ⟨μ, ext_near fun x => ?_, fun B g a b ha hb => ?_⟩
  · obtain ⟨B, g, h, hg, hx, a, b, ha, hb, hh, base⟩ := total x
    refine ⟨B, g, hg, hx, ?_⟩
    rw [← Category.assoc, hμ B g h ⟨a, b, ha, hb, hh, base⟩, base]
  · obtain ⟨h, hh, base⟩ := key B g a b ha hb
    rw [hμ B g h ⟨a, b, ha, hb, hh, base⟩]
    exact hh

theorem eq_of_mul {B : CommRingCat.{0}} {g g' : Spec B ⟶ Space R n} {a a' : Fin (n + 1) → B} {b b' : Fin (n' + 1) → B} (ha : HasCoords g a) (ha' : HasCoords g' a')
    (hb' : ∃ k, IsUnit (b' k)) {w : B} (H : ∀ i k, a' i * b' k = w * (a i * b k)) (base : g ≫ Space.π R n = g' ≫ Space.π R n) : g = g' := by
  obtain ⟨i, hi⟩ := ha'.unit
  obtain ⟨k, hk⟩ := hb'
  have hu : IsUnit (w * b k) := by
    have := hi.mul hk
    rw [H, show w * (a i * b k) = w * b k * a i by ring] at this
    exact isUnit_of_mul_isUnit_left this
  refine (ha.scale hu).ext ?_ base
  have : (fun l => w * b k * a l) = fun l => b' k * a' l := by
    funext l
    rw [mul_comm (b' k), H]
    ring
  rw [this]
  exact ha'.scale hk

theorem segre_inj (σ : Fin (M + 1) ≃ Fin (n + 1) × Fin (n' + 1)) {p : T ⟶ Space R n} {q : T ⟶ Space R n'} {μ : T ⟶ Space R M}
    (hp : μ ≫ Space.π R M = p ≫ Space.π R n) (hq : μ ≫ Space.π R M = q ≫ Space.π R n')
    (hμ : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (a : Fin (n + 1) → B) (b : Fin (n' + 1) → B),
      HasCoords (g ≫ p) a → HasCoords (g ≫ q) b → HasCoords (g ≫ μ) fun l => a (σ l).1 * b (σ l).2)
    {Z : Scheme.{0}} {u v : Z ⟶ T} (huv : u ≫ μ = v ≫ μ) : u ≫ p = v ≫ p ∧ u ≫ q = v ≫ q := by
  have near : ∀ x : Z, ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ Z), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      ∃ (a : Fin (n + 1) → B) (b : Fin (n' + 1) → B) (a' : Fin (n + 1) → B) (b' : Fin (n' + 1) → B), HasCoords (j ≫ u ≫ p) a ∧ HasCoords (j ≫ u ≫ q) b ∧
        HasCoords (j ≫ v ≫ p) a' ∧ HasCoords (j ≫ v ≫ q) b' := by
    intro x
    obtain ⟨B₁, j, a, h₁, x₁, ha⟩ := exists_coords_near (u ≫ p) x
    obtain ⟨B₂, φ₂, b, h₂, x₂, hb⟩ := exists_shrink (u ≫ q) h₁ x₁
    obtain ⟨B₃, φ₃, a', h₃, x₃, ha'⟩ := exists_shrink (v ≫ p) h₂ x₂
    obtain ⟨B₄, φ₄, b', h₄, x₄, hb'⟩ := exists_shrink (v ≫ q) h₃ x₃
    exact ⟨B₄, _, h₄, x₄, _, _, _, _, coords_comp (coords_comp (coords_comp ha φ₂) φ₃) φ₄, coords_comp (coords_comp hb φ₃) φ₄,
      coords_comp ha' φ₄, hb'⟩
  have both : ∀ x : Z, ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ Z), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      j ≫ u ≫ p = j ≫ v ≫ p ∧ j ≫ u ≫ q = j ≫ v ≫ q := by
    intro x
    obtain ⟨B, j, hj, hx, a, b, a', b', ha, hb, ha', hb'⟩ := near x
    have h := hμ B (j ≫ u) a b (by rwa [Category.assoc]) (by rwa [Category.assoc])
    have h' := hμ B (j ≫ v) a' b' (by rwa [Category.assoc]) (by rwa [Category.assoc])
    rw [Category.assoc] at h h'
    rw [← huv] at h'
    obtain ⟨w, -, hw⟩ := h.exists_unit h'
    have H : ∀ i k, a' i * b' k = w * (a i * b k) := fun i k => by
      simpa only [Equiv.apply_symm_apply] using hw (σ.symm (i, k))
    have base : u ≫ μ ≫ Space.π R M = v ≫ μ ≫ Space.π R M := by rw [← Category.assoc, huv, Category.assoc]
    refine ⟨B, j, hj, hx, eq_of_mul ha ha' hb'.unit H ?_,
      eq_of_mul (w := w) (b := a) hb hb' ha'.unit (fun k i => by rw [mul_comm (b' k), H, mul_comm (b k)]) ?_⟩
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← hp, base]
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← hq, base]
  exact ⟨ext_near fun x => (both x).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩,
    ext_near fun x => (both x).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

end Segre

theorem isVariety_prod {R : Type} [CommRing R] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)} {d d' : ℕ} (h : IsVariety d f) (h' : IsVariety d' g) :
    IsVariety (d + d') (pullback.fst f g ≫ f) := by
  have := h.isProper
  have := h'.isProper
  obtain ⟨smooth, n, e, closed, he⟩ := h
  obtain ⟨smooth', n', e', closed', he'⟩ := h'
  replace he : e ≫ Space.π R n = f := he
  replace he' : e' ≫ Space.π R n' = g := he'
  let σ : Fin ((n + 1) * n' + n + 1) ≃ Fin (n + 1) × Fin (n' + 1) := (finProdFinEquiv (m := n + 1) (n := n' + 1)).symm
  obtain ⟨μ, hp, hμ⟩ := Segre.exists_segre σ (pullback.fst f g ≫ e) (pullback.snd f g ≫ e')
  have base : μ ≫ Space.π R _ = pullback.fst f g ≫ f := by rw [hp, Category.assoc, he]
  have hq : μ ≫ Space.π R _ = (pullback.snd f g ≫ e') ≫ Space.π R n' := by rw [base, Category.assoc, he', pullback.condition]
  refine ⟨?_, _, μ, (IsClosedImmersion.iff_isProper_and_mono μ).2 ⟨?_, ⟨fun u v huv => ?_⟩⟩, base⟩
  · have : SmoothOfRelativeDimension d' (pullback.fst f g) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange d').of_isPullback (IsPullback.of_hasPullback f g).flip smooth'
    rw [add_comm]
    infer_instance
  · have := Space.isProper R ((n + 1) * n' + n)
    have : IsProper (μ ≫ Space.π R _) := by
      rw [base]
      infer_instance
    exact IsProper.of_comp μ (Space.π R _)
  · obtain ⟨h₁, h₂⟩ := Segre.segre_inj σ hp hq hμ huv
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at h₁ h₂
    exact pullback.hom_ext h₁ h₂

end MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime
