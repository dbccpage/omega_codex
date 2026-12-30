import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open VersalFamily (Framed sp PP IsCoords LCoords)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Segre

theorem specMap_surjective {A B : Type} [CommRing A] [CommRing B] (u : Spec (.of B) ⟶ Spec (.of A)) : ∃ f : A →+* B, sp f = u := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective u
  exact ⟨f.hom, rfl⟩

theorem exists_affine {Z : Scheme.{0}} {z : Z} {U : Z.Opens} (h : z ∈ U) :
    ∃ (S : Type) (_ : CommRing S) (w : Spec (.of S) ⟶ Z), IsOpenImmersion w ∧ z ∈ Set.range w ∧ Set.range w ⊆ U := by
  obtain ⟨S, w, hw⟩ := Scheme.exists_affine_mem_range_and_range_subset h
  exact ⟨S, inferInstance, w, hw⟩

theorem hom_ext {Z Y : Scheme.{0}} (f g : Z ⟶ Y) (h : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
    ∀ (S : Type) [CommRing S] (w : Spec (.of S) ⟶ Z), Set.range w ⊆ U → w ≫ f = w ≫ g) : f = g := by
  choose U hU h using h
  choose S inst w h1 h2 h3 using fun z => exists_affine (hU z)
  let 𝒰 : Z.OpenCover := Scheme.Cover.mkOfCovers Z (fun z => Spec (.of (S z))) w (fun z => ⟨z, h2 z⟩) h1
  exact Scheme.Cover.hom_ext 𝒰 f g fun z => @h z (S z) (inst z) (w z) (h3 z)

variable {R : Type} [CommRing R] {N M n : ℕ}

theorem exists_coords {Z : Scheme.{0}} (y : Z ⟶ PP R n) (z : Z) : ∃ U : Z.Opens, z ∈ U ∧
    ∀ (S : Type) [CommRing S] (w : Spec (.of S) ⟶ Z), Set.range w ⊆ U → ∃ P, IsCoords (w ≫ y) P := by
  have htop := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _ (ProjSpace.irrelevant_le_span_X R n)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (htop.ge (Set.mem_univ (y z)))
  refine ⟨y ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i), hi, fun S _ w hw => ?_⟩
  have h2 : Set.range (w ≫ y) ⊆ Set.range (Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R n i) one_pos) := by
    rintro _ ⟨s, rfl⟩
    change (w ≫ y) s ∈ (Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R n i) one_pos).opensRange
    rw [Proj.opensRange_awayι, Scheme.Hom.comp_apply]
    exact hw ⟨s, rfl⟩
  obtain ⟨ψ, hψ⟩ := specMap_surjective (IsOpenImmersion.lift _ (w ≫ y) h2)
  refine ⟨fun j => ψ (ProjSpace.ratio R n i j), i, ψ, ?_, ?_, fun j => ?_⟩
  · rw [hψ]; exact (IsOpenImmersion.lift_fac _ _ _).symm
  · simp only [ProjSpace.ratio_self, map_one, isUnit_one]
  · simp only [ProjSpace.ratio_self, map_one, mul_one]

theorem exists_unit {S : Type} [CommRing S] {y : Spec (.of S) ⟶ PP R n} {P : Fin (n + 1) → S} (h : IsCoords y P) :
    ∃ i, IsUnit (P i) :=
  let ⟨i, _, _, hi, _⟩ := h; ⟨i, hi⟩

variable (e : Fin (n + 1) ≃ Fin (N + 1) × Fin (M + 1))

def IsSegre {S : Type} [CommRing S] (p : Spec (.of S) ⟶ PP R N) (q : Spec (.of S) ⟶ PP R M) (y : Spec (.of S) ⟶ PP R n) : Prop :=
  y ≫ ProjSpace.π R n = p ≫ ProjSpace.π R N ∧
    ∃ x x', IsCoords p x ∧ IsCoords q x' ∧ IsCoords y fun i => x (e i).1 * x' (e i).2

variable {S : Type} [CommRing S] {p : Spec (.of S) ⟶ PP R N} {q : Spec (.of S) ⟶ PP R M}

theorem exists_point (hc : LCoords) {x : Fin (N + 1) → S} {x' : Fin (M + 1) → S} (hx : IsCoords p x) (hx' : IsCoords q x') :
    ∃ y : Spec (.of S) ⟶ PP R n, IsSegre e p q y ∧ IsCoords y fun i => x (e i).1 * x' (e i).2 := by
  obtain ⟨φ, hφ⟩ := specMap_surjective (p ≫ ProjSpace.π R N)
  obtain ⟨i, hi⟩ := exists_unit hx
  obtain ⟨k, hk⟩ := exists_unit hx'
  obtain ⟨y, h1, h2⟩ := (hc R S n).2.2.1 φ (fun i => x (e i).1 * x' (e i).2)
    ⟨e.symm (i, k), by simpa only [Equiv.apply_symm_apply] using hi.mul hk⟩
  exact ⟨y, ⟨h1.trans hφ, x, x', hx, hx', h2⟩, h2⟩

variable {e}

theorem IsSegre.comp (hc : LCoords) {y : Spec (.of S) ⟶ PP R n} (h : IsSegre e p q y) {T : Type} [CommRing T]
    (w : Spec (.of T) ⟶ Spec (.of S)) : IsSegre e (w ≫ p) (w ≫ q) (w ≫ y) := by
  obtain ⟨ψ, rfl⟩ := specMap_surjective w
  obtain ⟨h0, x, x', h1, h2, h3⟩ := h
  refine ⟨by rw [Category.assoc, Category.assoc, h0], ψ ∘ x, ψ ∘ x', (hc R S N).2.1 T ψ _ _ h1, (hc R S M).2.1 T ψ _ _ h2, ?_⟩
  have h4 := (hc R S n).2.1 T ψ _ _ h3
  have h5 : (ψ ∘ fun i => x (e i).1 * x' (e i).2) = fun i => (ψ ∘ x) (e i).1 * (ψ ∘ x') (e i).2 :=
    funext fun i => map_mul ψ _ _
  rwa [h5] at h4

theorem IsSegre.unique (hc : LCoords) {y y' : Spec (.of S) ⟶ PP R n} (h : IsSegre e p q y) (h' : IsSegre e p q y') : y = y' := by
  obtain ⟨h0, x, x', h1, h2, h3⟩ := h
  obtain ⟨k0, u, u', k1, k2, k3⟩ := h'
  obtain ⟨c, rfl⟩ := ((hc R S N).2.2.2 _ _ _ _ h1 k1 rfl).1 rfl
  obtain ⟨c', rfl⟩ := ((hc R S M).2.2.2 _ _ _ _ h2 k2 rfl).1 rfl
  refine ((hc R S n).2.2.2 _ _ _ _ h3 k3 (h0.trans k0.symm)).2 ⟨c * c', funext fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Units.val_mul]
  ring

theorem IsSegre.left_eq (hc : LCoords) {p' : Spec (.of S) ⟶ PP R N} {q' : Spec (.of S) ⟶ PP R M} {y : Spec (.of S) ⟶ PP R n}
    (h : IsSegre e p q y) (h' : IsSegre e p' q' y) : p = p' := by
  obtain ⟨h0, x, x', h1, h2, h3⟩ := h
  obtain ⟨k0, u, u', k1, k2, k3⟩ := h'
  obtain ⟨c, hcc⟩ := ((hc R S n).2.2.2 _ _ _ _ h3 k3 rfl).1 rfl
  have H (i k) : x i * x' k = c * (u i * u' k) := by
    simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcc (e.symm (i, k))
  obtain ⟨i, hi⟩ := exists_unit h1
  obtain ⟨k, a, ha⟩ := exists_unit h2
  have hu : IsUnit ((c : S) * (u i * u' k)) := by
    rw [← H]
    exact hi.mul ⟨a, ha⟩
  obtain ⟨b, hb⟩ := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).2).2
  refine ((hc R S N).2.2.2 _ _ _ _ h1 k1 (h0.symm.trans k0)).2 ⟨c * b * a⁻¹, funext fun l => ?_⟩
  have H' := H l k
  rw [← ha, ← hb] at H'
  simp only [Pi.smul_apply, smul_eq_mul, Units.val_mul]
  linear_combination (↑a⁻¹ : S) * H' - x l * a.mul_inv

variable (e)

theorem exists_map (hc : LCoords) {A : Scheme.{0}} (a : A ⟶ PP R N) (b : A ⟶ PP R M) : ∃ j : A ⟶ PP R n,
    ∀ (S : Type) [CommRing S] (u : Spec (.of S) ⟶ A) (y : Spec (.of S) ⟶ PP R n), IsSegre e (u ≫ a) (u ≫ b) y → u ≫ j = y := by
  have h0 (z : A) : ∃ (S : Type) (_ : CommRing S) (w : Spec (.of S) ⟶ A) (y : Spec (.of S) ⟶ PP R n),
      IsOpenImmersion w ∧ z ∈ Set.range w ∧ IsSegre e (w ≫ a) (w ≫ b) y := by
    obtain ⟨U, hU, h⟩ := exists_coords a z
    obtain ⟨U', hU', h'⟩ := exists_coords b z
    obtain ⟨S, _, w, h1, h2, h3⟩ := exists_affine (show z ∈ U ⊓ U' from ⟨hU, hU'⟩)
    obtain ⟨x, hx⟩ := h S w fun s hs => (h3 hs).1
    obtain ⟨x', hx'⟩ := h' S w fun s hs => (h3 hs).2
    obtain ⟨y, hy, -⟩ := exists_point e hc hx hx'
    exact ⟨S, _, w, y, h1, h2, hy⟩
  choose B inst w y h1 h2 h3 using h0
  let 𝒰 : A.OpenCover := Scheme.Cover.mkOfCovers A (fun z => Spec (.of (B z))) w (fun z => ⟨z, h2 z⟩) h1
  have h4 (z z' : A) : pullback.fst (w z) (w z') ≫ y z = pullback.snd (w z) (w z') ≫ y z' := by
    refine hom_ext _ _ fun s => ⟨⊤, trivial, fun S _ v _ => ?_⟩
    have k := (h3 z).comp hc (v ≫ pullback.fst (w z) (w z'))
    have k' := (h3 z').comp hc (v ≫ pullback.snd (w z) (w z'))
    simp only [Category.assoc] at k k'
    rw [pullback.condition_assoc, pullback.condition_assoc] at k
    exact k.unique hc k'
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 y h4, fun S _ u y' hy' => ?_⟩
  have h5 (z : A) : w z ≫ Scheme.Cover.glueMorphisms 𝒰 y h4 = y z := Scheme.Cover.ι_glueMorphisms 𝒰 y h4 z
  refine hom_ext _ _ fun s => ⟨u ⁻¹ᵁ (w (u s)).opensRange, h2 (u s), fun T _ v hv => ?_⟩
  have h6 : Set.range (v ≫ u) ⊆ Set.range (w (u s)) := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hv ⟨t, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l ≫ w (u s) = v ≫ u := ⟨_, IsOpenImmersion.lift_fac (w (u s)) (v ≫ u) h6⟩
  have k := (h3 (u s)).comp hc l
  rw [reassoc_of% hl, reassoc_of% hl] at k
  rw [← Category.assoc, ← hl, Category.assoc, h5]
  exact k.unique hc (hy'.comp hc v)

theorem exists_closedImmersion (hc : LCoords) {A : Scheme.{0}} (a : A ⟶ PP R N) (b : A ⟶ PP R M) [IsClosedImmersion a] :
    ∃ j : A ⟶ PP R n, IsClosedImmersion j ∧ j ≫ ProjSpace.π R n = a ≫ ProjSpace.π R N ∧
      ∀ (S : Type) [CommRing S] (u : Spec (.of S) ⟶ A) x x', IsCoords (u ≫ a) x → IsCoords (u ≫ b) x' →
        IsCoords (u ≫ j) fun i => x (e i).1 * x' (e i).2 := by
  obtain ⟨j, hj⟩ := exists_map e hc a b
  have h0 {Z : Scheme.{0}} (u : Z ⟶ A) (z : Z) : ∃ U : Z.Opens, z ∈ U ∧
      ∀ (S : Type) [CommRing S] (w : Spec (.of S) ⟶ Z), Set.range w ⊆ U → IsSegre e (w ≫ u ≫ a) (w ≫ u ≫ b) (w ≫ u ≫ j) := by
    obtain ⟨U, hU, h⟩ := exists_coords (u ≫ a) z
    obtain ⟨U', hU', h'⟩ := exists_coords (u ≫ b) z
    refine ⟨U ⊓ U', ⟨hU, hU'⟩, fun S _ w h3 => ?_⟩
    obtain ⟨x, hx⟩ := h S w fun s hs => (h3 hs).1
    obtain ⟨x', hx'⟩ := h' S w fun s hs => (h3 hs).2
    obtain ⟨y, hy, -⟩ := exists_point e hc hx hx'
    have := hj S (w ≫ u) y (by simpa only [Category.assoc] using hy)
    rwa [← this, Category.assoc] at hy
  have hπ : j ≫ ProjSpace.π R n = a ≫ ProjSpace.π R N := by
    refine hom_ext _ _ fun z => ?_
    obtain ⟨U, hU, h⟩ := h0 (𝟙 A) z
    refine ⟨U, hU, fun S _ w hw => ?_⟩
    simpa only [Category.assoc, Category.id_comp] using (h S w hw).1
  refine ⟨j, (IsClosedImmersion.iff_isProper_and_mono j).2 ⟨?_, ⟨fun u v huv => ?_⟩⟩, hπ, fun S _ u x x' hx hx' => ?_⟩
  · have : IsProper (j ≫ ProjSpace.π R n) := by
      rw [hπ]
      infer_instance
    exact IsProper.of_comp j (ProjSpace.π R n)
  · rw [← cancel_mono a]
    refine hom_ext _ _ fun z => ?_
    obtain ⟨U, hU, h⟩ := h0 u z
    obtain ⟨U', hU', h'⟩ := h0 v z
    refine ⟨U ⊓ U', ⟨hU, hU'⟩, fun S _ w hw => ?_⟩
    have k := h S w fun s hs => (hw hs).1
    rw [huv] at k
    exact k.left_eq hc (h' S w fun s hs => (hw hs).2)
  · obtain ⟨y, hy, hy'⟩ := exists_point e hc hx hx'
    rwa [hj S u y hy]

theorem inv_coe {A T : Scheme.{0}} {f : A ⟶ Spec (.of R)} (L : RelativeGroupLaw R f) (t : T ⟶ Spec (.of R)) (P : SchemeHomOver t f) :
    (L.inv t P).1 = P.1 ≫ (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 := by
  have h1 := L.mul_natural f t P.1 P.2 (L.inv f ⟨𝟙 A, Category.id_comp f⟩) ⟨𝟙 A, Category.id_comp f⟩
  have h2 : schemeHomOverComp P.1 P.2 (⟨𝟙 A, Category.id_comp f⟩ : SchemeHomOver f f) = P := Subtype.ext (Category.comp_id _)
  rw [L.inv_mul_cancel, L.one_natural, h2] at h1
  have h3 : L.inv t P = schemeHomOverComp P.1 P.2 (L.inv f ⟨𝟙 A, Category.id_comp f⟩) := by
    rw [← L.one_mul t (L.inv t P), h1, L.mul_assoc, L.mul_inv_cancel, L.mul_one]
  exact congrArg Subtype.val h3

end Segre

theorem wSegre_of (hc : LCoords) : WSegre := by
  intro g N R _ X
  have := X.frame_isClosedImmersion
  let e : Fin (N * (N + 1) + N + 1) ≃ Fin (N + 1) × Fin (N + 1) := (finCongr (by ring)).trans finProdFinEquiv.symm
  obtain ⟨j, h1, h2, h3⟩ := Segre.exists_closedImmersion e hc X.frame.toProj
    ((X.L.inv X.f ⟨𝟙 _, Category.id_comp _⟩).1 ≫ X.frame.toProj)
  refine ⟨_, e, j, h1, h2.trans X.frame.toProj_π, fun K _ φ P x x' hx hx' => h3 K P.1 x x' hx ?_⟩
  have h4 : (P⁻¹).1 = P.1 ≫ (X.L.inv X.f ⟨𝟙 _, Category.id_comp _⟩).1 := Segre.inv_coe X.L (sp φ) P
  rwa [h4, Category.assoc] at hx'

end AbelianMotives.ClassicalResults₂.Cv
