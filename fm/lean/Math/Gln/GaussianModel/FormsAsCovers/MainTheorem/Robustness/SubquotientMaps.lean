import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Subquotients

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Sub
open CategoryTheory Limits QuaternionForms RamanujanBound
open scoped ENNReal
variable {G B S : Type} [AddCommGroup G] [Ring B] [SetLike S B] {𝒜 : G → S} {R V V' : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {φ : B →+* Module.End R V} {φ' : B →+* Module.End R V'} {u : V →ₗ[R] V'} {A C A₁ C₁ : Sub 𝒜 φ} {A' C' : Sub 𝒜 φ'} {D : G}

variable (𝒜 φ) in
def ActsOnRegrading (ψ : G → G) : Prop := ∀ ⦃a b x⦄, x ∈ 𝒜 (b - a) → ∃ y ∈ 𝒜 (ψ b - ψ a), φ y = φ x

theorem ActsOnRegrading.onColumns {ψ} (h : ActsOnRegrading 𝒜 φ ψ) (Ω) : ActsOnRegrading 𝒜 (onColumns Ω φ) ψ := fun _ _ _ m => (h m).imp fun _ e => ⟨e.1, by simp [e.2]⟩

@[simps] def along (A : Sub 𝒜 φ) {ψ} (h : ActsOnRegrading 𝒜 φ ψ) : Sub 𝒜 φ := ⟨fun D => A.row (ψ D), fun _ _ _ m => let ⟨_, i, e⟩ := h m; e ▸ A.stable i⟩

variable [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]

theorem act_cls {a b x} (m : x ∈ 𝒜 (b - a)) (ξ : A.row a) : (A.mod C).act a b x (cls a ξ) = cls b ⟨φ x ξ, A.stable m ξ.2⟩ := by
  have e : (A.mod C).act a b x = ModuleCat.ofHom (Submodule.mapQ _ _ ((φ x).restrict (A.stable m)) fun _ i => C.stable m i) := by
    unfold mod; exact GrMod.mk'_act m
  rw [e]; rfl

theorem hom_ext {M : GrMod 𝒜 (ModuleCat.{0} R)} {f g : A.mod C ⟶ M} (h : ∀ D ξ, f.app D (cls D ξ) = g.app D (cls D ξ)) : f = g :=
  GrMod.hom_ext fun D => ModuleCat.hom_ext (LinearMap.ext ((cls_surjective D).forall.2 (h D)))

section
variable (h : IsMap φ φ' u) (top : ∀ D, A.row D ≤ (A'.row D).comap u) (bot : ∀ D, C.row D ≤ (C'.row D).comap u)

def hom : A.mod C ⟶ A'.mod C' := GrMod.homMk (fun D => ModuleCat.ofHom (Submodule.mapQ _ _ (u.restrict (top D)) fun _ i => bot D i)) fun a b x m =>
  ModuleCat.hom_ext <| LinearMap.ext <| (cls_surjective a).forall.2 fun ξ =>
    (congrArg (Submodule.mapQ _ _ (u.restrict (top b)) fun _ i => bot b i) (act_cls (C := C) m ξ)).trans <| Eq.symm <|
      (act_cls (C := C') m ⟨u ξ, top a ξ.2⟩).trans (congrArg (cls (C := C') b) (a₂ := ⟨u (φ x ξ), top b (A.stable m ξ.2)⟩) (Subtype.ext (h x ξ.1).symm))

@[simp] theorem hom_cls (ξ : A.row D) : (hom h top bot).app D (cls D ξ) = cls D ⟨u ξ, top D ξ.2⟩ := rfl

variable (ℓ : Gauge R)

theorem len_mod : ℓ (⊤ : Submodule R ((A.mod C).obj D)) ⊥ = ℓ (A.row D) (C.row D) := (ℓ.top_bot_quotient _).trans (ℓ.top_comap_subtype ..)

theorem len_range : ℓ ((hom h top bot).app D).hom.range ⊥ = ℓ ((A.row D).map u) (C'.row D) := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (cls_surjective D)), ℓ.range_left, ℓ.map_left, ← ℓ.top_comap_subtype (A.row D)]
  congr 1; ext ξ; exact cls_eq_zero (C := C') (ξ := ⟨u ξ, top D ξ.2⟩)
end

abbrev incl (a : A ≤ A₁) (c : C ≤ C₁) : A.mod C ⟶ A₁.mod C₁ := hom (u := .id) (fun _ _ => rfl) (fun D => a D) fun D => c D

abbrev sequence (l : A₁ ≤ A) (C : Sub 𝒜 φ) : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R)) :=
  .mk (incl l (le_refl C)) (incl le_rfl (le_sup_right (a := A₁))) (hom_ext fun D ξ => (cls_eq_zero (A := A) (C := A₁ ⊔ C) (D := D) (ξ := ⟨ξ, l D ξ.2⟩)).2 (Submodule.mem_sup_left ξ.2))

theorem exact_row (l : A₁ ≤ A) (C : Sub 𝒜 φ) (D) : ((sequence l C).map (GrMod.eval _ _ D)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ (fun η => ?_) ((injective_iff_map_eq_zero _).2 fun η z => ?_) fun η => ?_
  rotate_left
  · obtain ⟨ξ, rfl⟩ := cls_surjective (A := A₁) (C := C) D η
    exact (cls_eq_zero (C := C) (ξ := ξ)).2 ((cls_eq_zero (A := A) (C := C) (ξ := ⟨ξ, l D ξ.2⟩)).1 z)
  · obtain ⟨ξ, rfl⟩ := cls_surjective (A := A) (C := A₁ ⊔ C) D η
    exact ⟨cls D ξ, rfl⟩
  obtain ⟨ξ, rfl⟩ := cls_surjective (A := A) (C := C) D η
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨a, i, c, j, e⟩ := Submodule.mem_sup.1 ((cls_eq_zero (C := A₁ ⊔ C) (ξ := ξ)).1 z)
    refine ⟨cls D ⟨a, i⟩, (sub_eq_zero.1 ?_ : cls (C := C) D ξ = cls D ⟨a, l D i⟩).symm⟩
    rw [← map_sub, cls_eq_zero]; simpa [← e]
  · rintro ⟨η, e⟩; exact e ▸ ((sequence l C).map (GrMod.eval _ _ D)).moduleCat_zero_apply η

theorem nonempty_sum {W : Type} [AddCommGroup W] [Module R W] {χ : B →+* Module.End R W} {i : V →ₗ[R] W} {j : V' →ₗ[R] W} {p q} (a : IsMap φ χ i) (b : IsMap φ' χ j)
    (c : IsMap χ φ p) (d : IsMap χ φ' q) (first : ∀ ξ, p (i ξ) = ξ ∧ q (i ξ) = 0) (second : ∀ ξ, p (j ξ) = 0 ∧ q (j ξ) = ξ) :
    Nonempty ((A.map a ⊔ A'.map b).mod (C.map a ⊔ C'.map b) ≅ A.mod C ⊞ A'.mod C') := by
  have P (A : Sub 𝒜 φ) (A' : Sub 𝒜 φ') (D) : (A.map a ⊔ A'.map b).row D ≤ (A.row D).comap p :=
    sup_le (Submodule.map_le_iff_le_comap.2 fun _ _ => by simpa [first]) (Submodule.map_le_iff_le_comap.2 fun _ _ => by simp [second])
  have Q (A : Sub 𝒜 φ) (A' : Sub 𝒜 φ') (D) : (A.map a ⊔ A'.map b).row D ≤ (A'.row D).comap q :=
    sup_le (Submodule.map_le_iff_le_comap.2 fun _ _ => by simp [first]) (Submodule.map_le_iff_le_comap.2 fun _ _ => by simpa [second])
  have I (A : Sub 𝒜 φ) (A' : Sub 𝒜 φ') (D) : A.row D ≤ ((A.map a ⊔ A'.map b).row D).comap i := Submodule.map_le_iff_le_comap.1 le_sup_left
  have J (A : Sub 𝒜 φ) (A' : Sub 𝒜 φ') (D) : A'.row D ≤ ((A.map a ⊔ A'.map b).row D).comap j := Submodule.map_le_iff_le_comap.1 le_sup_right
  let T : BinaryBicone (A.mod C) (A'.mod C') := ⟨_, hom c (P A A') (P C C'), hom d (Q A A') (Q C C'), hom a (I A A') (I C C'), hom b (J A A') (J C C'),
    hom_ext fun D ξ => congrArg (cls D) (Subtype.ext (first ξ).1), hom_ext fun D ξ => (congrArg (cls (C := C') D) (Subtype.ext (first ξ).2)).trans (map_zero _),
    hom_ext fun D ξ => (congrArg (cls (C := C) D) (Subtype.ext (second ξ).1)).trans (map_zero _), hom_ext fun D ξ => congrArg (cls D) (Subtype.ext (second ξ).2)⟩
  refine ⟨biprod.uniqueUpToIso _ _ (b := T) (isBinaryBilimitOfTotal T (hom_ext fun D ξ => (map_add (cls D) ..).symm.trans (congrArg (cls D) (Subtype.ext ?_))))⟩
  obtain ⟨_, ⟨x, -, rfl⟩, _, ⟨y, -, rfl⟩, e⟩ := Submodule.mem_sup.1 ξ.2
  change i (p ξ.1) + j (q ξ.1) = ξ.1
  simp [← e, first, second]

end FormsAsCovers.Summit.Robustness.Sub
