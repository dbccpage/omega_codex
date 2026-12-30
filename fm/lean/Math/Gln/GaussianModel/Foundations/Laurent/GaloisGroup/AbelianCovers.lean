import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.HaarDistribution

noncomputable section
namespace GaussianFoundations.Laurent
open Function
variable {R R' R'' : Type} [OpField R] [OpField R'] [OpField R''] {G H K : Type} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [CommGroup H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] [Group K] [TopologicalSpace K] [MeasurableSpace K] [CGroup K]
set_option linter.unusedSectionVars false

variable (G) in
def powHom (n : ℕ) : G →ₜ* G := ⟨powMonoidHom n, continuous_pow n⟩

@[simp] theorem powHom_apply (n) (x : G) : powHom G n x = x ^ n := rfl

variable (R G) in
def CoverClass : Type := AbsGal R →ₜ* G

instance : CommGroup (CoverClass R G) := (inferInstance : CommGroup (AbsGal R →ₜ* G))

def CoverClass.image (φ : R →ₒ R') : CoverClass R G →* CoverClass R' G := .mk' (ContinuousMonoidHom.comp · φ.toGal) fun _ _ => rfl

def CoverClass.push (π : G →ₜ* H) : CoverClass R G →* CoverClass R H := .mk' π.comp fun _ _ => ContinuousMonoidHom.ext fun _ => map_mul π _ _

namespace Cover
variable {Y Y' : Cover R G}

def cls (Y : Cover R G) : CoverClass R G := Y.exists_hom.choose

theorem hasHom_cls (Y : Cover R G) : Y.HasHom Y.cls := Y.exists_hom.choose_spec

theorem HasHom.cls_eq {f} (h : Y.HasHom f) : Y.cls = f :=
  let ⟨g, e⟩ := (h.iso_iff Y.hasHom_cls).1 (.refl _); e.trans (ContinuousMonoidHom.ext fun _ => inv_mul_cancel_comm g _)

theorem cls_eq_iff : Y.cls = Y'.cls ↔ Y ≋ Y' := ⟨fun e => Y.hasHom_cls.iso (e ▸ Y'.hasHom_cls), fun i => (Y'.hasHom_cls.of_iso i.symm).cls_eq⟩
theorem cls_surjective : Surjective (cls : Cover R G → _) := fun f => (exists_of_hom f).imp fun _ => HasHom.cls_eq
@[simp] theorem cls_one : (1 : Cover R G).cls = 1 := hasHom_one.cls_eq
theorem cls_eq_one : Y.cls = 1 ↔ Y ≋ 1 := by rw [← cls_one, cls_eq_iff]
@[simp] theorem cls_image (φ : R →ₒ R') : (Y.image φ).cls = CoverClass.image φ Y.cls := (Y.hasHom_cls.image φ).cls_eq
theorem cls_push (π : G →ₜ* H) : (Y.push π).cls = CoverClass.push π Y.cls := (Y.hasHom_cls.push π).cls_eq

@[simp] theorem cls_mul : ((Y.prod Y').push (.mul G)).cls = Y.cls * Y'.cls := ((Y.hasHom_cls.prod Y'.hasHom_cls).push _).cls_eq

@[simp] theorem cls_inv : (Y.push (.inv G)).cls = Y.cls⁻¹ := cls_push _

@[simp] theorem cls_pow (n) : (Y.push (powHom G n)).cls = Y.cls ^ n :=
  (cls_push _).trans (ContinuousMonoidHom.ext fun d => (ContinuousMonoidHom.pow_apply Y.cls n d).symm)

theorem cls_push_mul (X : Cover R K) (π π' : K →ₜ* G) : (X.push (π * π')).cls = (X.push π).cls * (X.push π').cls := by
  obtain ⟨f, h⟩ := X.exists_hom; simp only [(h.push _).cls_eq]; rfl

theorem IsHaar.mul (h : Y.IsHaar) (Y' : Cover R G) : ((Y.prod Y').push (.mul G)).IsHaar := h.prod_push Y' fun g => ⟨g, mul_one g⟩

end Cover

namespace CoverClass
variable (x : CoverClass R G) (φ : R →ₒ R')

@[simp] theorem image_id : image (.id R) x = x := by obtain ⟨Y, rfl⟩ := Cover.cls_surjective x; exact (Cover.cls_image _).symm

@[simp] theorem image_image (ψ : R' →ₒ R'') : image ψ (image φ x) = image (ψ.comp φ) x := by
  obtain ⟨Y, rfl⟩ := Cover.cls_surjective x; simp only [← Cover.cls_image, Cover.image_image]

@[simp] theorem image_push (π : G →ₜ* H) : image φ (push π x) = push π (image φ x) := rfl

theorem pow_eq_one {n : ℕ} (h : ∀ g : G, g ^ n = 1) : x ^ n = 1 := ContinuousMonoidHom.ext fun d => (ContinuousMonoidHom.pow_apply x n d).trans (h _)

instance [AlgClosed R] : Subsingleton (CoverClass R G) :=
  subsingleton_of_forall_eq 1 (Cover.cls_surjective.forall.2 fun Y => Cover.cls_eq_one.2 (AlgClosed.iso_one Y))

end CoverClass
end GaussianFoundations.Laurent
