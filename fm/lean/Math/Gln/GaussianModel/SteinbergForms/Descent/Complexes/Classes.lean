import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Defs

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations Cx SteinbergRankThree.Picard.Slices Triangles

variable {Ω : Lin} {J : Type} [Preorder J] {A B E Q : Cx Ω J} {P : J → Class Ω}

variable (P) in
def QuasiIsoClass : Type 1 := Quot fun A E : {E : Cx Ω J // E.In P} => ∃ f : A.1.Hom E.1, f.IsQuasi

open Classical in
variable (P) in
def cl (E : Cx Ω J) : QuasiIsoClass P := Quot.mk _ (if h : E.In P then ⟨E, h⟩ else ⟨_, .zero⟩)

theorem cl_eq_mk (e : E.In P) : cl P E = Quot.mk _ ⟨E, e⟩ := by simp [cl, e]; rfl

theorem QuasiIsoClass.exists_eq (X : QuasiIsoClass P) : ∃ E : Cx Ω J, E.In P ∧ cl P E = X := by
  obtain ⟨E, e⟩ := X; exact ⟨E, e, cl_eq_mk e⟩

theorem Cx.Hom.IsQuasi.cl_eq {f : A.Hom E} (q : f.IsQuasi) (a : A.In P) (e : E.In P) : cl P A = cl P E := by
  rw [cl_eq_mk a, cl_eq_mk e]; exact Quot.sound ⟨f, q⟩

def QuasiIsoClass.lift {β : Sort*} (F : Cx Ω J → β) (h : ∀ (A E : Cx Ω J) (f : A.Hom E), A.In P → E.In P → f.IsQuasi → F A = F E) : QuasiIsoClass P → β :=
  Quot.lift (F ·.1) fun A E ⟨f, q⟩ => h _ _ f A.2 E.2 q

theorem QuasiIsoClass.lift_cl {β : Sort*} (F : Cx Ω J → β) (h) (e : E.In P) : QuasiIsoClass.lift F h (cl P E) = F E := by rw [cl_eq_mk e]; rfl

variable [Ranked Ω]

namespace QuasiIsoClass

def shiftBy (m : ℤ) : QuasiIsoClass P → QuasiIsoClass P := lift (fun E => cl P (E.shift m)) fun _ _ _ a e q => (q.shift m).cl_eq (a.shift m) (e.shift m)

theorem shiftBy_cl (e : E.In P) (m) : shiftBy m (cl P E) = cl P (E.shift m) := lift_cl _ _ e

theorem shiftBy_cancel {m k : ℤ} (z : m + k = 0) (X : QuasiIsoClass P) : shiftBy m (shiftBy k X) = X := by
  obtain ⟨E, e, rfl⟩ := X.exists_eq
  rw [shiftBy_cl e, shiftBy_cl (e.shift k)]
  exact (Cx.Hom.IsQuasi.of_iso (f := ⟨1, by simp, by simp [add_assoc, z]⟩) 1 (by simp) (by simp) (by simp [add_assoc, z])).cl_eq ((e.shift k).shift m) e

def Ends (E : Cx Ω J) (X Y : QuasiIsoClass P) : Prop := ∃ (A : Cx Ω J) (f : A.Hom E), A.In P ∧ cl P A = X ∧ cl P f.cone = Y

theorem ends_fibre (e : E.In P) (q : Q.In P) (p : E.Hom Q) : Ends E (shiftBy (-1) (cl P p.cone)) (cl P Q) :=
  have f := (e.cone q p).shift (-1)
  ⟨_, p.ofFibre, f, (shiftBy_cl (e.cone q p) _).symm, p.isQuasi_fibreConeHom.cl_eq (f.cone e _) q⟩

theorem cl_cone_inr (a : A.In P) (e : E.In P) (f : A.Hom E) : cl P f.inr.cone = shiftBy 1 (cl P A) := by
  rw [shiftBy_cl a]; exact f.isQuasi_rotate.cl_eq (e.cone (a.cone e f) _) a.shift

theorem ends_congr (B E : Cx Ω J) (g : B.Hom E) (b : B.In P) (e : E.In P) (q : g.IsQuasi) : Ends (P := P) B = Ends E := by
  ext; constructor <;> rintro ⟨A, f, a, rfl, rfl⟩
  · exact ⟨A, g.comp f, a, rfl, ((Cx.Hom.IsQuasi.id.coneMap f (g.comp f) q (by simp)).cl_eq (a.cone b _) (a.cone e _)).symm⟩
  have c := a.cone e f
  convert ends_fibre b c (f.inr.comp g)
  rw [(q.coneMap (f.inr.comp g) f.inr .id (by simp)).cl_eq (b.cone c _) (e.cone c _), cl_cone_inr a e, shiftBy_cancel (by simp)]

def ends : QuasiIsoClass P → QuasiIsoClass P → QuasiIsoClass P → Prop := lift Ends ends_congr

theorem ends_cl (e : E.In P) : ends (cl P E) = Ends E := lift_cl _ _ e

instance : Triangles (QuasiIsoClass P) where
  Tri A E Q := E.ends A Q
  shift := ⟨shiftBy 1, shiftBy (-1), shiftBy_cancel (by simp), shiftBy_cancel (by simp)⟩
  zero := cl P (.zero Ω J)
  tri_zero X := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    rw [ends_cl e]; exact ⟨_, .zero _ E, .zero, rfl, ((Cx.Hom.isQuasi_inr _ fun _ _ => h_zero).cl_eq e (In.zero.cone e _)).symm⟩
  rotate {X Y Z} := by
    constructor
    · obtain ⟨E, e, rfl⟩ := Y.exists_eq
      rw [ends_cl e]; rintro ⟨A, f, a, rfl, rfl⟩
      rw [ends_cl (a.cone e f)]; exact ⟨E, f.inr, e, rfl, cl_cone_inr a e f⟩
    obtain ⟨Q, q, rfl⟩ := Z.exists_eq
    rw [ends_cl q]; rintro ⟨E, p, e, rfl, k⟩
    rw [ends_cl e]; convert ends_fibre e q p
    rw [k]; exact (shiftBy_cancel (by simp) _).symm
  assoc {X Y Z U V} s t := by
    obtain ⟨E, e, rfl⟩ := Z.exists_eq
    rw [ends_cl e] at t ⊢; obtain ⟨B, g, b, rfl, rfl⟩ := t
    rw [ends_cl b] at s; obtain ⟨A, f, a, rfl, rfl⟩ := s
    refine ⟨_, ⟨A, g.comp f, a, rfl, rfl⟩, ?_⟩
    rw [ends_cl (a.cone e _)]
    refine ⟨_, f.coneMap (g.comp f) (.id A) g (fun _ => by simp), a.cone b f, rfl, ?_⟩
    rw [(Cx.Hom.isQuasi_transpose ..).cl_eq ((a.cone b _).cone (a.cone e _) _) ((a.cone a _).cone (b.cone e _) _)]
    exact ((Cx.Hom.isQuasi_inr _ (Cx.Hom.isQuasi_iff.1 .id)).cl_eq (b.cone e g) ((a.cone a _).cone (b.cone e _) _)).symm

end QuasiIsoClass

theorem tri_iff (e : E.In P) {X Y : QuasiIsoClass P} : Tri X (cl P E) Y ↔ ∃ (A : Cx Ω J) (f : A.Hom E), A.In P ∧ cl P A = X ∧ cl P f.cone = Y :=
  iff_of_eq (congrFun₂ (QuasiIsoClass.ends_cl e) X Y)

theorem Cx.Hom.tri (f : A.Hom E) (a : A.In P) (e : E.In P) : Tri (cl P A) (cl P E) (cl P f.cone) := (tri_iff e).2 ⟨A, f, a, rfl, rfl⟩

theorem QuasiIsoClass.exists_hom {X Y Z : QuasiIsoClass P} (t : Tri X Y Z) :
    ∃ (A E : Cx Ω J) (f : A.Hom E), A.In P ∧ E.In P ∧ cl P A = X ∧ cl P E = Y ∧ cl P f.cone = Z := by
  obtain ⟨E, e, rfl⟩ := Y.exists_eq
  obtain ⟨A, f, a, x, z⟩ := (tri_iff e).1 t
  exact ⟨A, E, f, a, e, x, rfl, z⟩

theorem shift_cl (e : E.In P) : Triangles.shift (cl P E) = cl P E.shift := QuasiIsoClass.shiftBy_cl e 1

theorem unshift_cl (e : E.In P) : Triangles.shift.symm (cl P E) = cl P (E.shift (-1)) := QuasiIsoClass.shiftBy_cl e (-1)

theorem zero_eq_cl : (Triangles.zero : QuasiIsoClass P) = cl P (.zero Ω J) := rfl

end SteinbergForms.Descent
