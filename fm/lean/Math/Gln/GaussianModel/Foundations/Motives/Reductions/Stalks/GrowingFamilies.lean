import Gln.GaussianModel.Foundations.Sheaves.MonoidAction
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction
import Gln.GaussianModel.Foundations.Ultralimits.Product

noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] (V : L.Div)

def growing : Families fun _ : ℝ => Core.lin L where
  Mem F := (∀ N, ∀ t ≥ (0 : ℝ), ideal (t • V) • F N ≤ F (N + t)) ∧ ∃ S : Set Site, S.Countable ∧ ∀ N, Lies S (F N)
  top := ⟨fun _ _ _ => le_top, ∅, by simp⟩
  inf := fun ⟨h, S, c, l⟩ ⟨h', S', c', l'⟩ => ⟨fun N t p => (Apart.smul_inf .ideal_left .ideal_left).trans_le (inf_le_inf (h N t p) (h' N t p)),
    _, c.union c', fun N => (Lies _).inf (Lies.inl (l N)) (Lies.inr (l' N))⟩
  map := fun ⟨h, S, c, l⟩ => ⟨fun N t p => (smul_map _ .ideal_left).trans_le (map_mono _ (h N t p)), S, c, fun N => (Lies _).map (l N)⟩
  comap := fun ⟨h, S, c, l⟩ =>
    ⟨fun N t p => (smul_comap _ .ideal_left).trans_le (inf_le_of_left_le (comap_mono _ (h N t p))), S, c, fun N => (Lies _).comap (l N)⟩

def Growing : Lin := (growing V).toClass.lin

variable {V}

namespace Growing

def member (N : ℝ) : Hom (Growing V) (Core.lin L) := (term N).comp (growing V).toClass.incl

def mk (F : ℝ → L.Sheaf ι) (h : growing V F) : (Growing V).Sub ι := (growing V).toClass.toLin (family F) (by simpa)

@[simp] theorem member_mk (F : ℝ → L.Sheaf ι) (h : growing V F) (N) : member N (mk F h) = F N := term_family F N

theorem grows (F : (Growing V).Sub ι) : growing V fun N => member N F := (growing V).toClass.incl_mem F

theorem le_iff {F G : (Growing V).Sub ι} : F ≤ G ↔ ∀ N, member N F ≤ member N G := by
  refine ((growing V).toClass.incl_le_iff (X := F) (Y := G)).symm.trans (.trans ?_ (family_le_iff (X := fun N => member N F) (Y := fun N => member N G)))
  exact iff_of_eq (congrArg₂ _ (family_term _).symm (family_term _).symm)

theorem ext {F G : (Growing V).Sub ι} (h : ∀ N, member N F = member N G) : F = G := (le_iff.2 fun N => (h N).le).antisymm (le_iff.2 fun N => (h N).ge)

def const (F : L.Sheaf ι) : (Growing V).Sub ι := mk (fun _ => F) ⟨fun _ _ _ => smul_le_self .., by simpa using exists_lies F⟩

def shift (s : ℝ) : Hom (Growing V) (Growing V) :=
  .mk' (fun F => mk (fun N => member (N + s) F) (let ⟨h, S, c, l⟩ := grows F; ⟨fun N t p => by simpa only [add_right_comm N s t] using h (N + s) t p, S, c, fun _ => l _⟩))
    (fun _ _ => ext (by simp)) (fun _ _ => ext (by simp)) fun _ _ => ext (by simp)

def copy (g : Equiv.Perm Site) : Hom (Growing V) (Growing V) :=
  .mk' (fun F => mk (fun N => move g (member N F))
      (let ⟨h, _, c, l⟩ := grows F; ⟨fun N t p => by simpa using (move g).mono (h N t p), _, c.image g, fun _ => Lies.image (l _) g⟩))
    (fun _ _ => ext (by simp)) (fun _ _ => ext (by simp)) fun _ _ => ext (by simp)

@[simp] theorem member_const (F : L.Sheaf ι) (N) : member (V := V) N (const F) = F := member_mk ..
@[simp] theorem member_shift (s) (F : (Growing V).Sub ι) (N) : member N (shift s F) = member (N + s) F := term_family _ N
@[simp] theorem member_copy (g) (F : (Growing V).Sub ι) (N) : member N (copy g F) = move g (member N F) := term_family _ N

@[simps] def sites : SiteAction (Growing V) where
  act := copy
  one _ := ext (by simp)
  mul _ _ _ := ext (by simp [move_mul])
  exists_fixed F := let ⟨_, S, c, l⟩ := grows F; ⟨S, c, fun g f => ext fun N => by simpa using Lies.fixed (l N) f⟩

theorem lies {S : Set Site} {F : (Growing V).Sub ι} (c : S.Countable) (h : sites.Supports S F) (N) : Lies S (member N F) :=
  (lies_iff c).2 fun g f => by simpa using congrArg (member N ·) (h g f)

end Growing
end GaussianFoundations.Motives.Local.Build
