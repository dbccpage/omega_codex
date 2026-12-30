import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Completeness
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {X Y Z : K.Mod ι} {P P' : Set (K.Mod ι)} {f f' : K.Mod ι → ℝ} {S : Set Site}

structure IsMinimiser (P : Set (K.Mod ι)) (f : K.Mod ι → ℝ) (X : K.Mod ι) : Prop where
  mem : X ∈ P
  le ⦃Y : K.Mod ι⦄ : Y ∈ P → f X ≤ f Y

theorem IsMinimiser.of_le (x : IsMinimiser P f X) (y : Y ∈ P) (l : f Y ≤ f X) : IsMinimiser P f Y := ⟨y, fun _ z => l.trans (x.le z)⟩
theorem IsMinimiser.apply_eq (x : IsMinimiser P f X) (y : IsMinimiser P f Y) : f X = f Y := (x.le y.mem).antisymm (y.le x.mem)

structure Submodular (P : Set (K.Mod ι)) (f : K.Mod ι → ℝ) : Prop where
  nonempty : P.Nonempty
  torsion : ∃ X Z, X ≲ Z ∧ P ⊆ Set.Icc Z X
  sup {X Y : K.Mod ι} : X ∈ P → Y ∈ P → X ⊔ Y ∈ P
  inf {X Y : K.Mod ι} : X ∈ P → Y ∈ P → X ⊓ Y ∈ P
  le_add {X Y : K.Mod ι} : X ∈ P → Y ∈ P → f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y
  closed (c : ℝ) : IsClosed {X ∈ P | f X ≤ c}
  bounded : ∃ C, ∀ X ∈ P, C ≤ f X

def leastMin (P : Set (K.Mod ι)) (f : K.Mod ι → ℝ) : K.Mod ι := Classical.epsilon (IsLeast {X | IsMinimiser P f X})
def greatestMin (P : Set (K.Mod ι)) (f : K.Mod ι → ℝ) : K.Mod ι := Classical.epsilon (IsGreatest {X | IsMinimiser P f X})

namespace Submodular

theorem of_len (l : Z ≤ X) (C : ℝ) (s : ∀ M ∈ Set.Icc Z X, ∀ N ∈ Set.Icc Z X, f (M ⊔ N) + f (M ⊓ N) ≤ f M + f N)
    (h : ∀ M N, Z ≤ M → M ≤ N → N ≤ X → |f N - f M| ≤ C * len N M) (w : X ≲ Z := by within) : Submodular (Set.Icc Z X) f where
  nonempty := Set.nonempty_Icc.2 l
  torsion := ⟨X, Z, w, le_rfl⟩
  sup a b := ⟨le_sup_of_le_left a.1, sup_le a.2 b.2⟩
  inf a b := ⟨le_inf a.1 b.1, inf_le_of_left_le a.2⟩
  le_add a b := s _ a _ b
  closed c := by
    refine (continuousOn_of_len (f := f) C fun M m N n _ _ => ?_).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have a := abs_le.1 (h M _ m.1 le_sup_left (sup_le m.2 n.2))
    have b := abs_le.1 (h N _ n.1 le_sup_right (sup_le m.2 n.2))
    simp only [len_sup, len_sup'] at a b; linarith
  bounded := ⟨f Z - |C| * len X Z, fun M m => by
    linarith [(abs_le.1 (h Z M le_rfl m.1 m.2)).1, mul_le_mul (le_abs_self C) (len_mono_left m.2 Z) (len_nonneg ..) (abs_nonneg C)]⟩

variable (h : Submodular P f)
include h

theorem isMinimiser_sup (x : IsMinimiser P f X) (y : IsMinimiser P f Y) : IsMinimiser P f (X ⊔ Y) :=
  x.of_le (h.sup x.mem y.mem) (by linarith [h.le_add x.mem y.mem, y.le (h.inf x.mem y.mem)])

theorem isMinimiser_inf (x : IsMinimiser P f X) (y : IsMinimiser P f Y) : IsMinimiser P f (X ⊓ Y) :=
  x.of_le (h.inf x.mem y.mem) (by linarith [h.le_add x.mem y.mem, y.le (h.sup x.mem y.mem)])

theorem exists_isMinimiser : ∃ X, IsMinimiser P f X := by
  obtain ⟨X, Z, w, l⟩ := h.torsion
  obtain ⟨Y, y⟩ := h.nonempty
  obtain ⟨C, b⟩ := h.bounded
  let Q : TorsionPair K ι := ⟨X, Z, (l y).1.trans (l y).2, w⟩
  let s : Super Q.Sub := ⟨(·.val ∈ P), (-f ·.val), ⟨Q.elt Y (l y), y⟩, h.sup, h.inf,
    fun a b => by simp only [TorsionPair.val_sup, TorsionPair.val_inf]; linarith [h.le_add a b], ⟨-C, fun _ m => neg_le_neg (b _ m)⟩,
    fun c => by simp only [le_neg (a := c)]; exact (h.closed (-c)).preimage TorsionPair.continuous_val⟩
  refine ⟨_, s.best_mem 0, fun M m => ?_⟩
  have := (s.le_H (x := Q.elt M (l m)) m 0).trans (s.H_eq 0).le
  simp only [zero_mul, add_zero] at this
  exact neg_le_neg_iff.1 this

theorem isClosed_isMinimiser : IsClosed {X | IsMinimiser P f X} := by
  obtain ⟨X, x⟩ := h.exists_isMinimiser
  convert h.closed (f X) using 3
  exact ⟨fun y => ⟨y.mem, y.le x.mem⟩, fun y => x.of_le y.1 y.2⟩

theorem isLeast : IsLeast {X | IsMinimiser P f X} (leastMin P f) :=
  let ⟨_, _, w, l⟩ := h.torsion; let ⟨_, y⟩ := h.exists_isMinimiser
  Classical.epsilon_spec <| exists_isLeast h.isClosed_isMinimiser (fun _ a _ => h.isMinimiser_inf a) y (fun _ m => (l m.1).1) ((l y.1).2.trans_within w)

theorem isGreatest : IsGreatest {X | IsMinimiser P f X} (greatestMin P f) :=
  let ⟨_, _, w, l⟩ := h.torsion; let ⟨_, y⟩ := h.exists_isMinimiser
  Classical.epsilon_spec <| exists_isGreatest h.isClosed_isMinimiser (fun _ a _ => h.isMinimiser_sup a) y (fun _ m => (l m.1).2) (w.trans_le (l y.1).1)

theorem least : IsMinimiser P f (leastMin P f) := h.isLeast.1
theorem greatest : IsMinimiser P f (greatestMin P f) := h.isGreatest.1
theorem leastMin_le (x : IsMinimiser P f X) : leastMin P f ≤ X := h.isLeast.2 x
theorem le_greatestMin (x : IsMinimiser P f X) : X ≤ greatestMin P f := h.isGreatest.2 x

theorem compare (h' : Submodular P' f') (k : ∀ X ∈ P, ∀ Y ∈ P', X ⊓ Y ∈ P ∧ X ⊔ Y ∈ P' ∧ f (X ⊓ Y) + f' (X ⊔ Y) ≤ f X + f' Y) :
    leastMin P f ≤ leastMin P' f' ∧ greatestMin P f ≤ greatestMin P' f' := by
  have {X Y} (x : IsMinimiser P f X) (y : IsMinimiser P' f' Y) : IsMinimiser P f (X ⊓ Y) ∧ IsMinimiser P' f' (X ⊔ Y) :=
    let ⟨a, b, c⟩ := k X x.mem Y y.mem; ⟨x.of_le a (by linarith [y.le b]), y.of_le b (by linarith [x.le a])⟩
  exact ⟨(h.leastMin_le (this h.least h'.least).1).trans inf_le_right, le_sup_left.trans (h'.le_greatestMin (this h.greatest h'.greatest).2)⟩

variable (c : S.Countable) (k : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → ∀ X ∈ P, move g X ∈ P ∧ f (move g X) ≤ f X)
include c k

theorem lies_leastMin : Lies S (leastMin P f) := lies_of_isLeast h.isLeast c fun g e => (k g e _ h.least.mem).elim h.least.of_le
theorem lies_greatestMin : Lies S (greatestMin P f) := lies_of_isGreatest h.isGreatest c fun g e => (k g e _ h.greatest.mem).elim h.greatest.of_le

end Submodular
end RankTwoForms.ValuedField
