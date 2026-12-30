import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.DirectSummands
import Gln.GaussianModel.RationalPoints.HardConstants.Maass.Mixing
import Gln.GaussianModel.RationalPoints.HardConstants.Maass.Isomorphism

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub Maass
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {P : Type*} [Fintype P]

variable (L) in
class Halves : Prop where
  mem {ι : Type} [Finite ι] {X : L.Sub ι} {x} : x + x ∈ X → x ∈ X

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

section
variable [Ranked L] (Q : Partition L P) {a b : P} {x : ι → L.M}

variable (ι) in
@[simps] def parts : Summands (L.Sub ι) P :=
  ⟨fun a => (Q a).pow ι, by simpa [Partition.mix, -Partition.mix_top] using Q.mix_top (ι := ι), by simp [← mul_sum, Q.sum_rk]⟩

open Classical in
theorem isCompl_part (a : P) : IsCompl ((Q a).pow ι) (Finset.sup {a}ᶜ (parts ι Q)) := by
  rw [← parts_part, ← sup_singleton (f := parts ι Q)]
  exact .of_eq (by rw [Summands.sup_inter]; simp) (by rw [← sup_union, union_compl, Summands.sup_eq])

def proj (a : P) : L.Map ι ι := projAlong (isCompl_part Q a)

theorem proj_mem (a) (x : ι → L.M) : proj Q a x ∈ (Q a).pow ι := projAlong_mem ..

theorem proj_apply [DecidableEq P] (h : x ∈ (Q b).pow ι) : proj Q a x = if a = b then x else 0 := by
  split_ifs with e
  · exact (projAlong_eq_self _).2 (e ▸ h)
  · exact (projAlong_eq_zero _).2 (le_sup (f := parts ι Q) (by simpa using Ne.symm e) h)

theorem map_ext {f g : L.Map ι κ} (h : ∀ a, ∀ x ∈ (Q a).pow ι, f x = g x) : f = g := Lin.Map.ext fun x => by
  obtain ⟨y, m, rfl⟩ := Q.exists_sum x
  simp only [map_sum, h _ _ (m _)]

def op (T : P → L.Map ι κ) : L.Map ι κ := ∑ a, (T a).comp (proj Q a)

theorem op_apply (T : P → L.Map ι κ) (h : x ∈ (Q a).pow ι) : op Q T x = T a x := by
  classical simp [op, proj_apply Q h, apply_ite]

@[simp] theorem op_const (T : L.Map ι κ) : (op Q fun _ => T) = T := map_ext Q fun _ _ => op_apply Q _

theorem sum_proj (x : ι → L.M) : ∑ a, proj Q a x = x := by simpa [op] using congr($(op_const Q (1 : L.Map ι ι)) x)

theorem op_add (T U : P → L.Map ι κ) : (op Q fun a => T a + U a) = op Q T + op Q U := map_ext Q fun _ _ h => by simp [op_apply Q _ h]

theorem op_sum {σ : Type*} (s : Finset σ) (T : σ → P → L.Map ι κ) : (op Q fun a => ∑ t ∈ s, T t a) = ∑ t ∈ s, op Q (T t) :=
  map_ext Q fun _ _ h => by simp [op_apply Q _ h]

theorem mem_mix {X : P → L.Sub ι} : x ∈ Q.mix X ↔ ∀ a, proj Q a x ∈ X a := by rw [← Q.sum_mem_mix (proj_mem Q · x), sum_proj]

theorem mem_mix_of {X : P → L.Sub ι} (h : x ∈ (Q a).pow ι) : x ∈ Q.mix X ↔ x ∈ X a := by
  simpa only [Lin.Sub.mem_inf, h, and_true] using SetLike.ext_iff.1 (Q.mix_inf_event X a) x

theorem hasMap_proj {C : Class L} (h : Q.In C) (a) : C.HasMap (proj (ι := ι) Q a) :=
  hasMap_projAlong _ (C.pow (h a)) (C.finsetSup fun b _ => C.pow (h b))

def sign (s : P → ZMod 2) : L.Map ι ι := op Q fun a => if s a = 0 then 1 else -1

theorem sign_apply (s : P → ZMod 2) (h : x ∈ (Q a).pow ι) : sign Q s x = if s a = 0 then x else -x := by
  rw [sign, op_apply Q _ h]; split_ifs <;> rfl

@[simp] theorem sign_zero : sign (ι := ι) Q 0 = 1 := by simp [sign]

theorem sign_add (s t : P → ZMod 2) : sign (ι := ι) Q (s + t) = sign Q s * sign Q t := map_ext Q fun a x h => by
  obtain e | e := bit_cases (s a) <;> obtain e' | e' := bit_cases (t a) <;> simp [sign_apply Q _ h, e, e', CharTwo.add_self_eq_zero]

@[simp] theorem sign_sign (s : P → ZMod 2) (x : ι → L.M) : sign Q s (sign Q s x) = x := by
  rw [← Lin.Map.mul_apply, ← sign_add, show s + s = 0 from funext fun _ => CharTwo.add_self_eq_zero _]; simp

theorem rk_sign (s : P → ZMod 2) (X : L.Sub ι) : rk ((sign Q s).image X) = rk X :=
  Lin.Map.rk_image_eq _ _ (Function.Involutive.injective (sign_sign Q s))

variable (ι) in
def signs : Action (L.Sub ι) (P → ZMod 2) where
  map s := .ofRk (sign Q s).image (fun _ _ => Lin.Map.image_mono _) (eq_of_le_of_rk_le le_top (rk_sign ..).ge) (rk_sign Q s)
  zero := by simp
  add s t X := (congrArg (Lin.Map.image · X) (sign_add Q s t)).trans (Lin.Map.image_comp ..)
  rk_eq := rk_sign Q

theorem signs_apply (s X) : signs ι Q s X = (sign Q s).image X := rfl

theorem mem_signs {s X} : x ∈ signs ι Q s X ↔ sign Q s x ∈ X :=
  Lin.Map.mem_image.trans ⟨by rintro ⟨y, h, rfl⟩; simpa, fun h => ⟨_, h, by simp⟩⟩

@[simp] theorem signs_mix (s) (X : P → L.Sub ι) : signs ι Q s (Q.mix X) = Q.mix X := by
  refine (eq_of_le_of_rk_le (Q.mix_le_iff'.2 fun a x h => ?_) (by simp)).symm
  rw [mem_signs, sign_apply Q s h.2]; split_ifs <;> simpa using Q.inf_le_mix X a h

theorem proj_mem_of_signs [Halves L] {I : Type*} [Fintype I] (g : P → I → ZMod 2) {X : L.Sub ι} (h : ∀ i, signs ι Q (g · i) X = X)
    (m : x ∈ X) (c : I → ZMod 2) : ∑ a with g a = c, proj Q a x ∈ X := by
  classical
  suffices ∀ s : Finset I, ∑ a with ∀ i ∈ s, g a i = c i, proj Q a x ∈ X by simpa [funext_iff] using this univ
  intro s
  induction s using Finset.induction with
  | empty => simpa [sum_proj]
  | insert i s _ m =>
    have m' := (mem_signs Q).1 ((h i).ge m)
    simp only [map_sum, sign_apply Q _ (proj_mem Q _ x)] at m'
    simp only [forall_mem_insert, and_comm (a := g _ i = _), ← filter_filter]
    refine Halves.mem ?_
    rw [sum_filter, ← sum_add_distrib]
    obtain e | e := bit_cases (c i)
    · convert add_mem m m' using 1; rw [← sum_add_distrib, e]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp
    · convert sub_mem m m' using 1; rw [← sum_sub_distrib, e]
      exact sum_congr rfl fun a _ => by obtain e | e := bit_cases (g a i) <;> simp [e]

theorem splits_of_signs [Halves L] {I : Type*} [Fintype I] (g : P → I → ZMod 2) {X : L.Sub ι} (h : ∀ i, signs ι Q (g · i) X = X) :
    (parts ι Q).Splits g X := fun x m => by
  classical
  rw [← sum_proj Q x, ← sum_fiberwise_of_maps_to fun a => mem_image_of_mem g]
  refine sum_mem (forall_mem_image.2 fun a k => SetLike.le_def.1 (le_sup k) ⟨proj_mem_of_signs Q g h m _, ?_⟩)
  exact sum_mem fun b k => le_sup (f := parts ι Q) k (proj_mem Q b x)

end
end GaussianFoundations.Points.Construction.Recording
