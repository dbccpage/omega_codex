import Gln.GaussianModel.Ramanujan.Pigeonhole.Grading
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Function

variable {L : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {P Q : Class L}

def Lawful (P : Class L) (f : (ι → L.M) → κ → L.M) : Prop := ∃ Γ : L.Sub (ι ⊕ κ), P Γ ∧ ∀ x y, Γ.Rel x y ↔ f x = y

namespace Lawful
variable {f : (ι → L.M) → κ → L.M} {g : (κ → L.M) → μ → L.M}

theorem mono (h : Lawful P f) (l : P ≤ Q) : Lawful Q f := h.imp fun _ h => ⟨l h.1, h.2⟩

theorem pull (e : κ → ι) : Lawful P fun x k => x (e k) := ⟨relOfMat (.pull e), P.relOfMat, by simp⟩

theorem comp (k : Lawful P g) (h : Lawful P f) : Lawful P fun x => g (f x) :=
  have ⟨Γ, p, h⟩ := h
  have ⟨Δ, q, k⟩ := k
  ⟨Δ.relComp Γ, P.relComp q p, by simp [h, k]⟩

theorem pi {f : μ → (ι → L.M) → κ → L.M} (h : ∀ m, Lawful P (f m)) (e : μ → κ) : Lawful P fun x m => f m x (e m) := by
  choose Γ p r using fun m => (pull fun _ : Unit => e m).comp (h m)
  refine ⟨inter fun m => (Γ m).comap (.pull (Sum.map id fun _ => m)), P.inter fun m => P.comap (p m), fun x y => ?_⟩
  rw [Lin.Sub.Rel, mem_inter, funext_iff]
  refine forall_congr' fun m => .trans ?_ ((r m x fun _ => y m).trans unit_fun_eq)
  rw [mem_comap, Mat.pull_app, Lin.Sub.Rel]; congr! 1; ext (_ | _) <;> rfl

theorem ops {u : κ → Op L} (h : ∀ k, P (u k).graph) (e : κ → ι) : Lawful P fun x k => u k (x (e k)) :=
  pi (fun k => comp (g := fun x (_ : Unit) => u k (x ())) ⟨_, h k, by simp [unit_fun_eq]⟩ (pull fun _ => e k)) fun _ => ()

variable (h : Lawful P f)

def pre (X : L.Sub κ) : L.Sub ι := h.choose.relPreimage X

@[simp] theorem mem_pre {X x} : x ∈ h.pre X ↔ f x ∈ X := by simp [pre, h.choose_spec.2]

theorem pre_mem {X} (l : P ≤ Q) (m : Q X) : Q (h.pre X) := Q.relPreimage (l h.choose_spec.1) m

theorem pre_inf (X Y) : h.pre (X ⊓ Y) = h.pre X ⊓ h.pre Y := by ext; simp

include h in
theorem map_zero : f 0 = 0 := (h.choose_spec.2 ..).1 (by simp [Lin.Sub.Rel])

def img (X : L.Sub ι) : L.Sub κ := h.choose.relImage X

@[simp] theorem mem_img {X y} : y ∈ h.img X ↔ ∃ x ∈ X, f x = y := by simp [img, h.choose_spec.2]

theorem img_mem {X} (l : P ≤ Q) (m : Q X) : Q (h.img X) := Q.relImage (l h.choose_spec.1) m

variable [Ranked L]

theorem rk_img (X) : rk (X ⊓ h.pre ⊥) + rk (h.img X) = rk X := by
  obtain ⟨Γ, -, r⟩ := id h
  have s (z : ι ⊕ κ → L.M) : ∃ x y, z = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  simp only [Lin.Sub.Rel] at r
  have lift (X : L.Sub ι) : rk (Γ ⊓ X.comap .fst) = rk X := by
    rw [← rk_map_eq (f := .fst) fun z m k => ?_]
    · congr 1; ext x; rw [mem_map_fst]; simp [Lin.Sub.Rel, r]
    obtain ⟨x, y, rfl⟩ := s z
    obtain rfl := (r x y).1 m.1
    obtain rfl : x = 0 := by simpa using k
    simp [h.map_zero]
  rw [← lift X, ← lift (X ⊓ _), ← rk_exact .snd (Γ ⊓ X.comap .fst)]; congr 2 <;> ext z
  · obtain ⟨x, y, rfl⟩ := s z; by_cases e : f x = y <;> simp [r, e]
  · rw [mem_map_snd]; simp [Lin.Sub.Rel, r, and_comm]

theorem excess_img_eq_excess_pre (X Y) : exc (h.img X) Y = exc X (h.pre Y) := by
  have := h.rk_img (X ⊓ h.pre Y)
  rw [inf_assoc, ← pre_inf, inf_bot_eq, show h.img (X ⊓ h.pre Y) = h.img X ⊓ Y by ext; simp; grind] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [h.rk_img X]

variable (b : Bijective f)
include b

theorem rk_pre (X) : rk (h.pre X) = rk X := by
  rw [← h.rk_img, show h.pre ⊥ = ⊥ by ext; simp [b.1.eq_iff' h.map_zero], show h.img (h.pre X) = X by ext y; have := b.2 y; simp; grind]
  simp

theorem exc_pre_pre (X Y) : exc (h.pre X) (h.pre Y) = exc X Y := by simp only [excess_eq_rank_sub_rank_inf₂, ← h.pre_inf, h.rk_pre b]

def toMap : Flag.Map (L.Sub κ) (L.Sub ι) :=
  .ofRk h.pre (fun _ _ l _ m => h.mem_pre.2 (l (h.mem_pre.1 m))) (by ext; simp) (h.rk_pre b)

@[simp] theorem toMap_apply (X) : h.toMap b X = h.pre X := rfl

theorem isEmb : (h.toMap b).IsEmb := ⟨⟨h.rk_pre b⟩, h.pre_inf⟩

end Lawful

theorem lawful_ops (u : κ → Op L) (e : κ → ι) : Lawful ⟨fun _ => True, trivial, fun _ => id, id, id⟩ fun x k => u k (x (e k)) :=
  .ops (fun _ => trivial) e

def opPre (u : κ → Op L) (e : κ → ι) : L.Sub κ → L.Sub ι := (lawful_ops u e).pre

variable {u : κ → Op L} {e : κ → ι} {X Y : L.Sub κ}

@[simp] theorem mem_opPre {x} : x ∈ opPre u e X ↔ (fun k => u k (x (e k))) ∈ X := Lawful.mem_pre _

theorem opPre_inf : opPre u e (X ⊓ Y) = opPre u e X ⊓ opPre u e Y := Lawful.pre_inf ..

theorem opPre_eq (h : ∀ k, P (u k).graph) : opPre u e = (Lawful.ops (ι := ι) (u := u) h e).pre := by ext; simp

theorem opPre_mem (h : ∀ k, P (u k).graph) (m : P X) : P (opPre u e X) := by
  rw [opPre_eq h]; exact Lawful.pre_mem _ le_rfl m

theorem rk_opPre [Ranked L] (i : ∀ k, IsUnit (u k)) (b : Bijective e) (X) : rk (opPre u e X) = rk X :=
  Lawful.rk_pre _ ((Bijective.piMap fun k => Op.isUnit_iff_bijective.1 (i k)).comp b.comp_right) X

end RamanujanBound.Pigeon
