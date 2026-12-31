import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Limits
universe u
variable {M : Weights} {R : Type u} [Ring R]

namespace NefGradedModule
variable (P Q : NefGradedModule M R)

@[reducible] def prod : NefGradedModule M R where
  obj a := P.obj a × Q.obj a
  act a b s := (P.act a b s).prodMap (Q.act a b s)
  act_one := by simp
  act_add h k x := by simp [P.act_add h k, Q.act_add h k]
  act_act h k x := by simp [P.act_act h k, Q.act_act h k]

@[simps] def fst : P.prod Q ⟶ P := ⟨fun _ => .fst .., fun _ _ => rfl⟩
@[simps] def snd : P.prod Q ⟶ Q := ⟨fun _ => .snd .., fun _ _ => rfl⟩
@[simps] def inl : P ⟶ P.prod Q := ⟨fun _ => .inl .., by simp⟩
@[simps] def inr : Q ⟶ P.prod Q := ⟨fun _ => .inr .., by simp⟩

@[reducible] def bicone : BinaryBicone P Q := { pt := P.prod Q, fst := P.fst Q, snd := P.snd Q, inl := P.inl Q, inr := P.inr Q }

theorem isSum : IsSum (P.bicone Q) := by ext <;> simp

variable {P Q} {P' Q' : NefGradedModule M R}

@[simps] def corner (a : P ⟶ Q) (b : P' ⟶ Q) (u : P' ⟶ Q') : P.prod P' ⟶ Q.prod Q' :=
  ⟨fun c => ((a.app c).coprod (b.app c)).prod (u.app c ∘ₗ .snd ..), fun h x => by simp [a.comm h, b.comm h, u.comm h]⟩

structure IsResolution [Length R] {K : ℕ → NefGradedModule M R} (d : ∀ n, K (n + 1) ⟶ K n) (s : M.S) : Prop where
  mem : s ∈ M.sec 0
  good (n) : (K n).Good
  comp (n) : d (n + 1) ≫ d n = 0
  kills (n a) : lenMod ((LinearMap.ker ((d n).app a)).map ((K (n + 1)).act a a s)) (LinearMap.range ((d (n + 1)).app a)) = 0

end NefGradedModule

theorem Weights.pow_mem {s : M.S} (h : s ∈ M.sec 0) (n : ℕ) : s ^ n ∈ M.sec 0 := by
  induction n with
  | zero => simpa using M.one_mem
  | succ n k => simpa [pow_succ] using M.mul_mem k h

variable (M R) [Length R]

structure State (e : ℕ) extends Rank fun P : NefGradedModule M R => P.Good where
  kills {K : ℕ → NefGradedModule M R} {d : ∀ n, K (n + 1) ⟶ K n} {s} (h : NefGradedModule.IsResolution d s) :
    rk (NefGradedModule.corner (d 1) ((K 1).scalar (M.pow_mem h.mem e)) (d 0)) ≤ rk (d 1) + rk (d 0)
  size_le : ∃ (C : ℝ) (W : Finset M.nef), ∀ P : NefGradedModule M R, P.Good → rk (𝟙 P) ≤ C * ∑ a ∈ W, (P.length a).toReal

end SteinbergRankThree.Bundles.Curves
