import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Generators

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter ValuedField Gauss

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) (S : Set Site) (p : RayPrime) {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

structure Pole (T : Set Site) where
  ϖ : Φ.Star.Map Unit Unit
  off : (On Tᶜ).HasMap ϖ
  act : ϖ.act (ball 0) = ball 1
  divisor : Φ.Divisor S p ϖ

namespace Pole
variable {Φ S p} {T : Set Site} (π : Pole Φ S p T)

structure Mem (a : Φ.Star.Map ι κ) : Prop where
  «on» : (On T).HasMap a
  integral : ∃ n, Φ.IntegralOn S p ((each κ π.ϖ ^ n).comp a)

structure Splits (a : Φ.Star.Map ι κ) : Prop extends π.Mem a where
  inverse : ∃ b, π.Mem b ∧ ∀ x, b (a x) = x

variable {a a' : Φ.Star.Map ι κ} {b : Φ.Star.Map κ μ}

theorem comm (o : (On T).HasMap a) (n : ℕ) (x) : (each κ π.ϖ ^ n) (a x) = a ((each ι π.ϖ ^ n) x) := by
  have := each_mem (X := a.graph) (x := Sum.elim x (a x)) (((On Tᶜ).subring Unit).pow_mem π.off n) (by rwa [compl_compl])
    (show a.graph.Rel x (a x) by simp)
  have k : a.graph.Rel (each ι (π.ϖ ^ n) x) (each κ (π.ϖ ^ n) (a x)) := by
    rw [Lin.Sub.Rel]; convert this using 1; ext (_ | _) <;> rfl
  symm; simpa using k

theorem act_pow : ∀ n : ℕ, (each κ π.ϖ ^ n).act (ball 0) = ball n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, act_mul, act_each_ball π.act, act_ball, act_pow n]; simp [add_comm]

theorem mem (o : (On T).HasMap a) (h : Φ.IntegralOn S p a) : π.Mem a := ⟨o, 0, h.congr⟩

variable {π}

namespace Mem

theorem comp : π.Mem b → π.Mem a → π.Mem (b.comp a) := fun ⟨o, m, h⟩ ⟨o', n, k⟩ =>
  ⟨o.comp o', m + n, (h.comp k).congr fun x => by simp [pow_add, π.comm o]⟩

protected theorem sub : π.Mem a → π.Mem a' → π.Mem (a - a') := fun ⟨o, m, h⟩ ⟨o', n, k⟩ =>
  have e (n) := (π.divisor.each (κ := κ).pow n).toIntegralOn
  ⟨o.sub o', m + n, (((e n).comp h).sub ((e m).comp k)).congr fun x => by simp [← Lin.Map.mul_apply, ← pow_add, add_comm]⟩

theorem integralOn (h : π.Mem a) (i : a.act (ball 0) ≤ ball 0) : Φ.IntegralOn S p a := h.integral.elim fun n => (π.divisor.each.pow n).divide i

theorem congr (h : π.Mem a) (e : ∀ x, a x = a' x) : π.Mem a' := Lin.Map.ext e ▸ h

end Mem

variable (π) in
def ring : Subring (Φ.Star.Map Unit Unit) :=
  have one : π.Mem (1 : Φ.Star.Map Unit Unit) := π.mem ((On T).subring Unit).one_mem .one
  have zero := sub_self (1 : Φ.Star.Map Unit Unit) ▸ one.sub one
  { carrier := {a | π.Mem a}, one_mem' := one, zero_mem' := zero, mul_mem' := .comp
    add_mem' a b := by simpa using a.sub (zero.sub b)
    neg_mem' a := by simpa using zero.sub a }

namespace Splits

theorem comp : π.Splits b → π.Splits a → π.Splits (b.comp a) := fun ⟨h, _, h', e⟩ ⟨k, _, k', f⟩ => ⟨h.comp k, _, k'.comp h', by simp [e, f]⟩

theorem divide {c} (h : π.Splits b) (k : π.Mem c) (e : ∀ x, c x = b (a x)) : π.Mem a := h.inverse.elim fun _ i => (i.1.comp k).congr (by simp [e, i.2])

theorem of_divisor {G : Φ.Star.Map ι ι} {t} (o : (On T).HasMap G) (h : Φ.Divisor S p G) (l : ball t ≤ G.act (ball 0)) : π.Splits G := by
  have i := bijective_of_act l
  obtain ⟨n, le⟩ := exists_nat_ge t
  have o' : (On T).HasMap (G.inv i) := o.inv i
  refine ⟨π.mem o h.toIntegralOn, G.inv i, ⟨o', n, .congr (a := (G.inv i).comp (each ι π.ϖ ^ n)) ?_ fun x => (π.comm o' n x).symm⟩, by simp⟩
  refine h.divide ?_ (π.divisor.each.pow n).toIntegralOn.congr
  rw [act_comp, act_pow, ← act_le_act_iff i.1, ← act_comp, show G.comp (G.inv i) = 1 by ext; simp, act_one]
  exact le_trans (by gcongr) l

end Splits
end Pole
end RankTwoForms.Integers.Series.Smooth
