import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Defs

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Frobenius

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] (W : AllFields τ L)

structure Shape where
  (M Mc Mz : Width τ)
  Mq : RayPrime → Width τ
  [linear : M.Linear]
  scale_pos : 0 < M.scale
  level (q) : ∀ᶠ i in τ.𝒰, Mq q i = q.1 * M i
  (m ε ζ : ℝ)
  ratio_c : M.Ratio Mc m
  ratio_z : M.Ratio Mz ζ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  lt_ζ : 2 * ε < ζ
  P : Frame W M
  C : Frame W Mc
  Z : Frame W Mz
  Y : Frame W (.N τ)
  Q (q) : Frame W (Mq q)
  (line sources : Set Site)
  finite : line.Finite
  countable : sources.Countable
  Q_le (q) : (Q q).sites ⊆ line
  apart : [P.sites, C.sites, Z.sites, Y.sites, line, sources].Pairwise Disjoint

attribute [instance] Shape.linear

def SameBlock (k : ℕ) (i : τ) (u v : ℕ) : Prop := v ≤ u ∧ ∃ j < k, (Width.N τ).len (j / k) i ≤ v ∧ u < (Width.N τ).len ((j + 1 : ℕ) / k) i

theorem SameBlock.le {k u v} {i : τ} : SameBlock k i u v → u - v ≤ (Width.N τ).len (1 / k) i := by
  rintro ⟨-, j, -, a, b⟩
  have : (Width.N τ).len ((j + 1 : ℕ) / k) i < (Width.N τ).len (j / k) i + 1 + ((Width.N τ).len (1 / k) i + 1) := by
    rw [Width.len, Nat.floor_lt (by positivity), Nat.cast_succ, add_div, add_mul]; push_cast
    exact add_lt_add (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
  omega

namespace Shape
variable {W} (D : Shape W)

theorem disjoint : Disjoint D.C.chart.sites D.Y.chart.sites := by
  have := D.apart
  simp [Planes.Frame.sites] at this; tauto

def ev (a : Fld) (q : RayPrime) : L.Map Unit Unit :=
  Frobenius.shift D.C (D.Q q) (fun i => (X - Polynomial.C a) ^ (D.Mq q).len D.ε i) (fermat q.1 q.gen a)

def blur : L.Map Unit Unit := Frobenius.shift D.C D.Z (fun i => X ^ D.Mz i) X

open Classical in
def stretch (k : ℕ) : L.Map Unit Unit := act W (D.C.chart.tens D.Y.chart D.disjoint) fun i =>
  .of fun p p' => if p.1 = p'.1 ∧ SameBlock k i p.2 p'.2 then p.1.1.choose (p.2.1 - p'.2.1) else 0

def scaling (t : Fld) : L.Map Unit Unit := act W D.C.chart fun _ => .diagonal fun l => t ^ l.1

abbrev step (a : Fld) : L.Sub Unit := D.P.kernel Unit 1 (datum.emb a) D.ε

def cost (lim : ∀ {ι : Type} [Finite ι], (RayPrime → L.Sub ι) → Ω.Sub ι) (s : Finset Fld) (J : Fld → Ω.Sub Unit) (w : ℝ) : ℝ :=
  exc (lim fun q => (D.Q q).polys Unit w) (s.inf fun a => (lim fun q => (D.ev a q).graph).relPreimage (J a)) +
    2 * D.ε * ∑ a ∈ s, dist ((lim fun _ => D.blur.graph).relImage (J a)) (J a)

end Shape
end RankTwoForms.Integers.Series
