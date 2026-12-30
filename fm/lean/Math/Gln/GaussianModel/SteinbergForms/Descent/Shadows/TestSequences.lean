import Gln.GaussianModel.SteinbergForms.Descent.Shadows.KernelFunctor
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Hall.Main
import Gln.GaussianModel.SteinbergForms.Descent.Weights

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Filter Topology Finset Real

variable {I Λ : Type} [DecidableEq I]

structure Datum (Ω : Lin) (I Λ : Type) [DecidableEq I] where
  K : Kernel Ω I Λ
  s : I → Form Ω Λ
  v : Λ → ℕ
  Q : I → Set Site
  Z : Set Site
  ε : ℝ

namespace Datum
variable {Ω : Lin} [Tensor Ω] (D : Datum Ω I Λ) (C : CoinSiteAssignment Ω I) (line : I → Λ) (J : Finset I) (j : Λ → ℤ) (S₀ : Finset I)

def test : Kernel Ω I Λ := D.K.test D.s J.toList

def h (n : ℤ) (G : Cx Ω (Finset I)) : ℝ := ((value (D.test J) G).twist j).h n S₀

def table (S : Finset I) (n : ℤ) : ℝ :=
  if S \ J = S₀ then (∏ k ∈ J \ S, rk (D.s k).sub) * D.K.h (n + #(J \ S)) (j - ∑ k ∈ J \ S, (D.s k).width) else 0

def Window (R : ℝ) : Prop := ∀ l, |(j l : ℝ)| ≤ R * D.v l

structure Sound [DecidableEq Λ] : Prop where
  coins : D.K.coins = ∅
  countable : D.Z.Countable
  on_kernel : On D.Z D.K.sub
  form : ∀ k ∈ J, ∃ g, D.s k = .line (line k) (D.v (line k)) g
  rk_eq : ∀ k ∈ J, rk (D.s k).sub = C.μ k
  generic : ∀ k ∈ J, Generic (C.sites k) (C.spare k) (D.Q k) (C.swap k) (D.s k).sub D.ε
  apart : ∀ k ∈ J, Disjoint D.Z (C.sites k ∪ C.spare k)
  subset : ∀ k ∈ J, D.Q k ⊆ D.Z
  off : ∀ k ∈ J, On (D.Q k)ᶜ D.K.sub
  pairwise : (J : Set I).PairwiseDisjoint D.Q

end Datum

def bump (x : ℝ) : ℝ := if x ∈ Set.Ico 0 π then sin x else 0

def _root_.SteinbergForms.Descent.CoinSiteAssignment.table {Ω : Lin} [Tensor Ω] (C : CoinSiteAssignment Ω I) (w : Weight I) (θ : ℝ) (S : Finset I) : ℝ :=
  (w S).1 * bump ((w S).2 - θ) / C.unit S

def Null (a : ℕ → ℤ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ F : Finset ℤ, ∑ n ∈ F, |a i n| ≤ ε

namespace Null
variable {a b : ℕ → ℤ → ℝ}

theorem mono (h : Null a) (l : ∀ᶠ i in atTop, ∀ n, |b i n| ≤ |a i n|) : Null b := fun ε e =>
  ((h ε e).and l).mono fun _ h F => (sum_le_sum fun n _ => h.2 n).trans (h.1 F)

theorem congr (h : Null a) (e : ∀ i n, b i n = a i n) : Null b := h.mono (by simp [e])

theorem zero : Null fun _ _ => 0 := fun _ e => by simp [e.le]

theorem neg (h : Null a) : Null fun i n => -a i n := h.mono (by simp)

theorem add (h : Null a) (k : Null b) : Null fun i n => a i n + b i n := fun ε e => ((h _ (half_pos e)).and (k _ (half_pos e))).mono fun _ h F => by
  grw [sum_le_sum fun n _ => abs_add_le .., sum_add_distrib, h.1, h.2, add_halves]

theorem mul (h : Null a) (r : ℝ) : Null fun i n => r * a i n := fun ε e =>
  let ⟨δ, d, l⟩ := exists_pos_mul_lt e |r|; (h δ d).mono fun _ h F => by simp only [abs_mul]; grw [← mul_sum, h, l]

theorem shift (h : Null a) (m : ℤ) : Null fun i n => a i (n + m) := fun ε e => (h ε e).mono fun _ h F => by simpa using h (F.map (addRightEmbedding m))

theorem tendsto (h : Null a) (n) : Tendsto (a · n) atTop (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
  (h ε e).mono fun _ h => by simpa using h {n}

end Null

variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] [DecidableEq Λ]

structure Natural (D : ∀ i, Datum (Ω i) I Λ) (c : ℕ → NNReal) : Prop where
  large (l : Λ) : Tendsto (fun i => ((D i).v l : ℝ)) atTop atTop
  small : Tendsto (fun i => (D i).ε) atTop (𝓝 0)
  exact (R : ℝ) : ∀ᶠ i in atTop, ∀ j, (D i).Window j R → ∀ l, (D i).K.Exact j l
  pure (R : ℝ) : ∃ M, ∀ ε > 0, ∀ᶠ i in atTop, ∀ j, (D i).Window j R →
    ∃ d, c i * (D i).K.h d j ≤ M ∧ ∀ F : Finset ℤ, d ∉ F → ∑ n ∈ F, c i * (D i).K.h n j ≤ ε

structure Approx (C : ∀ i, CoinSiteAssignment (Ω i) I) (w : ℕ → Weight I) (θ : ℕ → ℝ) (D : ∀ i, Datum (Ω i) I Λ) (c : ℕ → NNReal) (J : Finset I) (j : ℕ → Λ → ℤ)
    (S₀ : Finset I) : Prop where
  μ_eq (i) : (C i).μ = (C 0).μ
  stable (i) : (w i).IsStable
  bounded : ∃ M, ∀ i S, (w i S).1 ≤ M
  sound : ∃ line, ∀ i, (D i).Sound (C i) line J
  natural : Natural D c
  window : ∃ R, ∀ᶠ i in atTop, (D i).Window (j i) R
  disjoint : Disjoint S₀ J
  table (S) : Null fun i n => c i * (D i).table J (j i) S₀ S n - (C i).table (w i) (θ i + n * π) S

end SteinbergForms.Descent.Shadow
