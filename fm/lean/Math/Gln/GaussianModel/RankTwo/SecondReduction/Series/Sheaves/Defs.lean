import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Planes.Matrices.AbsoluteValues
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Envelope

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Graphs Maass Lin.Sub Filter Topology Real ValuedField Square Planes

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def fraction {L : Lin} (a : L.Map μ κ) (c : L.Map ι κ) (J : L.Sub κ) : L.Sub (μ ⊕ ι) := (a.copair (-c)).preimage J

section
variable {K : Lin} [Tensor K] [ValuedField K]

structure IsValued (P : SubField K) : Prop where
  const : ∃ k ≤ P, k.Rich ∧ P ≤ Maass.old k ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : K.Sub ι⦄, k X → k Y → red (X ⊔ Y) = red X ⊔ red Y
  protected ball {t : ℝ} : 0 < t → ModOver P (ball t : K.Mod Unit)

end

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W)

structure Generator (C : ℝ → L.Sub Unit) (ρ : ℝ) (S : Set Site) where
  map : Posn → Φ.Star.Map Unit Unit
  staircase {u : Posn} (t) : |u.1| ≤ ρ → sub (Φ.diag (Φ.old (C t))) ⊓ ball t ≤ (map u).act (ball 0) ∧ (map u).act (ball 0) ≤ sub (Φ.diag (Φ.old (C t))) ⊔ ball t
  on_map (u) : On S (map u).graph
  bounded (u) : Φ.bounded (map u).graph
  exact (t) {θ : ℝ} : 0 ≤ θ → Φ.Exact fun u => lat (map (u + t)).graph ⊔ ball θ
  k : ℕ → ℕ
  a (n) : L.Map Unit (Fin (k n))
  c (n) : L.Map Unit (Fin (k n))
  J (n) : L.Sub (Fin (k n))
  graph_eq (u) : (map u).graph = Φ.pow.lim fun n => Φ.far (fun t => fraction (a n) (c n) (Θ.tr t (J n))) u
  on_terms (n) : On S (a n).graph ∧ On S (c n).graph ∧ On S (J n)
  J_mem (n) : Θ.field (J n)
  rk_J (n) : rk (J n) = k n - 1
  neutral (n) : Neutral (c n).graph
  injective (n) : Function.Injective (a n) ∧ Function.Injective (c n)
  pole : ∃ x : ℝ, 0 ≤ x ∧ ∀ n, Bdl (a n).graph ∧ deg (Sum.elim (fun _ => 0) fun _ => x • W.infty) (a n).graph = 0 ∧ ht (a n).graph = ht (a n).range
  general {ε : ℝ} : 0 < ε → ∀ᶠ n in atTop, ∀ t v θ, 0 ≤ θ → (1 - ε) * θ ≤ excessUpToDepth (c n).range (Θ.tr t (J n)) v θ
  least : ℝ
  least_eq : least = 2 * |ρ| + 5
  colength {ε : ℝ} : 0 < ε → ∀ᶠ n in atTop, ∀ (x : PrimePlace L) (u : Posn) θ, 0 < Q.unit x → (∀ y : ℝ, 0 ≤ y → Away (y • W.infty) x.2) → |u.1| ≤ ρ →
    0 ≤ θ → least ≤ log (x.1 : ℕ) →
    (1 - ε) * θ - Q.unit x / Φ.unit * (len (ball 0) ((map u).act (ball 0)) + ε) ≤ excessUpToDepth (a n).range (Θ.tr (u + x.1.frob) (J n)) x.2 θ

class Bounds : Prop where
  isBounded {ι : Type} [Finite ι] {X : Φ.Star.Sub ι} : Φ.bounded X → Φ.IsBounded X
  isValued : IsValued Φ.bounded
  of_ht {ι : Type} [Finite ι] {A : ℕ → L.Sub ι} {H : ℝ} : (∀ n, Bdl (A n) ∧ ht (A n) ≤ H) → Φ.bounded (Φ.pow.lim fun n => Φ.old (A n))
  far {ι : Type} [Finite ι] {P} {A : Posn → L.Sub ι} (u) : Q.IsFn P A → Φ.bounded (Φ.diag (Φ.far A u))
  lattice {ι : Type} [Finite ι] {F : ℕ → Q.Factor} {U : ℕ → L.Sub ι} {k : ℕ → ℕ} {ξ : ℕ → Posn} {w x ℓ ρ : ℝ} {A : Set Site} : 0 < w → 0 < ℓ → ℓ ≤ 1 →
    A.Countable → (∀ n, w ≤ (F n).width ∧ (F n).width ≤ w * k n ∧ |(ξ n).1| ≤ ρ ∧ Disjoint A (F n).sites) →
    (∀ n, Bdl (U n) ∧ U n ≤ ((F n).T w).pow ι ∧ SlopesGe 0 ⊥ (U n) (-x)) → Tendsto (fun n => (F n).width / k n) atTop (𝓝 0) →
    ∃ f : ∀ n, Φ.K.Map (Fin (k n)) Unit, (∀ n, On Aᶜ (f n).graph ∧ (f n).act (ball 0) = ball 0 ∧
      (f n).ker = (Φ.far (fun t => (F n).K (shift t (strip 0 ℓ ((F n).width / k n / ℓ)))) (ξ n)).pow _) ∧
        ∀ θ : ℝ, ModOver Φ.bounded ((Φ.pow.limMod fun n => ((f n).left ι).act ((lat (Φ.old (U n))).right _)) ⊔ ball θ)
  generator {C : ℝ → L.Sub Unit} {d : ℝ} {A T : Set Site} (ρ) : Monotone C → (∀ t, Neutral (C t) ∧ On T (C t)) → (∀ t < 0, C t = ⊥) → C d = ⊤ →
    A.Countable → T.Countable → Disjoint A T → ∃ S, S.Countable ∧ Disjoint A S ∧ Nonempty (Φ.Generator C ρ S)

end HugePrime
end RankTwoForms.Integers
