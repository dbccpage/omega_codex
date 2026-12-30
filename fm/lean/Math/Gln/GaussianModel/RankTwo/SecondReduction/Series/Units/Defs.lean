import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Germs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.LocalValuedField
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.NegligibleRankInclusion
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Cells
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) (S : Set Site) (p : RayPrime) {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {θ D : ℝ}

variable {Φ p} in
abbrev Cells.reduced (θ : ℝ) (Z : Stage Q → L.Sub ι) (s : Stage Q × Local Φ p) : (s.2.K.Red θ).Sub ι := s.2.red θ (Z s.1)

namespace HugePrime

def gauge : Gauge (Stage Q × Local Φ p) := ⟨comap Prod.fst (stages Q S), fun s => Φ.weight s.1.2.1 s.1.2.2, fun _ => Φ.weight_nonneg ..⟩

def Keeps (f : Mat ι κ) (V : (Φ.Star.Red D).Sub ι) : Prop :=
  ∃ Z Y, Φ.Germ S V Z ∧ Φ.Germ S (V.map f) Y ∧ ∀ θ > 0, (Φ.gauge S p).LeUpToNegligibleRank (reduced θ Y) fun s => (reduced θ Z s).map f

structure IntegralOn (a : Φ.Star.Map ι κ) : Prop where
  act : a.act (ball 0) ≤ ball 0
  keeps {D : ℝ} : 0 < D → Φ.Keeps S p .fst (redMod D a.graph)

structure Divisor (G : Φ.Star.Map ι κ) : Prop extends Φ.IntegralOn S p G where
  divide {μ : Type} [Finite μ] {a : Φ.Star.Map μ ι} : a.act (ball 0) ≤ ball 0 → Φ.IntegralOn S p (G.comp a) → Φ.IntegralOn S p a

variable {Φ S p} {V V' : (Φ.Star.Red D).Sub ι} {T : (Φ.Star.Red D).Sub κ} {Z Z' : Stage Q → L.Sub ι} {Y : Stage Q → L.Sub κ} {f : Mat ι κ}

theorem eventually_gauge {P : Stage Q × Local Φ p → Prop} :
    (∀ᶠ s in (Φ.gauge S p).l, P s) ↔ ∀ᶠ n in hyperfilter ℕ, ∀ u, ∀ᶠ s in cells Q S, ∀ x, P ((n, u, s), x) :=
  eventually_comap.trans (eventually_congr (q := fun s => ∀ x, P (s, x)) (.of_forall fun s => ⟨fun h _ => h _ rfl, by rintro h _ rfl; exact h _⟩))

variable (d : 0 < D)
include d

theorem Germ.map_le (z : Φ.Germ S V Z) (y : Φ.Germ S T Y) (l : V.map f ≤ T) : (Φ.gauge S p).LeUpToNegligibleRank (fun s => (reduced θ Z s).map f) (reduced θ Y) := by
  have t := (z.tendsto_excess₂ d y f).comp (tendsto_comap (f := Prod.fst (β := Local Φ p)))
  rw [excess_eq_zero₂.2 l, mul_zero] at t
  exact squeeze_zero (fun _ => mul_nonneg (Φ.weight_nonneg ..) (exc_nonneg ..))
    (fun s => mul_le_mul_of_nonneg_left ((excess_mono₃ (Lax.map_le ..) le_rfl).trans ((s.2.red θ).excess_spec_le ..)) (Φ.weight_nonneg ..)) t

theorem Germ.le (z : Φ.Germ S V Z) (y : Φ.Germ S V' Z') (l : V ≤ V') : (Φ.gauge S p).LeUpToNegligibleRank (reduced θ Z) (reduced θ Z') := by
  simpa using z.map_le (f := 1) (p := p) (θ := θ) d y (by simpa)

theorem Germ.corankTendsto_of_germ (z : Φ.Germ S V Z) : (Φ.gauge S p).CorankTendsto (reduced θ Z) (D * exc ⊤ V) := by
  have t := ((germ_top (ι := ι)).tendsto_excess₂ d z 1).comp (tendsto_comap (f := Prod.fst (β := Local Φ p)))
  simp only [Lin.Sub.map_one] at t
  exact t.congr fun s => by simp [gauge, exc]

theorem Keeps.le (k : Φ.Keeps S p f V) (z : Φ.Germ S V Z) (y : Φ.Germ S T Y) (l : T ≤ V.map f) (h : 0 < θ) :
    (Φ.gauge S p).LeUpToNegligibleRank (reduced θ Y) fun s => (reduced θ Z s).map f :=
  have ⟨_, _, z', y', k⟩ := k
  (y.le d y' l).trans ((k θ h).trans ((z'.le d z le_rfl).map f))

theorem IntegralOn.germs {a : Φ.Star.Map ι κ} (h : Φ.IntegralOn S p a) : Φ.germs S d (redMod D a.graph) :=
  have ⟨Z, _, z, _⟩ := h.keeps d; ⟨Z, z⟩

theorem IntegralOn.eventually [HasCopies L] {a : Φ.Star.Map ι κ} {Z ε} (h : Φ.IntegralOn S p a) (z : Φ.Germ S (redMod D a.graph) Z) (t : 0 < θ) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ u, ∀ᶠ s in cells Q S, ∀ v, 0 < Q.unit (p, v) → 0 < ord (power W p 1) v →
      Φ.weight u s * (Nat.card ι - testAt (power W p 1) v (θ * (Q.unit (p, v) / Φ.unit / ord (power W p 1) v)) .fst (Z (n, u, s))) ≤ ε := by
  have k := (h.keeps d).le d z germ_top (eq_of_le_of_rk_le le_top (by
    have := (pol_le_iff (a := a)).2 h.act
    rw [Reduction.ValuationRanks.Valuations.pol_eq] at this
    grw [← test_eq_rk _ _ d, ← rk_map_red_le_test _ _ d, rk_top]; linarith)).ge t
  filter_upwards [eventually_gauge.1 (Tendsto.eventually_le_const e k)] with n k u
  filter_upwards [k u] with s k v pos o
  obtain ⟨x, rfl⟩ := exists_local Φ pos o
  simpa [reduced, gauge, exc, x.rk_map_red t] using k x

end HugePrime
end RankTwoForms.Integers
