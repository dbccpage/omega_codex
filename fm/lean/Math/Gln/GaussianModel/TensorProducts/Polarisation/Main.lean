import Gln.GaussianModel.TensorProducts.Polarisation.Stumps.Sign
import Gln.GaussianModel.TensorProducts.Polarisation.Stumps.Shallowness

noncomputable section
namespace GaussianTensorProducts.Theory.Seed
open Grand.Limit Filter Real Polar Base

variable {I P ι J A : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ρ : ℝ} {R L Q ω : ι → ℝ} {α : ι → A → ℝ} {S : ι → Finset ℕ} {𝒯 : Theory R P}
  (s : 𝒯.Seed J)

structure Sits (𝒮 : Theory R P) (t : Bool → ι → ℝ) (st : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)) (q : ι → ℕ) (c : ι → ℝ) (pos : Bool → J → A)
    (B : A → ι → P → ℝ) (T : A → ι → Set P) : Prop where
  apart : s.Apart 𝒮 t fun i p => ω i * zs (S i) p / 2
  banded : 𝒮.Banded ρ L α T
  ready (a) : GaussianTensorProducts.Ready 𝒮 st q c a (B a)
  strip_eq (σ j i p) : s.ϑ j i (GaussianTensorProducts.flow (t σ i) p) = strip ρ (α i (pos σ j)) p / 2
  bandFlowEqHalf (σ j i p) : s.B j i (GaussianTensorProducts.flow (t σ i) p) = B (pos σ j) i p / 2
  tube (σ j i) : ∀ p ∈ 𝒮.good i, GaussianTensorProducts.flow (t σ i) p ∈ s.tube j i → p ∈ near ρ (α i (pos σ j))

variable {𝒮 : Theory R P} {t : Bool → ι → ℝ} {st : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)} {q : ι → ℕ} {c : ι → ℝ} {pos : Bool → J → A}
  {B : A → ι → P → ℝ} {T : A → ι → Set P}

variable (𝒮 st q c) in
def _root_.GaussianTensorProducts.Theory.Completes (a : A) (tube : ι → Set P) (X₀ : ι → Loc P) (r : ι → Cls P) : Prop := ∃ X o y y', 𝒮.IsUpright ρ (α · a) tube X ∧
  𝒮.IsUpright ρ (α · a) tube (fun i => lab (fun p => tilt (c i) (α i a) p) * X i) ∧ 𝒮.full.Null (fun i => cut (fun p => strip ρ (α i a) p / 2) * (X₀ i - X i)) ∧
  Evals R 𝒮.good (fun i => zs (S i)) X (fun i p => min (strip ρ (α i a) p) (ω i * zs (S i) p)) o ∧
  Evals R 𝒮.good (fun i => zs (S i)) X (fun i => (st i).stump (q i) (c i) a) y ∧
  Evals R 𝒮.good (fun i => zs (S i)) (fun i => lab (fun p => tilt (c i) (α i a) p) * X i) (fun i => bridge (q i) (c i)) y' ∧ ∀ i, r i = y i - o i + y' i

namespace Sits
variable {s} (h : s.Sits 𝒮 t st q c pos B T)
include h

theorem polarises [Nonempty J] : s.Polarises 𝒮 t (fun i p => ω i * zs (S i) p / 2) (fun i => (st i).polar (q i) (c i)) fun i => outer (q i) (c i) := by
  have r := h.ready (pos true (Classical.arbitrary J))
  refine ⟨r.isBase_polar, r.isBase_outer, ⟨_, .const 2, r.dominates_fibres⟩, fun σ j Z m => ?_, fun σ j => ?_⟩ <;> replace r := h.ready (pos σ j)
  · obtain ⟨u, f, e⟩ : ∃ u, Fibre R u ∧ ∀ i p, deep (S i) (ω i) (B (pos σ j) i) p ≠ 0 → Z i p = u i p := by
      obtain rfl | rfl := List.mem_pair.1 m
      exacts [r.polar_deep, r.outer_deep r.first]
    refine ⟨u, f.linear, NegligibleSize.zero.congr fun i p => ?_⟩
    have := e i p
    rw [h.bandFlowEqHalf]; clear * - this; grind [deep]
  refine ⟨fun i p => 2⁻¹ * (st i).own (pos σ j) p, _, .const 2⁻¹, r.boundedSize_own.mul (.const _), NegligibleOn.mul (GaussianTensorProducts.Under.isOver r.under_positionTest r.site.over_fibreSum) (.const _),
    fun i => ((st i).polarisation_dominates_component (by linarith [r.four_le i]) _).const_mul (by simp), .of_eq_zero fun i p m => ?_⟩
  obtain ⟨_, o, e, -⟩ := r.site.on_near (h.tube σ j i p m.1 m.2)
  simp only [h.strip_eq, e, (st i).associatedObject_eq o, min_div_div_right (zero_le_two (α := ℝ))]; ring

theorem move {σ j Z Z' W W' X y} {κ : ι → ℂ} (ev : Evals R 𝒯.good Z (s.X j) W y) (k : Bounded R κ) (x : 𝒮.IsUpright ρ (α · (pos σ j)) (T (pos σ j)) X)
    (null : 𝒮.full.Null fun i => cut (fun p => strip ρ (α i (pos σ j)) p / 2) * (κ i • Loc.pull (GaussianTensorProducts.flow (t σ i)) (s.X j i) - X i))
    (u : GaussianTensorProducts.Under R (fun i p => Z i (GaussianTensorProducts.flow (t σ i) p)) Z')
    (e : ∀ i, ∀ p ∈ 𝒮.good i, 2 * W i (GaussianTensorProducts.flow (t σ i) p) = W' i p ∧ |W' i p| ≤ strip ρ (α i (pos σ j)) p) :
    Evals R 𝒮.good Z' X W' fun i => (2 * κ i) • (isMap_flow P (t σ i)).pull (y i) := by
  obtain ⟨_, f⟩ := h.apart.fits σ
  exact Evals.null (𝒯 := 𝒮.full) ((((((ev.flow (h.apart.bounded σ)).shrink (G' := 𝒮.good) fun i p m => by simpa [← f.good, flow_flow, flow_zero]).smul k).const_mul
    (.const 2)).mono u).congr (fun _ => rfl) (fun i p m => (e i p m).1) (by simp [smul_smul])) x.carried.test.slim null
    (.of_le_mul (.const 2) fun i p m => by linarith [(e i p m).2]) x.lives.tame.step

end Sits

theorem sign [Fintype J] [Nonempty J] : ∃ (y : J → ι → Cls P) (C : ι → ℝ), Bounded R C ∧
    (∀ j, Evals R 𝒯.good (s.B j) (s.X j) (s.ϑ j) (y j) ∧ ∀ i, y j i ∈ grade P (half n)) ∧
    ∀ {A : Type} {ρ} {α : ι → A → ℝ} {L Q ω : ι → ℝ} {S : ι → Finset ℕ} {st : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)} {𝒮 t q c pos B T},
    s.Sits 𝒮 t st q c pos B T → ∀ {a κ : Bool → J → ι → ℂ} {r : Bool → J → ι → Cls P} {ξ : ι → Cls P}, (∀ σ j, Bounded R (a σ j)) → (∀ σ j, Bounded R (κ σ j)) →
    (∀ σ j i, ‖a σ j i * (2 * κ σ j i)‖ ^ 2 ≤ exp (half n * t σ i)) →
    (∀ σ j, 𝒮.Completes st q c (pos σ j) (T (pos σ j)) (fun i => κ σ j i • Loc.pull (GaussianTensorProducts.flow (t σ i)) (s.X j i)) (r σ j)) →
    (∀ i, ξ i = ∑ σ, ∑ j, a σ j i • ((2 * κ σ j i) • (isMap_flow P (t σ i)).pull (y j i) + r σ j i)) →
    ∀ᶠ i in Polar.large R, -C i ≤ (-1) ^ half n * (deg (ξ i * star (ξ i))).re := by
  obtain ⟨y, C, b, mild, sign⟩ := s.claim
  refine ⟨y, _, b.add (.const 1), mild, fun {A ρ α L Q ω S st 𝒮 t q c pos B T} h a κ r ξ ba bκ le rest eq => ?_⟩
  obtain ⟨d, sign, ev⟩ := sign h.apart fun i => (((isConvex_zs (S i)).const_mul (abs_nonneg (ω i))).div_const zero_le_two).congr fun p => by
    simpa [abs_div, abs_of_nonneg (setFibre_nonneg (S i) p)] using abs_of_nonneg (h.apart.nonneg i p)
  let η σ j i := (2 * κ σ j i) • (isMap_flow P (t σ i)).pull (y j i) + r σ j i
  let δ σ j i := (2 * κ σ j i) • (isMap_flow P (t σ i)).pull (d j i)
  have key (σ j) : Bdd R (η σ j) ∧ 𝒮.IsDivisorClassCombination (fun i => (st i).polar (q i) (c i)) (fun i => η σ j i - δ σ j i) ∧ IsNegligibleClass R (fun i => cl (outer (q i) (c i)) * η σ j i) ∧
      ∃ u, Fibre R u ∧ IsNegligibleClass R fun i => cl ((st i).polar (q i) (c i)) * η σ j i - cl (u i) * δ σ j i := by
    obtain ⟨X, _, _, _, x, x', null, ko, k, k', e⟩ := rest σ j
    have rd := h.ready (pos σ j)
    have z (i) (p : P) := mul_nonneg (zero_le_one.trans (rd.one_le i)) (setFibre_nonneg (S i) p)
    have o (i) (p : P) := strip_nonneg (α := α i (pos σ j)) rd.site.pos p
    obtain ⟨a, b, u, f, c⟩ := GaussianTensorProducts.Ready.piece h.ready h.banded x x'
      (h.move (ev j).2.1 (bκ σ j) x null (.of_le fun i p => by simp only [h.bandFlowEqHalf, setFibre_flow, deep]; clear * -; grind) fun i p m => by
        have z := z i p; have o := o i p
        simp only [h.strip_eq, setFibre_flow, deep, rd.site.eq i p m]; clear * - z o; grind)
      (h.move (ev j).2.2 (bκ σ j) x null (.of_le_mul rd.bω fun i p => by have z := z i p; rw [setFibre_flow]; clear * - z; grind) fun i p m => by
        have z := z i p; have o := o i p
        simp only [h.strip_eq, setFibre_flow, rd.site.eq i p m]; clear * - z o; grind) ko k k'
    refine ⟨((((mild j).1.bdd.flow (h.apart.bounded σ)).smul ((Bounded.const 2).mul (bκ σ j))).add ((k.bdd.sub ko.bdd).add k'.bdd)).congr fun i => ?_,
      Combines.congr a fun i => ?_, b.congr fun i => ?_, u, f, c.congr fun i => ?_⟩ <;> simp only [η, δ, e, map_sub, smul_sub] <;> ring
  choose bdd stump outer u lin inner using key
  obtain rfl := funext eq
  refine sign.stump (L := u) h.apart h.polarises le (.sum fun σ _ => .sum fun j _ => (bdd σ j).smul (ba σ j))
    (Combines.congr (.sum (s := .univ) fun σ _ => .sum (s := .univ) fun j _ => .smul (stump σ j) (ba σ j)) fun i => ?_)
    (IsNegligibleClass.congr (.sum (s := .univ) fun σ _ => .sum (s := .univ) fun j _ => (outer σ j).smul (ba σ j)) fun i => ?_) (fun σ j => (lin σ j).linear)
    (IsNegligibleClass.congr (.sum (s := .univ) fun σ _ => .sum (s := .univ) fun j _ => (inner σ j).smul (ba σ j)) fun i => ?_) <;>
    simp only [η, δ, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm, smul_smul]

end GaussianTensorProducts.Theory.Seed
