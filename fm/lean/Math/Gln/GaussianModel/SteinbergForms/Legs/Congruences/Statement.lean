import Gln.GaussianModel.SteinbergForms.Legs.Congruences.NeighbourSpecialisation
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.FrobeniusIsogeny

namespace SteinbergForms.Legs.Problem
open Abelian Congr Filter

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] [Finite α] {δ : ℝ}

theorem frobenius_up (x : Problem V ι α) (hδ : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ h > 0, ∃ p₀ : ℕ, ∀ (P : QPlace) σ, p₀ ≤ P.p → P.Frobenius 1 σ → Specialises P σ x x h δ P.p := by
  obtain ⟨h, p, H⟩ := Congr.frobenius (more x) hδ δ1
  obtain ⟨N, H⟩ := Heights.large_iff.1 H
  exact ⟨h, p, N + 1, fun P σ l f => of_more (H P l σ f).1⟩

theorem frobenius_down (x : Problem V ι α) (hδ : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ h > 0, ∃ p₀ : ℕ, ∀ (P : QPlace) (σ τ : Qbar →+* Qbar), p₀ ≤ P.p → P.Frobenius 1 σ → (∀ z, σ (τ z) = z) → Specialises P τ x x (h / P.p) δ (P.p : ℝ)⁻¹ := by
  obtain ⟨h, p, H⟩ := Congr.frobenius (more x) hδ δ1
  obtain ⟨N, H⟩ := Heights.large_iff.1 H
  exact ⟨h, p, N + 1, fun P σ τ l f i => of_more ((H P l σ f).2 τ i)⟩

theorem Splits.specialises {P : QPlace} {S : Finset ι} {y x : Problem V ι α} (h : Splits P S y x) (hδ : 0 < δ) (δ1 : δ ≤ 1) {Δ w : ℝ} (hw : 0 < w)
    (hS : ∀ i ∈ S, x.weight i ≤ w) (hΔ : ∀ a, 0 < x.order a → Δ < δ * x.order a / w) : Specialises P (.id _) y x Δ δ := by
  obtain ⟨K, a, b⟩ := ((eventually_model x).and (eventually_model y)).exists
  exact splits (P := { P with K }) ⟨neighbour_field h.toNeighbour K, h.frame, h.proj, h.up, h.down⟩ (a P).some (b P).some hδ δ1 hw hS hΔ

theorem Avoids.specialises (x : Problem V ι α) (hδ : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ h > 0, ∃ p₀ : ℕ, ∀ (P : QPlace) S y, p₀ ≤ P.p → Avoids P S y x → Specialises P (.id _) y x h δ := by
  obtain ⟨w, w0, l⟩ := exists_bound x.weight
  obtain ⟨κ, κ0, sm⟩ := exists_pos_mul_lt one_pos w
  obtain ⟨N, τ, sl⟩ := exists_slack x hδ δ1 κ0 w0 l
  obtain ⟨w₀, p, D, two, lo, hi⟩ := exists_ratio x
  obtain ⟨h, H, h0⟩ := ((eventually_all.2 fun a => eventually_all.2 fun p : 0 < x.order a =>
    near_lt (f := fun h => h) (a := 0) (b := κ * δ / 2 * x.order a) (by positivity)).and self_mem_nhdsWithin).exists
  obtain ⟨M, k⟩ := Heights.large_iff.1 ((eventually_flat x two).and ((eventually_frame x).and
    (tendsto_comap.eventually (eventually_linear (a := 0) (b := κ * δ / 2 * w₀) (by positivity) 1))))
  refine ⟨h, h0, M + 1, fun P S y l av => ?_⟩
  obtain ⟨K, a, b⟩ := ((eventually_model x).and (eventually_model y)).exists
  obtain ⟨fl, gl, big⟩ := k { P with K } l
  obtain ⟨η, u, fl⟩ := fl (a P).some
  exact avoids (P := { P with K }) (κ' := κ - κ * δ / 2) ⟨neighbour_field av.toNeighbour K, av.long, av.frame, av.lie⟩ ⟨_, _, isAut_map u⟩ (b P).some gl.1 fl two p lo hi sl
    (by linarith) (by nlinarith) (by nlinarith) (by linarith) fun a p => by linarith [H a p]

end SteinbergForms.Legs.Problem
