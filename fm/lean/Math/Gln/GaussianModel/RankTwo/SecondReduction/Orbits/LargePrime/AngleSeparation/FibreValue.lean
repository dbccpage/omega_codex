import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.NearlyConstantJets
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.ValueFromSections

noncomputable section
namespace RankTwoForms.Integers.Orbits.Row
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ α : Type} [Finite κ] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {c m σ η ω : ℝ} {Y Y' : K.Res.Sub Unit} {S : Set Site} {A B : α → K.Sub Unit}

structure HasValue (x : Row α 𝒜) (A : α → K.Sub Unit) (σ : ℝ) (Y : K.Res.Sub Unit) : Prop where
  jets : x.HasJets A σ
  off : On 𝒜.sitesᶜ Y
  near : ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ (κ : Type) [Finite κ], a ≤ Nat.card κ → dist (Y.pow κ ⊔ 𝒜.res.deep κ a) (x.jets κ A a) ≤ η * a

namespace HasValue
variable [PolyClosed R] [Q.Linear] {x : Row α 𝒜} (h : x.HasValue A σ Y) (k : x.HasValue B σ Y')

include h k in
theorem tendsto_rk : Tendsto (fun a => (1 - rk (x.jets Unit B a ⊔ x.jets Unit A a)) / a) (𝓝[>] 0) (𝓝 (1 - rk (Y' ⊔ Y))) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η e => by
    filter_upwards [h.near _ (half_pos e), k.near _ (half_pos e), Ioc_mem_nhdsGT (one_pos (α := ℝ))] with a u v ⟨p, l⟩
    replace l : a ≤ Nat.card Unit := by simpa
    have := (abs_rk_sub_le ..).trans ((dist_sup_sup ..).trans (add_le_add (v Unit l) (u Unit l)))
    rw [← sup_sup_distrib_right, ← Lin.Sub.pow_sup, Ordinary.rk_pow_sup_deep (Class.sup _ k.off h.off) p.le l] at this
    rw [Metric.mem_closedBall, Real.dist_eq, div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p]
    exact (congrArg _ (by simp; ring)).trans_le (this.trans_eq (by ring))

variable [Infinite α]
include h

theorem rk_eq : rk Y = 1 - σ := by
  have := tendsto_nhds_unique (h.tendsto_rk h) (tendsto_nhds_of_eventually_eq (x := σ) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun a l => by
    simp [h.jets.rk_jets (κ := Unit) l.1.le (by simpa using l.2), l.1.ne']))
  simp [← this]

theorem mem {N : SubField K.Res} (p : N.HasPackings) (o : ∀ a : ℚ, N (𝒜.res.polys (Fin 1) a) ∧ N (𝒜.res.deep (Fin 1) a)) (j : N (x.jets (Fin 1) A 1)) : N Y := by
  refine (N.closed Unit).closure_subset (Metric.mem_closure_iff.2 fun η e => ?_)
  obtain ⟨r, z, near⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((h.near _ (half_pos e)).and (Ioc_mem_nhdsGT one_pos))
  obtain ⟨a, l⟩ := exists_rat_btwn (show (0 : ℝ) < r from z)
  obtain ⟨near, z, l⟩ := near l
  have fit : (a : ℝ) ≤ Nat.card (Fin 1) := by simpa
  have eq : 𝒜.res.polys (Fin 1) a ⊓ (Y.pow _ ⊔ 𝒜.res.deep _ a) = 𝒜.res.polys _ a ⊓ Y.pow _ := by
    refine le_antisymm (fun y ⟨m, n⟩ => ⟨m, ?_⟩) (inf_le_inf_left _ le_sup_left)
    obtain ⟨u, s, v, t, rfl⟩ := Lin.Sub.mem_sup.1 n
    rw [← 𝒜.res.mem_polys.1 m, map_add, 𝒜.res.mem_deep.1 t, add_zero]
    exact 𝒜.res.jet_mem .zero _ (𝒜.stable_res h.off) s
  have n : N (x.jets (Fin 1) A a) := h.jets.sup_deep (κ := Fin 1) zero_le_one (by simp) z.le l ▸ Class.sup _ j (o a).2
  refine Orbits.Galois.exists_near_of_tens (V := 𝒜.res.polys (Fin 1) a) p (Class.left _ (Class.inf _ (o a).1 n)) ⟨_, 𝒜.on_res_polys, h.off⟩ ?_
  have left (X : K.Res.Sub (Fin 1)) : X.left Unit = X.comap (.pull (·, ())) := by ext; simp [Unique.forall_iff]
  rw [show (𝒜.res.polys (Fin 1) a).tens Y = (𝒜.res.polys _ a ⊓ Y.pow _).left Unit by ext; simp [Unique.forall_iff], left, left, ← eq, 𝒜.res.rk_polys z.le fit]
  grw [dist_comap_le, dist_inf_inf, dist_self, dist_comm, near _ fit]; linarith [mul_pos e z]

include k

theorem tendsto_excess₂ : Tendsto (fun a => exc (x.jets Unit B a) (x.jets Unit A a) / a) (𝓝[>] 0) (𝓝 (exc Y' Y)) := by
  rw [show exc Y' Y = σ - (1 - rk (Y' ⊔ Y)) by rw [exc, h.rk_eq]; ring]
  exact ((h.tendsto_rk k).const_sub σ).congr' (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun a ⟨p, l⟩ => by
    simp [exc, h.jets.rk_jets (κ := Unit) p.le (by simpa)]; field)

theorem le_excess_of_eventually_le_excess_jets (d : ∀ᶠ a in 𝓝[>] 0, c * a ≤ exc (x.jets Unit B a) (x.jets Unit A a)) : c ≤ exc Y' Y :=
  ge_of_tendsto (h.tendsto_excess₂ k) ((d.and eventually_mem_nhdsWithin).mono fun _ d => (le_div_iff₀ d.2).2 d.1)

theorem excess_mul_le_excess_jets (p : 0 < m) (fit : m ≤ Nat.card κ) : exc Y' Y * m ≤ exc (x.jets κ B m) (x.jets κ A m) :=
  (le_div_iff₀ p).1 <| le_of_forall_lt_imp_le_of_dense fun _ l => (le_div_iff₀ p).2 <| h.jets.mul_le_excess_jets k.jets
    ((((h.tendsto_excess₂ k).eventually_const_le l).and eventually_mem_nhdsWithin).mono fun _ d => (le_div_iff₀ d.2).1 d.1) p fit

theorem dist_le (n : ∀ k, dist (A k) (B k) ≤ ω) : dist Y Y' ≤ 8 * ω := by
  have fit : (1 : ℝ) ≤ Nat.card Unit := by simp
  have := h.jets.dist_le zero_le_one fit k.jets n
  rw [dist_eq_excess_add_excess] at this ⊢; linarith [h.excess_mul_le_excess_jets k one_pos fit, k.excess_mul_le_excess_jets h one_pos fit]

omit k in
theorem eventually_near (e : 0 < η) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ {B Y'}, x.HasValue B σ Y' → (∀ k, dist (A k) (B k) ≤ η) → ∀ (κ : Type) [Finite κ], a ≤ Nat.card κ →
    exc (Y'.pow κ) (x.jets κ B a) ≤ 17 * η * a := by
  filter_upwards [h.near η e, eventually_mem_nhdsWithin] with a u (p : 0 < a) B Y' k n κ _ fit
  have : exc (Y'.pow κ) (Y.pow κ ⊔ 𝒜.res.deep κ a) = a * exc Y' Y := by
    rw [exc, ← sup_assoc, ← Lin.Sub.pow_sup, Ordinary.rk_pow_sup_deep h.off p.le fit, Ordinary.rk_pow_sup_deep (Class.sup _ k.off h.off) p.le fit, exc]; ring
  grw [excess_triangle₄ _ (Y.pow κ ⊔ 𝒜.res.deep κ a), this, excess_le_dist₂, excess_le_dist₂, dist_comm, h.dist_le k n, dist_triangle _ (x.jets κ A a), u κ fit,
    h.jets.dist_le p.le fit k.jets n]
  linarith

end HasValue
end RankTwoForms.Integers.Orbits.Row
