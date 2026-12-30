import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.PaddingImage
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Subsheaves

noncomputable section
namespace RankTwoForms.Diagonals.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology
open Sheaf (tilts)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X Y : Ω.Sub Unit} {x θ s Λ ε : ℝ}

theorem tilts_le_dist (x : V.field X) (y : V.field Y) (l : 0 ≤ Λ) : tilts V Λ Y ≤ tilts V Λ X + 2 * Λ * dist X Y := by
  have k (i) := tiltHt_le_add l ((V.height i).emb Y) ((V.height i).emb X)
  simp only [(V.height _).emb.dist_eq y x, dist_comm Y, tilts, Fin.sum_univ_two] at k ⊢
  linarith [k 0, k 1]

theorem cost_tilts_le_corank_mul_hull (y : (sys ⊤ Y).Over V.const V.field) (p : 0 < x) (t : 0 ≤ θ) (t1 : θ ≤ 1) :
    (1 - θ / 2) * (x * tilts V (θ * x) Y) ≤ (1 - rk Y) * (V.hull (sys ⊤ Y) (fun _ => x) ((1 + θ) ^ 2 * x ^ 2) - x ^ 2) := by
  obtain ⟨B, b⟩ := V.family.exists_box fun _ => p.le
  have f := (Sys.over_sys.1 y).2.1
  rw [← V.hullAt_family, (V.modest y).hullAt_eq b (fun _ => p) (by positivity), ← corank_family (V := V)]
  refine le_trans ?_ (b.cost_trunc_rulings_le_corank_mul_hull p (.of_forall fun _ => f) t t1)
  gcongr; linarith
  obtain ⟨X, u, e⟩ := exists_fixed_trunc_eq V (τ := 2 * θ * x) (by positivity) Y
  have ⟨g, h⟩ := subsheaf_family_iff.1 u
  have l := mul_nonneg t p.le
  grw [← e, tilts_le_dist g f l, dot_rulings, u.degree_family, u.degree_family, tilts, Fin.sum_univ_two, tiltHt_le_ht l (h 0), tiltHt_le_ht l (h 1), mul_assoc 2 θ]

theorem cost_corank_mul_hull_le_ht (y : (sys ⊤ Y).Over V.const V.field) (h : ∀ i, Bdl ((V.height i).emb Y)) (p : 0 < x) (t : 0 ≤ θ) :
    (1 - rk Y) * (V.hull (sys ⊤ Y) (fun _ => x) ((1 + θ) ^ 2 * x ^ 2) - x ^ 2) ≤ (1 + θ / 2) * (x * ∑ i, ht ((V.height i).emb Y)) := by
  obtain ⟨B, b⟩ := V.family.exists_box fun _ => p.le
  have ⟨r, d⟩ := Sheaf.rational_fixed y le_top h
  have z := (Sys.over_sys.1 y).2.2
  grw [← V.hullAt_family, (V.modest y).hullAt_eq b (fun _ => p) (by positivity), ← Sheaf.excess_top_eq_one_sub_rank, b.cost_hull_mul_sub_le_deg r t, d, d, Fin.sum_univ_two]
  exact le_of_eq (by field_simp)

variable (S : GenericSurface Ω) {m : Member}

theorem tilts_act_le_ht (p : 0 < s) (d : ∀ i, m.scale i = s) (h : ∀ i, Bdl ((S.variety.height i).emb Y)) (l : 0 < Λ) :
    tilts S.variety (s * Λ) (S.act m Y) ≤ s * ∑ i, ht ((S.variety.height i).emb Y) := by
  obtain z | z := (exc_nonneg ⊤ Y).eq_or_lt
  · obtain rfl : Y = ⊤ := top_unique (excess_eq_zero₂.1 z.symm)
    have n (i) : Neutral ((S.variety.height i).emb (⊤ : Ω.Sub Unit)) := (S.variety.height i).neutral (Class.top _)
    rw [Lax.map_top, tilts]
    simp only [(n _).2, Finset.sum_const_zero, mul_zero]
    exact Finset.sum_nonpos fun i _ => (tiltHt_le_ht (by positivity) (n i).1).trans (n i).2.le
  have y : (sys ⊤ Y).Over S.const ⊤ := Sys.over_sys.2 ⟨Class.top _, trivial, z⟩
  have c (f : ℝ → ℝ) (h : Continuous f) := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  generalize a : tilts S.variety _ _ = A
  generalize b : ∑ i, ht ((S.variety.height i).emb Y) = B
  simpa using le_of_tendsto_of_tendsto (c (fun θ => (1 - θ / 2) * A) (by fun_prop)) (c (fun θ => (1 + θ / 2) * (s * B)) (by fun_prop)) <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with θ ⟨t, t1⟩
    obtain ⟨x, x0, rfl⟩ : ∃ x > 0, θ * x = Λ := ⟨Λ / θ, by positivity, by field_simp⟩
    have lo := cost_tilts_le_corank_mul_hull (V := S.variety) (Y := S.act m Y) (by simpa using (S.over_act (m := m)).2 y) (mul_pos p x0) t.le t1
    have hi := cost_corank_mul_hull_le_ht (V := S.variety) y h x0 t.le
    have e := hull_act S p d (Λ := (1 + θ) ^ 2 * x ^ 2) y (fun _ => x0) (by positivity)
    rw [SitedFieldEmbedding.sysMap_sys, Lax.map_top, mul_left_comm, ← mul_pow] at e
    rw [mul_left_comm θ, a, S.variety_hull, e, Emb.rk_eq] at lo
    rw [b, S.variety_hull] at hi
    exact le_of_mul_le_mul_left (by linear_combination lo + s ^ 2 * hi) (mul_pos p x0)

theorem exists_tilt_act_le (l : 0 < Λ) (e : 0 < ε) : ∃ τ ≥ 0, ∀ {m : Member} {s u} {X : Sys Ω}, 0 < u → (∀ i, m.scale i = s) → X.Over S.const ⊤ →
    ∑ i, (S.height i).tilt ((S.act m).sysMap X) (Λ * (s * u)) / (s * u) ≤ ∑ i, (S.height i).tilt X (τ * u) / u + ε := by
  obtain ⟨τ, t, h⟩ := exists_bundle_near (τ := 2 * Λ) (by positivity) e
  refine ⟨τ, t, fun {m s u X} u0 d x => ?_⟩
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, -, z⟩ := Sys.over_sys.1 x
  obtain ⟨B, -, ⟨-, b⟩, h⟩ := h Ω S.variety N A u u0 n trivial
  have p := d 0 ▸ m.pos 0
  have k := tilts_le_dist (V := S.variety) (X := S.act m B) (Y := S.act m (N ⊓ A)) (Λ := s * (Λ * u)) trivial trivial (by positivity)
  have eq (N A Λ) : ∑ i, (S.height i).tilt (sys N A) Λ = tilts S.variety Λ (N ⊓ A) / exc N A := by
    rw [tilts, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [Height.tilt_sys _ trivial trivial, ← PHom.map_inf _ trivial trivial]; rfl
  grw [tilts_act_le_ht S p d b (by positivity), Emb.dist_eq] at k
  rw [← Finset.sum_div, ← Finset.sum_div, SitedFieldEmbedding.sysMap_sys, eq, eq, ← Hom.map_inf, Emb.excess_hom_eq, mul_left_comm]
  rw [← tilts] at h
  generalize tilts S.variety (τ * u) _ = P at h ⊢
  generalize tilts S.variety _ _ = Q at k ⊢
  field_simp
  linear_combination k + s * h

end RankTwoForms.Diagonals.Scale
