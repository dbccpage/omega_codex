import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Petridis
import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField

namespace SteinbergRankThree.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {ε Λ : ℝ}

theorem exists_covers (r : k.Rich) (e : 0 < ε) : ∃ θ > 0, θ ≤ 1 / 2 ∧ ∀ {G X : Sys Ω} {v}, G.Over k ⊤ → X.Over k ⊤ → 0 < v →
    v * (1 - θ ^ 2) ≤ G.hull k v → (G * X).hull k (v / θ ^ 2) ≤ v * (1 + 5 * θ ^ 2) → Sys.Covers k ε G X := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ 1 / 2 ∧ θ ≤ ε / 26 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨θ, t0, t1, fun {G X v} g x v0 f b M m Λ l => ?_⟩
  have t2 : θ ^ 2 ≤ θ := by nlinarith
  obtain ⟨s, c, -, h, i⟩ := Hodge.Fixed.exists_share (t := 1 + θ) (L := v / θ ^ 2) (.refl ⊤) le_top (fun _ => id) r r g x (by positivity) (by positivity)
  obtain ⟨h₁, h₂⟩ := h v v0.le
  replace i := i M 0 Λ m le_rfl l
  have d : (G * X).hull k (v / θ ^ 2) / (v / θ ^ 2) ≤ 6 * θ ^ 2 := by grw [b]; field_simp; linarith
  grw [d] at i h₂
  have c1 : c ≤ 12 * θ * v := le_of_mul_le_mul_left (by linarith) t0
  have s1 : 1 - 13 * θ ≤ s := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left t2 v0.le]) v0
  have x1 := (x.mul m).hull_le l
  have g1 := (g.mul m).hull_le l
  have g0 := Sys.hull_nonneg (X := G * M) (k := k) l
  replace te := mul_le_mul_of_nonneg_left te l
  obtain s0 | s0 := le_total s 0
  · linarith [mul_le_mul_of_nonneg_left (s1.trans s0) l]
  simp only [mul_zero, Sys.hull_zero, sub_zero, show ∀ X : Sys Ω, X.map (PartialFieldEmb.refl ⊤).toPPoint = X from Sys.sys_source] at i
  grw [← Sys.hull_mono l (le_mul_of_one_le_left l (le_add_of_nonneg_right t0.le)), ← mul_le_mul_of_nonneg_right s1 (Sys.hull_nonneg l), t2] at i
  linarith [mul_le_mul_of_nonneg_left x1 t0.le, mul_le_mul_of_nonneg_left g1 t0.le, mul_le_mul_of_nonneg_left t2 l]

variable (k F) in
structure IsStable (𝒰 : Ultrafilter ℕ) (Null : (ℕ → Sys Ω) → Prop) (h : (ℕ → Sys Ω) → ℝ → ℝ) : Prop where
  mul {P X Λ} : Null P → (∀ᶠ n in 𝒰, (X n).Over k F) → 0 ≤ Λ → h (P * X) Λ = h X Λ
  base {m} (X : Fin m → ℕ → Sys Ω) (Λ : Fin m → ℝ) : (∀ j, ∀ᶠ n in 𝒰, (X j n).Over k F) → (∀ j, 0 ≤ Λ j) → ∃ (P : _) (κ : ℕ → ℝ), Null P ∧
    (∀ᶠ n in 𝒰, (P n).Over k F ∧ 0 < κ n) ∧ ∀ j, Tendsto (fun n => (P n * X j n).hull k (κ n * Λ j) / κ n) 𝒰 (𝓝 (h (X j) (Λ j)))

namespace IsStable
variable {𝒰 : Ultrafilter ℕ} {Null : (ℕ → Sys Ω) → Prop} {h h' : (ℕ → Sys Ω) → ℝ → ℝ} (s : IsStable k F 𝒰 Null h) {E X : ℕ → Sys Ω} {c v : ℝ}
include s

omit [Complete Ω] in
theorem scale (p : 0 < c) : IsStable k F 𝒰 Null fun X Λ => h X (c * Λ) / c where
  mul n x l := by rw [s.mul n x (by positivity)]
  base X Λ x l := let ⟨P, κ, n, o, t⟩ := s.base X (c * Λ ·) x fun j => mul_nonneg p.le (l j)
    ⟨P, (κ · * c), n, o.mono fun _ o => ⟨o.1, mul_pos o.2 p⟩, fun j => by simpa only [mul_assoc, div_div] using (t j).div_const c⟩

theorem le (s' : IsStable k F 𝒰 Null h') (r : k.Rich) (o : ∀ᶠ n in 𝒰, (E n).Over k F) (x : ∀ᶠ n in 𝒰, (X n).Over k F) (v0 : 0 < v)
    (a : ∀ (m : ℕ) {Λ}, 0 ≤ Λ → h (E ^ m) Λ = min (m ^ 2 * v) Λ) (b : ∀ (m : ℕ) {Λ}, 0 ≤ Λ → h' (E ^ m) Λ = min (m ^ 2 * v) Λ) (l : 0 ≤ Λ) :
    h' X Λ ≤ h (E * X) Λ := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun e => (1 + e) * h (E * X) Λ + 8 * e * Λ)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT one_half_pos] with e ⟨e0, e1⟩
  obtain ⟨m, m0, big⟩ : ∃ m : ℕ, 0 < m ∧ (m + 1) ^ 2 < (1 + (e ^ 2) ^ 2) * m ^ 2 := by
    obtain ⟨m, z, i⟩ := ((eventually_gt_atTop 0).and (((tendsto_inv_atTop_nhds_zero_nat.const_add 1).pow 2).eventually_lt_const
      (u := 1 + (e ^ 2) ^ 2) (by simp; positivity))).exists
    exact ⟨m, z, by field_simp at i; linarith⟩
  have pow (m : ℕ) : ∀ᶠ n in 𝒰, ((E ^ m) n).Over k F := o.mono fun _ o => o.pow m
  have mv : 0 < m ^ 2 * v := by positivity
  have ev : 0 < e ^ 2 * v := by positivity
  obtain ⟨P, κ, null, p, t⟩ := s.base ![E ^ 1, E ^ (m + 1), E ^ (m + 1), E * X] ![v, 2 * (m ^ 2 * v), m ^ 2 * v, Λ]
    (fun j => by fin_cases j; exacts [pow _, pow _, pow _, (o.and x).mono fun _ h => h.1.mul h.2]) fun j => by fin_cases j <;> dsimp <;> positivity
  obtain ⟨Q, κ', -, q, t'⟩ := s'.base ![P * E ^ 1, E ^ m, X] ![2 / e ^ 4 * v, m ^ 2 * v, Λ]
    (fun j => by fin_cases j; exacts [(p.and (pow 1)).mono fun _ h => h.1.1.mul h.2, pow _, x]) fun j => by fin_cases j <;> dsimp <;> positivity
  have full := (t 0).eventually_const_le (u := (1 - e ^ 2) * v) ((a 1 v0.le).symm ▸ by simp; linarith : _ < h (E ^ 1) v)
  have few := (t' 0).eventually_le_const (u := (1 + e ^ 2) * v) <| show h' (P * E ^ 1) (2 / e ^ 4 * v) < _ by
    rw [s'.mul null (pow 1) (by positivity), b 1 (by positivity)]; exact min_lt_of_left_lt (by simp; linarith)
  have lo := (t' 1).eventually_const_le (u := (1 - e ^ 2) * (m ^ 2 * v)) <| show _ < h' (E ^ m) (m ^ 2 * v) by
    rw [b m mv.le, min_self]; exact mul_lt_of_lt_one_left mv (by simp; positivity)
  have hi := ((t 1).sub (t 2)).eventually_le_const (u := (e ^ 2) ^ 2 * (m ^ 2 * v)) <|
    show h (E ^ (m + 1)) (2 * (m ^ 2 * v)) - h (E ^ (m + 1)) (m ^ 2 * v) < _ by
      rw [a _ mv.le, min_eq_right (by gcongr; simp), a _ (by positivity), sub_lt_iff_lt_add]
      exact min_lt_of_left_lt (by push_cast; linear_combination v * big)
  refine le_of_tendsto_of_tendsto (t' 2) (((t 3).const_mul _).add_const _) ?_
  filter_upwards [o, x, p, q, full, few, lo, hi] with n o x ⟨p, k0⟩ ⟨q, k1⟩ full few lo hi
  simp only [Matrix.cons_val, Pi.mul_apply, Pi.pow_apply, pow_one, pow_succ' (E n), ← mul_assoc (P n)] at full few lo hi ⊢
  rw [le_div_iff₀ k0] at full; rw [div_le_iff₀ k1] at few; rw [le_div_iff₀ k1] at lo; rw [← sub_div, div_le_iff₀ k0] at hi
  have u (x) : κ' n / κ n * (κ n * x) = κ' n * x := by field
  have T := (p.mul o).top
  obtain ⟨Y, ζ, y, z1, large, tame⟩ := Petridis.exists_large_tame (ρ := κ' n / κ n) (u := κ n * v) (v := κ n * (m ^ 2 * v)) (L := 2 / e ^ 4)
    r T q.top (o.pow m).top e0 e1 (by positivity) (by positivity) (by positivity) le_rfl (le_of_eq (by field)) (by linarith)
    (by rw [u, mul_comm _ (Q n), mul_left_comm _ (κ' n)]; linarith) (by rw [one_mul, u, mul_comm _ (Q n)]; linarith)
    (by rw [mul_one, mul_left_comm 2]; linarith)
  obtain ⟨K, sub, min, -⟩ := Sys.exists_minimiser (T.mul x.top).source (Λ := κ n * Λ) (by positivity)
  have := (T.mul x.top).pos
  have := K.rank_nonneg
  grw [mul_comm (Q n), tame.hull_le r y T q.top (by positivity) (by positivity) large x.top sub (mul_nonneg k1.le l),
    Sys.hull_le (Sys.source_mem_mul sub.source q.source) (mul_nonneg k1.le l), Sys.hull_eq_div, min, z1]
  linear_combination (norm := (apply le_of_eq; field)) K.rank / (P n * E n * X n).rank * Λ * e0.le

end IsStable
end SteinbergRankThree.Descent.Compare
