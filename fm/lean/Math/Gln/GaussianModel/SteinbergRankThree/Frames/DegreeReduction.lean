import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.RationalJetSystems

namespace SteinbergRankThree.Surface.Var.Symmetries
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.Symmetries Φ} {t : Finset Φ} {κ ρ ρ' : ℝ}

theorem Reaches.mono (r : R.Reaches t ρ) (l : ρ ≤ ρ') : R.Reaches t ρ' := fun w p ε e =>
  (r w p ε e).mono fun _ ⟨X, x, d⟩ => ⟨X, x, d.mono (by gcongr)⟩

theorem exists_step (k : 0 < κ) (a : v.HasWronskians κ) (j : v.HasJetDegrees κ) (c : R.Coarsens) :
    ∃ C > 0, ∀ {ρ ρ'}, R.Reaches t ρ → 2 * C * ρ + κ < ρ' * (2 * C + κ) → R.Reaches t ρ' := by
  obtain ⟨C₀, p₀, a⟩ := a
  obtain ⟨C, l₀, l₁⟩ := exists_ge_ge C₀ S.bound
  have pC : 0 < C := p₀.trans_le l₀
  refine ⟨C, pC, fun {ρ ρ'} r lt W pW ε e => ?_⟩
  obtain ⟨h, ⟨⟨l, hκ⟩, hε⟩, ph⟩ := ((((ContinuousAt.eventually_lt (f := fun h : ℝ => 2 * C * ρ + κ + 2 * h)
    (g := fun h => ρ' * (2 * C + κ - h)) (x₀ := 0) (by fun_prop) (by fun_prop) (by simpa using lt)).and (eventually_lt_nhds k)).and
      (eventually_lt_nhds (by positivity : 0 < ε / 3))).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  replace ph : 0 < h := ph
  obtain ⟨m, a, pm⟩ := ((a h ph).and (eventually_gt_atTop 0)).exists
  have pd : 0 < 2 * C + κ - h := by linarith
  obtain ⟨θ, pθ, rfl⟩ : ∃ θ > 0, W = m * θ * (2 * C + κ - h) := ⟨W / (m * (2 * C + κ - h)), by positivity, by field_simp⟩
  obtain ⟨δ, pδ, c⟩ := c t (ε / 3 / m) (by positivity)
  have := plateau_neBot (G := G) pθ
  obtain ⟨ψ, ⟨z, top⟩, s⟩ := (((plateau_ne_zero (G := G) (t := θ)).and plateau_peak).and ((eventually_all_finset t).2 fun φ _ =>
    have q := R.scale_pos φ
    (R.scaling φ).tendsto_app_plateau.eventually ((plateau_nhdsSet S.nhd_mem).and ((j _ (mul_pos q pθ) h ph).and
      (a (t := (R.scaling φ).scale * θ) (w := (R.scaling φ).scale * (C * θ)) (w' := (R.scaling φ).scale * (C * (m * θ))) (mul_pos q pθ)
        (by rw [mul_left_comm]; gcongr) (by rw [mul_left_comm (m : ℝ), mul_left_comm]; gcongr)))))).exists
  obtain ⟨α, ⟨X, x, d⟩, c⟩ := ((r (C * θ) (by positivity) δ pδ).and_eventually (c (C * θ) (by positivity) (h * θ) (by positivity) z
    (fun φ n => (s φ n).1) (by rw [top]; gcongr))).exists
  obtain ⟨Y, y, dY⟩ := c (c := (κ + h) * θ) x d fun φ n => by rw [mul_left_comm]; exact (s φ n).2.1
  refine ((r (C * (m * θ)) (by positivity) (ε / 3) (by positivity)).and_eventually ((eventually_all_finset t).2 fun φ n =>
    (R.scaling φ).tendsto_app_thin.eventually (s φ n).2.2)).mono fun β ⟨⟨Z, z, dZ⟩, a⟩ =>
      ⟨Y ^ m * Z, ⟨(y.over.pow m).mul z.over, fun {φ} n => ?_⟩, ((dY.pow m).mul dZ).mono ?_⟩
  · rw [R.conj_mul φ (y.over.pow m) z.over, R.conj_pow φ y.over]
    convert (a φ n (y.has n) (z.has n)).mono (δ := ε) (by rw [mul_div_cancel₀ _ (by positivity)]; linarith) using 1
    rw [min_eq_left hκ.le]; ring
  · linarith [mul_le_mul_of_nonneg_left l.le (by positivity : 0 ≤ (m : ℝ) * θ)]

theorem Reaches.of_one_lt (r : R.Reaches t ρ) (k : 0 < κ) (a : v.HasWronskians κ) (j : v.HasJetDegrees κ) (c : R.Coarsens) (l : 1 < ρ') :
    R.Reaches t ρ' := by
  obtain ⟨C, p, s⟩ := exists_step (t := t) k a j c
  obtain ⟨q, lo, hi⟩ := exists_between ((div_lt_one (by positivity)).2 (by linarith) : 2 * C / (2 * C + κ) < 1)
  have pq : 0 < q := lo.trans' (by positivity)
  rw [div_lt_iff₀ (by positivity)] at lo
  have h (n : ℕ) : R.Reaches t (1 + q ^ n * (|ρ| + 1)) := by
    induction n with
    | zero => exact r.mono (by linarith [le_abs_self ρ])
    | succ n ih => exact s ih (by rw [pow_succ]; linarith [mul_lt_mul_of_pos_left lo (by positivity : 0 < q ^ n * (|ρ| + 1))])
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 l) (by positivity : 0 < |ρ| + 1)) hi
  exact (h n).mono (by linarith [(lt_div_iff₀ (by positivity)).1 l])

end SteinbergRankThree.Surface.Var.Symmetries
