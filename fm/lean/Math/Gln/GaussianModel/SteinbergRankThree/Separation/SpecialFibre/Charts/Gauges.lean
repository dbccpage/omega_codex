import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.MeanGap
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.SharpTests
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.BlockBezout

namespace SteinbergRankThree.Separation.Coords.BezoutWitnessCost
open GaussianFoundations Lin.Sub Filter Topology
open scoped Pointwise

variable {K : Lin} [Tensor K] {ι J N : Type} [Fintype ι] [Finite J]

theorem exists_exponent (s : J → ℝ) : ∃ M > 0, ∀ j, 1 ≤ M * Real.exp (s j) ∧ ∀ w κ, (∀ i, w ≤ κ * Real.exp (s i)) → M * w ≤ κ := by
  cases isEmpty_or_nonempty J
  · exact ⟨1, one_pos, isEmptyElim⟩
  obtain ⟨i, h⟩ := Finite.exists_min s
  have p := Real.exp_pos (s i)
  exact ⟨_, inv_pos.2 p, fun j => ⟨(one_le_inv_mul₀ p).2 (Real.exp_le_exp.2 (h j)), fun w κ l => (inv_mul_le_iff₀' p).2 (l i)⟩⟩

variable [Datum] {𝒞 : Coords K} (𝒮 : 𝒞.BezoutWitnessCost ι) (x : J → 𝒞.A) {δ : ℝ}

theorem sep_of_sampled (d : 0 < δ) : ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ {P y c κ R} {Γ : 𝒞.Gauge ι J}, 0 ≤ κ →
    (∀ j, (Γ.letter j).coord = x j ∧ ∀ v ∈ c, v * (Γ.letter j).isogeny.1.1 ∈ V + 𝒞.periods (x j)) →
    (∀ i j, (Γ.letter i).degree ≤ κ * Real.exp (Γ.letter j).scale) →
    (∀ (n : ℕ) (u : Fin n → ι → Addr) (G : Fin n → Fin n → Prop), (∀ i, (∃ j, G i j) → ∃ s : Set _, R (u i) s ∧ ∀ j, G i j → u j ∈ s) → Γ.Sampled P y η u G 0 0 δ) →
      𝒮.Sep P y c (C * κ) R := by
  obtain ⟨η, e, C, p, γ, zγ, V, n, h⟩ := 𝒮.exists_sharp x d one_pos
  refine ⟨η, e, C, p, V, n, fun {P y c κ R Γ} z cell cost s => .of_simple fun n u G g => ?_⟩
  obtain ⟨M, m, k⟩ := exists_exponent fun j => (Γ.letter j).scale
  simpa using (h (s n u G g) le_rfl le_rfl z m cell fun j => ⟨(k j).1, (k j).2 _ _ (cost j)⟩).simple (mul_pos zγ m)

theorem sep_test (d : 0 < δ) : ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ (P y c κ) (Γ : 𝒞.Gauge ι J), Γ.Even y η → 0 ≤ κ →
    (∀ j, (Γ.letter j).coord = x j ∧ ∀ v ∈ c, v * (Γ.letter j).isogeny.1.1 ∈ V + 𝒞.periods (x j)) →
    (∀ i j, (Γ.letter i).degree ≤ κ * Real.exp (Γ.letter j).scale) →
      𝒮.Sep P y c (C * κ) fun u s => ∃ Y, Continuous Y ∧ ∀ u' ∈ s, Γ.result P y Y u' + δ ≤ Γ.result P y Y u := by
  obtain ⟨η, e, C, p, V, n, h⟩ := 𝒮.sep_of_sampled x (half_pos d)
  refine ⟨η / 2, half_pos e, C, p, V, n, fun P y c κ Γ v z cell cost => h z cell cost fun n u G g => v.sampled (half_lt_self e) (half_lt_self d) fun i k => ?_⟩
  obtain ⟨s, ⟨Y, c, t⟩, m⟩ := g i k
  exact ⟨Y, c, fun j k => t _ (m j k)⟩

variable (𝒮 : 𝒞.BezoutWitnessCost Unit)

theorem sep_single (d : 0 < δ) : ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ P y c κ l ρ, Gauge.Suits ⟨l, 0, ρ⟩ x y η κ V c → ∀ b ≥ 0, ∀ Y,
    𝒮.Sep P (fun _ => y) c (C * κ) fun u s => ∀ u' ∈ s,
      mean ρ (fun t => boundedElementaryDivisorRank b (letterSum P y l (u' () + t) 0) Y) + δ ≤ mean ρ fun t => boundedElementaryDivisorRank b (letterSum P y l (u () + t) 0) Y := by
  obtain ⟨η, e, C, p, V, n, h⟩ := 𝒮.sep_of_sampled x (half_pos d)
  refine ⟨η / 2, half_pos e, C, p, V, n, fun P y c κ l ρ s b z Y => h s.nonneg s.cell s.cost fun n u G g =>
    s.even.sampled_single (half_lt_self e) (half_lt_self d) Y z fun i j k => ?_⟩
  obtain ⟨s, t, m⟩ := g i ⟨j, k⟩
  simp only [mean_zero]; exact t _ (m j k)

theorem deep_test (s : J → ℝ) (d : 0 < δ) : ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ P y c κ l R ρ, Gauge.Suits ⟨l, R, ρ⟩ x y η κ V c →
    (∀ j, (l j).scale = s j) → ∀ m ≥ 1, ∀ b ≥ 0, ∀ b' ≥ 0, ∀ Y : Addr → Addr → P.L.Sub (J × Unit), (∀ u, Continuous (Y u)) →
      𝒮.Deep P (fun _ => y) c (C * m * κ) (C * m * b) (m * b' / C) fun u u' =>
        mean ρ (fun t => mean R fun v => boundedElementaryDivisorRank b' (letterSum P y l (u' () + t) v) (Y (u ()) v)) + δ ≤
          mean ρ fun t => mean R fun v => boundedElementaryDivisorRank b (letterSum P y l (u () + t) v) (Y (u ()) v) := by
  obtain ⟨η, e, C, p, γ, zγ, V, n, h⟩ := 𝒮.exists_sharp x (half_pos d) one_pos
  obtain ⟨M, q, k⟩ := exists_exponent s
  obtain ⟨C', c₁, c₂, c₃⟩ := ((eventually_ge_atTop C).and ((eventually_ge_atTop (C * M)).and (eventually_ge_atTop M⁻¹))).exists
  have p' := p.trans_le c₁
  refine ⟨η / 2, half_pos e, C', p', V, n, fun P y c κ l R ρ t sc m one b z b' z' Y cY => ?_⟩
  have zκ := t.nonneg
  refine Deep.cost (κ := C * (m * κ)) (.of_simple (by positivity) fun n u ε z₀ => ?_) (by rw [← mul_assoc]; gcongr)
  have S := h (M := m * M) (κ := m * κ) (t.even.sampled_deep (P := P) (u := u) (half_lt_self e) (half_lt_self d) (fun i => Y (u i ())) (fun _ => cY _) z z' fun _ _ => id)
    z z' (by positivity) (by positivity) t.cell fun j => by
      rw [mul_assoc, mul_assoc, sc]
      exact ⟨one_le_mul_of_one_le_of_one_le one (k j).1, by gcongr; exact (k j).2 _ _ fun i => sc i ▸ t.cost j i⟩
  filter_upwards [S.simple (by positivity) ε z₀, eventually_ge_atTop 0] with t ⟨T, β, O, o, r⟩ _
  refine ⟨T, β, O, o, r.mono ?_ ?_ le_rfl⟩
  · rw [mul_comm m, ← mul_assoc]; gcongr
  · rw [mul_right_comm m M, ← div_inv_eq_mul _ M]; gcongr

end SteinbergRankThree.Separation.Coords.BezoutWitnessCost
