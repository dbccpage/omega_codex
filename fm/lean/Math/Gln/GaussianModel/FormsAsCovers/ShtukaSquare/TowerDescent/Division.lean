import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Ratios

namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety

theorem Tower.kernel_samples {K F σ ι : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Fintype σ] [Fintype ι] {d : ℕ} [NeZero d] (X : Tower K F late σ d)
    {g p : ι → UltraPower F late} {D : ι → σ → ℝ} {ξ : ι → X.AmbientFunctions} (m : ∀ j, ξ j ∈ X.Γ (D j)) (e : ∑ j, g j • ξ j = 0) (n : ∑ j, p j • ξ j ≠ 0) :
    ∃ b : ι → UltraPower F late, (∀ j, X.IsSample (b j)) ∧ (∀ j, b j ∈ X.𝒜 (D j)) ∧ ∑ j, g j * b j = 0 ∧ ∑ j, p j * b j ≠ 0 := by
  obtain ⟨z, k⟩ := Variety.Ambient.mk_surjective K _ _ (∑ j, p j • ξ j)
  obtain ⟨r, q, big⟩ : ∃ r > 0, ∀ᶠ q in iteratedPairUltrafilter, r ≤ Variety.size K (X.κ q.2) (z q) := by
    simpa [← k, Variety.Ambient.mk_eq_zero, Metric.tendsto_nhds, abs_of_nonneg, Variety.size_nonneg, Ultrafilter.frequently_iff_eventually] using n
  obtain ⟨b, s, m, e, l⟩ := X.exists_samples (α := Unit) (g := fun _ : Unit => g) (p := p) (r := r) (fun _ => m) (fun _ _ => e) fun w i ε q =>
    (big.and (Variety.Ambient.exists_of_mem (Set.mem_of_eq_of_mem k (i ())) q)).mono <| by
      rintro i ⟨l, b, ⟨c, d⟩, e⟩
      grw [l, ← add_sub_cancel b (z i), Variety.size_add_le, e, Variety.size_le_norm, ← rank_mul_le_left (w i) c, ← d]; rfl
  exact ⟨b, s, m, e (), norm_pos_iff.1 (q.trans_le l)⟩

variable {K F₀ F : Type} [OpField K] [OpField F₀] [OpField F] [Consts K F] [Serves K F] {d : ℕ} [NeZero d]

set_option maxHeartbeats 400000 in
theorem Tower.mul_mem_sections_of_countable_tests (X : Tower K F late Unit d) (φ : F₀ →ₒ F) {θ : ℚ → UltraPower F late} (scalar : ∀ t, IsScalar (θ t)) {P : ℚ → (Unit → ℚ) × ℕ → ℕ → F₀ → Prop}
    (mem : ∀ a (s : ℕ → F₀), (∀ b, ∀ᶠ m in late, P a b m (s m)) → θ a * UltraPower.map late φ (.mk late s) ∈ X.𝒜 (real fun _ => a)) {u c : ℕ → F₀} {a : ℚ} (unit : ∀ m, IsUnit (u m))
    (h : ∀ S : Set ({e : ℚ // 0 < e} × (Unit → ℚ) × ℕ), S.Finite → ∀ᶠ m in late, ∃ σ β, ∀ b ∈ S,
      IsUnit σ ∧ P b.1 b.2 m (ev (u m) * od 1) ∧ P b.1 b.2 m (ev (u m) * od σ) ∧ P a b.2 m β ∧ ‖ev (c m) * od σ - β‖ ≤ 1 / (b.2.2 + 1)) :
    θ a * UltraPower.map late φ (.mk late c) ∈ X.𝒜 (real fun _ => a) := by
  obtain ⟨f, onto⟩ := exists_surjective_nat ({e : ℚ // 0 < e} × (Unit → ℚ) × ℕ)
  obtain ⟨s, h⟩ := GaussianFoundations.exists_diagonal_nat (l := late) (A := fun _ => F₀ × F₀)
    (p := fun k m s => IsUnit s.1 ∧ P (f k).1 (f k).2 m (ev (u m) * od 1) ∧ P (f k).1 (f k).2 m (ev (u m) * od s.1) ∧ P a (f k).2 m s.2 ∧
      ‖ev (c m) * od s.1 - s.2‖ ≤ 1 / ((f k).2.2 + 1)) fun k => (h _ ((Set.finite_Iic k).image f)).mono fun m ⟨σ, β, h⟩ => ⟨(σ, β), fun j l => h _ ⟨j, l, rfl⟩⟩
  replace h := (onto.forall (p := fun b => ∀ᶠ m in late, IsUnit (s m).1 ∧ P b.1 b.2 m (ev (u m) * od 1) ∧ P b.1 b.2 m (ev (u m) * od (s m).1) ∧ P a b.2 m (s m).2 ∧
    ‖ev (c m) * od (s m).1 - (s m).2‖ ≤ 1 / (b.2.2 + 1))).2 h
  have eq : ev (UltraPower.mk late c) * .mk late (fun m => od (s m).1) = .mk late fun m => (s m).2 := by
    rw [ev_mk, ← map_mul, ← sub_eq_zero, ← map_sub, UltraPower.mk_eq_zero]
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
    obtain ⟨k, l⟩ := exists_nat_one_div_lt p
    exact (h (⟨1, one_pos⟩, 0, k)).mono fun m h => by simpa using h.2.2.2.2.trans l.le
  suffices θ a * UltraPower.map late φ (ev (.mk late c)) ∈ X.𝒜 (real fun _ => a) by
    obtain ⟨g, e : ev _ = _⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even (UltraPower.mk late c)
    have := Tower.smul_mem_𝒜 g⁻¹ this
    rwa [e, map_smul, smul_mul', (scalar _).fixed, inv_smul_smul] at this
  refine X.mem_𝒜.2 fun t => X.saturated_Γ _ <| nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε ε0 _ => ?_
  obtain ⟨e, e0, thin⟩ := X.exists_thin (ε := ε) t ε0
  have one := mem (e ()) (fun m => ev (u m) * od 1) fun b => (h (⟨_, e0 ()⟩, b)).mono fun m h => h.2.1
  have den := mem (e ()) (fun m => ev (u m) * od (s m).1) fun b => (h (⟨_, e0 ()⟩, b)).mono fun m h => h.2.2.1
  have num := mem a (fun m => (s m).2) fun b => (h (⟨_, e0 ()⟩, b)).mono fun m h => h.2.2.2.1
  replace unit : IsUnit (UltraPower.mk late fun m => ev (u m) * od (s m).1) := isUnit_iff_rank.2 <| tendsto_nhds_unique (UltraPower.tendsto_rank late _) <|
    tendsto_nhds_of_eventually_eq ((h (⟨1, one_pos⟩, 0)).mono fun m h => isUnit_iff_rank.1 (((unit m).map ev).mul (h.1.map od)))
  refine (Rk_quot (e := real e) den ((scalar _).1.mul (unit.map _)) (Set.mem_of_eq_of_mem ?_ (X.mul_mem num one)) t).trans (by simpa using thin)
  rw [show (fun m => ev (u m) * od (s m).1) = (fun m => od (s m).1) * fun m => ev (u m) * od 1 from funext fun m => by rw [Pi.mul_apply, map_one, mul_one, (commute_evenEmbedding_oddEmbedding ..).eq],
    map_mul, map_mul, ← eq, map_mul, ((scalar (e ())).commute _).left_comm]
  simp only [mul_assoc]

end FormsAsCovers.Blur.True
