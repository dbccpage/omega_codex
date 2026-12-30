import Gln.GaussianModel.Ramanujan.FormalSchemes.FrobeniusRoots.FrameExpansion
import Gln.GaussianModel.Ramanujan.FormalSchemes.FrobeniusRoots.ChangeOfCoefficients
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Affine

namespace RamanujanBound.Formal.Space.Frame
open Filter Finset TopologicalSpace
open MvPowerSeries (C constantCoeff)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]
  (E : 𝔛.Frame) {x : 𝔛.Z} {u : 𝔛.Series}

variable (R x) in
def affineOver : AddSubmonoid (𝔛.SeriesOver R) := .closure {t | ∃ r, ∃ φ ∈ E.affine x, C r * 𝔛.scalar R φ = t}

theorem reverse_mem {t : 𝔛.SeriesOver Rᵐᵒᵖ} (h : t ∈ E.affineOver Rᵐᵒᵖ x) : 𝔛.reverse t ∈ E.affineOver R x :=
  (AddSubmonoid.closure_le (S := (E.affineOver R x).comap 𝔛.reverse)).2
    (by rintro _ ⟨r, φ, m, rfl⟩; exact AddSubmonoid.subset_closure ⟨r.unop, φ, m, by simp [(scalar_comm φ (C r.unop)).eq]⟩) h

variable {E} in
theorem cancel (hu : 𝔛.taylor x E.s * u = 1) (m n : ℕ) : u ^ (m + n) * 𝔛.taylor x E.s ^ n = u ^ m := by
  rw [pow_add, mul_assoc, ← mul_pow, mul_comm u, hu]; simp

variable [IsLocallyFinite k p] [IsRankRing R]

theorem exists_root (σ : Twist k R p) (𝒱 : 𝔛.LocalSystem R) (fixed : ∀ x y, σ.symm (𝒱.move x y)⁻¹.val = (𝒱.move x y)⁻¹.val)
    (hu : 𝔛.taylor x E.s * u = 1) {n : ℕ} (hn : 2 * E.m < n) : ∃ (m : ℕ) (G : Fin m → 𝔛.Z → 𝔛.SeriesOver R),
    (∀ i, 𝒱.IsRow (n * E.e) (G i)) ∧ (∀ t, (∀ i, G i x * t = 0) → t = 0) ∧ ∀ i, ∃ b : Fin m → 𝔛.SeriesOver R,
      (∀ j, b j ∈ E.affineOver R x) ∧ 𝔛.scalar R (u ^ n) * G i x = ∑ j, b j * σ.series (𝔛.scalar R (u ^ n) * G j x) := by
  let N (j : ℕ) : Set (𝔛.SeriesOver R) := {v | ∃ F, 𝒱.IsRow (j * E.e) F ∧ 𝔛.scalar R (u ^ j) * F x = v}
  have mono : Monotone N := by
    rintro i j l _ ⟨F, h, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    exact ⟨_, h.mul_left (fun _ => (IsGerm.taylor (E.pow_mem j)).scalar), by rw [← mul_assoc, ← map_mul, map_pow _ E.s, cancel hu]⟩
  let ε α := u ^ (p * 𝔛.d) * 𝔛.taylor x (E.mono α)
  have step {i j v} (l : i + 2 * E.m ≤ 2 * j) (h : v ∈ N i) : ∃ w : _ → _, (∀ α, w α ∈ N j) ∧ v = ∑ α, 𝔛.scalar R (ε α) * σ.series (w α) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show E.m ≤ j by omega)
    obtain ⟨F, f, rfl⟩ := mono (show i ≤ p * j by nlinarith [(Fact.out : p.Prime).two_le]) h
    obtain ⟨G, g, e⟩ := E.expand_row σ fixed (n := j * E.e) (by simpa [mul_assoc] using f)
    refine ⟨fun α => 𝔛.scalar R (u ^ (j + E.m)) * G α x, fun α => ⟨G α, by simpa [add_mul] using g α, rfl⟩, ?_⟩
    rw [← cancel hu _ (p * (E.m + 𝔛.d)), map_mul, mul_assoc, e, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [map_mul σ.series, σ.series_map, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul, ← map_mul]; congr 2; simp only [ε]; ring
  obtain ⟨m, G, g, gen⟩ := 𝒱.exists_generators (n * E.e)
  have span {v} (h : v ∈ N n) : ∃ c : Fin m → R, v = ∑ i, C (c i) * (𝔛.scalar R (u ^ n) * G i x) := by
    obtain ⟨F, h, rfl⟩ := h
    exact (gen F h).imp fun c e => by simp only [e, mul_sum, scalar_left_comm _ (C _)]
  refine ⟨m, G, g, fun t h => ?_, fun i => ?_⟩
  ·
    let A (j : ℕ) : Set R := {c | ∀ v ∈ N j, v.constantCoeff * c = 0}
    have twist {i j} (l : i + 2 * E.m ≤ 2 * j) : Set.MapsTo σ.toRingEquiv (A j) (A i) := fun c a v h => by
      obtain ⟨w, hw, rfl⟩ := step l h
      rw [map_sum, sum_mul]
      exact sum_eq_zero fun α _ => by rw [map_mul, mul_assoc, σ.constantCoeff_series, ← map_mul, a _ (hw α)]; simp
    have back {c} (a : c ∈ A n) : ∃ b ∈ A n, σ.toRingEquiv b = c := by
      obtain ⟨_ | i, h, e⟩ := σ.periodic c
      · omega
      exact ⟨_, (twist (by omega)).iterate i a, by rwa [Function.iterate_succ_apply'] at e⟩
    have all j : A n ⊆ A (n + j) := by
      induction j with
      | zero => rfl
      | succ j h => intro c a; obtain ⟨b, hb, rfl⟩ := back a; exact twist (by omega) (h hb)
    have order i : ∀ c ∈ A n, ∀ j, ∀ v ∈ N j, ((i + 1 : ℕ) : ℕ∞) ≤ (v * C c).order := by
      induction i with
      | zero => intro c a j v h; simpa [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero] using all j a v (mono (by omega) h)
      | succ i o =>
        intro c a j v h
        obtain ⟨b, hb, rfl⟩ := back a
        obtain ⟨w, hw, rfl⟩ := step (j := j + E.m) (by omega) h
        rw [sum_mul]
        refine sum_induction _ (fun t : 𝔛.SeriesOver R => (i + 2 : ℕ) ≤ t.order) (fun _ _ => le_order_add) (by simp) fun α _ => ?_
        rw [mul_assoc, ← σ.series_C, ← map_mul]
        exact le_order_mul_left _ (σ.le_order_series (o b hb _ _ (hw α)))
    have zero {c} (h : ∀ i, (G i x).constantCoeff * c = 0) : c = 0 := by
      have a : c ∈ A n := fun v i => by obtain ⟨b, rfl⟩ := span i; simp [sum_mul, mul_assoc, h]
      refine 𝒱.eq_zero_of_forall_mul x (frequently_atTop.2 fun j => ⟨j * E.e, Nat.le_mul_of_pos_right _ E.pos, fun F f => ?_⟩)
      rw [← (((IsUnit.of_mul_eq_one_right _ hu).pow j).map (𝔛.scalar R)).mul_right_eq_zero, ← mul_assoc, ← MvPowerSeries.order_eq_top_iff,
        ENat.eq_top_iff_forall_ge]
      exact fun i => le_trans (by simp) (order i c a j _ ⟨F, mod_cast f, rfl⟩)
    ext α
    induction α using WellFoundedLT.induction with | _ α low => ?_
    refine zero fun i => ?_
    have := congrArg (MvPowerSeries.coeff α) (h i)
    rw [MvPowerSeries.coeff_mul] at this
    refine Eq.trans (Eq.symm (sum_eq_single (0, α) (fun ⟨a, b⟩ e n => ?_) (by simp))) this
    obtain rfl : a + b = α := mem_antidiagonal.1 e
    rw [low b (lt_add_of_pos_left _ (pos_iff_ne_zero.2 fun e => n (by simp [e])))]; simp
  · obtain ⟨w, h, e⟩ := step (j := n) (by omega) ⟨G i, g i, rfl⟩
    choose c hc using fun α => span (h α)
    refine ⟨fun j => ∑ α, C (σ.toRingEquiv (c α j)) * 𝔛.scalar R (ε α), fun j => sum_mem fun α _ =>
      AddSubmonoid.subset_closure ⟨_, _, ⟨_, _, E.mono_mem α, ?_⟩, rfl⟩, ?_⟩
    · simp only [ε, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
    · simp only [sum_mul]; rw [e, sum_comm]
      refine sum_congr rfl fun α _ => ?_
      rw [hc α, map_sum, mul_sum]
      exact sum_congr rfl fun j _ => by rw [map_mul σ.series, σ.series_C, ← mul_assoc, (scalar_comm _ (C _)).eq]

end RamanujanBound.Formal.Space.Frame
