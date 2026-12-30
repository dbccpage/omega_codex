import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.OreFieldOfFractions
import Gln.GaussianModel.AllRanks.ModeratePlaces.MeanPolesToPlaces
import Gln.GaussianModel.AllRanks.ModeratePlaces.Majorant

noncomputable section
namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations.Laurent QuaternionForms Filter Topology MeasureTheory Grand Grand.Volume Grand.Toric Grand.Place
open Grand.Variety (Consts Serves)
open Chow (of)
open scoped Pointwise Grand.Volume

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Countable I] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰}
  {𝓜 : Monos E 𝓒} {m d : ℕ} {Y : Numbers E m} {Q : Val E → ℝ} {ρ : ℝ}

variable (𝓜 Y Q d) in
structure Room where
  L : Type
  [field : CField L]
  j : InPower K F L 𝒰
  A : Place.Ambient L d Y
  polytope : IsPolytope Q
  nonneg : 0 ≤ Q
  big : 0 < Y.num (of Q ^ (d + 1))
  const (x : I → K) : UltraPower.mk 𝒰 (coeff F x) ∈ j.hom '' consts L
  mem {g : I → F} : IsSection 𝓜 Q g → ∃ b, j.hom b = UltraPower.mk 𝒰 g
  sec {P b c} : IsPolytope P → UltraPower.mk 𝒰 c = j.hom b → 𝓜.Below (single c) (points P) → A.Sec P b
  dense : Fractions fun b => ∃ a : ℕ, A.Sec (a • Q) b

attribute [instance] Room.field

theorem Counts.nonempty_room [Module ℚ E] [GaussianFoundations.Unbounded (𝒰 : Filter I)] [Serves K F] (c : Counts 𝓜 Y) (dim : m = d + 1) (q : IsPolytope Q) (z : 0 ≤ Q)
    (pos : 0 < vol Y Q) : Nonempty (Room 𝓜 d Y Q) := by
  subst dim
  obtain ⟨L, _, j, const, mem, dense⟩ := c.exists_field q z pos
  have big := (div_pos_iff_of_pos_right (by positivity)).1 pos
  obtain ⟨A, sec⟩ := exists_ambient (𝓜 := 𝓜) j (w := (d + 1).factorial) (by positivity) q big c
  exact ⟨L, j, A, q, z, big, const, mem _, sec, dense.mono fun b ⟨_, ⟨a, s⟩, e⟩ => ⟨a, sec (q.nsmul a) e s⟩⟩

namespace Room
variable (R : Room 𝓜 d Y Q) {μ : Measure (Pt (Entire R.L))}

def Moderate (ρ : ℝ) (μ : Measure (Pt (Entire R.L))) : Prop := ∀ ⦃t : ℚ⦄, 0 ≤ t → ∀ ⦃c⦄, R.A.Sec ((t : ℝ) • Q) c →
  Place.height μ c ≤ .ofReal (ρ * t) ∧ (IsUnit c → Place.height μ (Ring.inverse c) ≤ .ofReal (ρ * t))

variable {R} in
theorem Moderate.height_le (h : R.Moderate ρ μ) {t : ℚ} (z : 0 ≤ t) {b σ} (x : R.A.Sec ((t : ℝ) • Q) b) (y : R.A.Sec ((t : ℝ) • Q) σ) (u : IsUnit σ) :
    Place.height μ (b * Ring.inverse σ) ≤ .ofReal (2 * (ρ * t)) := by
  grw [height_mul_le, (h z x).1, (h z y).2 u, ENNReal.ofReal_mul zero_le_two]; simp [two_mul]

variable {R} in
theorem Moderate.ae_finite [IsProbabilityMeasure μ] (h : R.Moderate ρ μ) (a : R.L) : ∀ᵐ y ∂μ, a ∈ (special y).finite :=
  ae_finite_of_closure <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨b, σ, ⟨s, x⟩, ⟨t, y⟩, u, l⟩ := R.dense a _ (half_pos p)
    refine ⟨b * Ring.inverse σ, ne_top_of_le_ne_top (by simp) ((height_mul_le ..).trans (add_le_add (h s.cast_nonneg ?_).1 ((h t.cast_nonneg ?_).2 u))), ?_⟩
    · rwa [Rat.cast_natCast, Nat.cast_smul_eq_nsmul]
    · rwa [Rat.cast_natCast, Nat.cast_smul_eq_nsmul]
    rw [dist_eq_norm, rank_sub_fraction u]; linarith

theorem exists_sec [Module ℚ E] {t : ℚ} (p : 0 < t) {g} (s : 𝓜.Below (single g) (t • points Q)) :
    ∃ b, R.j.hom b = UltraPower.mk 𝒰 g ∧ R.A.Sec ((t : ℝ) • Q) b := by
  rw [← points_smul p] at s
  exact (R.mem ⟨⌈(t : ℝ)⌉₊, s.mono (points_mono fun G => by simpa using mul_le_mul_of_nonneg_right (Nat.le_ceil _) (R.nonneg G))⟩).imp fun _ e =>
    ⟨e, R.sec (R.polytope.ratCast_smul p.le) e.symm s⟩

theorem below [Module ℚ E] {φ b} {N : ℝ} (s : R.A.Sec (lin φ) b) (u : IsUnit b) (N0 : 0 ≤ N)
    (size : ∀ ρ > 0, ∀ μ [IsProbabilityMeasure μ], R.Moderate ρ μ → Place.height μ b ≤ .ofReal (ρ * N)) : Place.Below Y d Q (fun G => |G φ|) (2 * N) := by
  have q := R.polytope
  have key {H} (p : IsPolytope H) (l : Q ≤ H) (x : lin φ ≤ H) (y : IsPolytope (H - seg φ)) : Y.num (of (seg φ) * of H ^ d) ≤ N * Y.num (of Q * of H ^ d) := by
    have vol : 0 < Y.num (of H ^ (d + 1)) := R.big.trans_le (by simpa using Y.prod_mono (s := .range (d + 1)) (fun _ _ => q) (fun _ _ => p) fun _ _ => l)
    have deg : 0 < Y.num (of Q * of H ^ d) := R.big.trans_le <| by
      simpa [Fin.prod_univ_succ, pow_succ'] using Y.prod_mono (s := .univ) (F' := Fin.cons Q fun _ : Fin d => H) (fun _ _ => q)
        (fun i _ => i.cases q fun _ => p) fun i _ => i.cases le_rfl fun _ => l
    obtain ⟨μ, _, up, low⟩ := R.A.exists_measure p (R.nonneg.trans l) vol (R.dense.mono fun _ => .imp fun a s => s.mono (p.nsmul a) (by gcongr))
    have := (low s u x y).trans <| size _ (div_pos deg vol) μ fun t o c s => by
      have := up (a := ⌈(t : ℝ)⌉₊) s (smul_nonneg (Rat.cast_nonneg.2 o) R.nonneg) fun G => by
        simpa using mul_le_mul (Nat.le_ceil (t : ℝ)) (l G) (R.nonneg G) (by simp)
      rwa [Chow.of_ratCast_smul q.toric, smul_mul_assoc, map_smul, smul_eq_mul, mul_div_assoc, mul_comm] at this
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm _ N, ← mul_div_assoc, div_le_div_iff_of_pos_right vol] at this
  have e : (fun G : Val E => |G φ|) = seg φ + seg φ - lin φ := funext fun G => by
    rcases le_total 0 (G φ) with h | h <;> simp [seg, h]
  have t := isToric_seg φ
  refine ⟨e ▸ (t.add t).sub (isPolytope_lin φ).toric, fun {H'} h => ?_⟩
  obtain ⟨H, h, o, eq⟩ := exists_nonneg h
  have z := q.add (isPolytope_seg φ)
  have lim (x : Chow E) : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ ^ d * Y.num (x * of (n • H + (Q + seg φ)) ^ d)) atTop (𝓝 (Y.num (x * of H ^ d))) := by
    have c : Continuous fun t : ℝ => Y.num (x * (of H + t • of (Q + seg φ)) ^ d) := by
      simp only [add_pow, Finset.mul_sum, map_sum, smul_pow, mul_smul_comm, smul_mul_assoc, map_smul]; fun_prop
    refine ((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).congr' ((eventually_ne_atTop 0).mono fun n o => ?_)
    dsimp only [Function.comp_apply]
    rw [← smul_eq_mul (_ ^ d), ← map_smul, ← mul_smul_comm, ← smul_pow, Chow.of_add (h.nsmul n).toric z.toric, Chow.of_nsmul h.toric, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by simpa)]
  have := le_of_tendsto_of_tendsto' (lim (of (seg φ))) ((lim (of Q)).const_mul N) fun n => by
    have n0 := nsmul_nonneg o n
    grw [key ((h.nsmul n).add z) (by grw [← n0, ← seg_nonneg φ]; simp) (by grw [← n0, ← R.nonneg]; simp [lin_le_seg])
      (by simpa [← add_assoc] using (h.nsmul n).add q), mul_left_comm]
  rw [(posPart_eq_self (a := fun G : Val E => |G φ|)).2 fun _ => abs_nonneg _, e, Chow.of_sub (t.add t) (isPolytope_lin φ).toric, Chow.of_add t t, show of (Toric.lin φ) = 0 from Chow.of_unit φ, ← eq, sub_zero, add_mul, map_add]
  linarith

end Room
end FormsAsCovers.Graph.JointVariety
