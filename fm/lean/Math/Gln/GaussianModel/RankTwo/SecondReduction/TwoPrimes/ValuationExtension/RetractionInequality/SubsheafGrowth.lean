import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.GaussianStackCost
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.FlatProducts
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.TruncatedHeightBound
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.ClassInvariance

noncomputable section
namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Change Algebraicity₂.Gauss

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {T : Sys Ω} {Y G J : Ω.Sub Unit} {z Λ ρ : ℝ} {d : ℕ}

def growth (T : Sys Ω) (z Λ : ℝ) (Y : Ω.Sub Unit) : ℝ := exc ⊤ Y * (V.hull (T * sys ⊤ Y) (fun _ => z) Λ - V.hull T (fun _ => z) Λ)

variable {V} (t : T.Over V.const V.field) (l : 0 ≤ Λ)
include t l

theorem cost_tendsto_growth₂ (z) (y : V.field Y) : Tendsto (fun p => cost V.const (p.1 * T) (Λ * p.2) Y / p.2) (V.pads z) (𝓝 (growth V T z Λ Y)) := by
  obtain e | e := (exc_nonneg ⊤ Y).eq_or_lt
  · simpa only [cost, growth, ← e, zero_mul, zero_div] using tendsto_const_nhds
  refine (((V.tendsto_pads z (t.mul (Sys.over_sys.2 ⟨Class.top _, y, e⟩)) l).sub (V.tendsto_pads z t l)).const_mul _).congr fun p => ?_
  rw [cost, mul_comm (Maass.sys ⊤ Y), mul_assoc p.1]; ring

theorem hull_mono {z' Λ' : ℝ} (p : 0 < z) (a : z ≤ z') (b : Λ ≤ Λ') : V.hull T (fun _ => z) Λ ≤ V.hull T (fun _ => z') Λ' := by
  have := V.pads_neBot p
  refine le_trans (le_of_tendsto_of_tendsto (V.tendsto_pads z t l) (V.tendsto_pads z t (l.trans b)) ?_) (Descent.Image.hull_mono V t p a (l.trans b))
  filter_upwards [V.pads_over z] with q ⟨_, u⟩ using div_le_div_of_nonneg_right (Sys.hull_mono (by positivity) (by gcongr)) u.le

theorem growth_split (p : 0 < z) (j : V.const J) (y : V.field Y) : growth V T z Λ (J ⊔ Y) + growth V T z Λ (J ⊓ Y) ≤ growth V T z Λ Y := by
  have := V.pads_neBot p
  refine le_of_tendsto_of_tendsto ((cost_tendsto_growth₂ t l z (Class.sup _ (V.le j) y)).add (cost_tendsto_growth₂ t l z (Class.inf _ (V.le j) y))) (cost_tendsto_growth₂ t l z y) ?_
  filter_upwards [V.pads_over z] with q ⟨o, u⟩
  have c := cost_isMultiplicativeRankFunctional₂ (o.mul t).top (mul_nonneg l u.le)
  rw [← add_div]; gcongr
  simpa [c.const j] using c.submodular (A := J) (B := Y) trivial trivial

theorem growth_gauss (p : 0 < z) (y : V.field Y) (g : V.field G) (s : IsGauss V.const (.ind Y) d ρ G) (r : 0 ≤ ρ) :
    growth V T z Λ G * (2 * ρ * √d) ≤ d * growth V T z Λ Y := by
  have := V.pads_neBot p
  refine le_of_tendsto_of_tendsto ((cost_tendsto_growth₂ t l z g).mul_const _) ((cost_tendsto_growth₂ t l z y).const_mul _) ?_
  filter_upwards [V.pads_over z] with q ⟨o, u⟩
  rw [div_mul_eq_mul_div, ← mul_div_assoc]; gcongr ?_ / _
  refine gauss_le (cost_isMultiplicativeRankFunctional₂ (o.mul t).top (mul_nonneg l u.le)) (fun g => ?_) s r
  rw [cost, cost, ← (sys_eq_iff.2 ⟨g, by simp, rfl⟩ : Maass.sys ⊤ Y = Maass.sys ⊤ (perm g Y))]; simp [exc]

end

variable {A : Ground} {Z : Sys (Fun A.k)} {Y : (Fun A.k).Sub Unit} {v θ ε Λ : ℝ}

@[simp] theorem map_id (Y : (Fun A.k).Sub Unit) : Fun.map A.id.emb Y = Y := by simp [SitedFieldEmbedding.upow, Fun.map, SitedFieldEmbedding.uprod_id]

theorem lift_id (Z : Sys (Fun A.k)) : lift A.id Z = Z := by obtain ⟨N, B, rfl⟩ := Z.exists_rep; rw [lift_sys, map_id, map_id]

theorem cl_id (α) : A.id.cl α = α := Prod.ext rfl (IsChange.prim_id ..)

variable (x : A.S.Fixed Z) (vol : dot (A.S.cls Z) (A.S.cls Z) = 2 * v)
include x vol

theorem eventually_hull_le (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, A.S.V.hull (Z ^ m) (fun _ => w * m) (Λ * m ^ 2) ≤ (v + ε) * m ^ 2 := by
  have h : A.S.V.family.HasVolume (fun _ => Z) (dot (A.S.cls Z) (A.S.cls Z) / 2) := by simpa [dot_cls, sq] using A.S.V.family.isInter.volume x
  refine (h Λ l ε e).mono fun w h => ?_
  filter_upwards [h, eventually_gt_atTop 0] with m h p
  rw [Pi.pow_def, A.S.V.hullAt_family, Fintype.card_fin, vol] at h
  exact (div_le_iff₀ (by positivity)).1 (by linarith [(abs_le.1 h).2, min_le_left (2 * v / 2) Λ])

theorem frequently_step_le (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ᶠ m : ℕ in atTop,
    A.S.V.hull (Z ^ m * Z) (fun _ => w * m) (Λ * m ^ 2) - A.S.V.hull (Z ^ m) (fun _ => w * m) (Λ * m ^ 2) ≤ (2 * v + 4 * ε) * m := by
  filter_upwards [eventually_hull_le x vol l e, eventually_mem_nhdsWithin] with w h (p : 0 < w) bad
  obtain ⟨n, bad⟩ := eventually_atTop.1 (bad.and (eventually_gt_atTop 0))
  let φ (m : ℕ) := A.S.V.hull (Z ^ m) (fun _ => w * m) (Λ * m ^ 2) - (v + 2 * ε) * (m ^ 2 - m)
  have mono (m) (o : n ≤ m) : φ n ≤ φ m := by
    induction m, o using Nat.le_induction with
    | base => rfl
    | succ m o i =>
      have := hull_mono (z := w * m) (z' := w * (m + 1 : ℕ)) (Λ := Λ * m ^ 2) (Λ' := Λ * (m + 1 : ℕ) ^ 2) (x.pow (m + 1)).isOver
        (by positivity) (mul_pos p (mod_cast (bad m o).2)) (by gcongr; simp) (by gcongr; simp)
      have b := not_le.1 (bad m o).1
      rw [← pow_succ] at b
      refine i.trans ?_
      simp only [φ]; push_cast at this ⊢; linarith
  have big := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨m, a, b, c⟩ := (h.and ((eventually_ge_atTop n).and
    ((big.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-(v + 2 * ε)) (big.const_mul_atTop e))).eventually_gt_atTop (-φ n)))).exists
  have : φ n ≤ _ - _ := mono m b
  linarith

theorem eventually_le_growth (v0 : 0 < v) (y : A.S.V.Subsheaf Y) (t : θ ∈ Set.Ioc 0 1) (e : 0 < ε) : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    m * ((1 - θ / 2) * (dot (A.S.cls Z) (A.S.poles Y) - ε * ‖A.S.cls Z‖) - ε) ≤ growth A.S.V (Z ^ m) (w * m) ((1 + θ) ^ 2 * v * m ^ 2) Y := by
  obtain ⟨t0, t1⟩ := t
  obtain ⟨τ, τ0, h⟩ := A.gaussian_flag_class_stable (isStack_ind _ Y) (Nullstellensatz.Shadow.lawSupportedIn_ind Y) y e
  obtain ⟨ρ, r, h⟩ := ((eventually_gt_atTop 0).and h).exists
  obtain ⟨κ, k, small⟩ := exists_pos_mul_lt (show 0 < θ * v by positivity) (τ * ‖A.S.cls Z‖)
  have η : 0 < ε * κ / (4 * ρ) := by positivity
  filter_upwards [eventually_hull_le (Λ := (1 + θ) ^ 2 * v) x vol (by positivity) η, eventually_mem_nhdsWithin] with w hull (w0 : 0 < w)
  filter_upwards [hull, eventually_trunc_le x vol t0.le t1 w0 η, (tendsto_natCast_atTop_atTop.const_mul_atTop k).eventually_ge_atTop 1] with m hull meter big
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_right (one_pos.trans_le big) k.le
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, κ * m ≤ n ∧ n ≤ 2 * (κ * m) := ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨G, g⟩ : ∃ G, IsGauss A.S.V.const (.ind Y) (n ^ 2) ρ G := by
    obtain ⟨s, c⟩ := exists_isCopySum (.ind Y) (n ^ 2)
    exact (exists_isStack A.S.V s (by linarith [show 0 ≤ ρ * √(n ^ 2 : ℕ) by positivity])).imp fun _ h => ⟨s, c, h⟩
  obtain ⟨sub, -, h⟩ := h _ (pow_pos (mod_cast n0) 2) G g
  have up := growth_gauss (Λ := (1 + θ) ^ 2 * v * m ^ 2) (x.pow m).isOver (by positivity) (mul_pos w0 m0) y.1 sub.1 g r.le
  replace h := (h A A.id _ (nef_cls Z)).2 (2 * θ * v * m)
  specialize meter A A.id G sub.1
  simp only [Nat.cast_pow, Real.sqrt_sq n0.le, cl_id, map_id, stable, lift_id] at h up meter
  specialize h (by grw [hi]; linear_combination 2 * m * small.le)
  rw [growth, excess_top_left] at up
  have c : 0 ≤ 1 - θ / 2 := by linarith
  have g0 := rk_nonneg G
  have g1 := sub_nonneg.2 (rk_le_one G)
  grw [← h] at meter
  generalize growth _ _ _ _ Y = γ, A.S.V.hull (Z ^ m * _) _ _ = a, A.S.V.hull (Z ^ m) _ _ = b, dot (A.S.cls Z) (A.S.poles Y) - _ = D, 1 - θ / 2 = s at *
  replace meter : s * (n / (2 * ρ) * D) * m ≤ (1 - rk G) * (a - b) + ε * (κ * m) * m / (2 * ρ) := by
    linear_combination (norm := (field_simp; ring_nf; rfl)) m ^ 2 * meter + (1 - rk G) * hull + ε * κ / (4 * ρ) * m ^ 2 * g0
  grw [lo] at meter
  refine le_of_mul_le_mul_left ?_ (pow_pos n0 2)
  linear_combination (norm := (field_simp; ring_nf; rfl)) 2 * ρ * n * meter + up

end RankTwoForms.Falls
