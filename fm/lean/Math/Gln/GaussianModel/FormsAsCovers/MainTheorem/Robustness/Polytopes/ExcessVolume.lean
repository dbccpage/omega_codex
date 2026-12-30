import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Defect
import Gln.GaussianModel.AllRanks.ModeratePlaces.Majorant

namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {A B R U W Z : P → ℝ} {θ : ℝ} {l : Filter ι}

private theorem cv (a : IsConvex A) (k : ℕ) : IsConvex (k • A) := nsmul_mem (S := (convex P).Convex) a k

theorem Effective.vol_step (h : X.Effective (B - A)) (a : IsConvex A) (b : IsConvex B) (r : IsConvex R) :
    X.vol (R + (d + 1) • A) ≤ X.vol (B + (R + d • A)) := by
  obtain ⟨Y⟩ : Nonempty X.Over := ⟨X.self⟩
  obtain ⟨t, unit, broad⟩ := h Y
  have c := Divisors.add_mem b (Divisors.add_mem r (cv a d))
  rw [← ENNReal.ofReal_le_ofReal_iff (Free.vol_nonneg X c), ← Free.Rk_Γ Y c, ← Free.Rk_Γ Y (Divisors.add_mem r (cv a _))]
  refine le_of_eq_of_le ?_ (Rk.mono_left (show (Free.Γ Y (R + (d + 1) • A)).map (Free.op Y t) ≤ _ from Submodule.map_le_iff_le_comap.2 fun ξ m => ?_))
  · rw [Rk.map_bot, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (unit.map (Free.op Y))).1]
  obtain ⟨x, ⟨(L : ∀ k, Val (X.E k) → ℝ), y, near, params, rfl⟩, mem, -⟩ := Y.all.params a
  obtain ⟨Q, q⟩ := X.exists_near r
  have eq (k : ℕ) : Free.Γ Y (R + k • A) = Y.tower.limΓ (Q + k • L) := Tests.Tower.Γ_eq (T := Y.tower) (q.add (Tests.Tower.near_nsmul (T := Y.tower) near k))
  obtain ⟨f, mf, e⟩ := Tests.Tower.koszul_limΓ (T := Y.tower) params q (c := Pi.single univ ξ)
    (fun S => by
      obtain rfl | ne := eq_or_ne S univ
      · rw [Pi.single_eq_same, card_fin]; exact (eq _).le m
      · rw [Pi.single_eq_of_ne ne]; exact zero_mem _)
    (funext fun S => (Koszul.d_apply ..).trans (sum_eq_zero fun i _ => by
      rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ i) (notMem_erase i S)).symm, smul_zero, smul_zero]))
  replace e := congrFun e univ
  rw [Pi.single_eq_same, Koszul.d_apply] at e
  refine e ▸ sum_mem fun i _ => zsmul_mem ?_ _
  have k := (eq _).ge (mf (univ.erase i))
  rw [card_erase_of_mem (mem_univ i), card_fin] at k
  have := Free.map_Γ_le (Y := Y) (broad.mem b (add_sub_cancel A B).le (mem i)) _ ⟨_, k, rfl⟩
  rwa [← Subring.mem_center_iff.1 (Subtype.prop _) t, map_mul] at this

theorem Effective.vol_le (h : X.Effective (B - A)) (a : IsConvex A) (b : IsConvex B) : X.vol A ≤ X.vol B := by
  have key (k : ℕ) : ∀ R, IsConvex R → X.vol (R + k • A + d • A) ≤ X.vol (R + k • B + d • A) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro R r
      refine le_trans (le_of_eq ?_) ((h.vol_step a b (Divisors.add_mem r (cv a k))).trans (le_trans (le_of_eq ?_) ((ih _ (Divisors.add_mem r b)).trans_eq ?_))) <;>
        (congr 1; module)
  have lim := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto ((X.tendsto_vol (cv a d) a).comp lim) ((X.tendsto_vol (cv a d) b).comp lim) ((eventually_gt_atTop 0).mono fun k z => ?_)
  have e {D} (c : IsConvex D) : X.vol ((k : ℝ)⁻¹ • d • A + D) = (k : ℝ)⁻¹ ^ d * X.vol (0 + k • D + d • A) := by
    rw [zero_add, ← X.vol_smul (Divisors.add_mem (cv c k) (cv a d)) (by simp), smul_add, ← Nat.cast_smul_eq_nsmul ℝ k, inv_smul_smul₀ (by positivity), add_comm]
  exact (e a).trans_le ((mul_le_mul_of_nonneg_left (key k 0 (convex P).Convex.zero_mem) (by simp)).trans (e b).ge)

theorem vol_add_smul_le (r : IsConvex R) (w : IsConvex W) {t : ℚ} (z : 0 ≤ t) (one : t ≤ 1) : X.vol (R + (t : ℝ) • W) ≤ X.vol R + t * X.vol (R + W) := by
  obtain ⟨⟨Q, q⟩, N, n⟩ := And.intro (X.exists_near r) (X.exists_near w)
  refine le_of_tendsto_of_tendsto' (q.add (n.smul (fun _ => z) tendsto_const_nhds)).tendsto (q.tendsto.add ((q.add n).tendsto.const_mul _)) fun k => ?_
  replace q := q.polytope k; replace n := n.polytope k
  simp only [Pi.add_apply Q]
  rw [(X.chart k).variety.vol_eq (q.add (n.ratCast_smul z)), (X.chart k).variety.vol_eq q, (X.chart k).variety.vol_eq (q.add n), ← mul_div_assoc, ← add_div]
  gcongr
  have top := ((X.chart k).variety.vol_eq q).le.trans' ENNReal.toReal_nonneg
  rw [le_div_iff₀ (by positivity), zero_mul] at top
  generalize (X.chart k).variety.numbers = Y at top
  have pos (i j : ℕ) : 0 ≤ Y.num (Chow.of (N k) ^ (i + 1) * Chow.of (Q k) ^ j) := by
    rw [pow_succ', mul_assoc]; exact Place.num_nonneg' Y n (mul_mem (pow_mem (Place.of_mem_nef n) _) (pow_mem (Place.of_mem_nef q) _))
  rw [add_comm (Q k), add_comm (Q k), Chow.of_add (n.ratCast_smul z).toric q.toric, Chow.of_add n.toric q.toric, Chow.of_ratCast_smul n.toric, add_pow, add_pow]
  simp only [← nsmul_eq_mul', map_sum, map_nsmul, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [mul_sum, sum_range_succ', sum_range_succ', add_comm]
  refine add_le_add (by simp) (le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (mul_nonneg (mod_cast z) (by simpa)))
  rw [mul_smul_comm]
  gcongr
  exacts [pos .., pow_le_of_le_one (mod_cast z) (mod_cast one) (by simp)]

namespace ExcessTendstoZero
variable {A B : ι → P → ℝ} (h : X.ExcessTendstoZero Z l A B) (a : ∀ i, IsConvex (A i)) (b : ∀ i, IsConvex (B i)) (z : IsConvex Z) (big : X.IsBig U) (pos : 0 < θ)
include h a b z big pos

theorem vol_le_add : ∀ᶠ i in l, ∀ᶠ N : ℝ in atTop, ∀ q, IsConvex q → X.vol (A i ⊔ B i + q) ≤ X.vol (B i + q + θ • (U + N • Z)) :=
  (h (big.smul pos)).mono fun i k => by
    filter_upwards [(tendsto_id.const_mul_atTop pos).eventually k, eventually_ge_atTop 0] with N e y q c
    refine Effective.vol_le (e.mono fun p => ?_) (((a i).max (b i)).add c) (((b i).add c).add (Divisors.smul_mem pos.le (big.convex.add (Divisors.smul_mem y z))))
    simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, id]; clear * -; grind

theorem vol_le : ∀ᶠ i in l, ∀ᶠ N : ℝ in atTop, ∀ q, IsConvex q → X.vol (A i ⊔ B i + q) ≤ X.vol (B i + q) + θ * X.vol (B i + q + (U + N • Z)) := by
  obtain ⟨t, y, lt⟩ := exists_rat_btwn (lt_min pos one_pos)
  rw [lt_min_iff] at lt
  refine (h.vol_le_add a b z big y).mono fun i k => (k.and (eventually_ge_atTop 0)).mono fun N k q c => ?_
  have r := Divisors.add_mem (b i) c
  have w := Divisors.add_mem big.convex (Divisors.smul_mem k.2 z)
  have := Free.vol_nonneg X (Divisors.add_mem r w)
  grw [k.1 q c, vol_add_smul_le r w (mod_cast y.le) (mod_cast lt.2.le), lt.1]

end ExcessTendstoZero

theorem AtMost.vol_le (h : X.AtMost Z A B) (a : IsConvex A) (b : IsConvex B) (z : IsConvex Z) (big : X.IsBig U) (pos : 0 < θ) :
    ∀ᶠ N : ℝ in atTop, ∀ q, IsConvex q → X.vol (A ⊔ B + q) ≤ X.vol (B + q) + θ * X.vol (B + q + (U + N • Z)) :=
  (h.late (pure ())).vol_le (fun _ => a) (fun _ => b) z big pos

end FormsAsCovers.Summit.Model
