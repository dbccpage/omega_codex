import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.PolynomialInterpolation
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Polynomial Leaf
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (V : Place 𝓕 K) {m : ℕ} {t : ℚ}

theorem isAdic : IsAdic V.polys.toActs V.p V.abs V.polys.sites := ⟨V.ultra, V.abs_p, V.polys.on, V.integral⟩

theorem X_pow_rem (n k : ℕ) : (X ^ n : Qbar[X]) %ₘ X ^ k = if n < k then X ^ n else 0 := by
  ext j; rw [coeff_modByMonic_X_pow]; by_cases n < k <;> simp [*] <;> omega

theorem abs_coeff_le {π : Qbar} {t s : ℝ} {n : ℕ} (h : V.abs π = V.p ^ (-t)) (l : s ≤ t * n) (k) : V.abs (((X ^ n : Qbar[X]).comp (C π * X + C 0)).coeff k) ≤ V.p ^ (-s) := by
  have : (1 : ℝ) ≤ V.p := mod_cast V.prime.one_le
  rw [C_0, add_zero, X_pow_comp, mul_pow, ← C_pow, coeff_C_mul_X_pow]; split
  · rw [map_pow, h, ← Real.rpow_mul_natCast (by simp)]; gcongr; linarith
  · rw [map_zero]; positivity

theorem le_polyLat_iff (pos : 0 ≤ t) {L : K.Mod (Fin m)} :
    L ≤ V.polyLat m t ↔ ∀ s ∈ Set.Icc (0 : ℚ) 1, L ≤ ball (-t * (m * s)) ⊔ sub (V.polys.cut (Fin m) (m * s)).ker := by
  obtain ⟨π, abs⟩ := V.exists_abs_eq t
  rify at pos
  have op (π : Qbar) : IsOper (τ := τ) Adm fun _ p => p.comp (C π * X + C 0) := .affine (by simp) (by simp)
  rw [V.polyLat_eq abs]
  refine ⟨fun h s mem => h.trans ?_, fun h => act_le_iff.1 ?_⟩
  · have s0 : (0 : ℝ) ≤ s := mod_cast mem.1
    have a := (isAdic V).image_le (κ := Fin m) (t := -t * (m * s)) ((IsOper.cut ((Width.N τ).len (m * s))).comp (op π⁻¹)) <| .of_forall fun i n k => by
      rw [coeff_modByMonic_X_pow]
      obtain lt | le := lt_or_ge n ((Width.N τ).len (m * s) i)
      · split; swap; simp; positivity
        have : (n : ℝ) ≤ m * s * τ.N i := (Nat.le_floor_iff (by positivity)).1 lt.le
        exact abs_coeff_le V (t := -t) (by simp [abs, Place.radius, Real.rpow_neg]) (by nlinarith) k
      · rw [C_0, add_zero, X_pow_comp, mul_pow, ← C_pow, coeff_C_mul_X_pow, ← ite_and, ite_eq_right (by omega), map_zero]; positivity
    have eq : (V.polys.cut (Fin m) (m * s)).comp ((V.polys.oper (Fin m) (Fin m) fun i p => p.comp (C π⁻¹ * X + C 0) %ₘ X ^ (Width.N τ).len (m * s) i).comp
        (V.polys.affine (Fin m) π 0)) = V.polys.cut (Fin m) (m * s) := DFunLike.ext _ _ fun x => by
      rw [Lin.Map.comp_apply, Lin.Map.comp_apply, Acts.affine, V.polys.oper_oper ((IsOper.cut _).comp (op _)) (op _) fun _ p => by
        simp +contextual [degree_le_iff_coeff_zero, coeff_eq_zero_of_degree_lt]]
      simp [comp_assoc, ← mul_assoc, ← C_mul, -map_mul, Tube.ne_zero_of_abs V abs]
      rw [← Acts.rem, ← V.polys.cut_eq, V.polys.cut_cut, min_self]
    rw [Hom.map_preimage, Lax.map_bot, ← Lin.Map.preimage_image, ← Lin.Map.image_le_iff]; conv_lhs => rw [← eq]
    simp only [Hom.onMap_comp, Lin.Map.image_comp, Lin.Map.image_preimage]; grw [inf_le_right, a]
  have step (n : ℕ) (n0 : 0 < n) : (V.polys.affine (Fin m) π 0).act L ≤ ball (-(2 * t * m / n)) := by
    suffices ∀ k ≤ n, ((V.polys.affine (Fin m) π 0).comp (V.polys.cut (Fin m) (m * (k / n)))).act L ≤ ball (-(2 * t * m / n)) by
      convert this n le_rfl; exact DFunLike.ext _ _ fun x => by rw [Lin.Map.comp_apply, V.polys.mem_polys.1 (by rw [V.polys.polys_eq_top (by simp [n0.ne'])]; trivial)]
    intro k le
    induction k with
    | zero => simp [V.polys.cut_eq, Acts.rem]
    | succ k ih =>
      set s : ℝ := m * (k / n); set s' : ℝ := m * ((k + 1 : ℕ) / n)
      have ss : s ≤ s' := by unfold s s'; gcongr; simp
      have eq (s : ℝ) : (V.polys.affine (Fin m) π 0).comp (V.polys.cut (Fin m) s) = V.polys.oper _ _ fun i p => (p %ₘ X ^ (Width.N τ).len s i).comp (C π * X + C 0) :=
        DFunLike.ext _ _ fun x => by rw [Lin.Map.comp_apply, V.polys.cut_eq, Acts.affine, V.polys.oper_rem_X_pow (op π)]
      have op' (s) := (op π).comp (.cut ((Width.N τ).len s))
      have a := (isAdic V).image_le (κ := Fin m) (t := t * (s - m / n)) ((op' s').sub (op' s)) <| by
        obtain rfl | m0 := m.eq_zero_or_pos; simp [s, s']
        filter_upwards [((Width.N τ).ratio_len (show 0 ≤ s by positivity)).eventually_const_le (sub_lt_self s (show (0 : ℝ) < m / n by positivity))] with i l j k
        rw [Width.N_val, le_div_iff₀ (Nat.cast_pos.2 (τ.N_pos i))] at l
        have := (Width.N τ).len_mono ss i
        simp only [X_pow_rem]; split_ifs with a b; simp; positivity; swap; omega; swap; simp; positivity
        rw [zero_comp, sub_zero]; exact abs_coeff_le V abs (by grw [mul_assoc, l, not_lt.1 b]) k
      rw [V.polys.oper_sub (op' _) (op' _), ← eq, ← eq, ← Lin.Map.act] at a
      rw [← sub_add_cancel (Lin.Map.comp _ _) ((V.polys.affine (Fin m) π 0).comp (V.polys.cut (Fin m) s)), Lin.Map.act, Hom.onMap_add]
      refine (Lin.Map.image_add_le ..).trans (sup_le ?_ (ih (by omega)))
      have h : L ≤ ball (-t * s') ⊔ sub (V.polys.cut (Fin m) s').ker := by
        simpa [s'] using h ((k + 1 : ℕ) / n) ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 le) (by simp)⟩
      grw [← Lin.Map.act, h, act_sup, act_ball, a, twist_ball, act_sub, Lin.Map.image_le_iff (Y := ⊥) |>.2 fun x mem => ?_]
      · exact sup_le (ball_le_ball (le_of_eq (by simp only [s, s']; push_cast; ring))) (by simp)
      have z : V.polys.cut (Fin m) s' x = 0 := by simpa using mem
      have := V.polys.cut_cut s s' x
      rw [min_eq_left ss, z] at this; simp [z, ← this]
  refine (len_eq_zero ((step 1 one_pos).trans_within (by simp))).1 ((len_nonneg ..).antisymm' (ge_of_tendsto
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * t * m : ℝ)).mul_const (Nat.card (Fin m) : ℝ) :
      Tendsto (fun n : ℕ => (2 * t * m / n * Nat.card (Fin m) : ℝ)) atTop (𝓝 0))
    ((eventually_gt_atTop 0).mono fun n n0 => len_le_mul_card (by positivity) (by grw [step n n0]; simp))))

end RankTwoForms.Integers.Jensen.Far
