import Gln.Motives.AbelianVarieties.Shtukas.State.FlagSequences
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Entropy
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AdicSize
open scoped FiniteCoverTheory.Flags

namespace ShtukaTheory.State
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Adic Chart

variable {I : Index} {S : I → System} {φ : Fibre I S} {R : Type} [CommRing R] [Adic R]

theorem dist_shear_β (T : System) (ex : T.Exact) {n n' t t' k : ℕ} (ht' : t' ≤ n') {m : ℤ} {f : Res R R n →+ Res R R n'}
    (hf : ∀ x, (Res.val (f x) : ℤ) ≡ m * Res.val x [ZMOD (L R : ℤ) ^ n']) (hk : |m| * (L R : ℤ) ^ t ≤ k * (L R : ℤ) ^ t') :
    dist (T.move (shear f) (T.oplus (T.β R n t) (T.β R n' t'))) (T.oplus (T.β R n t) (T.β R n' t')) ≤
      10000 * √(2 * Real.log (2 * k + 3 : ℕ)) := by
  let g (x : Res R R n × Res R R n') := (Res.val x.1 / L R ^ t, Res.val x.2 / L R ^ t')
  have e : (high R n t).prod (high R n' t') = Setoid.ker g := Setoid.ext fun x y => (Prod.ext_iff (x := g x) (y := g y)).symm
  have r : IsEquipartitionReading₂ (Setoid.ker g) := e ▸ (isReading_high_part R n t).prod (isReading_high_part R n' t')
  rw [T.beta_eq_read_add_whole R n t, T.beta_eq_read_add_whole R n' t', ← T.oplus_add_oplus₃ _ _ _ _ ex, T.oplus_whole, T.oplus_read (isReading_high_part R n t) (isReading_high_part R n' t'),
    e, T.move_add₃, T.move_whole, T.move_read _ r]
  refine (dist_coneAdd_le₂ ..).trans ?_
  rw [dist_self, add_zero]
  refine T.dist_read_le_sqrt_log_of_entropy_eq₂ (f := g ∘ (shear f).symm) (r.comap (shear f).symm) r (ent_comap (Setoid.ker g) (shear f).symm) fun x => ?_
  have L0 : (0 : ℤ) < L R := by have := Adic.one_lt (R := R); omega
  have P := pow_pos L0 t'
  let v (x : Res R R n × Res R R n') : ℤ := Res.val x.2 - m * Res.val x.1
  have val (y : Res R R n × Res R R n') : (Res.val (y.2 - f y.1) : ℤ) = v y % (L R : ℤ) ^ n' := by
    have a : (Res.val y.2 : ℤ) ≡ Res.val (y.2 - f y.1) + Res.val (f y.1) [ZMOD (L R : ℤ) ^ n'] := by
      conv_lhs => rw [← sub_add_cancel y.2 (f y.1), Res.val_add]
      push_cast; exact Int.mod_modEq ..
    refine Eq.trans ?_ (a.sub (hf y.1).symm).symm
    rw [add_sub_cancel_right, Int.emod_eq_of_lt (by positivity) (mod_cast Res.val_lt _)]
  have near {a b s : ℕ} (h : a / L R ^ s = b / L R ^ s) : |(a : ℤ) - b| ≤ (L R : ℤ) ^ s := by
    have p : 0 < L R ^ s := Nat.pow_pos (by omega)
    have x := Nat.div_add_mod a (L R ^ s)
    have y := Nat.div_add_mod b (L R ^ s)
    have := Nat.mod_lt a p
    have := Nat.mod_lt b p
    rw [h] at x
    generalize a % L R ^ s = a' at *
    generalize b % L R ^ s = b' at *
    generalize L R ^ s * (b / L R ^ s) = q at *
    rw [← Nat.cast_pow, abs_le]; omega
  refine le_trans (Set.ncard_le_ncard (t := (Finset.Icc (v x / (L R : ℤ) ^ t' + -(k + 1)) (v x / (L R : ℤ) ^ t' + (k + 1))).image
    fun a => ((g x).1, (a % (L R : ℤ) ^ (n' - t')).toNat)) ?_ (Finset.finite_toSet _)) ?_
  · rintro _ ⟨y, h, rfl⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have d : |v y - v x| ≤ (k + 1) * (L R : ℤ) ^ t' := by
      rw [show v y - v x = (Res.val y.2 - Res.val x.2) - m * (Res.val y.1 - Res.val x.1) by simp only [v]; ring]
      refine (abs_sub ..).trans ?_
      rw [abs_mul]
      linarith [near h₂, mul_le_mul_of_nonneg_left (near h₁) (abs_nonneg m)]
    rw [abs_le] at d
    refine Finset.mem_image.2 ⟨v y / (L R : ℤ) ^ t', Finset.mem_Icc.2 ?_, Prod.ext h₁.symm ?_⟩
    · simp only [← Int.add_mul_ediv_right _ _ P.ne']
      constructor <;> apply Int.ediv_le_ediv P <;> linarith
    · have : ((Res.val (y.2 - f y.1) / L R ^ t' : ℕ) : ℤ) = v y / (L R : ℤ) ^ t' % (L R : ℤ) ^ (n' - t') := by
        push_cast
        rw [val, ← pow_mul_pow_sub _ ht', Int.emod_def, Int.emod_def, mul_assoc, sub_eq_add_neg, ← mul_neg,
          Int.add_mul_ediv_left _ _ P.ne', Int.ediv_ediv_of_nonneg P.le, sub_eq_add_neg]
      rw [← this]; rfl
  · rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)

theorem mor_β {n n' t t' : I → ℕ} (ht' : t' ≤ n') {m : I → ℤ} {f : ∀ i, Res R R (n i) →+ Res R R (n' i)}
    (hf : ∀ i x, (Res.val (f i x) : ℤ) ≡ m i * Res.val x [ZMOD (L R : ℤ) ^ n' i])
    (h : I.Negligible fun i => m i * ((L R : ℝ) ^ t i / (L R : ℝ) ^ t' i)) :
    φ.Mor (fun i => (S i).β R (n i) (t i)) (fun i => (S i).β R (n' i) (t' i)) f := Fibre.Same.of_dist fun ε hε => by
  have L0 : (0 : ℝ) < L R := Nat.cast_pos.2 (zero_lt_one.trans Adic.one_lt)
  have p : 0 < (ε / 20000) ^ 2 := by positivity
  filter_upwards [h _ p, (Real.tendsto_exp_atTop.comp (I.tendsto.const_mul_atTop p)).eventually_ge_atTop 5] with i h big
  simp only [Function.comp] at big
  refine (dist_shear_β (S i) (φ.base i) (k := ⌈Real.exp ((ε / 20000) ^ 2 * I.U i)⌉₊) (ht' i) (hf i) ?_).trans ?_
  · rw [abs_mul, abs_of_pos (a := _ / _) (by positivity), ← mul_div_assoc] at h
    exact_mod_cast (div_le_iff₀ (by positivity)).1 (h.trans (Nat.le_ceil _))
  have c := Nat.ceil_lt_add_one (Real.exp_pos ((ε / 20000) ^ 2 * I.U i)).le
  have : Real.log (2 * ⌈Real.exp ((ε / 20000) ^ 2 * I.U i)⌉₊ + 3 : ℕ) ≤ (ε / 20000) ^ 2 * I.U i + (ε / 20000) ^ 2 * I.U i := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]; push_cast; nlinarith
  rw [← le_div_iff₀' (by norm_num), Real.sqrt_le_left (by positivity), div_pow _ 10000, mul_pow, I.sq_sqrt]
  linarith

theorem negligible_ratio {t t' : I → ℕ} (le : t ≤ t') :
    I.Negligible fun i => ((1 : ℤ) : ℝ) * ((L R : ℝ) ^ t i / (L R : ℝ) ^ t' i) := fun b hb => .of_forall fun i => by
  have L1 : (1 : ℝ) ≤ L R := mod_cast Adic.one_lt.le
  simp only [Int.cast_one, one_mul]
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one_of_le₀ (pow_le_pow_right₀ L1 (le i)) (by positivity)).trans (Real.one_le_exp (mul_pos hb (I.U_pos i)).le)

theorem box_β {n t : I → ℕ} (hn : I.Modulus n) (le : t ≤ n) :
    φ.Box (fun i => (S i).β R (n i) (t i)) fun i => (Res.down R R (n i) (t i)).ker := by
  have m {t t' : I → ℕ} (a : t ≤ t') (b : t' ≤ n) := mor_β (φ := φ) (R := R) (n := n) (f := fun _ => .id _) (m := fun _ => 1) b
    (by simp) (negligible_ratio a)
  have s := hn.sample_res R R
  obtain ⟨C, hC⟩ := hn.mono le
  have T : I.Tame fun i => (S i).β R (n i) (t i) := Average.tame_chart (B := C * Real.log (L R))
    (.of_forall fun i => isChart_digits R (n i) (t i)) (hC.mono fun i h => ((S i).size_β_sq R (le i)).trans_le (by
      rw [mul_right_comm]; gcongr))
  refine ⟨⟨fun _ => inferInstance, s, T, by simp, m le_rfl le, by simpa using m (t := fun _ => 0) (fun _ => Nat.zero_le _) le,
    ⟨1, one_pos, by simpa using m le le_rfl⟩, ?_⟩, (opp_iff s T.normed).1 ?_⟩
  · refine tendsto_nhds_unique ((φ.tendsto_curry T.normed (tame_whole s _).normed).add (φ.tendsto_curry T.normed (tame_whole s _).normed))
      (tendsto_const_nhds.congr fun j => ?_)
    simp [System.pair_β_whole R _ (le _), neg_div]
  · refine (pt_sum (.of_red fun c i => ?_) T.normed (tame_quot s _).normed).symm.trans pt_zero
    simp [System.beta_add_quot R _ (le _)]

theorem isLattice_β {I : Index} {S : I → System} {φ : Fibre I S} (R : Type) [CommRing R] [Adic R] :
    φ.IsLattice fun i => (S i).β R where
  box _ _ := box_β
  smul m a h n t t' _ _ le k := by
    refine mor_β le (m := m) (fun i x => ?_) (by simpa using h.mul k)
    rw [show Res.map (n i) (m i • LinearMap.id) x = m i • x by obtain ⟨x⟩ := x; rfl, Res.val_zsmul]
    exact Int.mod_modEq ..
  down n n' t _ a b := mor_β b (m := fun _ => 1) (fun i x => by simp [Res.val_down (a i), Int.mod_modEq]) (negligible_ratio le_rfl)

end ShtukaTheory.State
