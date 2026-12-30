import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.FarCycleUnitDivisor
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Main

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Tube Blocks Tests
open Matrix hiding vec diag
noncomputable section
variable {n k : ℕ} {B : Blocks n k} {i : Fin k} {c c' : Chain n} {r s s' b Δ : ℝ} {g : GL (Fin n) ℝ} {π : B.field}

variable (B i) in
structure OverPrime (c : Chain n) (b Δ : ℝ) (π : B.field) : Prop where
  one_lt : 1 < ‖π‖
  left : Periodic B c π
  right : Periodic B.dual c.mirror (toDual π)
  three : c.zp 3 = 0 ↔ c.mirror.zp 3 = 0
  det (g : GL (Fin n) ℝ) : Commute g.1 (B.mat ℝ) → Stays (move c g) → ∃ j : ℤ, |g.1.det| * (‖π‖ ^ j) ^ B.degree i = Δ
  le (g : GL (Fin n) ℝ) : Commute g.1 (B.mat ℝ) → Stays (move c g) → |g.1.det| = Δ → Corner B i (move c g) ∧ Corner B i (move c g).mirror → b ≤ duration (move c g)

variable (B i) in
def OnBand (c : Chain n) (b : ℝ) : Prop := ∃ Δ ∈ Icc (7 / 8) (8 / 7), (∃ π, OverPrime B i c b Δ π) ∨
  HoroballChainCondition c ∧ HoroballChainCondition c.mirror ∧ ∀ g : GL (Fin n) ℝ, Commute g.1 (B.mat ℝ) → Stays (move c g) → |g.1.det| = Δ

variable (B i) in
structure Plain (c : Chain n) : Prop where
  stays : Stays c
  idle : HoroballChainCondition c
  modular : Modular B c
  corner : Corner B i c

theorem Plain.age_eq_zero (p : Plain B i c) {v} : ¬B.Off i v → age c v = 0 := p.idle.age_eq_zero p.stays p.modular p.corner

theorem age_pos_iff (t : Stays c) {v} (z : v ≠ 0) : 0 < age c v ↔ ∃ r, c.Atomic r ∧ int v ∈ ball c r ∧ ¬∀ y, int y ∈ ball c r := by
  have all {r} (R : c.Atomic r) : (∀ y, int y ∈ ball c r) ↔ start c ≤ c.time 1 r :=
    .trans ⟨fun h _ ⟨y, e⟩ => e ▸ (mem_points R).2 (h y), fun h y => (mem_points R).1 (h (ι_mem y))⟩ t.grid_le_iff
  refine ⟨fun p => ?_, fun ⟨r, R, m, o⟩ => by linarith [(int_mem_ball t R z).1 m, not_le.1 ((all R).not.1 o)]⟩
  obtain ⟨r, R, e⟩ := c.exists_time (t.mem_times ((sub_lt_self _ p).trans t.start_lt))
  exact ⟨r, R, (int_mem_ball t R z).2 e.ge, (all R).not.2 (by linarith)⟩

theorem Plain.dual (p : Plain B i (move c g).mirror) (t : Stays (move c g)) : Plain B i (move c.mirror (dual g)) := by
  have m : Moved (move c.mirror (Horoball.dual g)) (move c g).mirror 1 := ⟨(stays_dual t).sharp, fun _ => move_mirror_stab.symm.trans (by simp [move, join_eq])⟩
  exact ⟨stays_dual t, .move fun N z => (mirror_fibreWeight _ z).1 (p.idle N z), m.modular p.modular (.one_left _), fun v z o => (age_pos_iff (stays_dual t) z).2
    (by simpa only [m.atomic, m.ball, Units.val_one, one_mulVec] using (age_pos_iff p.stays z).1 (p.corner v z o))⟩

theorem OverPrime.exists_le (p : OverPrime B i c b Δ π) (comm : Commute g.1 (B.mat ℝ)) (D : Deep B i (move c g) s s') (O : Overlaps (move c g))
    (l : Δ / |g.1.det| ∈ Icc (3 / 4) 2) : ∃ w, ‖w‖ ∈ Icc 2⁻¹ 2 ∧ Stays (move c (g * B.spin i w)) ∧ b ≤ duration (move c (g * B.spin i w)) := by
  have pos := abs_pos.2 g.det_ne_zero
  obtain ⟨ρ, m, e⟩ := intermediate_value_Icc (a := 2⁻¹) (b := 2) (f := fun x : ℝ => x ^ B.degree i) (by norm_num) (by fun_prop)
    (Icc_subset_Icc (by obtain e | e := B.degree_cases i <;> norm_num [e]) (by obtain e | e := B.degree_cases i <;> norm_num [e]) l)
  replace e := (eq_div_iff pos.ne').1 e
  have com {w} (z : w ≠ 0) : Commute (g * B.spin i w).1 (B.mat ℝ) := comm.mul_left (val_spin z ▸ B.commute_twist i w)
  have det {w} (z : w ≠ 0) : |(g * B.spin i w).1.det| = ‖w‖ ^ B.degree i * |g.1.det| := by rw [Units.val_mul, det_mul, abs_mul, det_spin z, mul_comm]
  obtain ⟨w, rfl, t⟩ := D.exists_norm O ((moved (by simpa using D.sharp)).periodic p.left comm)
    ((moved_mirror ((mirror_sharp _).1 D.right.sharp)).periodic p.right (commute_dual comm)) p.one_lt m fun w z t =>
      (p.det _ (com z) (move_move ▸ t)).imp fun j q => (pow_left_inj₀ (by positivity) (by linarith [m.1]) (B.degree_ne_zero i)).1
        (mul_right_cancel₀ pos.ne' (by rw [e, ← q, det z]; ring))
  have z : w ≠ 0 := norm_pos_iff.1 (by linarith [m.1])
  exact ⟨w, m, move_move ▸ t, p.le _ (com z) (move_move ▸ t) ((det z).trans e) (move_move ▸ D.corner m t)⟩

theorem T_sub (η : ℝ) (e v : Fin n → ℝ) : Flat.T c η (e - v) - Flat.T c η e = c.G (slide (Entry.bump (Entry.round _ η) 1 (vec (WithLp.toLp 2 e) 0)) v) := by
  have T (v) : Flat.T c η v = c.G (Entry.gap (Entry.round _ η) 1 (vec (WithLp.toLp 2 v) 0)) := by
    rw [Flat.T, Entry.entry_one]; congr 2; exact point_eq (n := n) (WithLp.toLp 2 v, 0)
  rw [T, T, ← map_sub, Entry.gap_eq, Entry.gap_eq, sub_sub_sub_cancel_left, slide, ← Entry.bump_add, neg_add_eq_sub, ← 𝔸.vec_sub, sub_zero]; rfl

variable (B i) in
def unit (c : Chain n) (η : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) : ℝ := Flat.T c η (B.gen i - T *ᵥ (2⁻¹ : ℝ) • B.gen i) - Flat.T c η (B.gen i)

variable (B i) in
theorem exists_cases {N : Set (Matrix (Fin n) (Fin n) ℝ)} (hN : N ∈ 𝓝 1) : ∃ K, IsCompact K ∧ (∀ T ∈ K, Matrix.det T ≠ 0) ∧ ∃ η > 0, ∀ᶠ R in atTop, ∀ᶠ T in 𝓝 1,
    ∀ {c s r s' b}, Short B i R c T.1 s → Short B i R c T.1 r → s < r → Short B.dual i R c.mirror T.2 s' → OnBand B i c b →
    (∀ g : GL (Fin n) ℝ, g.1 ∈ K → Stays (move c g) → duration (move c g) < b) → (c.zp 3 = 0 ∧ c.mirror.zp 3 = 0) ∧
      ((unit B i c η (combinedFrame B i T) = 0 ∧ ∀ g, Stays (move c g) → Flat.β η (g.1 *ᵥ B.gen i - B.gen i) = 0) ∨
      ∃ g, g.1 ∈ N ∧ Plain B i (move c g) ∧ Plain B.dual i (move c g).mirror ∧ unit B i c η (combinedFrame B i T) = Flat.β η (g.1 *ᵥ B.gen i - B.gen i) * duration (move c g) ∧
        ∀ a, B.blk a ≠ i → g.1 *ᵥ Pi.single a 1 = T.1 *ᵥ Pi.single a 1 ∧ (dual g).1 *ᵥ Pi.single a 1 = T.2 *ᵥ Pi.single a 1) := by
  obtain ⟨Q, hQ, W, hW, prod⟩ := eventually_prod_iff.1 ((tendsto_fst.mul (((B.continuous_twist i).tendsto' 1 1 (map_one _)).comp tendsto_snd) (a := 1)).eventually_mem
    (by rwa [mul_one]))
  obtain ⟨δ, p, hW⟩ := Metric.eventually_nhds_iff.1 hW
  obtain ⟨η, pos, main, half⟩ := ((eventually_unit B i p).and (gt_mem_nhds (inv_pos.2 two_pos))).exists_gt
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  obtain ⟨K, hK, det, compact⟩ := local_compact_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ)) ((continuous_id.matrix_det.abs.tendsto' 1 1 (by simp))
    (Icc_mem_nhds (a := 7 / 8) (b := 8 / 7) (by norm_num) (by norm_num)))
  have ne {w : B.field} (m : ‖w‖ ∈ Icc 2⁻¹ 2) : w ≠ 0 := norm_pos_iff.1 (by linarith [m.1])
  refine ⟨(fun x => x.1 * B.twist i x.2) '' K ×ˢ {w | ‖w‖ ∈ Icc 2⁻¹ 2}, (compact.prod ((isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ m => mem_closedBall_zero_iff.2 m.2)).image (by fun_prop), ?_, η / 4, by positivity, (eventually_horo B i).mono fun R h => ?_⟩
  · rintro _ ⟨⟨T, w⟩, m, rfl⟩
    rw [det_mul]
    exact mul_ne_zero (abs_pos.1 (lt_of_lt_of_le (by norm_num) (det m.1).1)) (val_spin (ne m.2) ▸ GeneralLinearGroup.det_ne_zero _)
  have small : ∀ᶠ T : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, ‖T *ᵥ B.gen i - B.gen i‖ < η / 4 :=
    ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const (by simpa)
  filter_upwards [h, (tendsto_combinedFrame B i).eventually (hQ.and (small.and ((eventually_isNear B).and hK)))] with T h ⟨q, small, near, mem⟩ c s r s' b S U lt S' ⟨Δ, l, band⟩ short
  obtain ⟨g, e, comm, D, col⟩ := h S U lt S'
  rw [← e] at q small near mem ⊢
  have d : |g.1.det| ∈ Icc (7 / 8) (8 / 7) := det mem
  have l : Δ / |g.1.det| ∈ Icc (3 / 4) 2 := ⟨(le_div_iff₀ (by linarith [d.1])).2 (by linarith [l.1, d.2]), (div_le_iff₀ (by linarith [d.1])).2 (by linarith [l.2, d.1])⟩
  have idle (O : Overlaps (move c g)) := band.resolve_left fun ⟨π, p⟩ =>
    let ⟨w, m, t, le⟩ := p.exists_le comm D O l
    le.not_gt (short _ ⟨(g, w), ⟨mem, m⟩, by rw [Units.val_mul, val_spin (ne m)]⟩ t)
  constructor
  · obtain ⟨π, p⟩ | I := band
    · by_cases O : Overlaps (move c g)
      · exact ⟨(idle O).1 3 three_ne_zero, (idle O).2.1 3 three_ne_zero⟩
      · simpa [mirror_fibreWeight, p.three] using D.zp_three_eq_zero_or_mirror O
    · exact ⟨I.1 3 three_ne_zero, I.2.1 3 three_ne_zero⟩
  have com {w} (z : w ≠ 0) : Commute (g * B.spin i w).1 (B.mat ℝ) := comm.mul_left (val_spin z ▸ B.commute_twist i w)
  have bump := Entry.isBump_round (E := Euc (Fin n)) (show 0 < η / 4 by positivity)
  have supp {u} (l : ‖WithLp.toLp 2 (g.1 *ᵥ u - B.gen i)‖ ≤ η / 4) : ‖u - B.gen i‖ < η := by
    have a := near.le (u - B.gen i)
    have b := norm_sub_le (g.1 *ᵥ u - B.gen i) (g.1 *ᵥ B.gen i - B.gen i)
    rw [sub_sub_sub_cancel_right, ← mulVec_sub] at b
    linarith [norm_le_insert (g.1 *ᵥ (u - B.gen i)) (u - B.gen i), (Flat.norm_ofLp_le _).trans l]
  have supp' (x) (z : ((join g 1)⁻¹ • Entry.bump (Entry.round _ (η / 4)) 1 (vec (WithLp.toLp 2 (B.gen i)) 0)) x ≠ 0) : ‖re x - B.gen i‖ < η :=
    supp (by have := (bump.lives 1 _).near (x := (join g 1).1 *ᵥ x) z; rwa [join_apply] at this)
  have zero := (avoids_slide fun x z => (supp' x z).trans half).zero 0 fun _ _ => rfl
  rw [← join_slide, act_zero] at zero
  rw [unit, T_sub, ← G_move (g := g) zero integral_slide, join_slide]
  refine (main D (level_join (Entry.level_bump_dvd (by simp) dvd_rfl)) supp' fun O => ⟨(idle O).1.move, (idle O).2.1.move_mirror, fun w z t => ?_⟩).imp
    (.imp_right fun far h t => ?_) fun ⟨w, close, m, t, y, int, G⟩ => ?_
  · rw [← (idle O).2.2 _ (com z) (move_move ▸ t), Units.val_mul, det_mul, abs_mul, det_spin z, mul_div_cancel_left₀ _ (by linarith [d.1])] at l
    obtain e | e := B.degree_cases i <;> rw [e] at l <;> constructor <;> nlinarith [l.1, l.2, norm_nonneg w]
  · obtain ⟨r, a⟩ := stays_move.1 (show Stays (move (move c g) (g⁻¹ * h)) by rwa [move_move, mul_inv_cancel_left])
    obtain ⟨v, e⟩ := B.exists_int_gen i
    refine bump.support (le_of_not_ge fun l => (far _ r a _ (a.eq.ge (mem_lat.2 ⟨v, rfl⟩))).not_gt (supp ?_))
    rwa [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_left, e]
  obtain ⟨I, I', -⟩ := idle (overlaps_of_stays t)
  have C := D.corner m t
  rw [move_move] at t G C
  refine ⟨_, ?_, ⟨t, I.move, (moved S.sharp).modular S.toModular (com (ne m)), C.1⟩,
    ⟨t.mirror, I'.move_mirror, (moved_mirror S'.sharp).modular S'.toModular (commute_dual (com (ne m))), C.2⟩, G.trans ?_, fun a e => ?_⟩
  · rw [Units.val_mul, val_spin (ne m)]; exact prod q (hW (by rwa [dist_eq_norm]))
  · change _ * Entry.bump _ _ _ ((join g 1).1 *ᵥ _) = _
    rw [mul_comm, join_apply, Entry.bump_of_mem (by simpa), Units.val_mul, val_spin (ne m), ← mulVec_mulVec, (B.on_gen i).twist]; rfl
  have o : B.Off i (Pi.single a (1 : ℝ)) := fun b q => Pi.single_eq_of_ne (by grind) _
  rw [show Horoball.dual (g * B.spin i w) = Horoball.dual g * Horoball.dual (B.spin i w) from Units.ext (transpose_mul ..), dual_spin (ne m), Units.val_mul, Units.val_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, val_spin (ne m), val_spin (by simpa using ne m), o.twist, Off.twist (B := B.dual) o]
  exact col a e

end
end FormsAsCovers.Graph.Horoball
