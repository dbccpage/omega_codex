import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Main
import Gln.GaussianModel.AllRanks.EntryTimes.Divisors

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.𝔸 Grand.Limit Grand.Entry Tube Set Filter Topology Metric WithLp
variable {n : ℕ} {P : Type} [Divisors P] {v : Fin n → ℝ} {S S' O : Set (Fin n → ℝ)} {a b t w : ℝ}

theorem norm_ofLp_le (u : Euc (Fin n)) : ‖u.ofLp‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le u)

section
variable {c : Chain n}

theorem pts_mono : Monotone (pts c) := fun _ _ l _ m => points_mono c l m

theorem mem_pts_iff (z : v ≠ 0) (m : v ∈ pts c a) : v ∈ pts c t ↔ arrive c v ≤ t := mem_points_iff (u := toLp 2 v) (by simpa) m

theorem mem_atoms {x} : x ∈ c.atoms (.int 1) t ↔ x.1.ofLp ∈ pts c t := by
  rw [Chain.atoms, Window.mem_image, Subsingleton.elim (α := Fin n → ZMod 1) x.2 0]
  simp only [Window.inCell_zero (N := .int 1), Nat.cast_one]
  exact ⟨fun ⟨y, a, b⟩ => ⟨_, b, rfl, a⟩, fun ⟨y, a, (b : _ = x.1), d⟩ => ⟨_, d, b ▸ a⟩⟩

theorem Clear.mono (h : Clear c S b) (s : S' ⊆ S) (l : a ≤ b := by exact le_rfl) : Clear c S' a :=
  fun t k => (h t (k.trans_le l)).imp_right fun e v m q => e v m (s q)

def T (c : Chain n) (w : ℝ) (v : Fin n → ℝ) : ℝ := entry c (.int 1) 1 w (toLp 2 v, 0)

theorem not_within (l : w < ‖v‖) : ¬Within (N := .int 1) w (toLp 2 v, 0) 0 :=
  fun h => l.not_ge ((norm_ofLp_le (toLp 2 v)).trans (by simpa using h.2))

theorem le_T (s : c.z = 0) (hw : 0 < w) (l : w < ‖v‖) (h : Clear c (closedBall v w) b) : b ≤ T c w v := by
  refine (le_entry_of_sharp (N := .int 1) s one_ne_zero hw fun t k => ⟨(h t k).1, fun y m q => ?_⟩).trans
    (by rw [c.fibreWeight_eq_zero c.leg_prime.not_dvd_one, add_zero, T])
  have d : y.1.ofLp ∈ closedBall v w := mem_closedBall_iff_norm.2 ((norm_ofLp_le _).trans q.2)
  exact l.not_ge (by simpa [(h t k).2 _ (mem_atoms.1 m) d] using d)

theorem T_le (s : c.z = 0) (hw : 0 < w) (l : w < ‖v‖) (h : Clear c (closedBall 0 w) b) (m : v ∈ pts c b) : T c w v ≤ b :=
  entry_le_of_sharp s hw (fun t k _ y m q => Prod.ext (ofLp_injective 2 ((h t k).2 _ (mem_atoms.1 m) (by simpa using (norm_ofLp_le _).trans q.2)))
    (Subsingleton.elim (α := Fin n → ZMod 1) ..)) (mem_atoms.2 m) (not_within l)

theorem le_stop_iff (A : Atoms c (.of 6 1)) (s : c.z = 0) (hw : 0 < w) : b ≤ A.stop w ↔ Clear c {v | ‖toLp 2 v‖ ≤ w} b := by
  rw [A.le_stop hw, A.misses_of_sharp s, spread_of_sharp s]
  exact ⟨fun ⟨a, _, e⟩ t l => ⟨a l, fun v ⟨x, m, (r : _ = toLp 2 v), f⟩ q => by simpa [r] using e t l (a l) x m f (r ▸ q)⟩,
    fun h => ⟨fun t l => (h t l).1, hw.le, fun t l _ x m f q => ofLp_injective 2 ((h t l).2 _ ⟨x, m, rfl, f⟩ q)⟩⟩

theorem exists_le_stop (A : Atoms c (.of 6 1)) (s : c.z = 0) (hw : 0 < w) : ∃ x ∈ shell n (.of 6 1) w, entry c _ 1 (w / 12) x ≤ A.stop w := by
  obtain ⟨x, m, e⟩ := A.exists_entered dvd_rfl hw
  refine ⟨x, m, entry_le_of_sharp s (by positivity) (fun t l a y k q => ?_) ?_ (not_within_of_shell m (by linarith))⟩
  · obtain ⟨y, rfl, k'⟩ := (A.sharp s t a y).1 k
    by_contra h
    have z : y ≠ 0 := fun e => h (by simp [e])
    linarith [k' z, ((A.le_stop hw).1 le_rfl).2.2 y z ⟨q.1, by linarith [q.2]⟩]
  · cases e with
    | atom _ l => exact c.atoms_mono _ l ((A.sharp s _ (A.time_mem _) _).2 ⟨_, rfl, fun _ => le_rfl⟩)
    | sharp _ h => exact h
    | axis => simp [blur_of_sharp s, Prod.mk_zero_zero]

theorem le_T_of_estimates {C : ℕ} {h R : ℝ} (E : Estimates c C h) (hw : 0 < w) (l : w ≤ 1) (r : 2 ≤ R) (a : 2 * w < ‖v‖) (b : ‖toLp 2 v‖ ≤ R) :
    -((R + 2) ^ C * h) - C * h - c.z * Real.log (1 / w) - C * c.z ≤ T c w v := by
  obtain ⟨A⟩ : Nonempty (Atoms c (.int 1)) := inferInstance
  have pos := E.pos
  have r' : ((Window.int 1).size : ℝ) ≤ R + 2 := by simp; linarith
  have q : -((R + 2) ^ C * h) - C * h ≤ -((R + 2) ^ C * h) := sub_le_self _ (by positivity)
  have q' : -((R + 2) ^ C * h) - C * h ≤ -(C * h) := by linarith only [(by positivity : 0 ≤ (R + 2) ^ C * h)]
  generalize -((R + 2) ^ C * h) - C * h = τ at *
  have m (x : (Window.int 1).Point n) (k : ‖x.1‖ ≤ R) : A.Misses τ (2 * w) x := fun y z d =>
    q.trans (E.le_time A (by linarith) r' z (by linarith [d.2, norm_le_insert' (A.addr y).1 x.1]))
  have := E.le_entry A one_ne_zero hw (fun t (k : t < τ) => c.isLowerSet_times 1 (k.le.trans q) (E.early_times (N := .int 1) (by linarith) r'))
    (m 0 (by simp; linarith)) (m (toLp 2 v, 0) b) (not_within a)
  rw [c.fibreWeight_eq_zero c.leg_prime.not_dvd_one] at this
  rw [T]; linarith only [this, sub_le_cap hw l ((spread_mono c q').trans E.early_spread)]

end

namespace IsUnits
variable {c : P → Chain n} (U : IsUnits c)
include U

theorem exists_size : ∃ k, ∃ C ≥ 0, ∀ φ, SizeLE (fun p => (c p).G φ) (C * φ.gauge k) :=
  let ⟨k, C, h⟩ := U.bound
  ⟨k, |C|, abs_nonneg C, fun φ p => (h φ p).trans (by gcongr; exacts [(majorant_pos p).le, φ.gauge_nonneg k, le_abs_self C])⟩

theorem estimates : ∃ C, ∀ p, Estimates (c p) C (majorant p) :=
  let ⟨k, C, h⟩ := U.bound; (eventually_estimates n k C).exists.imp fun _ e p => e _ _ (majorant_pos p) (h · p)

theorem fam_entry (N w Z) : FlatFam Z fun x p => entry (c p) N 1 w x := by
  obtain ⟨k, C, z, h⟩ := U.exists_size
  have a (x : N.Point n) ε (l : ε > 0) : ∀ᶠ y in 𝓝 x, SizeLE (fun p => entry (c p) N 1 w y - entry (c p) N 1 w x) ε := by
    set φ := bump (round _ w) N.mod (N.point x)
    have : Tendsto (fun u => C * ((φ.level : ℝ) ^ k * ((1 + ‖u - x.1‖) ^ (k + 1) * φ.seminorm (k + 1) * ‖u - x.1‖))) (𝓝 x.1) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [(this.eventually_le_const l).prod_nhds (q := (· = x.2)) (y := x.2) (by simp)] with y ⟨d, e⟩
    refine ((h _).mono ((mul_le_mul_of_nonneg_left (Test.gauge_le (Test.level_sub_dvd (Test.level_translate_dvd dvd_rfl (zero_mem _)) dvd_rfl)
      φ.level_ne_zero (seminorm_translate_sub_le φ _ (y.1 - x.1))) z).trans d)).neg.congr fun p => ?_
    simp [φ, entry_one, Window.point, e, ← bump_add, ← vec_add, gap_eq]
  have b x : (fun p => entry (c p) N 1 w x) ∈ units P := by simpa only [entry_one] using U.unit _
  exact ⟨.of_size (fun x => .of_unit (b x)) a, .of_size (fun x => .of_unit (neg_mem (b x))) fun x ε l =>
    (a x ε l).mono fun _ s => s.neg.congr fun _ => neg_sub' ..⟩

theorem fam_T (w Z) : FlatFam Z fun v p => T (c p) w v := (U.fam_entry ..).comp (k := fun v => (toLp 2 v, 0)) (by fun_prop)

theorem exists_tiny (h : O ∈ 𝓝 0) : ∃ X : P → ℝ, IsConvex (fun p => -X p) ∧ ∃ S ∈ 𝓝 0,
    ∀ p, (c p).z = 0 → Clear (c p) S (X p) ∧ ∀ b, Clear (c p) O b → b ≤ X p := by
  obtain ⟨w, hw, l⟩ := nhds_basis_closedBall.mem_iff.1 h
  obtain ⟨C, E⟩ := U.estimates
  obtain ⟨X, a, e⟩ := (U.fam_entry (.of 6 1) (w / 2 / 12) univ).2.exists_sup (isCompact_shell (w / 2))
    (nonempty_shell (c (Divisors.nonempty P).some) (half_pos hw).le)
  refine ⟨-X, by simpa, {v | ‖toLp 2 v‖ ≤ w / 2}, (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const (half_pos hw), fun p s => ?_⟩
  obtain ⟨A⟩ : Nonempty (Atoms (c p) (.of 6 1)) := inferInstance
  refine ⟨(le_stop_iff A s (half_pos hw)).1 ?_, fun b k => ?_⟩
  · obtain ⟨x, m, q⟩ := exists_le_stop A s (half_pos hw)
    exact (neg_le.1 ((e p trivial).2 ⟨x, m, rfl⟩)).trans q
  · obtain ⟨x, m, q⟩ := (e p trivial).1
    have := (E p).le_entry_shell (A := A) one_ne_zero (δ := w / 2 / 12) (by positivity) (by linarith) m
    rw [cap_eq (by positivity) (by rw [spread_of_sharp s]; positivity), s, (c p).fibreWeight_eq_zero (c p).leg_prime.not_dvd_one,
      mul_div_cancel₀ _ two_ne_zero] at this
    exact ((le_stop_iff A s hw).2 (k.mono fun v m => l (mem_closedBall_zero_iff.2 ((norm_ofLp_le (toLp 2 v)).trans m)))).trans (by simpa [← q])

theorem exists_stop (k : IsCompact S) (o : IsOpen O) (sub : S ⊆ O) (z : 0 ∈ O) : ∃ X : P → ℝ, IsConvex (fun p => -X p) ∧
    ∀ p, (c p).z = 0 → Clear (c p) S (X p) ∧ ∀ b, Clear (c p) O b → b ≤ X p := by
  obtain ⟨X, a, S', m, h⟩ := U.exists_tiny (o.mem_nhds z)
  obtain ⟨r, hr, l⟩ := Metric.mem_nhds_iff.1 m
  obtain ⟨d, hd, l'⟩ := k.exists_cthickening_subset_open o sub
  obtain ⟨w, hw, wr, wd⟩ : ∃ w > 0, w < r ∧ w < d := by simpa using exists_between (lt_min hr hd)
  obtain e | ne := (S \ ball 0 r).eq_empty_or_nonempty
  · exact ⟨X, a, fun p s => (h p s).imp_left (·.mono ((sdiff_eq_bot_iff.1 e).trans l))⟩
  obtain ⟨Y, a', e⟩ := (U.fam_T w univ).2.exists_sup (k.diff isOpen_ball) ne
  have far {v} (q : v ∈ S \ ball 0 r) : w < ‖v‖ := wr.trans_le (by simpa using q.2)
  refine ⟨fun p => min (X p) (-Y p), (a.max a').congr fun p => by rw [neg_inf, neg_neg], fun p s => ⟨fun t q => ?_, fun b q => le_min ((h p s).2 b q) ?_⟩⟩
  · rw [lt_min_iff] at q
    refine ((h p s).1 t q.1).imp_right fun u v m i => u v m (l (by_contra fun j => ?_))
    linarith [T_le s hw (far ⟨i, j⟩) ((h p s).1.mono ((closedBall_subset_ball wr).trans l) q.1.le) m, (e p trivial).2 ⟨v, ⟨i, j⟩, rfl⟩]
  · obtain ⟨v, i, j⟩ := (e p trivial).1
    simpa [← j] using le_T s hw (far i) (q.mono ((closedBall_subset_cthickening i.1 w).trans ((cthickening_mono wd.le S).trans l')))

theorem exists_le_T (hw : 0 < w) (l : w ≤ 1) (R : ℝ) :
    ∃ C : ℝ, ∀ (k : ℕ) v p, 2 * w < ‖v‖ → ‖toLp 2 v‖ ≤ R → -T (c p) (w / 2 ^ k) v ≤ C * (k + 1) * majorant p := by
  obtain ⟨C, E⟩ := U.estimates
  refine ⟨(max R 2 + 2) ^ C + C * C + C + C * (w⁻¹ + 1), fun k v p a b => ?_⟩
  have pos := majorant_pos p
  have u : w / 2 ^ k ≤ w := div_le_self hw.le (one_le_pow₀ one_le_two)
  have g : Real.log (1 / (w / 2 ^ k)) ≤ k + w⁻¹ := by
    rw [one_div_div, div_eq_mul_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    nlinarith only [Real.log_le_sub_one_of_pos two_pos, Real.log_le_self (inv_pos.2 hw).le, k.cast_nonneg (α := ℝ)]
  have z := (mul_le_mul_of_nonneg_left g (c p).z_nonneg).trans (mul_le_mul_of_nonneg_right (E p).z_le (by positivity))
  have y : 0 ≤ (k * ((max R 2 + 2) ^ C + C * C + C + C * w⁻¹) + C) * majorant p := by positivity
  linarith only [le_T_of_estimates (E p) (by positivity) (u.trans l) (le_max_right R 2) (by linarith) (le_max_of_le_left b), y, z,
    mul_le_mul_of_nonneg_left (E p).z_le C.cast_nonneg]

end IsUnits
end FormsAsCovers.Tests.Flat
