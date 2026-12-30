import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.Limit
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Morphism

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Lowering

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {Q : Form K} {E : Bundle Λ} {d b : ℝ} {S : (Pt K → ℝ) → E.Sub} {D : Pt K → ℝ} {x : Pt K}

theorem size_le_pairing (h : IsCurve V Q d S) (hD : IsTestDivisor D) (adm : Admissible d D) (hx : D x = 0) {δ : Λ}
    (δ0 : 0 ≤ δ) {r : ℝ} (r0 : 0 < r) (red : ∀ ψ, IsDivisor ψ → Admissible d ψ →
      (∀ y, 0 < ψ y → dist y x < r ∧ ψ y < r) → (S D).red δ ≤ (S ψ).red δ) : size δ ≤ Q D x := by
  by_contra! lt
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) 5
  have cont : Continuous fun y : Pt K => (d * y.freq, Q D y) := by have := Q.continuous hD.1; fun_prop
  obtain ⟨ρ, ρ0, near⟩ := Metric.continuous_iff.1 cont x ε pos
  obtain ⟨χ, hχ, le, one, supp⟩ := exists_plateau_ball x (lt_min r0 ρ0)
  obtain ⟨C, hC⟩ := hχ.hasCompactSupport.isCompact.exists_bound_of_continuousOn (Q.continuous hχ.1).continuousOn
  obtain ⟨η, η0, room⟩ := adm.exists_room
  obtain ⟨e, -, admχ⟩ := hχ.isBump.exists_admissible
  have small : ∀ a {b : ℝ}, 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, t * a < b := fun a b pos =>
    (((continuous_mul_const a).tendsto' 0 0 (zero_mul a)).eventually_lt_const pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, t0 : 0 < t, tr, tC, te⟩ := (eventually_mem_nhdsWithin.and ((small 1 r0).and ((small C pos).and (small e η0)))).exists
  have hψ := hχ.smul t0.le
  have adm' : Admissible d (D + t • χ) := (room.add (admχ.smul t0)).mono_degree (by linarith)
  have ne : ∀ y, 0 < (t • χ) y → χ y ≠ 0 := fun y hy => right_ne_zero_of_mul hy.ne'
  have bounds : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 < (t • χ) y →
      (|d * y.freq - d * x.freq| < ε ∧ |Q D y - Q D x| < ε) ∧ |s * Q (t • χ) y| < ε := fun s hs y hy => by
    refine ⟨max_lt_iff.1 (near y (lt_min_iff.1 (supp y (ne y hy))).2), lt_of_le_of_lt ?_ tC⟩
    rw [Q.map_smul hχ.1, abs_mul, abs_mul, abs_of_pos t0, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (by positivity) hs.2).trans
      (mul_le_mul_of_nonneg_left (hC y (subset_tsupport _ (ne y hy))) t0.le)
  simp only [abs_lt] at bounds
  have zero : ∀ y, Q 0 y = 0 := fun y => by simpa using Q.map_smul hD.1 0 y
  have lower := slopesGE_of_isCurve (a := d * x.freq - Q D x - 3 * ε) h hD hψ adm' fun s hs y hy => by
    unfold fibreSlope; linarith [bounds s hs y hy]
  have upper := h.slopesLE (a := d * x.freq + 2 * ε) .zero hψ (by simpa using adm'.of_add_right hD.2) fun s hs y hy => by
    linarith [bounds s hs y hy, zero y]
  rw [zero_add, h.map_zero] at upper
  have inside := (Morphism.of_red_le δ0 (red _ hψ.isDivisor (adm'.of_add_right hD.2) fun y hy =>
    ⟨(lt_min_iff.1 (supp y (ne y hy))).1, (mul_le_mul_of_nonneg_left (le y) t0.le).trans_lt tr⟩)).le_of_lt lower upper
    (h.add_le_right hD.isDivisor hψ.isDivisor) le_top (by linarith)
  have sup := hD.isBump.sup hψ.isBump
  have dim := h.val_of_admissible sup.isDivisor (adm'.mono (sup_le (le_add_of_nonneg_right hψ.2) (le_add_of_nonneg_left hD.2)))
  rw [h.map_sup hD.isDivisor hψ.isDivisor, inf_of_le_left inside, h.val_of_admissible hD.isDivisor adm] at dim
  have := (sup.sub hD.isBump le_sup_left).deg_pos (x := x) (by simp [hx, one x (by simp), t0])
  rw [sup.isDivisor.deg_sub hD.isDivisor] at this
  linarith

def reach (D : Pt K → ℝ) (φ x : Pt K) (a : ℝ) : ℝ := min x.freq (φ * x).freq * (D (φ * x) - a)

variable (law) in
def primeTerm (D : Pt K → ℝ) (x : Pt K) (p : ℕ) (j : ℤ) : ℝ := ∫ g, reach D (Pt.frob p g ^ j) x 0 ∂law.weighted p

theorem integrable_reach (hD : Continuous D) (p : ℕ) (j : ℤ) :
    Integrable (fun g => reach D (Pt.frob p g ^ j) x 0) (law.weighted p) :=
  law.integrable_weighted p (by unfold reach; fun_prop)

theorem primeTerm_eq (p : ℕ) (j : ℤ) : primeTerm law D x p j =
    log p * (x.freq * min 1 ((p : ℝ) ^ j)) * ∫ g, D (Pt.frob p g ^ j * x) ∂law.measure p := by
  rw [primeTerm, law.integral_weighted]
  obtain rfl | pos := p.eq_zero_or_pos
  · simp
  have : ∀ g : K, (Pt.frob p g ^ j).freq = (p : ℝ) ^ j := fun g => by
    rw [Pt.freq, Pt.zpow_u, Pt.frob_u, ← log_zpow, exp_log (by positivity)]
  simp only [reach, Pt.frequency_mul, this, integral_const_mul, sub_zero, mul_min_of_nonneg _ _ x.frequency_pos₂.le]
  ring_nf

theorem sum_primeTerm_le_of_single (h : IsCurve V Q d S) (hD : IsTestDivisor D) (adm : Admissible d D) (hx : D x = 0)
    {j : ℕ → ℤ} (hj : ∀ p, j p ≠ 0) (s : Finset ℕ) : ∑ p ∈ s, primeTerm law D x p (j p) ≤ Q D x := by
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt pos (∑ p ∈ s, (law.weighted p).real univ)
  have cont := hD.continuous
  let f := fun p (g : K) => reach D (Pt.frob p g ^ j p) x 0 - ε
  have int : ∀ p, Integrable (f p) (law.weighted p) := fun p => (integrable_reach cont p _).sub (integrable_const ε)
  have apart := V.apart_chart (s := s) (fun p _ => (int p).pos_part) fun _ _ _ => le_max_right ..
  have near : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), ∀ p ∈ s, ∀ g ∈ univ, f p g < reach D (Pt.frob p g ^ j p) z.1 z.2 :=
    s.eventually_all.2 fun p _ => isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
      ContinuousAt.eventually_lt (by unfold f reach; fun_prop) (by unfold reach; fun_prop) (sub_lt_self _ pos)
  obtain ⟨r, r0, near⟩ := Metric.eventually_nhds_iff.1 near
  have := size_le_pairing h hD adm hx (Finset.sum_nonneg apart.nonneg) r0 fun ψ hψ adm small =>
    Bundle.Sub.red_le_depth_sum apart fun p hp => by
      simpa only [zero_add] using h.red_le_chart .zero hD.isDivisor hψ (by simpa) (hj p) (int p).pos_part fun _ g hg y hy => by
        rw [max_eq_left (le_of_lt (by simpa using hg)), ← le_sub_iff_add_le', div_le_iff₀' (by positivity)]
        exact (near (y := (y, ψ y)) (by simpa [Prod.dist_eq, abs_of_pos hy] using small y hy) p hp g trivial).le
  refine le_trans ?_ (add_le_add this lt.le)
  rw [size_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  gcongr with p
  have := integral_mono (int p) (int p).pos_part fun _ => le_max_left ..
  rwa [integral_sub (integrable_reach cont p _) (integrable_const ε), integral_const, sub_le_iff_le_add,
    ← (V.chart p).size_eq (int p).pos_part] at this

theorem sum_primeTerm_le (h : IsCurve V Q d S) (hD : IsTestDivisor D) (adm : Admissible d D) (hx : D x = 0)
    (s : Finset (ℕ × ℤ)) : ∑ i ∈ s, primeTerm law D x i.1 i.2 ≤ Q D x := by
  obtain ⟨n, F, y, rfl, hF⟩ := hD.isBump.exists_partition (half_pos (log_pos one_lt_two))
  refine (Finset.sum_induction F (fun D => IsTest D ∧ ∑ i ∈ s, primeTerm law D x i.1 i.2 ≤ Q D x)
    (fun A B hA hB => ⟨hA.1.add hB.1, ?_⟩) ⟨.zero, by simpa [primeTerm_eq] using (Q.map_smul hD.1 0 x).ge⟩ fun k hk => ?_).2
  · rw [Q.map_add hA.1 hB.1]
    refine le_of_eq_of_le ?_ (add_le_add hA.2 hB.2)
    simp only [← Finset.sum_add_distrib, primeTerm, ← integral_add (integrable_reach hA.1.continuous _ _)
      (integrable_reach hB.1.continuous _ _)]
    simp [reach, mul_add]
  obtain ⟨bump, test, -, supp⟩ := hF k
  have le : F k ≤ ∑ i, F i := Finset.single_le_sum (fun i _ => (hF i).1.1) hk
  have zero : F k x = 0 := ((le x).trans hx.le).antisymm (bump.1 x)
  have near : ∀ p j, primeTerm law (F k) x p j ≠ 0 → p.Prime ∧ j ≠ 0 ∧ |j * log p + x.u - (y k).u| < log 2 / 2 := by
    intro p j ne
    rw [primeTerm_eq] at ne
    obtain ⟨g, hg⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul ne)
    exact ⟨by_contra fun h => by simp [law.measure_eq_zero fun a => h a.1] at ne, fun e => by simp [e, zero] at hg,
      by simpa using (Pt.abs_u_sub_le _ _).trans_lt (supp _ hg)⟩
  have single : ∀ p, ∃ j ≠ 0, ∀ i, primeTerm law (F k) x p i ≠ 0 → i = j := fun p => by
    by_cases! e : ∀ j, primeTerm law (F k) x p j = 0
    · exact ⟨1, one_ne_zero, by simp [e]⟩
    obtain ⟨j, hj⟩ := e
    obtain ⟨prime, ne, a⟩ := near p j hj
    refine ⟨j, ne, fun i hi => ?_⟩
    have b := abs_lt.1 (near p i hi).2.2
    have a := abs_lt.1 a
    have : log 2 ≤ log p := log_le_log two_pos (mod_cast prime.two_le)
    have : (i : ℝ) < j + 1 ∧ (j : ℝ) < i + 1 := by
      constructor <;> exact lt_of_mul_lt_mul_right (a := log p) (by linarith) (log_natCast_nonneg p)
    norm_cast at this; omega
  choose j hj eq using single
  refine ⟨test hD.1, le_trans ?_ (sum_primeTerm_le_of_single h ⟨test hD.1, bump.1⟩ (adm.mono le) zero hj (s.image (·.1)))⟩
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_injOn Prod.fst (fun a ha b hb e => Prod.ext e ?_) (Finset.image_subset_image (s.filter_subset _))
    (fun i hi => by rw [← eq _ _ (Finset.mem_filter.1 hi).2]) fun p _ _ =>
      integral_nonneg fun g => mul_nonneg (by positivity) (sub_nonneg.2 (bump.1 _))
  rw [eq _ _ (Finset.mem_filter.1 ha).2, eq _ _ (Finset.mem_filter.1 hb).2, e]

end FontaineMazurTheory.Cover.Lowering
