import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.MinimumPrinciple
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.FieldBlocks
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Chamber
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PrimeDetectingProfile

namespace FormsAsCovers.Graph
open Grand NumberField Tube Real Filter Topology Tests Horoball

variable {n : ℕ}

theorem Horoball.HoroballChainCondition.plain {k : ℕ} {B : Blocks n k} {i} {c : Chain n} (I : HoroballChainCondition c) (t : Stays c) (A : Modular B c) (h : ∀ j ≠ i, ∃ y, B.LiesOnLine j y ∧ 0 < age c y) : Plain B i c := by
  have : ∀ᶠ t in 𝓝 (start c), ∀ a, B.blk a ≠ i → ι (Pi.single a 1) ∈ points c t := by
    simp only [eventually_all]
    intro a e
    obtain ⟨y, o, p⟩ := h _ e
    exact (le_mem_nhds (sub_lt_self _ (p.trans_le (I.age_le t A (by rintro rfl; simp at p) (by simp) o (on_single a))))).mono fun _ => (t.mem_points (by simp)).2
  obtain ⟨x, l, all⟩ := this.exists_lt
  obtain ⟨r, R, rfl⟩ := c.exists_time (t.mem_times (l.trans t.start_lt))
  have H : Half B i c r := ⟨A, R, fun {a} e => Horoball.int_single a ▸ (mem_points R).1 (all a e)⟩
  exact ⟨t, I, A, fun v z o => by linarith [(int_mem_ball t R z).1 (H.int_mem o)]⟩

variable [HasField n]

theorem Horoball.primeOrder_eq_neg_mul_log {c : Chain n} (f : c.IsFixed) (s : c.z = 0) {N : ℕ} (z : N ≠ 0) : c.zp N = -(c.zFin c.prime * log (FinitePlace.mk c.prime (N : Fld n))) := by
  rw [← anomaly_eq s z, ← c.fieldAnomaly_rat (a := .mk0 N (by simpa)) (by simp), f.fieldAnomaly_of_sharp s]; rfl

variable [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P]

namespace Horoball
variable {p : Pair n} {σ : ℝ}

theorem legs_cases (z : graph p.det σ ≠ 0) : (∃ v, 0 < p.chain.zFin v ∧ 0 < p.chain.fieldMirror.zFin v ∧ ∃ a b, IsProgression (graph p.det) (step v) a b) ∨
    HoroballChainCondition p.chain ∧ HoroballChainCondition p.chain.mirror ∧ ∀ s, graph p.det s ≠ 0 → s = σ := by
  have f := p.isFinite_det.1 (isFinite_of_graph p.det_fixed z)
  refine (graph_cases p.det_fixed z).imp (fun ⟨v, a, b⟩ => ⟨v, a.trans_eq (Pair.zFin_det (n := n) v p), b.trans_eq (Pair.zFin_det' (n := n) v p), _, _, isProgression p.det_fixed a b⟩)
    fun ⟨a, b⟩ => ⟨fun N z => ?_, fun N z => ?_, fun s => not_imp_comm.1 (b s)⟩
  · rw [primeOrder_eq_neg_mul_log p.fixed f.1 z, (p.zFin_det _).symm.trans (a _).1]; simp
  · rw [← Chain.fmirror_zp_eq_mirror_zp, primeOrder_eq_neg_mul_log p.fixed.isFixed_fieldMirror (by simpa using f.2) z, (p.zFin_det' _).symm.trans (a _).2]; simp

noncomputable def narrow (σ : ℝ) : ContDiffBump σ := ⟨32⁻¹, 16⁻¹, by simp, by norm_num⟩

theorem bandOrder_det_eq {s} (z : graph p.det σ ≠ 0) (l : dist σ s < 16⁻¹) : band p.det (narrow s) = graph p.det σ * narrow s σ :=
  tsum_eq_single σ fun t ne => by_contra fun h => ne <| by
    obtain ⟨v, -, -, _, _, q⟩ | q := legs_cases z
    · exact q.apart (half_le_step v) (left_ne_zero_of_mul h) z ((dist_triangle_right t σ s).trans_lt
        (by linarith [show dist t s < 16⁻¹ from (narrow s).support_eq.le (right_ne_zero_of_mul h)]))
    · exact q.2.2 t (left_ne_zero_of_mul h)

theorem exists_graph {s} (l : 0 < band p.det (narrow s)) : ∃ σ, dist σ s < 16⁻¹ ∧ band p.det (narrow s) ≤ graph p.det σ := by
  obtain ⟨σ, z⟩ := not_forall.1 fun h : ∀ σ, graph p.det σ * narrow s σ = 0 => l.ne' ((tsum_congr h).trans tsum_zero)
  have d := (narrow s).support_eq.le (right_ne_zero_of_mul z)
  exact ⟨σ, d, (bandOrder_det_eq (left_ne_zero_of_mul z) d).trans_le (mul_le_of_le_one_right (graph_nonneg ..) (narrow s).le_one)⟩

theorem Fits.onBand {B : Blocks n (frank n)} (F : Fits B) {h i} (m : h ∈ linearGL n)
    (tube : ∀ h ∈ linearGL n, Stays (view p.chain h) → duration (view p.chain h) ≤ graph p.det (position h))
    (prime : ∀ v, 0 < p.chain.zFin v → ∀ h ∈ linearGL n, Stays (view p.chain h) → ∀ i, (∀ j ≠ i, 0 < left (view p.chain h) j) → (∀ j ≠ i, 0 < right (view p.chain h) j) →
      graph p.det (position h) ≤ duration (view p.chain h)) (pos : 0 < band p.det (narrow (position h))) : OnBand B i (view p.chain h) (band p.det (narrow (position h))) := by
  obtain ⟨σ, d, le⟩ := Horoball.exists_graph pos
  have z := (pos.trans_le le).ne'
  have d := abs_lt.1 (show |σ - position h| < _ from d)
  have seen {g} (comm : Commute g.1 (B.mat ℝ)) (t : Stays (move (view p.chain h) g)) : graph p.det (position h - log |g.1.det|) ≠ 0 := by
    obtain ⟨k, m, e, q⟩ := F.exists_frame m comm
    rw [← q] at t
    exact e ▸ (t.duration_pos.trans_le (tube k m t)).ne'
  have log (g : GL (Fin n) ℝ) := exp_log (abs_pos.2 g.det_ne_zero)
  refine ⟨exp (position h - σ), ⟨by linarith [add_one_le_exp (position h - σ)], ?_⟩, (legs_cases z).imp (fun ⟨v, a, b, _, _, q⟩ => ?_)
    fun ⟨I, I', one⟩ => ⟨by simpa [HoroballChainCondition] using I, fun N z => (mirror_fibreWeight _ z).2 (I' N z), fun g comm t => by rw [← one _ (seen comm t), sub_sub_cancel, log]⟩⟩
  · rw [← neg_sub, exp_neg]
    exact inv_le_of_inv_le₀ (by simp) (by linarith [add_one_le_exp (σ - position h)])
  obtain ⟨w, e, x, y⟩ := F.exists_periodic (i := i) m p.fixed a b
  refine ⟨w, lt_of_pow_lt_pow_left₀ (B.degree i) (norm_nonneg _) (by rw [e]; simpa using step_pos' v), x, y, ?_, fun g comm t => ?_, fun g comm t det C => ?_⟩
  · rw [view_zParameter, view, mirror_fibreWeight _ three_ne_zero, ← Chain.fmirror_zp_eq_mirror_zp, primeOrder_eq_neg_mul_log p.fixed (sharp_of_zFin a) three_ne_zero, primeOrder_eq_neg_mul_log p.fixed.isFixed_fieldMirror (sharp_of_zFin b) three_ne_zero,
      ← prime_of_zFin a, ← prime_of_zFin b]
    simp only [neg_eq_zero, mul_eq_zero, a.ne', b.ne']
  · obtain ⟨s, k⟩ := q.support
    obtain ⟨⟨j, x⟩, l, y⟩ := And.intro ((k _).1 (seen comm t)) ((k _).1 z)
    refine ⟨j - l, ?_⟩
    rw [← zpow_natCast, zpow_comm, zpow_natCast, e, ← rpow_intCast, ← exp_mul, ← log, ← exp_add]
    congr 1; push_cast; linarith
  obtain ⟨k, m, e, q⟩ := F.exists_frame m comm
  rw [det, log_exp, sub_sub_cancel] at e
  rw [← q] at t C ⊢
  have on (j) := F.on (i := j) (v := Pi.single j 1) (by simp +contextual)
  exact le.trans (e ▸ prime v a k m t i (fun j z => C.1 _ (by simp) fun a e => (on j).1 a (e ▸ z.symm)) fun j z => C.2 _ (by simp) fun a e => (on j).2 a (e ▸ z.symm))

end Horoball

theorem corner_le (two : 2 ≤ frank n)
    (tube : ∀ᶠ p in almost P, ∀ h ∈ linearGL n, Stays (view (pair p).chain h) → duration (view (pair p).chain h) ≤ graph (pair p).det (position h))
    (prime : ∀ᶠ p in almost P, ∀ v, 0 < (pair p).chain.zFin v → ∀ h ∈ linearGL n, Stays (view (pair p).chain h) → ∀ i,
      (∀ j ≠ i, 0 < left (view (pair p).chain h) j) → (∀ j ≠ i, 0 < right (view (pair p).chain h) j) →
      graph (pair p).det (position h) ≤ duration (view (pair p).chain h)) :
    ∀ᶠ p in almost P, ∀ h ∈ linearGL n, Stays (view (pair p).chain h) → ∀ i,
      (∀ j ≠ i, 0 < left (view (pair p).chain h) j) → (∀ j ≠ i, 0 < right (view (pair p).chain h) j) →
      graph (pair p).det (position h) ≤ duration (view (pair p).chain h) := by
  obtain ⟨B, F⟩ := exists_fits n
  refine (eventually_of_nhds (s := linearGL n) (Q := fun (p : P) h => h ∈ linearGL n → Stays (view (pair p).chain h) → ∀ i, (∀ j ≠ i, 0 < left (view (pair p).chain h) j) →
    (∀ j ≠ i, 0 < right (view (pair p).chain h) j) → graph (pair p).det (position h) ≤ duration (view (pair p).chain h)) fun h m => ?_).mono fun _ k h m => k h m m
  obtain ⟨N, div, le, mixed⟩ := (PairPlaces.dets P).exists_cover (narrow (position h)).continuous (narrow _).hasCompactSupport
  have := Fin.nontrivial_iff_two_le.2 two
  have fin {p : P} : IsFinite (view (pair p).chain h) ↔ IsFinite (pair p).det := (and_congr (by simp) (mirror_sharp _)).trans (pair p).isFinite_det.symm
  have z (p : P) : (pair p).det.z = (pair p).chain.z := z_eq_of_fieldAnomaly (pair p).first
  have z' (p : P) : (pair p).det.mirror.z = (pair p).chain.mirror.z := by simpa using z_eq_of_fieldAnomaly (pair p).second
  choose V nhd main using fun i => Horoball.eventually_le (B := B) (c := fun p : P => view (pair p).chain h) (b := fun p => band (pair p).det (narrow (position h)))
    (Flat.IsUnits.smul ⟨(PairPlaces.chains P).unit, (PairPlaces.chains P).bound⟩ _) (exists_ne i) le_rfl
    (((PairPlaces.dets P).flatOn_finite_band (narrow _).contDiff (narrow _).hasCompactSupport).mono fun _ => fin.1) (.of_unit div) (fun p f => le p (fin.1 f))
    (fun p o l => fin.2 (mixed p (o.imp (by simp [z]) fun e => (z' p).trans ((mirror_sharp _).1 e)) l))
    (fun p f => F.modular m (pair p).fixed ((pair p).isFinite_det.1 (fin.1 f))) ((tube.and prime).mono fun _ k _ => F.onBand m k.1 k.2) (isAffine_near h)
  obtain ⟨ε, pos, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((eventually_all.2 nhd).and (Flat.eventually_linear (n := n)))
  have cont : Continuous (position (n := n)) := (𝔸.continuous_absDet.log fun _ => (𝔸.absDet_pos _).ne').neg
  refine ⟨_, (Flat.eventually_label h pos).and (Metric.tendsto_nhds.1 (cont.tendsto h) 32⁻¹ (by simp)), ?_⟩
  filter_upwards [tube, prime, eventually_all.2 main] with p tube prime main k ⟨⟨g, u, d, e⟩, near⟩ mk t i left right
  have z := (t.duration_pos.trans_le (tube k mk t)).ne'
  obtain ⟨v, a, -⟩ | ⟨I, I', -⟩ := legs_cases z
  · exact prime v a k mk t i left right
  have f := t.sharp_view
  obtain ⟨stays, -, -, -, -, e₁, e₂, e₃⟩ := unit_data (c := Flat.seen (view (pair p).chain h) g) u
  simp only [e, Tube.left, Tube.right, stays, e₁, e₂, e₃] at t left right ⊢
  have M := F.modular (mul_mem m ((small d).2 _ (pair p).fixed h m t)) (pair p).fixed f
  rw [Flat.view_frameOf] at M
  have on (j) := F.on (i := j) (v := Pi.single j 1) (by simp +contextual)
  have := main i g ((small d).1 i) ((HoroballChainCondition.move (by simpa [HoroballChainCondition] using I)).plain t M.1 fun j z => ⟨_, (on j).1, left j z⟩)
    ((HoroballChainCondition.move_mirror fun N z => (mirror_fibreWeight _ z).2 (I' N z)).plain t.mirror M.2 fun j z => ⟨_, (on j).2, right j z⟩)
  rwa [bandOrder_det_eq z (by linarith), (narrow _).one_of_mem_closedBall near.le, mul_one] at this

end FormsAsCovers.Graph
