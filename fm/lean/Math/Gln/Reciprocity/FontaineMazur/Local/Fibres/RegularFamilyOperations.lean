import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamily
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Embedding
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open MeasureTheory Set Real

namespace FontaineMazurTheory.Local.Sites.IsRegular

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {W W' : Bundle Λ} {T : Sites K Λ} {g g' : Gauge K}
  {ε ε' M M' : ℝ} {y : Pt K → RealFiltration W.Sub}

theorem depth_nonneg {A : Set T.Place} (meas : MeasurableSet A) (fin : volume A ≠ ⊤) (x : Pt K) (hM : 1 ≤ M) :
    0 ≤ (x.freq / M) • T.depth A :=
  smul_nonneg (by positivity) (T.chart.nonneg ((integrableOn_const fin).integrable_indicator meas)
    (indicator_nonneg fun _ _ => zero_le_one))

theorem finer (h : T.IsRegular g ε M y) (le : ∀ x, g.len x ≤ g'.len x) : T.IsRegular g' ε M y :=
  ⟨h.pos, h.one_le, h.height, h.continuous.imp fun _ k x x' hx near => k x x' hx ((le _).trans near),
    h.congruent.imp fun _ k x hx η hη => (k x hx η hη).imp fun _ k X hX A meas fin near =>
      k X hX A meas fin fun v hv => (near v hv).imp_right (le _).trans⟩

theorem mono (h : T.IsRegular g ε M y) (hε : ε ≤ ε') (le : M ≤ M') : T.IsRegular g ε' M' y := by
  obtain ⟨pos, hM, ⟨c, u, height⟩, cont, congruent⟩ := h
  have hM' := hM.trans le
  have inv : M'⁻¹ ≤ M⁻¹ := by gcongr
  refine ⟨pos.trans_le hε, hM', ⟨c, u, fun x hx => (height x hx).imp fun _ k => ⟨k.1.trans hε, k.2.1.mono le, k.2.2⟩⟩,
    cont.imp fun _ k x x' hx near => (k x x' hx (near.trans inv)).trans hε,
    congruent.imp fun _ k x hx η hη => (k x hx η hη).imp fun _ k X hX A meas fin near => ?_⟩
  have k := k X hX A meas fin fun v hv => (near v hv).imp_right inv.trans'
  obtain ⟨t, t₀, t₁, e⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x.freq / M' = t * (x.freq / M) :=
    ⟨M / M', by positivity, div_le_one_of_le₀ le (by positivity), by field_simp⟩
  have := mul_pairing_le_pairing_smul (depth_nonneg meas fin x hM) (y X) (y x) t₀ t₁
  grw [← hε, e, mul_smul]
  simp only [defect, size_smul] at k ⊢
  linear_combination t * k + this + η * X.freq * t₁

theorem embed (h : T.IsRegular g ε M y) (e : Embedding W W') : T.IsRegular g ε M fun x => e.filt (y x) := by
  obtain ⟨pos, hM, ⟨c, u, height⟩, cont, congruent⟩ := h
  exact ⟨pos, hM, ⟨c, u, fun x hx => (height x hx).elim fun z k =>
    ⟨e.filt z, (e.dist_filt ..).trans_le k.1, e.isBounded_filt k.2.1, e.htLE_filt.2 k.2.2⟩⟩, by simpa only [e.dist_filt],
    congruent.imp fun _ k x hx η hη => (k x hx η hη).imp fun _ k X hX A meas fin near =>
      (e.defect_filt (depth_nonneg meas fin x hM) ..).trans_le (k X hX A meas fin near)⟩

theorem const {w : RealFiltration W.Sub} (pos : 0 < ε) (hM : 1 ≤ M) (h : ∃ z, dist w z ≤ ε ∧ z.IsBounded M ∧ HtLE z 0) :
    T.IsRegular g ε M fun _ => w :=
  ⟨pos, hM, ⟨0, 0, fun _ _ => by simpa using h⟩, ⟨0, by simp [pos.le]⟩, 0, fun x _ η hη => ⟨0, fun X _ A meas fin _ => by
    rw [defect, pairing_self (depth_nonneg meas fin x hM), add_self_div_two, sub_self]; positivity⟩⟩

theorem sum {G : Ground Λ} {y z : Pt K → RealFiltration G.Sub} (hy : T.IsRegular g ε M y) (hz : T.IsRegular g ε M z)
    (mean : ∀ x, (y x).mean = 0) (t : Tensor G.toBundle G.toBundle W) :
    T.IsRegular g (2 * ε) (2 * M) fun x => t.sum (y x) (z x) := by
  have le : M ≤ 2 * M := by linarith [hy.one_le]
  obtain ⟨c, a, height⟩ := hy.height
  obtain ⟨c', a', height'⟩ := hz.height
  obtain ⟨pos, hM, -, ⟨b, cont⟩, u, congruent⟩ := hy.mono le_rfl le
  obtain ⟨-, -, -, ⟨b', cont'⟩, u', congruent'⟩ := hz.mono le_rfl le
  have near {x x' w w'} (h : dist x x' ≤ ε) (h' : dist w w' ≤ ε) : dist (t.sum x w) (t.sum x' w') ≤ 2 * ε := by
    grw [t.dist_sum_le, G.dim_eq, sqrt_one]; linarith
  refine ⟨by positivity, hM, ⟨c + c', max a a', fun x hx => ?_⟩, ⟨max b b', fun x x' hx h =>
    near (cont x x' (le_of_max_le_left hx) h) (cont' x x' (le_of_max_le_right hx) h)⟩, max u u', fun x hx η hη => ?_⟩
  · obtain ⟨w, h⟩ := height x (le_of_max_le_left hx)
    obtain ⟨w', h'⟩ := height' x (le_of_max_le_right hx)
    exact ⟨_, near h.1 h'.1, (t.isBounded_sum h.2.1 h'.2.1).mono (two_mul M).ge, (t.htLE_sum h.2.2 h'.2.2).mono (by simp [add_mul])⟩
  obtain ⟨v, h⟩ := congruent x (le_of_max_le_left hx) _ (half_pos hη)
  obtain ⟨v', h'⟩ := congruent' x (le_of_max_le_right hx) _ (half_pos hη)
  refine ⟨max v v', fun X hX A meas fin close => ?_⟩
  rw [t.defect_sum (depth_nonneg meas fin x hM), mean, mean, G.dim_eq]
  linarith [h X (le_of_max_le_left hX) A meas fin close, h' X (le_of_max_le_right hX) A meas fin close,
    show 0 ≤ ε ^ 2 * (x.freq / (2 * M) * volume.real A) by positivity]

end FontaineMazurTheory.Local.Sites.IsRegular
