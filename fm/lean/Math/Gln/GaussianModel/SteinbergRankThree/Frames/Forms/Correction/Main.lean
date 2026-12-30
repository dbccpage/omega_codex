import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.ChainInclusions
import Gln.GaussianModel.SteinbergRankThree.Frames.Defs

noncomputable section

namespace SteinbergRankThree.Surface.Var.HasCarriers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T T' : Frame Ω G P}
  {α : Profile G} {X : Sys Ω} {w w' ε δ : ℝ} (h : v.HasCarriers)
include h

theorem exists_thin : ∃ C ≥ 3, S.bound ≤ C ∧ ∃ V ⊆ S.nhd, ∀ᶠ α : Profile G in Maass.thin G, α ≠ 0 ∧ tsupport α ⊆ V ∧ ∃ ψ : Profile G,
    (∀ {s w u : ℝ} (a n), 0 < s → 2 * C * (s * α.peak) ≤ u → C * u ≤ w → Nonempty (v.Carrier V (s • ψ) w u a n)) ∧
      ∀ᶠ β : Profile G in Maass.thin G, β ≠ 0 ∧ tsupport β ⊆ V ∧ β.peak ≤ α.peak ∧ InGraphs ψ β α := by
  obtain ⟨C, p, V, m, h⟩ := h
  have := S.bound_pos
  have sub := interior_subset (s := V ∩ S.nhd)
  have small : ∀ᶠ α : Profile G in Maass.thin G, α ≠ 0 ∧ tsupport α ⊆ interior (V ∩ S.nhd) := Level.thin_bot (G := G) ▸
    (Level.thin_ne_zero ⊥).and (Level.thin_support ⊥ (isOpen_interior.mem_nhdsSet.2 fun _ e => (show _ = (1 : G) from e) ▸ mem_interior_iff_mem_nhds.2 (inter_mem m S.nhd_mem)))
  refine ⟨C + S.bound + 3, by linarith, by linarith, _, sub.trans Set.inter_subset_right, small.mono fun α ⟨z, s⟩ => ⟨z, s, ?_⟩⟩
  have pos := peak_pos.2 z
  obtain ⟨ψ, i, t, l, -⟩ := α.exists_outside (isOpen_interior.mem_nhdsSet.2 s) pos
  refine ⟨ψ, fun {s w u} a n o lu lw => ?_, ?_⟩
  · have : 0 < u := lt_of_lt_of_le (by positivity) lu
    refine (h (s • ψ) w u a n (fun _ m => (sub (t (tsupport_smul_subset s ψ m))).1) this ?_ (by nlinarith)).map fun c =>
      { c with q_onto l s := c.q_onto l fun _ m => (sub (s m)).1, Λ_onto l s t := c.Λ_onto l (fun _ m => (sub (s m)).1) fun _ m => (sub (t m)).1 }
    grw [peak_smul, max_eq_left o.le, l]; nlinarith [mul_pos o pos]
  filter_upwards [small, tendsto_peak_thin.eventually (ge_mem_nhds pos), i.inGraphs] with β a b c using ⟨a.1, a.2, b, c⟩

variable [IsRich Ω] (c : v.HasCopies)
include c

theorem widen (m : T ∈ v.frames) (m' : T' ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (l : T.width ≤ T'.width) (e : 0 < ε) :
    Into v.const ε (v.pad T α) (v.pad T' α) := by
  obtain l | l := l.eq_or_lt
  · exact c m m' f z l ε e
  obtain ⟨C, -, V, nhd, h⟩ := h
  obtain ⟨n, n0, lw⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (C * (T'.width - T.width))).eventually (ge_mem_nhds T.width_pos))).exists
  have p : 0 < (T'.width - T.width) / n := div_pos (sub_pos.2 l) (by positivity)
  obtain ⟨K⟩ := h 0 T.width _ 0 n (by simp [tsupport, Function.support]) p (by simpa using p.le) (by rwa [← mul_div_assoc])
  have up i (l : i ≤ n) : Into v.const 0 (v.pad (K.T 0) α) (v.pad (K.T i) α) := by
    induction i with
    | zero => exact .refl ..
    | succ i h => simpa using (h (by omega)).trans (K.into_succ nhd f.small f.wide l)
  simpa using ((c m (K.mem 0) f z (by simp [K.width_eq]) _ (half_pos e)).trans (up n le_rfl)).trans
    (c (K.mem n) m' (K.fits_root f.small f.wide le_rfl) z (by rw [K.width_eq le_rfl]; field) _ (half_pos e))

theorem into_of_has (x : v.Has ε w α X) (m : T ∈ v.frames) (f : S.Fits T α) (l : T.width ≤ w) (e : ε < δ) : Into v.const δ (v.pad T α) X := by
  obtain ⟨η, a, b⟩ := exists_between e
  obtain ⟨T', m', rfl, -, i⟩ := x.into η a
  simpa using (h.widen c m m' f x.ne_zero l (sub_pos.2 b)).trans i

theorem has_of_le (x : v.Has ε w α X) (l : w' ≤ w) (b : S.bound * α.peak ≤ w') : v.Has ε w' α X := by
  obtain ⟨T, m, rfl⟩ := v.exists_frame ((mul_pos S.bound_pos (peak_pos.2 x.ne_zero)).trans_le b)
  obtain ⟨_, -, -, f, -⟩ := x.into _ (lt_add_one ε)
  have f : S.Fits T α := ⟨v.subset m, f.small, b⟩
  exact has_of_into m f x.ne_zero x.over fun _ => h.into_of_has c x m f l

theorem thin : ∃ C > 0, ∀ᶠ α : Profile G in Maass.thin G, ∀ᶠ β in Maass.thin G, ∀ {ε ε' w w' X Y}, C * α.peak ≤ w → C * α.peak ≤ w' →
    v.Has ε w α X → v.Has ε' w' β Y → v.Has (ε + ε') w β (X * Y) := by
  obtain ⟨C, C3, bound, V, small, ev⟩ := h.exists_thin
  refine ⟨(C + 1) * (2 * C), by positivity, ev.mono fun α ⟨za, sa, ψ, car, ev⟩ => ev.mono fun β ⟨zb, sb, le, g⟩ ε ε' w w' X Y lw lw' x y => ?_⟩
  have pos := peak_pos.2 za
  obtain ⟨u, e⟩ : ∃ u, 2 * C * α.peak = u := ⟨_, rfl⟩
  have p : 0 < u := e ▸ by positivity
  rw [mul_assoc, e] at lw lw'
  obtain ⟨a, lo, hi⟩ : ∃ a : ℕ, (a + 2) * u ≤ w ∧ w ≤ (a + 3) * u := ⟨⌊w / u - 2⌋₊, by
    rw [← le_div_iff₀ p, ← div_le_iff₀ p]
    exact ⟨le_sub_iff_add_le.1 (Nat.floor_le (by rw [sub_nonneg, le_div_iff₀ p]; nlinarith)), by linarith [Nat.lt_floor_add_one (w / u - 2)]⟩⟩
  obtain ⟨K⟩ := real_one_smul ψ ▸ car (u := u) a (a + 1) one_pos (by simp [e]) le_rfl
  have ba : S.bound * α.peak ≤ u := by nlinarith
  have bb : S.bound * β.peak ≤ u := (mul_le_mul_of_nonneg_left le S.bound_pos.le).trans ba
  have b : S.bound * β.peak ≤ C * u := by nlinarith
  refine h.has_of_le c (w := (K.T a).width) (has_of_into (K.mem a) (K.fits_root (sb.trans small) b (by omega)) zb (x.over.mul y.over) fun δ l => ?_)
    (by rw [K.width_eq (by omega)]; nlinarith) (by nlinarith)
  have d : 0 < (δ - (ε + ε')) / 2 := by linarith
  rw [mul_comm X]
  exact ((K.into_leaf small zb sb b za sa ba g (by omega)).trans ((h.into_of_has c y (K.mem 1) (K.fits_root (sb.trans small) b (by omega))
    (by rw [K.width_eq (by omega)]; push_cast; linarith) (lt_add_of_pos_right _ d)).mul (h.into_of_has c x K.mem_leaf
      ⟨v.subset K.mem_leaf, sa.trans small, by nlinarith [K.width_leaf, a.cast_nonneg (α := ℝ)]⟩ (K.width_leaf.trans_le lo)
        (lt_add_of_pos_right _ d)))).mono (by linarith)

theorem step : ∃ ε₀ > 0, ∃ r₀ : ℕ, ∀ᶠ γ : Profile G in Maass.thin G, ∀ᶠ β : Profile G in Maass.thin G, ∀ r ≥ r₀, ∀ {s w ε : ℝ} {X Y}, 0 < s →
    s * r / 8 ≤ w → v.Has ε₀ s (s • γ) X → v.Has ε w (s • β) Y → v.Has (ε + 2 * 2⁻¹ ^ r) (w + s * r / 2) (s • β) (X ^ r * Y) := by
  obtain ⟨C, C3, bound, V, small, ev⟩ := h.exists_thin
  refine ⟨4⁻¹ ^ 32, by positivity, ⌈C⌉₊, ?_⟩
  filter_upwards [ev, (tendsto_peak_thin.const_mul (2 * C)).eventually (ge_mem_nhds (show 2 * C * 0 < 32⁻¹ by simp))] with γ ⟨_, sγ, ψ, car, ev⟩ low
  filter_upwards [ev] with β ⟨_, sβ, le, g⟩ r big s w ε X Y p lw x y
  replace big := Nat.ceil_le.1 big
  replace sγ := (tsupport_smul_subset s γ).trans sγ
  replace sβ := (tsupport_smul_subset s β).trans sβ
  have key {φ : Profile G} (l : φ.peak ≤ γ.peak) : S.bound * (s • φ).peak ≤ s / 32 := by
    have := φ.peak_nonneg
    grw [peak_smul, max_eq_left p.le, bound, l]; nlinarith
  have b : S.bound * (s • β).peak ≤ w - s * r / 16 := by nlinarith [key le]
  refine .of_forall fun δ l => ?_
  have d : 0 < (δ - (ε + 2 * 2⁻¹ ^ r)) / 2 := by linarith
  obtain ⟨t, t0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (10 * r : ℝ)).eventually (ge_mem_nhds d))).exists
  obtain ⟨K⟩ := car (u := s / 32) (w := w - s * r / 16) 30 (31 * r + t ^ 2 + 1) p (by nlinarith) (by nlinarith)
  have i := K.into_power small y.ne_zero sβ b sγ (key le_rfl) (g.smul s) x.over (ε := 2 * 4⁻¹ ^ 32) (h.into_of_has c x K.mem_leaf
    ⟨v.subset K.mem_leaf, sγ.trans small, by rw [K.width_leaf]; push_cast; linarith [key le_rfl]⟩ (by rw [K.width_leaf]; push_cast; linarith) (by norm_num))
      (by norm_num) (by norm_num) t0 (by omega) r (by omega)
  have j := h.into_of_has c y (K.mem (2 * r)) (K.fits_root (sβ.trans small) b (by omega)) (by rw [K.width_eq (by omega)]; push_cast; linarith)
    (lt_add_of_pos_right _ d)
  rw [mul_comm _ Y]
  exact h.has_of_le c (((has_pad (K.mem _) (K.fits_root (sβ.trans small) b (by omega)) y.ne_zero).trans (i.trans (j.mul_right _))
    (y.over.mul (x.over.pow r))).mono (by linear_combination lt)) (by rw [K.width_eq (by omega)]; push_cast; nlinarith) (by nlinarith)

theorem corrects : v.Corrects where
  step := h.step c
  widen m m' f z l _ := h.widen c m m' f z l.le
  thin := (h.thin c).imp fun _ ⟨p, ev⟩ => ⟨p, ev.mono fun _ ev _ d => ev.mono fun _ h _ _ _ _ _ _ a b x y => (h a b x y).mono (by linarith)⟩
  power := by
    obtain ⟨ε₀, p, r₀, ev⟩ := h.step c
    refine ⟨ε₀, p, 16⁻¹, by norm_num, ev.mono fun γ ev ε e => ?_⟩
    obtain ⟨R, big, small⟩ := ((eventually_gt_atTop r₀).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).eventually (ge_mem_nhds (div_pos e four_pos)))).exists
    filter_upwards [eventually_ge_atTop (R : ℝ)] with w lw
    filter_upwards [ev, (tendsto_peak_thin.const_mul S.bound).eventually (ge_mem_nhds (show S.bound * 0 < 16⁻¹ by simp))] with β step low m s X Y p x y lm
    have fits {r : ℕ} (l : R ≤ r) : S.bound * (s • β).peak ≤ s * r / 16 := by
      have : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (by omega)
      rw [peak_smul, max_eq_left p.le]; nlinarith
    have key m (l : R ≤ m) : ∃ r k, R ≤ r ∧ k ≤ r ∧ r ≤ m ∧ m < 2 * r ∧ v.Has (2 * ε - 4 * 2⁻¹ ^ r) (s * r / 8) (s • β) (X ^ k * Y) := by
      induction m, l using Nat.le_induction with
      | base =>
        have := R.cast_nonneg (α := ℝ)
        exact ⟨R, 0, le_rfl, by omega, le_rfl, by omega, h.has_of_le c (by simpa using y.mono (δ := 2 * ε - 4 * 2⁻¹ ^ R) (by linarith))
          (show _ ≤ s * w by nlinarith) (by nlinarith [fits le_rfl])⟩
      | succ m _ ih =>
      obtain ⟨r, k, a, _, _, b, has⟩ := ih
      by_cases l : m + 1 < 2 * r
      · exact ⟨r, k, a, ‹_›, by omega, l, has⟩
      have := r.cast_nonneg (α := ℝ)
      have : (2⁻¹ : ℝ) ^ (2 * r) ≤ 2⁻¹ ^ (r + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine ⟨2 * r, r + k, by omega, by omega, by omega, by omega, ?_⟩
      rw [pow_add, mul_assoc]
      exact h.has_of_le c ((step r (by omega) p le_rfl x has).mono (by linear_combination 4 * this)) (by push_cast; nlinarith)
        (by push_cast; nlinarith [fits a])
    have l : R ≤ m := Nat.cast_le.1 (lw.trans lm)
    obtain ⟨r, k, -, a, b, lt, has⟩ := key m l
    have : (m : ℝ) < 2 * r := mod_cast lt
    rw [← pow_sub_mul_pow X (a.trans b), mul_assoc]
    exact (h.has_of_le c (has.mono (sub_le_self _ (by positivity))) (by nlinarith) (by linarith [fits l])).mul_left (x.over.pow _)

end SteinbergRankThree.Surface.Var.HasCarriers
