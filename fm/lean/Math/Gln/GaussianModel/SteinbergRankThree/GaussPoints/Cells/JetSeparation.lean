import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Yomdin

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Surface.Var

variable {F : Lin} [Tensor F] [Complete F] {X : Sys F} {c ε s w R Λ : ℝ}

theorem saves_of_not_vanishingCodimGe {V : Polarised F} {P : Points V.const V.field} {m r : ℕ} {n : ℝ} (en : (m + m ^ 2 : ℕ) = n) (m0 : 0 < m) (R0 : 0 < R)
    (many : 3 * n * R ≤ r) (big : n ≤ Λ) (p : 0 < s) (c0 : 0 < c) (o : X.Over V.const V.field)
    (full : (1 - (3 * n)⁻¹) * (R * c) ≤ X.hull V.const (R * c)) (high : ¬P.VanishingCodimGe X s (Λ * c) (Λ * c) c) :
    P.Saves X s r ((1 - 18 / m) * R * X.rank) (2 * r / Λ * X.rank) := by
  have n1 : 1 ≤ n := en ▸ by exact_mod_cast Nat.le_add_right_of_le m0
  have Λ0 : 0 < Λ := by linarith
  have z : 0 ≤ Λ * c := by positivity
  obtain ⟨Q, q, ne, high⟩ := Points.not_vanishingCodimGe_iff.1 high
  rw [← Points.saves_mul_const o.source q ne]
  rw [← Sys.hull_mul_const V.polarised_const_rich o.source (Sys.over_const q ne) (by positivity)] at full
  have o' := o.mul (Sys.over_const q ne)
  obtain ⟨N, A, e⟩ := (X * sys Q ⊥).exists_rep
  have rk : exc N A = X.rank * rk Q := by simpa using congrArg Sys.rank e
  simp only [← e, ← rk, Points.cost_sys_vanishing_bound_iff_has p z, mul_assoc _ X.rank] at high o' full ⊢
  have pos : 0 < exc N A := by simpa using o'.pos
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have mc : m * (c / m) = c := by field_simp
  have := Points.saves_of_has (P := P) (N := N) (A := A) (Δ := c / m) (δ := (3 * n)⁻¹) (u := R * c) (Λ := Λ * c) p (by simpa using o'.source)
    (by simpa using o'.kernel) pos (by positivity) m0 (by positivity) (by positivity) le_rfl zero_le_one (by positivity)
    (by rw [en]; field_simp; rfl) (by rwa [← le_div_iff₀ pos, ← Sys.hull_sys])
    (high.mono p le_rfl (by rw [en]; gcongr; exact div_le_self c0.le m1) z le_rfl (by rw [mc])) (.inl rfl) r
  refine this.mono le_rfl (mul_le_mul_of_nonneg_right (le_min (by simp [mc, c0.ne']) ?_) pos.le) ?_
  · exact (mul_le_of_le_one_left R0.le (sub_le_self _ (by positivity))).trans ((le_mul_inv_iff₀ (by positivity)).2 (by linarith))
  · have : (3 * n)⁻¹ ≤ m := (inv_le_one_of_one_le₀ (by linarith)).trans m1
    calc _ ≤ r * ((m + m) * (c / m) * exc N A / (Λ * c)) := by gcongr
      _ = _ := by field_simp; ring

variable [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) [v.Pointed] {ψ : Profile G}

abbrev points (ψ : Profile G) : Points v.variety.const v.variety.field := (v.vanishing ψ).points le_rfl le_rfl

theorem eventually_thin_vanishingCodimGe_pad (small : tsupport ψ ⊆ S.nhd) (c0 : 0 < c) (l : c < ψ.area) : ∃ L > 0, ∀ t > 0, ∀ T ∈ v.frames, S.bound * ψ.peak * t ≤ T.width →
    ∀ᶠ α : Profile G in Level.thin ⊥, (points v ψ).VanishingCodimGe (v.pad T α) t (L * t ^ 2 / α.area) (L * t ^ 2 / α.area) (c * t ^ 2 / α.area) := by
  obtain ⟨δ, d, near⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 * ψ.area)
  refine ⟨c / δ, by positivity, fun t p T m wide => ?_⟩
  have area : (t • ψ).area = t ^ 2 * ψ.area := by simp [p.le]
  filter_upwards [v.tower.thin_fits m, v.le_excess_of_vanishing_family (E := t • ψ) (c := t ^ 2 * (c + ψ.area * (δ + δ))) v.tower.small Level.bot_fixes m
    ⟨v.subset m, (tsupport_smul_subset ..).trans small, by simp [p.le]; linarith⟩ (by rw [area]; gcongr; linarith)] with α f h
  have pos := area_pos.2 f.ne_zero
  by_contra cheap
  replace cheap := Points.small_codim_of_not_vanishingCodimGe (V := v.variety.toPolarised) (ε := δ) cheap f.over p (by positivity) (le_of_eq (by field_simp))
  obtain ⟨Q, N, A, B, Y, q, -, e, -, -, -, -, van, near, cost⟩ := Vanishing.exists_vanishes_exc_lt _ _ _ cheap f.over p (lt_add_of_pos_right δ d)
  have rank : exc N A = T.unit * α.area * rk Q := by simpa [v.rank_pad f.fits] using congr(Sys.rank $e)
  obtain ⟨g, b, o⟩ := exists_perm_off (X := (⊥ : F.Sub Unit)) T.countable (Class.bot _) Q
  rw [← sys_perm g Q, b, pad, sys_mul T.on_space (T.on_K ..) o (Class.bot _), sup_bot_eq] at e
  obtain ⟨k, n, a⟩ := sys_eq_iff.1 e
  replace h := h _ _ _ (c * t ^ 2 / α.area * exc N A) (v.const.perm_mem g q) o (Vanish.copy k van) (by simpa [← n] using cost)
  refine h.not_gt (lt_of_eq_of_lt (by simp [← a, p.le]) ((mul_lt_mul_of_pos_left near (mul_pos (pow_pos p 2) (c0.trans l))).trans_eq ?_))
  rw [rank, (perm g).rk_eq]; field_simp; ring

variable {v} in
theorem mul_excess_le_of_vanishes {Y : Sys F} {N A A' I : F.Sub Unit} (d : (points v ψ).VanishingCodimGe X s Λ Λ c) (x : X.Over v.const v.field)
    (y : Y.Over v.const v.field) (p : 0 < s) (z : 0 ≤ Λ) (e : sys N A = X * Y) (i : v.field I) (h : v.Vanishes (s • ψ) I A') : c * exc N A ≤ exc N I + Λ * exc A' A := by
  obtain ⟨R, -, r, o⟩ := On.exists_countable (on_univ I)
  obtain ⟨Z, val, k⟩ := v.exists_values i o
  have zero : (points v ψ).defect s A' (fun y => Z y.1) ≤ 0 := ((v.vanishing ψ).defect_le h.1 ⟨I, Z, val, h, by simp⟩).trans (by simp)
  refine ge_of_tendsto (((v.tendsto_excess₂ (v.values_const ?_) val).comp v.tendsto_rationals).add_const _) <|
    (Points.VanishingCodimGe.mul (V := v.variety.toPolarised) d x.source p z z y ⊤ N A A' (fun y => Z y.1) (Class.top _) (fun z => by simpa using congrArg rk z)
      (e.trans (mul_one _).symm) h.1 ⟨fun y => y.2.adjoin_eq.le (k y).1, R, r, fun y => (k y.1).2⟩).mono fun y l => l.trans (by grw [zero]; simp)
  simpa [← e] using (x.mul y).source

structure Separates (ε : ℝ) (X : Sys F) : Prop where
  pos : 0 < ε
  width : v.Width ⊥ X (5 / ε + 1 / 4)
  volume : ∃ m : ℕ, 0 < m ∧ 18 / m ≤ ε / 100 ∧ (1 - (3 * (m + m ^ 2 : ℕ) : ℝ)⁻¹) * (5 / ε) ^ 2 < v.variety.cls X ⬝ v.variety.cls X

theorem thin_separates {T : Frame F G P} (m : T ∈ v.frames) (e : 0 < ε) (w : T.width = 5 / ε) :
    ∀ᶠ α in Level.thin ⊥, Separates v ε (v.pad T α) ∧ v.variety.cls (v.pad T α) ≤ (10 / ε) • v.H := by
  obtain ⟨n, fine, n0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (18 : ℝ)).eventually_le_const (show 0 < ε / 100 by positivity)).and
    (eventually_gt_atTop 0)).exists
  have t := w ▸ v.tower.tendsto_pad m
  have u := (tendsto_const_nhds (x := (10 / ε) • v.H)).sub t
  rw [← sub_smul, show 10 / ε - 5 / ε = 5 / ε by ring] at u
  have sq := (continuous_id.hodgeDot continuous_id).tendsto ((5 / ε) • v.H)
  have eq : (5 / ε) • v.H ⬝ (5 / ε) • v.H = (5 / ε) ^ 2 := by simp [pow_two]
  simp only [id, eq] at sq
  filter_upwards [v.tower.thin_fits m, (v.tower.tendsto_width T.width).eventually_le_const (u := 5 / ε + 1 / 4) (by linarith),
    (sq.comp t).eventually_const_lt (mul_lt_of_lt_one_left (a := 1 - (3 * (n + n ^ 2 : ℕ) : ℝ)⁻¹) (by positivity) (sub_lt_self _ (by positivity))),
    (sq.comp u).eventually_const_le (u := 0) (by positivity),
    ((((continuous_const (y := v.H)).hodgeDot continuous_id).tendsto _).comp u).eventually_const_le (u := 0) (by simpa)] with α f l a b c
  exact ⟨⟨e, f.width.mono l, n, n0, fine, a⟩, sub_nonneg.1 (Variety.nonneg_of_sq v.tower.timelike_H b c)⟩

variable {v} in
theorem Separates.finite (x : Separates v ε X) : v.variety.Finite X := .of_width x.width

variable {v} in
theorem Separates.vanishingCodimGe_mul_pow (x : Separates v ε X) (e1 : ε < 1) (small : tsupport ψ ⊆ S.nhd) (thin : S.bound * ψ.peak ≤ 1) (z : ψ ≠ 0) :
    ∃ Λ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ᶠ p in v.variety.pads (η * k),
      (points v ψ).VanishingCodimGe (p.1 * X ^ k) k (Λ * (p.2 * k ^ 2)) (Λ * (p.2 * k ^ 2)) ((1 - ε) * ψ.area * (p.2 * k ^ 2)) := by
  have e := x.pos
  have a0 := area_pos.2 z
  have e' := sub_pos.2 e1
  obtain ⟨m, m0, fine, vol⟩ := x.volume
  obtain ⟨n, en⟩ : ∃ n : ℝ, (m + m ^ 2 : ℕ) = n := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [← en]; positivity
  obtain ⟨R, eR⟩ : ∃ R, R = (5 / ε) ^ 2 / ((1 - ε) * ψ.area) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [eR]; positivity
  obtain ⟨r, many⟩ := exists_nat_ge (3 * n * R)
  obtain ⟨L, L0, dear⟩ := eventually_thin_vanishingCodimGe_pad v (c := (1 - ε / 100) * ψ.area) small (mul_pos (by linarith) a0) (by nlinarith)
  obtain ⟨C, narrow⟩ := v.variety.pad_width
  have room : (1 - (3 * n)⁻¹) * (5 / ε) ^ 2 < min (v.variety.cls X ⬝ v.variety.cls X) ((5 / ε) ^ 2) :=
    lt_min (en ▸ vol) (mul_lt_of_lt_one_left (by positivity) (sub_lt_self _ (by positivity)))
  refine ⟨(n + 2 * r * L) * ((1 - ε) * ψ.area), by positivity, ?_⟩
  filter_upwards [Variety.hasVolume x.finite _ (sq_nonneg (5 / ε)) _ (sub_pos.2 room), eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (((continuous_const_mul C).tendsto 0).eventually_le_const (u := 1 / 4) (by simp))] with η h (η0 : 0 < η) l
  filter_upwards [h, eventually_gt_atTop 0] with k h k0
  have k0 : (0 : ℝ) < k := by positivity
  filter_upwards [h, narrow _ (mul_pos η0 k0)] with p h ⟨w, p0⟩
  replace w : v.Width ⊥ (p.1 * X ^ k) ((5 / ε + 1 / 2) * k) := (Width.mul w (x.width.pow k)).mono (by nlinarith)
  generalize p.1 * X ^ k = Y at h w
  by_contra cheap
  rw [mul_assoc (n + _)] at cheap
  have saves := saves_of_not_vanishingCodimGe (V := v.variety.toPolarised) en m0 R0 many (le_add_of_nonneg_right (by positivity)) k0 (by positivity)
    (v.variety.width_over w) (by
    rw [show R * _ = p.2 * k ^ 2 * (5 / ε) ^ 2 by rw [eR]; field_simp, mul_left_comm, ← le_div_iff₀' (by positivity)]
    linarith [(abs_le.1 h).1]) cheap
  obtain ⟨T, t, width⟩ := v.exists_frame k0
  obtain ⟨α, f, dear, upper⟩ := ((v.tower.thin_fits t).and ((dear k k0 T t (by grw [thin, width, one_mul])).and
    (w.hull_le v.tower.small k0 (ε := k ^ 2 / (1 + r * L * k ^ 2)) (by positivity)))).exists
  have b0 := area_pos.2 f.ne_zero
  have c0 : 0 ≤ 1 - ε / 100 := by linarith
  replace saves := saves _ _ _ _ f.over (by positivity) (by positivity) (by positivity) dear
  replace upper := upper T t width (r * L * k ^ 2) (by positivity)
  have y0 := w.over.pos
  have q0 := f.over.pos
  have key : k ^ 2 * ((1 - 18 / m) * (1 - ε / 100) * (R * ψ.area) - 2 * r * L / (n + 2 * r * L)) ≤ k ^ 2 * ((5 / ε + 3 / 2) ^ 2 + 1) := by
    refine le_trans ?_ (upper.trans_eq (by field_simp; ring))
    rw [mul_comm _ Y, show r * L * k ^ 2 / α.area = r * (L * k ^ 2 / α.area) by ring, Sys.hull, Sys.rank_mul]
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right saves (by positivity)) b0.le)
  replace key := le_of_mul_le_mul_left key (by positivity)
  have one : 2 * r * L / (n + 2 * r * L) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have gain : (1 + ε * (49 / 50)) * (5 / ε) ^ 2 ≤ (1 - 18 / m) * (1 - ε / 100) * (R * ψ.area) := by
    rw [show (5 / ε) ^ 2 = (1 - ε) * (R * ψ.area) by rw [eR]; field_simp, ← mul_assoc]
    gcongr ?_ * _; nlinarith
  have W : 5 ≤ 5 / ε := le_div_self (by simp) e e1.le
  have : ε * (5 / ε) ^ 2 = 5 * (5 / ε) := by field_simp
  linarith

end SteinbergRankThree.Gauss.Cell
