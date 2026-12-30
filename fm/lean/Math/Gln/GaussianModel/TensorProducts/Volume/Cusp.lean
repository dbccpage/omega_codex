import Gln.GaussianModel.TensorProducts.Volume.Periods
import Gln.GaussianModel.TensorProducts.Hodge.LatticeToCutTime
import Gln.GaussianModel.TensorProducts.Lattice

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Function Real
open FormsAsCovers.Tube FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
open Matrix hiding vec diag

variable {n q : ℕ} {c : Chain n} {o : Fin n} {t r x σ ε : ℝ} {τ : ℝ → ℝ}

theorem position_join (g : GL (Fin n) ℝ) : position (join g 1) = -log |g.1.det| := by rw [position, Horoball.absDet_join]

def axis (o : Fin n) : ℝ →+ Euc (Fin n) := .mk' (fun s => WithLp.toLp 2 (Pi.single o s)) fun _ _ => by simp [Pi.single_add]

@[simp] theorem axis_apply (s a) : axis o s a = if a = o then s else 0 := Pi.single_apply ..

structure Splits (o : Fin n) (L : AddSubgroup (Euc (Fin n))) : Prop where
  mem : ∀ a ≠ o, ι (Pi.single a 1) ∈ L
  int : ∀ u ∈ L, ∀ a ≠ o, ∃ m : ℤ, m = u a

theorem Splits.mem_iff {L} (h : Splits o L) {u} : u ∈ L ↔ (∀ a ≠ o, ∃ m : ℤ, m = u a) ∧ axis o (u o) ∈ L := by
  have key (k : ∀ a ≠ o, ∃ m : ℤ, m = u a) : u - axis o (u o) ∈ L := by
    choose! m e using k
    convert L.sum_mem (t := Finset.univ.erase o) fun a ne => L.zsmul_mem (h.mem a (Finset.ne_of_mem_erase ne)) (m a)
    ext a; by_cases k : a = o <;> simp [k, e, Pi.single_apply]
  exact ⟨fun m => ⟨h.int u m, by simpa using sub_mem m (key (h.int u m))⟩, fun ⟨a, b⟩ => by simpa using add_mem (key a) b⟩

theorem Splits.exists_zpow (h : Splits o (points c t)) (pr : q.Prime) (z : c.z = 0) (T : t ∈ c.times 1) (ob : Obeys c τ) (prog : ∀ σ, τ σ ≠ 0 → ∃ k : ℤ, σ = k * log q)
    {s} (m : axis o s ∈ points c t) (ne : s ≠ 0) : ∃ k : ℤ, ∀ s, axis o s ∈ points c t ↔ ∃ m : ℤ, m * (q : ℝ) ^ k = s := by
  obtain ⟨ε, pos, gap⟩ := exists_real_gap (c.isClosed_group 1 t) (c.lineless_group T).no_line 1
  obtain ⟨d, e⟩ := AddSubgroup.cyclic_of_isolated_zero (H := (points c t).comap (axis o)) pos <| disjoint_left.2 fun s ⟨y, a, b, d⟩ l => l.1.ne' <| by
    have := gap y a d (by rw [b]; exact (PiLp.norm_single ..).trans_lt (by simpa [abs_of_pos l.1] using l.2))
    rw [b] at this
    simpa using congrArg (· o) this
  have mem (s) : axis o s ∈ points c t ↔ ∃ m : ℤ, m * |d| = s := by
    rw [← AddSubgroup.mem_comap, e, ← AddSubgroup.zmultiples_eq_closure, ← zmultiples_abs]; simp [AddSubgroup.mem_zmultiples_iff, -zmultiples_abs]
  have d0 : d ≠ 0 := fun e => ne (by simpa [e, eq_comm] using (mem s).1 m)
  have det : (diagonal (update (1 : Fin n → ℝ) o |d|)).det = |d| := by simp [Finset.prod_update_of_mem]
  have st := stays_join (a := .mkOfDetNeZero _ (det.trans_ne (abs_ne_zero.2 d0))) z T <| Set.ext fun u => by
    rw [SetLike.mem_coe, h.mem_iff, mem]
    refine ⟨fun ⟨a, k, b⟩ => ?_, fun ⟨v, e⟩ => e ▸ ⟨fun a ne => ⟨v a, by simp [mulVec_diagonal, ne]⟩, v o, by simp [mulVec_diagonal, mul_comm]⟩⟩
    choose! v e using a
    exact ⟨update v o k, by ext a; by_cases k : a = o <;> simp [mulVec_diagonal, k, e, ← b, mul_comm]⟩
  obtain ⟨k, e⟩ := prog _ (st.duration_pos.trans_le (Hodge.duration_le ob st)).ne'
  rw [position_join, GeneralLinearGroup.val_mkOfDetNeZero, det, abs_abs] at e
  have : |d| = (q : ℝ) ^ (-k) := log_injOn_pos (abs_pos.2 d0) (mem_Ioi.2 (zpow_pos (Nat.cast_pos.2 pr.pos) _)) (by rw [log_zpow]; push_cast; linarith)
  exact ⟨-k, this ▸ mem⟩

theorem stays_of_splits (pr : q.Prime) (z : 0 < c.zp q) (ob : Obeys c τ) (prog : ∀ σ, τ σ ≠ 0 → ∃ k : ℤ, σ = k * log q) (X : x ∈ c.times 1) (lt : r < x)
    (old : ∀ a ≠ o, ι (Pi.single a 1) ∈ points c r) (late : ∀ u ∈ points c x, ∀ a ≠ o, ∃ m : ℤ, m = u a)
    (tidy : ∀ t < x, ∀ s > 0, axis o s ∈ points c t → (q : ℝ)⁻¹ < s) {s} (dirty : axis o s ∈ points c x) (ne : s ≠ 0) (short : |s| < 1) :
    Stays c ∧ stop c = x ∧ (r < start c → duration c = τ 0) := by
  have sh := sharp_of_pos z
  have one : (1 : ℝ) < q := mod_cast pr.one_lt
  have sp {t} (a : r ≤ t) (b : t ≤ x) : Splits o (points c t) := ⟨fun _ h => points_mono c a (old _ h), fun u m => late u (points_mono c b m)⟩
  have frac (m : ℤ) : m ≠ s := by rintro rfl; exact ne (mod_cast Int.abs_lt_one_iff.1 (mod_cast short))
  obtain ⟨f, -, -, k⟩ := exists_shift pr.ne_zero z
  have unit : axis o 1 ∈ points c (f x) := by
    obtain ⟨j, e⟩ := (sp lt.le le_rfl).exists_zpow pr sh X ob prog dirty ne
    obtain j | j := j
    · obtain ⟨m, e⟩ := (e s).1 dirty
      exact (frac (m * q ^ j) (by simpa using e)).elim
    obtain ⟨y, a, b, d⟩ := (e (q : ℝ)⁻¹).2 ⟨q ^ j, by simp [pow_succ', pr.ne_zero]⟩
    refine ⟨_, ((k x X).2 y).2 a, ?_, by simpa [Nat.cast_smul_eq_nsmul, -nsmul_eq_mul] using nsmul_mem d q⟩
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, b, ← map_nsmul]; simp [pr.ne_zero]
  have mem {t} (a : max r (f x) ≤ t) (b : t < x) : t ∈ stay c (grid n) := by
    have T := c.isLowerSet_times 1 b.le X
    have sp := sp (le_of_max_le_left a) b.le
    refine ⟨T, AddSubgroup.ext fun u => sp.mem_iff.trans ⟨fun ⟨int, m⟩ => ?_, ?_⟩⟩
    · have this (a) : ∃ m : ℤ, m = u a := by
        obtain h | rfl := ne_or_eq a o; · exact int a h
        obtain e | h := eq_or_ne (u a) 0; · exact ⟨0, by simp [e]⟩
        obtain ⟨j, e⟩ := sp.exists_zpow pr sh T ob prog m h
        have := tidy t b _ (by positivity) ((e (q ^ j)).2 ⟨1, by simp⟩)
        rw [← _root_.zpow_neg_one, zpow_lt_zpow_iff_right₀ one] at this
        lift j to ℕ using by omega
        obtain ⟨m, e⟩ := (e _).1 m
        exact ⟨m * q ^ j, by simpa using e⟩
      choose v e using this
      exact ⟨v, by ext; simp [e]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨fun a _ => ⟨v a, rfl⟩, by simpa [← map_zsmul] using zsmul_mem (points_mono c (le_of_max_le_right a) unit) (v o)⟩
  have first := mem le_rfl (max_lt lt (k x X).1)
  have st : Stays c := ⟨sh, _, first⟩
  obtain rfl : stop c = x := le_antisymm (not_lt.1 fun l => let ⟨v, e⟩ := st.points_le l dirty; frac (v o) (by simpa using congrArg (· o) e))
    (not_lt.1 fun l => (st.stay_eq ▸ mem (st.stay_eq ▸ first).2.le l).2.false)
  refine ⟨st, rfl, fun l => ?_⟩
  let _ := @ratField n ⟨c.dim_ne_zero⟩
  have pos (a) (h : a ≠ o) : 0 < age c (Pi.single a 1) := by linarith [(st.mem_points (by simp)).1 (old a h)]
  have young : age c (Pi.single o 1) = 0 := (st.age_nonneg _).eq_of_not_lt' fun h => by
    obtain ⟨t, l, m⟩ := (eventually_all.2 fun a => st.eventually_mem (v := Pi.single a 1) (by by_cases e : a = o; exacts [e ▸ h, pos a e])).exists_lt
    refine l.not_ge (st.grid_le_iff.1 ?_)
    rintro _ ⟨v, rfl⟩
    rw [pi_eq_sum_univ' v, map_sum]
    exact sum_mem fun a _ => by rw [map_zsmul]; exact zsmul_mem (m a) _
  have dies : age c.mirror (Pi.single o 1) = 0 := (st.mirror.age_nonneg _).eq_of_not_lt' fun h => by
    obtain ⟨t, l, y, a, b, d⟩ := (st.mirror.eventually_mem h).exists_lt
    obtain ⟨u, a', b', d'⟩ := dirty
    obtain ⟨m, e⟩ := FormsAsCovers.Tube.fourierChar_eq_one.1 ((psi_integral d d').symm.trans (st.orthogonal_stop X l a' a))
    rw [b, b', real_inner_comm, inner_ι] at e
    exact frac m (by simpa using e)
  have tw := ob 1 (by simpa)
  simp only [position, map_one, log_one, neg_zero, inv_one, one_smul] at tw
  refine le_antisymm (by simpa [position] using Hodge.duration_le ob (h := 1) (by simpa)) (not_lt.1 fun l => ?_)
  obtain ⟨a, h, le⟩ := tw.lt o (by simpa [window, young, dies])
  simp only [window, young, dies] at le
  linarith [pos a h, st.mirror.age_nonneg (Pi.single a 1)]

theorem eventually_basis (o : Fin n) {V} (h : V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) : ∀ᶠ y : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ in 𝓝 (of.symm 1, of.symm 1, 0),
    ∃ e, (∀ a ≠ o, y.2.1 a ⬝ᵥ e = 0) ∧ (of (update y.1 o e)).det = exp (-y.2.2) ∧ (of (update y.1 o e))ᵀ ∈ V := by
  let e (y : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ) := (of y.2.1).adjugate *ᵥ Pi.single o 1
  let d (y) := (of (update y.1 o (e y))).det
  have ce : Continuous e := (continuous_snd.fst.matrix_adjugate).matrix_mulVec continuous_const
  have cd : Continuous d := (continuous_fst.update o ce).matrix_det
  have e1 : of (update (of.symm 1) o (e (of.symm 1, of.symm 1, 0))) = 1 := by
    ext a b; by_cases k : a = o <;> simp [e, k, one_apply, eq_comm]
  have d1 : d (of.symm 1, of.symm 1, 0) = 1 := (congrArg Matrix.det e1).trans det_one
  have : ContinuousAt (fun y => (of (update y.1 o ((exp (-y.2.2) / d y) • e y)))ᵀ) (of.symm 1, of.symm 1, 0) := continuous_id.matrix_transpose.continuousAt.comp
    (continuousAt_fst.update o ((ContinuousAt.div (by fun_prop) cd.continuousAt (d1.trans_ne one_ne_zero)).smul ce.continuousAt))
  filter_upwards [this (by simpa [d1, e1] using h), cd.continuousAt.eventually_ne (d1.trans_ne one_ne_zero)] with y m ne
  refine ⟨_, fun a k => ?_, (det_updateRow_smul (of y.1) ..).trans (div_mul_cancel₀ _ ne), m⟩
  rw [dotProduct_smul, show y.2.1 a ⬝ᵥ e y = (of y.2.1 *ᵥ (of y.2.1).adjugate *ᵥ Pi.single o 1) a from rfl, mulVec_mulVec, mul_adjugate]
  simp [k]

def NearCusp (o : Fin n) (ε : ℝ) (c : Chain n) (r x : ℝ) : Prop := ∀ a ≠ o, (∃ t ∈ points c r, ‖t - ι (Pi.single a 1)‖ < ε) ∧
  ∃ l ∈ perp (c.group 1 x), finite l ∈ lattice (Fin n) 1 ∧ ‖real l - ι (Pi.single a 1)‖ < ε

theorem exists_cusp {a : Fin n} (ne : a ≠ o) : ∃ ε > 0, ∀ {c : Chain n} {τ : ℝ → ℝ} {q : ℕ} {w r x σ : ℝ}, q.Prime → 2 ≤ w * q → 0 < c.zp q → 0 < c.mirror.zp q →
    Obeys c τ → (∀ s, τ s ≠ 0 → ∃ k : ℤ, s = σ + k * log q) → |σ| < ε → Hodge.Tidy c w x → (x ∈ c.times 1 → ∃ v ∈ points c x, v ≠ 0 ∧ ‖v‖ < ε) → r < x →
    NearCusp o ε c r x → Reaches 2 c σ ∧ finish c σ = x ∧ (r < x - densityTime c σ → densityTime c σ = τ σ) := by
  have small : ∀ᶠ g : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, ∀ i j, |g i j| ≤ 2 := eventually_all.2 fun i => eventually_all.2 fun j =>
    (continuous_id.matrix_elem i j).abs.continuousAt.eventually_le_const (by by_cases h : i = j <;> simp [h])
  have inv : Tendsto Inv.inv (𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) (𝓝 1) := by
    simpa using (continuousAt_matrix_inv (1 : Matrix (Fin n) (Fin n) ℝ) (by simpa using continuousAt_inv₀ (one_ne_zero (α := ℝ)))).tendsto
  have col : ∀ᶠ g : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, ‖WithLp.toLp 2 (g *ᵥ Pi.single o 1)‖ ≤ 2 :=
    (Continuous.continuousAt (by fun_prop)).eventually_le_const (by rw [one_mulVec]; exact (PiLp.norm_single ..).trans_lt (by simp))
  have dual : ∀ᶠ y : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ in 𝓝 (of.symm 1, of.symm 1, 0), ∀ a b, |y.2.1 a ⬝ᵥ y.1 b - if a = b then 1 else 0| < 1 :=
    eventually_all.2 fun a => eventually_all.2 fun b => (Continuous.continuousAt (by fun_prop)).eventually_lt_const (by simp [dotProduct, one_apply])
  obtain ⟨ε, pos, k⟩ := Metric.eventually_nhds_iff.1 (dual.and (eventually_basis o (small.and ((inv.eventually small).and col))))
  refine ⟨min ε (2 * n + 1 : ℝ)⁻¹, by positivity, fun {c τ q w r x σ} pr big z z' ob prog near tidy dirty lt h => ?_⟩
  have this (a) : ∃ (t : Euc (Fin n)) (l : Fin n → 𝔸), ‖t - ι (Pi.single a 1)‖ < ε ∧ ‖real l - ι (Pi.single a 1)‖ < ε ∧
      (a ≠ o → t ∈ points c r ∧ l ∈ perp (c.group 1 x) ∧ finite l ∈ lattice (Fin n) 1) := by
    by_cases e : a = o; · exact ⟨ι (Pi.single a 1), diag (Pi.single a 1), by simp [e, pos]⟩
    obtain ⟨⟨t, a, b⟩, l, c, d, e⟩ := h a e
    exact ⟨t, l, (lt_min_iff.1 b).1, (lt_min_iff.1 e).1, fun _ => ⟨a, c, d⟩⟩
  choose t l nt nl old late int using this
  have close {t : Fin n → Euc (Fin n)} (h : ∀ a, ‖t a - ι (Pi.single a 1)‖ < ε) : dist (fun a => (t a).ofLp) (of.symm 1) < ε :=
    (dist_pi_lt_iff pos).2 fun a => (dist_pi_lt_iff pos).2 fun b => by
      simpa [Real.dist_eq, one_apply, Pi.single_apply, eq_comm] using (PiLp.norm_apply_le _ b).trans_lt (h a)
  obtain ⟨dual, e, ker, det, s₁, s₂, col⟩ := @k (fun a => t a, fun a => real (l a), σ) (max_lt (close nt) (max_lt (close nl) (by simpa using (lt_min_iff.1 near).1)))
  dsimp only at dual ker det s₁ s₂ col
  have pair {u} (m : u ∈ points c x) (a) (h : a ≠ o) : ∃ m : ℤ, m = real (l a) ⬝ᵥ u := by
    obtain ⟨y, m, rfl, i⟩ := m
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using FormsAsCovers.Tube.fourierChar_eq_one.1 ((psi_integral (int a h) i).symm.trans (late a h y m))
  replace dual (a) (h : a ≠ o) (b) (k : b ≠ o) : real (l a) ⬝ᵥ t b = if a = b then 1 else 0 := by
    obtain ⟨m, e⟩ := pair (points_mono c lt.le (old b k)) a h
    have := dual a b
    rw [← e] at this ⊢
    have : m - (if a = b then 1 else 0) = 0 := Int.abs_lt_one_iff.1 (by rw [← Int.cast_lt (R := ℝ)]; simpa)
    simp [sub_eq_zero.1 this]
  have X : x ∈ c.times 1 := by_contra fun no => by
    choose! y m e _ using old
    exact not_perp_core pr z z' ne (t := y) (fun a h => c.group_le_core 1 r (m a h)) (fun a h => c.group_of_notMem 1 no ▸ late a h)
      fun a h b k => Prod.fst_sum.trans (by rw [← dual a h b k, ← e b k]; rfl)
  rw [← det_transpose] at det
  obtain ⟨g, eg⟩ : ∃ g : GL (Fin n) ℝ, g.1 = (of (update (fun a => (t a).ofLp) o e))ᵀ := ⟨.mkOfDetNeZero _ (det.trans_ne (exp_ne_zero _)), rfl⟩
  have cols (b) (h : b ≠ o) : g.1 *ᵥ Pi.single b 1 = t b := by ext; simp [eg, h]
  have rows (a) (h : a ≠ o) (u) : real (l a) ⬝ᵥ g.1 *ᵥ u = u a := by
    rw [dotProduct_mulVec, show real (l a) ᵥ* g.1 = Pi.single a 1 from funext fun b => ?_, single_one_dotProduct]
    obtain rfl | k := eq_or_ne b o
    · simpa [eg, vecMul, h.symm] using ker a h
    · simpa [eg, vecMul, k, Pi.single_apply, eq_comm (a := b)] using dual a h b k
  rw [← eg] at det s₁ s₂ col
  have logs : log |g.1.det| = -σ := by simp [det]
  have place : position (join g 1) = σ := by rw [position_join, logs, neg_neg]
  obtain ⟨v, mv, nv, short⟩ := dirty X
  obtain ⟨u, eu⟩ : ∃ u, g⁻¹.1 *ᵥ v = u := ⟨_, rfl⟩
  have ev : g.1 *ᵥ u = v := by simp [← eu, -coe_units_inv]
  have tiny (a) : |u a| < 1 := calc
    _ = |∑ b, g⁻¹.1 a b * v b| := by rw [← eu]; rfl
    _ ≤ ∑ _b : Fin n, 2 * (2 * n + 1 : ℝ)⁻¹ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
      rw [abs_mul, coe_units_inv]; exact mul_le_mul (s₂ a b) ((PiLp.norm_apply_le v b).trans (lt_min_iff.1 short).2.le) (abs_nonneg _) zero_le_two)
    _ < 1 := by simp [← mul_assoc, mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n + 1)]; linarith
  have ax : WithLp.toLp 2 (g.1 *ᵥ axis o (u o)) = v := by
    rw [show (axis o (u o)).ofLp = u from funext fun a => ?_, ev]
    by_cases h : a = o; · simp [h]
    obtain ⟨m, e⟩ := pair mv a h
    rw [← ev, rows a h] at e
    have : |(m : ℝ)| < 1 := e ▸ tiny a
    simp [h, ← e, (Int.abs_lt_one_iff (a := m)).1 (mod_cast this)]
  set δ := c.G (join g 1 • origin n)
  obtain ⟨st, last, all⟩ := stays_of_splits (c := (join g 1)⁻¹ • c) (o := o) (x := x - δ) (r := r - δ) (τ := fun s => τ (s + σ)) (s := u o) pr (by simpa)
    (by simpa [← place, position, sub_eq_add_neg] using ob.smul (join g 1)⁻¹) (fun s h => (prog _ h).imp fun _ e => by linarith)
    (by rw [FormsAsCovers.Tube.join_inv, mem_times_smul]; simpa [δ, FormsAsCovers.Tube.join_inv]) (by simpa)
    (fun a h => mem_points_inv.2 (by rw [show (ι (Pi.single a 1)).ofLp = Pi.single a 1 by ext; simp [Pi.single_apply], cols a h]; simpa [δ] using old a h))
    (fun u m a h => rows a h u ▸ pair (sub_add_cancel x δ ▸ mem_points_inv.1 m) a h)
    (fun t l s s0 m => not_le.1 fun le => s0.ne' <| by
      have := (tidy _ (lt_sub_iff_add_lt.1 l)).2 _ (mem_points_inv.1 m) <| by
        rw [show (axis o s).ofLp = s • Pi.single o 1 by ext; simp [Pi.single_apply], mulVec_smul, WithLp.toLp_smul, norm_smul_of_nonneg s0.le]
        exact (mul_le_mul le col (norm_nonneg _) (by positivity)).trans ((inv_mul_le_iff₀' (mod_cast pr.pos)).2 big)
      simpa [-coe_units_inv] using congrArg (fun v : Euc (Fin n) => (g⁻¹.1 *ᵥ v) o) this)
    (mem_points_inv.2 (by rwa [ax, sub_add_cancel])) (fun e => nv (by simp [← ax, e])) (tiny o)
  have times := timesAt_join (c := c) (σ := σ) g⁻¹ 1
  have dur := densityTime_join (c := c) (σ := σ) g⁻¹ 1
  rw [show σ - log |g⁻¹.1.det| = 0 by simp [det], show join g⁻¹ 1 = (join g 1)⁻¹ by simp [FormsAsCovers.Tube.join_inv]] at times dur
  rw [timesAt_zero st, inv_inv] at times
  rw [← dur, densityTime_zero st]
  refine ⟨⟨g, fun i j => ⟨s₁ i j, by simpa using s₂ i j⟩, st, place⟩, ?_, fun l => by simpa using all (by rw [duration] at l; linarith)⟩
  rw [finish, ← (add_right_surjective δ).image_preimage (timesAt c σ), ← times, image_add_const_Ico, csSup_Ico (by simpa using st.start_lt), last, sub_add_cancel]

end GaussianTensorProducts.Volume
