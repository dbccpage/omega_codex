import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SheafTwists

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Free (act act_act)

theorem le_of_subadditive {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h : ∀ a > 0, ∀ b > 0, c (a + b) ≤ c a + c b) {a m : ℕ} (p : 0 < a) (q : 0 < m) :
    c a ≤ a * c 1 ∧ c a ≤ a * (c m / m) + m * c 1 := by
  have one {a} (p : 0 < a) : c a ≤ a * c 1 := by
    induction a, p using Nat.le_induction with
    | base => simp
    | succ n l ih => push_cast; linarith [h n l 1 one_pos]
  refine ⟨one p, ?_⟩
  induction a using Nat.strong_induction_on with | _ a ih =>
  obtain l | l := le_or_gt a m
  · exact le_add_of_nonneg_of_le (by have := pos m; positivity) ((one p).trans (mul_le_mul_of_nonneg_right (mod_cast l) (pos 1)))
  obtain ⟨b, z, rfl⟩ := exists_pos_add_of_lt l
  rw [Nat.cast_add, add_mul, mul_div_cancel₀ _ (by positivity)]; linarith [h m q b z, ih b (by omega) z]

theorem exists_rate {c : ℕ → ℕ → ℝ} (pos : ∀ a b, 0 ≤ c a b) (h : ∀ n > 0, ∀ a > 0, ∀ b > 0, c (a + b) n ≤ c a n + c b n) (k : ∀ n > 0, ∀ a > 0, ∀ b > 0, c n (a + b) ≤ c n a + c n b) :
    ∃ r, Tendsto (fun v : ℕ × ℕ => c v.1 v.2 / (v.1 * v.2)) atTop (𝓝 r) ∧ ∀ v : ℕ × ℕ, 1 ≤ v → r ≤ c v.1 v.2 / (v.1 * v.2) := by
  have le (v : Set.Ici (1 : ℕ × ℕ)) := ciInf_le (f := fun v : Set.Ici (1 : ℕ × ℕ) => c v.1.1 v.1.2 / (v.1.1 * v.1.2)) ⟨0, Set.forall_mem_range.2 fun _ => div_nonneg (pos ..) (by positivity)⟩ v
  refine ⟨_, tendsto_order.2 ⟨fun r l => (eventually_ge_atTop 1).mono fun v m => l.trans_le (le ⟨v, m⟩), fun r l => ?_⟩, fun v m => le ⟨v, m⟩⟩
  obtain ⟨⟨⟨m, n⟩, (p : 0 < m), (q : 0 < n)⟩, l⟩ := exists_lt_of_ciInf_lt l
  have t := (((tendsto_const_div_atTop_nhds_zero_nat (m * c 1 1)).comp tendsto_fst).add ((tendsto_const_div_atTop_nhds_zero_nat (n * c m 1 / m)).comp tendsto_snd)).const_add (c m n / (m * n))
  rw [prod_atTop_atTop_eq, add_zero, add_zero] at t
  filter_upwards [t.eventually_lt_const l, eventually_ge_atTop 1] with ⟨a, b⟩ l ⟨(x : 0 < a), (y : 0 < b)⟩
  refine lt_of_le_of_lt ?_ l
  dsimp only [Function.comp]
  grw [(le_of_subadditive (pos · b) (h b y) x p).2, (le_of_subadditive (pos m) (k m p) y q).2, (le_of_subadditive (pos 1) (k 1 one_pos) y q).1]
  exact le_of_eq (by field_simp; ring)

theorem Rk_sup_le {K M : Type} [OpField K] [AddCommGroup M] [Module Kᵐᵒᵖ M] (X Y Z : Submodule Kᵐᵒᵖ M) : Rk (X ⊔ Y) Z ≤ Rk X Z + Rk Y Z := by
  simpa [iSup_bool_eq] using Rk.iSup_le_sum (cond · X Y) Z

def whole : ℕ × ℕ →+ ℝ × ℝ := .prodMap (Nat.castAddMonoidHom ℝ) (Nat.castAddMonoidHom ℝ)

theorem whole_apply (v) : whole v = ((v.1 : ℝ), (v.2 : ℝ)) := rfl
theorem whole_mono : Monotone whole := fun _ _ l => ⟨Nat.cast_le.2 l.1, Nat.cast_le.2 l.2⟩
theorem whole_nonneg (v) : 0 ≤ whole v := ⟨v.1.cast_nonneg, v.2.cast_nonneg⟩

def Grows (f : ℝ × ℝ → ℝ) (r : ℝ) : Prop := Tendsto (fun v : ℕ × ℕ => f (whole v) / (v.1 * v.2)) atTop (𝓝 r)

namespace Grows
variable {f g h : ℝ × ℝ → ℝ} {r s : ℝ}

theorem add (a : Grows f r) (b : Grows g s) : Grows (fun v => f v + g v) (r + s) := (Tendsto.add a b).congr fun _ => (add_div ..).symm
theorem sub (a : Grows f r) (b : Grows g s) : Grows (fun v => f v - g v) (r - s) := (Tendsto.sub a b).congr fun _ => (sub_div ..).symm
theorem le (a : Grows f r) (b : Grows g s) (l : ∀ v, f v ≤ g v) : r ≤ s := le_of_tendsto_of_tendsto' a b fun _ => by gcongr; exact l _

theorem squeeze (a : Grows f r) (b : Grows h r) (l : ∀ v, f v ≤ g v ∧ g v ≤ h v) : Grows g r :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le a b (fun _ => by dsimp; gcongr; exact (l _).1) fun _ => by dsimp; gcongr; exact (l _).2

theorem shift (a : Grows f r) (u) : Grows (fun v => f (v + whole u)) r := by
  have k (m : ℕ) := (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).const_add 1
  have t := ((k u.1).comp tendsto_fst).mul ((k u.2).comp tendsto_snd)
  rw [prod_atTop_atTop_eq] at t
  replace t := (Tendsto.comp a (tendsto_atTop_mono (fun v => le_self_add (b := u)) tendsto_id)).mul t
  simp only [add_zero, mul_one] at t
  exact t.congr' ((eventually_ge_atTop 1).mono fun ⟨a, b⟩ ⟨(x : 0 < a), (y : 0 < b)⟩ => by simp only [Function.comp, id, map_add, Prod.fst_add, Prod.snd_add, Nat.cast_add]; field_simp)

theorem diag (a : Grows f r) : Tendsto (fun n : ℕ => f (n, n) / n ^ 2) atTop (𝓝 r) := (Tendsto.comp a tendsto_atTop_diagonal).congr fun _ => by rw [sq]; rfl

theorem of_finite {ι : Type} {g : ι → ℝ × ℝ → ℝ} {s : ι → ℝ} (size : Grows h 1) (lim : ∀ i, Grows (g i) (s i)) (le : ∀ i, s i ≤ r ∧ ∀ v, g i v ≤ f v) (a : ∀ x < r, ∃ i, x < s i)
    (b : ∀ v, ∀ x < f v, ∃ i, x < g i v) (rate : ∀ i, ∃ r, Grows (fun v => h v - g i v) r ∧ ∀ v, 1 ≤ v → r ≤ (h (whole v) - g i (whole v)) / (v.1 * v.2)) : Grows f r := by
  refine tendsto_order.2 ⟨fun x l => ?_, fun x l => ?_⟩
  · obtain ⟨i, l⟩ := a x l
    exact (Tendsto.eventually_const_lt l (lim i)).mono fun v k => k.trans_le (div_le_div_of_nonneg_right ((le i).2 _) (by positivity))
  filter_upwards [eventually_ge_atTop 1, Tendsto.eventually_lt_const (lt_add_of_pos_right _ (sub_pos.2 l)) size] with v one small
  have pos : (0 : ℝ) < v.1 * v.2 := mod_cast Nat.mul_pos one.1 one.2
  refine lt_of_le_of_lt (b := h (whole v) / (v.1 * v.2) - 1 + r) (not_lt.1 fun l => ?_) (by linarith)
  obtain ⟨i, l⟩ := b _ _ ((lt_div_iff₀ pos).1 l)
  obtain ⟨_, t, k⟩ := rate i
  specialize k v one
  rw [tendsto_nhds_unique t (size.sub (lim i)), sub_div] at k; rw [← lt_div_iff₀ pos] at l; linarith [(le i).1]

end Grows

variable {F P ρ α β γ : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} {S : Exchange Y.C F}
  [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] [Fintype γ] {u v w : ℝ × ℝ}

namespace NearSectionPair
variable (T : NearSectionPair H S) (L : Flat fun _ => M) (a : ρ → Deg H) {x y : Matrix ρ ρ Y.flat.Fn}

abbrev Rows (v : ℝ × ℝ) := ∀ i, L.mod.obj (a i + T.deg v)

def near (u : ℝ × ℝ) : AddSubgroup (Matrix ρ ρ Y.flat.Fn) := ⟨⟨⟨{x | ∀ i j, x i j ∈ Y.wideSec ↑(a i - a j + T.deg u)}, fun p q i j => add_mem (p i j) (q i j)⟩,
  fun _ _ => zero_mem _⟩, fun p i j => neg_mem (p i j)⟩

def on (v w : ℝ × ℝ) (x : Matrix ρ ρ Y.flat.Fn) : T.Rows L a v →ₗ[Y.flat.Cᵐᵒᵖ] T.Rows L a w := .pi fun i => ∑ j, act L _ _ (x i j) ∘ₗ .proj j

omit [DecidableEq ρ] in
theorem on_apply (m i) : T.on L a v w x m i = ∑ j, act L _ _ (x i j) (m j) := LinearMap.sum_apply ..

variable {T a}

omit [Fintype ρ] [DecidableEq ρ] in
theorem near_wide (m : x ∈ T.near a (w - v)) (i j) : x i j ∈ Y.wideSec ↑(a i + T.deg w - (a j + T.deg v)) := by rw [add_sub_add_comm, ← map_sub]; exact m i j

omit [Fintype ρ] [DecidableEq ρ] in
theorem near_mono (l : u ≤ v) : T.near a u ≤ T.near a v := fun _ m i j => wideSec_mono (add_le_add le_rfl (T.mono l)) (m i j)

omit [DecidableEq ρ] in
theorem near_mul (p : x ∈ T.near a u) (q : y ∈ T.near a v) : x * y ∈ T.near a (u + v) := fun i k => by
  rw [Matrix.mul_apply]; exact sum_mem fun j _ => by rw [← sub_add_sub_cancel _ (a j), map_add, add_add_add_comm]; exact Y.wide.mul (p i j) (q j k)

omit [Fintype ρ] in
theorem near_diagonal {z} (m : z ∈ Y.wideSec (T.deg u)) : .diagonal (fun _ => z) ∈ T.near a u := fun i j => by
  rw [Matrix.diagonal_apply]; split; exacts [by rwa [‹i = j›, sub_self, zero_add], zero_mem _]

omit [DecidableEq ρ] in
theorem on_sum {x : α → _} (p : ∀ g, x g ∈ T.near a (w - v)) (m) : T.on L a v w (∑ g, x g) m = ∑ g, T.on L a v w (x g) m := funext fun i => by
  simp only [Finset.sum_apply, on_apply, Matrix.sum_apply, act_sum L fun _ => near_wide (p _) _ _]; exact Finset.sum_comm

omit [DecidableEq ρ] in
theorem on_zero : T.on L a v w 0 = 0 := LinearMap.ext fun m => by simpa using on_sum (T := T) (w := w) L (α := Empty) (x := 0) nofun m

omit [DecidableEq ρ] in
theorem on_on (p : y ∈ T.near a (v - u)) (q : x ∈ T.near a (w - v)) (m) : T.on L a v w x (T.on L a u v y m) = T.on L a u w (x * y) m := funext fun i => by
  simp only [on_apply, Matrix.mul_apply, act_sum L fun _ => Y.wide.mul_mem_sub (near_wide p _ _) (near_wide q _ _), map_sum, act_act L (near_wide p _ _) (near_wide q _ _)]
  exact Finset.sum_comm

variable (ρ) in
def scalar : Subring.center Y.Ring →+* Matrix ρ ρ Y.flat.Fn := (Matrix.scalar ρ).comp (Y.steady.comp (Subring.subtype _))

theorem commute_scalar (z) (x : Matrix ρ ρ Y.flat.Fn) : Commute (scalar ρ z) x := Matrix.scalar_commute _ (mk₃_surjective.forall.2 fun y => by
  choose t e using fun q => show ∃ t, Y.fn t = y q from UltraPower.mk_surjective late (y q)
  rw [← funext e]; exact .symm (Commute.map (funext fun q => Subring.mem_center_iff.1 z.2 (t q)) Y.seq)) x

theorem near_scalar {z : Subring.center Y.Ring} (m : z.1 ∈ Y.all.sec (T.deg u)) : scalar ρ z ∈ T.near a u := near_diagonal (steady_mem m)

theorem on_scalar (z m i) : T.on L a v w (scalar ρ z) m i = act L _ _ (Y.steady z) (m i) := by
  rw [on_apply, show scalar ρ z = .diagonal fun _ => Y.steady z from rfl, Fintype.sum_eq_single i fun j n => by
    rw [Matrix.diagonal_apply_ne' _ n]; simpa using act_sum L (α := Empty) (b := a i + T.deg w) (s := 0) nofun (m j), Matrix.diagonal_apply_eq]

variable (T a)

def Steps (u : ℝ × ℝ) : Prop := ∃ z : Subring.center Y.Ring, z.1 ∈ Y.all.sec (T.deg u) ∧
  ∀ v ≥ 1, ∀ i m, ∃ x y, act L (a i + T.deg v) (a i + T.deg (v + u)) (Y.steady 1) x + act L (a i + T.deg v) _ (Y.steady z) y = m

def IsKept (N : ∀ v, Submodule Y.flat.Cᵐᵒᵖ (T.Rows L a v)) : Prop :=
  ∀ ⦃v w⦄ ⦃z : Subring.center Y.Ring⦄, z.1 ∈ Y.all.sec (T.deg (w - v)) → (N v).map (T.on L a v w (scalar ρ z)) ≤ N w

variable {T L a} {N : ∀ v, Submodule Y.flat.Cᵐᵒᵖ (T.Rows L a v)}

theorem Steps.le (h : T.Steps L a u) (k : T.IsKept L a N) (p : 0 ≤ u) (t : ℕ → ℝ × ℝ) (e : ∀ m n, t (m + n) = t m + n • u) (one : 1 ≤ t 1) {m n} (m0 : 0 < m) (n0 : 0 < n) :
    (Rk ⊤ (N (t (m + n)))).toReal ≤ (Rk ⊤ (N (t m))).toReal + (Rk ⊤ (N (t n))).toReal := by
  obtain ⟨z, mem, onto⟩ := h
  replace onto (v) (l : 1 ≤ v) : (T.on L a v (v + u) (scalar ρ 1)).range ⊔ (T.on L a v (v + u) (scalar ρ z)).range = ⊤ := top_unique fun m _ => by
    choose x y e using fun i => onto v l i (m i)
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, funext fun i => by rw [Pi.add_apply, on_scalar, on_scalar]; exact e i⟩
  have pow {j a b} (l : a + j ≤ b) : (z ^ j).1 ∈ Y.all.sec (T.deg (t b - t a)) := by
    obtain ⟨c, rfl⟩ := exists_add_of_le l
    refine Y.sec_le (T.mono (v := j • u) (w := t (a + j + c) - t a) (by rw [e, e, add_assoc, add_sub_cancel_left]; exact le_add_of_nonneg_right (nsmul_nonneg p c))) ?_
    clear l; induction j with
    | zero => rw [pow_zero]; exact Y.all.one (T.nonneg (zero_nsmul u).ge)
    | succ j ih => rw [succ_nsmul, map_add, pow_succ]; exact Y.all.mul ih mem
  have comp {i j b c d} (l : b + i ≤ c) (k : c + j ≤ d) (x) := (on_on (a := a) L (near_scalar (pow l)) (near_scalar (pow k)) x).trans (by rw [← map_mul, ← pow_add])
  have all (b) : ⨆ j ≤ b, (T.on L a (t 1) (t (b + 1)) (scalar ρ (z ^ j))).range = ⊤ ∨ b = 0 := by
    induction b with
    | zero => exact .inr rfl
    | succ b ih =>
    have k := onto (t (b + 1)) (by rw [add_comm, e]; exact le_add_of_le_of_nonneg one (nsmul_nonneg p b))
    rw [← one_nsmul u, ← e] at k
    have l (i) (le : i ≤ 1) : (T.on L a (t (b + 1)) (t (b + 1 + 1)) (scalar ρ (z ^ i))).range ≤ ⨆ j ≤ b + 1, (T.on L a (t 1) _ (scalar ρ (z ^ j))).range := by
      obtain ih | rfl := ih
      swap; · exact le_iSup₂_of_le i le le_rfl
      rw [← Submodule.map_top, ← ih, Submodule.map_le_iff_le_comap]
      exact iSup₂_le fun j l => by rintro _ ⟨x, rfl⟩; exact Submodule.mem_iSup_of_mem (i + j) (Submodule.mem_iSup_of_mem (by omega) ⟨x, (comp (by omega) (by omega) x).symm⟩)
    exact .inl (top_unique (k.ge.trans (sup_le (by simpa only [pow_zero] using l 0 zero_le_one) (by simpa only [pow_one] using l 1 le_rfl))))
  have small {j a b} (l : a + j ≤ b) := (Rk.mono (Submodule.map_top _).ge (k (pow l))).trans (Rk.map_le ..)
  replace all := (all (m + n - 1)).resolve_right (by omega)
  rw [show m + n - 1 + 1 = m + n by omega] at all
  refine ENNReal.toReal_le_add (le_trans (Rk.mono_left (all.ge.trans (iSup₂_le fun j l => ?_))) ((Rk_sup_le ..).trans
    (add_le_add (small (j := 0) (a := m) (b := m + n) (by omega)) (small (j := m) (a := n) (b := m + n) (by omega))))) (Rk_finite _ _) (Rk_finite _ _)
  rintro _ ⟨x, rfl⟩
  obtain lt | le := lt_or_ge j m
  · exact Submodule.mem_sup_left ⟨_, (comp (i := j) (by omega) (by omega) x).trans (by rw [zero_add])⟩
  · exact Submodule.mem_sup_right ⟨_, (comp (i := j - m) (by omega) (by omega) x).trans (by rw [Nat.add_sub_cancel' le])⟩

variable (T L a) in
def total (v : ℝ × ℝ) : ℝ := mass (⊤ : Submodule Y.flat.Cᵐᵒᵖ (T.Rows L a v))

variable (T L a) in
def Spans : Prop := T.Steps L a (1, 0) ∧ T.Steps L a (0, 1)

theorem Spans.exists_rate (h : T.Spans L a) (k : T.IsKept L a N) :
    ∃ r, Grows (fun v => T.total L a v - mass (N v)) r ∧ ∀ v, 1 ≤ v → r ≤ (T.total L a (whole v) - mass (N (whole v))) / (v.1 * v.2) := by
  simp only [total, mass_sub le_top]
  exact Yoneda.exists_rate (c := fun m n => (Rk ⊤ (N (whole (m, n)))).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (fun n p _ q _ => h.1.le k ⟨zero_le_one, le_rfl⟩ (fun m => whole (m, n)) (by simp [whole_apply]) ⟨Nat.cast_one.ge, Nat.one_le_cast.2 p⟩ q)
    fun n p _ q _ => h.2.le k ⟨le_rfl, zero_le_one⟩ (fun m => whole (n, m)) (by simp [whole_apply]) ⟨Nat.one_le_cast.2 p, Nat.cast_one.ge⟩ q

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
