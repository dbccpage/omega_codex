import Gln.GaussianModel.SteinbergForms.Descent.Kernels.MultiAffine
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.GenericRank

noncomputable section
namespace SteinbergForms.Descent.Kernel.Seq
open GaussianFoundations Filter Function Topology

variable {Ω : Lin} [Tensor Ω] {Λ : Type} [DecidableEq Λ] {K : ℕ → Kernel Ω Empty Λ} {p : (Λ → ℝ) → ℝ} {deg : (Λ → ℝ) → ℤ}
  {a b c : ℕ → ℤ} {j j' : ℕ → Λ → ℤ} {u u' : Λ → ℝ} {l : Λ} {n : ℤ} {A B C r : ℝ}

def SequenceTendsTo (a : ℕ → ℤ) (A : ℝ) : Prop := Tendsto (fun v : ℕ => (a v : ℝ) / v) atTop (𝓝 A)

def KernelSequenceCondition (j : ℕ → Λ → ℤ) (u : Λ → ℝ) : Prop := ∀ l, SequenceTendsTo (j · l) (u l)

def fl (u : Λ → ℝ) (v : ℕ) (l : Λ) : ℤ := ⌊u l * v⌋

theorem to_floor (A : ℝ) : SequenceTendsTo (fun v => ⌊A * v⌋) A := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun v : ℕ => A - (v : ℝ)⁻¹)
    (by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub A) tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with v h <;> field_simp
  exacts [(Int.sub_one_lt_floor _).le, Int.floor_le _]

theorem kernelSequenceCondition_fl (u : Λ → ℝ) : KernelSequenceCondition (fl u) u := fun _ => to_floor _

theorem floorMul_update (u : Λ → ℝ) (l A) : fl (update u l A) = fun v => update (fl u v) l ⌊A * v⌋ := by ext v k; by_cases e : k = l <;> simp [fl, e]

theorem SequenceTendsTo.add (h : SequenceTendsTo a A) (k : SequenceTendsTo b B) : SequenceTendsTo (fun v => a v + b v) (A + B) := by simpa [SequenceTendsTo, add_div] using Tendsto.add h k

theorem SequenceTendsTo.sub (h : SequenceTendsTo a A) (k : SequenceTendsTo b B) : SequenceTendsTo (fun v => a v - b v) (A - B) := by simpa [SequenceTendsTo, sub_div] using Tendsto.sub h k

theorem SequenceTendsTo.lt (h : SequenceTendsTo a A) (k : SequenceTendsTo b B) (e : A < B) : ∀ᶠ v in atTop, a v < b v := by
  filter_upwards [Tendsto.eventually_lt h k e, eventually_gt_atTop 0] with v h z
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).1 h

theorem KernelSequenceCondition.update (h : KernelSequenceCondition j u) (l) (k : SequenceTendsTo a A) : KernelSequenceCondition (fun v => update (j v) l (a v)) (update u l A) := fun m => by by_cases e : m = l <;> simp [e, k, h m]

theorem tendsto_gap {f : ℕ → ℤ → ℝ} {x y z} (p : SequenceTendsTo a A) (q : SequenceTendsTo b B) (r : SequenceTendsTo c C) (p' : Tendsto (fun v => f v (a v)) atTop (𝓝 x))
    (q' : Tendsto (fun v => f v (b v)) atTop (𝓝 y)) (r' : Tendsto (fun v => f v (c v)) atTop (𝓝 z)) :
    Tendsto (fun v => gap (f v) (a v) (b v) (c v) / v) atTop (𝓝 ((C - B) * x + (B - A) * z - (C - A) * y)) :=
  ((((Tendsto.sub r q).mul p').add ((Tendsto.sub q p).mul r')).sub ((Tendsto.sub r p).mul q')).congr fun v => by unfold gap; ring

variable (K) in
def Windows : Prop := ∀ ⦃j j' u u'⦄, KernelSequenceCondition j u → KernelSequenceCondition j' u' → ∀ᶠ v in atTop, ∀ i, j v ≤ i → i ≤ j' v → ∀ l, (K v).Exact i l

theorem Windows.triple (w : Windows K) (h : KernelSequenceCondition j u) (l) (p : SequenceTendsTo a A) (q : SequenceTendsTo c C) :
    ∀ᶠ v in atTop, ∀ b, a v ≤ b → b ≤ c v → ((K v).spaces Unit).Triple (j v) l (a v) b (c v) :=
  (w (h.update l p) (h.update l q)).mono fun _ h _ x y => ⟨x, y, fun _ x y => (h _ (update_mono x) (update_mono y.le) l).spaces⟩

abbrev cx (K : Kernel Ω Empty Λ) (j : Λ → ℤ) : Cx Ω Unit := (K.spaces Unit).twist j

variable (K j n r) in
structure Sharp : Prop where
  main : Tendsto (fun v => (cx (K v) (j v)).h n ()) atTop (𝓝 r)
  size : Tendsto (fun v => (cx (K v) (j v)).size ()) atTop (𝓝 r)

theorem hasSum_h (E : Cx Ω Unit) (f : ℤ → ℝ) : HasSum (fun n => f n * E.h n ()) (∑ᶠ n, f n * E.h n ()) := by
  rw [finsum_eq_sum _ ((E.finite_h ()).subset (support_mul_subset_right ..))]; exact hasSum_sum_of_ne_finset_zero (by simp; tauto)

theorem h_add_le (E : Cx Ω Unit) {m} (e : n ≠ m) : E.h n () + E.h m () ≤ E.size () := by
  simpa [e, Cx.size] using sum_le_hasSum {n, m} (fun _ _ => by simpa using Cx.h_nonneg ..) (hasSum_h E 1)

theorem euler_near (E : Cx Ω Unit) (n : ℤ) : |E.euler () - (-1) ^ n * E.h n ()| ≤ E.size () - E.h n () := by
  have := ((hasSum_h E ((-1) ^ ·)).update n 0).norm_le_of_bounded ((hasSum_h E 1).update n 0) fun m => by
    by_cases e : m = n <;> simp [e, abs_of_nonneg, Cx.h_nonneg]
  simpa [Cx.size, Cx.euler, neg_add_eq_sub] using this

theorem abs_eq_sign (h : 0 ≤ (-1) ^ n * r) : |r| = (-1) ^ n * r := by simpa using abs_of_nonneg h

@[simp] theorem sign_sign (n : ℤ) (r : ℝ) : (-1) ^ n * ((-1) ^ n * r) = r := by simp [← mul_assoc, ← mul_zpow]

namespace Sharp
variable (h : Sharp K j n r)
include h

theorem any (m) : Tendsto (fun v => (cx (K v) (j v)).h m ()) atTop (𝓝 (if n = m then r else 0)) := by
  split_ifs with e
  · exact e ▸ h.main
  · exact squeeze_zero (fun _ => Cx.h_nonneg ..) (fun _ => le_sub_iff_add_le'.2 (h_add_le _ e)) (by simpa using h.size.sub h.main)

theorem euler : Tendsto (fun v => (cx (K v) (j v)).euler ()) atTop (𝓝 ((-1) ^ n * r)) := by
  simpa using (squeeze_zero_norm (E := ℝ) (fun v => euler_near (cx (K v) (j v)) n) (by simpa using h.size.sub h.main)).add (h.main.const_mul ((-1 : ℝ) ^ n))

theorem nonneg : 0 ≤ r := ge_of_tendsto' h.main fun _ => Cx.h_nonneg ..

end Sharp

theorem line (h : MultiAffine p) (u l) : ∃ x y, ∀ s, p (update u l s) = x + s * y := h.line u l

theorem Windows.same (w : Windows K) (h : MultiAffine p) {D : Set ℝ} (d : Dense D)
    (t : ∀ s ∈ D, Sharp K (fl (update u l s)) (deg (update u l s)) |p (update u l s)|) (a : A ∈ D) (c : C ∈ D)
    (e : 0 < p (update u l A) * p (update u l C)) : deg (update u l C) = deg (update u l A) := by
  wlog o : A < C generalizing A C
  · obtain rfl | o := (not_lt.1 o).eq_or_lt; exacts [rfl, (this c a (by linarith) o).symm]
  obtain ⟨B, b, x, y⟩ := d.exists_between o
  simp only [floorMul_update] at t
  have g := ge_of_tendsto (b := 0) (tendsto_gap (f := fun v i => (cx (K v) (update (fl u v) l i)).h (deg (update u l B)) ()) (to_floor A) (to_floor B) (to_floor C)
    ((t A a).any _) ((t B b).any _) ((t C c).any _)) <| (w.triple (kernelSequenceCondition_fl u) l (to_floor A) (to_floor C)).mono fun v h =>
      div_nonneg ((h _ (by gcongr) (by gcongr)).cohomology ..) v.cast_nonneg
  have k : (C - A) * p (update u l B) = (C - B) * p (update u l A) + (B - A) * p (update u l C) := by
    obtain ⟨_, _, e⟩ := line h u l; simp only [e]; ring
  rw [ite_eq_left rfl] at g
  rw [← sub_pos] at x y o
  have := mul_le_mul_of_nonneg_left (le_abs_self (p (update u l B))) o.le
  have := mul_le_mul_of_nonneg_left (neg_le_abs (p (update u l B))) o.le
  obtain ⟨a, c⟩ | ⟨a, c⟩ := mul_pos_iff.1 e
  · rw [abs_of_pos a, abs_of_pos c] at g; split_ifs at g <;> first | omega | linarith [mul_pos y a, mul_pos x c]
  · rw [abs_of_neg a, abs_of_neg c] at g; split_ifs at g <;> first | omega | linarith [mul_neg_of_pos_of_neg y a, mul_neg_of_pos_of_neg x c]

variable (K p deg) in
structure Tends : Prop where
  affine : MultiAffine p
  sign (u : Λ → ℝ) : 0 ≤ (-1) ^ deg u * p u
  windows : Windows K
  sharp {j : ℕ → Λ → ℤ} {u : Λ → ℝ} : KernelSequenceCondition j u → Sharp K j (deg u) |p u|

@[simps] def Tends.table (t : Tends K p deg) : Table Λ where
  p := p
  deg := deg
  affine := t.affine
  sign := t.sign
  same {u l s} e := by simpa using t.windows.same (u := u) (l := l) (A := u l) (C := s) t.affine dense_univ (fun _ _ => t.sharp (kernelSequenceCondition_fl _)) trivial trivial (by simpa)
  falls {u l s} o e := by
    obtain ⟨B, ⟨x, y⟩, z⟩ : ∃ B ∈ Set.Ioo (u l) s, p u * p (update u l B) = 0 :=
      intermediate_value_Ioo' (f := fun s => p u * p (update u l s)) o (by obtain ⟨_, _, e⟩ := line t.affine u l; simp only [e]; fun_prop)
        ⟨e, by simpa using left_ne_zero_of_mul e.ne⟩
    have n := left_ne_zero_of_mul e.ne
    have k (s) := (t.sharp ((kernelSequenceCondition_fl u).update l (to_floor s))).any
    have a := (Tendsto.sub (to_floor s) (to_floor B)).mul (k (u l) (deg u))
    have b := (Tendsto.sub (to_floor s) (to_floor (u l))).mul (k B (deg u))
    have c := tendsto_gap (f := fun v i => (cx (K v) (update (fl u v) l i)).h (deg u - 1) ()) (to_floor (u l)) (to_floor B) (to_floor s)
      (k (u l) (deg u - 1)) (k B (deg u - 1)) (k s (deg u - 1))
    have := le_of_tendsto_of_tendsto a (b.add c) <| (t.windows.triple (kernelSequenceCondition_fl u) l (to_floor (u l)) (to_floor s)).mono fun v h => by
      have := (h ⌊B * v⌋ (Int.floor_mono (by grw [x])) (Int.floor_mono (by grw [y]))).fall (deg u) ()
      linear_combination (v : ℝ)⁻¹ * this
    clear a b c k
    by_contra d
    simp [d, (mul_eq_zero.1 z).resolve_left n, show deg u ≠ deg u - 1 by omega] at this
    exact this.not_gt (mul_pos (by linarith) (abs_pos.2 n))

variable (Ω p) in
def Natural : Prop := ∃ (K : ℕ → Kernel Ω Empty Λ) (deg : _), Tends K p deg

variable [Fintype Λ] {D : Λ → Set ℝ}

theorem exists_box (d : ∀ l, Dense (D l)) {P : (Λ → ℝ) → Prop} (h : ∀ᶠ g in 𝓝 u, P g) :
    ∃ a b : Λ → ℝ, (∀ l, a l ∈ D l ∧ b l ∈ D l ∧ a l < u l ∧ u l < b l) ∧ ∀ g, (∀ l, a l ≤ g l ∧ g l ≤ b l) → P g := by
  obtain ⟨r, e, h⟩ := Metric.eventually_nhds_iff.1 h
  choose a x using fun l => (d l).exists_between (sub_lt_self (u l) e)
  choose b y using fun l => (d l).exists_between (lt_add_of_pos_right (u l) e)
  exact ⟨a, b, by grind, fun g m => h ((dist_pi_lt_iff e).2 fun l => by rw [Real.dist_eq]; grind)⟩

theorem Windows.eventually_le (w : Windows K) (d : ∀ l, Dense (D l)) (f : ℕ → (Λ → ℤ) → ℝ)
    (c : ∀ v j l a b c, ((K v).spaces Unit).Triple j l a b c → 0 ≤ gap (fun i => f v (update j l i)) a b c)
    (h : ∀ᶠ g in 𝓝 u, (∀ l, g l ∈ D l) → ∀ᶠ v in atTop, f v (fl g v) < C) (t : KernelSequenceCondition j u) : ∀ᶠ v in atTop, f v (j v) < C := by
  obtain ⟨a, b, m, h⟩ := exists_box d h
  filter_upwards [w (kernelSequenceCondition_fl a) (kernelSequenceCondition_fl b), eventually_all.2 fun l => ((kernelSequenceCondition_fl a l).lt (t l) (m l).2.2.1).and ((t l).lt (kernelSequenceCondition_fl b l) (m l).2.2.2),
    eventually_all.2 fun s : Finset Λ => h (s.piecewise b a) (by grind [Finset.piecewise]) (by grind [Finset.piecewise])] with v w x y
  refine box_induction (Q := fun i => fl a v ≤ i → i ≤ fl b v → f v i < C) (fl a v) (fl b v) (fun s _ _ => ?_) (fun i l p q lo hi => ?_) _
    (fun l => (x l).1.le) fun l => (x l).2.le
  · convert y s; ext l; by_cases m : l ∈ s <;> simp [fl, m]
  have o := (x l).1.trans (x l).2
  have k {s} (p : fl a v l ≤ s) : fl a v ≤ update i l s := le_update_iff.2 ⟨p, fun k _ => lo k⟩
  have k' {s} (p : s ≤ fl b v l) : update i l s ≤ fl b v := update_le_iff.2 ⟨p, fun k _ => hi k⟩
  have c := c v i l _ _ _ ⟨lo l, hi l, fun s p q => (w _ (k p) (k' q.le) l).spaces⟩
  obtain ⟨M, z, y⟩ := exists_between (max_lt (p (k le_rfl) (k' o.le)) (q (k o.le) (k' le_rfl)))
  have lo : (fl a v l : ℝ) ≤ i l := mod_cast lo l
  have hi : (i l : ℝ) ≤ fl b v l := mod_cast hi l
  rify at o; simp only [gap, update_eq_self, max_lt_iff] at c z; nlinarith

theorem Windows.natural (w : Windows K) (h : MultiAffine p) (d : ∀ l, Dense (D l))
    (t : ∀ u, (∀ l, u l ∈ D l) → ∃ n, 0 ≤ (-1) ^ n * p u ∧ Sharp K (fl u) n |p u|) : Natural Ω p := by
  choose! deg s t using t
  suffices ∀ u, ∃ n, 0 ≤ (-1) ^ n * p u ∧ ∀ j, KernelSequenceCondition j u → Sharp K j n |p u| by choose n a b using this; exact ⟨K, n, h, a, w, b _ _⟩
  intro u
  have c := h.continuous.tendsto u
  obtain ⟨n, z, k⟩ : ∃ n, 0 ≤ (-1) ^ n * p u ∧ ∀ ε > 0, ∀ᶠ g in 𝓝 u, (∀ l, g l ∈ D l) → |p g| - (if deg g = n then |p g| else 0) < ε := by
    by_cases z : p u = 0
    · exact ⟨0, by simp [z], fun ε e => (c.abs.eventually_lt_const (u := ε) (by simpa [z])).mono (by grind)⟩
    obtain ⟨a, b, m, H⟩ := exists_box d ((c.mul_const (p u)).eventually_const_lt (mul_self_pos.2 z))
    have k {x y : ℝ} (a : 0 < x * p u) (b : 0 < y * p u) : 0 < x * y := pos_of_mul_pos_left (by linarith [mul_pos a b]) (mul_self_nonneg (p u))
    refine ⟨deg a, ?_, fun ε e => ?_⟩
    · have := H a (by grind)
      exact nonneg_of_mul_nonneg_left (by linarith [mul_nonneg (s a (m · |>.1)) this.le]) (mul_self_pos.2 (left_ne_zero_of_mul this.ne'))
    filter_upwards [eventually_all.2 fun l => ((continuous_apply l).tendsto u).eventually (Icc_mem_nhds (m l).2.2.1 (m l).2.2.2)] with g i o
    suffices deg g = deg a by simpa [this]
    refine path_induction (Q := (deg · = deg a)) a g rfl fun x l y y' e => e ▸ ?_
    simpa using w.same (u := x) (l := l) (A := x l) h (d l) (fun s m => t _ (by grind)) (by grind) (o l) (k (H _ (by grind)) (H _ (by grind)))
  refine ⟨n, z, fun j a => ?_⟩
  have o : Tendsto (fun v => (cx (K v) (j v)).size () - (cx (K v) (j v)).h n ()) atTop (𝓝 0) :=
    tendsto_order.2 ⟨fun _ e => .of_forall fun _ => e.trans_le (sub_nonneg.2 Cx.h_le_size), fun ε e =>
      w.eventually_le d (fun v j => (cx (K v) j).size () - (cx (K v) j).h n ()) (fun v j l a b c h => by have := h.le_size n (); unfold gap at *; linarith)
        ((k ε e).mono fun g h m => ((t g m).size.sub ((t g m).any n)).eventually_lt_const (h m)) a⟩
  have e (σ : ℝ) {C} (e : σ * p u < C) := w.eventually_le (C := C) d (fun v j => σ * (cx (K v) j).euler ())
    (fun v j l a b c h => by have := h.euler (); unfold gap at *; linear_combination -σ * this)
    (((c.const_mul σ).eventually_lt_const e).mono fun g h m => ((t g m).euler.const_mul σ).eventually_lt_const (by simpa [abs_eq_sign (s g m)])) a
  have e : Tendsto (fun v => (cx (K v) (j v)).euler ()) atTop (𝓝 (p u)) :=
    tendsto_order.2 ⟨fun C h => by simpa using e (-1) (C := -C) (by simpa), fun C h => by simpa using e 1 (C := C) (by simpa)⟩
  have m : Tendsto (fun v => (cx (K v) (j v)).h n ()) atTop (𝓝 |p u|) := by
    simpa [abs_eq_sign z] using (e.sub (squeeze_zero_norm (E := ℝ) (fun v => euler_near (cx (K v) (j v)) n) o)).const_mul ((-1 : ℝ) ^ n)
  exact ⟨m, by simpa using o.add m⟩

theorem exists_diagonal {β : Type} [Countable β] {P : β → ℕ → ℕ → Prop} (h : ∀ b, ∀ᶠ m in atTop, ∀ᶠ v in atTop, P b m v) :
    ∃ μ : ℕ → ℕ, ∀ b, ∀ᶠ v in atTop, P b (μ v) v := by
  classical
  obtain ⟨e, i⟩ := exists_injective_nat β
  let Q (v m : ℕ) := ∀ b, e b ≤ m → (∀ᶠ v in atTop, P b m v) → P b m v
  have q (m) : ∀ᶠ v in atTop, Q v m := ((Set.finite_le_nat m).preimage i.injOn).eventually_all.2 fun _ _ => eventually_imp_distrib_left.2 id
  refine ⟨fun v => v.findGreatest (Q v), fun b => ?_⟩
  obtain ⟨m, k⟩ := eventually_atTop.1 ((eventually_ge_atTop (e b)).and (h b))
  filter_upwards [q m, eventually_ge_atTop m] with v x y
  exact (k _ (Nat.le_findGreatest y x)).elim (Nat.findGreatest_spec y x b)

theorem KernelSequenceCondition.bounded (h : KernelSequenceCondition j u) : ∀ᶠ N : ℕ in atTop, ∀ᶠ v in atTop, fl (-N) v ≤ j v ∧ j v ≤ fl N v := by
  filter_upwards [eventually_all.2 fun l => tendsto_natCast_atTop_atTop.eventually_gt_atTop |u l|] with N k
  exact (eventually_all.2 fun l => ((kernelSequenceCondition_fl (-N) l).lt (h l) (abs_lt.1 (k l)).1).mono fun _ => le_of_lt).and
    (eventually_all.2 fun l => ((h l).lt (kernelSequenceCondition_fl N l) (abs_lt.1 (k l)).2).mono fun _ => le_of_lt)

theorem natural_of_limit {K : ℕ → ℕ → Kernel Ω Empty Λ} (w : ∀ m, Windows (K m)) (h : MultiAffine p) (d : ∀ l, Dense (D l)) (c : ∀ l, (D l).Countable)
    (t : ∀ u, (∀ l, u l ∈ D l) → ∃ n r, 0 ≤ (-1) ^ n * p u ∧ Tendsto r atTop (𝓝 |p u|) ∧ ∀ᶠ m in atTop, Sharp (K m) (fl u) n (r m)) : Natural Ω p := by
  choose! n r s a t using t
  have := (Set.countable_pi c).to_subtype
  obtain ⟨μ, H⟩ := exists_diagonal (β := ℕ ⊕ {u : Λ → ℝ | ∀ l, u l ∈ D l} × ℕ) (P := Sum.elim
    (fun N m v => ∀ i, fl (-N) v ≤ i → i ≤ fl N v → ∀ l, (K m v).Exact i l)
    fun (u, N) m v => dist ((cx (K m v) (fl u v)).h (n u) (), (cx (K m v) (fl u v)).size ()) (|p u|, |p u|) < 1 / (N + 1)) <| by
      rintro (N | ⟨⟨u, m⟩, N⟩)
      · exact .of_forall fun m => w m (kernelSequenceCondition_fl _) (kernelSequenceCondition_fl _)
      filter_upwards [t u m, Metric.tendsto_nhds.1 ((a u m).prodMk_nhds (a u m)) (1 / (N + 1)) (by positivity)] with m x y
      exact ((x.1.prodMk_nhds x.2).dist tendsto_const_nhds).eventually_lt_const y
  refine Windows.natural (K := fun v => K (μ v) v) (fun j j' u u' x y => ?_) h d fun u m => ⟨n u, s u m, ?_⟩
  · obtain ⟨N, x, y⟩ := (x.bounded.and y.bounded).exists
    filter_upwards [x, y, H (.inl N)] with v x y h i p q using h i (x.1.trans p) (q.trans y.2)
  · have := Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun N _ => H (.inr (⟨u, m⟩, N))
    exact ⟨this.fst_nhds, this.snd_nhds⟩

end SteinbergForms.Descent.Kernel.Seq
