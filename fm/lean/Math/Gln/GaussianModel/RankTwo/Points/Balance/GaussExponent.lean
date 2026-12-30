import Gln.GaussianModel.RankTwo.Points.Balance.LatticeDegree
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology Equiv
open GaussianFoundations.Laurent (Op opsOf)
open scoped BigOperators

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {Y Y' Z : K.Mod Unit} {a a' b b' d d' h k l m u : ℝ}

namespace Net
variable (x : Net K P) {r : x.ρ} {s s₀ s₁ : Finset x.ρ} {t t₀ t₁ : Finset x.γ}

def area (Y Z : K.Mod Unit) : ℝ := x.ρ.ε * (x.γ.ε / x.μ * len Y Z)

theorem area_swap : x.swap.area Y Z = x.area Y Z := by simp only [area]; ring

theorem le_window (a : ∀ z, On x.sitesᶜ (A z)) (d : Disjoint t₀ t₁) (i₀ : t₀ ⊆ t) (i₁ : t₁ ⊆ t) (m : x.γ.mass t₀ ≤ u) (y : Lies x.sitesᶜ Y)
    (z : Lies x.sitesᶜ Z) (l : Y' ≤ Y) (v : Y ≲ Z) : x.rowLen A (twist u Y) Z r t₁ - x.rowLen A Y' Z r t + x.rowLen A Y' Z r t₀ ≤
      x.γ.ε / x.μ * len (x.times t₀ u Y) (Y' ⊔ x.row A Z r t) := by
  have := x.times_le m y; have := x.le_row A Z r t
  have h := len_triangle (x.times t₀ u Y) (x.row A Z r t ⊔ Y' ⊓ x.row A Z r t₀) (x.row A Z r t)
  rw [len_sup', ← sup_inf_assoc_of_le _ (x.row_mono le_rfl i₀), len_inf_of_le (x.times_le_row m y), sup_comm] at h
  have := (x.shift a d i₁ m y z).trans (mul_le_mul_of_nonneg_left h x.unit_pos.le)
  rw [x.rowLen_split (Y := Y') (le_refl Z) i₀]; unfold rowLen at *; linarith

theorem add_rows (T : x.ρ → K.Mod Unit) (h : ∀ r, twist k Y ⊔ sub (univ.inf (x.cone.ker r)) ≤ T r) (d : Disjoint s₀ s₁) (i₀ : s₀ ⊆ s) (i₁ : s₁ ⊆ s)
    (m : x.γ.mass t ≤ u) (n : x.ρ.mass s ≤ 2 * u - 20 * k) (e : x.ρ.ε ≤ k ∧ x.γ.ε ≤ k) (y : Lies x.sitesᶜ Y) :
    len Y (s₀.inf T) + ∑ r ∈ s₁, len (x.times t u Y) (T r) ≤ len Y (s.inf T) := by
  have v (r) : Y ≲ T r := ⟨k, le_sup_left.trans (h r)⟩
  refine le_trans ?_ (len_mono_right Y (le_inf (inf_mono i₀) (inf_mono i₁)) (by simp [v]))
  rw [len_inf_eq _ _ _ (by simp [v])]
  refine add_le_add_right (sum_le_len _ (fun r => inf_le_left.trans_within (v r)) fun r i => ?_) _
  obtain ⟨f, F, near⟩ := x.cone.rows m k e.1 e.2 s n r (i₁ i)
  have key (r') (j : r' ∈ s) : opImage (f - if r' = r then x.cone.eqn ∅ t u else 0) Y ≤ T r' := by
    have o : On x.sites (f - if r' = r then x.cone.eqn ∅ t u else 0).graph :=
      (opsOf (On x.sites)).sub_mem F.on (by split_ifs; exacts [(x.isFunction m).on, Subring.zero_mem _])
    have := x.cone.on_ker r'
    rw [opImage_eq_mul (by sites)]
    exact le_trans (by simpa using mul_le_sup (near r' j) y (lies_opImage o)) (h r')
  have zero (r') (j : r' ∈ s) (n : r' ≠ r) : opImage f Y ≤ T r' := by simpa [n] using key r' j
  refine ⟨opImage f Y, le_inf (x.image_le y F) (Finset.le_inf fun r' j => zero r' (i₀ j) (d.forall_ne_finset j i)),
    opImage_le_iff.2 fun a j => ?_, fun r' j => zero r' (i₁ j)⟩
  exact Lin.Sub.mem_sup.2 ⟨_, mem_opImage.2 ⟨a, j, rfl⟩, _, neg_mem (opImage_le_iff.1 (key r (i₁ i)) a j), by simp⟩

theorem area_le (a : ∀ z, On x.sitesᶜ (A z)) (i : t₀ ⊆ t) (n : x.γ.mass t₀ ≤ m) (y : Lies x.sitesᶜ Y) (p : 0 ≤ k) :
    x.area Y (twist k Y ⊔ x.van A (twist (m + k) Y) s t) ≤
      x.γ.ε * ∑ c ∈ t₀, (x.swap.rowLen A Y (twist (m + k) Y) c s - x.swap.rowLen A Y (twist m Y) c s) +
      x.ρ.ε * ∑ r ∈ s, (x.rowLen A Y (twist (m + k) Y) r t - x.rowLen A Y (twist m Y) r t - x.total (gap A Y (twist k Y)) r t₀) := by
  have l : twist (m + k) Y ≤ twist m Y := twist_le_twist (by linarith) le_rfl
  have v (s t) : Y ≲ x.van A (twist (m + k) Y) s t := ⟨_, x.le_van ..⟩
  have e := len_twist k Y (x.van A (twist m Y) s t) ⟨_, x.le_van ..⟩
  rw [twist_van, twist_twist, add_comm] at e
  have e₁ := len_eq_of_le_left (twist_le Y p) _ (v s t)
  have e₂ := len_eq_of_le_right Y (x.van_mono l subset_rfl subset_rfl) (v s t)
  set U := Y ⊓ x.van A (twist m Y) s t
  have u : U ≤ Y := inf_le_left
  have e₃ := len_eq_of_le_right U (x.van_mono le_rfl subset_rfl i) (u.trans_within (v s t))
  have sum (x : Net K P) (s t U) (u : U ≤ Y) : x.area U (x.van A (twist (m + k) Y) s t) ≤ x.ρ.ε * ∑ r ∈ s, x.rowLen A U (twist (m + k) Y) r t := by
    have := x.ρ.pos; have := x.unit_pos
    simp only [area, rowLen, ← mul_sum]; gcongr; exact len_finsetInf_le _ _ _ fun _ _ => u.trans_within ⟨_, x.le_row ..⟩
  calc _ = x.swap.area U (x.swap.van A (twist (m + k) Y) t₀ s) + x.area (U ⊓ x.van A (twist (m + k) Y) s t₀) (x.van A (twist (m + k) Y) s t) := by
        rw [area_swap, van_swap]; simp only [area, ← mul_add]; congr 2; linarith
    _ ≤ _ := by
      refine add_le_add ((sum _ _ _ _ u).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun c j => ?_) x.γ.pos.le))
        ((sum _ _ _ _ (inf_le_left.trans u)).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun r j => ?_) x.ρ.pos.le))
      · rw [x.swap.rowLen_split (Y := Y) l subset_rfl, add_sub_cancel_left]
        exact x.swap.rowLen_mono (inf_le_inf_left _ ((x.van_swap ..).ge.trans (inf_le (i j)))) le_rfl subset_rfl
      · have := x.newton (r := r) a i n le_rfl l y (by sites)
        rw [show gap A (twist m Y) (twist (m + k) Y) = gap A Y (twist k Y) by rw [← twist_twist, gap_twist]] at this
        linarith [x.rowLen_mono (A := A) (r := r) (Y' := U ⊓ x.van A (twist (m + k) Y) s t₀)
          (Y := Y ⊓ x.row A (twist m Y) r t ⊓ x.row A (twist (m + k) Y) r t₀) (inf_le_inf (inf_le_inf_left _ (inf_le j)) (inf_le j))
          (le_refl (twist (m + k) Y)) (subset_refl t)]

end Net

def Row.window (A : P → K.Sub Unit) (Y Y' Z : K.Mod Unit) (u m : ℝ) (y : Row K P) : ℝ :=
  y.len A (twist u Y) Z u (m - u) - y.len A Y' Z 0 m + y.len A Y' Z 0 u

@[fun_prop] theorem Row.bdd_window (v : Y ≲ Z) (l : Y' ≲ Y) (b : Y ≲ ball 0) : Bdd (Row.window A Y Y' Z u m) := by
  unfold window; fun_prop (disch := within)

variable (K P) in
abbrev Sheet := Σ x : Net K P, Perm x.ρ × Perm x.γ

def Sheet.rows (f : Row K P → ℝ) (b h : ℝ) (y : Sheet K P) : ℝ := y.1.ρ.ε * ∑ r ∈ seg y.2.1 b h, f ⟨y.1, r, y.2.2⟩

def Sheet.columns (f : Row K P → ℝ) (b h : ℝ) (y : Sheet K P) : ℝ := Sheet.rows f b h ⟨y.1.swap, y.2.2, y.2.1⟩

@[fun_prop] theorem Sheet.bdd_rows {f : Row K P → ℝ} (d : Bdd f) : Bdd (Sheet.rows f b h) :=
  let ⟨_, p, h⟩ := d.exists_pos
  ⟨_, fun _ => abs_sum_seg_le _ p.le fun _ => h _⟩

@[fun_prop] theorem Sheet.bdd_columns {f : Row K P → ℝ} (d : Bdd f) : Bdd (Sheet.columns f b h) := (bdd_rows d).comp _

theorem Net.sum_window_le (x : Net K P) (σ π) (n : ℕ) {s t} (a : ∀ z, On x.sitesᶜ (A z)) (y : Lies x.sitesᶜ Y) (z : Lies x.sitesᶜ Z) (le : Y' ≤ Y)
    (ge : twist k Y ≤ Y') (v : Y ≲ Z) (e : x.ρ.ε ≤ k ∧ x.γ.ε ≤ k) (p : 10 * k ≤ l) 
    (long : 4 * ((n + 1) * l) ≤ x.ρ.mass univ ∧ 4 * ((n + 1) * l) ≤ x.γ.mass univ)
    (i : seg σ 0 (n * (2 * l)) ⊆ s) (j : seg π 0 ((n + 1) * l) ⊆ t) :
    ∑ j ∈ range n, Sheet.rows (Row.window A Y Y' Z ((j + 2) * l) ((n + 1) * l)) (j * (2 * l)) (2 * l) ⟨x, σ, π⟩ ≤ x.area Y (Y' ⊔ x.van A Z s t) := by
  have ρ := x.ρ.pos; have γ := x.unit_pos
  have pos : 0 < l := by linarith
  let T (r) := Y' ⊔ x.row A Z r (seg π 0 ((n + 1) * l))
  have step (N) (h : N ≤ n) : ∑ j ∈ range N, Sheet.rows (Row.window A Y Y' Z ((j + 2) * l) ((n + 1) * l)) (j * (2 * l)) (2 * l) ⟨x, σ, π⟩ ≤
      x.area Y ((seg σ 0 (N * (2 * l))).inf T) := by
    induction N with
    | zero => exact mul_nonneg ρ.le (mul_nonneg γ.le (len_nonneg ..))
    | succ N ih =>
      have : 0 ≤ N * l := by positivity
      have : (N + 1) * l ≤ n * l := by gcongr; exact_mod_cast h
      have add := x.add_rows (t := seg π 0 ((N + 2) * l)) T (fun r => sup_le_sup ge (Finset.le_inf fun c _ =>
        le_sup_of_le_right (sub_le_sub_iff_le.2 (inf_le (mem_univ c))))) (disjoint_seg σ (b := N * (2 * l)) (h := 2 * l) (by linarith))
        (seg_subset σ _ _ ((N + 1) * (2 * l))) (seg_subset σ _ _ _) (mass_seg_le π 0) ((mass_seg_le σ 0).trans (by linarith)) e y
      rw [sum_range_succ]; push_cast
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left add γ.le) ρ.le)
      rw [mul_add, mul_add, mul_sum]
      exact add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => x.le_window a
        (disjoint_seg π (b := (N + 2) * l) (h := (n + 1) * l - (N + 2) * l) (by linarith)) (seg_subset π _ _ ((n + 1) * l)) (seg_subset π _ _ _)
        (mass_seg_le π 0) y z le v) ρ.le)
  refine (step n le_rfl).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ γ.le) ρ.le)
  exact len_mono_right _ (Finset.le_inf fun r h => sup_le_sup_left ((inf_le (i h)).trans (x.row_mono le_rfl j)) _) (v.trans_le (le_sup_of_le_right (x.le_van ..)))

theorem le_of_triangle {e c : ℝ} (h : ∀ n : ℕ, ∑ j ∈ range n, 2 * ((n + 1 - (j + 2)) * e) ≤ (n + 1) ^ 2 * c) : e ≤ c := by
  have s (x : ℝ) (n : ℕ) : ∑ j ∈ range n, 2 * ((x - (j + 2)) * e) = n * (2 * x - n - 3) * e := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have t := ((by fun_prop : Continuous fun x : ℝ => (1 - x) * (1 - 2 * x) * e).tendsto' 0 e (by simp)).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_tendsto' t fun n => le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h n)) (by positivity)
  rw [s, Function.comp]; field_simp; ring

namespace Nets
variable (𝒩 : Nets K w)

def sheet : Weight (Sheet K P) := pick 𝒩.E _

theorem sheet_apply (f) : 𝒩.sheet f = 𝒩.E fun x => 𝔼 σ, 𝔼 π, f ⟨x, σ, π⟩ := 𝒩.E.congr fun _ => by rw [← univ_product_univ, expect_product]

theorem sheet_rows {f : Row K P → ℝ} (d : Bdd f) (p : 0 ≤ h) : 𝒩.sheet (Sheet.rows f b h) = h * 𝒩.line f := by
  rw [sheet_apply, line_apply, ← 𝒩.mean_mass_mul (b := b) (bdd_expect (bdd_expect (d.comp _))) p]
  refine 𝒩.E.congr fun x => ?_
  rw [expect_comm]; simp only [Sheet.rows]
  rw [expect_congr rfl fun π _ => expect_sum_seg (fun r => f ⟨x, r, π⟩) b h, ← mul_expect, expect_comm]

theorem sheet_columns {f : Row K P → ℝ} (d : Bdd f) (p : 0 ≤ h) : 𝒩.sheet (Sheet.columns f b h) = h * 𝒩.swap.line f := by
  rw [← 𝒩.swap.sheet_rows (b := b) d p, sheet_apply, sheet_apply]; exact 𝒩.E.congr fun _ => expect_comm ..

variable {𝒩}

theorem HasDeg.scale (h : 𝒩.HasDeg A Y d) (p : 0 ≤ a) : Tendsto (fun l => 𝒩.surplus A Y (a * l) (a * l) / l) atTop (𝓝 (a * d)) := by
  rcases p.eq_or_lt with rfl | p
  · simpa using tendsto_const_nhds.div_atTop tendsto_id
  · exact ((h.comp (tendsto_id.const_mul_atTop p)).const_mul a).congr fun l => by simp [← mul_div_assoc, mul_div_mul_left _ _ p.ne']

variable [HasLim A] (i : Y ≲ ball 0)
include i

theorem HasDeg.tendsto_layer (h : 𝒩.HasDeg A Y d) (k : ℝ) :
    Tendsto (fun m => (𝒩.len A Y (twist (m + k) Y) (4 * m) - 𝒩.len A Y (twist m Y) (4 * m)) / m) atTop (𝓝 (k * w.share A (span Y))) := by
  have one (c : ℝ) : Tendsto (fun m : ℝ => (m + c) / m) atTop (𝓝 1) :=
    (by simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).const_add 1 : Tendsto (fun m : ℝ => 1 + c / m) atTop (𝓝 1)).congr'
      ((eventually_gt_atTop 0).mono fun m _ => by field_simp)
  have t (c : ℝ) : Tendsto (fun m => 𝒩.surplus A Y (m + c) (4 * m) / m) atTop (𝓝 (d * 1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((h.comp (tendsto_atTop_add_const_right _ c tendsto_id)).mul (one c)) ((one c).const_mul d) ?_ ?_
    all_goals filter_upwards [eventually_gt_atTop c, eventually_gt_atTop (-c)] with m a b; have p : 0 < m + c := by linarith
    · exact (div_mul_div_cancel₀ p.ne').trans_le (div_le_div_of_nonneg_right (𝒩.surplus_mono i _ p.le (by dsimp; linarith)) (by linarith))
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 (h.degLE i le_rfl _ p.le _ (by linarith))) (by linarith)
  convert ((t k).sub (t 0)).add ((one (k / 2)).const_mul (k * w.share A (span Y))) using 2
  · simp only [surplus, add_zero]; ring
  · ring

theorem exists_upper (r : 𝒩.HasDeg A Y b) (c : 𝒩.swap.HasDeg A Y a) (p : 0 ≤ k) : ∃ U : ℝ → Sheet K P → ℝ, (∀ m, Bdd (U m)) ∧
    (∀ n : ℕ, Tendsto (fun l => 𝒩.sheet (U ((n + 1) * l)) / l ^ 2) atTop (𝓝 ((n + 1) ^ 2 * (k * w.share A (span Y))))) ∧ ∀ m ≥ 0,
      ∀ᶠ x in 𝒩.E.ae, ∀ σ π, x.area Y (twist k Y ⊔ x.van A (twist (m + k) Y) (seg σ 0 (4 * m)) (seg π 0 (4 * m))) ≤ U m ⟨x, σ, π⟩ := by
  let f (m) (y : Row K P) := y.len A Y (twist (m + k) Y) 0 (4 * m) - y.len A Y (twist m Y) 0 (4 * m)
  have d (m) : Bdd (f m) := by unfold f; fun_prop (disch := within)
  have g := bdd_gap (A := A) (within_twist k Y)
  refine ⟨fun m y => y.columns (f m) 0 m + y.rows (fun y => f m y - y.total (gap A Y (twist k Y)) 0 m) 0 (4 * m), fun m => ?_, fun n => ?_, fun m q => ?_⟩
  · exact (Sheet.bdd_columns (d m)).add (Sheet.bdd_rows ((d m).sub (Row.bdd_total g)))
  · have := (c.tendsto_layer i k).add (((r.tendsto_layer i k).sub_const (k * w.share A (span Y))).const_mul 4)
    rw [sub_self, mul_zero, add_zero] at this
    refine ((this.comp (tendsto_id.const_mul_atTop n.cast_add_one_pos)).const_mul _).congr' ((eventually_gt_atTop 0).mono fun l q => ?_)
    have : 0 ≤ (n + 1) * l := by positivity
    simp only [Weight.map_add]
    rw [𝒩.sheet_columns (d _) this, 𝒩.sheet_rows ((d _).sub (Row.bdd_total g)) (by positivity)]
    simp only [f, Weight.map_sub, line_len, 𝒩.line_total g this, mean_gap_self p i, Function.comp, id]; field_simp
  · filter_upwards [𝒩.on A, 𝒩.lies Y] with x a y σ π using x.area_le a (seg_subset π 0 m (4 * m)) (mass_seg_le π 0) y p

theorem tendsto_window (h : 𝒩.HasDeg A Y d) (h' : 𝒩.HasDeg A Y' d') (le : Y' ≤ Y) {Z : ℝ → K.Mod Unit} (v : ∀ l, Y ≲ Z l)
    (z : ∀ l, Z l ≤ twist (m * l) Y') (p : 0 ≤ u) (q : u ≤ m) :
    Tendsto (fun l => 𝒩.line (Row.window A Y Y' (Z l) (u * l) (m * l)) / l) atTop (𝓝 ((m - u) * (d - d' + w (gap A Y Y')))) := by
  have := (((h.scale (sub_nonneg.2 q)).sub (h'.scale (p.trans q))).add (h'.scale p)).add_const ((m - u) * w (gap A Y Y'))
  rw [show (m - u) * d - m * d' + u * d' + (m - u) * w (gap A Y Y') = (m - u) * (d - d' + w (gap A Y Y')) by ring] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun l pos => ?_)
  have v := v l; have z := z l
  have p : 0 ≤ u * l := by positivity
  have q : u * l ≤ m * l := by gcongr
  have z' := z.trans (twist_le_twist q le_rfl)
  have e := mean_gap_add (w := w) (A := A) (z'.trans (twist_le_twist_iff.2 le)) (twist_le Y p)
  rw [mean_gap_add (z'.trans (twist_le Y' p)) le, mean_gap_self p] at e
  unfold Row.window; simp only [Weight.map_add, Weight.map_sub, line_len]
  rw [𝒩.len_eq (by within) z (p.trans q), 𝒩.len_eq (by within) z' p,
    𝒩.len_eq (by within) (by simpa [twist_twist] using z.trans (twist_le_twist_iff.2 le)) (sub_nonneg.2 q), surplus_twist, span_twist,
    le_antisymm le.within.span_le (by within : Y ≲ Y').span_le, ← sub_mul, ← sub_eq_of_eq_add' e]
  field_simp; ring

omit i [HasLim A] in
theorem tendsto_batch {f : ℝ → ℝ} (h : Tendsto (fun l => f l / l) atTop (𝓝 d)) : Tendsto (fun l => 2 * l * f l / l ^ 2) atTop (𝓝 (2 * d)) :=
  (h.const_mul 2).congr' ((eventually_gt_atTop 0).mono fun l _ => by field_simp)

theorem type_le (r : 𝒩.HasDeg A Y b) (c : 𝒩.swap.HasDeg A Y a) (r' : 𝒩.HasDeg A Y' b') (c' : 𝒩.swap.HasDeg A Y' a') (le : Y' ≤ Y) (v : Y ≲ Y') :
    a' - b' ≤ a - b := by
  obtain ⟨k, p, ge⟩ := v.exists_pos
  obtain ⟨U, bdd, lim, up⟩ := exists_upper i r c p.le
  have e := mean_gap_add (w := w) (A := A) ge le
  rw [mean_gap_self p.le] at e
  suffices b - b' + w (gap A Y Y') + (a' - a + w (gap A Y' (twist k Y))) ≤ k * w.share A (span Y) by linarith
  refine le_of_triangle fun n => ?_
  have q {j} (h : j ∈ range n) : (j + 2 : ℝ) ≤ n + 1 := by norm_cast; grind
  have t := tendsto_finsetSum (range n) fun j h => tendsto_batch <| ((tendsto_window i r r' le (Z := fun l => twist ((n + 1) * l + k) Y)
    (fun _ => within_twist ..) (fun _ => by rwa [← twist_twist, twist_le_twist_iff]) (by positivity) (q h)).add
    (tendsto_window (by within) c' ((𝒩.swap.hasDeg_twist (u := k)).2 c) ge (Z := fun l => twist ((n + 1) * l + k) Y) (fun _ => by within)
      (fun _ => by rw [twist_twist]) (by positivity) (q h))).congr fun _ => (add_div ..).symm
  simp only [← mul_add, ← sum_div] at t
  refine le_of_tendsto_of_tendsto t (lim n) ((eventually_ge_atTop (10 * k)).mono fun l h => div_le_div_of_nonneg_right ?_ (sq_nonneg l))
  have pos : 0 < l := by linarith
  have : 0 ≤ n * l := by positivity
  have d (j : ℕ) : Bdd (Row.window A Y Y' (twist ((n + 1) * l + k) Y) ((j + 2) * l) ((n + 1) * l)) := by fun_prop (disch := within)
  have d' (j : ℕ) : Bdd (Row.window A Y' (twist k Y) (twist ((n + 1) * l + k) Y) ((j + 2) * l) ((n + 1) * l)) := by fun_prop (disch := within)
  refine le_of_eq_of_le ?_ (pick_mono 𝒩.E ?_ ((Bdd.sum (range n) fun j : ℕ => Sheet.bdd_rows (b := j * (2 * l)) (h := 2 * l) (d j)).add
    (.sum (range n) fun j : ℕ => Sheet.bdd_columns (b := j * (2 * l)) (h := 2 * l) (d' j))) (bdd _))
  · change _ = 𝒩.sheet _
    have : 0 ≤ 2 * l := by positivity
    simp only [Weight.map_add, Weight.map_sum, 𝒩.sheet_rows (d _) this, 𝒩.sheet_columns (d' _) this, mul_add, sum_add_distrib]
  filter_upwards [up ((n + 1) * l) (by positivity), 𝒩.on A, 𝒩.lies Y, 𝒩.lies Y', 𝒩.fine p, 𝒩.long (4 * ((n + 1) * l))] with x up a y y' e long ⟨σ, π⟩
  refine (add_le_add (x.sum_window_le σ π n a y (by sites) le ge (by within) e h long (seg_subset σ 0 _ (4 * ((n + 1) * l))) (seg_subset π 0 _ (4 * ((n + 1) * l))))
    (x.swap.sum_window_le π σ n a y' (lies_twist.2 y) ge (twist_le_twist_iff.2 le) (by within) e.symm h long.symm
      (seg_subset π 0 _ (4 * ((n + 1) * l))) (seg_subset σ 0 _ (4 * ((n + 1) * l))))).trans (le_of_eq_of_le ?_ (up σ π))
  rw [x.area_swap, x.van_swap]; simp only [Net.area, ← mul_add]
  rw [len_eq_of_le_left le (twist k Y ⊔ _) ⟨k, le_sup_left⟩, ← sup_assoc, sup_eq_left.2 ge]

theorem type_eq (r : 𝒩.HasDeg A Y b) (c : 𝒩.swap.HasDeg A Y a) (r' : 𝒩.HasDeg A Y' b') (c' : 𝒩.swap.HasDeg A Y' a') (le : Y' ≤ Y) (v : Y ≲ Y') :
    a' - b' = a - b := by linarith [type_le i r c r' c' le v, type_le (𝒩 := 𝒩.swap) i c r c' r' le v]

theorem degLE_swap (le : Y' ≤ Y) (v : Y ≲ Y') (c : 𝒩.swap.ElementaryDivisorCountLE A Y a) (r : 𝒩.ElementaryDivisorCountLE A Y' b) (low : ∀ d, 𝒩.ElementaryDivisorCountLE A Y d → b' ≤ d) :
    𝒩.swap.ElementaryDivisorCountLE A Y' (a + b - b') := by
  obtain ⟨k, -, ge⟩ := v.exists_pos
  obtain ⟨_, _, c₀⟩ := c.exists_hasDeg i
  obtain ⟨_, -, c₁⟩ := c.exists_of_le i le v
  obtain ⟨_, _, r₁⟩ := r.exists_hasDeg (by within)
  obtain ⟨_, -, r₀⟩ := r.exists_of_le (by within) ge (by within)
  rw [hasDeg_twist] at r₀
  exact c₁.degLE (by within) (by linarith [type_le i r₀ c₀ r₁ c₁ le v, low _ (r₀.degLE i le_rfl)])

end Nets
end RankTwoForms.Points.Balance
