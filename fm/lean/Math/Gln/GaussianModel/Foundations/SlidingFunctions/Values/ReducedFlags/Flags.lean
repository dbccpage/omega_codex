import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.GridRounding
import Gln.GaussianModel.Foundations.Motives.Ramps.Main
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Value
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Marks

section
universe u
variable {α : Type u} {β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {b : ℝ} {n : ℕ} {τ : ℕ → ℝ}

def Scaled (α : Type u) := α

instance : Lattice (Scaled α) := ‹Lattice α›
instance : BoundedOrder (Scaled α) := ‹BoundedOrder α›
instance : RankLattice (Scaled α) where
  rk X := rk (α := α) X / rk (⊤ : α)
  rk_bot := div_eq_zero_iff.2 (.inl (rk_bot (α := α)))
  rk_sup_add_inf X Y := by rw [← add_div, ← add_div]; exact congrArg (· / _) (rk_sup_add_inf (α := α) X Y)
  rk_strictMono X Y h := have l := rk_strictMono (α := α) h
    div_lt_div_of_pos_right l (((rk_nonneg (α := α) X).trans_lt l).trans_le (rk_le_top (α := α) Y))

theorem exists_quotient {N : α} (p : rk N < rk (⊤ : α)) : ∃ (β : Type u) (_ : Lattice β) (_ : BoundedOrder β) (_ : RankLattice β) (_ : CompleteSpace β)
    (f : Flag.Map α β), (∀ X, rk (f X) = exc X N / (rk (⊤ : α) - rk N)) ∧ ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y := by
  let s : Flag.Map (Between N ⊤) (Scaled (Between N ⊤)) := .ofScale id monotone_id rfl _ fun _ => div_eq_inv_mul ..
  refine ⟨_, _, _, _, inferInstance, Compl.emb.comp (s.comp (induce N ⊤)), fun X => (Compl.isEmb.rk_eq _).trans ?_, fun X Y => ?_⟩
  · change rk (induce N ⊤ X) / _ = _; simp [Between.rk_def, exc]
  · simp only [Map.comp_apply, (isQuot_induce le_top).sup X Y le_top le_top]; exact Compl.isEmb.sup (s _) (s _)

theorem exists_flag (X : ℕ → α) (τ : ℕ → ℝ) (n : ℕ) (p : 0 ≤ b) (l : ∀ k < n, τ k ≤ b) : ∃ V : Flag α, V.LawSupportedIn (Icc (-b) b) ∧
    ∀ t, V t = if t ≤ -b then ⊤ else ((Finset.range n).filter (t ≤ τ ·)).sup X := by
  let Y (t : ℝ) := if t ≤ -b then ⊤ else ((Finset.range n).filter (t ≤ τ ·)).sup X
  have bot (t) (k : b < t) : Y t = ⊥ := (ite_eq_right (by linarith)).trans (by simp; intro i u v; linarith [l i u])
  have anti : Antitone Y := fun s t k => by
    simp only [Y]; split_ifs; exacts [le_rfl, by linarith, le_top, Finset.sup_mono (Finset.monotone_filter_right _ fun _ _ => k.trans)]
  refine ⟨ofSteps Y (.of_bounded anti (ite_eq_left le_rfl) (bot _ (lt_add_one b))) fun t => tendsto_const_nhds.congr' ?_, lawSupportedIn_Icc_iff.2 ⟨ite_eq_left le_rfl, bot⟩, fun _ => rfl⟩
  have e (c : ℝ) : ∀ᶠ s in 𝓝[<] t, s ≤ c ↔ t ≤ c := (le_or_gt t c).elim
    (fun k => eventually_nhdsWithin_of_forall fun s m => iff_of_true (m.le.trans k) k) fun k => mem_of_superset (Ioo_mem_nhdsLT k) fun s m => iff_of_false m.1.not_ge k.not_ge
  filter_upwards [e (-b), (Finset.range n).eventually_all.2 fun k _ => e (τ k)] with s u v
  simp only [Y, u, Finset.filter_congr v]

def centre (y : Flag α) : Flag α := y.shift (-y.mean)

theorem centre_eq {y : Flag α} (h : y.mean = 0) : centre y = y := by simp [centre, h]

structure Grid (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < b
  one_le : (1 : ℝ) ≤ n
  mem (k : ℕ) : τ k ∈ Icc (-b - 2 * b / n + k * (2 * b / n)) (-b + k * (2 * b / n))

theorem Grid.le (g : Grid b n τ) (k) (l : k < n) : τ k ≤ b := by
  have := g.pos; have := g.one_le; grw [(g.mem k).2, l]; field_simp; norm_num

theorem Grid.covariance (g : Grid b n τ) (h : rk (⊤ : α) = 1) {y z : Flag α} (s : y.LawSupportedIn (Icc (-b) b)) (t : z.LawSupportedIn (Icc (-b) b)) :
    |pair (centre y) (centre z) - (2 * b / n) ^ 2 * ∑ k ∈ .range n ×ˢ .range n, (rk (y (τ k.1) ⊓ z (τ k.2)) - rk (y (τ k.1)) * rk (z (τ k.2)))| ≤
      32 * (b ^ 2 / n) := by
  have := g.pos; have := g.one_le; have m := g.mem
  have p : 0 ≤ 2 * b / n := by positivity
  have e : n * (2 * b / n) = 2 * b := by field_simp
  have l : 2 * b / n ≤ 2 * b := div_le_self (by positivity) this
  rw [show 32 * (b ^ 2 / n) = 16 * b * (2 * b / n) by ring]
  generalize 2 * b / n = δ at *
  have r (y : Flag α) : Rounds δ (-b - y.mean) δ (centre y) fun k => y (τ k) := fun k => by
    simp only [centre, shift_apply]; constructor <;> gcongr <;> linarith [(m k).1, (m k).2]
  have c {y : Flag α} (s : y.LawSupportedIn (Icc (-b) b)) : (centre y).LawSupportedIn (Icc (-b - y.mean) (-b - y.mean + n * δ)) :=
    s.comp (.add _) measurableSet_Icc fun _ k => ⟨by linarith [k.1], by linarith [k.2]⟩
  have o (y : Flag α) : (centre y).mean = 0 := by simp [centre, h]
  have u := (r y).mean h p p (c s); have v := (r z).mean h p p (c t); have w := (r y).pair h (r z) p p p (c s) (c t) (o y) (o z)
  have i := s.mean_mem; have j := t.mean_mem
  simp only [o, h, one_mul, mem_Icc] at u v w i j
  rw [Finset.sum_sub_distrib, Finset.sum_product' (f := fun k l => rk (y (τ k)) * rk (z (τ l))), ← Finset.sum_mul_sum, abs_le]
  have x₁ := mul_le_mul u.1 v.1 (by linarith) (by linarith); have x₂ := mul_le_mul u.2 v.2 (by linarith) (by linarith)
  constructor <;> linarith [mul_le_mul_of_nonneg_left (add_le_add i.2 j.2) p, mul_le_mul_of_nonneg_left l p]

structure Like (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) (F : Flag α) (U : Flag β) : Prop where
  left : F.LawSupportedIn (Icc (-b) b)
  right : U.LawSupportedIn (Icc (-b) b)
  mean : U.mean = 0
  near : ∀ k < n, |rk (F (τ k)) - rk (U (τ k))| ≤ (n : ℝ)⁻¹

variable (g : Grid b n τ) (hα : rk (⊤ : α) = 1) (hβ : rk (⊤ : β) = 1) {F G : Flag α} {U V : Flag β}
include g hα hβ

private theorem Grid.cov_le (s : F.LawSupportedIn (Icc (-b) b)) (t : G.LawSupportedIn (Icc (-b) b)) (s' : U.LawSupportedIn (Icc (-b) b)) (t' : V.LawSupportedIn (Icc (-b) b))
    (u : ∀ k < n, |rk (F (τ k)) - rk (U (τ k))| ≤ (n : ℝ)⁻¹) (v : ∀ k < n, |rk (G (τ k)) - rk (V (τ k))| ≤ (n : ℝ)⁻¹)
    (w : ∀ k < n, ∀ l < n, rk (F (τ k) ⊔ G (τ l)) ≤ rk (U (τ k) ⊔ V (τ l)) + (n : ℝ)⁻¹) :
    pair (centre U) (centre V) ≤ pair (centre F) (centre G) + 76 * (b ^ 2 / n) := by
  have := g.one_le
  have x := (abs_le.1 (g.covariance hα s t)).1; have y := sub_le_iff_le_add.1 (le_of_abs_le (g.covariance hβ s' t'))
  have : (2 * b / n) ^ 2 * ∑ _ ∈ Finset.range n ×ˢ Finset.range n, 3 * (n : ℝ)⁻¹ = 12 * (b ^ 2 / n) := by simp; field_simp; ring
  suffices z : ∀ k ∈ Finset.range n ×ˢ Finset.range n, rk (U (τ k.1) ⊓ V (τ k.2)) - rk (U (τ k.1)) * rk (V (τ k.2)) ≤
      rk (F (τ k.1) ⊓ G (τ k.2)) - rk (F (τ k.1)) * rk (G (τ k.2)) + 3 * (n : ℝ)⁻¹ by
    grw [Finset.sum_le_sum z, Finset.sum_add_distrib] at y; linarith
  · intro ⟨k, l⟩ m
    simp only [Finset.mem_product, Finset.mem_range] at m ⊢
    have e : 0 ≤ (n : ℝ)⁻¹ := by positivity
    linarith [rk_sup_add_inf (F (τ k)) (G (τ l)), rk_sup_add_inf (U (τ k)) (V (τ l)), w k m.1 l m.2, mul_nonneg e (rk_nonneg (G (τ l))),
      mul_le_mul_of_nonneg_left (abs_le.1 (u k m.1)).1 (sub_nonneg.2 ((rk_le_top (G (τ l))).trans hα.le)), mul_nonneg e (rk_nonneg (U (τ k))),
      mul_le_mul_of_nonneg_left (abs_le.1 (v l m.2)).1 (sub_nonneg.2 ((rk_le_top (U (τ k))).trans hβ.le))]

theorem Grid.norm_le (u : Like b n τ F U) : ‖centre F‖ ^ 2 ≤ ‖U‖ ^ 2 + 76 * (b ^ 2 / n) := by
  have e (k) (l : k < n) := (abs_sub_comm ..).trans_le (u.near k l)
  simpa [centre_eq u.mean] using g.cov_le hβ hα u.right u.right u.left u.left e e fun k i l j => by
    obtain h | h := le_total (τ k) (τ l) <;> simp [F.step_le h, U.step_le h] <;> linarith [le_of_abs_le (e k i), le_of_abs_le (e l j)]

theorem Grid.closer (u : Like b n τ F U) (v : Like b n τ G V) (w : ∀ k < n, ∀ l < n, rk (F (τ k) ⊔ G (τ l)) ≤ rk (U (τ k) ⊔ V (τ l)) + (n : ℝ)⁻¹) :
    pair U V ≤ pair (centre F) (centre G) + 76 * (b ^ 2 / n) ∧ d2 (centre F) (centre G) ^ 2 ≤ d2 U V ^ 2 + 304 * (b ^ 2 / n) := by
  have := g.cov_le hα hβ u.left v.left u.right v.right u.near v.near w
  rw [centre_eq u.mean, centre_eq v.mean] at this
  exact ⟨this, by simp only [d2_sq]; linarith [g.norm_le hα hβ u, g.norm_le hα hβ v]⟩

end

variable {L : Lin} [World L]

theorem exists_pairing {S T : Set Site} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) {C : ℝ} (Λ : L.SubspaceFlag → ℝ) (zero : Λ 0 = 0)
    (h : ∀ y z : L.SubspaceFlag, y.In (Neutral ·) → z.In (Neutral ·) → y.In (On Tᶜ ·) → z.In (On Tᶜ ·) → Λ y - Λ z ≤ C * d2 y z ∧ Λ y + Λ z ≤ Λ (y + z)) :
    ∃ Λ', IsPairing C Λ' ∧ ∀ y : L.SubspaceFlag, y.In (On S ·) → Λ' y = Λ y := by
  choose U c o using exists_sites (L := L)
  choose g fix off using fun F : Finset L.SubspaceFlag => exists_copy s ((F.countable_toSet.biUnion fun y _ => c y).mono sdiff_subset) t disjoint_sdiff_right
  let f (F) (y : L.SubspaceFlag) := y.map (.ofEmb (perm (g F)))
  let l := Ultrafilter.of (atTop : Filter (Finset L.SubspaceFlag))
  have ev (y) : ∀ᶠ F in l, (f F y).In (On Tᶜ ·) := ((eventually_mem_finset y).filter_mono (Ultrafilter.of_le _)).mono fun F m τ =>
    On.mono (On.image (o y τ) (g F)) <| image_subset_iff.2 fun x i j => by
      by_cases k : x ∈ S
      exacts [disjoint_left.1 d k (fix F x k ▸ j), disjoint_left.1 (off F) j ⟨x, ⟨mem_biUnion m i, k⟩, rfl⟩]
  have key {y z : L.SubspaceFlag} (a : y.In (Neutral ·)) (b : z.In (Neutral ·)) :
      ∀ᶠ F in l, Λ (f F y) - Λ (f F z) ≤ C * d2 y z ∧ Λ (f F y) + Λ (f F z) ≤ Λ (f F (y + z)) := by
    filter_upwards [ev y, ev z] with F i j
    simpa only [f, (Map.isEmb_ofEmb _).d2, (Map.isEmb_ofEmb _).map_add] using h (f F y) (f F z) (fun τ => (neutral_perm _).2 (a τ)) (fun τ => (neutral_perm _).2 (b τ)) i j
  obtain ⟨Λ', lim⟩ : ∃ Λ' : L.SubspaceFlag → ℝ, ∀ y c, Tendsto (fun F => Λ (f F y)) l (𝓝 c) → Λ' y = c :=
    ⟨fun y => limUnder l fun F => Λ (f F y), fun _ _ k => k.limUnder_eq⟩
  have same (y : L.SubspaceFlag) (o : y.In (On S ·)) : Λ' y = Λ y := lim _ _ <| by
    simp [fun F => show f F y = y from Flag.ext fun τ => On.fixed (o τ) (fix F)]
  replace lim {y : L.SubspaceFlag} (a : y.In (Neutral ·)) : Tendsto (fun F => Λ (f F y)) l (𝓝 (Λ' y)) := by
    have z : (0 : L.SubspaceFlag).In (Neutral ·) := (isLat_class _).zero
    obtain ⟨c, -, k⟩ := (isCompact_Icc (a := -(C * d2 0 y)) (b := C * d2 y 0)).ultrafilter_le_nhds' (l.map fun F => Λ (f F y))
      (((key a z).and (key z a)).mono fun F k => by simp only [f, Flag.map_zero, zero] at k ⊢; constructor <;> linarith [k.1.1, k.2.1])
    rw [lim y c k]; exact k
  exact ⟨Λ', ⟨(same 0 (isLat_class _).zero).trans zero, fun a b => le_of_tendsto ((lim a).sub (lim b)) ((key a b).mono fun _ => And.left),
    fun {y z} a b => le_of_tendsto_of_tendsto ((lim a).add (lim b)) (lim (y := y + z) (a.add b (isLat_class _) (closed_neutral Unit)))
      ((key a b).mono fun _ => And.right)⟩, same⟩

open RampLaws
variable [Sheaves L] [Places L] {a N : ℝ}

theorem ramps_le (v : L.Place) (p : 0 < N) (q : 0 < a) (y z : L.SubspaceFlag) :
    response v a y z ≤ pair (hat v N y) (hat v N z) + N / a * ‖z‖ ∧ d2 (hat v N y) (hat v N z) ≤ rampDist v a y z + N / a := by
  have key : ∀ᶠ n : ℕ in atTop, pair (rampFlag v (n * N) a y) (hat v (n * N) z) ≤ pair (rampFlag v N a y) (hat v N z) ∧
      d2 (rampFlag v N a y) (rampFlag v N a z) ≤ d2 (rampFlag v (n * N) a y) (rampFlag v (n * N) a z) := (eventually_gt_atTop 0).mono fun n k => by
    have h (i : Fin n) : IsLayer (n * N) (i * N) N := ⟨by positivity, p, by rw [← add_one_mul]; gcongr; exact_mod_cast i.2⟩
    have r : 0 < n * N := by positivity
    have g : Grades .univ (fun _ => N / (n * N)) fun i => layerMap v (h i) := ⟨fun _ => by positivity, fun X => by
      simp only [(isQuot_layerMap v _).rk_eq]
      simpa [add_one_mul, twistAt_eq_top r, twistAt_eq_bot r, Finset.sum_range] using
        Finset.sum_range_sub' (fun i : ℕ => rk (X ⊓ twistAt v (n * N) (i * N))) n⟩
    have e (c : ℝ) : ∑ _ : Fin n, N / (n * N) * c = c := by simp; field_simp
    have x := g.pair_le (rampFlag v _ a y) (hat v _ z); have m := g.mean (rampFlag v _ a y); have d := g.d2_sq_le (rampFlag v _ a y) (rampFlag v _ a z)
    simp only [map_layerMap_ramp_eq_shift q, map_layerMap, pair_shift_left, mean_shift, d2_shift, mul_add, Finset.sum_add_distrib, e, mean_ramp_eq_mean p q, mean_ramp_eq_mean r q] at x m d
    simp only [← mul_assoc, ← Finset.sum_mul] at x
    exact ⟨by simp at m; simpa [m] using x, le_of_sq_le_sq d (by simp)⟩
  have t : Tendsto (fun n : ℕ => n * N) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const p
  have t₁ := (tendsto_rampPairing v a y z).comp t; have t₂ := (tendsto_rampDist v a y z).comp t
  rw [unit_eq q] at t₁ t₂
  have x := le_of_tendsto t₁ (key.mono fun _ => And.left); have d := ge_of_tendsto t₂ (key.mono fun _ => And.right)
  have near (y : L.SubspaceFlag) : d2 (rampFlag v N a y) (hat v N y) ≤ N / a / 2 := by
    rw [rampFlag, add_comm, d2_add_self, div_div, mul_comm]
    exact sqrt_le_iff.2 ⟨by positivity, (integral_mono_ae (Flag.integrable_sq _) (integrable_const ((N / (2 * a)) ^ 2))
      (Eventually.mono (lawSupportedIn_base p q) fun _ k => sq_le_sq' k.1 k.2)).trans (by simp)⟩
  constructor
  · have := z.norm_nonneg; have k := le_of_abs_le (abs_pair_sub_le (rampFlag v N a y) (hat v N y) (hat v N z))
    grw [norm_hat, near, half_le_self (div_pos p q).le] at k; linarith
  · linarith [near y, near z, d2_triangle (hat v N y) (rampFlag v N a y) (hat v N z), d2_triangle (rampFlag v N a y) (rampFlag v N a z) (hat v N z),
      d2_comm (hat v N y) (rampFlag v N a y)]

theorem eventually_le_rampPairing_of_small_defect (v : L.Place) (p : 0 < N) {b ε : ℝ} (q : 0 < b) (e : 0 < ε) {y z : L.SubspaceFlag} (s : y.LawSupportedIn (Icc (-b) b))
    (t : z.LawSupportedIn (Icc (-b) b)) : ∀ᶠ a in 𝓝[>] 0, pair (hat v N y) (hat v N z) ≤ response v a y z + ε := by
  have u : ∀ᶠ a in 𝓝 (0 : ℝ), 6 * a * b < N := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have w : ∀ᶠ a in 𝓝 (0 : ℝ), 576 * a * b ^ 3 / N < ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [nhdsWithin_le_nhds (u.and w), self_mem_nhdsWithin] with a k l
  have := le_of_abs_le (abs_sub_midRampPairing (v := v) l q s s t k.1.le)
  simp only [mid_self, midRampPairing_self] at this
  linarith [k.2, pair_base (v := v) p l z, show _ ≤ pair (rampFlag v N a y) _ from le_pair_add_left (base v N a) (hat v N y) (hat v N z)]

end GaussianFoundations.SlidingFunctions.Cells.Value
