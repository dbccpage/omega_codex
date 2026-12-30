import Gln.GaussianModel.SteinbergForms.Lamination.Forests.Main
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.EdgeKernels
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.PowerOfIdealSum

noncomputable section
namespace SteinbergForms.Lam.Nets
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Finset
open SteinbergRankThree (AdicField)
open Cell (simplex)
open scoped NNReal
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι : Type} [Fintype V] {ε η top : ℝ}
  {v w : V → Width} {ρ τ : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0}

theorem needs_mul (h : Needs v ρ) (k : Needs w τ) : Needs (v + w) (ρ * τ) := by
  refine ⟨add_nonneg h.1 k.1, h.2.mul_right k.2,
    (h.3.mul k.3).congr ((IsMetric.pi fun a => isMetric_metric _).toIsWeight.mul (h.isWeight.mul k.isWeight)) fun R g => ?_⟩
  filter_upwards [eventually_all.2 fun a => metric_add (σ := σ) (h.1 a) (k.1 a)] with i e z _
  simp only [piWeight, Pi.add_apply, Pi.mul_apply, e, Finset.prod_mul_distrib]; ring

theorem needs_mono (h : Needs v ρ) (l : v ≤ w) : Needs w ρ := by
  simpa using needs_mul h (w := w - v) (τ := 1) ⟨sub_nonneg.2 l, Needs.one.2, (IsNef.pi fun a => isNef_metric _).mul .one⟩

theorem needs_prod {S : Finset ι} {w : ι → V → Width} {ρ : ι → σ → _} (h : ∀ k, Needs (w k) (ρ k)) : Needs (∑ k ∈ S, w k) (∏ k ∈ S, ρ k) := by
  induction S using cons_induction with
  | empty => exact .one
  | cons a S _ i => rw [sum_cons, prod_cons]; exact needs_mul (h a) i

theorem isWide_of_needs (h : Needs v ρ) (l : ∀ a j, v a j < w a j) :
    IsWide (Polarisation.pi fun _ : V => polarisation).ω fun i g z => piWeight (fun a => metric (w a)) i g z * ρ i g z := by
  refine ((IsWide.pi fun a => isWide_metric (w := w a - v a) fun j => sub_pos.2 (l a j)).mul_right h.3).congr (Polarisation.ample _)
    (needs_mono h fun a j => (l a j).le).3.toIsWeight fun R g => ?_
  filter_upwards [eventually_all.2 fun a => metric_add (σ := σ) (v := w a - v a) (fun j => (sub_pos.2 (l a j)).le) (h.1 a)] with i e z _
  simp only [piWeight, ← mul_assoc, ← Finset.prod_mul_distrib, ← e, sub_add_cancel]

theorem peak_simplex (α : Profile 𝔾) (j) : (simplex (G := 𝔾) α).peak j = α.peak := by
  refine le_antisymm (Real.iSup_le (fun ⟨(u, a), p, l⟩ => ?_) α.peak_nonneg) (Real.iSup_le (fun u => not_lt.1 fun l => ?_) (Cell.peak_nonneg _ j))
  · exact (single_le_sum (fun j _ => (p j).le) (mem_univ j)).trans ((Fin.sum_univ_two _).trans_le (l.le.trans (α.le_peak u)))
  have o : (0 : ℝ) ≤ _ := (simplex (G := 𝔾) α).peak_nonneg j
  set c := (simplex (G := 𝔾) α).peak j
  have := Cell.lt_peak (ψ := simplex (G := 𝔾) α) (u := u) (a := fun i => (α u - c) / 3 + if i = j then c else 0)
    ⟨fun i => by dsimp only; split <;> linarith, by fin_cases j <;> simp <;> linarith⟩ j
  simp only [ite_true] at this; linarith

section
variable (e : Edge V) (α : Profile 𝔾) {g : V → LeafGroup}

theorem isIdeal_dist (δ j) : IsIdeal (e.dist δ j) :=
  ⟨e.dist_le_one δ j, e.exists_isFn.imp fun _ f => ⟨_, fun _ => mul_pos (canon_pos _) (canon_pos _), e.nef_ends f j, e.nef_dist f δ j⟩⟩

theorem spanWeight_le {U U' : Set Gd} (c : IsCompact U) (s : U' ⊆ U) {p : Fin 2 → ℕ} {q} (l : ∀ j, q ≤ p j) (A g z) :
    spanWeight p (e.leaves U) A g z ≤ spanWeight 1 (e.leaves U') A g z ^ q := by
  classical
  obtain ⟨R, r⟩ := exists_region z
  have mono {U' θ} (s : U' ⊆ U) : g ∈ e.leaves U' θ → g ∈ e.leaves U θ := Exists.imp fun _ => .imp_right (s ·)
  have key (p) {U'} (s : U' ⊆ U) : ∀ᶠ E : Finset _ in atTop,
      spanWeight p (e.leaves U') A g z = ∏ θ ∈ E, if θ ∈ A ∧ g ∈ e.leaves U' θ then univ.sup fun j => θ j z ^ p j else 1 := by
    obtain ⟨E₀, -, h⟩ := e.finite_leaves p c (isCompact_singleton (x := g)) R
    filter_upwards [eventually_ge_atTop E₀] with E l
    rw [← prod_filter]
    exact finprod_cond_eq_prod_of_cond_iff _ fun {θ} o =>
      ⟨fun k => mem_filter.2 ⟨l (by_contra fun e => o (h g rfl z r θ e (mono s k.2))), k⟩, fun k => (mem_filter.1 k).2⟩
  obtain ⟨E, a, b⟩ := ((key p .rfl).and (key 1 s)).exists
  rw [a, b, ← prod_pow]
  refine prod_le_prod fun θ _ => ?_
  by_cases h : θ ∈ A ∧ g ∈ e.leaves U θ; swap; · rw [ite_eq_right h, ite_eq_right (mt (.imp_right (mono s)) h), one_pow]
  rw [ite_eq_left h]; obtain ⟨δ, rfl, -⟩ := h.2
  refine Finset.sup_le fun j _ => (pow_le_pow_right_of_le_one' (e.dist_le_one ..) (l j)).trans (pow_le_pow_left' ?_ _)
  split; exacts [le_sup_of_le (mem_univ j) (pow_one _).ge, e.dist_le_one ..]

def simplexLevelSet (ε : ℝ) (k : ℕ) : Set Gd := (simplex (G := 𝔾) α).supp ∩ {u | (k + 2) * ε ≤ α u}

def stepWeight (ε : ℝ) (i : σ) (g : V → LeafGroup) (z : V → Hs₂) : ℝ≥0 :=
  (∏ k ∈ range ⌊α.peak / ε⌋₊, spanWeight 1 (e.leaves (simplexLevelSet α ε k)) .univ g z) ^ expo ε i

variable {α} (s : Sparse graphSpread (simplex (G := 𝔾) α).supp)

def simplexLevelFamily (ε : ℝ) : Cross (V → Hs₂) (V → Γ) (V → LeafGroup) ℕ (Fin 2) := cross (fun _ => e) (U := simplexLevelSet α ε)
  (fun _ => e.bears_of_sparse ((Cell.isCompact_supp _).inter_right (isClosed_le continuous_const α.continuous)) (s.mono le_rfl Set.inter_subset_left)) 1 (by simp)

include s

theorem stepWeight_le_one (ε) (i : σ) (g z) : stepWeight e α ε i g z ≤ 1 := pow_le_one' (prod_le_one fun k _ => (simplexLevelFamily e s ε).weight_le_one k ..) _

variable (o : 0 < ε)
include o

theorem stepWeight_le (t : ℝ) : ∀ᶠ i : σ in σ.𝒰, ∀ δ g z, t + 2 * ε ≤ α (e.addr δ g) → stepWeight e α ε i g z ≤ univ.sup (e.dist δ · z) ^ expo t i := by
  obtain p | p := le_or_gt t 0
  · simp [exponent_eq_zero_of_nonpos p, stepWeight_le_one e s]
  filter_upwards [scaledExponent_mono ((div_le_iff₀ o).1 (Nat.le_ceil (t / ε))), eventually_exponent_nat_mul ⌈t / ε⌉₊ ε] with i a b δ g z l
  have u : ⌈t / ε⌉₊ * ε ≤ t + ε := (le_div_iff₀ o).1 ((Nat.ceil_lt_add_one (div_pos p o).le).le.trans_eq (div_add_one o.ne'))
  refine le_trans ?_ (pow_le_pow_right_of_le_one' (Finset.sup_le fun _ _ => e.dist_le_one ..) a)
  rw [b, pow_mul]; refine pow_le_pow_left' ?_ _
  refine (prod_le_prod_of_subset_of_le_one (range_mono (Nat.le_floor (n := ⌈t / ε⌉₊) ((le_div_iff₀ o).2 (by linarith [α.le_peak (e.addr δ g)]))))
    fun k _ _ => (simplexLevelFamily e s ε).weight_le_one k ..).trans ((prod_le_pow_card _ _ _ fun k h => ?_).trans_eq (by rw [card_range]))
  have lt := (lt_div_iff₀ o).1 (Nat.lt_ceil.1 (mem_range.1 h))
  refine ((simplexLevelFamily e s ε).weight_anti (Set.subset_univ {e.dist δ}) ..).trans ?_
  rw [Cross.weight_singleton, ite_eq_left ⟨δ, rfl, Cell.mem_supp (a := fun _ => ε) ⟨fun _ => o, by dsimp only; linarith⟩, Set.mem_ofPred.2 (by linarith)⟩]
  exact sup_mono_fun fun _ _ => (pow_one _).le

theorem vanish_le_ker [DecidableEq V] (L : Cuts K (V → Hs₂) (V → LeafGroup)) : L.vanish (stepWeight e α ε) ≤ e.ker L ((simplex (G := 𝔾) α).lower (2 * ε)) :=
  fun f h => Edge.mem_ker.2 fun δ t Z z l => by
    obtain rfl | ⟨g, y⟩ := Z.eq_empty_or_nonempty; · simp
    have p := (l g y).1
    refine vanishTo_sup (isIdeal_dist e δ) (w := t 0 + t 1 + ε) (add_pos (add_pos (p 0) (p 1)) o).le (by simpa) (only_mem_vanish_of_le z h ?_)
    filter_upwards [stepWeight_le e s o (t 0 + t 1 + ε)] with i k g y z
    exact k δ g z (by have := (l g y).2.2; dsimp only at this; linarith [le_max_left (2 * ε) 0])

theorem needs_stepWeight [DecidableEq V] : Needs (fun v _ => graphTwist * (e.deg v * α.peak)) (stepWeight (σ := σ) e α ε) := by
  have le := (le_div_iff₀ o).1 (Nat.floor_le (div_nonneg α.peak_nonneg o.le))
  unfold stepWeight; generalize ⌊α.peak / ε⌋₊ = N at *
  have cheap := IsSemiAfterTwist.prod (S := range N) fun k _ => (simplexLevelFamily e s ε).isSemiAfterTwist_twist_weight (σ := σ) k .univ
  choose c nef eq using e.exists_ends (σ := σ)
  refine needs_mono (v := fun v _ => (e.deg v * (graphTwist * N) : ℕ) * ε) ⟨fun _ _ => by dsimp only [Pi.zero_apply]; positivity,
    .of_invariant fun γ _ g z => congrArg (· ^ _) (prod_congr rfl fun k _ => (simplexLevelFamily e s ε).weight_smul k ..),
    (((IsNef.prod (s := univ) fun j _ => (nef j).pow (graphTwist * N)).power (.expo ε)).mul (cheap.isSemi.isNef ε)).congr
      ((IsMetric.pi fun _ => isMetric_metric _).1.mul (cheap.1.power (.expo ε))) fun _ g => ?_⟩ fun v _ => ?_
  · filter_upwards [eventually_all.2 fun v => eventually_exponent_nat_mul (e.deg v * (graphTwist * N)) ε] with i k z _
    dsimp only; rw [mul_pow, ← mul_assoc]; refine congrArg (· * _) ?_
    change _ * (∏ _ ∈ range N, (∏ j, e.ends j z ^ (graphTwist * 1)) ^ 1) ^ _ = _
    rw [prod_const, card_range]
    simp only [piWeight, metric, k, ← prod_pow, ← pow_mul, mul_one, ← prod_mul_distrib, ← mul_pow, eq, mul_assoc]
    exact Finset.prod_comm
  · dsimp only; grw [← le]; exact le_of_eq (by push_cast; ring)

end

variable {e : ι → Edge V} {α : ι → Profile 𝔾}

theorem piece_le {c : ι → ℕ} (b : ∀ k, (e k).Bears (simplex (G := 𝔾) (α k)).supp (c k)) {p} (pos) {k}
    (s : Sparse graphSpread (simplex (G := 𝔾) (α k)).supp) (o : 0 < ε) (q : 0 < η) (small : (p k 0 + p k 1 : ℕ) * η ≤ ε) (l : ∀ j, (α k).peak ≤ p k j * top)
    (θ) {a : Width} (a₀ : 0 ≤ a) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, (a · + η) ∉ (e k).shape (p k) (simplex (α k)) θ g →
      (cross e b p pos).piece top k θ a i g z ≤ stepWeight (e k) (α k) ε i g z := by
  have le := (le_div_iff₀ o).1 (Nat.floor_le (div_nonneg (α k).peak_nonneg o.le))
  unfold stepWeight; generalize ⌊(α k).peak / ε⌋₊ = N at *
  obtain ⟨j₀, least⟩ := Finite.exists_min (p k)
  have pa (j) : 0 ≤ p k j * a j := mul_nonneg (by simp) (a₀ j)
  obtain ⟨r, lo, hi⟩ : ∃ r : ℕ, r * ε ≤ ∑ j, p k j * a j ∧ ∑ j, p k j * a j < (r + 1) * ε :=
    ⟨_, (le_div_iff₀ o).1 (Nat.floor_le (div_nonneg (sum_nonneg fun j _ => pa j) o.le)), (div_lt_iff₀ o).1 (Nat.lt_floor_add_one _)⟩
  filter_upwards [scaledExponent_mono (le.trans (l j₀)), eventually_exponent_nat_mul N ε, eventually_exponent_nat_mul (p k j₀) top, scaledExponent_mono lo, eventually_exponent_nat_mul r ε,
    scaledExponent_sum (S := univ) fun j _ => pa j, eventually_all.2 fun j => eventually_exponent_nat_mul (p k j) (a j)] with i x₁ x₂ x₃ y₁ y₂ y₃ y₄ g z out
  rw [x₂, x₃] at x₁; simp only [y₂, y₃, y₄] at y₁
  let X := cross e b 1 (by simp); let Y := simplexLevelFamily (e k) s ε
  refine le_trans ?_ (pow_le_pow_left' (prod_le_prod fun d _ => Y.weight_mul_le (A := {θ}ᶜ) (B := {θ}) (C := .univ) (Set.compl_union_self _).ge d g z) _)
  rw [prod_mul_distrib, mul_pow]
  apply mul_le_mul'
  · calc _ ≤ (X.weight k {θ}ᶜ g z ^ p k j₀) ^ expo top i := pow_le_pow_left' (spanWeight_le (e k) (b k).compact .rfl least ..) _
      _ ≤ (X.weight k {θ}ᶜ g z ^ #(range N)) ^ expo ε i := by simpa only [← pow_mul, card_range] using pow_le_pow_right_of_le_one' (X.weight_le_one ..) x₁
      _ ≤ _ := pow_le_pow_left' (pow_card_le_prod _ _ _ fun d _ =>
        (spanWeight_le (e k) (b k).compact Set.inter_subset_left (p := 1) (q := 1) (fun _ => le_rfl) ..).trans (pow_one _).le) _
  calc _ ≤ ∏ j, (X.weight k {θ} g z ^ p k j) ^ expo (a j) i := prod_le_prod fun j _ => pow_le_pow_left' (by
        rw [Cross.weight_singleton, Cross.axis]
        by_cases h : g ∈ X.leaves k θ
        · rw [ite_eq_left (by exact h), ite_eq_left h]; refine pow_le_pow_left' (le_sup_of_le (mem_univ j) ?_) _; exact (pow_one _).ge
        · rw [ite_eq_right (by exact h), ite_eq_right h, one_pow]) _
    _ ≤ (X.weight k {θ} g z ^ #(range r)) ^ expo ε i := by
        simpa only [← pow_mul, prod_pow_eq_pow_sum, card_range] using pow_le_pow_right_of_le_one' (X.weight_le_one ..) y₁
    _ ≤ _ := pow_le_pow_left' ?_ _
  refine (pow_card_le_prod _ (Y.weight · {θ} g z) _ fun d _ =>
    (spanWeight_le (e k) (b k).compact Set.inter_subset_left (p := 1) (q := 1) (fun _ => le_rfl) ..).trans (pow_one _).le).trans ?_
  rw [← prod_filter_ne_one (range N)]
  refine prod_le_prod_of_subset_of_le_one (fun d h => mem_range.2 (not_le.1 fun l => out ?_)) fun _ _ _ => Y.weight_le_one ..
  obtain ⟨δ, eq, -, (h : (d + 2 : ℝ) * ε ≤ α k _)⟩ : g ∈ Y.leaves d θ := by_contra fun x => (mem_filter.1 h).2 (by rw [Cross.weight_singleton, ite_eq_right x])
  refine ⟨δ, _, ⟨eq, fun _ => le_rfl⟩, fun j => mul_pos (mod_cast pos k j) (add_pos_of_nonneg_of_pos (a₀ j) q), ?_⟩
  grw [← l] at h; rw [Fin.sum_univ_two] at hi; push_cast at small; dsimp only; linarith

variable [DecidableEq V] [Fintype ι] {T : DisjointFramings K V} (h : T.Fits e (simplex <| α ·) w) (r : Needs w ρ)
  (root : ∀ k i g z y, ρ i g (update z (e k).tip y) = ρ i g z) (s : ∀ k, Sparse graphSpread (simplex (G := 𝔾) (α k)).supp) (B : Finset ι)
include h r root s

theorem dim_le_stepWeight (o : 0 < ε) : dim (T.sectionsIn ρ ⊓ B.inf fun k => (e k).ker T.label.toCuts (simplex (G := 𝔾) (α k))) ≤
    dim (T.sectionsIn (ρ * ∏ k ∈ B, stepWeight (e k) (α k) ε)) := by
  classical
  obtain ⟨_, b, p, pos, top, room, l⟩ := h.exists_room r root
  let c (_ : Unit) (k) : Cell 𝔾 := if k ∈ B then simplex (α k) else 0
  have sh (x k) := (e k).isShape (ψ := c x k) fun j => (Cell.peak_mono (by dsimp only [c]; split; exacts [le_rfl, bot_le]) j).trans (l k j)
  obtain ⟨η, q, small⟩ := (eventually_all.2 fun k =>
    ((continuous_const_mul ((p k 0 + p k 1 : ℕ) : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const o).exists_gt
  have t := needs_mul r (needs_prod (S := B) fun k => needs_stepWeight (σ := σ) (e k) (s k) o)
  have wt := T.isMetric.1.mul t.isWeight
  refine (dim_mono (inf_le_inf_left _ (le_trans (le_iInf fun k => ?_) ((h.forest.le_localSum c ()).trans localSum_le_ker)))).trans <|
    room.dim_le T.label T.source.dim_ne_top sh q fun _ θ a a₀ _ φ ⟨ν, _, _, u, h⟩ Z meas out =>
      ⟨T.label.series_mem _, Submodule.subset_span (Label.le_series (h.only meas fun _ => ?_) wt (T.keeps.mul_right t.keeps))⟩
  · dsimp only [c]; split
    exacts [inf_le ‹_›, fun _ _ => Edge.mem_ker.2 fun _ _ Z _ l => by simp [Set.eq_empty_of_forall_notMem l]]
  filter_upwards [eventually_all.2 fun k => piece_le (σ := σ) (top := top) b pos (s k) o q (small k)
    (fun j => by grw [← peak_simplex _ j, l, half_le_self room.pos.le]) (θ k) (a₀ k)] with i l g y z _
  simp only [Pi.mul_apply, Finset.prod_apply, ← mul_assoc]
  refine mul_le_mul' (u i g z) ((prod_le_prod_of_subset_of_le_one (subset_univ B) fun k _ _ => ?_).trans
    (prod_le_prod fun k x => l k g z (by simpa only [c, ite_eq_left x] using out g y.1 k)))
  exact mul_le_one' (pow_le_one' (Cross.weight_le_one ..) _) (prod_le_one fun j _ => pow_le_one' ((Cross.controlled_axis_by_twist (σ := σ) ..).le_one ..) _)

omit h r root s [Fintype ι] in
theorem sub_inf_finset (A : T.label.Sub) (D : ι → T.label.Sub) : T.source.sub (A ⊓ B.inf D) = T.source.sub A ⊓ B.inf fun k => T.source.sub (D k) := by
  induction B using cons_induction with
  | empty => simp
  | cons a B _ ih => rw [inf_cons, inf_cons, inf_left_comm, T.source.sub_inf, ih, inf_left_comm]

open Lin.Sub in
theorem tendsto_stepWeight : Tendsto (fun ε => T.source.sub (T.sectionsIn (ρ * ∏ k ∈ B, stepWeight (e k) (α k) ε))) (𝓝[>] 0)
    (𝓝 (T.source.sub (T.sectionsIn ρ) ⊓ B.inf fun k => T.ofEdge (e k) (simplex (α k)))) := by
  have t := ((tendsto_const_nhds (x := T.source.sub (T.sectionsIn ρ))).inf_nhds (.finset_inf_nhds_apply (s := B) fun k _ =>
    T.tendsto_sub_ker_lower (h.forest.ne k) (simplex (α k)))).comp
      (((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  refine t.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (eventually_nhdsWithin_of_forall fun ε o => ?_)
    (tendsto_sub_nhds_zero_iff.2 ((continuous_rk.tendsto _).comp t)))
  have one (k) := stepWeight_le_one (σ := σ) (e k) (s k) ε
  dsimp only [comp_apply]
  rw [dist_comm, ← sub_inf_finset, ← sub_inf_finset, dist_of_le]
  · refine sub_le_sub_left ?_ _
    rw [← ENNReal.ofReal_le_ofReal_iff (rk_nonneg _), T.source.ofReal_rk_sub, T.source.ofReal_rk_sub]
    exact (dim_mono inf_le_right).trans ((dim_le_stepWeight h r root s B o).trans (dim_mono (le_inf inf_le_left le_rfl)))
  refine T.source.sub_mono (le_inf (SteinbergRankThree.Lam.Forests.T_mono ?_) (Finset.le_inf fun k x f a => ?_))
  · exact .of_forall fun i g z => mul_le_mul_right (mul_le_of_le_one_right' (by simpa only [Finset.prod_apply] using prod_le_one fun k _ => one k i g z)) _
  obtain ⟨t, l⟩ := mem_span_le.1 a.2
  refine vanish_le_ker (e k) (s k) o _ ⟨_, ((IsMetric.size t).mul T.isMetric).1.mul r.isWeight, l.trans fun i g z => ?_⟩
  simp only [Pi.mul_apply, Finset.prod_apply, ← mul_assoc]
  exact mul_le_mul_right ((prod_le_prod_of_subset_of_le_one (singleton_subset_iff.2 x) fun k _ _ => one k i g z).trans (prod_singleton ..).le) _

end SteinbergForms.Lam.Nets
