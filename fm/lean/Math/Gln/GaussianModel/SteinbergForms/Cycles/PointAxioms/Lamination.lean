import Gln.GaussianModel.SteinbergForms.Minors.Modules.LaminationExtensions
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Main

noncomputable section
namespace SteinbergForms.Cycle.Listed
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Finset SteinbergForms.Frame SteinbergForms.Lam.Diag
open SteinbergRankThree (AdicField)
variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Frames K 𝔾 Lam.Point} {ψ : Cell 𝔾}

theorem at_shift {t} {w : Fin 2 → Width} {U} (e : S.frames = Lam.frames K) (a : S.At t w U) (g h : 𝔾) :
    S.At t w fun v => (U v).translate (![h, g⁻¹] v) := ⟨⟨fun v => e.ge (Lam.translate_mem_frames (e.le (a.mem v)) _), a.sites⟩, a.pos, a.width⟩

omit [ValuedField K] [AdicField σ K] [SteinbergForms.Datum] in
theorem D_shift [Complete K] {G : DimGroup} {P : Type} [MulAction G P] (T Z : Frame K G P) (t : Width) (ψ : Cell G) (g h : G) : (T.translate h).D (Z.translate g⁻¹) (t • (g • ψ).about h) = T.D Z (t • ψ) := by
  rw [D_translate_left, D_translate_right]; congr 1; ext; simp [mul_assoc]

section
omit [SteinbergForms.Datum]
variable {G : DimGroup} (ψ : Cell G) (g h : G) (t : Width)

theorem back : (g⁻¹ • (g • ψ).about h).about h⁻¹ = ψ := by ext; simp [mul_assoc]
theorem mem_shift {u} : u ∈ ((g • ψ).about h).supp ↔ g⁻¹ * (u * h⁻¹) ∈ ψ.supp := by simp [Cell.supp_about_eq, Cell.supp_translate_eq]
theorem peak_shift : ((g • ψ).about h).peak = ψ.peak := by simp
theorem K_shift {Ω : Lin} [Tensor Ω] {P : Type} [MulAction G P] (T : Frame Ω G P) (x) : (T.translate g⁻¹).K (h⁻¹ • x) (t • (g • ψ).about h) = T.K x (t • ψ) := by
  rw [translate_K, K_smul]; congr 1; ext; simp [mul_assoc]

end

theorem mul_lt {b c p w : ℝ} (l : b < c) (n : 0 ≤ p) (h : c * p ≤ w) (q : 0 < w) : b * p < w := by obtain rfl | n := n.eq_or_lt; exacts [by simpa, by nlinarith]

set_option maxHeartbeats 600000 in
theorem listed_of_roomy (e : S.frames = Lam.frames K) (r : Roomy ⟨S.frames, S.bound, S.nhd ∪ {g | g⁻¹ ∈ S.nhd}⟩) : S.Listed := by
  obtain ⟨X, all, sparse, cost, sub, lt⟩ := r
  have h : Layered X.toFrames := ⟨X.bound_pos, X.nhd_mem, fun {T T' ψ A B C} f f' d x l i => by
    obtain ⟨E, h⟩ := Cell.exists_le_on B.isCompact_supp (C.peak + B.peak)
    exact (inf_le_inf_right _ le_sup_left).trans (X.le_layer f f' d x (E := E) l i fun _ _ _ _ p _ q =>
      h _ (Cell.mem_supp q) _ ((Cell.pos p).add (Cell.pos q).le) (add_le_add (Cell.le_peak p) (Cell.le_peak q))),
    fun f f' d c x k => X.le_D_sup_of_cover f f' d {1} (by simpa using c.small) (by simpa using c.wide) x k⟩
  have shift {ψ} (s : S.Small ψ) : ∃ g h : 𝔾, ((g • ψ).about h).supp ⊆ interior X.nhd := by
    obtain ⟨g, h, s | s⟩ := s
    exacts [⟨g, h, fun u m => sub (.inl (by simpa using s _ ((mem_shift ..).1 m)))⟩, ⟨h⁻¹, g⁻¹, fun u m => sub (.inr (by simpa [mul_assoc] using s _ ((mem_shift ..).1 m)))⟩]
  have fits {t} {w : Fin 2 → _} {U} (a : S.At t w U) {φ : Cell 𝔾} (s : φ.supp ⊆ X.nhd) {v} (l : X.bound • φ.peak ≤ w v) : X.Fits (U v) (t • φ) :=
    ⟨all.ge (e.le (a.mem v)), by rwa [Cell.supp_scale a.pos], fun j => by simpa [a.width, Cell.peak_scale a.pos, mul_left_comm X.bound, a.pos j] using l j⟩
  refine ⟨fun {ψ w} s wide ε p => ?_, fun {ψ χ w} s wide i => ?_, fun {J _ ψ A w} j s pos wide z => ?_⟩
  · obtain ⟨g, k, s⟩ := shift s
    suffices ∃ χ, ((g • ψ).about k).Inside χ ∧ ∀ t U, S.At t w U → exc ((U 0).D (U 1) (t • (g • ψ).about k)) ((U 0).D (U 1) (t • χ)) ≤ ε * ∏ v, ((U v).unit * 𝔾.vol t) by
      obtain ⟨χ, i, b⟩ := this
      refine ⟨_, back ψ g k ▸ (i.translate g⁻¹).about k⁻¹, fun t U a => ?_⟩
      have := b t _ (at_shift e a g k); rw [← back χ g⁻¹ k⁻¹, inv_inv, inv_inv] at this
      simp only [Matrix.cons_val, translate_unit] at this; rwa [D_shift, D_shift] at this
    rw [← peak_shift ψ g k] at wide; generalize (g • ψ).about k = ψ at s wide ⊢
    obtain ⟨C, z, c⟩ := (Cell.thin_ne_zero.and (h.thin_fits (wide 0).1)).exists
    obtain ⟨N, y, list⟩ := listed_forest K (up := fun _ : Unit => (0 : Fin 2)) (tip := fun _ => 1) (a := 0) ⟨fun _ _ _ => rfl, Fin.val, by simp⟩ (by simp) z (∑ v, w v) (ψ.peak + 1)
    have room (v) : ∀ᶠ η in 𝓝 0, ∀ j, X.bound * (ψ.peak j + η) < w v j := eventually_all.2 fun j =>
      (Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa using mul_lt lt (ψ.peak_nonneg j) ((wide v).2 j) ((wide v).1 j))
    obtain ⟨η, q, u, one, small⟩ := ((eventually_all.2 room).and ((eventually_le_nhds one_pos).and
      (((continuous_const_mul (N * C.area * 2)).tendsto 0).eventually_le_const (u := ε) (by simpa)))).exists_gt
    obtain ⟨δ, r, lo⟩ := ψ.exists_lower_area q
    obtain ⟨φ, out, supp, peak, hi⟩ := ψ.exists_outside (isOpen_interior.mem_nhdsSet.2 s) q
    obtain ⟨δ', r', i⟩ := out.exists_between
    have top (j) := (Cell.peak_mono (φ.lower_le_self δ') j).trans (peak j)
    refine ⟨_, i, fun t U a => ?_⟩
    have f (v) := fits a ((Cell.supp_subset (φ.lower_le_self δ')).trans (supp.trans interior_subset)) fun j => (mul_le_mul_of_nonneg_left (top j) X.bound_pos.le).trans (u v j).le
    replace c := c t a.pos _ (f 0).mem (a.width 0)
    have k (v j) := mul_lt cost (Cell.peak_nonneg _ j) ((f v).wide j) (width_pos _ j)
    replace list := list t a.pos U (fun v => e.le (a.mem v)) a.sites (by simp only [a.width, mul_sum]) (fun _ => t • φ.lower δ')
      (fun _ => ⟨fun j => by simpa [Cell.peak_scale a.pos, a.pos j] using (top j).trans (add_le_add le_rfl one), sparse.mono le_rfl (f 0).small⟩)
      (Fin.forall_fin_two.2 ⟨by simpa [Lam.Edge.deg] using k 0, by simpa [Lam.Edge.deg] using k 1⟩)
    simp only [univ_unique, sup_singleton, inf_univ_eq_iInf] at list
    have := (U 0).unit_pos; have := (U 1).unit_pos; have := 𝔾.vol_pos a.pos; have := C.area_nonneg
    have l (j) : exc ((U 0).D (U 1) (t • ψ)) ((U 0).D (U 1) (t • φ.lower δ') ⊔ (U 0).K (y j) (t • C)) ≤ C.area * (2 * η) * ∏ v, ((U v).unit * 𝔾.vol t) := by
      refine (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_left (b := (U 1).space)) _)).trans ((h.excess_diagonal_le_area_sub (f 0) (f 1) (a.sites zero_ne_one) c ((ψ.inside_lower r).scale a.pos)
        (i.scale a.pos).le ((φ.inside_lower r').scale a.pos) _).trans ?_)
      rw [X.exc_K c, Fin.prod_univ_two]; simp only [Cell.area_scale a.pos]
      grw [← show φ.area - (ψ.lower δ).area ≤ 2 * η by linarith]; exact le_of_eq (by ring)
    refine (excess_mono₃ le_rfl list).trans ?_
    grw [excess_inf_le₂, excess_eq_zero₂.2 (le_iInf (f := (U · |>.space)) (Fin.forall_fin_two.2 ⟨D_le_left _ (U 1) (t • ψ), D_le_right ..⟩)), excess_iInf_le_sum l (hasSum_fintype _)]
    rw [Fin.prod_univ_two]; grw [← small]; exact le_of_eq (by simp; ring)
  · obtain ⟨g, k, s⟩ := shift s
    filter_upwards [(tendsto_conj k).eventually (((i.translate g).about k).margin_right.and (h.thin_fits (wide 0).1))] with A ⟨m, c⟩ t U a x
    replace a := at_shift e a g k
    have f (v) := fits a (s.trans interior_subset) (v := v) fun j => by rw [peak_shift]; exact (mul_lt lt (ψ.peak_nonneg j) ((wide v).2 j) ((wide v).1 j)).le
    have := X.le_D_sup (A := 0) (f 0) (f 1) (a.sites zero_ne_one) (c t a.pos _ (f 0).mem (a.width 0)) (k⁻¹ • x) (by simpa only [Cell.sub_zero] using m.scale t)
    have z := K_shift A k⁻¹ k t (U 0) x; rw [inv_inv] at z
    simp only [Matrix.cons_val, K_zero, translate_space] at this; rw [D_shift, K_shift, z] at this
    exact this.trans (sup_le_sup_left inf_le_left _)
  classical
  obtain ⟨g, k, s⟩ := shift s
  let up : Option J → Option (Option J) := fun k => some (k.elim j fun _ => none)
  obtain ⟨n, y, list⟩ := listed_forest K (up := up) (tip := Option.map some) (a := some none)
    ⟨Option.map_injective (Option.some_injective _), Option.elim' 2 (Option.elim' 0 fun _ => 1), by cases j <;> rintro (_ | _) <;> simp [up]⟩
    (by rintro (_ | _) <;> simp) z (∑ v, w v) (ψ.peak ⊔ 1)
  have t (v i) := (tendsto_finsetSum univ fun k _ => (((Cell.tendsto_peak_thin.comp (tendsto_eval_pi (fun _ : J => 𝔾.thin) k)).apply_nhds i).const_mul
    ((joins up (Option.map some) (some k)).deg v : ℝ))).const_add ((joins up (Option.map some) none).deg v * ψ.peak i) |>.const_mul (Lam.rate * Lam.unitThicknessEdgeWidthCost)
    |>.eventually_lt_const (u := w v i) <| by
      have k {v} (l : S.bound • ψ.peak ≤ w v) := mul_lt (cost.trans lt) (ψ.peak_nonneg i) (l i) (pos v i)
      obtain _ | v := v
      · simpa [Lam.Edge.deg, up] using k (wide.trans inf_le_right)
      · obtain rfl | n := eq_or_ne j v
        exacts [by simpa [Lam.Edge.deg, up] using k (wide.trans inf_le_left), by simpa [Lam.Edge.deg, up, n] using pos _ i]
  refine ⟨n, y, ?_⟩
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (t v), eventually_pi fun _ : J => (Cell.thin_support X.nhd_mem).and (Cell.thin_peak_le Width.pos_one)] with α room thin t U a
  have l := list t a.pos U (fun v => e.le (a.mem v)) a.sites (by simp only [a.width, mul_sum]) (t • Option.elim' ψ α ·) (fun i => by
    rw [Cell.peak_scale a.pos, Cell.supp_scale a.pos]; refine And.imp_left (mul_le_mul_of_nonneg_left · a.pos.le) ?_
    cases i; exacts [⟨le_sup_left, (sparse.translate g k).mono le_rfl fun u m => interior_subset (s := X.nhd) (s ((mem_shift ψ g k (u := g * u * k)).2 (by simpa using m)))⟩,
      ⟨le_sup_of_le_right (thin _).2, sparse.mono le_rfl (thin _).1⟩]) fun v i => by
    simp only [Cell.peak_scale a.pos, a.width, Pi.mul_apply, mul_left_comm _ (t i), ← mul_sum]; exact mul_lt_mul_of_pos_left (by simpa using room v i) (a.pos i)
  simpa only [sup_univ_eq_iSup, iSup_option] using! l

variable (K) in
theorem _root_.SteinbergForms.Scalar.eventually_original [HasLabels K] : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (Lam.frames K) b U).Original := by
  obtain ⟨V, v, h⟩ := eventually_smallSets.1 (eventually_roomy K)
  filter_upwards [Scalar.eventually_scalars K, eventually_smallSets_subset.2 (inter_mem v (continuous_inv.tendsto' 1 1 inv_one v))] with U a l
  filter_upwards [a, h (U ∪ {g | g⁻¹ ∈ U}) (Set.union_subset (fun _ m => (l m).1) fun _ m => by simpa using (l m).2)] with b a r using ⟨a, listed_of_roomy rfl r⟩

end SteinbergForms.Cycle.Listed
