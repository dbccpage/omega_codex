import Gln.GaussianModel.SteinbergForms.Cycles.GeneralSections.StarCohomology
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties

noncomputable section
namespace SteinbergForms.Cycle.Good
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.FrameWithGenericSections
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P α : Type} [MulAction G P] [Fintype α] [LinearOrder α] {S : Variety Ω G P} {F : S.Ground}
  {R : Frame Ω G P} {t : α → FrameWithGenericSections Ω G P} {V ε : ℝ}

theorem Best.move {U ψ A} (h : Best F U ε R ψ A) (g : Equiv.Perm Site) : Best F (g '' U) ε (R.move g) ψ (perm g A) := by
  refine ⟨F.const.perm_mem g h.const, Set.image_mono h.subset, On.image h.on_sub g, by simpa using h.le, fun y W X Y Z a b c d => ?_⟩
  have back {X : Ω.Sub Unit} (o : On (g '' U)ᶜ X) : ∃ Y, On Uᶜ Y ∧ perm g Y = X :=
    ⟨perm g⁻¹ X, On.mono (On.image o g⁻¹) (Set.image_subset_iff.2 fun x m k => m ⟨_, k, by simp⟩), by simp⟩
  obtain ⟨W, a', rfl⟩ := back a; obtain ⟨X, b', rfl⟩ := back b; obtain ⟨Y, c', rfl⟩ := back c; choose Z' d' e using (back <| d ·)
  obtain ⟨C, o, l⟩ := h.crowd y a' b' c' d'
  simp only [← e, Frame.move_K, Frame.move_space, ← (perm g : Emb Ω Ω).map_sup, ← (perm g : Emb Ω Ω).map_inf, ← (perm g : Emb Ω Ω).map_finsetInf]
  exact ⟨perm g C, fun V k => on_perm.2 (On.mono (o _ (on_perm.1 k)) (by simp)), by simpa only [← (perm g : Emb Ω Ω).map_inf, (perm g : Emb Ω Ω).rk_eq, (perm g : Emb Ω Ω).excess_hom_eq] using l⟩

variable [IsRich Ω]

set_option maxHeartbeats 600000 in
theorem IsThin.obey (h : IsThin F R t V ε) {r n : ℕ} {θ c δ v ε' : ℝ} (card : Fintype.card α ≤ n) (gen : ∀ a, rk ((t a).gen r) = r * (t a).size) (lo : ∀ i, v⁻¹ ≤ R.width i)
    (p : 0 ≤ θ) (pc : 0 ≤ c) (pd : 0 ≤ δ) (regular : ∀ e, exc (span R t univ) (FrameWithGenericSections.frameDiagonalSum R t univ ⊔ e.sup fun a => (t a).gen 1) ≤
      ((-1) ^ #e * euler G (t · |>.frame.width) 1 e (R.width + width t eᶜ) + ε') * unit R t univ)
    (zero : ∀ s e b, Disjoint s (b ∪ e) → Disjoint b e → #b ≤ 1 → ∀ d ∈ Set.Icc 0 δ, (∀ a ∈ e, ∀ i, (t a).frame.width i ≤ d) → (∀ i, width t e i + v⁻¹ ≤ R.width i + width t s i) →
      letI ρ (a) := if a ∈ b then r else 2; letI U := unit R t (s ∪ (b ∪ e))
      |zeros R t s (b ∪ e) ρ - euler G (t · |>.frame.width) ρ (b ∪ e) (R.width + width t s) * U| ≤ (c * d + θ) * U)
    (vol : ∀ s e ρ, (∀ a ∈ e, ρ a = 2) → (∀ a ∈ e, ∀ i, (t a).frame.width i ≤ δ) → (∀ i, width t e i + v⁻¹ ≤ R.width i + width t s i) →
      |euler G (t · |>.frame.width) ρ e (R.width + width t s) - G.vol (R.width + width t s - width t e)| ≤ v⁻¹ / 2)
    (l₁ : n * ((2 * ε * (r + 1) + θ) * (r + 1) ^ n) ≤ ε') (l₂ : (r + 1) * (c * δ + θ) ≤ v⁻¹ / 2) : Obey R t r ε' δ v⁻¹ := by
  have w : Within t (t · |>.gen r) := fun a => ⟨(t a).gen_le r, (t a).on_gen r⟩
  have nonneg (s) : 0 ≤ width t s := sum_nonneg fun _ _ => (Frame.width_pos _).le
  have off {a} {u : Finset α} (n : a ∉ u) := on_star (R := R) (t := t) (s := u) (h.off a).subset_compl_right fun b m => (h.apart (ne_of_mem_of_not_mem m n)).subset_compl_right
  have U := h.unit_pos univ; have := h.pos
  have step {s e : Finset α} {b} (x : b ∉ s) (y : b ∉ e) : exc (kernel R t s e ⊓ (t b).gen r) (FrameWithGenericSections.frameDiagonalSum R t (insert b s)) =
      zeros R t s e (fun _ => 2) * (r * (t b).size) - zeros R t s (insert b e) fun a => if a = b then r else 2 := by
    have o : On (t b).sitesᶜ (kernel R t s e) := Class.inf _ (off x).1 (Class.finsetInf _ fun a m =>
      Class.inf _ (On.mono ((t a).on_gen 2) (h.apart (ne_of_mem_of_not_mem m y)).subset_compl_right) (off (by clear * - x y m; grind)).2)
    have z : (zeros R t s (insert b e) fun a => if a = b then r else 2) = exc (kernel R t s e ⊓ (t b).gen r ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert b s)) (FrameWithGenericSections.frameDiagonalSum R t s) := by
      rw [zeros, inf_insert, ite_eq_left rfl, inf_comm _ (e.inf _), kernel, inf_assoc, inf_assoc]
      congr 3; exact inf_congr rfl fun a m => by rw [ite_eq_right (ne_of_mem_of_not_mem m y)]
    have l : FrameWithGenericSections.frameDiagonalSum R t s ≤ FrameWithGenericSections.frameDiagonalSum R t (insert b s) := by rw [diagonalSum_insert]; exact le_sup_left
    rw [z, Split.excess_inf_eq_sub₃ l, Cycle.excess_inf_eq_mul_rank o (off x).2 (by simpa using (t b).on_gen r), gen]
    exact (sub_sub_cancel ..).symm
  refine ⟨fun e => (regular e).trans_eq ?_, fun l => ?_, fun e a b => ?_, fun s e b n k a l => ?_⟩
  · rw [euler, mul_sum]; congr 2
    refine sum_nbij' (e \ ·) (e \ ·) (by simp) (by simp) (by simp) (by simp) fun c m => ?_
    rw [mem_powerset] at m
    rw [show (e \ c)ᶜ = eᶜ ∪ c by ext; simp [imp_iff_not_or], width, width, sum_union (disjoint_compl_left.mono_right m), ← card_sdiff_add_card_eq_card m, pow_add]
    simp [mul_assoc, ← mul_assoc ((-1 : ℝ) ^ #c), ← mul_pow, add_assoc]
  · suffices exc (span R t univ) (FrameWithGenericSections.frameDiagonalSum R t univ ⊔ span R t lᶜ ⊓ l.inf (t · |>.gen r)) ≤ #l * ((2 * ε * (r + 1) + θ) * (r + 1) ^ n) * unit R t univ from
      (excess_mono₃ le_rfl (sup_le_sup_left (le_inf (show span R t lᶜ ⊓ l.inf (t · |>.gen r) ≤ span R t univ by
        rw [span, span, ← union_compl l, union_comm, inf_union, ← inf_assoc]; exact inf_le_inf_left _ (inf_mono_fun fun a _ => (w a).1)) inf_le_right) _)).trans
        (by grw [this, card_le_univ, card, l₁])
    induction l using Finset.induction with
    | empty => simp [excess_eq_zero₂.2]
    | insert b l m i =>
    have n : b ∉ (insert b l)ᶜ := by simp
    have z := zero (insert b l)ᶜ ∅ {b} (by simp) (by simp) (by simp) 0 ⟨le_rfl, pd⟩ (by simp) fun i => by simpa [width] using le_add_of_le_of_nonneg (lo i) (nonneg (insert b l)ᶜ i)
    have k := insert_compl_insert m; generalize (insert b l)ᶜ = s at n z k ⊢
    have one : exc (span R t lᶜ) (FrameWithGenericSections.frameDiagonalSum R t lᶜ ⊔ span R t s ⊓ (t b).gen r) ≤ (2 * ε * (r + 1) + θ) * unit R t lᶜ := by
      have x := step n (notMem_empty b); have y := Minors.Modules.excess_add_excess₂ (span R t (insert b s)) (span R t s ⊓ (t b).gen r) (FrameWithGenericSections.frameDiagonalSum R t (insert b s))
      rw [sup_eq_left.2 ((inf_le_inf_left _ (w b).1).trans span_insert.ge), sup_comm] at y
      simp only [union_empty, union_singleton, mem_singleton] at z; rw [← insert_empty_eq, euler_insert _ _ (notMem_empty b)] at z
      rw [zeros] at x; simp only [kernel, inf_empty, inf_top_eq, insert_empty_eq] at x; simp [euler] at z
      have a := (abs_le.1 (h.rank (insert b s))).2; have c := mul_le_mul_of_nonneg_right (abs_le.1 (h.rank s)).1 (mul_nonneg r.cast_nonneg (h.size b).le)
      rw [width, sum_insert n, add_comm (t b).frame.width, ← add_assoc, ← width] at a
      rw [← k]; rw [unit_insert n] at a z ⊢; linarith [(abs_le.1 z).2]
    have e := h.excess_inf_finsetInf_eq_mul_prod w (disjoint_compl_left (a := l)) (Y := FrameWithGenericSections.frameDiagonalSum R t lᶜ ⊔ span R t s ⊓ (t b).gen r) (fun _ a b => (on_star a b).1) fun _ x y =>
      Class.sup _ (on_star x y).2 (Class.inf _ (on_star x fun a m => y a (k ▸ mem_insert_of_mem m)).1 (On.mono (w b).2 (y b (mem_compl.2 m))))
    have far {X} (o : ∀ a ∈ l, On (t a).sitesᶜ X) : Indep (X : Ω.Sub Unit) (l.inf (t · |>.gen r)) := (Class.finsetInf (Apart X) fun a m => On.indep_compl (w a).2 (o a m) :).symm
    have cut (X Y B : Ω.Sub Unit) : exc (X ⊓ B) Y = exc (X ⊓ B) (Y ⊓ B) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, inf_right_comm]
    rw [cut, Indep.sup_inf (far fun a m => (off (by simpa)).2) (far fun a i => Class.inf _ (off fun z => mem_compl.1 (k ▸ mem_insert_of_mem z) i).1
      (On.mono (w b).2 (h.apart (ne_of_mem_of_not_mem i m)).subset_compl_left)), inf_assoc] at e
    replace e := (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_of_left_le (sup_mono (subset_univ _))) _)).trans_eq e
    simp only [gen, prod_mul_distrib, prod_const] at e
    have q := prod_pos (s := l) fun a _ => h.size a; have u := h.unit_pos lᶜ
    have z := unit_union (R := R) (t := t) (disjoint_compl_left (a := l)); rw [union_comm, union_compl] at z
    grw [one, show (r : ℝ) ^ #l ≤ (r + 1) ^ _ from (pow_le_pow_left₀ (b := (r + 1 : ℝ)) r.cast_nonneg (by simp) _).trans
      (pow_le_pow_right₀ (by simp) ((card_le_univ l).trans card))] at e
    grw [excess_triangle₄ _ (FrameWithGenericSections.frameDiagonalSum R t univ ⊔ span R t lᶜ ⊓ l.inf (t · |>.gen r)), i, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left (a := FrameWithGenericSections.frameDiagonalSum R t univ))]
    rw [inf_insert, card_insert_of_notMem m, z]; push_cast; rw [← FrameWithGenericSections.frameDiagonalSum] at e; linarith
  · have z := (abs_le.1 (zero eᶜ e ∅ (by simpa using disjoint_compl_left) (by simp) (by simp) δ ⟨pd, le_rfl⟩ a b)).2
    simp only [notMem_empty, ↓reduceIte, empty_union, union_comm eᶜ, union_compl] at z
    change zeros R t eᶜ e (fun _ => 2) ≤ _
    have : 0 ≤ r * (c * δ + θ) := by positivity
    nlinarith [(abs_le.1 (vol eᶜ e (fun _ => 2) (by simp) a b)).2]
  have m : b ∉ e := mem_compl.1 (k ▸ mem_insert_self ..)
  have d : Disjoint s e := (disjoint_insert_left.1 (k ▸ disjoint_compl_left)).2
  have x := (abs_le.1 (zero s e ∅ (by simpa) (by simp) (by simp) δ ⟨pd, le_rfl⟩ a l)).1
  have y := (abs_le.1 (zero s e {b} (by simp [n, d]) (by simpa) (by simp) δ ⟨pd, le_rfl⟩ a l)).2
  have all : insert b (s ∪ e) = univ := by rw [← insert_union, k, union_comm, union_compl]
  have wide : width t eᶜ = width t s + (t b).frame.width := by rw [← k, width, sum_insert n, add_comm]; rfl
  have same : euler G (t · |>.frame.width) (fun a => if a = b then r else 2) e = euler G (t · |>.frame.width) (fun _ => 2) e := by
    unfold euler; congr! 6 with _ _ _ a i; exact ite_eq_right (ne_of_mem_of_not_mem (mem_sdiff.1 i).1 m)
  simp only [notMem_empty, ↓reduceIte, empty_union, mem_singleton, ← insert_eq, union_insert, all, euler_insert _ _ m, same, add_assoc, ← wide] at x y
  have z := (abs_le.1 (vol eᶜ e (fun _ => 2) (by simp) a fun i => (l i).trans (by simpa [wide] using (Frame.width_pos _ i).le))).1
  refine le_trans ?_ (excess_mono₃ (inf_le_inf_left _ (w b).1) le_rfl)
  conv_rhs => rw [← k, step n m]
  replace z := mul_le_mul_of_nonneg_right z U.le; replace l₂ := mul_le_mul_of_nonneg_right l₂ U.le
  rw [← all, unit_insert (by simp [n, m])] at y z l₂ ⊢
  linarith [mul_le_mul_of_nonneg_right x (mul_nonneg r.cast_nonneg (h.size b).le)]

attribute [-instance] Subtype.instDecidableEq in
set_option maxHeartbeats 800000 in
theorem _root_.SteinbergForms.FrameWithGenericSections.exists_areGood (G : DimGroup) : ∃ (r : ℕ → ℕ) (δ : ℕ → ℝ), (∀ v, 0 < δ v) ∧ ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type}
    [MulAction G P] (S : Variety Ω G P) [S.Smooth] (F : S.Ground), ∀ n > 0, ∃ good, FrameWithGenericSections.AreGood F r δ n good := by
  let r (v : ℕ) := G.gens (v * v); let c (v : ℕ) := |G.loss (v * v)| / v * |G.vol fun _ => v|
  have tiny {f : ℝ → ℝ} {u} (p : 0 < u) (c : Continuous f := by fun_prop) (z : f 0 = 0 := by simp) : ∀ᶠ x in 𝓝[>] 0, f x ≤ u :=
    nhdsWithin_le_nhds ((c.tendsto' 0 0 z).eventually_le_const p)
  choose δ pos small using fun v : ℕ => (eventually_mem_nhdsWithin.and (eventually_imp_distrib_left.2 fun p : 0 < v =>
    (eventually_euler G v (ε := (v : ℝ)⁻¹ / 2) (by positivity)).and ((tiny (f := fun δ => δ / v) (u := (8 * (v * v : ℕ) : ℝ)⁻¹) (by positivity)).and
      (tiny (f := fun δ => (r v + 1) * (c v * δ)) (u := (v : ℝ)⁻¹ / 4) (by positivity))))).exists
  refine ⟨r, δ, pos, ?_⟩
  intro Ω _ _ _ P _ S _ F n p
  obtain ⟨N, big, two, gens⟩ := ((eventually_ge_atTop n).and ((eventually_ge_atTop 2).and ((Iic n).eventually_all.2 fun v _ => eventually_ge_atTop (r v)))).exists
  obtain ⟨V, bound⟩ := (isCompact_Icc (a := (0 : Width)) (b := fun _ => n)).bddAbove_image G.continuous_vol.continuousOn
  obtain ⟨θ, (q : 0 < θ), l₀, l⟩ := (eventually_mem_nhdsWithin.and ((tiny (f := (4 * ·)) (u := (n : ℝ)⁻¹) (by positivity)).and ((Icc 1 n).eventually_all.2 fun v m =>
    (tiny (f := fun θ => n * ((2 * θ * (r v + 1) + 4 * θ) * (r v + 1) ^ n)) (u := (n : ℝ)⁻¹) (by positivity)).and
      (tiny (f := fun θ => (r v + 1) * (4 * θ)) (u := (v : ℝ)⁻¹ / 4) (have := (mem_Icc.1 m).1; by positivity))))).exists
  obtain ⟨ε, (e : 0 < ε), e₁, e₂, e₃⟩ := (eventually_mem_nhdsWithin.and ((tiny (f := id) q).and ((tiny (f := (· * V)) q).and
    (tiny (f := fun ε => (N + 1) ^ (N + 1) * ((2 * (V + 2 * ε) + 10) * ε)) q)))).exists
  obtain ⟨η, (h : 0 < η), reg, posi⟩ := (eventually_mem_nhdsWithin.and ((S.scalars.regular (n + 1) ε e).and
    ((Icc 1 n).eventually_all.2 fun v m => S.scalars.positive (n + 1) (v * v) (have := (mem_Icc.1 m).1; by positivity) ε e))).exists
  obtain ⟨κ, k, near⟩ := Metric.eventually_nhds_iff.1 <| (isCompact_Icc (a := (0 : Width)) (b := fun _ => n)).eventually_forall_of_forall_eventually (x₀ := (0 : Width))
    (P := fun x w => |G.vol (w + x) - G.vol w| ≤ ε) fun _ _ => (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const e
  have b := S.bound_pos
  obtain ⟨μ, (m : 0 < μ), m₁, m₂, m₃⟩ := (eventually_mem_nhdsWithin.and ((tiny (f := id) (u := η * (n : ℝ)⁻¹) (by positivity)).and
    ((tiny (f := fun μ => S.bound * (n * μ)) (u := (n : ℝ)⁻¹) (by positivity)).and (tiny (f := fun μ => S.bound * (n * μ)) (half_pos k))))).exists
  refine ⟨{t | t.frame ∈ F.frames ∧ S.Fits t.frame t.cell ∧ (∀ r, Best F t.sites (ε * t.size) t.frame t.cell (t.gen r)) ∧ (∀ r ≤ N, rk (t.gen r) = r * t.size) ∧
    0 < t.size ∧ t.cell.peak ≤ η • t.frame.width ∧ ∀ i, t.cell.peak i ≤ μ}, (·.1), fun h r => (h.2.2.1 r).const, fun h r l => h.2.2.2.1 r (l.trans big),
    fun ⟨a, b, c, d, e⟩ g => ⟨F.move_mem a g, b.move g, (c · |>.move g), fun r l => ((perm g).rk_eq _).trans (d r l), e⟩, fun {w} w' p => ?_, ?_⟩
  · filter_upwards [Cell.thin_ne_zero, Cell.thin_support S.nhd_mem, Cell.thin_peak_le (p.smul (inv_pos.2 b)), Cell.thin_peak_le (p.smul h), Cell.thin_peak_le (w := fun _ => μ) fun _ => m,
      (Cell.tendsto_area_thin.const_mul (N : ℝ)).eventually_le_const (u := G.vol w) (by simpa using G.vol_pos p)] with ψ ne supp x y z area T mem wide
    have f : S.Fits T ψ := ⟨F.subset mem, supp, ((le_inv_smul_iff_of_pos b).1 x).trans wide.1⟩
    have s := mul_pos T.unit_pos (Cell.area_pos.2 ne)
    obtain ⟨U, A, u, mono, best, rank⟩ := exists_chain mem f s.le N (by
      rw [T.rk_space, mul_left_comm]; exact mul_le_mul_of_nonneg_left (area.trans (G.vol_mono p.le wide.1)) T.unit_pos.le) (mul_pos e s)
    exact ⟨⟨T, ψ, U, A, u, (best 0).subset, (best · |>.on_sub), (best · |>.le), mono one_le_two⟩, ⟨mem, f, best, rank, s, y.trans (smul_le_smul_of_nonneg_left wide.1 h.le), z⟩, rfl, rfl⟩
  intro α _ dec R t v mem good off apart card le wide
  let o : LinearOrder α := .lift' _ (Fintype.equivFin α).injective; clear_value o
  obtain rfl : dec = o.toDecidableEq := Subsingleton.elim ..
  choose mems fits best rank size thin peak using good
  have nonneg (s) : 0 ≤ width t s := sum_nonneg fun _ _ => (Frame.width_pos _).le
  have top (s) (i) : R.width i + width t s i ≤ v :=
    (add_le_add le_rfl (sum_le_univ_sum_of_nonneg (s := s) (fun a => (t a).frame.width_pos.le) i)).trans (wide i).2
  have pv : (0 : ℝ) < v := (add_pos_of_pos_of_nonneg (R.width_pos 0) (nonneg ∅ 0)).trans_le (top ..)
  have mv : v ∈ Icc 1 n := mem_Icc.2 ⟨Nat.cast_pos.1 pv, le⟩
  have lo (i) : (n : ℝ)⁻¹ ≤ R.width i := (wide i).1.trans' (by gcongr)
  have box (s) : R.width + width t s ∈ Set.Icc 0 fun _ => (n : ℝ) := ⟨add_nonneg R.width_pos.le (nonneg s), fun i => (top s i).trans (Nat.cast_le.2 le)⟩
  have load (s : Finset α) (i) : ∑ a ∈ s, (t a).cell.peak i ≤ n * μ := (sum_le_card_nsmul _ _ _ fun a _ => peak a i).trans (by grw [nsmul_eq_mul, card_le_univ, card])
  have star : IsThin F R t (V + 2 * ε) ε := ⟨mem, fits, size, best, off, apart, fun i => by grw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, load, m₂, lo], fun s c l => by
    rw [sum_add_distrib, ← add_assoc, ← smul_sum]; refine near ((dist_pi_lt_iff k).2 fun i => ?_) _ (box s)
    have z := sum_nonneg (s := s) fun a _ => (t a).cell.peak_nonneg i
    simp only [Pi.zero_apply, dist_zero_right, Pi.smul_apply, Finset.sum_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg z]
    grw [l, load, m₃]; exact half_lt_self k, fun s => add_le_add (bound ⟨_, box s, rfl⟩) le_rfl, e⟩
  have fit (s e) : (twigs t s e).Fits S.toFrames (frames R t _) η fun _ => v := ⟨star.wide, Option.forall.2 ⟨fun i => by simpa [width, frames] using top ∅ i,
    fun a i => (le_add_of_nonneg_left (R.width_pos i).le).trans (by simpa [width, frames] using top {a.1} i)⟩, fun _ => (fits _).small,
    fun _ => ⟨fun i => (peak _ i).trans (m₁.trans (mul_le_mul_of_nonneg_left (lo i) h.le)), thin _⟩⟩
  have few (s : Finset α) : Fintype.card (Option s) ≤ n + 1 := by simpa using (card_le_univ s).trans card
  have pw : Width.Pos fun _ => (v : ℝ) := fun _ => pv
  have vol : ε * G.vol (fun _ => v) ≤ θ := (mul_le_mul_of_nonneg_left (bound ⟨_, ⟨pw.le, fun _ => Nat.cast_le.2 le⟩, rfl⟩) e.le).trans e₂
  obtain ⟨s₁, s₂, s₃⟩ := small v (mem_Icc.1 mv).1; replace gens := gens v (mem_Iic.2 le)
  refine star.obey (θ := 4 * θ) (c := c v) card (rank · _ gens) (wide · |>.1) (by positivity) (by positivity) (pos v).le (fun s => ?_) (fun s u b d d' one x m narrow sum => ?_)
    (fun s e ρ a b c => s₁ a (fun a m i => ⟨(Frame.width_pos _ i).le, b a m i⟩) fun i => ⟨(le_add_of_nonneg_right (by positivity)).trans (c i), top s i⟩)
    ((l v mv).1.trans' (by gcongr; exact e₁)) (by linarith [(l v mv).2])
  · have k := reg _ _ _ _ _ _ (few _) (by simpa using (few s).trans' (by simp)) (fit sᶜ s)
    rw [Fintype.card_coe, twigs_unit pw] at k
    replace k := star.regular (ρ := 1) mems (rank · 1 (by omega)) (fun _ => one_le_two.trans two) (card.trans big) e₃ k disjoint_compl_left
    rw [union_comm, union_compl] at k; exact k.trans (by nlinarith [star.unit_pos univ])
  have ρ (a : α) : (if a ∈ b then r v else 2) ≤ N := by split <;> assumption
  have w (i) : (twigs t s (b ∪ u)).width (frames R t _) i = (t i).frame.width := sum_singleton ..
  have k := posi v mv _ _ _ _ _ _ none (b.subtype _) (x / v) (few _) (fit s (b ∪ u)) (fun _ => ⟨rfl, (fits _).small⟩) (fun _ => Option.ne_none_iff_exists.1) (fun _ => rfl)
    ((card_subtype ..).trans_le ((card_filter_le ..).trans one)) ⟨div_nonneg m.1 pv.le, by grw [m.2, s₂]⟩
    (fun a n i => by simpa [w, pv.ne'] using narrow a ((mem_union.1 a.2).resolve_left (by simpa using n)) i) (fun _ => by simpa [twigs, pv.ne', -univ_eq_attach] using m.1) <| by
      have z : ∑ i ∈ (b.subtype (· ∈ b ∪ u))ᶜ, (t i).frame.width = width t u := (sum_map _ (.subtype _) (t · |>.frame.width)).symm.trans
        (sum_congr (by ext a; have : a ∈ b → a ∉ u := (disjoint_left.1 d' ·); simp; tauto) fun _ _ => rfl)
      simp only [w, z, Fintype.sum_option]; simp only [frames, Option.elim'_none, Option.elim'_some, sum_coe_sort _ (t · |>.frame.width)]
      refine ⟨fun i => ?_, top _⟩
      have := sum i; rw [sum_union d]; simp [width, pv.ne'] at this ⊢; linarith
  simp only [Fintype.card_coe, twigs_unit pw, mem_subtype] at k
  refine (star.positive mems (fun a => rank a _ (ρ a)) ρ (card.trans big) e₃ k d).trans ?_
  have a := star.unit_pos (s ∪ (b ∪ u)); have z := G.vol_pos pw; have := m.1
  rw [← mul_assoc, ← add_mul]; gcongr ?_ * _
  simp only [twigs, compl_univ, prod_empty, c, abs_of_pos z]; grw [← le_abs_self]; linear_combination vol

end SteinbergForms.Cycle.Good
