import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.LetterColength
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Cell
open scoped NNReal

variable {F : Lin} [Tensor F] [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var} [v.Pointed]
  {E E' ψ : Profile G} {R : F.Sub Unit → Set Site} {g g' ε : ℝ}

namespace Marked
variable {X Y : Marked v.variety.const R} {Z : systems v.variety.const}

def NearlyVanishesAtGeneric (X : Marked v.variety.const R) (E : Profile G) (g : ℝ) : Prop := Nearly v E g X.N X.A (X.I (.generic _) id)

variable (o : ∀ C, On (R C) C)
include o

theorem NearlyVanishesAtGeneric.mul (h : X.NearlyVanishesAtGeneric E g) (k : Y.NearlyVanishesAtGeneric E' g') (x : X.Inside (B := .generic _) id) (y : Y.Inside (B := .generic _) id) :
    (X.mul Y).NearlyVanishesAtGeneric (E + E') (g + g') :=
  Nearly.mul h (k.copy _) (X.mul Y).const (x.mul y) X.on_N X.on_A (X.poly.on (B := .generic _) o) (X.off_N Y) (X.off_A Y)
    (On.mono ((X.off Y).poly.on (B := .generic _) o) (X.off_subset Y))

theorem NearlyVanishesAtGeneric.nearlyVanishes_adapted (h : X.NearlyVanishesAtGeneric E g) (x : X.Inside (B := .generic _) id) (d : X.sys ∣ Z) : (X.adaptedMarked Z).NearlyVanishesAtGeneric E g := by
  obtain ⟨M, p, e⟩ := adaptedMarked_eq_of_dvd d
  rw [e]; simpa using! (h.mul (Y := whole M) o Nearly.zero x (inside_whole ..)).copy p

theorem NearlyVanishesAtGeneric.join (h : X.NearlyVanishesAtGeneric E g) (k : Y.NearlyVanishesAtGeneric E g') (x : X.Inside (B := .generic _) id) (y : Y.Inside (B := .generic _) id) :
    (X.join Y Z).NearlyVanishesAtGeneric E (g + g') :=
  Nearly.sup (h.nearlyVanishes_adapted o x (X.dvd_common Y Z).1) (by
    dsimp only [Marked.join]; rw [X.fit_N_eq_source, X.fit_A_eq_kernel, ← Y.fit_N_eq_source, ← Y.fit_A_eq_kernel]; exact k.nearlyVanishes_adapted o y (X.dvd_common Y Z).2)

theorem WordSiteData.graded {N A C} (q : WordSiteData v.variety.const R N A C) (h : Nearly v E g N A C) (g0 : 0 ≤ g) (g1 : g ≤ 1) (l : C ≤ N) {ρ} (z : 0 ≤ ρ) (m : ℕ) :
    GradedAt v ρ E (m * (g * (Real.exp ρ - 1))) (q.l.source m N) (q.l.kernel m A) fun j => (q.words m ⌈j⌉₊).I (.generic _) id := by
  induction m with
  | zero =>
    obtain ⟨p, n, a⟩ := sys_eq_iff.1 q.l.sys_eq.symm
    simp only [Layout.source, Layout.kernel, ← n, ← a]
    simpa using GradedAt.nil (v := v) (E := E) (W := fun j => (q.words 0 ⌈j⌉₊).I (.generic _) id) z fun j p => by
      rw [← Nat.succ_pred_eq_of_pos (Nat.ceil_pos.2 p)]; rfl
  | succ m k =>
    have s : q.l.source (m + 1) N = q.l.source m N ⊓ perm (q.l.g m) N := by simp only [Layout.source, Finset.range_add_one, Finset.inf_insert]; ac_rfl
    have t : q.l.kernel (m + 1) A = q.l.kernel m A ⊔ perm (q.l.g m) A := by simp only [Layout.kernel, Finset.range_add_one, Finset.sup_insert]; ac_rfl
    have off {X : F.Sub Unit} (o : On q.T X) : On (q.words m 0).Tᶜ (perm (q.l.g m) X) :=
      On.compl (On.image o _) ((q.l.copies.shared m).union_left (Set.disjoint_iUnion₂_left.2 fun i lt => q.l.copies.pairwise lt.ne))
    rw [s, t]
    refine (k.cons (b := g * (Real.exp ρ - 1)) (h.copy (q.l.g m)) g0 (by rw [max_eq_left (sub_nonneg.2 g1)]; linarith) (s ▸ (q.words (m + 1) 0).const)
      (q.words m 0).countable (q.words m 0).on_N (q.words m 0).on_A (fun j => (q.words m ⌈j⌉₊).poly.on (B := .generic _) o) (off q.on_N) (off q.on_A)
      (off (On.mono (o C) q.subset))).mono (by simp [add_mul]) fun j => le_inf ?_ ?_
    · exact s ▸ (q.words_I (B := .generic _) (y := id) (o C) l ..).trans_le inf_le_left
    · simp only [Nat.ceil_sub_one]
      cases ⌈j⌉₊
      exacts [le_sup_of_le_left (by simp [words, Layout.parametrisedWords, s]), sup_le_sup_right inf_le_left _]

end Marked

theorem exists_rate {a b : ℝ} (l : a < b) : ∃ ρ > 0, a * (Real.exp ρ - 1) < ρ * b := by
  obtain ⟨ρ, h, p⟩ := ((((Real.hasDerivAt_exp 0).tendsto_slope_zero_right.const_mul a).eventually_lt_const (u := b) (by simpa)).and
    eventually_mem_nhdsWithin).exists
  exact ⟨ρ, p, (inv_mul_lt_iff₀ p).1 (by simpa [mul_left_comm] using h)⟩

namespace Cell
variable {Γ : Cell F}

theorem Valid.generic (h : Γ.Valid v.variety.toPolarised) : (Γ.term id).Valid (.generic v.variety.const) id :=
  (h.term (B := .generic _) (x := ⟨(SitedFieldEmbedding.id F).toPoint, fun _ => rfl⟩) fun _ _ => rfl).1

theorem Vanishes.eventually_ideal_nearlyVanishes (h : Γ.Vanishes v ψ) (valid : Γ.Valid v.variety.toPolarised) (c : ∀ C, (R C).Countable) (o : ∀ C, On (R C) C) {μ : ℝ}
    (z : 0 ≤ μ) (l : μ < 1) : ∀ᶠ δ in 𝓝 0, ∀ g > 0, ∀ᶠ s in atTop, ((Γ.term id).ideal v.variety.const R δ s).NearlyVanishesAtGeneric ((μ * s) • ψ) g := by
  induction h with
  | @piece N A A' C r E h =>
    obtain lt | lt := le_or_gt r (exc A' A)
    · exact .of_forall fun δ g p => .of_forall fun s => Nearly.zero.mono (le_def.2 (by simp [lt])) p.le le_rfl
    have e0 := exc_nonneg A' A
    have le := lt.trans_le valid.2.2.2.1
    have pos := e0.trans_lt le
    have q := Marked.nonempty_parameterData (k := v.variety.const) (c C) valid.1 pos
    obtain ⟨x, i, j⟩ := exists_between (show exc A' A < r - μ * (r - exc A' A) by nlinarith)
    obtain ⟨ρ, p, rate⟩ := exists_rate i
    filter_upwards [eventually_lt_nhds (sub_pos.2 j)] with δ d g g0
    filter_upwards [eventually_ge_atTop 0, (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 rate))).eventually_le_const g0]
      with s s0 small
    simp only [term, Term.ideal, id, dite_eq_left q]
    refine ((q.some.graded o (g := exc A' A / exc N A) ⟨A', h, by simp [pos.ne']⟩ (by positivity) (div_le_one_of_le₀ le.le pos.le) valid.2.2.1 p.le
      ⌊s * exc N A⌋₊).nearly (s * (r - δ)) (s * x)).mono (le_def.2 fun u => ?_) (le_trans (Real.exp_le_exp.2 ?_) small) le_rfl
    · simp only [Divisor.smul_apply, max_eq_left (mul_nonneg z s0), max_eq_left (sub_pos.2 lt).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_of_le_left (by nlinarith)) (E.nonneg u)
    · have := sub_nonneg.2 (Real.one_le_exp p.le)
      grw [Nat.floor_le (by positivity)]; exact le_of_eq (by dsimp; field_simp)
  | add _ _ a b =>
    filter_upwards [a valid.1, b valid.2] with δ a b g p
    filter_upwards [a _ (half_pos p), b _ (half_pos p)] with s a b
    exact (a.mul o b (valid.1.generic.inside o ..) (valid.2.generic.inside o ..)).mono (le_def.2 (by simp [mul_add])) (add_halves g).le le_rfl
  | inf _ _ a b =>
    filter_upwards [a valid.1, b valid.2] with δ a b g p
    filter_upwards [a _ (half_pos p), b _ (half_pos p)] with s a b
    exact add_halves g ▸ a.join o b (valid.1.generic.inside o ..) (valid.2.generic.inside o ..)
  | smul t _ a =>
    filter_upwards [a valid] with δ a g p
    obtain rfl | t0 := eq_zero_or_pos t
    · exact .of_forall fun s => Nearly.zero.mono (le_def.2 (by simp)) p.le le_rfl
    filter_upwards [(Term.tendsto_scale t0 0).eventually (a g p), eventually_ge_atTop 0] with s a s0
    rw [term, Term.smul, dite_eq_left t0]
    exact a.mono (le_def.2 fun u => by simp [mul_nonneg z s0, mul_nonneg z (mul_nonneg s0 t.coe_nonneg), mul_assoc]) le_rfl le_rfl
  | mono _ le a =>
    exact (a valid).mono fun δ a g p => (a g p).mono fun s a =>
      a.mono (le_def.2 fun u => mul_le_mul_of_nonneg_left (le_def.1 le u) (le_max_right ..)) le_rfl le_rfl

theorem Separates.le_mult {X : Sys F} (x : Separates v ε X) (top : v.field = ⊤) {t : ℝ≥0} {a : Letters F} (valid : Γ.Valid v.variety.toPolarised)
    (h : Γ.Vanishes v ((t : ℝ) • ψ)) (small : tsupport ψ ⊆ S.nhd) (thin : S.bound * ψ.peak ≤ 1) (f : a.Finite v.variety) (l : Γ.letters + .single X t ≤ a)
    {B : Fibre v.variety.const} (y : B.Rat) : (1 - ε) * ψ.area * t ^ 2 ≤ B.mult a (Γ.order y) := by
  choose R _ c o using fun C : F.Sub Unit => On.exists_countable (on_univ C)
  have oy (C) := y.x.on (o C)
  have u := (Γ.uses (k := v.variety.const) id).mono (le_self_add.trans l)
  obtain ⟨w, e⟩ := valid.term (x := y) (π := id) (y := (y.x ·)) fun _ _ => rfl
  refine le_of_tendsto (x := 𝓝[<] 1) (f := fun μ : ℝ => (1 - ε) * ψ.area * (μ * μ * t) ^ 2)
    ((Continuous.tendsto' (by fun_prop) 1 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with μ ⟨z, lt⟩
  have g : 0 < (1 - μ) / 5 := by linarith
  obtain ⟨δ, p, dies, d⟩ := ((h.eventually_ideal_nearlyVanishes valid c o z.le lt).and (eventually_lt_nhds g)).exists_gt
  refine le_of_forall_lt_imp_le_of_dense fun b lb => (Fibre.le_meanColength f ?_).trans (e ▸ ((w.approach u c oy).ideals δ p).le_mult f p)
  filter_upwards [dies _ g, eventually_ge_atTop 0,
    (((tendsto_nat_floor_mul_div_atTop (by positivity)).pow 2).const_mul _).eventually_const_le lb] with s dies s0 lb
  replace dies := dies.nearlyVanishes_adapted o (valid.generic.inside o ..) (u R δ s)
  have i := (w.inside oy δ s).adaptedMarked_inside (a.power _ s)
  have j := (valid.generic.inside o δ s).adaptedMarked_inside (a.power _ s)
  have n := ((Γ.term id).ideal _ R δ s).fit_N_eq_source (a.power v.variety.const s)
  have k := ((Γ.term id).ideal _ R δ s).fit_A_eq_kernel (a.power v.variety.const s)
  generalize ((Γ.term id).ideal _ R δ s).adaptedMarked (a.power v.variety.const s) = Y at dies i j n k
  obtain ⟨Z, e⟩ : asSystem _ X ^ ⌊μ * μ * t * s⌋₊ ∣ a.power v.variety.const s := .trans (by
    rw [Letters.power_single]; exact pow_dvd_pow _ (Nat.floor_mono (by grw [lt, lt]; linarith))) (Letters.power_dvd (le_add_self.trans l))
  grw [lb, div_pow, ← mul_div_assoc, ← n, ← k]; gcongr ?_ / _
  refine x.le_colength (s := μ * s * t) top small thin (by simpa [n, k] using f.finite_power s) Z.2
    (by rw [n, k, Sys.sys_source, e, asSystem_eq x.finite.over.top]; rfl) Y.poly Y.countable Y.on_N Y.on_A (y.isPartial id) oy o i j
    (dies.mono (le_def.2 (by simp [mul_nonneg z.le s0, mul_nonneg z.le (mul_nonneg s0 t.coe_nonneg), mul_assoc])) le_rfl le_rfl) g
    (by positivity) ((Nat.floor_le (by positivity)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right d.le (show 0 ≤ μ * s * t by positivity)]

end Cell
end SteinbergRankThree.Gauss
