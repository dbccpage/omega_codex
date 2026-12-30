import Gln.GaussianModel.RationalPoints.Isotropic.Chart
import Gln.GaussianModel.RationalPoints.Isotropic.GenericConstantMaps
import Gln.GaussianModel.RationalPoints.ProfileCalculus.KernelSlopes
import Gln.GaussianModel.RationalPoints.ProfileCalculus.SymmetryLeadingTerms
import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Rules
variable {L : Lin} [World L] {J : Type} [Fintype J] {R : Set Site} {Y Y' : L.Sub Unit} {t η δ β ε : ℝ}

structure Cell (C K : Class L) (R : Set Site) (Y Y' : L.Sub Unit) (t η δ β : ℝ) where
  (lo hi Γ D : L.Sub Unit)
  mem_lo : (K ⊓ On Rᶜ) lo
  mem_hi : (K ⊓ On Rᶜ) hi
  subq : IsSubbundlePair lo hi
  rk_eq : rk hi - rk lo = β
  slopes : h0 lo hi (-t) ≤ β * η
  const : C Γ
  mem : (K ⊓ Bdl) D
  le : D ≤ Y' ⊔ lo
  le' : D ≤ Y ⊔ hi
  ht_le : ht D ≤ β * δ
  exc_le : exc Γ D ≤ β * δ
  onto : β * (exc Y' Y - δ) ≤ exc Γ (Y ⊔ lo)

section
variable {C : Constants L} {K : Class L} (l : C.toClass ≤ K) (r : R.Countable)
include l r

theorem Cell.scale (x : Cell C.toClass K R Y Y' t η δ β) {q : ℝ} (p : 0 ≤ q) (p' : q ≤ 1) : Nonempty (Cell C.toClass K R Y Y' t η δ (q * β)) := by
  obtain ⟨S, s, u, _, _, _, _, _⟩ := Site.exists_large <| (Site.eventually_subset r).and <| (eventually_on Y).and <| (eventually_on x.lo).and <|
    (eventually_on x.hi).and <| (eventually_on x.Γ).and (eventually_on x.D)
  obtain ⟨Q, c, o, rfl⟩ := C.ample.exists_rk s p p'
  have n := C.neutral c
  have a := (adds_stair x.subq (isSubbundlePair_bot n.1) (by indep)).alike_left (by simp) n
  simp only [pow_unit, sup_bot_eq, rk_bot, sub_zero] at a
  refine ⟨x.lo, x.lo ⊔ x.hi ⊓ Q, x.Γ ⊓ Q, x.D ⊓ Q, x.mem_lo, Class.sup _ x.mem_lo (Class.inf _ x.mem_hi ⟨l c, On.mono o (by simpa)⟩), a.target,
    by rw [a.rank_eq, x.rk_eq], by grw [a.h0_eq, x.slopes, mul_assoc], C.inf x.const c, Class.inf _ x.mem ⟨l c, n.1⟩, inf_le_left.trans x.le, ?_, ?_, ?_, ?_⟩
  · grw [x.le', Indep.sup_inf (by indep) (by indep)]; order
  · grw [Indep.ht_inf (by indep) x.mem.2 n.1, n.2, x.ht_le]; simp [mul_assoc]
  · grw [isProduct_inf.excess_tensor_eq (by indep) (by indep), x.exc_le]; linarith
  · rw [excess_eq_rank_sub_rank_inf₂ (_ ⊓ Q), inf_right_comm, Indep.rk_inf (Q := Q) (by indep), Indep.rk_inf (Q := Q) (by indep), ← sub_mul, ← excess_eq_rank_sub_rank_inf₂]
    grw [← x.onto]; linarith

theorem eventually_chart (sw : C.HasSwaps) {W : Pieces L J} (o : W.StageInClass (On R)) {δ : J → ℝ} (p : 0 < ε) (e : ∑ j, W.weight j * δ j ≤ ε)
    (e' : 1 - W.size + ∑ j, W.weight j * δ j < ε) (h : ∀ j, ∃ β > 0, Nonempty (Cell C.toClass K R (W.lo j) (W.hi j) (W.shift j) ε (δ j) β)) :
    ∀ᶠ S in Site.large, ∃ τ : Chart L J, τ.sites = S ∧ τ.aux = S \ R ∧ τ.ChartInClasses C.toClass K ∧ τ.Fits K W ε := by
  have this j : ∃ n : ℕ, 0 < n ∧ Nonempty (Cell C.toClass K R (W.lo j) (W.hi j) (W.shift j) ε (δ j) (W.weight j / n)) := by
    obtain ⟨β, p, ⟨x⟩⟩ := h j
    obtain ⟨n, a⟩ := exists_nat_gt (W.weight j / β)
    have := W.nonneg j
    refine ⟨n, Nat.cast_pos.1 (a.trans_le' (by positivity)), ?_⟩
    convert x.scale l r (by positivity) (div_le_one_of_le₀ a.le (by simp)) using 2; field_simp
  choose n pos x using this
  replace x j := (x j).some
  let P := Σ j, Fin (n j)
  have sum (g : J → ℝ) : ∑ p : P, W.weight p.1 / n p.1 * g p.1 = ∑ j, W.weight j * g j := by
    simp [P, Fintype.sum_sigma, ← mul_assoc, mul_div_cancel₀, (pos _).ne']
  obtain ⟨F, c, into, small⟩ := Galois.SubField.exists_map_into (k := ⟨C.toClass, C.ample.closed, C.ample.perm⟩) C.ample.packing (.of_hasSwaps sw)
    (C.toClass.pi fun p : P => (x p.1).const) (pi fun p : P => W.lo p.1 ⊔ (x p.1).lo) p (by
      rw [excess_pi₂]
      have := (sum fun j => exc (W.hi j) (W.lo j) - δ j).ge.trans (Finset.sum_le_sum fun p _ => (x p.1).onto)
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      rw [Pieces.size, Pieces.exc] at e'; linarith)
  let f (p : P) : L.Map Unit Unit := (Lin.Map.ofMat (.pull (p, ·))).comp F
  have cf p : C.HasMap (f p) := .comp (.ofMat _) c
  filter_upwards [Site.eventually_subset r, eventually_all.2 fun j => (eventually_on (x j).lo).and (eventually_on (x j).hi),
    eventually_all.2 fun p => eventually_on (f p).graph] with S u a b
  have d p : (K ⊓ Bdl) ((f p).preimage (x p.1).D) := Class.HasMap.preimage ⟨l (cf p), (C.neutral (cf p)).1⟩ (x p.1).mem
  refine ⟨⟨P, (·.1), f, fun p => (x p.1).lo, fun p => (x p.1).hi, S \ R, S, Set.sdiff_subset, fun _ => (x _).subq,
    fun _ => On.inter (a _).1 (x _).mem_lo.2, fun _ => On.inter (a _).2 (x _).mem_hi.2, b, fun p => C.neutral (cf p)⟩, rfl, rfl,
    fun p => ⟨cf p, (x _).mem_lo.1, (x _).mem_hi.1⟩, by rwa [Set.sdiff_sdiff_cancel_left u], by simpa only [Cell.rk_eq] using sum,
    fun p => by simpa only [Cell.rk_eq] using (x p.1).slopes, (rk_mono fun v => by simp [Chart.pull, f]).trans small,
    inter fun p => (f p).preimage (x p.1).D, Class.inter _ d, ?_, ?_, Finset.inf_mono_fun fun p _ => by simpa using (f p).preimage_mono (x _).le,
    fun p v m => (f p).preimage_mono (x _).le' (mem_inter.1 m p)⟩
  · refine (ht_inter_le fun p => (d p).2).trans (.trans (Finset.sum_le_sum fun p _ => ?_) ((sum δ).trans_le e))
    exact (ht_relPreimage_le (C.neutral (cf p)).1 (x _).mem.2).trans (by simpa [(C.neutral (cf p)).2] using (x _).ht_le)
  · refine ((excess_mono₃ (fun _ _ => by simp) le_rfl).trans (excess_inter_le_sum (fun _ => ⊤) _)).trans (.trans (Finset.sum_le_sum fun p _ => ?_) ((sum δ).trans_le e))
    exact (excess_mono₃ (fun v _ => by simpa [f] using mem_pi.1 (into v) p) le_rfl).trans (((f p).excess_preimage_le₄ ..).trans (x _).exc_le)

omit l in
theorem eventually_chart_const (sw : C.HasSwaps) {W : Pieces L J} (o : W.StageInClass (On R)) (c : W.StageInClass C.toClass) (z : W.shift = 0) (p : 0 < ε) (e : 1 - W.size < ε) :
    ∀ᶠ S in Site.large, ∃ τ : Chart L J, τ.sites = S ∧ τ.aux = S \ R ∧ τ.ChartInClasses C.toClass C.toClass ∧ τ.Fits C.toClass W ε :=
  eventually_chart le_rfl r sw o (δ := 0) p (by simp [p.le]) (by simpa) fun j => ⟨1, one_pos, ⊥, ⊤, W.hi j, W.hi j, Class.bot _, Class.top _,
    isSubbundlePair_bot Bdl.top, by simp, by simp [z, h0_top, p.le], (c j).2, ⟨(c j).2, (W.subq j).2⟩, by simp, by simp, by simp [(C.neutral (c j).2).2], by simp, by simp⟩

end

variable [Sheaves L] [Places L] {Z : Flow}

theorem exists_thin {c : Curve L Z} (F : Axis c) {X : L.Sub Unit} (off : F.Off X) (bX : Bdl X) (p : 0 < η) (p' : 0 < ε)
    (hX : h1 ⊥ X (F.width - 2 * η) ≤ η * δ) : ∃ K : L.Sub Unit, ∃ m > 0, c.Alg K ∧ On F.sites K ∧ Bdl K ∧ rk (⊤ : L.Sub Unit) - rk K = m ∧
      h0 K ⊤ (-F.width) ≤ m * ε ∧ ht ((K ⊔ X) ⊓ F.Γ X) ≤ m * ε ∧ exc (F.Γ X) ((K ⊔ X) ⊓ F.Γ X) ≤ m * ε ∧ m * (rk X - δ) ≤ exc (F.Γ X) K := by
  obtain ⟨b, b₁, hb⟩ := ((eventually_ge_atTop 1).and <| (tendsto_atBot_add_const_left _ F.width tendsto_neg_atTop_atBot).eventually <|
    (tendsto_h0 (isSubbundlePair_top bX)).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨θ, pθ, val⟩ := Axis.values off (ε := ε / (4 * b) / F.width) (by have := F.width_pos; positivity)
  obtain ⟨α, dα, mα, wα, -, jets⟩ := ((c.square.eventually_diagonal pθ).and <| (c.square.eventually_mass_le p).and <|
    F.factor.jets (w := F.width) F.width_pos le_rfl (show 0 < ε / 4 by positivity)).exists
  have pα := dα.thin.profile; have m₀ := div_pos dα.mass_pos F.width_pos
  have bK : Bdl (F.K α) := F.K_eq pα ▸ F.factor.bundle_kernel_of_finite dα.fin
  have rK := F.factor.rk_jets pα wα le_rfl; have rΓ := F.rk_Γ_K off pα.profile le_rfl
  replace val := val 1 α dα.thin
  rw [c.tr_one, div_mul_comm, mul_comm] at val
  simp only [Axis.factor_T, Axis.factor_width, F.T_width, inf_top_eq, ← F.K_eq pα, pow_unit] at jets rK rΓ val
  have nΓ := c.C.neutral (F.const_Γ X)
  have eD : exc (F.Γ X) ((F.K α ⊔ X) ⊓ F.Γ X) = exc (F.Γ X) (F.K α ⊔ X) := by rw [excess_of_ge₂ inf_le_right, excess_eq_rank_sub_rank_inf₂, inf_comm]
  rw [← eD, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at val
  refine ⟨F.K α, _, m₀, F.alg_K _, F.on_K le_rfl, bK, rK, by linarith [mul_pos m₀ p'], ?_, ?_, ?_⟩
  · have x := h0_inf_le (isSubbundlePair_top (Bdl.sup bK bX)) nΓ.1 (-b)
    have y := le_h0 ⟨Bdl.inf (Bdl.sup bK bX) nΓ.1, nΓ.1, inf_le_right⟩ nΓ.1 inf_le_right le_rfl (-b)
    have z := (adds_quot_quot bK bX (On.indep_compl (F.on_K le_rfl) off.2)).h0_le_add F.width (-b)
    rw [top_inf_eq] at x; rw [← excess_of_ge₂ inf_le_right, nΓ.2] at y; rw [rK, rk_top, Nat.card_unique, Nat.cast_one] at z
    linarith [mul_le_mul_of_nonneg_left hb m₀.le, mul_nonneg (h0_nonneg (isSubbundlePair_top bK) (-F.width)) (rk_nonneg X), mul_pos m₀ p']
  · nlinarith only [exc_nonneg (F.Γ X) ((F.K α ⊔ X) ⊓ F.Γ X), val, b₁]
  have x := h0_add_le (isSubbundlePair_bot bX) (F.width - mass α) F.width; have y := mul_quot_step_le (isSubbundlePair_bot bX) (-(F.width - mass α)) (F.width - 2 * η)
  have z := rk_mono (step_le (isSubbundlePair_bot bX) (-(F.width - mass α)))
  generalize step ⊥ X _ = V at x y z
  have v : rk X - δ ≤ rk V := le_of_mul_le_mul_left (by nlinarith only [y, z, hX, mα]) p
  grw [v, div_mul_eq_mul_div, div_le_iff₀ F.width_pos, excess_eq_rank_sub_rank_inf₂]; rw [rk_bot] at x; linarith [F.rk_Γ off]

variable (c : Curve L Z) [c.Spectral] [c.spectrum.Growth] (r : R.Countable)
include r

theorem exists_single {s : ℝ} (p : 0 < s) : ∃ C : L.Sub Unit, c.Alg C ∧ On Rᶜ C ∧ Bdl C ∧ rk C = 2⁻¹ ∧ SlopesLe 0 ⊥ C (-s) ∧ ht C ≤ s / 2 := by
  obtain ⟨ψ, m, q, one, rfl⟩ := c.spectrum.exists_principal one_pos p
  obtain ⟨F, w, d⟩ := Axis.exists_eq c r two_pos
  have e : rk (F.K ψ) = 2⁻¹ := by have := F.rk_K m.profile; norm_num [w, one] at this; linarith
  refine ⟨F.K ψ, F.alg_K _, F.on_K d.subset_compl_left, F.bundle_kernel m, e, (slopesLe_iff (isSubbundlePair_bot (F.bundle_kernel m))).2 ?_, ?_⟩
  · exact le_of_eq (by simpa [F.width_pos.ne'] using F.h0_principal m q le_rfl (comass ψ))
  · simpa [e, div_eq_mul_inv] using slopesGe_zero.1 (F.slopesGe_principal m q le_rfl) ⊥

theorem exists_cell (h : IsSubbundlePair Y Y') (a : c.Alg Y) (a' : c.Alg Y') (o : On R Y) (o' : On R Y') (t : ℝ) (p' : 0 < ε) (l : ε ≤ η) :
    ∃ β > 0, Nonempty (Cell c.C.toClass c.Alg R Y Y' t (3 * η) (h1 Y Y' t / η + ε) β) := by
  have p := p'.trans_le l
  obtain ⟨n, n₀, n₁, n₂⟩ := ((eventually_gt_atTop 0).and <| (tendsto_atTop_add_const_right _ (-(2 * η)) tendsto_natCast_atTop_atTop).eventually <|
    (eventually_gt_atTop t).and ((tendsto_h1 (isSubbundlePair_bot h.1)).eventually_le_const (show 0 < η * ε / 2 by positivity))).exists
  obtain ⟨C, aC, oC, bC, rC, sC, hC⟩ := exists_single c r (sub_pos.2 n₁)
  obtain ⟨S, s, u, oS⟩ := Site.exists_large ((Site.eventually_subset r).and (eventually_on C))
  obtain ⟨F, w, d⟩ := Axis.exists_eq c s n₀
  rw [← w, ← sub_eq_add_neg] at n₂ sC hC
  have A := adds_stair h (isSubbundlePair_bot bC) (by indep)
  simp only [pow_unit, sup_bot_eq] at A
  have off : F.Off (Y ⊔ Y' ⊓ C) := ⟨by in_class, On.compl ((On S).sup (On.mono o u) ((On S).inf (On.mono o' u) oS)) d.symm⟩
  have lX : Y ⊔ Y' ⊓ C ≤ Y' ⊓ (Y ⊔ C) := by have := h.3; order
  generalize Y ⊔ Y' ⊓ C = X at *
  have bX := A.isSubbundlePair_tensor.2; have rX := A.rk_eq
  have r₀ := sub_nonneg.2 (rk_mono h.3); have δ₀ := div_nonneg (h1_nonneg h t) p.le
  rw [rC, rk_bot, sub_zero] at rX
  have hX : h1 ⊥ X (F.width - 2 * η) ≤ η * ((h1 Y Y' t / η + ε) / 2) := by
    have x := A.symm.h0_le sC (F.width - 2 * η); have y := A.ht_eq
    simp only [rC, rk_bot, ht_bot, neg_sub, sub_add_cancel] at x y
    linarith [h1_subadd (isSubbundlePair_bot h.1) A.isSubbundlePair_tensor (F.width - 2 * η), rX ▸ h0_sub_h1 Y X (F.width - 2 * η), h0_sub_h1 Y Y' t,
      mul_le_mul_of_nonneg_left hC r₀, mul_div_cancel₀ (h1 Y Y' t) p.ne']
  obtain ⟨K, m, m₀, aK, oK, bK, rK, jets, tD, eD, onto⟩ := exists_thin F off bX p (half_pos p') hX
  have B := adds_stair (isSubbundlePair_top bK) (isSubbundlePair_bot bC) (On.indep ((On _).prod (Class.bot _) oS) ((On _).prod oK (Class.top _)) d).symm
  simp only [pow_unit, sup_bot_eq, top_inf_eq] at B
  have mK : (c.Alg ⊓ On Rᶜ) K := ⟨aK, On.compl oK (d.mono_left u)⟩
  have mδ := mul_nonneg m₀.le δ₀
  refine ⟨m / 2, by positivity, K, K ⊔ C, F.Γ X, (K ⊔ X) ⊓ F.Γ X, mK, Class.sup _ mK ⟨aC, oC⟩, B.isSubbundlePair_tensor, by rw [B.rk_eq, rK, rC, rk_bot]; ring, ?_,
    F.const_Γ _, Class.inf _ (Class.sup _ ⟨aK, bK⟩ ⟨off.1, bX⟩) ⟨by in_class, by in_class⟩, by clear * - lX; order, by clear * - lX; order,
    by linarith only [tD, mδ], by linarith only [eD, mδ], ?_⟩
  · have := h0_le_add (isSubbundlePair_top bK) (show -F.width ≤ -(F.width - 2 * η - t) + -t by linarith only [p])
    grw [B.symm.h0_le sC, rC, rk_bot]; rw [rK] at this; nlinarith only [this, jets, l, m₀, p]
  have f : exc (Y ⊔ K) K = rk Y * m := by simpa [← rK, exc] using exc_pow_eq_rk_mul_one_sub (On.indep (On.mono o u) oK d)
  rw [excess_of_ge₂ h.3]; linarith only [excess_triangle₄ (F.Γ X) (Y ⊔ K) K, f, onto, congr(m * $rX)]

theorem eventually_chart_alg (sw : c.C.HasSwaps) {W : Pieces L J} (o : W.StageInClass (On R)) (a : W.StageInClass c.Alg) (p : 0 < η) (e : 1 - W.size < η)
    (e' : W.h1 W.lo W.hi 0 ≤ η ^ 2) :
    ∀ᶠ S in Site.large, ∃ τ : Chart L J, τ.sites = S ∧ τ.aux = S \ R ∧ τ.ChartInClasses c.C.toClass c.Alg ∧ τ.Fits c.Alg W (3 * η) := by
  obtain ⟨ε, ⟨q, l⟩, s⟩ := (Eventually.and (Ioo_mem_nhdsGT p) <| nhdsWithin_le_nhds <|
    (Continuous.tendsto' (f := fun ε => ∑ j, W.weight j * ε) (by fun_prop) 0 0 (by simp)).eventually_le_const p).exists
  have : ∑ j, W.weight j * (h1 (W.lo j) (W.hi j) (W.shift j) / η + ε) ≤ η + η := by
    simp only [mul_add, Finset.sum_add_distrib, mul_div_assoc', ← Finset.sum_div]
    exact add_le_add ((div_le_iff₀ p).2 (by simpa [Pieces.h1, sq] using e')) s
  exact eventually_chart (fun _ _ _ => c.alg_of_const) r sw o (by positivity) (this.trans (by linarith)) (by linarith) fun j =>
    exists_cell c r (W.subq j) (a j).1 (a j).2 (o j).1 (o j).2 _ q l.le

end GaussianFoundations.Points.Isotropic
