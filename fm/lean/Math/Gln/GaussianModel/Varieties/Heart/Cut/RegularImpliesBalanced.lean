import Gln.GaussianModel.Varieties.Heart.Cut.TranslatedCut
import Gln.GaussianModel.Varieties.Heart.Cut.Generation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked
open Fintype (card)
open FormsAsCovers.Hall.Angles (RankFn dim_rankFn rank_of_above rank_of_below')
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α : Type} [OpField R] [Algebra Qbar R] [Fintype α] {n m l : ℕ} [NeZero n] {s : Scale S.width} {θ : ℝ} {a c : ℤ}

theorem relation_le {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (σ : Stability D) {A E : D} (p : A ⟶ E) (low : σ.below 0.1 A) (high : σ.above (-0.1) E) :
    |σ.rk 0 E - σ.rk (-(π / 3)) E - σ.rk (π / 3) E| ≤ σ.rk (π / 3) E - (σ.rankFn (π / 3)).r p := by
  have := pi_gt_d2; have t := σ.isTri (π / 6) E
  have add (θ) (_ : -(π / 3) ≤ θ) (_ : θ ≤ π / 3) : σ.rk θ E = σ.proj θ (σ.lo (π / 6) E) + σ.rk θ (σ.hi (π / 6) E) := by
    rw [← σ.rk_eq_proj (high.between_lo _).mono, ← dim_rankFn, ← RankFn.exact _ t, rank_of_above t (σ.above_hi ..), rank_of_below' t (σ.below_lo ..), dim_rankFn, dim_rankFn]
  obtain ⟨u, rfl⟩ := t.lift p (low.perp (σ.above_hi ..) (by linarith) _)
  have le := rk_le_rk (σ.ae_of_above (σ.above_hi (π / 6) E)) 0 2 (π / 3) fun t _ => by arches (t - 0) (t - π / 3)
  grw [RankFn.left, RankFn.le_tgt, dim_rankFn, σ.rk_eq_proj (high.between_lo _).mono, add 0, add (π / 3), add (-(π / 3)), σ.rk_of_above (θ := -(π / 3)) (σ.above_hi ..)] <;> try linarith
  simp only [Stability.proj, cos_zero, sin_zero, cos_neg, sin_neg, cos_pi_div_three]
  exact abs_le.2 (by constructor <;> linarith [σ.rk_nonneg 0 (σ.hi (π / 6) E)])

omit e in
theorem mul_widen {I : Ideal X.A} {v} (h : v ∈ widen R I) (f) : f * v ∈ widen R I := mul_mem_baseChange (P := ⊤) (Q := I.restrictScalars Qbar) (fun _ _ _ => I.mul_mem_left _) (by simp) h

theorem matrix_conditions {β γ : Type} [Fintype β] [Fintype γ] {W : γ → Option S.Spot × (α → R)} {a b} {u : Matrix β α (Forms X R)} {h : Maps (formed X R) a b u}
    (z : ∀ i k, Matrix.vecMul (u i) (constant X (W · |>.2)) k ∈ widen R (condIdeal X n (W k).1)) : matrix u h ≫ conditions n W b = 0 := by
  refine ObjectProperty.hom_ext _ (((Cx.of X R).map_comp ..).symm.trans ((congrArg _ (row_ext fun v => ?_)).trans ((Cx.of X R).map_zero ..)))
  change Points.proj _ b (strict _ _ (strict _ _ _)) = 0
  rw [strict_row, strict_row, Matrix.vecMul_vecMul, Points.proj_eq_zero]
  exact fun k => sum_mem fun i _ => mul_widen (z i k) (v i)

variable (X n) in
abbrev lineSol (W : Conds S.Spot R α) [Fintype W] := solved n (constant X fun k : W => k.1.2) fun k => condIdeal X n k.1.1

variable (X m) in
theorem Rig.eventually_generated (G : Rig R s θ l) (ha : 2 * S.width + 5 ≤ a) (hc : m ≤ c) : ∀ᶠ N : ℕ in .atTop, ∀ {n} [NeZero n] (_ : Setup X R n m s) (z : Place X R n)
    {α : Type} [Fintype α] (W : Conds S.Spot R α) [Fintype W] {k} (u : Matrix (Fin k) α _), ∀ ε ≥ 0, (∀ p ∈ Set.Icc (c - m - S.width) N, (lineSol X n W).defect p ≤ ε) →
      (∀ q : ℕ, c - m + q ≤ N → exc ((lineSol X n W).deg (c - m + q)) ((rows _ (forms X R ((q : ℤ) • (polar X n).deg))).map ((Probe.self X R).mat u)) ≤ (S.width + 2) ^ q * ε) →
      exc ((G.marked z (a + c)).sol W) ((rows _ ((z.kernel G.K).plain.deg (a • (polar X n).deg + 0 • e.step + (m : ℤ) • (polar X n).deg))).map ((z.kernel G.K).plain.mat u)) ≤
        N * (card z.μ * ε) := by
  obtain ⟨M, C, exact⟩ := G.K.exists_exact X
  obtain ⟨q, hq⟩ := Int.le.dest (show c - m ≤ G.K.tw 2 + (a + c) by have := G.le 2; omega)
  filter_upwards [(Finset.Iic (M + 2)).eventually_all.2 fun p _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (G.K.tw p + (a + c + M)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C + card (G.K.cx.V 2) * (S.width + 2) ^ q)] with N far big n _ Z z α _ W _ k u ε ε0 small gen
  replace exact := exact z _ _ (a + c) ε ε0 fun p _ q _ => small _ (by have := G.le p; have := far p (by simp; omega); simp; omega)
  replace gen := gen q (by have := far 2 (by simp); omega)
  have i := (isInduced_changeCoefficients (odd z.e) X.A).each α
  rw [exc, ← rdim_rise_eq i, ← rdim_rise_eq i (A := _ ⊓ _), rise_inf i, ← solved_changeCoefficients, ← map_rise (mat_changeCoefficients _ u), rise_pi, ← exc, hq, forms, rise_baseChange] at gen
  rw [← excess_map_of_injective₂ (f := (flipRows R (Forms X R) α _).toLinearMap) (flipRows ..).injective]
  refine (excess_mono₄ ?_ ?_).trans ((excess_triangle₅ _).trans ((add_le_add exact (excess_map_le₄.trans (excess_pi₂.trans_le (mul_le_mul_of_nonneg_left gen (Nat.cast_nonneg _))))).trans
    (by grw [← big]; simp; exact le_of_eq (by ring))))
  · rintro _ ⟨v, h, rfl⟩
    obtain ⟨top, cond⟩ := (mem_sol _).1 h
    refine ⟨fun p t => ⟨fun a _ => add_smul (G.K.tw 1) _ (polar X n).deg ▸ (top a).1 p t, fun ⟨⟨j, f⟩, k⟩ _ => ?_⟩,
      funext₂ fun q a => (z.turned_apply ..).trans ((Probe.mat_apply ..).symm.trans (congrFun (top a).2 q))⟩
    suffices (G.marked z (a + c)).form f v p ∈ widen R (condIdeal X n j) by rwa [form_apply, Finset.sum_apply, Probe.mat_apply] at *
    obtain _ | j := j
    · rw [show (G.marked z (a + c)).form f v = 0 from cond _ k]; exact zero_mem _
    exact (Z.regularSaturatedFrom₂.mem j (by convert polar_mem (X := X) (n := n) (a := G.K.tw 1 + a + c - m) (by have := G.le 1; omega) using 1; dsimp only; module)
      (((G.marked z _).form_mem f top).1 p t)).1 (cond _ k p t)
  rintro _ ⟨_, h, rfl⟩
  obtain ⟨v, mem, rfl⟩ := (map_rows ..).ge h
  refine ⟨_, ⟨fun i => (Probe.self X R).mat (z.d G.K 1) (v · i), fun i t => (Z.plain_eq G z ?_).ge (mem_map_of_mem fun p _ => (congrArg (forms X R) ?_).le (mem p t i t)), rfl⟩,
    funext fun p => .trans (funext fun _ => ?_) (z.turned_mat ..)⟩
  · convert polar_mem (X := X) (n := n) (sub_nonneg.2 ha) using 1; module
  · rw [eq_sub_of_add_eq' hq]; module
  simp [Probe.mat_apply, z.turned_apply, (z.kernel G.K).plain_act, Place.d, Finset.sum_mul]

set_option maxHeartbeats 800000 in
variable (X) in
theorem ThreeBundles.eventually_balances (P : ThreeBundles R m s l) (ha : a = 2 * S.width + 7) : ∀ᶠ N : ℕ in .atTop, ∀ {n} [NeZero n] (_ : Setup X R n m s) (z : Place X R n)
    {α : Type} [Fintype α] (T : Marked.Formula S.Spot R α),
      letI x := P.src.marked z (a + P.c)
      letI y := P.tgt.marked z (a + P.c)
      letI M (a : ℤ) := P.mid.marked z (a + P.c)
      rdim R (x.val T) ≤ 2 * rdim R (y.val T) ∧ ∀ (W : Conds S.Spot R α) [Fintype W], ∀ ε ≥ 0, (∀ p ∈ Set.Icc (P.c - m - S.width : ℤ) N, (lineSol X n W).defect p ≤ ε) →
        letI δ := N * (card z.μ * ε)
        (∀ i ≤ l, exc (y.sol W) (y.val T) + exc ((M (a + i)).sol W) ((M (a + i)).val T) / 20 ≤ 2 * exc (x.sol W) (x.val T) + 2 * δ) ∧
        |∑ i ∈ .range (l + 1), rdim R ((M (a + i)).sol W) - rdim R (x.sol W) - rdim R (y.sol W)| ≤ δ ∧
        ∀ i, a - 1 ≤ i → i ≤ a + l + S.width → kosHom (axis X α n _) (M · |>.sol W) ⊥ i ≤ card (Finset (Fin (S.width + 1))) * (3 * δ) := by
  have high := P.high; have wide := P.wide
  have c : (m : ℤ) ≤ P.c := by omega
  have gen {θ l} (G : Rig R s θ l) := (Finset.Icc (a - 1) s.v).eventually_all.2 fun a h => G.eventually_generated X m (a := a) (by simp at h; omega) c
  filter_upwards [gen P.tgt, gen P.mid] with N g₁ g₂ n _ Z z α _ T
  clear gen
  have := Z.small; have := pi_gt_three; have := T.finite.fintype
  have near (i) : 0 + (Layers.one X).ht i ≤ n := n.zero_le
  have turn (i : Fin (l + 1)) := Z.turns (a := a + i.1) z near (abs_le.2 (by omega))
  obtain ⟨F, w⟩ : ∃ F : _ → _ → _, ∀ θ a, ((s.lines R).rankFn θ).comap (z.lines (.one X) 0 a) = F θ a := ⟨_, fun _ _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ∀ {θ l}, Rig R s θ l → ℤ → _, ∀ {θ l} (G : Rig R s θ l) a, (G.view z (.one X) 0).rank a = r G a := ⟨_, fun _ _ => rfl⟩
  have eq {θ l} (G : Rig R s θ l) (a) {A B} (f : A ⟶ B) : (r G a).r f = ∑ i : Fin (l + 1), 2 * (F θ (a + i.1)).r f := by simp only [← w, ← hr]; exact G.rank_eq ..
  have one (a) {A B} (f : A ⟶ B) : (r P.mid a).r f = 2 * (F 0 a).r f := by simp [eq]
  obtain ⟨E', f', t⟩ := IsTri.cocone (conditions n (Subtype.val : T.conds → _) ((P.c : ℤ) • (polar X n).deg))
  have d : Defines s _ T := Z.defines c T t
  generalize f' ≫ matrix _ (maps_constant T.out.transpose _) = f' at d
  refine ⟨?_, fun W _ ε ε0 small => ?_⟩
  · rw [← (d.gives _ z a).rank, ← (d.gives _ z a).rank, hr, hr, eq, eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ zero_le_two
    simp only [← w, RankFn.comap_r]; exact narrow_sub ((turn i).above (Z.narrow_free c).1).mono _
  obtain ⟨_, v, t'⟩ := IsTri.cone f'
  obtain ⟨E, f, t⟩ := IsTri.cocone (conditions n (Subtype.val : W → _) ((P.c : ℤ) • (polar X n).deg))
  have above := (Z.narrow (Points.fin _) (Z.regularSaturatedFrom₂.points (c := (P.c : ℤ) • _) (by rw [zero_add, ← sub_smul]; exact polar_mem (by omega)) fun k : W => k.1.1)).1
  have sol {θ l} (G : Rig R s θ l) (i) (h : a - 1 ≤ i) : G.Gives z 0 i f ((G.marked z (i + P.c)).sol W) := by
    rw [Rig.Gives, ← val_whole _ W.toFinite]
    refine (congrArg _ ((z.kernel G.K).val_one ..)).mp ?_
    rw [val_whole, show (i + P.c) • (polar X n).deg = i • (polar X n).deg + 0 • e.step + (P.c : ℤ) • (polar X n).deg by module]
    exact View.yields_sol Z.regularSaturatedFrom₂ (G.le 1) (Setup.room (by omega)) (RankFn.isExact _ t)
  obtain ⟨k, u, mem, gen⟩ := exists_generators n (constant X fun k : W => k.1.2) (fun k => condIdeal X n k.1.1) (P.c - m)
  have maps : Maps (formed X R) ((m : ℤ) • (polar X n).deg) ((P.c : ℤ) • (polar X n).deg) u := fun i j => sub_smul (P.c : ℤ) m (polar X n).deg ▸ (mem i).1 j trivial
  obtain ⟨p, fac⟩ := t.lift (matrix u maps) (matrix_conditions fun i k => Probe.self_mat _ (u i) ▸ (mem i).2 k trivial)
  replace gen (q) (h : P.c - m + (q : ℕ) ≤ (N : ℤ)) := gen ε ε0 q fun p k => small p ⟨k.1, k.2.trans h⟩
  have onto {θ l} (G : Rig R s θ l) (i) (h : a - 1 ≤ i ∧ i ≤ s.v) : (r G i).r f - (r G i).r (p ≫ f) ≤ exc ((G.marked z (i + P.c)).sol W)
      ((rows _ ((z.kernel G.K).plain.deg (i • (polar X n).deg + 0 • e.step + (m : ℤ) • (polar X n).deg))).map ((z.kernel G.K).plain.mat u)) := by
    rw [fac, ← Category.id_comp (matrix ..), ← hr, (sol G i h.1).rank, ((Rig.gives_top Z.twist_bound).push Z.twist_bound _).rank]
    exact sub_le_sub_left (realModuleDim_mono inf_le_right) _
  replace g₁ := (onto _ a (by omega)).trans (g₁ a (by simp; omega) Z z W u ε ε0 small gen)
  replace g₂ (i h) := (onto _ i h).trans (g₂ i (Finset.mem_Icc.2 h) Z z W u ε ε0 small gen)
  refine ⟨fun i le => ?_, ?_, fun i _ _ => ?_⟩
  · rw [← (sol _ a (by omega)).exc (d.gives _ z a) t', ← (sol _ a (by omega)).exc (d.gives _ z a) t', ← (sol _ (a + i) (by omega)).exc (d.gives _ z _) t', hr, hr, hr]
    suffices (r P.mid (a + i)).r (p ≫ f ≫ v) / 20 ≤ 2 * (r P.src a).r (p ≫ f ≫ v) - (r P.tgt a).r (p ≫ f ≫ v) by
      linarith [g₂ (a + i) (by omega), (r P.tgt a).frobenius p f v, (r P.mid (a + i)).frobenius p f v, (r P.src a).right p (f ≫ v), (r P.tgt a).right p f]
    have each (i : Fin (l + 1)) : (F (π / 3) (a + i.1)).r (p ≫ f ≫ v) + (F 0 (a + i.1)).r (p ≫ f ≫ v) / 20 ≤ 2 * (F (-(π / 3)) (a + i.1)).r (p ≫ f ≫ v) := by
      simp only [← w, RankFn.comap_r]; exact narrow_quotient ((turn i).below (Z.narrow_free le_rfl).2).mono _
    rw [one, eq, eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by linarith [each i, (F 0 (a + i.1)).nonneg (p ≫ f ≫ v)]) (Finset.mem_univ ⟨i, by omega⟩))
    linarith [each ⟨i, by omega⟩]
  · refine le_trans ?_ g₁
    have dim {θ l} (G : Rig R s θ l) (i) (h : a ≤ i ∧ i + l ≤ s.v) : (r G i).r f = (r G i).r (𝟙 E) := hr G i ▸ G.inj Z z near t above.mono
    grw [Finset.sum_range, Finset.sum_congr rfl fun (i : Fin (l + 1)) _ => (hr P.mid _ ▸ (sol P.mid (a + i.1) (by omega)).rank.symm).trans (dim _ _ (by omega)),
      ← (sol _ a (by omega)).rank, ← (sol _ a (by omega)).rank, hr, hr, RankFn.left, dim _ a (by omega), dim _ a (by omega)]
    simp only [one]; simp only [eq, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_two, mul_le_mul_iff_right₀ two_pos]
    simp only [← w, RankFn.r_id, RankFn.comap_dim, dim_rankFn]
    rw [RankFn.comap_r]
    exact relation_le _ _ ((turn i).below (Z.narrow_free le_rfl).2).mono ((turn i).above (t.isExt.above₁ (Z.narrow_free c).1 above)).mono
  rw [← P.mid.kosHom_once (k := 0) z]
  simpa only [Pi.bot_apply, Submodule.map_bot] using! Z.kosHom_sub (a := i) P.mid z near t above.mono p (Z.narrow_free le_rfl).2.mono (by omega) fun a _ _ =>
    ⟨sol _ a (by omega), (hr P.mid a).symm ▸ sub_le_iff_le_add'.1 (g₂ a (by omega))⟩

end GaussianVarieties.Heart
