import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.DegreeAdditivity

namespace RankTwoForms.Heights.Complete.Frames
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Filter Topology Member MeasureTheory Component Ruzsa Near

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Surface K Q.P} (𝓕 : Complete.Frames 𝓢) {P : Type}

def CastelnuovoBound : Prop := ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 3), ∀ z > 0, ∀ ν > 0, ∀ᶠ y in 𝓝[>] 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ θ > 0, ∀ᶠ σ in atTop,
  ∀ a ∈ Set.Icc (ν * σ / 2) (ν * σ), ∀ b ∈ Set.Ioc 0 (y * σ), ∀ m : Component.Level, 0 ≤ m → ∫ Λ, m Λ ≤ b → ∀ O Z, Small S y O →
    Q.Evaluates (𝓢.w + 𝓢.g) (sysOver S f ((S.act (.of 1 σ)).sysMap O)) Z → (∀ x, Z.rank x = O.rank) → ∃ η > 0, ∀ᶠ X in 𝓕.frames a b,
      ∀ (V : Space K Q.P) Y, V.Valid → V.toSample₂ = Z * (Q.near σ).plain (box z ρ n) → Disjoint V.sites X.sites → Y ≤ X.lat → Lies V.sitesᶜ Y →
        X.defect 𝓢 m b Y ≤ η → letI μ := (ν + z) * σ * (b + θ - (∫ Λ, m Λ) + z)
        (V • X).hull 𝓢 (b + θ) (μ / ε) (V.lat * Y) ≤ (1 + 9 * ε) * θ * μ

variable {Q 𝓕}

theorem _root_.RankTwoForms.Component.Ruzsa.Tight.hull_le {w : Weight P} [w.IsMean] {X V : Ruzsa.AmbientSystem K P} {X' V' Y} {θ ε a A c : ℝ} (h : Tight w θ (ε ^ 3) X' V' a A)
    (x : X.Valid) (v : V.Valid) (ix : X.IsPlainLatticeOf X') (iv : V.IsPlainLatticeOf V') (d : Disjoint X.sites V.sites) (l : Y ≤ X.lat) (y : Lies X.sites Y) (p : 0 < θ)
    (e : ε ∈ Set.Ioc 0 (1 / 3)) (a0 : 0 < a) (A0 : 0 < A) (c0 : 0 ≤ c)
    (curve : (X * V).hull w (fun _ => θ) ((1 - ε) * A * c / ε ^ 2) (Y * V.lat) ≤ (1 + ε) ^ 2 * A * θ * c) :
    X.hull w (fun _ => θ) (a * c / ε) Y ≤ (1 + 8 * ε) * θ * (a * c) := by
  obtain ⟨C', ⟨r, r0, rank⟩, u, u0, lo, hi, wide⟩ := h
  obtain ⟨C, z, dc, ic⟩ := AmbientSystem.exists_plain r0 rank (x.countable.union v.countable)
  have ⟨dx, dv⟩ := Set.disjoint_union_left.1 dc; have ⟨e0, e1⟩ := e; have e2 : 0 < 1 - ε := by linarith
  have is := ix.mul x ic z dx; have xc := x.mul z dx
  have main := x.ruzsa w (t := ε) (c := (1 - ε) * A / a) (Λ := a * c / ε) (Λ' := (1 - ε) * A * c / ε ^ 2) z v dx (Set.disjoint_union_left.2 ⟨d, dv.symm⟩)
    ((is.low_iff w xc p).2 ((mul_assoc ..).trans_le lo))
    (is.high w xc p (by positivity) ((hi.hull_le (by rw [le_div_iff₀ (by positivity)]; grw [e1]; linarith [mul_pos a0 u0])).trans_eq (mul_assoc ..).symm))
    (((ic.mul z iv v dv.symm).low_iff w (z.mul v dv.symm) p).2 ((mul_assoc ..).trans_le wide)) l y (by field_simp) (by linarith) (by field_simp)
  grw [curve] at main
  refine le_of_mul_le_mul_left (main.trans ?_) (by positivity)
  field_simp; linear_combination 6 * c * ε * e1

theorem _root_.RankTwoForms.Component.Ruzsa.hull_le_of_tight {𝓢 : Surface K P} {X : Complete.Frame K P} {V : Space K P} {W' Y J} {ε θ y μ a b c A A' : ℝ} (x : X.Valid)
    (v : V.Valid) (d : Disjoint V.sites X.sites) (i : Y ≤ X.lat) (oy : Lies V.sitesᶜ Y) (j : J ≤ X.lat) (near : X.lat ≲ J) (oj : Lies X.sites J) (const : Constant W')
    (tight : ∀ M : Samp K P, M.Iso X.toSample₂ → M.BalancedAt 𝓢.g θ y (μ * X.κ) → Ruzsa.Tight 𝓢.g θ (ε ^ 3) (M * V.toSample₂) W' a A) (e : ε ∈ Set.Ioc 0 (1 / 3))
    (small : y ≤ 2 * ε ^ 2) (large : A ≤ A') (pos : 0 < θ ∧ 0 < μ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < A)
    (shares : X.share 𝓢.g (fun _ => b) Y + X.share 𝓢.g (fun _ => b) J ≤ y / 2 * θ) (flat : (1 - y / 2) * μ * θ ≤ X.hull 𝓢 (b + θ) μ J)
    (curve : ∀ W : Space K P, W.Valid → W.toSample₂ = W' → Disjoint W.sites X.sites → Disjoint V.sites W.sites → Lies W.sitesᶜ Y →
      ((W • X).plainLattice * V.plainLattice).hull 𝓢.g (fun _ => b + θ) (A' * (c / ε ^ 2) * X.κ) (W.lat * Y * V.lat) ≤ (1 + ε) ^ 2 * A * θ * (c * X.κ)) :
    (V • X).hull 𝓢 (b + θ) (a * c / ε) (V.lat * Y) ≤ (1 + 9 * ε) * θ * (a * c) := by
  obtain ⟨p, m0, a0, b0, c0, A0⟩ := pos
  have ⟨e0, e1⟩ := e; have e2 : 0 ≤ 1 - ε := by linarith
  have κ0 := x.κ_pos; have := x.lies; have := v.lies; have x' := valid_plainLattice x.1; have v' := valid_plainLattice v
  obtain ⟨T, t, cT, oT⟩ := Lies.exists_countable oy
  obtain ⟨M, ym, jm, deep, le, om, share⟩ : ∃ M, Y ≤ M ∧ J ≤ M ∧ twist b X.lat ≤ M ∧ M ≤ X.lat ∧ Lies (X.sites ∪ T) M ∧ X.share 𝓢.g (fun _ => b) M ≤ y / 2 * θ := by
    refine ⟨Y ⊔ J ⊔ twist b X.lat, by order, by order, by order, sup_le (sup_le i j) (twist_le _ b0.le), by sites, ?_⟩
    rw [Space.share, 𝓢.g.lenShare_sup_of_le (by simp)]; exact (x.share_sup_le 𝓢.g (fun _ => b) Y J).trans shares
  have low := low_of_hull (𝓢 := 𝓢) x le share (le_of_mul_le_mul_right (by
    have := x'.hull_mono 𝓢.g (f := fun _ => b + θ) jm le.within (mul_pos m0 κ0).le le_rfl
    rw [hull_plainLattice X κ0, hull_plainLattice X κ0] at this
    linear_combination this + X.κ * flat) κ0) m0.le
  have vm := (x'.mono (x.countable.union cT) Set.subset_union_left).at le (near.trans_le jm) om
  obtain ⟨U, M', cU, (sub : X.sites ∪ T ⊆ U), dU, is⟩ := vm.exists_is v.countable (show Disjoint (X.sites ∪ T) _ by sites)
  replace vm := vm.mono cU sub
  replace tight := tight M' (by simpa [le_antisymm le.within.span_le (near.trans_le jm).span_le] using! is.iso vm)
    (le_of_eq_of_le (by ring) ((is.low_iff 𝓢.g vm p).1 low))
  obtain ⟨r, r0, const⟩ := const
  obtain ⟨W, w, dw, -, rfl⟩ := Space.exists_off const r0 (cU.union v.countable)
  have := w.lies; have w' := valid_plainLattice w; have xv := x'.mul v' d.symm; have iv := x'.mul_le v' d.symm i oy
  obtain ⟨dx, dd, oV, oM⟩ : Disjoint W.sites X.sites ∧ Disjoint (X.sites ∪ V.sites) W.sites ∧ Lies W.sitesᶜ (Y * V.lat) ∧ Lies V.sitesᶜ M := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> sites
  have all := xv.mul w' dd; have iw := xv.mul_le w' dd iv oV
  replace curve := curve W w rfl dx (by sites) (by sites)
  rw [plainLattice_smul w x dx, mul_rotate W.plainLattice, mul_rotate W.lat] at curve
  have deep : twist b (X.lat * V.lat * W.lat) ≤ M * V.lat * W.lat := by rw [← twist_mul, ← twist_mul]; gcongr
  have q : 0 ≤ (1 - ε) * A * (c * X.κ) / ε ^ 2 := by positivity
  replace curve := (all.hull_at_le 𝓢.g (δ := θ) deep iw q).trans <| (all.hull_mono 𝓢.g le_rfl iw.within q (by
    linear_combination c * X.κ / ε ^ 2 * (large + A * e0))).trans curve
  have main := tight.hull_le (vm.mul v' dU) w' (is.mul vm (plainLattice_is_samp v) v' dU) (plainLattice_is_samp w) dw (vm.mul_le v' dU ym oy)
    (show Lies (U ∪ V.sites) (Y * V.lat) by sites) p e a0 A0 (mul_pos c0 κ0).le curve
  have back := xv.hull_le_at 𝓢.g (k := b) (δ := θ) (Λ := a * (c * X.κ) / ε) (x'.mul_le v' d.symm le oM) (vm.mul_le v' dU ym oy) (by positivity)
  rw [x'.share_mul 𝓢.g v' d.symm le.within oM] at back
  rw [← mul_le_mul_iff_left₀ κ0]
  refine le_of_eq_of_le (Eq.trans (hull_plainLattice (V • X) κ0 ..).symm ?_) (back.trans ((add_le_add main (mul_le_mul_of_nonneg_left share (by positivity))).trans ?_))
  · rw [plainLattice_smul v x d, mul_comm V.plainLattice, mul_comm V.lat, div_mul_eq_mul_div, mul_assoc a]; rfl
  · grw [small]; apply le_of_eq; field_simp; ring

variable [Counted 𝓢] (alg : 𝓕.Algebraic Q) (R : Near.Rules Q 𝓢) (keep : Q.KeepsShares 𝓢.g) (B : 𝓕.Blocks) (both : 𝓕.AbsorbsBoth Q)
include alg R keep B both

theorem pad_hull_le {ε z : ℝ} (e : ε ∈ Set.Ioc 0 (1 / 3)) (z0 : 0 < z) : ∃ ξ > 0, ∀ ν > 0, ∀ᶠ y in 𝓝[>] 0, ∀ᶠ q in 𝓝[>] 0 ×ˢ atTop, ∀ θ > 0, ∀ d ≥ 0, ∀ᶠ σ in atTop,
    ∀ a ≥ ν * σ, ∀ b ∈ Set.Ioc 0 (y * σ), ∀ m : Component.Level, 0 ≤ m → ∫ Λ, m Λ ≤ b → ∀ μ ≥ (a + z * σ) * (b + θ - (∫ Λ, m Λ) + z + d), ∀ (O : Sys Ω) Z,
      O.Over S.const ⊤ → (∀ i, ∀ Λ ≥ 0, (S.height i).tilt O Λ ≤ ![d + y, ξ * σ] i) → Q.Evaluates (𝓢.w + 𝓢.g) (sysOver S f O) Z → (∀ x, Z.rank x = O.rank) →
      ∃ η > 0, ∀ᶠ X in 𝓕.frames a b, ∀ (V : Space K Q.P) Y, V.Valid → V.toSample₂ = Z * (Q.near σ).plain (box z q.1 q.2) → Disjoint V.sites X.sites → Y ≤ X.lat →
        Lies V.sitesᶜ Y → X.defect 𝓢 m b Y ≤ η → (V • X).hull 𝓢 (b + θ) (μ / ε) (V.lat * Y) ≤ (1 + 9 * ε) * θ * μ := by
  have ⟨e0, e1⟩ := e
  obtain ⟨ξ, x0, tight⟩ := exists_tight alg R keep B (ε := ε ^ 3 / 6) (by positivity) (by grw [e1]; norm_num) z0
  rw [mul_div_cancel₀ _ (by norm_num)] at tight
  refine ⟨ξ, x0, fun ν₀ n0 => ?_⟩
  filter_upwards [tight ν₀ n0, Near.pos, small_id (c := ε * z / 4), small_id (c := 2 * ε ^ 2)] with y tight y0 y1 y2
  filter_upwards [tight, (Near.pos.and (small_id (c := y))).prod_mk (eventually_gt_atTop 0)] with ⟨ρ, n⟩ tight ⟨⟨r0, r1⟩, k0⟩ θ p D d0
  dsimp only at tight r0 r1 k0 ⊢
  filter_upwards [tight θ p (D + y) (by positivity), eventually_gt_atTop 0] with σ tight s0 a lo b ⟨b0, b1⟩ m m0 mean μ hi O Z o tilt ev rank
  obtain ⟨ν, rfl⟩ : ∃ ν, ν * σ = a := ⟨a / σ, by field_simp⟩
  have n1 : ν₀ ≤ ν := le_of_mul_le_mul_right lo s0
  replace n0 := n0.trans_le n1
  replace tight := tight ν n1 b ⟨b0, b1⟩ Z ⟨⟨_, o.pos, rank⟩, O, o, tilt, ev.of_le fun _ h => ((𝓢.w.ae_add_iff 𝓢.g).1 h).2⟩
  obtain ⟨c, rfl⟩ : ∃ c, (ν + z) * σ * c = μ := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have lc : b + θ - (∫ Λ, m Λ) + z + D ≤ c := le_of_mul_le_mul_left (add_mul ν z σ ▸ hi) (by positivity)
  have zc : z ≤ c := by linarith
  have c0 := z0.trans_le zc
  obtain ⟨C, C0, curve⟩ := curve_hull_le 𝓕 b0 m0 mean p y0 (Λ := c / ε ^ 2) (by positivity)
  let s := (box z ρ n).map (· * .of 1 σ)
  replace ev := ev.mul (Q.evaluates_plain _ s)
  rw [← sysOver_mul] at ev
  obtain ⟨u, du⟩ := Bases.rat_of_tilt (h := S.height) o tilt
  obtain ⟨v, dv⟩ := Bases.rat_of_tilt (h := S.height) (S.over_prod s) fun i _ => S.tilt_prod s i
  have generic := Ruzsa.eventually_hull_le S (u.mul v).over (fun i _ l => ((u.mul v).tilt_le i l).trans ((u.deg_mul v i).trans (add_le_add (du i) (dv i)))) b0
    (mul_pos two_pos C0).le (half_pos y0)
  obtain ⟨A, tight, ⟨⟨η, h0, curve⟩, generic⟩, A0, (large : _ ≤ ε * A)⟩ := (tight.and <| ((tendsto_atTop_add_const_left _ (ν * σ) tendsto_id).eventually
    (curve.and generic)).and <| (eventually_gt_atTop 0).and <| (tendsto_id.const_mul_atTop e0).eventually_ge_atTop (ν * σ)).exists
  rw [show ![D + y, ξ * σ] 0 + degree s 0 = D + y + (z + ρ) by simp [s, degree_block, z0, r0, k0]] at generic
  dsimp only [id] at curve generic; rw [mul_left_comm] at generic
  have a0 := mul_pos n0 s0; have a1 := add_pos a0 A0
  have copy {p : Complete.Frame K Q.P → Prop} (h : ∀ᶠ X in 𝓕.frames (ν * σ + A) b, p X) :=
    eventually_blocks 𝓕 (fun N κ => ∀ X : Complete.Frame K Q.P, X.pair = (N, κ) → X.Valid → p X) (Complete.eventually_all h) a0 b0
  have step := copy (curve.and (both a1 b0 (mul_pos a1 C0) (mul_pos a1 (half_pos y0)) (u.mul v).over ev))
  obtain ⟨W', ⟨const, tight⟩, step⟩ := (tight.and_eventually step).exists
  have τ : Kind.Valid ⟨ν * σ, b, 0, b⟩ := ⟨a0, b0, le_rfl, b0.le⟩
  have q0 : 0 < y / 4 * θ := by positivity
  refine ⟨_, lt_min h0 q0, ?_⟩
  filter_upwards [tight, step, 𝓕.eventually_exists τ <| (𝓕.eventually_holds _ q0).and <|
    𝓕.le_hull' τ p.le (mul_pos a0 b0) (Ruzsa.le_vol 𝓕 a0 b0) (ε := y / 2 * (ν * σ * b) * θ) (by positivity)]
  intro X tight step ⟨J, oj, ⟨x, j, near, dj, _⟩, flat⟩ V Y v eq d i oy dy
  have κ0 := x.κ_pos; have ⟨dy, dy'⟩ := le_min_iff.1 dy
  rw [← eq] at tight
  refine hull_le_of_tight x v d i oy j near oj const tight e y2 (le_add_of_nonneg_left a0.le) (by and_intros <;> positivity)
    (by linarith only [x.gauss_le 𝓢 m b Y i.within, x.gauss_le 𝓢 0 b J j.within, dy', dj]) (by linarith only [flat]) ?_
  rintro W w rfl dx dv ow
  obtain ⟨curve, high⟩ := step (W • X) (Prod.ext (Space.toSample_mul w x.1 dx) rfl) (x.smul w dx)
  have rv : V.rank = (O * S.prod s).rank := by simpa [v.rank_toSample, Samp.rank_mul', rank, S.rank_prod, s, pow_add] using congrArg (fun N => 𝓢.g N.rank) eq
  refine (curve V (W.lat * Y) (z + D + 3 * y) v (Set.disjoint_union_left.2 ⟨dv.symm, d.symm⟩) ?_ (Lies.mul (Lies.compl w.lies dv) oy)
    ((Frame.defect_left w x dx ow i.within).trans_le dy) ?_).trans ?_
  · rw [Frame.lat_smul w x dx, mul_comm, mul_comm W.lat]; exact (valid_plainLattice x.1).mul_le (valid_plainLattice w) dx.symm i ow
  · rw [eq, Sample.plain_twist]; rw [← rv] at high
    refine high.trans (mul_le_mul_of_nonneg_right ?_ (mul_pos κ0 (mul_pos (x.smul w dx).rank_pos v.rank_pos)).le)
    linear_combination generic + (ν * σ + A) * r1
  · rw [show (W • X).κ = X.κ from rfl]
    linear_combination (ν * σ + A) * θ * X.κ * (lc + 4 * y1 + ε * zc) + θ * X.κ * ((1 + ε) * c) * large

theorem castelnuovo : 𝓕.CastelnuovoBound Q := by
  intro ε e z z0 ν n0
  obtain ⟨ξ, x0, h⟩ := pad_hull_le alg R keep B both e z0
  filter_upwards [h _ (half_pos n0), small_id x0] with y h y1
  refine h.curry.mono fun ρ h => h.mono fun n h θ p => ?_
  filter_upwards [h θ p 0 le_rfl, eventually_gt_atTop 0] with σ h s0 a ⟨lo, hi⟩ b hb m m0 mean O Z o ev rank
  refine h a (by linarith) b hb m m0 mean _ ?_ _ Z (S.over_act.2 o.over) (fun i Λ l => (o.tilt _ i Λ l).trans ?_) ev (by simpa using rank)
  · rw [add_zero]; gcongr <;> linarith
  · fin_cases i <;> simp [s0, mul_comm ξ, y1]

end RankTwoForms.Heights.Complete.Frames
