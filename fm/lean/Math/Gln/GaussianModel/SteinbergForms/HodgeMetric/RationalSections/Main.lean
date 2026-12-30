import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.SectionRatio
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.BalancedLattice

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations hiding deg
open GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub Frac
open SteinbergRankThree (Bop)
open Filling.Divisor (deg poles)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {k k₀ : SubField K} {Γ P : Type} [Group Γ] {G : DimGroup}
  [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} {Q : Frame K G P} {β : Cell G} {U : Set Site} {ε δ τ s : ℝ}

theorem exists_ratio (h : φ.Contains k k₀) (mem : Q ∈ v.frames) (fits : V.Fits Q β) (ne : β ≠ 0) (thin : Q.unit * β.area ≤ τ) (small : τ ≤ ε) (u : U.Countable)
    (d : Disjoint U Q.sites) {Λ B} {I : Y.Pt → K.Mod Unit} {a : Y.Pt → Bop K} {ρ : Y.Pt → K.Sub (Unit ⊕ Unit)}
    (le : Λ ≤ lat Q.space) (ge : lat Q.space ≲ Λ) (x : Spanned k Λ) (off : ValuedField.Lies Uᶜ Λ)
    (hI : ∀ y, ValuedField.Lies U (I y) ∧ ball s ≤ I y ∧ I y ≤ ball (-s)) (r : ∀ y, k (ρ y)) (δ₀ : 0 < δ) (δ₁ : δ ≤ 1)
    (near : (Y.gauss.mean fun y => gens (I y) (a y).lattice + gens (a y).lattice (I y) + dist (Bop.val (a y)).graph (ρ y)) ≤ δ * ε)
    (g : Pure.Generates Y.gauss.mean Q.space (fun y => Q.K (φ.pt y) β) (Q.unit * β.area) (I · * Λ) B ε ε δ (δ * ε)) :
    ∃ R : Ratio k φ, R.Q = Q ∧ R.loss ≤ 2 * τ ∧ ∀ z : Y.Pt → Bop K, letI e := 10 * ε + Y.gauss.mean fun y => dist (Bop.val (z y)).graph (R.graph y)
      (Y.gauss.mean fun y => gens (twist ε (z y).lattice) (a y).lattice) ≤ e ∧ (Y.gauss.mean fun y => gens (twist (ε + ε) (a y).lattice) (z y).lattice) ≤ e := by
  have μ₀ := mul_pos Q.unit_pos (Cell.area_pos.2 ne)
  have τ₀ := μ₀.trans_le thin; have ε₀ := τ₀.trans_le small
  have near' := near.trans (mul_le_of_le_one_left ε₀.le δ₁)
  have spanΛ : span Λ = Q.space := by simpa using le.within.span_le.antisymm ge.span_le
  have wΛ : Λ ≲ ball 0 := by within
  choose oI lo hi using hI
  obtain ⟨S, c, dS, sub, oΛ⟩ : ∃ S : Set Site, S.Countable ∧ Disjoint S U ∧ Q.sites ⊆ S ∧ ValuedField.Lies S Λ :=
    have ⟨S, l, c, o⟩ := ValuedField.Lies.exists_countable off; ⟨S ∪ Q.sites, c.union Q.countable, by sites, by simp, ValuedField.Lies.inl o⟩
  have oA (y) : On S (Q.K (φ.pt y) β) := On.mono (Q.on_K ..) sub
  have oI' (y) : ValuedField.Lies Sᶜ (I y) := ValuedField.Lies.compl (oI y) dS
  choose J lJ oJ rat close using fun y => h.exists_near (r y) (a y) (hi y) (oI y) u c dS
  have top {J : K.Mod Unit} (l : J ≤ ball (-s)) (o : ValuedField.Lies Sᶜ J) : J * Λ ≤ twist (-s) (lat Q.space) := (smul_le_twist (Y := Λ) l).trans (by simpa)
  have bot (y) : twist s Λ ≤ I y * Λ := by have := oI' y; rw [← ball_mul_eq]; exact mul_le_mul_of_apart (lo y) le_rfl
  obtain ⟨p, p₀, low⟩ := ge.exists_pos
  obtain ⟨X, x', wX, inside, onto⟩ := h.exists_generating (Z := fun y => J y * Λ ⊔ twist s Λ) (s := s + p) g (h.const (v.const_space mem)) (h.kernel · β mem)
    (fun y => by within [top (hi y) (oI' y)]) (fun y => (rat y Λ x oΛ).sup (x.twist h.1 s)) (fun y => ⟨le_sup_of_le_right (by simpa [← twist_twist]),
      (sup_le (top (lJ y) (oJ y)) ((bot y).trans (top (hi y) (oI' y)))).trans (twist_le_twist (by linarith) le_rfl)⟩)
    (by
      grw [← near, ← Weight.mul_const]
      refine Weight.mono _ fun y => (gens_anti _ (sup_le_sup_right le_sup_left _)).trans ((gens_mul_le (oI' y) (oJ y) oΛ (oA y) wΛ).trans ?_)
      rw [spanΛ, V.exc_K fits, mul_comm]; gcongr; linarith [close y, gens_nonneg (J y) (I y)])
    (by
      grw [← near', ← Weight.mul_const]
      refine Weight.mono _ fun y => ?_
      grw [← gens_sup, sup_assoc, sup_of_le_right (le_sup_of_le_left (bot y)), gens_sup, gens_mul_le (oJ y) (oI' y) oΛ (oA y) wΛ, spanΛ, V.exc_K fits, mul_comm]
      gcongr; linarith [close y, gens_nonneg (I y) (J y)]) (μ₀.trans_le (V.exc_K fits v.pt ▸ excess_le_rk₂ ..)) μ₀ ε₀ ε₀ δ₀
  obtain ⟨m, card, full⟩ : ∃ m : ℕ, m * (Q.unit * β.area) ≤ 1 ∧ 1 < (m + 1) * (Q.unit * β.area) :=
    ⟨_, (le_div_iff₀ μ₀).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ μ₀).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨s', ks, sX, gs⟩ := exists_column (ι := Fin m) h mem fits (by simpa) x'.pow (by simpa using (wX.pow (κ := Fin m)).span_le) τ₀
  obtain ⟨t, kt, ot, tL, gt⟩ : ∃ t : K.Map Unit (Fin m), k t.graph ∧ On Uᶜ t.graph ∧ t.act (ball 0) ≤ Λ.pow _ ∧
      (Y.gauss.mean fun y => gens (Λ.pow _) (t.act (ball 0) ⊔ Data.sub ((Q.K (φ.pt y) β).pow _))) ≤ τ := by
    obtain ⟨t, kt, tL, gt⟩ := exists_column (ι := Fin m) h mem fits (by simpa) x.pow (by simp [spanΛ]) τ₀
    obtain ⟨g, f, o⟩ := exists_move c u dS.symm (Data.sub t.graph)
    have fix : Data.move g (Λ.pow (Fin m)) = Λ.pow _ := ValuedField.Lies.fixed (Class.pow _ oΛ) f
    refine ⟨(perm g).onMap t, by simpa using k.perm_mem g kt, by rwa [move_sub, lies_sub, Hom.map_graph] at o, ?_, ?_⟩
    · rwa [← fix, ← move_ball g, ← move_act, move_le_move_iff]
    · refine le_of_eq_of_le (Weight.congr _ fun y => ?_) gt
      rw [← gens_move g _ (t.act _ ⊔ _), fix, Hom.map_sup, move_act, move_ball, move_sub, On.fixed (Class.pow _ (oA y)) f]
  have loss : (Y.gauss.mean fun y => rk (t.preimage ((Q.K (φ.pt y) β).pow _))) ≤ 2 * τ := by
    refine (Y.gauss.mean.mono (g := fun y => τ + gens (Λ.pow _) (t.act (ball 0) ⊔ Data.sub ((Q.K (φ.pt y) β).pow _))) fun y => ?_).trans
      (by rw [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; linarith)
    have e := excess_triangle₄ (Q.space.pow _) (t.range ⊔ (Q.K (φ.pt y) β).pow _) ((Q.K (φ.pt y) β).pow _)
    rw [excess_of_ge₂ le_sup_right, ← exc, excess_pow, V.exc_K fits] at e
    grw [← excess_le_generators (Λ.pow (Fin m)), Hom.map_sup, span_sub, span_act, span_ball, Lax.map_pow, spanΛ, t.rk_preimage]; simp at e ⊢; linarith
  refine ⟨⟨Q, β, m, s', t, mem, fits, ne, card, ⟨ks, kt⟩, by rw [lat_pow]; exact ⟨sX.trans_within wX.pow, tL.trans_within le.within.pow⟩⟩, rfl, loss, fun z => ?_⟩
  have key (y) := gens_ratio (A := (Q.K (φ.pt y) β).pow _) (z y) tL sX (by within) (by within) (within_ball (hi y) 0) (oI y) (Class.pow _ off)
    (Class.pow _ (On.mono (oA y) dS.subset_compl_right)) ot
  have eq (y) : I y • Λ.pow (Fin m) = (I y * Λ).pow _ := smul_pow_eq ⟨U, oI y, off⟩
  simp only [eq, gens_pow, Nat.card_fin] at key
  have p := Y.gauss.mean.mono fun y => (gens_triangle (twist ε (z y).lattice) (I y) (a y).lattice (by within [(z y).lattice_within, hi y])).trans
    (add_le_add (key y ε).1 (le_add_of_le_of_nonneg (le_add_of_nonneg_right (gens_nonneg (a y).lattice (I y))) (dist_nonneg (x := (Bop.val (a y)).graph) (y := ρ y))))
  have q := Y.gauss.mean.mono fun y => (gens_triangle (twist (ε + ε) (a y).lattice) (twist (ε + ε) (I y)) (z y).lattice (by within [(a y).lattice_within, hi y])).trans
    (add_le_add ((gens_twist ..).trans_le (le_add_of_le_of_nonneg (le_add_of_nonneg_left (gens_nonneg (I y) (a y).lattice))
      (dist_nonneg (x := (Bop.val (a y)).graph) (y := ρ y)))) (key y _).2)
  simp only [Weight.map_add, Weight.const_mul, Ratio.graph, Ratio.kernel] at p q near' ⊢
  grw [inside] at p; grw [onto] at q
  constructor <;> nlinarith

theorem count_le_gens (a b : Bop K) {t} (l : s < t) : b.count (-t) ≤ gens (twist s (a * b).lattice) a.lattice + (1 - a.rank) ∧
    1 - b.count t ≤ gens (twist s a.lattice) (a * b).lattice + (1 - a.rank) := by
  have key (b c : Bop K) : gens (twist s b.lattice) c.lattice ≤ gens (twist s (a * b).lattice) (a * c).lattice + (1 - a.rank) := by
    rw [Bop.lattice_mul, Bop.lattice_mul, ← act_twist, gens_act_eq, preact_act, show 1 - a.rank = rk (Bop.val a).ker by simp [Lin.Map.rk_preimage, Bop.rank]]
    simpa only [Lax.map_bot, sup_bot_eq, excess_bot₂] using Pure.gens_sup_sub (twist s b.lattice) c.lattice ⊥ (Bop.val a).ker (by within [b.lattice_within, c.lattice_within])
  have p := key b 1; have q := key 1 b
  rw [mul_one, Bop.lattice_one] at p q
  refine ⟨le_trans ?_ p, le_trans ?_ q⟩
  · simpa [l, Bop.count] using excess_lead_le_gens (s - t) (twist s b.lattice) (ball 0) (by within [b.lattice_within])
  · grw [twist_ball, gens_ball, Bop.count, add_zero, l]; simp

variable {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {f : Frac Y 𝒰}

variable (φ) in
def Generated (f : Frac Y 𝒰) : Prop := ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ a, val f = Rand.mk _ _ a ∧ ∀ᶠ i in 𝒰, ∃ Q ∈ v.frames, (∀ k, Q.width k ≤ ε) ∧
  Disjoint Y.sites Q.sites ∧ ∃ e > 0, ∃ᶠ β in G.thin, ∃ t > 0, ∃ U : Set Site, U.Countable ∧ Disjoint U Q.sites ∧
    ∀ Λ ≤ lat Q.space, lat Q.space ≲ Λ → ValuedField.Lies Uᶜ Λ → Pure.Balanced Y.gauss.mean Q.space (fun y => Q.K (φ.pt y) β) (Q.unit * β.area) Λ t e →
      ∃ (I : Y.Pt → K.Mod Unit) (B s : _), (∀ y, ValuedField.Lies U (I y) ∧ ball s ≤ I y ∧ I y ≤ ball (-s)) ∧
        (Y.gauss.mean fun y => gens (I y) (a i y).lattice + gens (a i y).lattice (I y)) ≤ δ * ε / 2 ∧
          Pure.Generates Y.gauss.mean Q.space (fun y => Q.K (φ.pt y) β) (Q.unit * β.area) (I · * Λ) B ε ε δ (δ * ε)

variable (φ k) in
def IsRatio (w : ℝ) (z : Frac Y 𝒰) : Prop :=
  ∃ R : ℕ → Ratio k φ, (∀ᶠ i in 𝒰, ∀ k, (R i).Q.width k ≤ w) ∧ Tendsto (fun i => (R i).loss) 𝒰 (𝓝 0) ∧ (val z).HasGraph fun i => (R i).graph

theorem Generated.exists_isRatio (g : Generated φ f) (h : φ.Contains k k₀) (generic : Tendsto φ.pt Y.gauss.mean.ae V.generic) (m : f ∈ φ.rationalOver 𝒰 k) (u : IsUnit f)
    (p : 0 < δ) : ∃ z, IsRatio k φ δ z ∧ meanGaussValuationCount (-δ) (f⁻¹ * z) ≤ δ ∧ 1 - δ ≤ meanGaussValuationCount δ (f⁻¹ * z) := by
  obtain ⟨ε, ε₀, small⟩ := exists_pos_mul_lt (lt_min p one_pos) 10
  obtain ⟨small, ε₁⟩ := lt_min_iff.1 small
  obtain ⟨η, ⟨η₀, η₁⟩, a, ea, g⟩ := g ε ⟨ε₀, by linarith⟩
  obtain ⟨ρ, formula, near⟩ := m
  obtain ⟨τ, τ₀, bd, null⟩ := exists_null 𝒰
  have lim : Tendsto τ 𝒰 (𝓝 0) := null ▸ tendsto_ultrafilterLimitMean 𝒰 τ
  rw [ea, Rand.hasGraph_mk] at near
  have ex : ∀ᶠ i in 𝒰, ∃ R : Ratio k φ, (∀ k, R.Q.width k ≤ δ) ∧ R.loss ≤ 2 * τ i ∧ ∀ z : Y.Pt → Bop K,
      letI e := 10 * ε + Y.gauss.mean fun y => dist (Bop.val (z y)).graph (R.graph y)
      (Y.gauss.mean fun y => gens (twist ε (z y).lattice) (a i y).lattice) ≤ e ∧ (Y.gauss.mean fun y => gens (twist (ε + ε) (a i y).lattice) (z y).lattice) ≤ e := by
    filter_upwards [g, lim.eventually_le_const ε₀, (tendsto_joint 𝒰 _ _).eventually_le_const (near.le.trans_lt (by positivity : 0 < η * ε / 2))]
      with i ⟨Q, mem, w, d, e, e₀, g⟩ tiny close
    obtain ⟨β, ⟨t, t₀, U, u, dU, g⟩, deep, fits, ne, thin⟩ := (g.and_eventually ((thin_balanced (v.subset mem) d generic (fun β => (φ.chow.near β mem).mono φ.ae_le)
      (by positivity : 0 < e / 3)).and ((V.thin_fits (v.subset mem)).and (Cell.thin_ne_zero.and
        ((Cell.tendsto_area_thin.const_mul Q.unit).eventually_le_const (u := τ i) (by simpa using τ₀ i)))))).exists
    obtain ⟨Λ, le, ge, x, off, bal⟩ := h.exists_balanced (h.const (v.const_space mem)) (h.kernel · β mem) (fun _ => V.exc_K fits _)
      (mul_pos Q.unit_pos (Cell.area_pos.2 ne)) Q.countable u dU Q.on_space (fun _ => Q.on_K ..) t₀ (by positivity) deep
    obtain ⟨I, B, s, hI, l, g⟩ := g Λ le ge off (by rwa [mul_div_cancel₀ _ three_ne_zero] at bal)
    obtain ⟨R, rfl, r⟩ := exists_ratio (a := a i) h mem fits ne thin tiny u dU le ge x off hI ((formula i).mem h) η₀ η₁
      (by rw [Weight.map_add]; exact (add_le_add l close).trans (by simp)) g
    exact ⟨R, fun k => by linarith [w k], r⟩
  obtain ⟨R, r⟩ := ex.choice
  obtain ⟨z, graph⟩ := exists_hasGraph (𝒰 := 𝒰) (ε := (2 * τ ·)) (fun i => (R i).formula.approx.mono φ.ae_le) (by simpa) (by fun_prop) (by simp [null])
    (r.mono fun i r => (R i).rk_graph.imp (·.trans r.2.1) (·.trans r.2.1))
  refine ⟨z, ⟨R, r.mono fun _ => And.left, squeeze_zero' (.of_forall fun _ => Weight.nonneg _ fun _ => rk_nonneg _) (r.mono fun _ r => r.2.1)
    (by simpa using lim.const_mul 2), graph⟩, ?_⟩
  obtain ⟨b, eb⟩ := Rand.mk_surjective (val (f⁻¹ * z))
  rw [show val z = Rand.mk _ _ (a * b) by rw [map_mul, eb, ← ea, ← map_mul, ← mul_assoc, mul_inv u, one_mul], Rand.hasGraph_mk] at graph
  have rank := isUnit_iff_norm.1 u
  rw [norm_def, ea, Rand.norm_mk] at rank
  have main {F c : ℕ × Y.Pt → ℝ} (bF : Bdd F) (bc : Bdd c) (l : ∀ p, c p ≤ F p + (1 - (a p.1 p.2).rank)) (h : ∀ᶠ i in 𝒰, (Y.gauss.mean fun y => F (i, y)) ≤
      10 * ε + Y.gauss.mean fun y => dist (Bop.val ((a * b) i y)).graph ((R i).graph y)) : joint 𝒰 (fun _ => Y.gauss.mean) c ≤ δ := by
    have := le_of_tendsto_of_tendsto (tendsto_joint 𝒰 _ F bF) ((tendsto_joint 𝒰 _ fun p => dist (Bop.val ((a * b) p.1 p.2)).graph ((R p.1).graph p.2)).const_add _) h
    refine (Weight.mono _ l bc).trans ?_
    rw [Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq]; linarith [graph.le]
  simp only [meanGaussValuationCount, Frac.count, on_gauss, ← eb, Rand.count_mk]
  refine ⟨main (by fun_prop) (by fun_prop) (fun p => (count_le_gens (s := ε) _ _ (by linarith)).1) (r.mono fun i r => (r.2.2 ((a * b) i)).1), ?_⟩
  simpa [add_comm] using main (by fun_prop) (by fun_prop) (fun p => (count_le_gens (s := ε + ε) (t := δ) _ (b p.1 p.2) (by linarith)).2)
    (r.mono fun i r => (r.2.2 ((a * b) i)).2)

variable [V.Generating]

variable (φ k) in
theorem IsRatio.fraction (e : 0 < ε) : ∃ κ > 0, ∀ {η w : ℝ} {D : Filling.Divisor n} {z : Frac Y 𝒰}, IsRatio k φ w z → 0 < η → w ≤ κ * η → (∀ k, η ≤ deg D k) →
    ∃ c ∈ exact Y 𝒰 D, 1 - ε ≤ ‖c‖ ∧ z * c ∈ exact Y 𝒰 D := by
  obtain ⟨κ, κ₀, main⟩ := Ratio.fraction (k := k) φ e
  refine ⟨κ, κ₀, fun {η w D z} ⟨R, width, loss, graph⟩ η₀ le big => exists_exact fun δ δ₀ => ?_⟩
  obtain ⟨p, h⟩ := (width.and (loss.eventually_le_const κ₀)).mono (fun i h => Prod.exists'.2 (main (R i) η₀ δ₀ (fun k => (h.1 k).trans le) h.2 big)) |>.choice
  refine ⟨of 𝒰 fun i => ⟨_, _, (p i).1.2⟩, ⟨_, fun i => (p i).1.2, rfl⟩, of 𝒰 fun i => ⟨_, _, (p i).2.2⟩, ⟨_, fun i => (p i).2.2, rfl⟩,
    (sub_le_self _ δ₀.le).trans (ge_of_tendsto (tendsto_rank 𝒰 _) (h.mono fun _ => And.left)), ?_⟩
  rw [norm_def, map_sub, map_mul, val_of, val_of, Rand.of_apply, Rand.of_apply, ← (val z).mk_out, ← map_mul, ← map_sub, Rand.norm_mk]
  exact (le_of_tendsto_of_tendsto (tendsto_joint 𝒰 _ _) ((loss.const_add δ).add (tendsto_joint 𝒰 _ fun p => dist (Bop.val ((val z).out p.1 p.2)).graph ((R p.1).graph p.2)))
    (h.mono fun i h => h.2 ((val z).out i))).trans (by linarith [graph.le])

theorem Generated.isNarrow (g : Generated φ f) (h : φ.Contains k k₀) (generic : Tendsto φ.pt Y.gauss.mean.ae V.generic) (m : f ∈ φ.rationalOver 𝒰 k) (u : IsUnit f) :
    IsNarrow (φ.rationalOver 𝒰 k) f := fun δ p => by
  obtain ⟨κ, κ₀, main⟩ := IsRatio.fraction (𝒰 := 𝒰) k φ p
  obtain ⟨z, r, a, b⟩ := g.exists_isRatio h generic m u (lt_min p (mul_pos κ₀ p))
  obtain ⟨c, mc, rank, mz⟩ := main (D := poles n (both δ)) r p inf_le_right (by simp [both])
  have l := min_le_left δ (κ * δ)
  obtain ⟨R, -, -, graph⟩ := r
  exact ⟨z, ⟨_, fun i => (R i).formula, graph⟩, (Frac.count_mono _ _ (.of_forall fun _ => neg_le_neg l)).trans (a.trans l),
    (sub_le_sub_left l 1).trans (b.trans (Frac.count_mono _ _ (.of_forall fun _ => l))), c, exact_le mc, rank, exact_le mz⟩

end SteinbergForms.Cover.Rational
