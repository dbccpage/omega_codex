import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.CornerMonomials
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.TameFibres
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.GaussVertexTransfer

noncomputable section

namespace SteinbergForms.Tame.Kernels

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Cover.Frac Stage
open ValuedField hiding Lies Basis
open SteinbergRankThree (Bop)
open Cover.Rational (total)
open HodgeMetricFramesVote (Approx)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {J Γ P : Type} [Fintype J] [Group Γ] {G : DimGroup} [MulAction G P] {𝒳 : Variety K G P} {T : Y.Toric Γ} {v : 𝒳.Var} {φ : Mapped T v} {𝒦 : Kernels Y}
  {t g m δ ε : ℝ} {U X : Set Site}

theorem Values.rows {w : Y.Vertex} (h : 𝒦.Values w {A | ∃ X, v.field X ∧ (φ.emb · X) = A}) (good : w.mean ∈ φ.good) :
    𝒦.Rows w (φ.rational 𝒰 : Set (Frac Y 𝒰)) := fun J _ x r a s t ε ps st pε hx z => by
  obtain ⟨δ, pδ, h⟩ := h J ps st pε
  suffices ∀ j, ∀ᶠ i in 𝒰, Off Y.sites (r j i) ∧ ∃ F ∈ {A | ∃ X, v.field X ∧ (φ.emb · X) = A}, (∀ y, On Y.sitesᶜ (F y)) ∧
      (w.mean fun y => dist (Bop.val (r j i y)).graph (F y)) ≤ δ by
    filter_upwards [eventually_all.2 this, rank_le (𝒰 := 𝒰) w (r := ∑ j, r j * fun i => (a j i).1) (r' := 0)
      (by simpa [(hx _).2.2.eq, Rand.of_apply] using congrArg (Frac.on fun _ => w) z) pδ] with i k l acts
    exact h (r · i) (a · i |>.1) k acts (by simpa using l)
  intro j
  obtain ⟨⟨f, eq⟩, o, rep⟩ := hx j
  obtain ⟨X, -, mem, e⟩ := id f.2
  obtain ⟨c, d, unit, q⟩ := (x j).exists_denom
  have near := (hasGraph_iff unit q).1 (show (val (x j)).HasGraph fun i y => φ.dominant.emb y (X i) by rw [← eq]; exact φ.dominant.hasGraph mem e)
  obtain ⟨U, l, cU, o⟩ := o.exists_countable
  obtain ⟨W, cW, on⟩ := Site.exists_large (eventually_countable_forall.2 fun i => eventually_on (X i))
  obtain ⟨π, fix, off⟩ := exists_copy cU (cW.mono Set.sdiff_subset) Y.countable Set.disjoint_sdiff_right
  replace q : x j * of 𝒰 (π • c) = of 𝒰 (π • d) := by rw [← o.fixed fix, ← smul_of, ← smul_mul', q, smul_of]
  have p : 0 < δ / 4 := by positivity
  filter_upwards [(tendsto_joint 𝒰 _ _).eventually_le_const (near.le.trans_lt p), (tendsto_rank 𝒰 c).eventually_const_le ((sub_lt_self 1 p).trans_le (Frac.isUnit_iff_norm.1 unit)),
    rank_le (𝒰 := 𝒰) w (r := r j * fun i => π • (c i).1) (r' := fun i => π • (d i).1) (by simpa [rep.eq, Rand.of_apply] using congrArg (Frac.on fun _ => w) q) p] with i h₁ h₂ h₃
  have m := v.field.perm_mem π (mem i)
  refine ⟨rep.off i, _, ⟨_, m, rfl⟩, fun y => (φ.emb y).on m (On.mono (On.copy (T := W \ U) (On.mono (on i) (by simp)) fix) (by sites)), ?_⟩
  have b : Approx Y φ.good fun y => ratio (π • (c i).1 y) (π • (d i).1 y) := by
    obtain ⟨D, -, k⟩ := Y.exists_divisor fun z : Unit ⊕ Unit => (z.elim (fun _ => π • c i) fun _ => π • d i).2
    convert Approx.range (𝓕 := φ.good) (ι := Unit) (g := .of fun (z : Unit ⊕ Unit) _ => (z.elim (fun _ => π • c i) fun _ => π • d i).1) fun z _ => k z
    unfold ratio; congr 1; ext x (_ | _) <;> simp
  refine (w.mean.mono fun y => (dist_triangle ..).trans (add_le_add (dist_ratio _ (π • (c i).1 y) (π • (d i).1 y)) le_rfl)).trans ?_
  have : (w.mean fun y => dist (ratio (π • (c i).1 y) (π • (d i).1 y)) (φ.emb y (perm π (X i)))) ≤ δ / 4 := by
    simp only [dist_eq_rk, Weight.map_sub]
    rw [(b.sup (φ.approx m)).mean_rk_eq w Y.gauss good φ.chow.le, (b.inf (φ.approx m)).mean_rk_eq w Y.gauss good φ.chow.le, ← Weight.map_sub]
    simpa only [← dist_eq_rk, ratio_smul, (φ.emb _).map_perm π (mem i), Emb.dist_eq, Mapped.dominant_emb] using h₁
  rw [← Y.gauss.rank_perm π, ← w.rank_eq Y.gauss (Y.perm_mem π (c i).2.choose_spec)] at h₂
  simp [Frames.List.rank] at h₂ h₃ ⊢; linarith

theorem Stage.Atom.share {σ : 𝒦.Stage 𝒰 t} (atom : σ.Atom g m) (pg : 0 < g) (pm : 0 < m) {Q : Set (Frac Y 𝒰)} {β r V} (h : Term Y.gauss Q β r V)
    (u₁ : IsUnit β.1) (u₂ : IsUnit β.2) : ∃ S : ℕ → ℝ, ∀ᶠ p in σ.l,
      Y.gauss.mean.prob {y | gens (sm r (σ.lattice V) p y) (𝒦.deep (σ.ψ p) y t (S (σ.i p))) < g / 2 * 𝒦.ν (σ.ψ p)} ≤ m + m := by
  obtain ⟨c, hc, e⟩ := h.basis.eq
  obtain ⟨d, narrow, unit⟩ := h.basis.narrow.exists_unital (e ▸ u₂.mul hc.isGauss.unit)
  obtain ⟨π, fix, od⟩ := h.basis.lies.exists_copy Y.countable (Nominal.lies d)
  replace unit := unit.smul π
  replace narrow := narrow.smul π
  rw [smul_mul', fix] at unit
  generalize π • d = d at *
  obtain ⟨a, ha⟩ := exists_rep Y.gauss (lies_inv h.lies)
  choose M deep using ha.bounded
  choose! L l using fun i (a : Y.Acts (wt n (t / 4)) (wt n (t / 2)) (d i).1) => Y.gauss.act_within a
  obtain ⟨ε, pε, eq⟩ : ∃ ε > 0, ε = m * (g / 2) := ⟨_, by positivity, rfl⟩
  have pt := σ.pos
  have b := σ.bounded h.basis
  obtain ⟨W, cW, on⟩ := Laurent.exists_lies d
  refine ⟨fun i => ε + (L i + 1) - M i, ?_⟩
  filter_upwards [(Rep.one.le (ha.mul h.rep) b (inv_mul u₁).symm).gap_le (by simpa) (b.sm (ha.mul h.rep).1) pε (fun i => ε + (L i + 1)), atom fun i => (V i * d i).1,
    σ.indices unit, σ.indices fun _ _ => narrow (t / 4) (by linarith), σ.acts h.basis, b, σ.off cW, σ.cells 𝒦.pos] with p near atom unit mem acts b off pν
  have ad : Y.Acts (wt n (t / 4)) (wt n (t / 2)) (d (σ.i p)).1 := .of_mem mem (on_of_lies (od.apply _)) (by rw [zero_add, ← map_sub]; ring_nf)
  refine (Weight.prob_mono _ fun y k => ?_).trans ((Weight.prob_union_le ..).trans (add_le_add (atom unit (acts.off.mul ad.off))
    ((Weight.prob_gt_le _ (fun _ => gens_nonneg ..) (mul_pos (half_pos pg) pν) (bdd_gens ..)).trans ((div_le_iff₀ (by positivity)).2 (near.trans (by rw [eq]; linarith))))))
  by_contra no
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, one_familySmul] at no k
  have le : twist (L (σ.i p)) (im Y (t / 4) t ((V (σ.i p) * d (σ.i p)).1 * σ.a p)) ≤ σ.lattice V p y := by
    have le : t / 2 ≤ σ.s p := by linarith [σ.le p, σ.η_pos p]
    have a := (σ.fits p).acts (t / 2) (3 / 4 * t)
    rw [Subring.coe_mul, mul_assoc, ← (off.commute (on_of_lies (on.apply _))).eq, im, ← act_act acts (a.mul ad), ← act_act a ad, ← act_twist, ← act_twist]
    exact act_mono _ ((act_mono _ (by simpa only [Y.gauss_lattice] using l _ ad)).trans ((σ.fits p).im_mono le))
  have f : Fits Y _ ((V (σ.i p) * d (σ.i p)).1 * σ.a p) := .mul ⟨(σ.η_pos p).le, unit.1, acts.off.mul ad.off⟩ (σ.fits p)
  have h₁ := no.1.trans (len_le_mul_gens zero_le_one (twist_le_deep (f.im_le _ _ (by linarith [σ.le p])) le_rfl))
  replace b := (b y).trans (lat_within_ball _ 0)
  have h₂ := gens_mono (twist_le_twist (le_refl ε) le) (le_refl (𝒦.deep (σ.ψ p) y t (ε + (L (σ.i p) + 1)))) ((twist_within_iff.2 b).trans_le le_sup_right)
  conv_lhs at h₂ => rw [← twist_deep, gens_twist, ← twist_deep, gens_twist]
  have h₃ : gens (sm (a * r) (σ.lattice V) p y) (𝒦.deep (σ.ψ p) y t (ε + (L (σ.i p) + 1))) < _ := lt_of_le_of_lt (by
    rw [← familySmul_familySmul]; refine gens_act_le _ _ ?_
    grw [Kernels.deep, act_sup, act_twist, diag_le (ha.off _ y) (deep ..), act_sub, Lin.Map.image_le_iff.2 (𝒦.le_preimage (ha.off _ y))]; simp [Kernels.deep]) k
  linarith [no.2, gens_split (twist ε (σ.lattice V p y)) (sm (a * r) (σ.lattice V) p y) (𝒦.deep (σ.ψ p) y t (ε + (L (σ.i p) + 1)))
    ((twist_within_iff.2 b).sup (FilledFibreForms.diag_within _ b))]

variable (𝒦) in
structure Matches (g m δ ε t S₀ S : ℝ) (f : Y.Pt → Bop K) (F : J → Y.Pt → Bop K) (N V : J → K.Mod (Fin (Y.dim (wt n t)))) (ψ : 𝒦.Cell) : Prop where
  lower : (Y.gauss.mean fun y => gap (𝒦.deep ψ y t S) δ (total F ((f y).lattice • N ·) y) (total F V y)) ≤ ε * 𝒦.ν ψ
  upper : (Y.gauss.mean fun y => gap (𝒦.deep ψ y t S) δ (total F V y) (total F ((f y).lattice • N ·) y)) ≤ ε * 𝒦.ν ψ
  atom : Y.gauss.mean.prob {y | gens (total F N y) (𝒦.deep ψ y t S₀) < g * 𝒦.ν ψ} ≤ m

variable (𝒦) in
def Flat (g m δ ε t : ℝ) (U X : Set Site) (f : Y.Pt → Bop K) (F : J → Y.Pt → Bop K) : Prop := ∃ S₀, ∀ S, ∃ N V : J → K.Mod _,
  (∀ j, N j ≲ Λ Y t ∧ V j ≲ Λ Y t ∧ ValuedField.Lies (U ∪ X)ᶜ (N j) ∧ ValuedField.Lies Xᶜ (V j)) ∧ ∃ᶠ ψ in 𝒦.thin, 𝒦.Matches g m δ ε t S₀ S f F N V ψ

theorem Stage.flat (σ : 𝒦.Stage 𝒰 t) {x z : J → Frac Y 𝒰} {N V R : J → _} {r j c e} {S₀ : ℕ → ℝ} (bN : ∀ j, Basis (x j) (N j)) (bV : ∀ j, Basis (z j) (V j))
    (hr : Ops Y r) (onr : ∀ i y, (r i y).On U) (hR : ∀ j, Ops Y (R j)) (cU : U.Countable) (cX : X.Countable) (dY : Disjoint Y.sites (U ∪ X))
    (oN : ∀ j, Lies (U ∪ X)ᶜ (N j)) (oV : ∀ j, Lies Xᶜ (V j)) (pe : 0 < e) (small : e + e ≤ ε) (low : e + c ≤ δ)
    (l₁ : IsNearlyContainedFamily Y.gauss e (tw c (Finset.univ.sup fun j => sm (R j) (σ.lattice (V j)))) (Finset.univ.sup fun j => sm (R j * r) (σ.lattice (N j))))
    (l₂ : IsNearlyContainedFamily Y.gauss e (tw c (Finset.univ.sup fun j => sm (R j * r) (σ.lattice (N j)))) (Finset.univ.sup fun j => sm (R j) (σ.lattice (V j))))
    (share : ∀ᶠ p in σ.l, Y.gauss.mean.prob {y | gens (sm (R j) (σ.lattice (N j)) p y) (𝒦.deep (σ.ψ p) y t (S₀ (σ.i p))) < g * 𝒦.ν (σ.ψ p)} ≤ m) :
    ∀ᶠ i in 𝒰, 𝒦.Flat g m δ ε t U X (r i) (R · i) := by
  have near {M M' : σ.Fam} (l : IsNearlyContainedFamily Y.gauss e (tw c M) M') (b : Bounded M) (b' : Bounded M') (S : ℕ → ℝ) :
      ∀ᶠ p in σ.l, (Y.gauss.mean fun y => gap (𝒦.deep (σ.ψ p) y t (S (σ.i p))) δ (M p y) (M' p y)) ≤ ε * 𝒦.ν (σ.ψ p) := by
    filter_upwards [l.gap_le (b.tw c) b' pe S, b, σ.cells 𝒦.pos] with p l b q
    refine ((Y.gauss.mean.mono fun y => ?_).trans l).trans (mul_le_mul_of_nonneg_right small q.le)
    rw [gap, gap, tw_apply, twist_twist]
    exact gens_mono (twist_le_twist low le_rfl) le_rfl (twist_within_iff.2 ((b y).trans_le (le_sup_of_le_right (lat_le_ball _))))
  have b₁ := Bounded.sup (fun j => (σ.bounded (bN j)).sm ((hR j).mul hr)) .univ
  have b₂ := Bounded.sup (fun j => (σ.bounded (bV j)).sm (hR j)) .univ
  let M (V : ℕ → Y.ring) (i s a) := (op Y (3 / 4 * t) t (V i).1).act (im Y s _ a)
  refine (σ.exists_cells (A := fun i s a => ∀ j, M (N j) i s a ≲ Λ Y t ∧ M (V j) i s a ≲ Λ Y t ∧ ValuedField.Lies (U ∪ X)ᶜ (M (N j) i s a) ∧ ValuedField.Lies Xᶜ (M (V j) i s a))
    (B := fun i S s a => 𝒦.Matches g m δ ε t (S₀ i) S (r i) (R · i) (fun j => M (N j) i s a) fun j => M (V j) i s a) fun S => ?_).mono
      fun i k => ⟨S₀ i, fun S => have ⟨_, _, k⟩ := k S; ⟨_, _, k⟩⟩
  filter_upwards [near l₁ b₂ b₁ S, near l₂ b₁ b₂ S, share, eventually_all.2 fun j => (σ.bounded (bN j)).and <| (σ.bounded (bV j)).and <|
    (σ.lies (bN j) (cU.union cX) dY (oN j)).and (σ.lies (bV j) cX (by sites) (oV j))] with p l₁ l₂ share k
  obtain ⟨y⟩ := Y.gauss.mean.nonempty
  have w (j y) := ((k j).1 y).trans (lat_within_ball _ 0)
  have eq (j y) := diag_eq_smul (onr (σ.i p) y) (ValuedField.Lies.mono ((k j).2.2.1 y) (by simp)) (w j y)
  simp only [← familySmul_familySmul, Finset.sup_apply, familySmul_apply, eq] at l₁ l₂
  refine ⟨fun j => ⟨(k j).1 y, (k j).2.1 y, (k j).2.2.1 y, (k j).2.2.2 y⟩, l₂, l₁, (Weight.prob_mono _ fun y => ?_).trans share⟩
  exact lt_of_le_of_lt (α := ℝ) (gens_mono (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl) le_rfl
    (finsetSup_within_iff.2 fun j _ => (FilledFibreForms.diag_within _ (w j y)).trans_le le_sup_right))

omit [n.AtLeastTwo] in
theorem exists_away {α : Type*} [MulAction Laurent.Sym α] {z : α} {f u : Frac Y 𝒰} (h : z ⫫ (f, u)) (cU : U.Countable) (cX : X.Countable)
    (dY : Disjoint Y.sites (U ∪ X)) (dX : Disjoint U X) (oU : Lies U f) :
    ∃ τ : Laurent.Sym, τ • f = f ∧ Lies (Y.sites ∪ (U ∪ X))ᶜ (τ • z) ∧ Lies (Y.sites ∪ X)ᶜ (τ • u) := by
  obtain ⟨W, cW, o, p⟩ := h.exists_countable
  obtain ⟨Z, l, cZ, o⟩ := o.exists_countable
  obtain ⟨π, fix, d⟩ := exists_copy cW cZ (Y.countable.union (cU.union cX)) (Set.subset_compl_iff_disjoint_left.1 l)
  replace o := (o.image π).mono d.subset_compl_left
  obtain ⟨τ, eq, k⟩ := (lies_prod.2 ⟨oU.mono (by sites), o.mono (by sites)⟩).exists_copy (Y.countable.union cX) (Nominal.lies (π • u))
  rw [Prod.smul_mk, Prod.mk.injEq] at eq
  exact ⟨τ * π, by rw [mul_smul, (lies_prod.1 p).1.fixed fix, eq.1], by rwa [mul_smul, eq.2], by rwa [mul_smul]⟩

theorem exists_flat [𝒳.Generating] {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {h : v.IsForms 𝒰 𝒜} (Φ : Framed Y 𝒳 φ.pt) (all : v.frames = 𝒳.frames)
    (gen : ∀ b, Tendsto φ.pt (T.vertex b 0).mean.ae 𝒳.generic) (atom : Φ.kernels.Atom g m) (pg : 0 < g) (pm : 0 < m) {f u : Frac Y 𝒰} (C : φ.Cornered h f u)
    (cU : U.Countable) (cX : X.Countable) (dY : Disjoint Y.sites (U ∪ X)) (dX : Disjoint U X) (oU : Lies U f) (pε : 0 < ε) (pδ : 0 < δ) :
    ∃ t ∈ Set.Ioc 0 δ, ∃ w ∈ Set.Ioc 0 δ, ∃ (L : 𝒜.Line) (J : Type) (_ : Fintype J) (_ : Nonempty J) (F : J → Frac Y 𝒰),
      Fintype.card J * t ≤ δ ∧ 𝒜.IsLine L ∧ (φ.data h).width L = both w ∧
      Lies (Y.sites ∪ (U ∪ X))ᶜ (L, F) ∧ (∀ j, F j ∈ φ.Hom 1 L ∧ IsUnit (F j)) ∧ ∀ r (R : J → _), Rep Y.gauss f r → (∀ i y, (r i y).On U) →
        (∀ j, Rep Y.gauss (F j) (R j)) → ∀ᶠ i in 𝒰, Φ.kernels.Flat (g / 2) (m + m) δ ε t U X (r i) (R · i) := by
  obtain ⟨e, pe, small⟩ := exists_pos_mul_lt (lt_min pε pδ) 2
  rw [lt_min_iff] at small
  obtain ⟨a, b, η, pη, k⟩ := C.corners
  have tr (b) : ∀ᶠ t in 𝓝[>] 0, ∀ w > 0, Φ.kernels.Transfers (T.vertex b 0) (w * t) (w * (η / 2)) e := by
    obtain ⟨M, p, k⟩ := Rational.transfer φ Φ all b 0 pe
    filter_upwards [Ioc_mem_nhdsGT (div_pos (half_pos pη) p)] with t l w q
    exact mul_div_cancel₀ (w * (η / 2)) p.ne' ▸ k (ample_wt (mul_pos q l.1)) fun _ => by grw [deg_wt, l.2, mul_div_assoc]
  obtain ⟨t, pt, ta, tb⟩ := (eventually_mem_nhdsWithin.and ((tr a⁻¹).and (tr b⁻¹))).exists
  obtain ⟨s, ps, st⟩ := exists_pos_mul_lt (div_pos pt (show (0 : ℝ) < 8 by simp)) n
  obtain ⟨size, k⟩ := k s ps
  have tiny (c) {d : ℝ} (p : 0 < d) : ∀ᶠ w in 𝓝 0, w * c ≤ d := ((continuous_mul_const c).tendsto' 0 0 (zero_mul _)).eventually_le_const p
  obtain ⟨w, pos, wδ, tδ, few, low⟩ := ((eventually_le_nhds pδ).and <| (tiny t pδ).and <| (tiny (size * t) pδ).and (tiny (η / 2) pe)).exists_gt
  obtain ⟨L, 𝔉, card, line, width, apart, mem, ne, ⟨A⟩, ⟨B⟩⟩ := k w pos
  replace pt := mul_pos pos pt
  replace st : n * (w * s) < w * t / 8 := by linarith [mul_lt_mul_of_pos_left st pos]
  replace ps := mul_pos pos ps
  have lt := mul_lt_mul_of_pos_left (half_lt_self pη) pos
  obtain ⟨τ, fix, off, ou⟩ := exists_away (apart.prod (pi_apart.2 fun j : 𝔉 => (mem j j.2).2.2.2.2)) cU cX dY dX oU
  have on (j : 𝔉) : Lies _ (τ • j.1.1) ∧ Lies _ (τ • j.1.2) := lies_prod.1 ((lies_prod.1 off).2.apply j)
  have away : (Y.sites ∪ (U ∪ X))ᶜ ⊆ Y.sitesᶜ := by sites
  refine ⟨w * t, ⟨pt, tδ⟩, w, ⟨pos, wδ⟩, τ • L, 𝔉, inferInstance, ne.to_subtype, (τ • ·.1.1), by grw [Fintype.card_coe, card, mul_left_comm, few],
    𝒜.isLine_smul τ line, ((φ.data h).width_smul τ L).trans width,
    lies_prod.2 ⟨(lies_prod.1 off).1, lies_pi.2 (on · |>.1)⟩, fun j => ⟨by simpa using (φ.data h).smul_hom τ (mem j j.2).1, by simp [mem j j.2]⟩, fun r R hr onr hR => ?_⟩
  have mul {W} {x y : Frac Y 𝒰} (a : Lies W x) (b : Lies W y) : Lies W (x * y) := (lies_prod.2 ⟨a, b⟩).of fun g e => (smul_mul' ..).trans congr($e.1 * $e.2)
  have ov (j) := mul ou ((on j).2.mono (by sites))
  have oF (j) := mul (oU.mono (by sites)) ((on j).1.mono away)
  choose N bN oN using fun j : 𝔉 => exists_basis (smul_S τ (mem j j.2).2.1) (cU.union cX) ((on j).2.mono (by sites)) ((on j).2.mono away)
  choose V bV oV using fun j : 𝔉 => exists_basis (mul_S (smul_S τ C.narrow) (smul_S τ (mem j j.2).2.1)) cX ((ov j).mono (by sites)) ((ov j).mono (by sites))
  have rat (j : 𝔉) : τ • j.1.1 ∈ φ.rational 𝒰 := have ⟨x, m, e⟩ := (φ.mem_hom h).1 (mem j j.2).1; smul_rational τ ⟨⟨x, h.field m⟩, e⟩
  have tN (j : 𝔉) : Term Y.gauss (φ.rational 𝒰) (τ • (f * j.1.1, j.1.2)) (R j * r) (N j) := by
    rw [Prod.smul_mk, smul_mul', fix]
    exact ⟨mul_mem C.rational (rat j), oF j, (MeanField.commute (oU.apart (on j).1 (by sites))).eq ▸ (hR j).mul hr, bN j⟩
  have tV (j : 𝔉) : Term Y.gauss (φ.rational 𝒰) (τ • (j.1.1, u * j.1.2)) (R j) (V j) := ⟨rat j, (on j).1.mono away, hR j, by simpa using bV j⟩
  obtain ⟨σ, atom, abs⟩ := atom.exists_stage 𝒰 pt ![Y.gauss, T.vertex a⁻¹ 0, T.vertex b⁻¹ 0]
  have rows (b) := (Φ.values (φ.vertex_mem b 0) (gen b)).rows (𝒰 := 𝒰) (φ.vertex_mem b 0)
  have o₁ : Lies Y.sitesᶜ (τ • fun j : 𝔉 => (f * j.1.1, j.1.2)) := lies_pi.2 fun j => lies_prod.2 ⟨(tN j).lies, (on j).2.mono away⟩
  have o₂ : Lies Y.sitesᶜ (τ • fun j : 𝔉 => (j.1.1, u * j.1.2)) := lies_pi.2 fun j => lies_prod.2 ⟨(tV j).lies, by rw [smul_mul']; exact (ov j).mono (by sites)⟩
  have l₁ := corner A rows (abs 0) (abs 1) (ta w pos) lt ps.le st.le (by simp only [Finset.forall_mem_image]; exact fun x m => ⟨⟨x, m⟩, rfl⟩)
    (fun j => by simp only [Finset.mem_image]; exact ⟨j, j.2, rfl⟩) τ (lies_prod.2 ⟨o₁, o₂⟩) tN tV
  have l₂ := corner B rows (abs 0) (abs 2) (tb w pos) lt ps.le st.le (by simp only [Finset.forall_mem_image]; exact fun x m => ⟨⟨x, m⟩, rfl⟩)
    (fun j => by simp only [Finset.mem_image]; exact ⟨j, j.2, rfl⟩) τ (lies_prod.2 ⟨o₂, o₁⟩) tV tN
  obtain ⟨j⟩ := ne.to_subtype
  obtain ⟨S₀, share⟩ := atom.share pg pm (Q := .univ) (β := τ • j.1) ⟨trivial, (tV j).lies, hR j, bN j⟩ (by simp [mem j j.2]) (by simp [mem j j.2])
  exact σ.flat bN bV hr.1 onr (hR · |>.1) cU cX dY oN oV pe (by linarith [small.1]) (by linarith [small.2]) l₁ l₂ share

end SteinbergForms.Tame.Kernels
