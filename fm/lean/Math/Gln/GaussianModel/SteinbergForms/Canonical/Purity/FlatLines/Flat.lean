import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.FarTranslate
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.TranslateLimit
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.RationalSections

namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Finset
open SteinbergRankThree (Bop)
open Real (exp)
open scoped BigOperators

variable {n : ℕ} [n.AtLeastTwo] {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {J α : Type} [Fintype J] [Nonempty J] {U S : Set Site} {a w u ω : Fin 2 → ℝ}
  {θ Θ b e ε ξ ρ δ τ η D : ℝ} {N : ℕ}
set_option linter.unusedSectionVars false

theorem map_sups {K : Lin} [Tensor K] (x : Galois.Point Ω K) {U : α → Set Site} {A : α → Ω.Sub Unit} (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (o : ∀ j, On (U j) (A j)) (F : Finset α) : x (F.sup A) = F.sup fun j => x (A j) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons j F m h =>
    have r : On (U j)ᶜ (F.sup A) := Class.finsetSup _ fun i k => On.compl (o i) (apart fun e => m (e ▸ k))
    rw [sup_cons, sup_cons, ← h]
    have a := rk_sup_add_inf (A j) (F.sup A); have b := rk_sup_add_inf (x (A j)) (x (F.sup A))
    rw [(On.indep_compl (o j) r).rk_inf] at a
    rw [(On.indep_compl (x.on (o j)) (x.on r)).rk_inf, x.rk_eq, x.rk_eq] at b
    exact (eq_of_le_of_rk_le (x.sup_le ..) (by rw [x.rk_eq]; linarith)).symm

section
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {B : Y.Pt → K.Sub Unit} {c : (Fin 2 → Fin n) → Y.Pt → Bop K}

theorem Corners.perm (h : Corners Y B a w δ c) (σ : Equiv.Perm Site) : Corners Y (fun y => perm σ (B y)) a w δ (σ • c ·) :=
  ⟨(h.1 · |>.perm σ), fun i => (Weight.congr _ fun y => by
    rw [← (GaussianFoundations.perm σ).excess_hom_eq (SteinbergForms.Atom.rg (c 0 y - c i y)), ← SteinbergForms.Atom.operatorRange_perm_smul, smul_sub]; rfl).trans_le (h.2 i)⟩

theorem Corners.sect (h : Corners Y B a w 0 c) (d : Disjoint Y.sites U) (b : Fam Y U B) (o : ∀ i y, (c i y).On U) (pw : 0 ≤ w) (l : ∀ k, n * |a k| ≤ u k) :
    Sect Y U B u w (c 0) := by
  have off (i) : Off Y.sites (c i) := (o i · |>.mono d.subset_compl_left)
  have ring (i) : c i ∈ Y.ringOff Y.sites := ⟨⟨_, (h.1 i).1⟩, off i⟩
  have error (i) : Fam Y U fun y => (Bop.val (c 0 y - c i y)).range :=
    .of (SteinbergForms.Sections.reads_form (sub_mem (ring 0) (ring i)) .top).1 fun y => Class.HasMap.image ((o 0 y).sub (o i y)) (Class.top _)
  have e := (b.reads.sup (.finsetSup (error · |>.reads) univ)).value_eq.trans <| sup_eq_left.2 <| Finset.sup_le fun i _ =>
    excess_eq_zero₂.1 ((((error i).reads.excess_eq_gauss_mean b.reads).trans_le (h.2 i)).antisymm (exc_nonneg ..))
  have k := Generate.base_of_corners (c := c) (v := u) (w := w) (b.sup (.finsetSup (s := univ) fun i _ => error i)) (abs_nonneg a) (fun k => le_add_of_le_of_nonneg (l k) (pw k))
    fun i => ⟨Generate.widen (h.1 i) (by rw [Generate.corner_apply, Divisor.corner]; gcongr; exact le_abs_self _), off i, fun _ => le_sup_of_le_right (le_sup_of_le (mem_univ i) le_rfl)⟩
  exact ⟨d, b, o 0, by simpa only [Base, Cover.Lengths.sections, e] using k⟩

theorem Spread.exists_power {B : J → Y.Pt → K.Sub Unit} (h : Spread Y B a w θ b e (ρ / 4 * ξ * b)) (approx : ∀ j σ, HodgeMetricFramesVote.Approx Y {Y.gauss.mean} fun y => perm σ (B j y))
    (rank : ∀ j y, exc ⊤ (B j y) = b) (pb : 0 < b) (pw : 0 ≤ w) (p : 0 < θ) (low : ∀ k, n * |a k| ≤ u k) {M m : ℕ} (card : M * Fintype.card J = m) (pξ : 0 < ξ)
    (small : ξ ≤ e ∧ e ≤ 1 ∧ m * θ ≤ Θ ∧ 4 * Θ * ξ ≤ ρ) (many : 1 ≤ e * m ∧ exp (-(e * m)) ≤ ρ / 4 ∧ exp (-(2 * ξ ^ 2 * m)) ≤ ρ / 4) (cS : S.Countable) :
    ∀ᶠ V in Site.large, V.Countable → (∀ j y, On V (B j y)) → ∀ σ : Fin M × J → Equiv.Perm Site, (Pairwise fun i j => Disjoint (σ i '' V) (σ j '' V)) →
      (∀ i, Disjoint (Y.sites ∪ S) (σ i '' V)) → letI A y := univ.sup fun i => perm (σ i) (B i.2 y)
        ∃ U κ D, Set.Countable U ∧ Disjoint S U ∧ (∀ i, σ i '' V ⊆ U) ∧ D ≤ Θ ∧ Sect Y U A u (((1 - 8 * e) * m) • w) κ ∧
          (Y.gauss.mean fun y => gens (ball (D + ρ)) ((κ y).lattice ⊔ sub (A y))) ≤ ρ * b ^ m ∧ (Y.gauss.mean fun y => gens (κ y).lattice (ball D ⊔ sub (A y))) ≤ ρ * b ^ m := by
  obtain ⟨c, k, μ, le, mixed⟩ := h
  obtain ⟨s₁, s₂, s₃, s₄⟩ := small
  obtain ⟨T, cT, oT⟩ := Y.exists_sites (a := fun i : _ × _ => c i.1 i.2) fun _ => ⟨_, ((k _).1 _).1⟩
  filter_upwards [Site.eventually_subset cT] with V s cV o σ apart far
  simp only [Set.disjoint_union_left] at far
  obtain ⟨U, κ, cU, d, sub, sect, lower, upper⟩ := Flats.exists_power (μ := μ) (b := b) apart (fun _ => cV.image _) (fun i => ((k i.2).perm (σ i)).sect (far i).1
    ⟨(approx _ _).reads (cV.image _) (far i).1 fun _ => On.image (o ..) _, fun _ => On.image (o ..) _⟩ (fun j y => ((oT (_, j) y).mono s).perm _) pw low)
    (fun i y => by simpa [excess_of_ge₂] using rank i.2 y) pb pw p (m := m) (by simpa) cS (far · |>.2) pξ (by linarith) many <| by
      have e (σ : Equiv.Perm Site) (f : Bop K) (A) : loss θ (σ • f).lattice (perm σ A) = loss θ f.lattice A := by
        rw [loss, loss, ← dep_move σ _ (f.lattice ⊔ _)]; simp
      refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left mixed m.cast_nonneg).trans_eq (by ring))
      rw [← Weight.const_mul]; refine Weight.congr _ fun y => ?_
      rw [← Nat.abs_cast m, ← abs_mul]; congr 1
      simp only [Pi.smul_apply, e, Fintype.sum_prod_type, sum_const]; rw [← Fintype.card_mul_expect]; simp only [← card, card_fin, Nat.cast_mul, abs_mul, Nat.abs_cast]; ring
  rw [mul_div_cancel₀ _ four_ne_zero] at lower upper
  have : 0 ≤ m * θ := by positivity
  refine ⟨U, κ, _, cU, d, sub, by nlinarith, sect, (Weight.mono _ fun y => ?_).trans lower, upper⟩
  exact gens_mono (ball_le_ball (by nlinarith)) le_rfl

structure Flat (X : Target Y) (O : Set X.G) (U : Set Site) (N : ℕ) (w u ω : Fin 2 → ℝ) (ε ρ D : ℝ) (B : Y.Pt → K.Sub Unit) (κ : Y.Pt → Bop K) : Prop where
  pos : 0 < N
  sect : Sect Y U B u ω κ
  lined : Lined X O U B (w + fun _ => ε) (1 / N) ε (ρ / N)
  rank (y) : N * exc ⊤ (B y) ∈ Set.Icc (1 - ρ) 1
  lower : N * (Y.gauss.mean fun y => gens (ball (D + ρ)) ((κ y).lattice ⊔ sub (B y))) ≤ ρ
  upper : N * (Y.gauss.mean fun y => gens (κ y).lattice (ball D ⊔ sub (B y))) ≤ ρ

end

variable {G : DimGroup} {Φ ι : Type} [Finite ι] [Group Φ] [TopologicalSpace Φ] {E : Lin} [Tensor E] [Complete E] {𝓕 : Functions G Φ E Ω} {𝓜 : 𝓕.Framed} [𝓜.S.Smooth]
  {T : SteinbergForms.Frame Ω G 𝓜.P} {Z : Ω.Sub Unit}

theorem IsNearlyTwigSubquotient.mono {O O' B} (h : IsNearlyTwigSubquotient 𝓜.v O U B w b τ η) (l : O ⊆ O') : IsNearlyTwigSubquotient 𝓜.v O' U B w b τ η :=
  let ⟨T, χ, d, κ, x, f, m, fit, o, c, r, e, p, s, rest⟩ := h; ⟨T, χ, d, κ, x, f, m, fit, o, c, r, e, p, s.trans l, rest⟩

variable (n 𝓜) in
structure Leg where
  [datum : SteinbergRankThree.Datum]
  {K : Lin}
  [tensor : Tensor K]
  [valued : ValuedField K]
  {Y : Fibre n K}
  X : Target Y
  s : Scales
  val : Y.Pt → Galois.Point Ω K
  shows : Shows 𝓜.v X val
  Mix {J : Type} [Fintype J] : ℝ → (J → G) → Prop

attribute [instance] Leg.tensor Leg.valued

abbrev Leg.weight (ℓ : Leg n 𝓜) := letI := ℓ.datum; (ℓ.s.chart ℓ.Y).weight

theorem Leg.weight_pos (ℓ : Leg n 𝓜) (p : Width.Pos w) (k) : 0 < ℓ.weight w k := mul_pos (ℓ.s.pos k) (p _)

variable (T Z) in
def Leg.Supplies (ℓ : Leg n 𝓜) (ℛ : Filter ℝ) : Prop := letI := ℓ.datum; ∀ w : Width, w.Pos → ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ ψ in G.thin, ∃ a, ∃ θ > 0, ∀ᶠ r in ℛ,
  ∀ {J : Type} [Fintype J] [Nonempty J] {g : J → G}, ∀ γ > 0, ℓ.Mix (γ / 5) g →
    Spread ℓ.Y (fun j y => ℓ.val y (𝓜.v.act (g j) (𝓕.act (𝓕.Fr fun k => r + Real.log (w k)) (T.K 𝓜.v.pt ψ ⊔ Z))))
      (exp r • a) ((exp r * (1 - e)) • ℓ.weight w) (θ * exp r) (T.unit * ψ.area) e γ

def AreFlat (ℓ : ι → Leg n 𝓜) : Prop := ∀ w : Width, w.Pos → ∀ ε > 0, ∀ O : ∀ p, letI := (ℓ p).datum; Set (ℓ p).X.G, (∀ p, O p ∈ 𝓝 1) → ∃ Θ > 0, ∀ ρ > 0, ∀ S : Set Site, S.Countable →
  ∃ N U B, Set.Countable U ∧ Disjoint S U ∧ ∀ p, letI := (ℓ p).datum
    ∃ D ≤ Θ, ∃ κ, Flat (ℓ p).X (O p) U N w ((ℓ p).weight fun _ => ρ) ((ℓ p).weight w) ε ρ D ((ℓ p).val · B) κ

variable (mem : T ∈ 𝓜.v.frames) (one : T.width = 1) (const : 𝓜.v.const Z) (compl : IsCompl T.space Z)
include compl

theorem excess_top_twigKernel_sup_eq_area {ψ} (fit : 𝓜.S.Fits T ψ) : exc ⊤ (T.K 𝓜.v.pt ψ ⊔ Z) = T.unit * ψ.area := by
  have a := rk_sup_add_inf T.space Z; have b := rk_sup_add_inf (T.K 𝓜.v.pt ψ) Z
  rw [compl.sup_eq_top, compl.inf_eq_bot] at a; rw [(compl.disjoint.mono_left (T.K_le ..)).eq_bot] at b
  rw [← 𝓜.S.exc_K fit 𝓜.v.pt, excess_of_ge₂ le_top, excess_of_ge₂ (T.K_le ..)]; linarith

include mem one const

theorem Tiled.flow {O g} {ψ : Cell G} (h : Tiled O (ψ.about g)) (small : O ⊆ 𝓜.S.nhd) (z : ψ ≠ 0) (thin : ∀ i, 𝓜.S.bound * ψ.peak i ≤ e) (le : e ≤ 1) (r : Width)
    (wide : ∀ i, exp (r i) * (1 + e) ≤ w i ∧ exp (r i) * e ≤ τ) (p : 0 < η) :
    ∀ᶠ U in Site.large, IsNearlyTwigSubquotient 𝓜.v O U (𝓜.v.act g (𝓕.act (𝓕.Fr r) (T.K 𝓜.v.pt ψ ⊔ Z))) w (T.unit * ψ.area) τ η := by
  let σ := 𝓜.sym (𝓕.Fr r)
  have c : 𝓜.v.const (𝓕.act (𝓕.Fr r) Z) := 𝓜.sym_emb _ const ▸ σ.const const
  have pos := (𝓕.scaling (𝓕.Fr r)).scale_pos
  have field (A : Ω.Sub Unit) : 𝓜.v.field A := 𝓜.field_eq ▸ trivial
  have k := (h.scale pos).twiggy (w := w) (τ := τ) (𝓜.const_eq ▸ 𝓜.field_eq ▸ 𝓕.swaps) (σ.mem mem) c (by
    rw [← σ.map_space mem, 𝓜.sym_emb _ (𝓜.v.const_space mem)]
    exact .of_eq (by rw [← Hom.map_inf, compl.inf_eq_bot]; simp) (by rw [← Hom.map_sup, compl.sup_eq_top]; simp)) small
    (Cell.area_pos.1 (by simpa [Cell.area_scale pos, G.vol_pos pos] using Cell.area_pos.2 z)) (fun i => by
      simp only [Cell.peak_scale pos, σ.width_eq mem, one, mul_one, Pi.mul_apply, Pi.one_apply, 𝓕.scale_Fr, Cell.peak_about]
      have := mul_le_mul_of_nonneg_left (thin i) (Real.exp_pos (r i)).le
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [wide i, Real.exp_pos (r i)]) p
  rw [Cell.area_scale pos, ← mul_assoc, σ.unit_eq mem, Cell.area_about, ← Scaling.app_eq_scale _ (𝓕.aut_Fr r), Scaling.app_about, 𝓕.aut_Fr] at k
  rwa [Hom.map_sup, 𝓜.act_K _ (𝓜.v.subset mem), (𝓜.v.act g).map_sup (field _) (field _), 𝓜.v.act_const g c, 𝓜.v.act_K g (σ.mem mem), Frame.K_smul]

set_option maxHeartbeats 800000 in
theorem areFlat {ℓ : ι → Leg n 𝓜} {ℛ : Filter ℝ} [ℛ.NeBot] (far : ℛ ≤ atBot) (supplies : ∀ p, (ℓ p).Supplies T Z ℛ) {H : G → Prop}
    (tiled : ∀ O ∈ 𝓝 1, ∃ᶠ ψ in G.thin, ∀ g, H g → Tiled O (Cell.about ψ g))
    (mix : ∀ γ > 0, ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (g : J → G), (∀ j, H (g j)) ∧ ∀ p, (ℓ p).Mix γ g) : AreFlat ℓ := fun w pw ε pε O o => by
  have tiny {c} (p : 0 < c) (x : ℝ) : ∀ᶠ e in 𝓝 0, x * e ≤ c := (tendsto_id.const_mul x).eventually_le_const (by simpa)
  obtain ⟨e, pe, le, narrow⟩ := ((tiny one_pos 40).and (eventually_all.2 fun k => tiny pε (24 * w k))).exists_gt
  choose O' o' lined using fun p => letI := (ℓ p).datum; (ℓ p).shows.lined _ (o p)
  obtain ⟨ψ, tiled, z, fit, half, thin, h⟩ := ((tiled _ (inter_mem 𝓜.S.nhd_mem (iInter_mem.2 o'))).and_eventually <| Cell.thin_ne_zero.and <| (𝓜.S.thin_fits (𝓜.v.subset mem)).and <|
    (Cell.tendsto_area_thin.eventually (tiny one_half_pos T.unit)).and <| (eventually_all.2 fun k => (tendsto_pi_nhds.1 Cell.tendsto_peak_thin k).eventually (tiny pe 𝓜.S.bound)).and <|
    eventually_all.2 fun p => supplies p w pw e ⟨pe, by linarith⟩).exists
  choose a θ pθ h using h
  have pb := mul_pos T.unit_pos (Cell.area_pos.2 z)
  obtain ⟨Θ, pΘ, deep⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun p => eventually_ge_atTop (2 * θ p))).exists
  refine ⟨Θ, pΘ, fun ρ pρ R cR => ?_⟩
  obtain ⟨S, cS, sR, sites⟩ := Site.exists_large ((Site.eventually_subset cR).and (eventually_all.2 fun p => letI := (ℓ p).datum; Site.eventually_subset (ℓ p).Y.countable))
  obtain ⟨ξ, pξ, ξe, ξρ⟩ := ((eventually_le_nhds pe).and (tiny pρ (4 * Θ))).exists_gt
  obtain ⟨J, _, _, g, good, mix⟩ := mix (ρ / 4 * ξ * (T.unit * ψ.area) / 5) (by positivity)
  have grow {c : ℝ} (p : 0 < c) := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop p
  have fall {c : ℝ} (p : 0 < c) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (grow p)).eventually_le_const (div_pos pρ four_pos)
  obtain ⟨m₀, many⟩ := eventually_atTop.1 <| ((tendsto_pow_atTop_nhds_zero_of_lt_one pb.le (by linarith)).eventually_le_const pρ).and <|
    ((grow pe).eventually_ge_atTop 1).and ((fall pe).and (fall (c := 2 * ξ ^ 2) (by positivity)))
  obtain ⟨r, h, fine, enough, low⟩ := ((eventually_all.2 h).and <| (Real.tendsto_exp_atBot.mono_left far).eventually <| (tiny pe (Fintype.card J)).and <| (tiny one_pos m₀).and <|
    eventually_all.2 fun p => eventually_all.2 fun k => tiny ((ℓ p).weight_pos (fun _ => pρ) k) (n * |a p k|)).exists
  have ps := Real.exp_pos r
  obtain ⟨M, m, card, lo, hi⟩ : ∃ M m : ℕ, M * Fintype.card J = m ∧ 1 + 20 * e ≤ m * exp r ∧ m * exp r ≤ 1 + 21 * e := by
    have p : 0 < Fintype.card J * exp r := by have := Fintype.card_pos (α := J); positivity
    refine ⟨⌈(1 + 20 * e) / (Fintype.card J * exp r)⌉₊, _, rfl, ?_, ?_⟩ <;> rw [Nat.cast_mul, mul_assoc]
    · exact (div_le_iff₀ p).1 (Nat.le_ceil _)
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ p.ne']; linarith
  have pm : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at lo; linarith
  have : NeZero M := ⟨fun e => pm.ne (by simp [← card, e])⟩
  have two : m * exp r ≤ 2 := by linarith
  obtain ⟨small, many⟩ := many m (Nat.cast_le.1 (le_of_mul_le_mul_right (enough.trans (by linarith)) ps))
  have rank (j) : exc ⊤ (𝓜.v.act (g j) (𝓕.act (𝓕.Fr fun k => r + Real.log (w k)) (T.K 𝓜.v.pt ψ ⊔ Z))) = T.unit * ψ.area := by
    rw [← excess_top_twigKernel_sup_eq_area compl fit, excess_of_ge₂ le_top, excess_of_ge₂ le_top, (𝓜.v.act _).rk_eq (𝓜.field_eq ▸ trivial), Emb.rk_eq]
  have twiggy {η} (p : 0 < η) := eventually_all.2 fun j => (tiled _ (good j)).flow mem one const compl (w := (exp r * (1 + e)) • w) (τ := exp r * (ε / 2))
    Set.inter_subset_left z thin (by linarith) (fun k => r + Real.log (w k)) (fun k => by
      simp only [Real.exp_add, Real.exp_log (pw k), Pi.smul_apply, smul_eq_mul]; exact ⟨by linarith, by nlinarith [narrow k]⟩) p
  replace h (p) := h p _ (by positivity) (mix p)
  generalize T.unit * ψ.area = b, 𝓕.act (𝓕.Fr fun k => r + Real.log (w k)) (T.K 𝓜.v.pt ψ ⊔ Z) = A at h twiggy rank small pb half
  obtain ⟨N, pN, nb, nb'⟩ : ∃ N : ℕ, 0 < N ∧ N * b ^ m ≤ 1 ∧ 1 - ρ ≤ N * b ^ m := have p := pow_pos pb m
    ⟨⌊1 / b ^ m⌋₊, Nat.floor_pos.2 ((one_le_div p).2 (pow_le_one₀ pb.le (by linarith))), (le_div_iff₀ p).1 (Nat.floor_le (by positivity)),
      by linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one (1 / b ^ m))]⟩
  obtain ⟨V, cV, twiggy, power⟩ := Site.exists_large <| (twiggy (η := ρ / N / m) (by positivity)).and <| eventually_all.2 fun p => letI := (ℓ p).datum
    (h p).exists_power (u := (ℓ p).weight fun _ => ρ) (fun j σ => by simpa only [Point.map_perm] using (ℓ p).shows.approx (perm σ (𝓜.v.act (g j) A)))
      (fun j _ => by simpa [excess_of_ge₂, Spec.rk_eq] using rank j) pb
      (smul_nonneg (mul_nonneg ps.le (by linarith)) ((ℓ p).weight_pos pw · |>.le)) (mul_pos (pθ p) ps) (fun k => le_of_eq_of_le (by simp [abs_mul]; ring) (low p k)) card pξ
      ⟨ξe, by linarith, by have := pθ p; linear_combination θ p * two + deep p, ξρ⟩ many cS
  obtain ⟨σ, ⟨-, -, apart⟩, off⟩ := exists_copies (Fin M × J) Set.countable_empty cV cS (by simp)
  replace off (i p) := letI := (ℓ p).datum; ((off i).mono_left (sites p)).union_left (off i)
  have on (j) : On V (𝓜.v.act (g j) A) := let ⟨_, _, _, _, _, _, _, _, o, _⟩ := twiggy j; o.2.2
  choose U κ D cU d sub depth sect lower upper using fun p => power p cV (fun j _ => Point.on _ (on j)) σ apart (off · p)
  have cW := Set.countable_iUnion cU; have dW := Set.disjoint_iUnion_right.2 d
  have inside (p) := And.intro (Set.subset_iUnion U p) (dW.mono_left (sites p))
  refine ⟨N, _, univ.sup fun i => perm (σ i) (𝓜.v.act (g i.2) A), cW, dW.mono_left sR, fun p => ⟨_, depth p, κ p, ?_⟩⟩
  let := (ℓ p).datum
  simp only [map_sups _ apart fun i => On.image (on i.2) (σ i), Point.map_perm]
  have line := Lined.prod (fun i => lined p (cV.image _) ((off i p).mono_left le_sup_left)
    ((twiggy i.2).mono (Set.inter_subset_right.trans (Set.iInter_subset _ p)) |>.perm (σ i))) apart univ_nonempty
  simp only [Point.map_perm, card_univ, Fintype.card_prod, Fintype.card_fin, card, nsmul_eq_mul] at line
  refine ⟨pN, ((sect p).mono (inside p).2 ((sect p).fam.mono (inside p).1) (inside p).1 fun _ => le_rfl).weaken le_rfl ?_,
    line.mono cW (Set.iUnion₂_subset fun i _ => (sub p i).trans (inside p).1) (fun k => ?_) ((le_div_iff₀' (by positivity)).2 nb) (by linear_combination ε / 2 * two)
      (le_of_eq (by field_simp)), fun y => ?_, by grw [lower]; linear_combination ρ * nb, by grw [upper]; linear_combination ρ * nb⟩
  · rw [smul_smul]; refine le_smul_of_one_le_left ((ℓ p).weight_pos pw · |>.le) ?_
    clear * - lo le pe; nlinarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ (1 - 8 * e) * (1 - e) by nlinarith), mul_pos pe pe, pow_pos pe 3]
  · have := pw k; have := narrow k
    have l : m * exp r * (1 + e) ≤ 1 + 24 * e := by grw [hi]; clear * - le pe; nlinarith
    simp only [Pi.mul_apply, Pi.natCast_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]; linear_combination w k * l + this
  rw [excess_sup_eq_prod apart fun i => On.image (Point.on _ (on i.2)) (σ i), prod_eq_pow_card (b := b) fun i _ => by simpa [excess_of_ge₂, Spec.rk_eq] using rank i.2]
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, card] using ⟨nb', nb⟩

end SteinbergForms.Canonical.Folding.Flats
