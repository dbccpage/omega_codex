import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.PureLatticeMaps
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.FewSections

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (value)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {U V R L : Set Site} {θ η γ μ ρ t s c a e : ℝ} {u v w : Width} {m k : ℕ}

theorem act_diag {f : K.Map Unit Unit} {M : K.Mod ι} (o : Lies U M) (a : On Uᶜ f.graph := by sites) : (diag ι f).act M = f.act (ball 0) • M := by
  ext z; rw [smul_eq_product, mem_reindex, mem_product_comm, ← act_wide a]
  rw [show diag ι f = (Lin.Map.ofMat (.pull (·, ()))).comp (wide ι f) by ext; simp [diag_apply, wide], mem_act, mem_act]; simp [funext_iff, Unique.forall_iff]

theorem dep_univ_le {M : Fin k → K.Mod ι} {N} (i : ∀ j, M j ≤ ball 0) (h : ∀ j, dep θ (M j) N ≤ c) : dep θ (Finset.univ.sup M) N ≤ k * c := by
  suffices ∀ s : Finset _, dep θ (s.sup M) N ≤ s.card * c by simpa using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [dep_zero]
  | cons j s _ l => grw [Finset.sup_cons, dep_sup_le (i j), h, l, Finset.card_cons]; push_cast; linarith

theorem exists_cover {S : K.Sub Unit} (u : U.Countable) (o : On Uᶜ S) (l : 1 ≤ k * rk S) :
    ∃ f : Fin k → K.Map Unit Unit, (∀ i, On Uᶜ (f i).graph ∧ (f i).act (ball 0) ≤ ball 0) ∧ ball 0 ≤ Finset.univ.sup fun i => (f i).act (lat S) := by
  obtain ⟨f, o, e, i⟩ := exists_onto_off (X := S.pow (Fin k)) (M := (ball 0 : K.Mod Unit)) le_rfl (by simpa) u
  refine ⟨fun j => f.comp (.ofMat (.of fun x i => if i = j then x () else 0)), fun j => ⟨Class.HasMap.comp (P := On _) o (.ofMat _),
    by grw [act_comp, act_ofMat, map_ball_le, i]⟩, e.ge.trans (act_le_iff.2 fun x m => (mem_preact _).2 ?_)⟩
  rw [← Finset.univ_sum_single x, map_sum]; rw [lat_pow] at m
  exact sum_mem fun j h => Finset.le_sup (f := fun j => (f.comp (.ofMat (.of fun x i => if i = j then x () else 0))).act (lat S)) h
    ((mem_act _).2 ⟨fun _ => x j, mem_pow.1 m j, by simp; congr 1; ext; simp [Pi.single_apply]⟩)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {σ : Scales} {A : Y.Pt → K.Sub Unit} {T : Stalk K X.G X.P} {Q S : K.Sub Unit}

theorem Divides.copies {E j a' e'} (h : Divides σ R L A v E θ η m Q S (rk S) c a e ![j]) (cR : R.Countable) (oS : On (Y.sites ∪ R)ᶜ S) (l : 1 ≤ k * rk S)
    (oj : On Rᶜ j.graph) (ij : j.act (ball 0) ≤ ball 0) (ha : k * a ≤ a') (he : k * e ≤ e') :
    ∃ j : Fin k → _, (∀ i, On Rᶜ (Lin.Map.graph (j i)) ∧ (j i).act (ball 0) ≤ ball 0) ∧ Divides σ R L A v E θ η m Q ⊤ 1 (k * c) a' e' j := by
  obtain ⟨f, hf, cover⟩ := exists_cover (Y.countable.union cR) oS l
  obtain ⟨π, oπ, eπ, -⟩ := exists_onto_off (X := (⊤ : K.Sub Unit)) (lat_le_ball S) (rk_mono le_top) (Y.countable.union cR)
  choose of int using hf
  have b {ι} [Fintype ι] i : (diag ι (f i)).act (ball 0) ≤ ball 0 := by grw [← ball_pow, act_diag_pow, int]
  refine ⟨fun i => (diag _ (f i)).comp j, fun i => ⟨Class.HasMap.comp (P := On _) (on_diag (On.mono (of i) (by simp))) oj, by grw [act_comp, ij, b]⟩, fun {α _ U w r H N} ker le card => ?_⟩
  obtain ⟨x, y⟩ := h ker le card
  simp only [Finset.univ_unique, Finset.sup_singleton, Matrix.cons_val_fin_one] at x y
  have e i M : (wide α ((diag _ (f i)).comp j)).act M = (diag _ (f i)).act ((wide α j).act M) := by rw [← act_comp]; congr 1; ext; simp [wide, diag_apply]
  have keep i : (diag _ (f i)).act (N.left (Fin (Y.dim E))) ≤ N.left _ := diag_le_self (int i) (Class.left _ ker.lies')
  refine ⟨fun Z o => ?_, ?_⟩
  · have i : (wide α j).act (lat Z) ≤ ball 0 := by grw [lat_le_ball, wide_ball, ij, ball_right]
    simp only [e]; exact (dep_univ_le (fun _ => by grw [i, b]) fun _ => (dep_act_le (b _) i (keep _)).trans (x Z o)).trans (by linarith)
  simp only [← wide_pow (α := α) _ (lat Q), e] at y ⊢
  have oD : Lies Y.sites ((σ.jets Y v E).right α) := Class.right _ (lies_jets v E); have iD := jets_le_ball (σ := σ) (Y := Y) (ι := α) v E
  generalize (σ.jets Y v E).right α = D, (wide α j).act ((lat Q).pow α) = P at y oD iD ⊢
  have q i : (f i).act (lat S) • D = (diag _ (f i)).act (D ⊓ (sub S).pow _) := by
    rw [← lat_smul, ← eπ, lat_top, ← act_comp, ← act_diag (f := π) oD, ← act_comp, ← act_diag oD (Class.HasMap.comp (P := On _) (On.mono (of i) (by simp)) (On.mono oπ (by simp)))]
    congr 1; ext; simp [diag_apply]
  have z := dep_univ_le (θ := θ) (M := fun i => (diag _ (f i)).act (D ⊓ (sub S).pow _)) (N := (Finset.univ.sup fun i => (diag _ (f i)).act P) ⊔ N.left _)
    (fun i => by grw [inf_le_left, iD, b]) fun i => dep_act_le (N := P ⊔ N.left _) (b i) (inf_le_of_left_le iD)
      ((act_sup ..).trans_le (sup_le_sup (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl) (keep i)))
  have oF i := Lies.act (lies_lat.2 oS) (of i)
  simp only [← q] at z
  grw [← finsetSup_smul (by sites), ← smul_le_left (Y := D) cover, ball_smul, twist_zero] at z
  grw [inf_le_left]
  have := dep_nonneg θ D (N.left _)
  linear_combination z + (k : ℝ) * y + he + dep θ D (N.left _) * l

theorem length_thickJets_thinTwig_le (packs : X.Packs σ.div) (boxed : X.Boxed) (m : T ∈ X.V.frames) (w₀ : w.Pos) (l : X.G.vol (w + T.width) < c) (θ₀ : 0 ≤ θ) :
    ∀ᶠ β in X.G.thin, ∀ {V φ}, Based T V φ → ∀ E,
      dep θ ((σ.jets Y w E).right Unit) ((sub (value Y (fibre T φ β))).left _) ≤ θ * σ.unit Y * c * (T.unit * β.area) := by
  filter_upwards [X.thin_fits m, thin_vol X _ l, thin_peak X (a := 0) w₀] with β f l wide V φ b E
  obtain ⟨p, off⟩ := packs w w₀ _ b.countable
  have d : Disjoint p.R.sites V := p.sites_eq ▸ b.off.union_left off.symm
  obtain ⟨Γ, s, j, -⟩ := boxed p.is ⟨p.mem, f.small, fun i => by simpa [p.width_eq] using wide i⟩ f (d.mono_right b.subset)
  have h := b.diagonal p f d s j l
  have x := (Reader.length_eq (divisorCoordinateFunction p E) (θ := θ) (A := fibre T φ β) le_rfl).le
  have := p.disjoint; have := lies_jets (σ := σ) (Y := Y) w E; have := (b.fam f).reads.on b.countable (b.fam f).on
  grw [← Reader.null_le, ← h.null, dep_ball θ₀, h.le, Reader.length, wide_eq, dep_inf_pow p.on_Q, Scales.unit_eq] at x
  exact le_of_mul_le_mul_left (by linarith) (pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) (σ.unit_pos Y).le)

theorem Absorbs.exists_maps {p : X.Pack v (σ.div v)} {W} (b : Absorbs p R A θ γ μ ρ t W) (a : Fam Y V A) (cV : V.Countable) (cR : R.Countable)
    (d : Disjoint (p.R.sites ∪ R) V) (d' : Disjoint p.R.sites R) (rA : ∀ y, exc ⊤ (A y) = μ) (θ₀ : 0 < θ) (μ₀ : 0 < μ) (ρ₀ : 0 ≤ ρ) (t₀ : 0 < t)
    (small : η ≤ t ∧ ρ * η ≤ t) {E} (tiny : t * (4 * rk (Y.frame E) + 6 * m + 1) ≤ γ) (iW : W ≤ ball 0) (oW : Lies (R ∪ V)ᶜ W) (oQ : On (R ∪ V)ᶜ Q) (rW : frk W ≤ rk Q)
    (big : 1 ≤ k * (μ * rk p.Q)) : ∃ L, Set.Countable L ∧ Disjoint L (R ∪ V) ∧ ∃ j : Fin k → _, (∀ i, On Rᶜ (Lin.Map.graph (j i)) ∧ (j i).act (ball 0) ≤ ball 0) ∧
      Divides σ R L A v E θ η m Q ⊤ 1 (k * rk p.Q) (k * rk p.Q * μ * γ) (k * rk p.Q * μ * (rk (Y.frame E) * γ * θ + γ)) j := by
  let q := divisorCoordinateFunction p E
  have oJ : On p.R.sites q.J := q.on_J
  have sY : Y.sites ⊆ p.R.sites := q.subset
  have q₀ := pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) (σ.unit_pos Y).le
  have := rk_nonneg (Y.frame E); have := a.old; have := a.on; have := a.reads.on cV a.on
  obtain ⟨f, of, eq, i⟩ := exists_onto_off (X := Q) iW ((frk_eq_rk_of_within_ball W).ge.trans rW) (cR.union cV)
  obtain ⟨L, lL, cL, oL⟩ := On.exists_countable of
  obtain ⟨e, e₀, near⟩ := exists_near (K := K) (ι := Fin (Y.dim E)) θ₀ (show 0 < t * (μ * rk p.Q) by positivity)
  obtain ⟨ε, ε₀, l₁, l₂⟩ : ∃ ε > 0, θ * ε < t * μ ∧ q.size * (θ * ε) < e := by
    refine (Eventually.and ?_ ?_).exists_gt <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; positivity)
  obtain ⟨B, oB, sat, rB, gen⟩ := exists_section (w := Y.gauss.mean) A (X := ball 0) cV (p.R.countable.union cR) d a.on (by simp) le_rfl μ₀.le
    (by simpa [rA] using excess_le_rk₂ ⊤ (A Y.gauss.mean.nonempty.some)) (by simp [rA]) θ₀ ε₀
  replace oB := Lies.span oB
  rw [← sat, inf_comm, ← lat] at gen
  generalize span B = B at oB rB gen
  simp only [sup_left_comm (lat B), ← dep_eq le_rfl] at gen
  have lB : lat B • lat q.J ≤ lat q.J := smul_le_self (lat_le_ball B)
  obtain ⟨j, oj, le, near⟩ := near (f := q.ρ.comp f) (M := lat B • lat q.J) (N := (sub (value Y A)).pow _) (by grw [act_comp, i, q.ρ_le, lat_le_ball])
    (lB.trans (lat_le_ball _)) (by
      have x := q.full θ₀ a (lat_le_ball B) (d.mono_left le_sup_left) (show Lies p.R.sitesᶜ _ by sites)
      have y := q.full θ₀ a le_rfl (d.mono_left le_sup_left) (by simp)
      rw [show (sub (value Y A)).left _ = ((sub (value Y A)).pow (Fin (Y.dim E))).right Unit by ext; simp [Unique.forall_iff]] at x y
      rw [show lat B ⊡ lat q.J = (lat B • lat q.J).right Unit by rw [smul_lat, product_lat]; ext; simp [Unique.forall_iff]; tauto] at x
      simp only [ball_product, twist_zero, dep_right, Nat.card_unique, Nat.cast_one, dep_split (lat_le_ball B) (lat_le_ball B) (sub _)] at x y
      rw [Weight.map_add, dep_split lB (lB.trans (lat_le_ball _))] at y
      have := q.size_nonneg
      grw [act_comp, i, q.ρ_le]; linear_combination y - x + q.size * gen + l₂.le) cR
    (Class.HasMap.comp (P := On _) (On.compl q.on_ρ d'.symm) (On.mono of (by simp))) (by sites) (by sites)
  have oQ : On (p.R.sites \ Y.sites) p.Q := q.on_Q
  have rS : rk (B ⊓ p.Q) = μ * rk p.Q := by rw [← rB, ← rk_inf_pow (by sites), pow_unit]
  have h : Divides .. := b.divides (m := m) a cV d d' rA θ₀ μ₀ ρ₀ t₀ small oB rB (gen.trans l₁.le) (On.inr oL) Set.subset_union_left i eq le near
  nth_rw 1 [← rS] at h
  exact ⟨_, p.R.countable.union cL, by sites, h.copies cR (by sites) (rS ▸ big) oj (le.trans (lB.trans (lat_le_ball _)))
    (by linear_combination k * rk p.Q * μ * (tiny + (2 * rk (Y.frame E) + 5 * m + 1) * t₀.le)) (by linear_combination k * rk p.Q * μ * tiny)⟩

set_option maxHeartbeats 400000 in
theorem Wide.divides (W : Wide X σ.div) (packs : X.Packs σ.div) (boxed : X.Boxed) (γ₀ : 0 < γ) (γ₁ : γ ≤ 1) : ∃ e > 0, ∀ u : Width, u.Pos →
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → ∀ θ ≥ 1, ∀ E m, ∃ η₀ > 0, ∀ η ≤ η₀, ∀ T ∈ X.V.frames, T.width = u → ∀ R : Set Site, R.Countable → Disjoint Y.sites (R ∪ T.sites) →
      ∃ L : Set Site, L.Countable ∧ Disjoint L T.sites ∧ ∀ᶠ β in X.G.thin, ∀ {V φ Λ}, Based T V φ → Disjoint (L ∪ R) V → rk Λ = rk T.space →
        Balanced Y.gauss.mean V Λ (fibre T φ β) (T.unit * β.area) θ e → ∃ ν ∈ Set.Icc 0 1, ∃ k : ℕ, ∃ c ≥ 0, c * (T.unit * β.area) ≤ 1 + γ ∧
          k * ν * (T.unit / σ.unit Y) ≤ (1 + γ) ^ 2 ∧ ∀ Q, On (R ∪ V)ᶜ Q → rk Q = ν → ∃ L, Set.Countable L ∧ Disjoint L (R ∪ V) ∧
            ∃ j : Fin k → _, (∀ i, On Rᶜ (Lin.Map.graph (j i)) ∧ (j i).act (ball 0) ≤ ball 0) ∧ Divides σ R L (fibre T φ β) (fun _ => δ) E θ η m Q ⊤ 1 c
              (c * (T.unit * β.area) * γ) (c * (T.unit * β.area) * (rk (Y.frame E) * γ * θ + γ)) j := by
  obtain ⟨e, e₀, pure⟩ := W.pure γ₀ γ₁
  refine ⟨e, e₀, fun u u₀ => ?_⟩
  have c₀ := X.G.vol_pos u₀; have κ₀ := σ.unit_pos Y
  filter_upwards [(Continuous.tendsto (f := fun δ : ℝ => X.G.vol ((fun _ => δ) + u)) (by fun_prop) 0).eventually_lt_const (u := (1 + e) * X.G.vol u)
    (by simpa [← Pi.zero_def, c₀])] with δ narrow δ₀ θ one E m
  obtain ⟨κ, pos, pure⟩ := pure u (fun _ => δ) u₀ fun _ => δ₀
  have θ₀ : 0 < θ := by positivity
  obtain ⟨t, t₀, tiny, small⟩ : ∃ t > 0, t * (4 * rk (Y.frame E) + 6 * m + 1) < γ ∧ t < θ * σ.unit Y * κ := by
    refine (Eventually.and ?_ ?_).exists_gt <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by (try rw [zero_mul]); positivity)
  obtain ⟨ρ, ρ₀, hρ⟩ : ∃ ρ > 0, ρ * t = θ * σ.unit Y * ((1 + e) * X.G.vol u) := ⟨_, by positivity, div_mul_cancel₀ _ t₀.ne'⟩
  refine ⟨t / (ρ + 1), by positivity, ?_⟩
  rintro η le T mem rfl R cR d
  obtain ⟨p, off⟩ := packs _ (fun _ => δ₀) _ (cR.union T.countable)
  replace off : Disjoint p.R.sites (R ∪ T.sites) := p.sites_eq ▸ d.union_left off.symm
  obtain ⟨L, cL, dL, pure⟩ := pure θ one T mem rfl p
  have := T.unit_pos; have := p.R.unit_pos; have q₀ := pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) κ₀.le
  have thin c {b} (p : 0 < b) := (Cell.tendsto_area_thin (G := X.G) |>.const_mul c).eventually_le_const (u := b) (by simpa)
  refine ⟨_, cL.union p.R.countable, by sites, ?_⟩
  filter_upwards [pure, X.thin_fits mem, X.thin_fits p.mem, thin_vol X _ narrow, Cell.thin_ne_zero, thin ((1 + γ) * p.R.unit) one_pos, thin (rk p.Q * T.unit) γ₀]
    with β pure f f' vol z ν₁ μ₁ V φ Λ b d rΛ bal
  replace z := Cell.area_pos.2 z
  obtain ⟨Γ, s, j, -⟩ := boxed p.is f' f (by sites)
  have diag := b.diagonal p f (by sites) s j vol
  have a := b.fam f; have := a.old
  obtain ⟨G, iG, oG, rG, S, iS, oS, left, full⟩ := diag.absorb (ρ := ρ + 1) (ε := t * (T.unit * β.area * rk p.Q)) a (b.exc_top_fibre f) (by positivity) b.countable
    (p.R.countable.union cR) (by sites) (by simp) θ₀ (by linarith) (by positivity)
  replace full : dep θ (ball 0) S ≤ t * rk p.Q := le_of_mul_le_mul_left
    (by linear_combination full + θ * p.R.unit * (X.G.vol_pos fun _ => δ₀).le - rk p.Q * hρ + θ * (1 + e) * X.G.vol T.width * Scales.unit_eq p) ρ₀
  obtain ⟨W, lW, oW, rW, Z, iZ, oZ, right, mass⟩ := pure (ε := t * (T.unit * β.area * rk p.Q)) b (by sites) bal rΛ diag (cR.union b.countable) (by sites) (by simp)
    (by positivity) iS oS (by rw [Scales.unit_eq]; linear_combination full + rk p.Q * small.le)
  obtain ⟨Z', lZ, oZ', rZ, gen⟩ := exists_general Y.gauss.mean _ θ₀ (show 0 < t * (T.unit * β.area) by positivity) b.countable (p.R.countable.union cR) (by sites) a.on oZ iZ
    (b.exc_top_fibre f · |>.le)
  obtain ⟨k, big, few⟩ : ∃ k : ℕ, 1 ≤ k * (T.unit * β.area * rk p.Q) ∧ k * rk p.Q * (T.unit * β.area) ≤ 1 + γ :=
    ⟨_, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity), ← μ₁]; exact le_of_eq (by field_simp)⟩
  refine ⟨(1 + γ) * (p.R.unit * β.area), ⟨by positivity, by linarith⟩, k, _, by positivity, few, by rw [Scales.unit_eq]; field_simp; linarith, fun Q oQ rQ =>
    Absorbs.exists_maps (ρ := ρ + 1) ⟨_, S, G, Z', diag.null, ⟨iS, iG, lZ.trans iZ⟩, ⟨oS, oG, oZ'⟩, ⟨rG, rZ⟩, full, ?_, left,
      right.trans' (dep_mono ((smul_le_left lZ (Lies.apart oZ' oS (by clear * -; sites)) (Lies.apart oZ oS (by clear * - d; sites))).trans_eq (mul_comm Z S)) le_rfl)⟩ a b.countable cR (by sites) (by sites) (b.exc_top_fibre f) θ₀ (by positivity) (by positivity) t₀
      ⟨le.trans (div_le_self t₀.le (by linarith)), (le_div_iff₀' (by positivity)).1 le⟩ tiny.le (lW.trans iS) oW oQ (rW.trans rQ.ge) big⟩
  have x := Y.gauss.mean.congr fun y => show dep θ (ball 0) (Z' ⊔ sub (fibre T φ β y)) + dep θ Z (sub (fibre T φ β y)) =
      θ * (T.unit * β.area) + dep θ Z (Z' ⊔ sub (fibre T φ β y)) by
    rw [← b.exc_top_fibre f y, ← dep_ball θ₀.le, dep_split lZ (lZ.trans iZ) (sub _), dep_split (lZ.trans iZ) (lZ.trans iZ) (sub _)]; ring
  rw [Weight.map_add, Weight.map_add, mean_const] at x; linarith

end SteinbergForms.Canonical.PairedFactors
