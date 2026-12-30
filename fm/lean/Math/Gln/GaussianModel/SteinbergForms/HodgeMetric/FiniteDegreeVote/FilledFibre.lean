import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.AnnihilatedSets
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.Deficits
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.WideFrameTransport

noncomputable section

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations Maass RankTwoForms Filling Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Finite ι] [Finite κ] (Y : Fibre n K) (𝓕 : Set (Weight Y.Pt))
  {D : Filling.Divisor n} {ε : ℝ}

def Approx (A : Y.Pt → K.Sub ι) : Prop := ∀ _ : Fintype ι, ∀ ε > 0, ∃ B : Y.Pt → K.Sub ι, Definable B ∧ ∀ w ∈ 𝓕, (w fun y => dist (B y) (A y)) ≤ ε

variable {Y 𝓕}

namespace Approx

variable {A B : Y.Pt → K.Sub ι} {C : Y.Pt → K.Sub κ} {g : Matrix κ ι (Y.Pt → Bop K)}

theorem of_definable (h : ∀ [Fintype ι], Definable A) : Approx Y 𝓕 A := fun _ _ e => ⟨A, h, by simp [e.le]⟩

theorem inf (a : Approx Y 𝓕 A) (b : Approx Y 𝓕 B) : Approx Y 𝓕 fun y => A y ⊓ B y := fun _ ε e =>
  have ⟨_, p, a⟩ := a ‹_› _ (half_pos e); have ⟨_, q, b⟩ := b ‹_› _ (half_pos e)
  ⟨_, p.inf q, fun w m => (w.mono fun _ => dist_inf_inf ..).trans (by rw [Weight.map_add]; linarith [a w m, b w m])⟩

theorem sup (a : Approx Y 𝓕 A) (b : Approx Y 𝓕 B) : Approx Y 𝓕 fun y => A y ⊔ B y := fun _ ε e =>
  have ⟨_, p, a⟩ := a ‹_› _ (half_pos e); have ⟨_, q, b⟩ := b ‹_› _ (half_pos e)
  ⟨_, p.sup q, fun w m => (w.mono fun _ => dist_sup_sup ..).trans (by rw [Weight.map_add]; linarith [a w m, b w m])⟩

protected theorem mono {𝓖} (a : Approx Y 𝓕 A) (l : 𝓖 ⊆ 𝓕) : Approx Y 𝓖 A := fun i ε e => (a i ε e).imp fun _ h => ⟨h.1, fun w m => h.2 w (l m)⟩

theorem preimage (c : Approx Y 𝓕 C) (m : ∀ k i, g k i ∈ Y.forms D) : Approx Y 𝓕 fun y => (ev g y).preimage (C y) := fun _ ε e =>
  have := Fintype.ofFinite κ; have ⟨_, p, c⟩ := c this ε e;
  ⟨_, p.preimage fun k i => mem_all (m k i), fun w m => (w.mono fun _ => Lin.Map.dist_preimage_le ..).trans (c w m)⟩

theorem range (m : ∀ k i, g k i ∈ Y.forms D) : Approx Y 𝓕 fun y => (ev g y).range :=
  have := Fintype.ofFinite ι; of_definable (.range fun k i => mem_all (m k i))

theorem _root_.SteinbergForms.HodgeMetricFramesVote.ev_unit (a : P → Bop K) : ev (.of fun _ _ => a) = fun y => Bop.val (a y) := by ext; simp

theorem _root_.SteinbergForms.HodgeMetricFramesVote.ev_mat (f : Mat ι κ) : ev (.of fun k i (_ : P) => (f.row k i : Bop K)) = fun _ => .ofMat f := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  ext; simp [Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype, ← zsmul_one, -zsmul_eq_mul]

theorem _root_.SteinbergForms.HodgeMetricFramesVote.range_row [Fintype κ] (g : Matrix Unit κ (P → Bop K)) (y) : (ev g y).range = Finset.univ.sup fun k => (Bop.val (g () k y)).range := by
  classical
  have e (x) : ev g y x = ∑ k, Bop.val (g () k y) fun _ => x k := by ext; simp
  refine le_antisymm (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ?_) (Finset.sup_le fun k _ => Lin.Map.image_le_iff.2 fun x _ => ?_)
  · rw [e]; exact sum_mem fun k m => Finset.le_sup (f := fun k => (Bop.val (g () k y)).range) m (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)
  · refine Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Pi.single k (x ()), trivial, ?_⟩)
    rw [e, Fintype.sum_eq_single k fun j n => by simp [n]]; simp

theorem val {a} (m : a ∈ Y.forms D) : Approx Y 𝓕 fun y => (Bop.val (a y)).range := by
  simpa only [ev_unit] using range (g := .of fun _ _ : Unit => a) fun _ _ => m

theorem const (X : K.Sub Unit) : Approx Y 𝓕 fun _ => X := by obtain ⟨e, -, -, rfl⟩ := Bop.exists_proj X; exact val (Y.const_mem e)

theorem pow {A : Y.Pt → K.Sub Unit} (a : Approx Y 𝓕 A) : Approx Y 𝓕 fun y => (A y).pow ι := by
  simp only [Lin.Sub.pow, Lin.Sub.inter, ← Lin.Map.preimage_ofMat]
  induction @Finset.univ ι (.ofFinite ι) using Finset.cons_induction with
  | empty => exact of_definable .top
  | cons i s _ ih =>
    simp only [Finset.inf_cons]
    have := a.preimage (D := 0) (g := .of fun (k : Unit) (j : ι) _ => (((Mat.pull fun _ => i).row k j : ℤ) : Bop K)) fun _ _ => Y.const_mem _
    rw [ev_mat] at this; exact this.inf ih

variable {G : Type} [Group G] (T : Y.Toric G) (le : Y.gauss.mean ∈ 𝓕)
include le

theorem mean_rk (a : Approx Y 𝓕 A) {u} (t : Y.gauss.mean.map (T.move u) ∈ 𝓕) :
    Y.gauss.mean (fun y => rk (A (T.move u y))) = Y.gauss.mean fun y => rk (A y) := eq_of_forall_dist_le fun ε e => by
  cases nonempty_fintype ι
  obtain ⟨B, b, h⟩ := a ‹_› _ (half_pos e)
  have near (w) (m : w ∈ 𝓕) : dist (w fun y => rk (B y)) (w fun y => rk (A y)) ≤ ε / 2 := (w.abs_sub_le).trans ((w.mono fun _ => abs_rk_sub_le ..).trans (h w m))
  have k : dist (Y.gauss.mean fun y => rk (B (T.move u y))) (Y.gauss.mean fun y => rk (A (T.move u y))) ≤ ε / 2 := near _ t
  grw [dist_triangle_left _ _ (Y.gauss.mean fun y => rk (B y)), near _ le, ← b.mean_move T u, k, add_halves]

theorem mean_excess_move (a : Approx Y 𝓕 A) (b : Approx Y 𝓕 B) {u} (t : Y.gauss.mean.map (T.move u) ∈ 𝓕) :
    Y.gauss.mean (fun y => exc (A (T.move u y)) (B (T.move u y))) = Y.gauss.mean fun y => exc (A y) (B y) := by
  simp only [exc, Weight.map_sub, mean_rk T le b t, mean_rk T le (sup a b) t]

theorem general (a : Approx Y 𝓕 A) (e : 0 < ε) : ∃ (c : ι → Bop K) (g : K.Map Unit ι), ev (.of fun i _ (_ : Y.Pt) => c i) = (fun _ => g) ∧
    Y.gauss.mean (fun y => if 1 ≤ exc ⊤ (A y) then rk (g.preimage (A y)) else 0) ≤ ε := by
  cases nonempty_fintype ι
  obtain ⟨B, ⟨Φ, b⟩, d⟩ := a ‹_› _ (half_pos e)
  obtain ⟨c, h⟩ := Y.gauss.exists_column (a := Φ.f) (b := Φ.h) (fun m i => (Φ.f_mem m i).1) (fun m i => (Φ.h_mem m i).1) (half_pos e)
  replace h : (Y.gauss.mean fun y => min 1 (exc ⊤ (B y))) - ε / 2 ≤ Y.gauss.mean fun y => exc (Bop.toMap c).range (B y) := by
    simpa only [Bop.toMap_mul, toMap_eq, Lin.Map.range, Lin.Map.image_comp, ← b, Formula.sub, excess_preimage_eq_excess_image₂] using h
  refine ⟨(c · ()), Bop.toMap c, by ext; simp [Bop.toMap_apply], (Y.gauss.mean.mono (g := fun y => min 1 (exc ⊤ (B y)) - exc (Bop.toMap c).range (B y) +
    dist (B y) (A y)) (fun y => ?_) (.of_mem (a := 0) (b := 1) fun y => by split; exacts [rk_mem _, by simp])).trans ?_⟩
  · generalize Bop.toMap c = g
    have r (Z) : rk (g.preimage Z) = 1 - exc g.range Z := by simp [Lin.Map.rk_preimage]
    split <;> cases min_cases 1 (exc ⊤ (B y)) <;> linarith [r (A y), r (B y), rk_nonneg (g.preimage (B y)), excess_mono₃ (le_top (a := g.range)) (le_refl (B y)),
      excess_triangle₄ ⊤ (B y) (A y), excess_triangle₄ g.range (A y) (B y), dist_eq_excess_add_excess (B y) (A y), exc_nonneg (A y) (B y), exc_nonneg (B y) (A y)]
  · rw [Weight.map_add, Weight.map_sub]; linarith [d _ le]

end Approx

variable {G : DimGroup} [MulAction G P] {S : Variety K G P}

variable (Y) in
def Narrow : Prop := ∃ C > 0, ∀ A B : Y.Pt → K.Sub Unit, Approx Y {Y.gauss.mean} A → Approx Y {Y.gauss.mean} B → ∀ τ > 0, ∀ θ,
  C * (Y.gauss.mean fun y => dist (A y) (B y)) < θ * τ → Likely Y θ (𝓟 {y | dist (A y) (B y) ≤ τ})

variable (Y 𝓕) in
structure Chow (F : S.Ground) (φ : Y.Pt → P) (H : Filling.Divisor n) : Prop where
  nonneg : 0 ≤ H
  deg_eq : deg H = 1
  le : Y.gauss.mean ∈ 𝓕
  narrow : Narrow Y
  isGeneric (y) : F.Generic (φ y)
  near {T} (ψ) : T ∈ F.frames → Approx Y 𝓕 fun y => T.K (φ y) ψ
  scales (ψ : Cell G) : ψ.supp ⊆ S.nhd → ∃ᶠ w : ℝ in atTop, ∀ ε > 0, ∃ b, ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ T ∈ F.frames, T.width = (fun _ => t * w) ∧
    Y.gauss.Spanned ((t * b) • H) (ε * rk T.space) fun y => T.K (φ y) (t • ψ)

variable (Y) in
def number (D : Filling.Divisor n) (A : Y.Pt → K.Sub ι) : ℝ := letI := Fintype.ofFinite ι; ⨆ Z : {Z // Sections Y D A Z}, rk Z.1

theorem number_le [Fintype ι] {A : Y.Pt → K.Sub ι} {c} : number Y D A ≤ c ↔ ∀ Z, Sections Y D A Z → rk Z ≤ c := by
  obtain rfl := Subsingleton.elim (Fintype.ofFinite ι) ‹_›
  let := Fintype.ofFinite ι
  have : Nonempty {Z // Sections Y D A Z} := ⟨_, .bot⟩
  exact (ciSup_le_iff ⟨_, Set.forall_mem_range.2 fun _ => rk_le_card _⟩).trans Subtype.forall

namespace Chow

variable {F : S.Ground} {φ : Y.Pt → P} {H : Filling.Divisor n} (h : Chow Y 𝓕 F φ H)
include h

theorem approx {T ψ} (m : T ∈ F.frames) (_ : S.Fits T ψ) : Approx Y 𝓕 fun y => T.K (φ y) ψ := h.near ψ m

theorem generic : ∀ᶠ y in Y.gauss.mean.ae, F.Generic (φ y) := .of_forall h.isGeneric

variable [S.Generating]

abbrev setup : Setup F where
  Y := Y.Pt
  Likely := Likely Y
  likely_mono := .mono
  likely_inf := .inf
  pt := φ
  generic := h.isGeneric
  generates y := (h.isGeneric y).generatesAt
  Form b f := ∃ a, (∀ k i, a k i ∈ Y.forms (b • H)) ∧ ev a = f
  mat f := ⟨_, fun _ _ => zero_smul ℝ H ▸ Y.const_mem _, ev_mat f⟩
  const _ c o := have ⟨e, o, _, _, r⟩ := Bop.exists_proj_off c o; ⟨_, ⟨_, fun _ _ => zero_smul ℝ H ▸ Y.const_mem e, ev_unit _⟩, o, r⟩
  mono := fun ⟨a, m, e⟩ l => ⟨a, fun k i => Y.forms_mono (smul_le_smul_of_nonneg_right l h.nonneg) (m k i), e⟩
  add := by
    rintro ι κ _ _ _ _ _ ⟨a, m, rfl⟩ ⟨b, n, rfl⟩
    cases nonempty_fintype ι; cases nonempty_fintype κ
    exact ⟨a + b, fun k i => add_mem (m k i) (n k i), by ext; simp [Finset.sum_add_distrib]⟩
  comp := by
    rintro ι κ μ _ _ _ s t _ _ ⟨a, m, rfl⟩ ⟨b, n, rfl⟩
    cases nonempty_fintype ι; cases nonempty_fintype κ; cases nonempty_fintype μ
    exact ⟨_, fun k i => sum_mem fun j _ => add_smul s t H ▸ Y.mul_mem (m k j) (n j i), funext (ev_mul a b)⟩
  move := by
    rintro b _ f g ⟨a, m, rfl⟩ e
    refine ⟨a.map (g • ·), fun k i => Y.perm_mem g (m k i), funext fun y => Lin.Map.graph_injective ?_⟩
    rw [e, ← toMap_eq, ← toMap_eq, Hom.map_graph, Bop.perm_toMap]; rfl

theorem exists_on {b} {f : Y.Pt → K.Map ι κ} (m : h.setup.Form b f) : ∀ᶠ R in Site.large, ∀ y, On R (f y).graph := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  obtain ⟨a, m, rfl⟩ := m
  choose R c o using fun k i => Y.exists_on (m k i)
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun i => Site.eventually_subset (c k i)] with U l y
  exact on_ev.2 fun k i => On.mono (o k i y) (l k i)

theorem chow (θ) (θ₀ : 0 < θ) : h.setup.Chow θ := fun ψ l => (h.scales ψ l).mono fun w k ε e => by
  obtain ⟨C, C₀, narrow⟩ := h.narrow
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt (mul_pos θ₀ e) C
  refine (k δ δ₀).imp fun b k => k.mono fun t ⟨T, m, width, κ, _, g, f, d⟩ => ?_
  simp only [toMap_eq] at d
  obtain ⟨p, -, idem, range⟩ := Bop.exists_proj T.space
  have fix {X} (l : X ≤ T.space) : (Bop.val p).image X = X := by
    rw [← inf_eq_right.2 l, ← range, ← Lin.Map.image_preimage, ← Lin.Map.image_comp, ← Lin.Map.mul_eq_comp, ← map_mul, idem]
  obtain ⟨R, c, a⟩ : ∃ R : Set Site, R.Countable ∧ h.setup.Spanned (t * b) R fun y => (Bop.val p).image (ev g y).range := by
    have one {a} (m : a ∈ Y.forms ((t * b) • H)) : ∀ᶠ R in Site.large, h.setup.Spanned (t * b) R fun y => (Bop.val (a y)).range :=
      have f : h.setup.Form (t * b) _ := ⟨.of fun _ _ => a, fun _ _ => m, ev_unit a⟩; (h.exists_on f).mono fun _ => .range f
    refine Site.exists_large ?_
    simp only [range_row]
    induction (Finset.univ : Finset κ) using Finset.cons_induction with
    | empty => simpa [Lin.Map.range] using one (zero_mem _)
    | cons a s _ ih =>
      filter_upwards [ih, one (zero_add ((t * b) • H) ▸ Y.mul_mem (Y.const_mem p) (f () a))] with R x y
      simpa [Lin.Map.image_sup, Lin.Map.range, Lin.Map.mul_eq_comp, Pi.sup_def] using y.sup x
  have r := T.rk_pos
  refine ⟨T, m, width, R, _, _, c, a, fun y => range ▸ Lin.Map.image_mono _ le_top, narrow _ _ (.range f) ((h.near (t • ψ) m).mono (by simpa using h.le)) _
    (mul_pos e r) θ (by grw [d, ← mul_assoc, ← mul_assoc]; gcongr), eventually_principal.2 fun y d => ?_⟩
  grw [← fix (T.K_le ..), Lin.Map.dist_image_le]; exact d

theorem built {A : h.setup.Y → K.Sub ι} (b : h.setup.Built A) : Approx Y 𝓕 A ∧ ∀ᶠ R in Site.large, ∀ y, On R (A y) := by
  induction b with
  | const => exact ⟨Approx.const _, (eventually_on _).mono fun _ o _ => o⟩
  | K _ m f => exact ⟨h.approx m f, (Site.eventually_subset (Frame.countable _)).mono fun _ l _ => On.mono (Frame.on_K ..) l⟩
  | inf _ _ a b => exact ⟨Approx.inf a.1 b.1, (a.2.and b.2).mono fun _ o y => Class.inf _ (o.1 y) (o.2 y)⟩
  | sup _ _ a b => exact ⟨Approx.sup a.1 b.1, (a.2.and b.2).mono fun _ o y => Class.sup _ (o.1 y) (o.2 y)⟩
  | range f => exact ⟨f.elim fun _ m => m.2 ▸ Approx.range m.1, (h.exists_on f).mono fun _ o y => Class.HasMap.image (o y) (Class.top _)⟩
  | preimage f _ a =>
    exact ⟨f.elim fun _ m => m.2 ▸ Approx.preimage a.1 m.1, ((h.exists_on f).and a.2).mono fun _ o y => Class.HasMap.preimage (o.1 y) (o.2 y)⟩

omit [S.Generating] in
theorem ample (d : 0 ≤ deg D) {B : ℝ} (p : 0 < B) : (D + B • H).Ample := fun k => by simpa [h.deg_eq] using add_pos_of_nonneg_of_pos (d k) p

def degrees (d : 0 ≤ deg D) : Degrees h.setup where
  sites := Y.sites
  countable := Y.countable
  mean := Y.gauss.mean
  vol B := rk (Y.frame (D + B • H))
  deficit B A := rk (Y.frame (D + B • H)) * Y.gauss.mean (fun y => rk (A y)) - number Y (D + B • H) A
  mean_le f g l := mean_le_add Y (.of_forall l) (.of_mem f) (.of_mem g)
  vol_mono _ p := by
    have := Y.unit_pos
    simp only [Y.rk_frame, Filling.Divisor.volume]; gcongr; simpa [h.deg_eq]
  nonneg {ι} _ _ A p := have := Fintype.ofFinite ι; sub_nonneg.2 (number_le.2 fun _ s => s.rk_le (h.ample d p))
  top {ι} _ _ _ := have := Fintype.ofFinite ι; sub_nonpos.2 (le_of_eq_of_le (by simp [mul_comm]) (number_le.1 le_rfl _ .top))
  bot _ := sub_nonpos.2 (le_of_eq_of_le (by simp) (number_le.1 le_rfl _ .bot))
  exact := by
    rintro ι κ _ _ B b _ A C - - ⟨g, m, rfl⟩ o
    cases nonempty_fintype ι; cases nonempty_fintype κ
    replace m (k i) : Acts Y (D + (B + b) • H - (D + B • H)) (g k i) := ⟨by simpa [add_smul] using m k i, fun y => on_ev.1 (o y) k i⟩
    generalize D + (B + b) • H = E, D + B • H = D' at *
    have a : number Y D' A ≤ number Y D' (fun y => A y ⊓ (ev g y).preimage (C y)) + number Y E (fun y => C y ⊔ (ev g y).image (A y)) - number Y E C :=
      number_le.2 fun Z z => le_sub_comm.1 <| number_le.2 fun Z' z' => by
        have := excess_preimage_eq_excess_image₂ (acts Y D' E g) Z Z'
        rw [excess_eq_rank_sub_rank_inf₂, exc, sup_comm] at this
        linarith [number_le.1 le_rfl _ (z.pull z' m), number_le.1 le_rfl _ (z.push z' m)]
    have e := congrArg Y.gauss.mean (funext fun y => (excess_eq_rank_sub_rank_inf₂ ..).symm.trans (excess_preimage_eq_excess_image₂ (ev g y) (A y) (C y)))
    simp only [exc, Weight.map_sub, sup_comm (Lin.Map.image _ _)] at e
    linarith [congr(rk (Y.frame D') * $e)]
  general {ι} _ A R ε b r o e := by
    cases nonempty_fintype ι
    obtain ⟨U, u, on⟩ := Site.exists_large (h.built b).2
    obtain ⟨c, g, eq, small⟩ := Approx.general h.le (h.built b).1 e
    obtain ⟨V, v, d, og⟩ := exists_on_union (U \ R) g.graph
    obtain ⟨p, fix, off⟩ := exists_copy (u.mono Set.sdiff_subset) v r d
    refine ⟨(perm p).onMap g, _, ⟨.of fun i _ _ => p • c i, fun _ _ => zero_smul ℝ H ▸ Y.const_mem _, funext fun y => ?_⟩,
      by rw [← Hom.map_graph]; sites [On.copy og fix], ⟨fun y => by split; exacts [rk_mem _, by simp], small⟩, fun y l => ?_⟩
    · rw [← congrFun eq y, ← toMap_eq, ← toMap_eq, Bop.perm_toMap]; rfl
    · nth_rw 1 [← On.fixed (On.inter (on y) (o y)) fix, ← Hom.map_preimage]; simp [-Hom.map_preimage, l]

end SteinbergForms.HodgeMetricFramesVote.Chow
