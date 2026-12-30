import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)
  {ψ : Profile G} {δ : ℝ} {u : G}

def slow (σ : SitedFieldEmbedding F F) (u : G) : SubField F where
  Mem A := ∀ ε > 0, ∃ C A' E, 0 < E u ∧ v.Vanishes E C A' ∧ exc (σ A) C ≤ ε ∧ exc A' A ≤ ε
  top ε e := let ⟨E, h⟩ := exists_le_on (isCompact_singleton (x := u)) 1
    ⟨⊤, ⊤, E, one_pos.trans_le (h u rfl), v.vanishes_of_le (Class.top _) (Class.top _) le_rfl, by simp [e.le]⟩
  inf a b ε e := by
    obtain ⟨C, A, E, p, h, c, a⟩ := a _ (half_pos e)
    obtain ⟨D, B, E', q, k, d, b⟩ := b _ (half_pos e)
    refine ⟨_, _, E ⊓ E', lt_min p q, (h.mono inf_le_left le_rfl le_rfl h.1).inf (k.mono inf_le_right le_rfl le_rfl k.1), ?_, ?_⟩
    · grw [σ.map_inf, excess_inf_inf, c, d, add_halves]
    · grw [excess_inf_inf, a, b, add_halves]
  map {_ _ _ _ f _} a ε e := let ⟨_, _, E, p, h, c, a⟩ := a ε e
    ⟨_, _, E, p, h.map f, by grw [σ.map_map, excess_map_le₃, c], by grw [excess_map_le₃, a]⟩
  comap {_ _ _ _ f _} a ε e := let ⟨_, _, E, p, h, c, a⟩ := a ε e
    ⟨_, _, E, p, h.comap f, by grw [σ.map_comap, excess_comap_le₄, c], by grw [excess_comap_le₄, a]⟩
  closed ι _ := isClosed_of_closure_subset fun A m ε e => by
    obtain ⟨B, b, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos e)
    obtain ⟨C, A', E, p, h, c, a⟩ := b _ (half_pos e)
    refine ⟨C, A', E, p, h, ?_, ?_⟩
    · grw [excess_triangle₄ _ (σ B), c, σ.excess_hom_eq, excess_le_dist₂, d, add_halves]
    · grw [excess_triangle₄ _ B, a, excess_le_dist₂, dist_comm, d, add_halves]
  perm_mem g _ a ε e := let ⟨_, _, E, p, h, c, a⟩ := a ε e
    ⟨_, _, E, p, h.perm g, by simpa using c, by simpa using a⟩

theorem field_le_slow (n : S.nhd ∈ 𝓝 u) {σ : SitedFieldEmbedding F F} (h : ∀ {ι : Type} [Finite ι] (A : F.Sub ι), σ A = v.act u A) : v.field ≤ slow v σ u := by
  obtain ⟨T, m, -⟩ := v.exists_frame one_pos
  rw [← v.fieldAt_bot]
  refine v.fieldAt_le_of_thin m v.tower.small (fun _ _ X c ε e => ?_) (Eventually.frequently ?_)
  · obtain ⟨E, p⟩ := exists_le_on (isCompact_singleton (x := u)) 1
    exact ⟨X, X, E, one_pos.trans_le (p u rfl), v.vanishes_of_le c (v.const_le c) le_rfl, by simp [h, v.act_const _ c, e.le]⟩
  rw [Level.thin_bot]
  filter_upwards [S.thin_fits (v.subset m), thin_support ((continuous_mul_const u).tendsto' 1 u (one_mul u) n)] with φ f s ε e
  obtain ⟨δ, d, l⟩ := φ.exists_lower_area (div_pos e T.unit_pos)
  obtain ⟨β, i, -, -, -, -, o, -⟩ := (⊥ : Level G).exists_flat_mem (Level.thin_bot ▸ (φ.inside_lower d).margin_right) univ_mem one_pos
  obtain ⟨η, i, p⟩ := (i.and eventually_mem_nhdsWithin).exists
  have f' : S.Fits T (φ.about u) := ⟨f.mem, fun g k => by rw [tsupport_about_eq] at k; simpa using s k, by simpa using f.wide⟩
  refine ⟨_, _, _, ?_, v.vanishes_K m f' (f.lower δ) (margin_about i u), by simp [h, v.act_K u m, T.K_smul, e.le], ?_⟩
  · simpa [o.self_of_nhdsSet 1 (one_mem _)] using p
  · grw [T.exc_le _ (φ.lower_le_self δ)]
    exact (le_div_iff₀' T.unit_pos).1 (by linarith)

def zero (X : Sys F) : Cell F := piece X.source X.kernel ⊥ X.rank

theorem vanishes_zero {X : Sys F} (p : 0 < X.rank) (ψ) : (zero X).Vanishes v ψ :=
  (Vanishes.piece (v.vanishes_of_le (E := X.rank⁻¹ • ψ) (Class.bot _) (Class.bot _) le_rfl)).mono <| le_def.2 fun g => by
    simp [excess_eq_zero₂.2, p.le, p.ne']

omit [IsRich F] in
theorem valid_zero {V : Polarised F} {N A} (x : V.Finite (sys N A)) (l : A ≤ N) : (zero (sys N A)).Valid V :=
  let ⟨g, n, a⟩ := Sys.exists_perm N A
  ⟨x.over.source, n ▸ a ▸ (perm g).mono l, bot_le, le_rfl, by simpa using x⟩

def Local (Γ : Cell F) (C : ℝ) (O : Set G) (𝒜 : Set (F.Sub Unit)) (δ : ℝ) : Prop :=
  ∀ ⦃k : SubField F⦄ ⦃B : Fibre k⦄ (y : B.Rat) (w : B.Arc), ∀ θ > 0,
    ENNReal.ofReal (C * θ) ≤ Γ.order y w → ∃ u ∈ O, ∀ A ∈ 𝒜, excMod θ (w.j (y.x (v.act u A))) (w.x A) ≤ δ

variable [v.Pointed] (top : v.field = ⊤)
include top

theorem exists_local_single (n : S.nhd ∈ 𝓝 u) (A : F.Sub Unit) (d : 0 < δ) :
    ∃ (Γ : Cell F) (E : _), Γ.Valid v.variety.toPolarised ∧ Γ.Vanishes v E ∧ 0 < E u ∧ Γ.Local v 1 {u} {A} δ := by
  have all ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι) : v.field X := top ▸ trivial
  obtain l | l := le_or_gt (exc ⊤ A) δ
  · obtain ⟨E, p⟩ := exists_le_on (isCompact_singleton (x := u)) 1
    refine ⟨zero 1, E, valid_zero .one bot_le, vanishes_zero v (by simp) E, one_pos.trans_le (p u rfl), fun k B y w θ p _ => ⟨u, rfl, ?_⟩⟩
    rintro A rfl
    grw [reducedExcess_le_excess, excess_mono₃ le_top le_rfl, ← l]; simp [excess_eq_rank_sub_rank_inf₂]
  have e : 0 < δ / 5 := by positivity
  obtain ⟨C, A', E, p, h, c, a⟩ := field_le_slow v n (σ := (v.act u).after (.id F) all) (fun _ => rfl) (all A) _ e
  obtain ⟨D, -, near, fin⟩ := v.tower.exists_finite (all A) e
  have i := (excess_le_dist₂ A D).trans_lt near
  have j := (excess_le_dist₂ D A).trans_lt (dist_comm A D ▸ near)
  have big := excess_triangle₄ ⊤ D A
  have one : exc ⊤ A ≤ 1 := by simp [excess_eq_rank_sub_rank_inf₂]
  refine ⟨piece ⊤ D C (2 * (δ / 5)), _, ⟨Class.top _, le_top, le_top, by linarith, fin _ (Class.top _) (by linarith)⟩, .piece h,
    by simp [p]; linarith [excess_triangle₄ A' A D], fun k B y w θ p o => ⟨u, rfl, ?_⟩⟩
  rintro A rfl
  have : excMod θ (w.j (y.x C)) (w.x D) ≤ 2 * (δ / 5) := by
    contrapose! o
    refine lt_of_le_of_lt (b := .ofReal (θ * (2 * (δ / 5)))) (iSup₂_le fun t q => ENNReal.ofReal_le_ofReal ?_)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
    obtain l | l := le_total t θ
    · nlinarith [show 0 ≤ excMod t (w.j (y.x C)) (w.x D) from excMod_nonneg _ _]
    · nlinarith [o.trans_le (excMod_mono _ _ l)]
  grw [excMod_le_add (Y := w.j (y.x C)) (Z := w.x D), this, w.j.excess_hom_eq, y.x.excess_spec_le, w.x.excess_spec_le, j, show exc (v.act u A) C ≤ _ from c]
  linarith

theorem exists_local_finset (n : S.nhd ∈ 𝓝 u) (s : Finset (F.Sub Unit)) (d : 0 < δ) :
    ∃ (Γ : Cell F) (E : _), Γ.Valid v.variety.toPolarised ∧ Γ.Vanishes v E ∧ 0 < E u ∧ Γ.Local v 1 {u} s δ := by
  induction s using Finset.cons_induction with
  | empty => obtain ⟨Γ, E, a, b, p, -⟩ := exists_local_single v top n ⊥ d; exact ⟨Γ, E, a, b, p, by simp [Local]⟩
  | cons A s _ h =>
    obtain ⟨Γ, E, a, b, p, h⟩ := h
    obtain ⟨Δ, E', a', b', q, k⟩ := exists_local_single v top n A d
    refine ⟨inf Γ Δ, E ⊓ E', ⟨a, a'⟩, (b.mono inf_le_left).inf (b'.mono inf_le_right), lt_min p q, fun _ B y w θ p o => ?_⟩
    simpa using And.intro (k y w θ p (o.trans inf_le_right)) (h y w θ p (o.trans inf_le_left))

theorem exists_local_compact (n : S.nhd ∈ 𝓝 u) {𝒜 : Set (F.Sub Unit)} (c : IsCompact 𝒜) (d : 0 < δ) :
    ∃ (Γ : Cell F) (E : _), Γ.Valid v.variety.toPolarised ∧ Γ.Vanishes v E ∧ 0 < E u ∧ Γ.Local v 1 {u} 𝒜 δ := by
  have all ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι) : v.field X := top ▸ trivial
  have e : 0 < δ / 3 := by positivity
  obtain ⟨s, -, f, l⟩ := c.finite_cover_balls e
  lift s to Finset (F.Sub Unit) using f
  obtain ⟨Γ, E, a, b, p, h⟩ := exists_local_finset v top n s e
  refine ⟨Γ, E, a, b, p, fun _ B y w θ p o => (h y w θ p o).imp fun u h => ⟨h.1, fun A m => ?_⟩⟩
  obtain ⟨D, m, (near : dist _ _ < _)⟩ := Set.mem_iUnion₂.1 (l m)
  grw [excMod_le_add (Y := w.j (y.x (v.act u D))) (Z := w.x D), h.2 D m, w.j.excess_hom_eq, y.x.excess_spec_le, w.x.excess_spec_le,
    show exc (v.act u A) (v.act u D) = _ from ((v.act u).after (.id F) all).excess_hom_eq A D, excess_le_dist₂, excess_le_dist₂, dist_comm D]
  linarith

theorem exists_local (s : S.nhd ∈ 𝓝ˢ (tsupport ψ)) {𝒜 : Set (F.Sub Unit)} (a : IsCompact 𝒜) (d : 0 < δ) :
    ∃ Γ : Cell F, Γ.Valid v.variety.toPolarised ∧ Γ.Vanishes v ψ ∧ ∃ C > 0, ∀ {k : SubField F} {B : Fibre k} (y : B.Rat) (w : B.Arc), ∀ θ > 0,
      ENNReal.ofReal (C * θ) ≤ Γ.order y w → ∃ u ∈ tsupport ψ, ∀ A ∈ 𝒜, excMod θ (w.j (y.x (v.act u A))) (w.x A) ≤ δ := by
  suffices ∃ (Γ : Cell F) (E : _), Γ.Valid v.variety.toPolarised ∧ Γ.Vanishes v E ∧ (∀ g ∈ tsupport ψ, ψ g ≤ E g) ∧
      ∃ C > 0, Γ.Local v C (tsupport ψ) 𝒜 δ by
    obtain ⟨Γ, E, a, b, l, C, p, h⟩ := this
    exact ⟨Γ, a, b.mono (le_def.2 fun g => (em _).elim (l g) fun n => (image_eq_zero_of_notMem_tsupport n).trans_le (E.nonneg g)), C, p, @h⟩
  refine ψ.hasCompactSupport.induction_on (p := fun s => ∃ (Γ : Cell F) (E : _), Γ.Valid v.variety.toPolarised ∧ Γ.Vanishes v E ∧
    (∀ g ∈ s, ψ g ≤ E g) ∧ ∃ C > 0, Γ.Local v C (tsupport ψ) 𝒜 δ) ?_ (fun _ _ l ⟨Γ, E, a, b, c, h⟩ => ⟨Γ, E, a, b, fun g m => c g (l m), h⟩) ?_ fun u m => ?_
  · refine ⟨smul 0 (zero 1), _, valid_zero .one bot_le, (vanishes_zero v (by simp) 0).smul 0, by simp, 1, one_pos, fun _ B y w θ p o => ?_⟩
    simp [order, p.not_ge] at o
  · rintro s t ⟨Γ, E, a, b, l, C, p, h⟩ ⟨Δ, E', a', b', l', D, q, k⟩
    refine ⟨add Γ Δ, _, ⟨a, a'⟩, b.add b', fun g m => m.elim (fun m => le_add_of_le_of_nonneg (l g m) (E'.nonneg g))
      fun m => le_add_of_nonneg_of_le (E.nonneg g) (l' g m), _, add_pos p q, fun _ B y w θ z o => ?_⟩
    refine (le_or_gt _ _).elim (h y w θ z) fun i => (le_or_gt _ _).elim (k y w θ z) fun j => (o.not_gt ?_).elim
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.add_lt_add i j
  · obtain ⟨Γ, E, a, b, p, h⟩ := exists_local_compact v top (mem_nhdsSet_iff_forall.1 s u m) a d
    have z := ψ.nonneg u
    obtain ⟨t, e⟩ : ∃ t : ℝ≥0, (t : ℝ) = (ψ u + 1) / E u := ⟨⟨_, by positivity⟩, rfl⟩
    have q : 0 < (t : ℝ) := by rw [e]; positivity
    refine ⟨{g | ψ g < t * E g}, nhdsWithin_le_nhds ((isOpen_lt ψ.continuous (continuous_const.mul E.continuous)).mem_nhds (by simp [e, p.ne'])),
      smul t Γ, _, a, b.smul t, fun g m => by simpa using le_of_lt m, t, q, fun _ B y w θ z o => (h y w θ z ?_).imp fun g (h : g = u ∧ _) => ⟨h.1 ▸ m, h.2⟩⟩
    rw [ENNReal.ofReal_mul q.le, ENNReal.ofReal_coe_nnreal] at o
    rw [one_mul]; exact (ENNReal.mul_le_mul_iff_right (by simpa using q.ne') ENNReal.coe_ne_top).1 o

end SteinbergRankThree.Gauss.Cell
