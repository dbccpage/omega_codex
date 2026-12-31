import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.BoxEquations
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.RationalVariation
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Cutoff

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell Thick
open SteinbergRankThree.Equations (IsStone exists_copy excess_top_sum_eq_mul excess_top_perm)

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {ψ β Ψ : Cell G} {ε δ : ℝ} {t : Width}

theorem Cell.exists_away (Ψ : Cell G) {K : Set G} (c : IsClosed K) (e : 0 < ε) :
    ∃ β ≤ Ψ, β.supp ⊆ interior Ψ.supp \ K ∧ G.jets.real (Ψ \ Prod.fst ⁻¹' K) ≤ β.area + ε := by
  have o := Ψ.isOpen.sdiff (c.preimage continuous_fst)
  obtain ⟨C, s, k, l⟩ := o.measurableSet.exists_isCompact_lt_add (μ := G.jets) (measure_ne_top_of_subset Set.sdiff_subset Ψ.finite) (ENNReal.ofReal_pos.2 e).ne'
  obtain ⟨f, one, t, -⟩ := exists_bump (k.image continuous_fst) (isOpenMap_fst _ o) (Set.image_mono s)
  refine ⟨Ψ ⊓ Ψ.peak • cube f, inf_le_left, ?_, ?_⟩
  · grw [inf_le_right, supp_scale_subset, supp_cube_subset, t]
    exact Set.subset_inter (interior_maximal (Set.image_subset_iff.2 fun _ h => mem_supp h.1) (isOpenMap_fst _ o)) (Set.image_subset_iff.2 fun _ h => h.2)
  · rw [← ENNReal.toReal_ofReal e.le]
    exact ENNReal.toReal_le_add (l.le.trans (add_le_add (measure_mono fun x h => ⟨(s h).1, (mem_scale_cube ((Cell.pos (s h).1).mono (le_peak (s h).1))).2
      ⟨Cell.pos (s h).1, by simpa [one _ ⟨x, h, rfl⟩] using lt_peak (s h).1⟩⟩) le_rfl)) (Cell.finite _) (by simp)

namespace Functions

variable (𝓕) in
def weights : Set (G → ℝ) := {f | ∃ q : Eqn Fn, ∀ u, exc q.Y (𝓕.translate u q.A) = f u * exc ⊤ q.A}

theorem isStone : IsStone 𝓕.weights := by
  have k {f g} : f ∈ 𝓕.weights → g ∈ 𝓕.weights → (fun x => f x * g x) ∈ 𝓕.weights ∧ (fun x => 1 - (1 - f x) * (1 - g x)) ∈ 𝓕.weights := by
    rintro ⟨⟨Y, A, p⟩, e⟩ ⟨⟨Y', A', p'⟩, e'⟩
    obtain ⟨Z, z, oY, oA⟩ := Sys.exists_sites Y A
    obtain ⟨π, oY', oA'⟩ := exists_copy Y' A' z
    replace e' u : exc (perm π Y') (𝓕.translate u (perm π A')) = g u * exc ⊤ (perm π A') := by simpa [excess_top_perm] using e' u
    rw [← excess_top_perm π] at p'
    generalize perm π Y' = Y', perm π A' = A' at *
    have r := excess_top_sum_eq_mul oA oA'
    refine ⟨⟨⟨Y ⊓ Y', A ⊔ A', r ▸ mul_pos p p'⟩, fun u => ?_⟩, ⟨Y ⊔ Y', A ⊔ A', r ▸ mul_pos p p'⟩, fun u => ?_⟩ <;> dsimp only at e ⊢
    · rw [Hom.map_sup, excess_inf_sup_of_on_compl₂ oY (SitedFieldEmbedding.on _ oA) oY' (SitedFieldEmbedding.on _ oA'), e, e', r]; ring
    · have s := excess_top_sum_eq_mul (Class.sup _ oY ((𝓕.translate u).on oA)) (Class.sup _ oY' ((𝓕.translate u).on oA'))
      rw [sup_sup_sup_comm, ← Hom.map_sup] at s
      simp only [Jets.excess_sup_eq_sub₄ ⊤, top_sup_eq] at s
      rw [excess_top_embedding, excess_top_embedding, excess_top_embedding, e, e', r] at s
      rw [r]; linarith
  refine ⟨fun {f} ⟨q, e⟩ => ?_, fun {f} ⟨q, e⟩ u => ⟨nonneg_of_mul_nonneg_left (e u ▸ exc_nonneg ..) q.pos, ?_⟩, ⟨⟨⊥, ⊥, by simp⟩, by simp⟩,
    ⟨⟨⊤, ⊥, by simp⟩, by simp⟩, fun a b => (k a b).1, fun a b => (k a b).2⟩
  · have := 𝓕.translate.continuous q.A
    exact (by fun_prop : Continuous fun u => exc q.Y (𝓕.translate u q.A) / exc ⊤ q.A).congr fun u => by rw [e, mul_div_cancel_right₀ _ q.pos.ne']
  · rw [← mul_le_iff_le_one_left q.pos, ← e, ← excess_top_embedding (𝓕.translate u)]; exact excess_mono₃ le_top le_rfl

namespace Family

variable [IsRich E] {R : 𝓕.Family} (m : R.Matched)
include m

theorem exists_cutoff {k} (c : R.Cells ψ) (i : ((R.τ k).app ψ).supp ⊆ interior (R.ρ k).S.nhd) (i' : β.supp ⊆ interior (R.ρ k).S.nhd)
    (d : Disjoint ((R.τ k).app ψ).supp β.supp) (e : 0 < ε) :
    ∃ q, (∀ j, (R.ρ j).size q ((R.τ j).app ψ) ≤ ε * ((R.τ j).app ψ).area) ∧ (1 - ε) * β.area ≤ (R.ρ k).size q β := by
  obtain ⟨σ, m⟩ := m
  obtain ⟨f, ⟨q, w⟩, lo, hi⟩ := (isStone (𝓕 := 𝓕)).parts (ψ.isCompact_supp.image (map_continuous σ))
    ((R.ρ k).aut.toHomeomorph.isCompact_preimage.2 β.isCompact_supp) (fun u ⟨x, a, b⟩ u' h' => by
      have h : (R.ρ k).aut u ∈ ((R.τ k).app ψ).supp := (Scaling.supp_app ..).ge ⟨x, a, by rw [← b, m]⟩
      obtain ⟨B, p⟩ := (R.ρ k).exists_act_ne (u' := (R.ρ k).aut u') (i h) (i' h') (d.ne_of_mem h h')
      rw [← Realisation.emb_translate, ← Realisation.emb_translate, (R.emb k).excess_hom_eq] at p
      have q : 0 < exc ⊤ B := p.trans_le ((excess_mono₃ le_top le_rfl).trans (excess_top_embedding ..).le)
      exact ⟨fun x => exc (𝓕.translate u B) (𝓕.translate x B) / exc ⊤ B, ⟨⟨_, B, q⟩, fun _ => (div_mul_cancel₀ _ q.ne').symm⟩, by simp, div_pos p q⟩) _ (half_pos e)
  have p := mul_pos (half_pos e) q.pos
  choose θ z still using fun j => (R.ρ j).still q.A _ p
  obtain ⟨s, s0, large⟩ := (Width.eventually_pos.and (eventually_all.2 fun j => eventually_ge_atTop ((θ j)⁻¹ • ((R.τ j).app ψ).peak))).exists
  replace w j u : exc (R.emb j (𝓕.act (𝓕.flow s) q.Y)) ((R.v j).act ((R.ρ j).aut u) (R.emb j (𝓕.act (𝓕.flow s) q.A))) = f u * exc ⊤ q.A := by
    rw [← Realisation.emb_translate, ← w, ← (𝓕.act (𝓕.flow s)).excess_hom_eq q.Y, 𝓕.act_translate]; simp
  refine ⟨q.map (𝓕.act (𝓕.flow s)), fun j => ?_, ?_⟩
  · obtain ⟨V, n, still⟩ := still j (𝓕.flow s)
    refine ((R.ρ j).size_le_iff _ (c j)).2 <| ((R.v j).acts_le_of_still (c j) ((R.ρ j).mem _) ((R.ρ j).mem _) n (fun α u h => still α u
      (by rw [𝓕.scale_flow s0]; exact h.trans ((inv_smul_le_iff_of_pos (z j)).1 (large j)))) ?_ (add_pos p p).le).trans_eq (by simp; ring)
    rw [Scaling.supp_app]
    rintro _ ⟨u, x, rfl⟩
    exact m j u ▸ (w j _).trans_le (mul_le_mul_of_nonneg_right (lo _ ⟨u, x, rfl⟩) q.pos.le)
  obtain rfl | z := eq_or_ne β 0
  · simp
  have h := (R.v k).le_acts ⟨i'.trans interior_subset, z⟩ ((R.ρ k).mem _) ((R.ρ k).aut.surjective.forall.2 fun u x =>
    (mul_le_mul_of_nonneg_right (hi u x) q.pos.le).trans (w k u).ge)
  rw [Realisation.size, Eqn.map_A, Eqn.map_Y, excess_top_embedding, le_div_iff₀ q.pos]
  linarith [mul_le_mul_of_nonneg_left h β.area_nonneg, mul_nonneg p.le β.area_nonneg]

variable (h : R.Jumps t) (pt : t.Pos)
include h pt

theorem eventually_cuts {k} (iso : (R.v k).Isotropic) (small : Ψ.supp ⊆ (R.ρ k).S.nhd) (d : 0 < δ) : ∀ᶠ ψ in G.plateau t,
    ∃ q, (∀ j, (R.ρ j).size q ((R.τ j).app ψ) ≤ δ * ((R.τ j).app ψ).area) ∧ Ψ.area ≤ (R.ρ k).size q Ψ + (1 + δ) * ((R.τ k).app ψ).area := by
  have pos := (R.τ k).scale_pos.mul pt
  have v := G.vol_pos pos
  obtain ⟨T, peak, large⟩ := ((eventually_ge_atTop Ψ.peak).and (eventually_ge_atTop ((R.τ k).scale * t + 1))).exists
  replace large i : ((R.τ k).scale * t) i < T i := (lt_add_one _).trans_le (large i)
  have pT := pos.mono (large · |>.le)
  have vT := G.vol_pos pT
  refine mem_iff_ultrafilter.2 fun 𝒲 sub => ?_
  obtain ⟨𝒱, flat, same⟩ := Ultrafilter.exists_map_eq (𝒲 := 𝒲.map (R.τ k).app) ((R.τ k).tendsto_app_plateau.mono_left sub)
  obtain ⟨q, holds, cuts⟩ := h.exists_ideal pt iso flat large (ε := min (δ / 2) (δ / 4 * G.vol ((R.τ k).scale * t))) (by positivity)
  filter_upwards [sub (eventually_all.2 fun j => (R.τ j).tendsto_app_plateau.eventually (holds j)), sub (R.plateau_cells pt),
    ((R.τ k).tendsto_app_plateau.mono_left sub).eventually (plateau_support (interior_mem_nhds.2 (R.ρ k).S.nhd_mem)),
    mem_map.1 <| same.ge (image_mem_map (cuts.and (flat <| plateau_slopes (ε := δ / 4 * G.vol ((R.τ k).scale * t) / G.vol T) (by positivity))))]
    with ψ holds cells int ⟨f, ⟨cuts, slope, _⟩, eq⟩
  have area := area_scale pos (cube f)
  have supp := (supp_scale_subset ((R.τ k).scale * t) _).trans (supp_cube_subset f)
  beta_reduce at eq
  rw [eq] at area supp
  have z := mul_pos (div_pos d four_pos) (cells k).pos
  obtain ⟨β, le, away, big⟩ := Ψ.exists_away (isClosed_tsupport f) z
  obtain ⟨ε, e, e₁, e₂⟩ := ((eventually_le_nhds (half_pos d)).and (((continuous_mul_const β.area).tendsto' 0 0 (zero_mul _)).eventually_le_const z)).exists_gt
  obtain ⟨q', holds', cuts'⟩ := exists_cutoff m cells int (fun _ x => interior_mono small (away x).1) (Set.disjoint_left.2 fun _ x y => (away y).2 (supp x)) e
  obtain ⟨r, sum⟩ := q.exists_sum 𝓕 q'
  refine ⟨r, fun j => ?_, ?_⟩
  · have := (cells j).pos
    grw [sum.le _ (cells j).1, holds j, holds' j, e₁, min_le_left]; linarith
  have s₁ := (supp_subset (inf_le_left (b := T • cube f))).trans small
  have s₂ := (supp_subset le).trans small
  have h₁ : Ψ.area ≤ (Ψ ⊓ T • cube f).area + G.jets.real (Ψ \ Prod.fst ⁻¹' tsupport f) + volume.real (tsupport f \ {u | f u = 1}) * G.vol T := by
    have k := measureReal_prod_prod (μ := volume) (ν := G.orders) (tsupport f \ {u | f u = 1}) {a | a.Pos ∧ ∀ i, a i < T i}
    rw [measureReal_def G.orders, G.orders_box pT.le, ENNReal.toReal_ofReal vT.le] at k
    grw [← k, Cell.area, Cell.area, ← DimGroup.jets, ← measureReal_union_le, ← measureReal_union_le]
    refine measureReal_mono (fun ⟨u, a⟩ x => ?_) (measure_union_ne_top (measure_union_ne_top (Cell.finite _) (measure_ne_top_of_subset Set.sdiff_subset Ψ.finite)) ?_)
    · have l i := (lt_peak x i).trans_le (peak i)
      by_cases one : f u = 1
      · exact .inl (.inl ⟨x, (mem_scale_cube pT).2 ⟨Cell.pos x, by simpa only [one, mul_one]⟩⟩)
      exact (em' (u ∈ tsupport f)).imp (fun n => .inr ⟨x, n⟩) fun y => ⟨⟨y, one⟩, Cell.pos x, l⟩
    · rw [DimGroup.jets, Measure.prod_prod, G.orders_box pT.le]
      exact ENNReal.mul_ne_top (measure_ne_top_of_subset Set.sdiff_subset f.hasCompactSupport.measure_ne_top) (by simp)
  have h₂ := ((R.ρ k).size_mono r small (sup_le (inf_le_left (b := T • cube f)) le)).1
  have h₃ := ((R.ρ k).size_mono q (by rw [supp_scale pT, ← supp_scale pos, eq]; exact (cells k).1) (inf_le_right (a := Ψ) (b := T • cube f))).2
  rw [(R.ρ k).size_sup r s₁ s₂ (disjoint_def.2 fun _ _ x y => (away (mem_supp y)).2 (supp_cube_subset f (supp_scale_subset T _ (mem_supp x.2))))] at h₂
  rw [div_mul_eq_mul_div, le_div_iff₀ vT] at slope
  rw [area] at big e₂ ⊢
  linarith [(sum.left _).le s₁, (sum.right _).le s₂, area_scale pT (cube f),
    mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (δ / 4 * G.vol ((R.τ k).scale * t))) (cube f).area_nonneg]

theorem hasEquations (iso : ∀ k, (R.v k).Isotropic) : R.HasEquations t := fun Ψ small δ d => by
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt d (Fintype.card R.I)
  filter_upwards [eventually_all.2 fun k => eventually_cuts m h pt (iso k) (small k) e, R.plateau_cells pt] with ψ k cells
  choose q holds cuts using k
  obtain ⟨r, sum⟩ := Eqn.exists_finsetSum 𝓕 .univ q
  refine ⟨r.Y, r.A, fun k => ?_⟩
  have a := (cells k).pos
  refine ⟨?_, ?_, ?_⟩ <;> rw [excess_top_embedding]
  · exact r.pos
  · grw [← (R.ρ k).size_le_iff r (cells k), (sum _ _ (cells k).1).1, Finset.sum_le_card_nsmul _ _ _ fun j _ => holds j k, ← l]
    simp [mul_assoc]
  · have l : ε ≤ δ := (le_mul_of_one_le_left e.le (mod_cast Fintype.card_pos)).trans l.le
    have h : ((R.τ k).app Ψ).area - (1 + δ) * ((R.τ k).app ψ).area ≤ (R.ρ k).size r ((R.τ k).app Ψ) := by
      linarith [cuts k, mul_le_mul_of_nonneg_right l a.le, (sum _ _ (small k)).2 k (Finset.mem_univ _)]
    linarith [(le_div_iff₀ r.pos).1 h]

end Family

end Functions

end SteinbergForms
