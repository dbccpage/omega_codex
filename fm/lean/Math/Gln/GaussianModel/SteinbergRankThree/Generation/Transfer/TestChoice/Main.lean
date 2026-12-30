import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.TestChoice.Grids

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter Topology Set
open scoped NNReal

variable [Datum]

theorem exists_suffice : ∃ K : ℝ≥0, ∀ {m} (t : Fin m → Trial) (R₀ : ℕ) {ι : Type} [Fintype ι] (P : ι → Patch fun i => (t i).toPlot) (S : ι → Set Gt),
    (∀ i, Sparse gapSpread (t i).V) → (∀ i, 7 * nefTwistDegreeCost ≤ (t i).width) → (∀ p, Sparse gapSpread (S p)) → (∀ p, IsCompact (S p)) →
    (∀ p, K * ℓ ^ R₀ ≤ ℓ ^ (P p).radius) → (∀ (g : G) (x : Hs), ∃ (p : ι) (γ : Γ), K * height (γ • x) ≤ ℓ ^ (P p).radius ∧
      (G.toGt (γ • g))⁻¹ ∈ S p ∧ ∀ k, (t ((P p).test k)).Serves (P p).apart (γ • g)) → Suffice t R₀ (⋃ p, S p) (∑ p, (P p).order) := by
  classical
  refine exists_covers.imp fun K h m t R₀ ι _ P S sp wide s cpt rad cov => ?_
  obtain ⟨w, c, h⟩ := h m _ (range P) nefTwistDegreeCost (finite_range _) wide
  refine ⟨nefTwistDegreeCost, nefTwistDegreeCost * ∑ p, (P p).order + w, c, fun R T => (h R T).imp fun R' h z r 𝕜 k g => ?_⟩
  let I : Ideals (fun i => (t i).toPlot) 𝕜 nefTwistDegreeCost := ⟨fun i u => cellGap (point z) ((t i).cell u) (g (some (.inl i))),
    fun i u => edgeGap ((t i).cell u) (g none) (g (some (.inr i))), fun _ _ => finprod_gap_le_one _ id, fun _ _ _ => finprod_gap_le_one _ _,
    fun i u => nef_cellGap (Trial.sparse_cell (sp i) u) k, fun i u => nef_edgeGap (Trial.sparse_cell (sp i) u)⟩
  refine ⟨I, fun _ _ => rfl, fun _ _ _ => rfl, fun 𝓡 nef => ?_⟩
  let a (p y) := canon y ^ nefTwistDegreeCost * cellGap (point z) (S p) (g none) y
  refine (h z 𝕜 k I (∏ p, a p ^ (P p).order) (∏ p, (canon ^ nefTwistDegreeCost) ^ (P p).order) (.prod fun p _ => (nef_cellGap (s p) k).pow _) (fun x => ?_)
    𝓡 nef).mono fun n h σ m f b => ?_
  · obtain ⟨p, γ, l, m, b⟩ := cov (g none) x
    obtain ⟨a', n, l', e⟩ := exists_mul_gap (s p) k m
    refine ⟨_, ⟨p, rfl⟩, Γ.toSL γ, l, by grw [mem_region_iff_height.1 r, rad p], fun k => ?_,
      a' ^ (P p).order * ∏ p ∈ {p}ᶜ, a p ^ (P p).order, (n.pow _).mul (.prod fun p _ => (nef_cellGap (s p) k).pow _), ?_, fun y => ?_⟩
    · simpa only [edgeGap_smul, Γ.smul_Hs, map_inv] using! b k z (g (some (.inl ((P p).test k)))) (g (some (.inr ((P p).test k))))
    · rw [Fintype.prod_eq_mul_prod_compl p]
      exact mul_le_mul' (pow_le_pow_left' l' _) (Finset.prod_le_prod fun p _ => pow_le_pow_left' (fun y =>
        mul_le_of_le_one_right' (finprod_gap_le_one _ id y)) _)
    · rw [Fintype.prod_eq_mul_prod_compl p, Pi.mul_apply, Pi.pow_apply, show a p y = _ from e y, mul_pow, mul_right_comm]; rfl
  rw [pow_add, pow_mul canon, ← Finset.prod_pow_eq_pow_sum]
  refine h σ m f fun u => ⟨(b u).1, fun y m => ((b u).2 y m).trans ?_⟩
  simp only [total, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
  gcongr _ * ?_ ^ _ * _
  rw [pow_add, ← mul_assoc, pow_mul, ← mul_pow, ← Finset.prod_pow_eq_pow_sum, mul_comm (cellGap ..)]
  gcongr with p
  exact mul_le_mul' le_rfl (cellGap_le_cellGap (isCompact_iUnion cpt) (subset_iUnion S p))

theorem exists_sparse_nhds (g : G) : ∃ S, Sparse gapSpread S ∧ IsCompact S ∧ S ⊆ range G.toGt ∧ ∀ᶠ g in 𝓝 g, (G.toGt g)⁻¹ ∈ S := by
  obtain ⟨N, n, s⟩ := (eventually_sparse gapSpread).exists_mem_of_smallSets
  obtain ⟨S, m, l, c⟩ := local_compact_nhds (inter_mem (G.isOpenEmbedding_toGt.isOpen_range.mem_nhds ⟨g⁻¹, map_inv ..⟩)
    (Continuous.tendsto' (f := fun u => 1 * u * G.toGt g) (by fun_prop) (G.toGt g)⁻¹ 1 (by simp) n))
  exact ⟨S, (s.translate 1 (G.toGt g)).mono le_rfl fun _ m => (l m).2, c, fun _ m => (l m).1, G.isOpenEmbedding_toGt.continuous.inv.tendsto g m⟩

theorem exists_radius (K : ℝ≥0) (R₀ R : ℕ) (γ : Γ) : ∃ n : ℕ, K * ℓ ^ R₀ ≤ ℓ ^ n ∧ ∀ x ∈ region Hs R, K * height (γ • x) ≤ ℓ ^ n := by
  obtain ⟨R', h⟩ := (LeafAction.isFn (P := Hs) γ).exists_mapsTo R
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (K * ℓ ^ R₀ ⊔ K * ℓ ^ R') one_lt_ell
  exact ⟨n, le_sup_left.trans l.le, fun x m => by grw [mem_region_iff_height.1 (h m)]; exact le_sup_right.trans l.le⟩

theorem exists_trials {r : ℝ} (p : 0 < r) (R₀ W) : ∃ (m : ℕ) (t : Fin m → Trial) (E : Set Gt) (b : ℕ),
    (∀ i, ((t i).test r).IsLarge (Set.range G.toGt) W) ∧ IsCompact E ∧ E ⊆ Set.range G.toGt ∧ Suffice t R₀ E b := by
  obtain ⟨K, main⟩ := exists_suffice
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨R, co⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) isOpen_interior ⟨1, mem_interior_iff_mem_nhds.2 n⟩
  choose γ h using exists_patch p W
  choose ρ rad rad' using fun g => exists_radius K R₀ R (γ g)
  choose T b B good solves serves using fun g => h g (ρ g)
  choose S sp cpt sub near using fun g => exists_sparse_nhds (γ g • g)
  obtain ⟨F, -, cover⟩ := c.elim_nhds_subcover (fun p => {g | (G.toGt (γ p • g))⁻¹ ∈ S p ∧ ∀ k, (T p k).Serves (B p) (γ p • g)}) fun g _ =>
    ((continuous_const_mul (Γ.toG (γ g))).tendsto g).eventually ((near g).and (serves g))
  obtain ⟨m, t, e, good, eq⟩ : ∃ (m : ℕ) (t : Fin m → Trial) (e : F → Fin 2 ↪ Fin m), (∀ i, (t i).Good r W) ∧ ∀ g k, t (e g k) = T g k := by
    have e := Fintype.equivFin (F × Fin 2)
    exact ⟨_, fun i => T (e.symm i).1 (e.symm i).2, fun g => (Function.Embedding.sectR g _).trans e.toEmbedding, fun _ => good .., by simp⟩
  let P (g : F) : Patch fun i => (t i).toPlot := ⟨e g, ρ g, b g, B g, by simpa only [eq] using solves g⟩
  refine ⟨m, t, ⋃ g : F, S g, ∑ g, (P g).order, fun i => (good i).large, isCompact_iUnion fun _ => cpt _, iUnion_subset fun _ => sub _, ?_⟩
  refine main t R₀ P (S ·) (fun i => (good i).sparse) (fun i => (good i).wide) (sp ·) (cpt ·) (rad ·) fun g x => ?_
  obtain ⟨δ, a, r⟩ := co g x
  obtain ⟨p, m, k⟩ := mem_iUnion₂.1 (cover (interior_subset a))
  refine ⟨⟨p, m⟩, γ p * δ, ?_⟩
  simp only [mul_smul, P, eq]
  exact ⟨rad' p _ r, k⟩

end SteinbergRankThree.CoordinateGeneration
