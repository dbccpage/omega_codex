import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Colourings

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set
open scoped NNReal

variable [Datum] {σ : Scale} {y : Hs}

theorem exists_vanishing_on_graphs (m : y ∈ region Hs 0) : ∃ C : ℕ, ∃ W ∈ 𝓝 (1 : Gt), ∀ R, ∃ g : Hs × Hs → Cl,
    g ∈ Sec ⊥ (region _ R) (fun z => (canon z.1 * canon z.2) ^ C) ∧ ‖g (y, y)‖₊ = 1 ∧
      ∀ δ ≠ 1, toGt δ ∈ W → (∀ z ∈ region Hs 0, unitMat δ • z ∈ region Hs R) → ∀ z, g (z, unitMat δ • z) = 0 := by
  obtain ⟨C, B, h⟩ := nef_graphs
  obtain ⟨W, w, s⟩ := (eventually_sparse (B ⊔ (ℓ ^ 4 + 1))).exists_mem_of_smallSets
  replace s := s 1 1
  simp only [one_mul, mul_one, sup_le_iff] at s
  have far {δ ε} (a : toGt δ ∈ W) (b : toGt ε ∈ W) (n : δ ≠ ε) (z : Hs) : gap (unitMat δ • z) (unitMat ε • z) = 1 :=
    (gap_le_one _ _).eq_of_not_lt fun l => (lt_add_one _).not_ge ((s a b n z).2.trans (spread_le_of_gap l))
  refine ⟨C, W, w, fun R => ?_⟩
  obtain ⟨F, k, e⟩ := h ⊥ ((unitMat ·) '' {δ | δ ≠ 1 ∧ toGt δ ∈ W})
    (by rintro _ ⟨δ, a, rfl⟩ _ ⟨ε, b, rfl⟩ n z; exact (s a.2 b.2 (by rintro rfl; exact n rfl) z).1) R
  have o : maxNorm F (y, y) = 1 := by
    rw [e (by simpa using region_mono R.zero_le m)]; dsimp only
    rw [finprod_mem_of_eqOn_one (by rintro _ ⟨δ, a, rfl⟩; simpa using far a.2 (by simpa using mem_of_mem_nhds w) a.1 y)]
    simp [canon_of_mem_region m]
  obtain ⟨g, n, v⟩ := F.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 (by rintro rfl; simp [maxNorm] at o)) (‖· (y, y)‖₊)
  have l {z : Hs × Hs} (r : z ∈ region _ R) := (show ‖g z‖₊ ≤ maxNorm F z from Finset.le_sup (f := fun g : Hs × Hs → Cl => ‖g z‖₊) n).trans_eq (e r)
  dsimp only at l
  refine ⟨g, ⟨k g n, fun z r => (l r).trans (mul_le_of_le_one_right' ?_)⟩, v.symm.trans o, fun δ d a r => ?_⟩
  · exact finprod_mem_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') (by simp)
  obtain ⟨ρ, p, q⟩ := exists_radius y
  refine congrFun (IsFn.eq_zero_of_disc (z := y) (f := fun z => g (z, unitMat δ • z)) 
    ((k g n).comp (by fun_prop : IsFn ⊥ fun z : Hs => (z, unitMat δ • z))) p fun z c => ?_)
  replace c := disc_subset_region m q c
  refine nnnorm_eq_zero.1 (le_zero_iff.1 ((l (z := (z, unitMat δ • z)) (mem_region_prod.2 ⟨region_mono R.zero_le c, r z c⟩)).trans ?_))
  rw [finprod_mem_def, finprod_eq_single _ (unitMat δ), mulIndicator_of_mem (mem_image_of_mem _ (by exact ⟨d, a⟩))]
  · simp
  · exact fun γ n => mulIndicator_apply_eq_one.2 (by rintro ⟨ε, b, rfl⟩; exact far b.2 a (by rintro rfl; exact n rfl) z)

variable (σ) in
structure Cutoff (Y : Set G) where
  Z : Set G
  V : Set Gt
  pt : Hs
  cost : ℕ
  g : σ → (Fin 2 → Hs) → Cl
  measurable : MeasurableSet Z
  subset : Z ⊆ Y
  bounded : IsCompact (closure Z)
  apart (γ : Γ) : ∀ x ∈ Z, γ • x ∈ Z → ∀ z ∈ region Hs 1, γ • z ∈ region Hs 1 → γ = 1
  isOpen : IsOpen V
  one_mem : 1 ∈ V
  compact : IsCompact (closure V)
  sparse : Sparse graphSpread V
  covered : V ⊆ onLeaf 1 '' Z
  pt_mem : pt ∈ region Hs 0
  cutoffConstantCostPos : 0 < cost
  isFn (i) : IsFn ⊥ (g i)
  nnnorm_pt (i) : ‖g i fun _ => pt‖₊ = 1
  le (R) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, ‖g i z‖₊ * height z ^ 3 ≤ (canon (z 0) * canon (z 1)) ^ cost
  eq_zero {x x' δ} : x ∈ Z → x' ∈ Z → shift x x' δ ∈ V → δ ≠ 1 → ∀ᶠ i in σ.𝒰, ∀ z, z 1 = unitMat δ • z 0 → g i z = 0

theorem nonempty_cutoff {Y : Set G} (h : Y ∈ 𝓝 1) : Nonempty (Cutoff σ Y) := by
  obtain ⟨y, m⟩ := exists_vertex
  choose C W w g b o e using exists_vanishing_on_graphs m
  obtain ⟨N, n, k⟩ := exists_nhds_one_split4 w
  obtain ⟨U, u, u₁, far⟩ := exists_apart Hs Γ 1 (1 : G)
  have t : Tendsto G.toGt (𝓝 1) (𝓝 1) := G.isOpenEmbedding_toGt.continuous.tendsto' _ _ (map_one _)
  obtain ⟨D, c, d⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨Z, l, z, z₁⟩ := mem_nhds_iff.1 (inter_mem h (inter_mem d (inter_mem (u.mem_nhds u₁) (t (inter_mem n (inv_mem_nhds_one _ n))))))
  obtain ⟨D', c', d'⟩ := exists_compact_mem_nhds (1 : Gt)
  obtain ⟨S, s, sp⟩ := (eventually_sparse graphSpread).exists_mem_of_smallSets
  obtain ⟨V, l', v, v₁⟩ := mem_nhds_iff.1 (inter_mem n (inter_mem d' (inter_mem s
    (((isOpenEmbedding_onLeaf 1).isOpenMap Z z).mem_nhds ⟨1, z₁, by simp [onLeaf]⟩))))
  simp only [subset_inter_iff] at l l'
  refine ⟨Z, V, y, C + 18, fun i z => g (σ.N i) (z 0, z 1) * (decayingWeightFunction (z 0) * decayingWeightFunction (z 1)) ^ 9, z.measurableSet, l.1, c.closure_of_subset l.2.1,
    fun γ x a b => far γ x (l.2.2.1 a) (l.2.2.1 b), v, v₁, c'.closure_of_subset l'.2.1, sp.mono le_rfl l'.2.2.1, l'.2.2.2, m, by simp,
    fun i => .mul ((b _).1.comp (by fun_prop)) (by is_fn), by simp [o, nnnorm_spike m], fun R => ?_, fun {x x' δ} p q r d => ?_⟩
  · filter_upwards [σ.tendsto_N.eventually_ge_atTop R] with i l z r
    have s (x) : ‖decayingWeightFunction x‖₊ ^ 3 * height x ≤ (canon x ^ 2) ^ 3 := by
      rw [← div_le_one (by simp)]; simpa [div_pow, div_mul_eq_mul_div] using decayingWeightFunction_pow_mul_height x
    have h : height z ≤ height (z 0) * height (z 1) := by simp [height_pi_le, one_le_mul]
    grw [nnnorm_mul, (b _).2 _ (region_mono l (by simpa using r)), h]
    calc _ = (canon (z 0) * canon (z 1)) ^ C * ((‖decayingWeightFunction (z 0)‖₊ ^ 3 * height (z 0)) * (‖decayingWeightFunction (z 1)‖₊ ^ 3 * height (z 1))) ^ 3 := by
          rw [nnnorm_pow, nnnorm_mul]; ring
      _ ≤ _ := by grw [s, s]; apply le_of_eq; ring
  · obtain ⟨R, h⟩ := (by fun_prop : IsFn ⊥ fun z : Hs => unitMat δ • z).exists_mapsTo 0
    filter_upwards [σ.tendsto_N.eventually_ge_atTop R] with i a z c
    rw [c, e _ δ d ?_ fun _ m => region_mono a (h m), zero_mul]
    simpa [shift, mul_assoc] using k (l.2.2.2 q).1 (l'.1 r) (mem_inv.1 (l.2.2.2 p).2) (mem_of_mem_nhds n)

end SteinbergRankThree.Lam
