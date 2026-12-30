import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.Generation
import Gln.GaussianModel.SteinbergForms.HalfSpace.GraphIdeals
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThickEdgeKernels
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.LeadingTerm

noncomputable section

namespace SteinbergForms.Lam.Carry
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {t u : Width} {y : Hs₂} {W : Set Gd}

theorem height_le_mul {P : Type} [Leaf P] (z : Fin 2 → P) : height z ≤ height (z 0) * height (z 1) := by simp [height_pi_le, one_le_mul]

def peakCutoffHeight (t : Width) (i : σ) (z : Hs₂) : ℝ≥0 := ∏ j, height (z j) ^ expo (t j) i

theorem one_le_peakCutoffHeight (t) (i : σ) (z) : 1 ≤ peakCutoffHeight t i z := Finset.one_le_prod fun _ _ => one_le_pow₀ (one_le_height _)

theorem height_vertex (h : y ∈ region Hs₂ 0) (j) : height (y j) = 1 := le_antisymm (mem_region_iff_height.1 (mem_region_pi.1 h j)) (one_le_height _)

theorem heightMajorant_eq_one_of_mem_region (h : y ∈ region Hs₂ 0) (t) (i : σ) : peakCutoffHeight t i y = 1 := by simp [peakCutoffHeight, height_vertex h]

theorem metric_vertex (h : y ∈ region Hs₂ 0) (t) (i : σ) (g) : metric t i g y = 1 := by simp [metric, canon_of_mem_region (mem_region_pi.1 h _)]

theorem eventually_height_pow_le_heightMajorant (t : Width) : ∀ᶠ i : σ in σ.𝒰, ∀ z, height z ^ expo t.least i ≤ peakCutoffHeight t i z :=
  (eventually_all.2 fun j => scaledExponent_mono (t.least_le j)).mono fun i l z => by
    grw [height_le_mul, mul_pow, peakCutoffHeight, Fin.prod_univ_two]
    exact mul_le_mul' (pow_le_pow_right₀ (one_le_height _) (l 0)) (pow_le_pow_right₀ (one_le_height _) (l 1))

def peakOfWidth (u : Width) (i : σ) (z : Hs₂) : Cl := ∏ j, standardVertexPeak (z j) ^ expo (u j / peakDeg m) i

theorem peakDeg_pos : (0 : ℝ) < peakDeg m := by unfold peakDeg; positivity

theorem isFn_peakOfWidth (u) (i : σ) : IsFn ⊥ (peakOfWidth u i) := .prod fun j _ => (isFn_spike.comp (isFn_apply j)).pow _

theorem isMult_spikes (u) : IsMult (peakOfWidth (σ := σ) u) := .prod fun j _ => ((isFn_spike (𝕜 := ⊥)).comp (isFn_apply j)).isMult_pow (.expo _)

theorem peakOfWidth_vertex (h : y ∈ region Hs₂ 0) (u) (i : σ) : ‖peakOfWidth u i y‖₊ = 1 := by simp [peakOfWidth, nnnorm_spike (mem_region_pi.1 h _)]

theorem spikes_le (k : ℕ) (l : ∀ j, k * t j ≤ u j / peakDeg m) : ∀ᶠ i : σ in σ.𝒰, ∀ z, ‖peakOfWidth u i z‖₊ * peakCutoffHeight t i z ^ k ≤ metric u i 1 z := by
  filter_upwards [eventually_all.2 fun j => scaledExponent_mono (l j), eventually_all.2 fun j => eventually_exponent_nat_mul k (t j),
    eventually_all.2 fun j => eventually_exponent_nat_mul (peakDeg m) (u j / peakDeg m)] with i l e f z
  simp only [e, mul_div_cancel₀ _ peakDeg_pos.ne'] at l f
  simp only [peakOfWidth, peakCutoffHeight, metric, nnnorm_prod, nnnorm_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ => ?_
  grw [← pow_mul', pow_le_pow_right₀ (one_le_height _) (l j), f, pow_mul, ← mul_pow]
  exact pow_le_pow_left' ((div_le_one (by simp)).1 ((div_mul_eq_mul_div ..).ge.trans (spike_mul_height _))) _

abbrev edge : Edge (Fin 2) := ⟨.inl 1, 0⟩

theorem edge_dist (δ j z) : edge.dist δ j z = gap (unitMat δ j • z 1 j) (z 0 j) := rfl

def slope (a : Fin 2 → ℕ) (δ : D'ˣ) (z : Fin 2 → Hs₂) : ℝ≥0 := Finset.univ.sup fun j => edge.dist δ j z ^ a j

theorem exists_vanishing (v : y ∈ region Hs₂ 0) : ∃ C : ℕ, ∃ W ∈ 𝓝 (1 : Gd), ∀ a : Fin 2 → ℕ, (∀ j, 0 < a j) → ∀ R, ∃ N > 0, ∃ f : (Fin 2 → Hs₂) → Cl,
    IsFn ⊥ f ∧ ‖f fun _ => y‖₊ = 1 ∧ ∀ z ∈ region _ R, ∃ x ≤ 1, ‖f z‖₊ ≤ ((∏ j, (canon (z 1 j) * canon (z 0 j)) ^ (C * a j)) * x) ^ N ∧
      ∀ δ ≠ 1, toTranslationGroup δ ∈ W → x ≤ slope a δ z := by
  obtain ⟨C, B, h⟩ := nef_graphs m (Fin 2)
  obtain ⟨W, w, s⟩ := (eventually_sparse (B ⊔ (ℓ ^ 4 * ℓ ^ 4 + 1))).exists_mem_of_smallSets
  replace s := s 1 1
  simp only [one_mul, mul_one] at s
  refine ⟨C, W, w, fun a p R => ?_⟩
  let S := unitMat '' {δ | δ ≠ 1 ∧ toTranslationGroup δ ∈ W}
  obtain ⟨N, q, T, fn, eq⟩ := h S (by
    rintro _ ⟨γ, x, rfl⟩ _ ⟨δ, y, rfl⟩ d z; exact (s x.2 y.2 (ne_of_apply_ne _ d) z).imp fun _ => le_sup_left.trans) a p R
  have le (δ z) : slope a δ z ≤ 1 := Finset.sup_le fun _ _ => pow_le_one' (gap_le_one ..) _
  have alone {γ δ z} (x : toTranslationGroup γ ∈ W) (y : toTranslationGroup δ ∈ W) (b : slope a γ z ≠ 1) (c : slope a δ z ≠ 1) : γ = δ := by_contra fun d => by
    obtain ⟨j, l⟩ := s x y d (z 1)
    exact (le_sup_right.trans (l.trans ((spread_triangle _ (z 0 j) _).trans (mul_le_mul' (spread_le_of_sup_gap b j)
      ((spread_comm ..).trans_le (spread_le_of_sup_gap c j)))))).not_gt (lt_add_one _)
  have top : maxNorm T (y, y) = 1 := by
    rw [eq (x := (y, y)) (mem_region_prod.2 ⟨region_mono zero_le v, region_mono zero_le v⟩), Pi.pow_apply, finprod_mem_eq_one_of_forall_eq_one]
    · simp [canon_of_mem_region (mem_region_pi.1 v _)]
    rintro _ ⟨δ, x, rfl⟩
    exact by_contra fun c => x.1 (alone (z := fun _ => y) x.2 (by simpa using mem_of_mem_nhds w) c (by simp [slope, edge_dist, Finset.univ_fin2, (p _).ne']))
  obtain ⟨f, mem, e⟩ := T.exists_mem_eq_sup (T.eq_empty_or_nonempty.resolve_left (by rintro rfl; simp [maxNorm] at top)) fun f => ‖f (y, y)‖₊
  refine ⟨N, q, fun z => f (z 1, z 0), (fn f mem).comp (f := fun z : Fin 2 → Hs₂ => (z 1, z 0)) (by fun_prop), e.symm.trans top, fun z r => ?_⟩
  have one : ∏ᶠ γ ∈ S, (Finset.univ.sup fun j => gap (γ j • z 1 j) (z 0 j) ^ a j) ≤ 1 :=
    finprod_mem_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') (Set.forall_mem_image.2 fun δ _ => le δ z)
  refine ⟨_, one, (Finset.le_sup (f := fun f : Hs₂ × Hs₂ → Cl => ‖f (z 1, z 0)‖₊) mem).trans_eq
    (eq (x := (z 1, z 0)) (mem_region_prod.2 ⟨mem_region_pi.1 r 1, mem_region_pi.1 r 0⟩)), fun δ d x => ?_⟩
  obtain c | c := eq_or_ne (slope a δ z) 1
  · exact one.trans c.ge
  rw [finprod_mem_inter_mulSupport_eq' _ S {unitMat δ}, finprod_mem_singleton]
  · rfl
  exact fun γ b => ⟨by rintro ⟨γ, k, rfl⟩; exact congrArg _ (alone (z := z) k.2 x b c), fun e => ⟨δ, ⟨d, x⟩, e.symm⟩⟩

variable (σ W y t u) in
structure Cutoff where
  g : σ → (Fin 2 → Hs₂) → Cl
  pos : t.Pos
  nonneg : 0 ≤ u
  vertex : y ∈ region Hs₂ 0
  isFn (i) : IsFn ⊥ (g i)
  nnnorm_pt (i) : ‖g i fun _ => y‖₊ = 1
  le (R) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, ‖g i z‖₊ * (peakCutoffHeight t i (z 0) * peakCutoffHeight t i (z 1)) ^ 3 ≤ metric u i 1 (z 0) * metric u i 1 (z 1)
  vanish : ∃ (a : Fin 2 → ℕ) (ε : ℝ), 0 < ε ∧ (∀ j, t j ≤ a j * (ε / 3)) ∧ ∀ δ ≠ 1, toTranslationGroup δ ∈ W → ∀ R, ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R,
    ‖g i z‖₊ ≤ metric u i 1 (z 0) * metric u i 1 (z 1) * slope a δ z ^ expo ε i

theorem exists_cutoff (v : y ∈ region Hs₂ 0) : ∃ C : ℝ, ∃ W ∈ 𝓝 (1 : Gd), ∀ (σ : Scale) {t u : Width}, t.Pos → C • t ≤ u → Nonempty (Cutoff σ t u y W) := by
  classical
  obtain ⟨C, W, w, h⟩ := exists_vanishing v
  refine ⟨4 * C + 3 * peakDeg m, W, w, fun σ t u p wide => ?_⟩
  replace wide (j) : (4 * C + 3 * peakDeg m) * t j ≤ u j := wide j
  have ε0 := p.least; have d := peakDeg_pos
  have this (j) : ∃ a : ℕ, 3 * t j ≤ a * t.least ∧ a * t.least ≤ 4 * t j := ⟨⌈3 * t j / t.least⌉₊, (div_le_iff₀ ε0).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (div_pos (by linarith [p j]) ε0).le, add_mul, div_mul_cancel₀ _ ε0.ne']; linarith [t.least_le j]⟩
  choose a lo hi using this
  generalize t.least = ε at *
  choose N q f fn one le using h a fun j => Nat.cast_pos.1 ((mul_pos_iff_of_pos_right ε0).1 (by linarith [p j, lo j]))
  let r (i : σ) := Nat.findGreatest (N · ∣ expo ε i) (σ.N i)
  let c : Width := fun j => (C * a j : ℕ) * ε
  have c0 : 0 ≤ c := fun j => mul_nonneg (Nat.cast_nonneg _) ε0.le
  have rest (j) : (3 : ℕ) * t j ≤ (u - c) j / peakDeg m := by
    rw [le_div_iff₀ d]; dsimp [c]; push_cast; linarith [wide j, mul_le_mul_of_nonneg_left (hi j) C.cast_nonneg]
  have u0 : 0 ≤ u - c := fun j => ((div_pos_iff_of_pos_right d).1 ((mul_pos (by simp) (p j)).trans_le (rest j))).le
  let g (i z) := f (r i) z ^ (expo ε i / N (r i)) * (peakOfWidth (u - c) i (z 0) * peakOfWidth (u - c) i (z 1))
  have key (R) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, ∃ x ≤ 1, (∀ δ ≠ 1, toTranslationGroup δ ∈ W → x ≤ slope a δ z) ∧
      ‖g i z‖₊ * (peakCutoffHeight t i (z 0) * peakCutoffHeight t i (z 1)) ^ 3 ≤ metric u i 1 (z 0) * metric u i 1 (z 1) * x ^ expo ε i := by
    filter_upwards [σ.tendsto_N.eventually_ge_atTop R, eventually_dvd_exponent ε (q R).ne', spikes_le 3 rest, metric_add c0 u0,
      eventually_all.2 fun j => eventually_exponent_nat_mul (C * a j) ε] with i large dvd sp add ex z k
    obtain ⟨x, o, l, b⟩ := le (r i) z (region_mono (Nat.le_findGreatest large dvd) k)
    refine ⟨x, o, b, ?_⟩
    rw [add_sub_cancel] at add
    calc _ = ‖f (r i) z‖₊ ^ (expo ε i / N (r i)) * ((‖peakOfWidth (u - c) i (z 0)‖₊ * peakCutoffHeight t i (z 0) ^ 3) * (‖peakOfWidth (u - c) i (z 1)‖₊ * peakCutoffHeight t i (z 1) ^ 3)) := by
          simp only [g, nnnorm_mul, nnnorm_pow]; ring
      _ ≤ _ := by
          grw [l, sp, sp, ← pow_mul, Nat.mul_div_cancel' (Nat.findGreatest_spec (P := (N · ∣ expo ε i)) large dvd), add, add]
          simp only [metric.eq_1 c, c, ex, Fin.prod_univ_two]; exact le_of_eq (by ring)
  refine ⟨g, p, c0.trans (sub_nonneg.1 u0), v, fun i => ((fn _).pow _).mul (((isFn_peakOfWidth _ i).comp (isFn_apply 0)).mul ((isFn_peakOfWidth _ i).comp (isFn_apply 1))),
    by simp [g, one, peakOfWidth_vertex v], fun R => (key R).mono fun i h z k => ?_, a, ε, ε0, fun j => by linarith [lo j], fun δ d w R => (key R).mono fun i h z k => ?_⟩ <;>
    obtain ⟨x, o, b, l⟩ := h z k
  · exact l.trans (mul_le_of_le_one_right' (pow_le_one' o _))
  · grw [← b δ d w, ← l]; exact le_mul_of_one_le_right' (one_le_pow₀ (one_le_mul (one_le_peakCutoffHeight ..) (one_le_peakCutoffHeight ..)))

end SteinbergForms.Lam.Carry
