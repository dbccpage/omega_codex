import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Volume.Scalars

noncomputable section
namespace AutomorphicGLn.Family.Volume
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal Matrix Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {b : Prop}

variable (k n) in
def Pts (b : Prop) : Subgroup (G k n) where
  carrier := {g | b → g ∈ real k n}
  one_mem' _ := one_mem _
  mul_mem' h h' hb := mul_mem (h hb) (h' hb)
  inv_mem' h hb := inv_mem (h hb)

theorem exists_row {K : Type} [Field K] {v : Fin n → K} (hv : v ≠ 0) (i : Fin n) : ∃ γ : GL (Fin n) K, ∀ j, γ i j = v j := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hv
  have : ((1 : Matrix (Fin n) (Fin n) K).updateRow l v).det = v l := by
    rw [← Matrix.cramer_transpose_apply]; simp
  refine ⟨.mkOfDetNeZero (((1 : Matrix (Fin n) (Fin n) K).updateRow l v).submatrix (Equiv.swap i l) id) ?_,
    fun j => show (1 : Matrix (Fin n) (Fin n) K).updateRow l v (Equiv.swap i l i) j = v j by simp⟩
  rw [Matrix.det_permute, this]
  exact mul_ne_zero ((Units.isUnit _).map (Int.castRingHom K)).ne_zero hl

def logNorm (t : (Adele k)ˣ) : ℝ := Real.log (ideleNorm t.1)

theorem logNorm_mul (t t' : (Adele k)ˣ) : logNorm (t * t') = logNorm t + logNorm t' := by
  simp only [logNorm, Units.val_mul, ideleNorm_mul, Real.log_mul (ideleNorm_pos t).ne' (ideleNorm_pos t').ne']

theorem logNorm_one : logNorm (1 : (Adele k)ˣ) = 0 := by simp [logNorm]

theorem logDet_iwasawa {u κ : G k n} (hu : u ∈ Uni k n) (t) (hκ : κ ∈ Kmax k n) : logDet (u * torus t * κ) = ∑ i, logNorm (t i) := by
  rw [logDet, absDet_mul, absDet_mul, absDet_of_mem_Uni hu, absDet_of_mem_maximalCompact hκ, one_mul, mul_one, absDet_torus]
  exact Real.log_prod fun i _ => (ideleNorm_pos (t i)).ne'

variable [IsImaginaryQuadratic k]

theorem logDet_global {γ : G k n} (h : γ ∈ global k n) (g) : logDet (γ * g) = logDet g := by
  rw [logDet, absDet_mul, absDet_of_mem_global h, one_mul, logDet]

theorem finNorm_le {q : ℕ} (hq : q ≠ 0) {x : Adele k} (h : IsInt ((q : Adele k) * x)) : ‖x.2‖ ≤ (q : ℝ) ^ 2 := by
  have e := finNorm_ratCast (k := k) (a := q) (by simpa)
  rw [Rat.cast_natCast, Rat.cast_natCast, map_natCast] at e
  have := h.finNorm_le
  rwa [Prod.snd_mul, finNorm_mul, e, inv_mul_le_one₀ (by positivity)] at this

variable (k n) in
theorem exists_short : ∃ C : Set (Fin n → Adele k), IsCompact C ∧ ∀ g : G k n, absDet g < 1 →
    ∃ v : Fin n → k, v ≠ 0 ∧ (fun i => principal k (v i)) ᵥ* g.1 ∈ C := by
  have := countable_field k
  obtain ⟨R, -, hR⟩ := exists_covering_radius k
  obtain ⟨C, hC, sub⟩ := exists_compact_superset (isCompact_univ_pi fun _ : Fin n => isCompact_box (k := k) R)
  have cover (x : Fin n → Adele k) : ∃ v : Fin n → k, x - (fun i => principal k (v i)) ∈ interior C := by
    choose v hv using fun i => hR 1 one_ne_zero (x i)
    exact ⟨v, sub fun i _ => by simpa using hv i⟩
  have pos : volume C ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ ⟨_, (cover 0).choose_spec⟩).ne'
  refine ⟨(fun p => p.1 - p.2) '' C ×ˢ C, (hC.prod hC).image continuous_sub, fun g hg => ?_⟩
  by_contra! no
  have hm : Measurable fun x : Fin n → Adele k => x ᵥ* g.1 := (continuous_id.matrix_vecMul continuous_const).measurable
  set S := (fun x : Fin n → Adele k => x ᵥ* g.1) ⁻¹' C with hS
  set T := fun v : Fin n → k => (· + fun i => principal k (v i)) ⁻¹' S ∩ C
  have lt : volume C < volume S := by
    rw [hS, ← Measure.map_apply hm hC.measurableSet, map_vecMul_volume, Measure.smul_apply, smul_eq_mul]
    conv_lhs => rw [← one_mul (volume C)]
    exact (ENNReal.mul_lt_mul_iff_left pos hC.measure_ne_top).2 (ENNReal.one_lt_ofReal.2 ((one_lt_inv₀ (absDet_pos g)).2 hg))
  refine lt.not_ge ?_
  calc volume S ≤ volume (⋃ v : Fin n → k, (· + -fun i => principal k (v i)) ⁻¹' T v) := measure_mono fun x hx => by
        obtain ⟨v, hv⟩ := cover x
        exact Set.mem_iUnion.2 ⟨v, by simpa using hx, by simpa only [sub_eq_add_neg] using interior_subset hv⟩
    _ ≤ ∑' v, volume (T v) := (measure_iUnion_le _).trans_eq (tsum_congr fun v => measure_preimage_add_right _ _ _)
    _ = volume (⋃ v, T v) := by
      refine (measure_iUnion (fun v w ne => Set.disjoint_left.2 fun x hv hw => ?_)
        fun v => (measurable_add_const _ (hm hC.measurableSet)).inter hC.measurableSet).symm
      refine no (v - w) (sub_ne_zero.2 ne) 
        ⟨((x + fun i => principal k (v i)) ᵥ* g.1, (x + fun i => principal k (w i)) ᵥ* g.1), ⟨hv.1, hw.1⟩, ?_⟩
      simp only [← Matrix.sub_vecMul, add_sub_add_left_eq_sub, Pi.sub_apply, map_sub]
      rfl
    _ ≤ _ := measure_mono (Set.iUnion_subset fun v => Set.inter_subset_right)

variable (k b) in
theorem exists_short_row (i : Fin n) : ∃ C : Set (Fin n → Adele k), IsCompact C ∧ ∀ g ∈ Pts k n b, absDet g < 1 →
    ∃ γ ∈ global k n ⊓ Pts k n b, (fun j => (γ * g : G k n) i j) ∈ C := by
  obtain ⟨C, hC, h⟩ := exists_short k n
  by_cases hb : b
  · refine ⟨(fun x j => (coords k (x j)).1.1) '' C ∪ (fun x j => (coords k (x j)).2.1) '' C,
      (hC.image (by fun_prop)).union (hC.image (by fun_prop)), fun g hg lt => ?_⟩
    obtain ⟨v, ne, hv⟩ := h g lt
    choose a a' e using fun i => exists_rat_coords (v i)
    let row (a : Fin n → ℚ) (j) : realAdeles k := ⟨∑ l, principal k (a l) * g l j,
      sum_mem fun l _ => mul_mem (ratCast_mem_realAdeles _) (mem_real_iff.1 (hg hb) l j)⟩
    have key (j) : coords k (((fun i => principal k (v i)) ᵥ* g.1) j) = (row a j, row a' j) := by
      rw [← (coords k).eq_symm_apply, coords_symm_apply]
      simp only [row, Matrix.vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [e l, map_add, map_mul]; ring
    have lift (a : Fin n → ℚ) (ha : a ≠ 0) : ∃ γ ∈ global k n ⊓ Pts k n b, ∀ j, (γ * g : G k n) i j = (row a j).1 := by
      obtain ⟨γ, hγ⟩ := exists_row ha i
      refine ⟨ofGlobal (γ.map (Rat.castHom k)), ⟨ofGlobal_mem _, fun _ => mem_real_iff.2 fun i j => ratCast_mem_realAdeles (γ i j)⟩, fun j => ?_⟩
      simp only [row, ← hγ]
      rfl
    by_cases ha : a = 0
    · obtain ⟨γ, hγ, eq⟩ := lift a' fun ha' => ne (funext fun i => by simp [e, ha, ha'])
      exact ⟨γ, hγ, .inr ⟨_, hv, by simp only [key, eq]⟩⟩
    · obtain ⟨γ, hγ, eq⟩ := lift a ha
      exact ⟨γ, hγ, .inl ⟨_, hv, by simp only [key, eq]⟩⟩
  · refine ⟨C, hC, fun g _ lt => ?_⟩
    obtain ⟨v, ne, hv⟩ := h g lt
    obtain ⟨γ, hγ⟩ := exists_row ne i
    simp only [← hγ] at hv
    exact ⟨ofGlobal γ, ⟨ofGlobal_mem γ, fun h => (hb h).elim⟩, hv⟩

theorem iwasawa_Pts {g : G k n} (hg : g ∈ Pts k n b) :
    ∃ u ∈ Uni k n ⊓ Pts k n b, ∃ t, torus t ∈ Pts k n b ∧ ∃ κ ∈ Kmax k n, g = u * torus t * κ := by
  by_cases hb : b
  · obtain ⟨u, hu, x, d, κ, hκ, e⟩ := iwasawa_real (hg hb)
    exact ⟨u, ⟨hu.2, fun _ => hu.1⟩, _, fun _ => torus_realUnit_mem_real x d, κ, hκ.2, e⟩
  · obtain ⟨u, hu, t, κ, hκ, e, -⟩ := iwasawa g
    exact ⟨u, ⟨hu, fun h => (hb h).elim⟩, t, fun h => (hb h).elim, κ, hκ, e⟩

variable (k n b) in
theorem exists_last_le : ∃ B : ℝ, ∀ g ∈ Pts k (n + 1) b, ∃ γ ∈ global k (n + 1) ⊓ Pts k (n + 1) b,
    ∀ u ∈ Uni k (n + 1), ∀ t, ∀ κ ∈ Kmax k (n + 1), γ * g = u * torus t * κ → (n + 1) * logNorm (t (.last n)) ≤ logDet g + B := by
  obtain ⟨C, hC, h⟩ := exists_short_row k b (Fin.last n)
  obtain ⟨q, R, hq, hR⟩ := exists_box_superset ((hC.prod (isCompact_maximalCompact₃ (k := k) (n := n + 1))).image
    (f := fun p => ∑ j, p.1 j * p.2 j (.last n))
    (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_fst).mul ((continuous_entry _ _).comp continuous_snd)))
  refine ⟨1 + (n + 1) * Real.log (R ^ 2 * q ^ 2), fun g hg => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 2 * (n + 1) * x = -1 - logDet g := ⟨(-1 - logDet g) / (2 * (n + 1)), by field_simp⟩
  obtain ⟨γ, hγ, mem⟩ := h (g * scalar k _ x) (mul_mem hg fun _ => torus_realUnit_mem_real _ _) (by
    rw [← Real.log_neg_iff (absDet_pos _), ← logDet, logDet_mul, logDet_scalar]; push_cast; linarith)
  refine ⟨γ, hγ, fun u hu t κ hκ e => ?_⟩
  have eq : γ * (g * scalar k _ x) * κ⁻¹ = u * torus (t * fun _ => realUnit k x 1) := by
    rw [← mul_assoc, e, mul_assoc _ κ, ← scalar_comm, map_mul, scalar]; group
  obtain ⟨h1, h2⟩ := hR (t (.last n) * realUnit k x 1).1 ⟨(_, κ⁻¹), ⟨mem, inv_mem hκ⟩, by
    change (γ * (g * scalar k _ x) * κ⁻¹ : G k (n + 1)) (.last n) (.last n) = _
    rw [eq, mul_torus_apply, (mem_Uni.1 hu).2, one_mul]; rfl⟩
  have le : logNorm (t (.last n) * realUnit k x 1) ≤ Real.log (R ^ 2 * q ^ 2) :=
    Real.log_le_log (ideleNorm_pos _) (mul_le_mul (by gcongr) (finNorm_le hq h1) (finNorm_nonneg _) (by positivity))
  have : logNorm (realUnit k x 1) = 2 * x := by simp [logNorm, ideleNorm_realUnit]
  rw [logNorm_mul, this] at le
  linarith [mul_le_mul_of_nonneg_left le (by positivity : (0 : ℝ) ≤ n + 1)]

end AutomorphicGLn.Family.Volume
