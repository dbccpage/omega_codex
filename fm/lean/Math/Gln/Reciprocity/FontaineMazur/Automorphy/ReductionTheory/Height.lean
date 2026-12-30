import Gln.Reciprocity.FontaineMazur.Automorphy.Adeles
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section

open NumberField Matrix Filter Real
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm eA φK)
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy.Geometry

variable {K : Type} [Field K] [NumberField K] {n N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {x : ι → Adele K} {y : κ → Adele K} {z z' : Adele K}

variable (K) in
theorem one_le_fieldDegree : (1 : ℝ) ≤ dK K := mod_cast AutomorphicRepresentationsGL.dK_pos

theorem logIdeleNorm_mul₃ (h : IsUnit z) (h' : IsUnit z') : LogIdeleNorm (z * z') = LogIdeleNorm z + LogIdeleNorm z' := LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ h h'

theorem logIdelicNorm_rat {q : K} (h : q ≠ 0) : LogIdeleNorm (φK K q) = 0 := LocalHarmonicAnalysis.FlathNumberField.lgK.2.1 _ h

theorem logIdeleNorm_expIdele (t : ℝ) : LogIdeleNorm (eA t : Adele K) = dK K * t := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, log_exp]

theorem logIdelicNorm_of_mul_eq_one (h : z * z' = 1) : LogIdeleNorm z' = -LogIdeleNorm z := by
  have := logIdeleNorm_mul₃ (.of_mul_eq_one _ h) (.of_mul_eq_one_right _ h)
  rw [h, LocalHarmonicAnalysis.FlathNumberField.lgK.one] at this
  linarith

theorem degree_eq_neg_logIdeleNorm_det (g : G K n) : degree g = -LogIdeleNorm g.val.det := by
  conv_rhs => rw [← LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]
  rfl

theorem exp_logIdeleNorm (h : IsUnit z) : exp (LogIdeleNorm z) = (∏ w, ‖z.1.1 w‖) * (∏ w, ‖z.1.2 w‖ ^ 2) * ∏ᶠ v, ‖at_ v z‖ := by
  obtain ⟨y, rfl⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit h
  rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ y)]
  rfl

def IsPrimitive (x : ι → Adele K) : Prop := ∃ y, x ⬝ᵥ y = 1

namespace IsPrimitive

theorem of_isUnit (i : ι) (h : IsUnit (x i)) : IsPrimitive x := by
  classical exact ⟨Pi.single i ↑h.unit⁻¹, by simp⟩

theorem of_rat {ξ : ι → K} (h : ξ ≠ 0) : IsPrimitive fun i => φK K (ξ i) :=
  let ⟨i, hi⟩ := Function.ne_iff.1 h
  of_isUnit i ((Ne.isUnit hi).map _)

theorem of_vecMul {M : Matrix ι κ (Adele K)} (h : IsPrimitive (x ᵥ* M)) : IsPrimitive x :=
  let ⟨y, hy⟩ := h
  ⟨M *ᵥ y, by rw [dotProduct_mulVec, hy]⟩

theorem vecMul [DecidableEq ι] (h : IsPrimitive x) (g : GL ι (Adele K)) : IsPrimitive (x ᵥ* g.val) :=
  of_vecMul (M := (g⁻¹).val) (by rwa [vecMul_vecMul, Units.mul_inv, vecMul_one])

theorem smul (h : IsPrimitive x) (hz : IsUnit z) : IsPrimitive (z • x) :=
  let ⟨y, hy⟩ := h
  ⟨(hz.unit⁻¹).val • y, by rw [smul_dotProduct, dotProduct_smul, hy]; simp⟩

theorem norm_pos {F : Type} [NormedField F] (h : IsPrimitive x) (f : Adele K →+* F) : 0 < ‖fun i => f (x i)‖ := by
  obtain ⟨y, hy⟩ := h
  refine norm_pos_iff.2 fun h => one_ne_zero (α := F) ?_
  rw [← f.map_one, ← hy, f.map_dotProduct, show f ∘ x = 0 from h, zero_dotProduct]

end IsPrimitive

theorem norm_at_dotProduct_le (v : Place K) (x : ι → Adele K) {y : ι → Adele K} (h : ∀ i, ‖at_ v (y i)‖ ≤ 1) :
    ‖at_ v (x ⬝ᵥ y)‖ ≤ ‖fun i => at_ v (x i)‖ := by
  rw [dotProduct, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h i)).trans (norm_le_pi_norm (fun i => at_ v (x i)) i)

theorem IsPrimitive.finite (h : IsPrimitive x) : (Function.mulSupport fun v => ‖fun i => at_ v (x i)‖).Finite := by
  obtain ⟨y, hy⟩ := h
  have int (x : ι → Adele K) : ∀ᶠ v in cofinite, ∀ i, ‖at_ v (x i)‖ ≤ 1 := eventually_all.2 fun i => AutomorphicRepresentationsGL.ev_int (x i).2
  refine eventually_cofinite.1 (((int x).and (int y)).mono fun v h => ?_)
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 h.1) (by simpa [hy] using norm_at_dotProduct_le v x h.2)

theorem IsPrimitive.height_pos (h : IsPrimitive x) : 0 < height x :=
  mul_pos (mul_pos (Finset.prod_pos fun w _ => h.norm_pos (LocalHarmonicAnalysis.FlathNumberField.eR w))
    (Finset.prod_pos fun w _ => pow_pos (h.norm_pos (LocalHarmonicAnalysis.FlathNumberField.eC w)) 2))
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => h.norm_pos (at_ v))

theorem height_const (h : IsUnit z) : height (fun _ : Unit => z) = exp (LogIdeleNorm z) := by
  simp only [height, pi_norm_const, exp_logIdeleNorm h]

theorem height_smul (h : IsPrimitive x) (hz : IsUnit z) : height (z • x) = exp (LogIdeleNorm z) * height x := by
  have eq {F : Type} [NormedField F] (f : Adele K →+* F) : ‖fun i => f ((z • x) i)‖ = ‖f z‖ * ‖fun i => f (x i)‖ := by
    rw [← norm_smul]; congr 1; ext i; exact f.map_mul _ _
  have hR (w) : ‖fun i => ((z • x) i).1.1 w‖ = ‖z.1.1 w‖ * ‖fun i => (x i).1.1 w‖ := eq (LocalHarmonicAnalysis.FlathNumberField.eR w)
  have hC (w) : ‖fun i => ((z • x) i).1.2 w‖ = ‖z.1.2 w‖ * ‖fun i => (x i).1.2 w‖ := eq (LocalHarmonicAnalysis.FlathNumberField.eC w)
  have fin := (IsPrimitive.of_isUnit (x := fun _ : Unit => z) () hz).finite
  simp only [pi_norm_const] at fin
  simp only [height, hR, hC, eq (at_ _), mul_pow, Finset.prod_mul_distrib, finprod_mul_distrib fin h.finite, exp_logIdeleNorm hz]
  ring

theorem height_vecMul_le_of_integral {M : Matrix ι κ (Adele K)} {c : ℝ} (h : IsPrimitive (x ᵥ* M)) (hc : 0 ≤ c)
    (int : ∀ v i j, ‖at_ v (M i j)‖ ≤ 1) (arch : ∀ j, ∑ i, ‖(M i j).1‖ ≤ c) :
    height (x ᵥ* M) ≤ c ^ dK K * height x := by
  have le {F : Type} [NormedField F] (f : Adele K →+* F) (hf : ∀ z, ‖f z‖ ≤ ‖z.1‖) :
      ‖fun j => f ((x ᵥ* M) j)‖ ≤ c * ‖fun i => f (x i)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    grw [← arch j, Finset.sum_mul, Matrix.vecMul, dotProduct, map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    grw [map_mul, norm_mul, hf (M i j), norm_le_pi_norm (fun i => f (x i)) i, mul_comm]
  calc height (x ᵥ* M) ≤ (∏ w, c * ‖fun i => (x i).1.1 w‖) * (∏ w, (c * ‖fun i => (x i).1.2 w‖) ^ 2) *
        ∏ᶠ v, ‖fun i => at_ v (x i)‖ := by
        refine mul_le_mul ?_ (finprod_le_finprod₀ h.finite (fun _ => norm_nonneg _) h.of_vecMul.finite fun v =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_at_dotProduct_le v x (int v · j))
          (finprod_nonneg fun _ => norm_nonneg _) (by positivity)
        gcongr with w _ w
        · exact le (LocalHarmonicAnalysis.FlathNumberField.eR w) fun z => (norm_le_pi_norm z.1.1 w).trans (norm_fst_le z.1)
        · exact le (LocalHarmonicAnalysis.FlathNumberField.eC w) fun z => (norm_le_pi_norm z.1.2 w).trans (norm_snd_le z.1)
    _ = _ := by
        simp only [height, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, dK]
        ring

theorem height_vecMul_le {M : Matrix ι κ (Adele K)} {c : ℝ} (h : IsPrimitive (x ᵥ* M)) (hN : N ≠ 0) (hc : 0 ≤ c)
    (int : ∀ v i j, ‖at_ v (N • M i j)‖ ≤ 1) (arch : ∀ j, ∑ i, ‖(M i j).1‖ ≤ c) :
    height (x ᵥ* M) ≤ (N * c) ^ dK K * height x := by
  have ne : (N : K) ≠ 0 := mod_cast hN
  have eq : x ᵥ* (N • M) = φK K N • (x ᵥ* M) := by rw [map_natCast, Nat.cast_smul_eq_nsmul, vecMul_smul]
  have := height_vecMul_le_of_integral (x := x) (M := N • M) (c := N * c) (eq ▸ h.smul (ne.isUnit.map _))
    (by positivity) int fun j => by
      grw [← arch j, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => norm_nsmul_le (a := (M i j).1)
  rwa [eq, height_smul h (ne.isUnit.map _), logIdelicNorm_rat ne, exp_zero, one_mul] at this

theorem height_le_of_entries (hy : IsPrimitive y) (h : ∀ j, y j = 0 ∨ ∃ i, y j = x i) : height y ≤ height x := by
  classical
  have col (j) : ∃ m : ι → Adele K, y j = x ⬝ᵥ m ∧ (∀ v i, ‖at_ v (m i)‖ ≤ 1) ∧ ∑ i, ‖(m i).1‖ ≤ 1 := by
    obtain h | ⟨i, h⟩ := h j
    · exact ⟨0, by simp [h]⟩
    refine ⟨Pi.single i 1, by simp [h], fun v k => ?_, ?_⟩
    · by_cases e : k = i <;> simp [e]
    · rw [Fintype.sum_eq_single i fun k e => by simp [e]]; simp
  choose m eq int arch using col
  obtain rfl : y = x ᵥ* of fun i j => m j i := funext eq
  simpa using height_vecMul_le_of_integral hy zero_le_one (fun v i j => int j v i) arch

theorem exp_logIdeleNorm_le_height (i : ι) (h : IsUnit (x i)) : exp (LogIdeleNorm (x i)) ≤ height x :=
  height_const h ▸ height_le_of_entries (.of_isUnit () h) fun _ => .inr ⟨i, rfl⟩

theorem height_le_exp_logIdeleNorm (i : ι) (h : IsUnit (x i)) (zero : ∀ j ≠ i, x j = 0) : height x ≤ exp (LogIdeleNorm (x i)) :=
  height_const h ▸ height_le_of_entries (.of_isUnit i h) fun j =>
    (ne_or_eq j i).imp (zero j) fun e => ⟨(), congrArg x e⟩

theorem height_le {c : ℝ} (h : IsPrimitive x) (hN : N ≠ 0) (hc : 0 ≤ c) (int : ∀ v i, ‖at_ v (N • x i)‖ ≤ 1)
    (arch : ∀ i, ‖(x i).1‖ ≤ c) : height x ≤ (N * c) ^ dK K := by
  have eq : (fun _ : Unit => (1 : Adele K)) ᵥ* of (fun _ => x) = x := by funext i; simp [Matrix.vecMul]
  have := height_vecMul_le (x := fun _ : Unit => 1) (M := of fun _ => x) (eq.symm ▸ h) hN hc (fun v _ => int v) fun i => by simpa using arch i
  rwa [eq, height_const isUnit_one, LocalHarmonicAnalysis.FlathNumberField.lgK.one, exp_zero, mul_one] at this

theorem logIdelicNorm_le {c : ℝ} (h : IsUnit z) (hN : N ≠ 0) (int : ∀ v, ‖at_ v (N • z)‖ ≤ 1) (arch : ‖z.1‖ ≤ c) :
    LogIdeleNorm z ≤ dK K * log (N * c) := by
  have := height_le (x := fun _ : Unit => z) (.of_isUnit () h) hN ((norm_nonneg _).trans arch) (fun v _ => int v)
    fun _ => arch
  rw [height_const h] at this
  simpa using log_le_log (exp_pos _) this

end FontaineMazurTheory.Automorphy.Geometry
