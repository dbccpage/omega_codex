import Gln.GaussianModel.RankTwo.Square.FarImages.ReducedExcess

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {X X' Y : L.Sub ι} {J : L.Place → ℝ}

theorem excTo_sup_pow {S} {K : L.Sub Unit} (x : On Sᶜ X) (y : On Sᶜ Y) (k : On S K) (v a) :
    excessUpToDepth (X ⊔ K.pow ι) (Y ⊔ K.pow ι) v a = (1 - rk K) * excessUpToDepth X Y v a := by
  simpa [sup_comm] using Far.excTo_layer v x y (Class.top _) (E' := K) (by simpa) le_top a

theorem excTo_add_le (l : X' ≤ X) (Y v a) : excessUpToDepth X (X' ⊔ Y) v a + excessUpToDepth X' Y v a ≤ excessUpToDepth X Y v a := by
  simpa [excTo_of_le, l] using Far.excTo_four v X (X' ⊔ Y) X' Y a

def colength (X Y : L.Sub ι) : L.Place → ℝ := locLen (sheaf X ⊔ sheaf Y)

@[simp] theorem colength_nonneg (X Y : L.Sub ι) (v) : 0 ≤ colength X Y v := locLen_nonneg ..
theorem colength_comm (X Y : L.Sub ι) : colength X Y = colength Y X := congrArg locLen (sup_comm ..)
@[fun_prop] theorem measurable_colength (X Y : L.Sub ι) : Measurable (colength X Y) := measurable_locLen _
@[fun_prop] theorem integrable_colength (X Y : L.Sub ι) : Integrable (colength X Y) := integrable_locLen _

theorem integral_colength_le (x : Bdl X) (y : Bdl Y) : ∫ v, colength X Y v ≤ ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y) := by
  rw [colength, integral_locLen, height_sheaf_sup x y]
  exact sub_le_sub_left (by simpa [x, y] using ht_sat_le_hiddenDegree (sheaf X ⊔ sheaf Y)) _

theorem ae_le_excTo (x : Bdl X) (y : Bdl Y) : ∀ᵐ v, ∀ a ≥ 0, a * exc X Y - colength X Y v ≤ excessUpToDepth X Y v a := by
  filter_upwards [ae_integrableOn_tail (sheaf X ⊔ sheaf Y)] with v i a p
  simp only [excessUpToDepth, excAt_eq_sub x y]
  rw [integral_sub (by simp) (i.mono_set Ioc_subset_Ioi_self)]
  exact sub_le_sub (by simp [p.le]) (setIntegral_mono_set i (.of_forall fun _ => sub_nonneg.2 (corank_le_tail ..)) Ioc_subset_Ioi_self.eventuallyLE)

theorem liouville (x : Bdl X) (y : Bdl Y) (i : Integrable J) (p : 0 ≤ᵐ[volume] J) :
    (∫ v, J v) * exc X Y - excMod J X Y ≤ ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y) := by
  rw [← integral_mul_const, excMod, ← integral_sub (i.mul_const _) (integrable_excessUpToDepth X Y i)]
  refine (integral_mono_ae ((i.mul_const _).sub (integrable_excessUpToDepth X Y i)) (integrable_colength X Y) ?_).trans (integral_colength_le x y)
  filter_upwards [ae_le_excTo x y, p] with v h p using sub_le_comm.1 (h _ p)

theorem liouville_chain {X : ℕ → L.Sub ι} {n : ℕ} (x : ∀ i, Bdl (X i)) (y : Bdl Y) (anti : ∀ i, X (i + 1) ≤ X i) (last : X n ≤ Y) :
    ∃ loss : L.Place → ℝ, 0 ≤ loss ∧ Integrable loss ∧ ∫ v, loss v ≤ ∑ i ∈ .range n, ht (X i) + (ht Y - ht (X 0 ⊔ Y)) ∧
      ∀ᵐ v, ∀ a ≥ 0, a * exc (X 0) Y - loss v ≤ excessUpToDepth (X 0) Y v a ∧
        a * ∑ i ∈ .range n, exc (X (i + 1)) Y - loss v ≤ ∑ i ∈ .range n, excessUpToDepth (X i) Y v (i * a) := by
  have b i := Bdl.sup (x (i + 1)) y
  have e i : exc (X i) (X (i + 1) ⊔ Y) = exc (X i) Y - exc (X (i + 1)) Y := by simp [exc, ← sup_assoc, anti]
  refine ⟨fun v => ∑ i ∈ .range n, colength (X i) (X (i + 1) ⊔ Y) v, fun v => Finset.sum_nonneg (by simp),
    integrable_finsetSum _ fun _ _ => integrable_colength .., ?_, ?_⟩
  · have := Finset.sum_range_sub (fun i => ht (X i ⊔ Y)) n
    rw [sup_eq_right.2 last] at this
    rw [integral_finsetSum _ fun _ _ => integrable_colength .., ← this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (integral_colength_le (x i) (b i)).trans ?_
    rw [← sup_assoc, sup_eq_left.2 (anti i)]; linarith [ht_nonneg (Bdl.inf (x i) (b i))]
  filter_upwards [ae_all_iff.2 fun i => ae_le_excTo (x i) (b i)] with v h a p
  simp only [e] at h
  have (k : ℕ) : a * (exc (X 0) Y - exc (X k) Y) - ∑ i ∈ .range k, colength (X i) (X (i + 1) ⊔ Y) v ≤ excessUpToDepth (X 0) Y v a - excessUpToDepth (X k) Y v a ∧
      a * (∑ i ∈ .range k, exc (X (i + 1)) Y - k * exc (X k) Y) - ∑ i ∈ .range k, colength (X i) (X (i + 1) ⊔ Y) v ≤
        ∑ i ∈ .range k, excessUpToDepth (X i) Y v (i * a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      exact ⟨by linarith [h k a p, excTo_add_le (anti k) Y v a],
        by linarith [(h k (k * a) (by positivity)).trans (excTo_mono le_rfl le_sup_right)]⟩
  simpa only [excess_eq_zero₂.2 last, excTo_of_le last, mul_zero, sub_zero] using this n

end RankTwoForms.Square
