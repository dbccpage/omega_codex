import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Sections.TranslationMatrix
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Jets
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Basic
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.JetExchange

namespace SteinbergRankThree.Separation.Sections
open GaussianFoundations Maass Maass.Adic Coordinates Filter Matrix
open scoped Kronecker

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K] {𝒜 : Adic σ F K}

theorem op_mem_of_blocks {ι κ α β : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] {R : Chart ι} {R' : Chart κ} (d)
    (t : 𝒜.top R' = ⊤) {N : ∀ i, Matrix (ι i × κ i) (ι i × κ i) F} {a : ∀ i, Matrix (α i) (ι i) F} {b : ∀ i, Matrix (β i) (ι i) F}
    (hN : Bounded N) (ha : Bounded a) (hb : Bounded b)
    (h : ∀ (q q' : ∀ i, κ i) x, Kills a x → Kills b fun i => (N i).submatrix (·, q i) (·, q' i) *ᵥ x i) {x} (m : x ∈ 𝒜.ker R (Kills a)) :
    𝒜.op (R.tens R' d) N x ∈ 𝒜.ker R (Kills b) := by
  classical
  have e := 𝒜.ker_left R R' d ha; have e' := 𝒜.ker_left R R' d hb
  rw [t, inf_top_eq] at e e'
  rw [← e'] ; rw [← e] at m
  refine 𝒜.op_mem_ker _ hN (isCond_kills (hb.kronecker .one)) (fun x _ k C => ?_) m
  have (q : ∀ i, κ i) := Values.null_sum_seq (y := fun i q' => b i *ᵥ ((N i).submatrix (·, q i) (·, q') *ᵥ fun u => x i (u, q')))
    fun q' => h q q' _ <| by
      change Adic.Null fun i u => ∑ v, a i u v * x i (v, q' i)
      simpa [mulVec, dotProduct, Fintype.sum_prod_type, one_apply] using Null.comp k fun i u => (u, q' i)
  have := (Filter.skolem (α := κ) (F := (σ.𝒰 : Filter σ)) (P := fun i q =>
    ¬∀ u, ‖∑ q', (b i *ᵥ ((N i).submatrix (·, q) (·, q') *ᵥ fun u => x i (u, q'))) u‖ ≤ Real.exp (C * σ.N i))).not.2
      fun ⟨q, n⟩ => ((this q C).and n).exists.elim fun _ h => h.2 h.1
  filter_upwards [Ultrafilter.eventually_not.2 this] with i h ⟨u, q⟩
  refine le_of_eq_of_le (congrArg _ ?_) (not_not.1 (not_exists.1 h q) u)
  simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

variable [Datum] [NormedAlgebra ℚ_[ℓ] F] (T : JetDual 𝒜) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z) (g : Addrˣ) {w s : ℝ}

theorem takes_slide {d : D} (hd : ∀ j k, ‖matL d j k‖ ≤ 1) (hw : 0 < w) {R : Chart (Idx (stdLevel σ) w)} (full : 𝒜.top R = ⊤)
    (dis : Disjoint R.sites T.chart.sites) {M M' : Set (Mark F K)} {c : Set Addr} (o : ∀ ν ∈ M', On (↑R.sites ∪ ↑T.chart.sites)ᶜ ν.sub)
    (h : ∀ ν ∈ M', ∃ μ ∈ M, μ.shift = 0 ∧ ν.shift = 0 ∧ μ.sub ≤ ν.sub ∧ ∀ x u, u * g.1 ∈ c → 0 < ν.thick x → ν.thick x + s ≤ μ.thick (x + addr d * u)) :
    (T.jets hz g).Takes (T.act z R dis (slide z w (matL d))) c s (sol 𝒜 z R M) (sol 𝒜 z R M') := by
  obtain ⟨B, hB⟩ := exists_hasBoundedDistortion hz
  have P := isPolyMatrix_slide (σ := σ) hB hd w
  refine Jets.takes_of_le (T.isPoly_act hz g R dis P (by positivity)).sub
    (On.mono (on_sol 𝒜 R o) (Set.union_subset (by simpa [Set.subset_compl_iff_disjoint_right]) (by simp))) fun t x m j => ?_
  have bp (t) : Bounded (T.projMat g c t) := .of_le_one fun i u v => by simp only [JetDual.projMat, diagonal_apply]; split_ifs <;> simp
  let π (t i) := (1 : Matrix (Idx (stdLevel σ) w i) (Idx (stdLevel σ) w i) F) ⊗ₖ T.projMat g c t i
  have bπ (t) : Bounded (π t) := .kronecker .one (bp t)
  have eπ (t x) : 𝒜.op (R.tens _ dis) (π t) x = T.proj g c t x := by
    rw [𝒜.op_kronecker _ _ _ .one (bp t)]; exact 𝒜.op_one _ (by simp [full])
  have bT := T.bounded_mulMat hz P
  have fx : T.proj g c t x = x := by
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 j
    rw [JetDual.proj, 𝒜.op_op _ (bp t) (bp t)]
    congr; ext1 i; simp +contextual [JetDual.projMat]
  let N (i) := (T.mulMat z (slide z w (matL d) i) - π (t - s) i * T.mulMat z (slide z w (matL d) i)) * π t i
  have bS := bT.sub ((bπ (t - s)).mul bT)
  refine Lin.Sub.mem_sup.2 ⟨𝒜.op (R.tens _ dis) N x, ?_, T.proj g c (t - s) (T.act z R dis (slide z w (matL d)) x), by simp, by
    rw [← 𝒜.op_op _ bS (bπ t), eπ, fx, 𝒜.op_sub _ bT ((bπ _).mul bT), 𝒜.op_mul _ (bπ _) bT]; simp [eπ, JetDual.act]⟩
  suffices (𝒜.op (R.tens _ dis) N).image (sol 𝒜 z R M) ≤ _ from this (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)
  refine (le_sol ..).2 ⟨by simp [full], fun ν n => ?_⟩
  obtain ⟨μ, m, a, b, l, k⟩ := h ν n
  grw [sol_le_mark 𝒜 R m, l, a, b, Lin.Map.image_sup]
  refine sup_le_sup (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_)
    (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (𝒜.op_mem _ _ (by simpa using o ν n) m))
  have (i : σ) : Nonempty (T.Jet i) := ⟨⟨(0, 0), by simpa [jetsOf] using mul_pos T.pos (Nat.cast_pos.2 (σ.N_pos i))⟩⟩
  have bj (A) := bounded_jetRows (ζ := 0) (w := w) hz (isLevel_stdLevel σ).poly (s := fun i => jetsOf _ (σ.N i) A) fun _ _ h => h.1
  rw [kernel, vanishes_eq_kills] at m ⊢
  refine op_mem_of_blocks dis T.full (bS.mul (bπ t)) (bj _) (bj _) (fun q q' x v => ?_) m
  rw [← vanishes_eq_kills] at v ⊢
  let ok (i) := ((q i).1.1 = (q' i).1.1 ∧ (q i).1.2 ≤ (q' i).1.2) ∧ (addr (q' i).1.1 * g ∈ c ∧ (q' i).1.2.degree < t * σ.N i) ∧
    ¬(q i).1.2.degree < (t - s) * σ.N i
  have block (i) : (N i).submatrix (·, q i) (·, q' i) = @ite _ (ok i) (Classical.dec _)
      ((slide z w (matL d) i).map fun f => (shifted (site z (matL (q' i).1.1)) f).coeff ((q' i).1.2 - (q i).1.2)) 0 := by
    ext u v
    simp only [N, π, JetDual.projMat, ← diagonal_one, diagonal_kronecker_diagonal, submatrix_apply, mul_diagonal, Matrix.sub_apply, diagonal_mul,
      JetDual.mulMat, of_apply, ok]
    split_ifs <;> first | (simp; done) | grind
  change Vanishes _ _ _ _ fun i => poly z i ((N i).submatrix (·, q i) (·, q' i) *ᵥ x i)
  obtain y | y := σ.𝒰.em ok
  · refine (vanishes_slide hB hd v (fun i => (q' i).2.1) (n := fun i => (q' i).1.2 - (q i).1.2) (y.mono fun i ⟨a, b, e⟩ u p => ?_)).congr
      (y.mono fun i y => by rw [block, ite_eq_left y])
    have : (((q' i).1.2 - (q i).1.2).degree + (q i).1.2.degree : ℝ) = (q' i).1.2.degree := by
      norm_cast; rw [← map_add, tsub_add_cancel_of_le a.2]
    grw [map_mul, ← k u _ b.1 p]; linarith [b.2]
  · exact (Faint.vanishes (f := fun _ => 0) (by simp [faint_iff, Real.exp_nonneg]) _).congr (y.mono fun i y => by rw [block, ite_eq_right y]; simp)

end SteinbergRankThree.Separation.Sections
