import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Separated
open Polynomial Filter Topology MeasureTheory

section Minor
variable {n R S k : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field k] {r : ℕ} (e : Fin r → n × n)

def minor (A : Matrix n n R) : R := (Matrix.of fun i j : Fin r => (A ^ j.1) (e i).1 (e i).2).det

theorem map_minor (f : R →+* S) (A : Matrix n n R) : f (minor e A) = minor e (A.map f) := by
  rw [minor, f.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => congrFun₂ (Matrix.map_pow A f j) (e i).1 (e i).2)

theorem minor_smul (t : R) (A : Matrix n n R) : minor e (t • A) = (∏ j : Fin r, t ^ j.1) * minor e A := by
  rw [minor, minor, ← Matrix.det_mul_row]
  simp only [_root_.smul_pow, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]

theorem exists_poly {ι : Type} (u : n × n → ι) (a : Matrix n n R) :
    ∃ P : MvPolynomial ι R, ∀ x, P.eval x = minor e (a * Matrix.of fun i j => x (u (i, j))) := by
  refine ⟨minor e (a.map MvPolynomial.C * Matrix.of fun i j => MvPolynomial.X (u (i, j))), fun x => ?_⟩
  rw [map_minor, Matrix.map_mul]
  congr 2 <;> ext <;> simp

theorem le_natDegree {A : Matrix n n k} (h : minor e A ≠ 0) {q : k[X]} (q0 : q ≠ 0) (hq : aeval A q = 0) :
    r ≤ q.natDegree := by
  by_contra! lt
  refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => q.coeff j,
    fun z => q0 (leadingCoeff_eq_zero.1 (congrFun z ⟨_, lt⟩)), funext fun i => ?_⟩)
  rw [aeval_eq_sum_range' lt, Finset.sum_range] at hq
  simpa [Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm] using congrFun₂ hq (e i).1 (e i).2

theorem exists_minor (A : Matrix n n k) : ∃ e : Fin (_root_.minpoly k A).natDegree → n × n, minor e A ≠ 0 := by
  have li := linearIndependent_pow (K := k) A
  generalize (_root_.minpoly k A).natDegree = r at li
  let v (i : n × n) (j : Fin r) := (A ^ j.1) i.1 i.2
  have top : Submodule.span k (Set.range v) = ⊤ := by
    refine span_flip_eq_top_iff_linearIndependent.2 (Fintype.linearIndependent_iff.2 fun g hg =>
      Fintype.linearIndependent_iff.1 li g (Matrix.ext fun a b => ?_))
    simpa [Matrix.sum_apply] using congrFun hg (a, b)
  obtain ⟨κ, a, -, sp, ind⟩ := exists_linearIndependent' k v
  let f := (Pi.basisFun k (Fin r)).indexEquiv (Module.Basis.mk ind (sp.trans top).ge)
  exact ⟨a ∘ f, ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (ind.comp f f.injective))).ne_zero⟩

theorem isRoot_of_aeval {A : Matrix n n k} {q : k[X]} (h : aeval A q = 0) {z : k} (hz : A.charpoly.IsRoot z) :
    q.IsRoot z := by
  have := spectrum.subset_polynomial_aeval A q ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hz, rfl⟩
  rw [h, spectrum.mem_iff, sub_zero] at this
  exact by_contra fun ne => this ((Ne.isUnit ne).map _)

open scoped Matrix.Norms.L2Operator in
theorem aeval_unitary {A : Matrix n n ℂ} (h : A ∈ Matrix.unitaryGroup n ℂ) {q : ℂ[X]}
    (hq : ∀ z, A.charpoly.IsRoot z → q.IsRoot z) : aeval A q = 0 := by
  let _ : CStarAlgebra (Matrix n n ℂ) := {}
  have : IsStarNormal A := isStarNormal_of_mem_unitary h
  rw [← cfc_polynomial q A, ← cfc_zero ℂ A]
  exact cfc_congr fun z hz => hq z (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hz)

end Minor

def Apart (r : ℕ) (c : ℝ) (q : ℂ[X]) : Prop :=
  ∃ y : Fin r → ℂ, (∀ i, q.IsRoot (y i)) ∧ ∀ i k, i ≠ k → c < ‖y i - y k‖

theorem continuous_coeff {n : Type} [Fintype n] [DecidableEq n] :
    Continuous fun A : Matrix n n ℂ => (A.charpoly.coeff : ℕ → ℂ) :=
  continuous_pi fun i => ((MvPolynomial.continuous_eval ((Matrix.charpoly.univ ℂ n).coeff i)).comp
    (continuous_pi fun a : n × n => continuous_id.matrix_elem a.1 a.2)).congr fun _ =>
      Matrix.charpoly.univ_coeff_eval₂Hom n (RingHom.id ℂ) _ i

theorem exists_cutoff {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {q : Y → ℂ[X]} (cont : Continuous fun y => ((q y).coeff : ℕ → ℂ)) {r : ℕ}
    (h : ∀ᵐ y ∂μ, Apart r 0 (q y)) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (ℕ → ℂ) → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ ∫ y, f (q y).coeff ∂μ < ε ∧ ∃ c > 0,
      ∀ P : ℂ[X], P.Monic → P.natDegree = d → (∀ z, P.IsRoot z → ‖z‖ ≤ 1) → f P.coeff ≤ 1 / 2 → Apart r c P := by
  let Φ (z : Fin d → ℂ) : ℕ → ℂ := (∏ i, (X - C (z i))).coeff
  have cΦ : Continuous Φ := (continuous_coeff.comp (continuous_id (X := Fin d → ℂ)).matrix_diagonal).congr fun z => by
    simp [Φ, Matrix.charpoly_diagonal]
  have root (z : Fin d → ℂ) (w) : (∏ i, (X - C (z i))).IsRoot w ↔ ∃ i, w = z i := by
    simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  let O : Set (ℝ × (Fin d → ℂ)) := {x | ∃ e : Fin r → Fin d, ∀ i k, i ≠ k → x.1 < ‖x.2 (e i) - x.2 (e k)‖}
  have o : IsOpen O := isOpen_iff_eventually.2 fun x ⟨e, he⟩ =>
    (eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun ne =>
      (isOpen_lt continuous_fst (g := fun x : ℝ × (Fin d → ℂ) => ‖x.2 (e i) - x.2 (e k)‖) (by fun_prop)).eventually_mem
        (he i k ne)).mono fun _ h => ⟨e, h⟩
  have T := isCompact_closedBall (0 : Fin d → ℂ) 1
  have Z := ((T.diff (o.preimage (Continuous.prodMk_right 0))).image cΦ).isClosed
  have lim : Tendsto (fun m => ∫ y, (Z.apprSeq m (q y).coeff : ℝ) ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (NNReal.continuous_coe.comp ((Z.apprSeq m).continuous.comp cont)).aestronglyMeasurable)
      (integrable_const _) (fun m => .of_forall fun y => ?_) (h.mono fun y ⟨w, h1, h2⟩ => ?_)
    · rw [NNReal.norm_eq]
      exact HasOuterApproxClosed.apprSeq_apply_le_one Z m _
    · have := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq Z) (q y).coeff
      rw [Set.indicator_of_notMem] at this
      · exact NNReal.tendsto_coe.2 this
      rintro ⟨z, hz, e⟩
      simp only [← Polynomial.ext (congrFun e), root] at h1
      choose e he using h1
      exact hz.2 ⟨e, by simpa only [he] using h2⟩
  obtain ⟨m, hm⟩ := (lim.eventually_lt_const (u := ε) (by simpa)).exists
  have cf := NNReal.continuous_coe.comp (Z.apprSeq m).continuous
  refine ⟨_, cf, fun _ => NNReal.coe_nonneg _, hm, ?_⟩
  have := (T.inter_right (isClosed_le (cf.comp cΦ) (continuous_const (y := (1 / 2 : ℝ))))).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun c z => (c, z) ∈ O) fun z hz => o.eventually_mem <| by_contra fun n => by
      have : (Z.apprSeq m (Φ z) : ℝ) ≤ 1 / 2 := hz.2
      rw [HasOuterApproxClosed.apprSeq_apply_eq_one Z m ⟨z, ⟨hz.1, n⟩, rfl⟩] at this
      norm_num at this
  obtain ⟨c, c0, hc⟩ := this.exists_gt
  refine ⟨c, c0, fun P mo deg le hf => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z : Fin d → ℂ, P = ∏ i, (X - C (z i)) := by
    have s := IsAlgClosed.splits P
    have len : P.roots.toList.length = d := by rw [Multiset.length_toList, ← s.natDegree_eq_card_roots, deg]
    rw [← len]
    refine ⟨fun i => P.roots.toList[i.1], (s.eq_prod_roots_of_monic mo).trans ?_⟩
    rw [Fin.prod_univ_fun_getElem _ fun a => X - C a, Multiset.prod_map_toList]
  obtain ⟨e, he⟩ := hc z ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    le _ ((root _ _).2 ⟨i, rfl⟩)), hf⟩
  exact ⟨z ∘ e, fun i => (root _ _).2 ⟨_, rfl⟩, he⟩

theorem exists_radical {Q : ℤ[X]} (mo : Q.Monic) : ∃ P : ℤ[X], P.Monic ∧ (P.map (Int.castRingHom ℚ)).Separable ∧
    ∀ z : ℂ, aeval z P = 0 ↔ aeval z Q = 0 := by
  obtain ⟨R, m, sq, h1, h2⟩ := exists_squarefree_dvd_pow_of_ne_zero (mo.map (algebraMap ℤ ℚ)).ne_zero
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ mo h1
  have l0 := leadingCoeff_ne_zero.2 sq.ne_zero
  refine ⟨P, monic_of_injective (algebraMap ℤ ℚ).injective_int ?_,
    (PerfectField.separable_iff_squarefree.2 sq).of_dvd ⟨_, hP.symm⟩, fun z => ?_⟩
  · have := congrArg leadingCoeff hP
    rwa [leadingCoeff_mul, leadingCoeff_C, mul_eq_right₀ l0] at this
  have : aeval z R = 0 ↔ aeval z P = 0 := by
    rw [← hP, map_mul, aeval_map_algebraMap, aeval_C, mul_eq_zero_iff_right ((_root_.map_ne_zero _).2 l0)]
  rw [← this, ← aeval_map_algebraMap ℚ z Q]
  exact ⟨aeval_eq_zero_of_dvd_aeval_eq_zero h1, fun h => eq_zero_of_pow_eq_zero
    ((map_pow _ _ m).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero h2 h))⟩

end ShtukaTheory.Abelian.Reference.Separated
