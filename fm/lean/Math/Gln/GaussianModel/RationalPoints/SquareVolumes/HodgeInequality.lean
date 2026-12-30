import Gln.GaussianModel.RationalPoints.SquareVolumes.CupProductNumbers

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Topology Herm Rules Sum ComplexConjugate MeasureTheory
open Point hiding push
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {P : σ → Point k L'} {Q : τ → Point k L'} {ψ : Z → ℝ} {N : Herm (σ ⊕ τ)}

variable (Λ P Q) in
def cross (ψ : Z → ℝ) (B : σ → τ → ℂ) : ℝ := (∑ j, ∑ l, B j l * ∫ z, ψ z * (Λ.move (.const z) (P j)).pairing (Q l)).re

theorem Sharps.degree_elim (h : Sharps Λ (Sum.elim P Q)) (N) : degree (Sum.elim P Q) N =
    degree P (block inl N) + degree Q (block inr N) + 2 * (∑ j, ∑ l, N (inl j) (inr l) * (P j).pairing (Q l)).re := by
  refine Complex.ofReal_injective ?_
  simp only [Complex.ofReal_add, ← Complex.add_conj, h.degree_eq, h.left.degree_eq, h.right.degree_eq]
  simp [Finset.sum_add_distrib, conj_pairing (h.right.sharp _).isBundleLine (h.left.sharp _).isBundleLine, ← GaussianInt.toComplex_star, Finset.sum_comm (γ := τ) (α := σ)]; ring

theorem integral_degrees (s : Continuous ψ) (compact : HasCompactSupport ψ) {g : σ → τ → Z → ℂ} (cont : ∀ j l, Continuous (g j l)) (B : σ → τ → ℂ) (a b : ℝ) :
    ∫ z, ψ z * (Z.exp z * a + b + 2 * (∑ j, ∑ l, B j l * g j l z).re) = comass ψ * a + mass ψ * b + 2 * (∑ j, ∑ l, B j l * ∫ z, (ψ z : ℂ) * g j l z).re := by
  have int {g : Z → ℝ} (h : Continuous g) : Integrable fun z => ψ z * g z := (s.mul h).integrable_of_hasCompactSupport compact.mul_right
  have i (a : σ × τ) (_ : a ∈ Finset.univ) : Integrable fun z => B a.1 a.2 * ((ψ z : ℂ) * g a.1 a.2 z) :=
    ((s.smul (cont a.1 a.2)).integrable_of_hasCompactSupport compact.smul_right).const_mul _
  have x : ∫ z, ψ z * (∑ j, ∑ l, B j l * g j l z).re = (∑ j, ∑ l, B j l * ∫ z, (ψ z : ℂ) * g j l z).re := by
    simp only [← integral_const_mul, ← Fintype.sum_prod_type']
    rw [← integral_finsetSum _ i]
    refine .trans ?_ (integral_re (integrable_finsetSum _ i))
    simp only [← Complex.re_ofReal_mul, Finset.mul_sum, mul_left_comm, RCLike.re_to_complex]
  simp only [mul_add _ _ (2 * _ : ℝ)]
  rw [integral_add (int (by fun_prop)) (int (by fun_prop))]
  simp only [mul_add]
  rw [integral_add (int (by fun_prop)) (int continuous_const)]
  simp only [mul_left_comm (ψ _) 2, mul_left_comm (ψ _) (Z.exp _), integral_const_mul, x, ← mul_assoc (Z.exp _), integral_mul_const, mass, comass]

variable [c.Spectral] [c.spectrum.Growth]

variable (Λ P Q) in
def defect (ψ : Z → ℝ) (B : σ → τ → ℂ) : ℝ := c.spectrum.energy ψ - 2 * cross Λ P Q ψ B + index Λ P Q B

variable (p : ∀ j, Λ.Continuous (P j)) (q : ∀ j, Λ.Continuous (Q j)) (s : Smooth ψ) (compact : HasCompactSupport ψ)
include p q s compact

theorem Sharps.exists_loss (h : Sharps Λ (Sum.elim P Q)) (m : Model k N) : ∃ w, ∀ F G : Axis c, Axes P Q F G → w ≤ F.width → w ≤ G.width →
    (F.width - mass ψ - degree P (block inl N)) * (G.width - comass ψ - degree Q (block inr N)) - defect Λ P Q ψ (fun j l => N (inl j) (inr l)) ≤
      F.width * h0 ⊥ (m.V Λ P Q F ⊓ (Λ.emb (F.K ψ)).pow m.μ) G.width := by
  let g j l z := (Λ.move (.const z) (P j)).pairing (Q l)
  have e (z j l) := Λ.pairing_move z (p j).toOver (q l)
  have cont (j l) : Continuous (g j l) := by have := (Λ.rep k).continuous; simp only [g, e, Flow.Seq.lim_const]; fun_prop
  have t (z) := (h.swap.tr z).swap
  have eq (z) : mix m.f (Λ.tr z (Point.pi P m.E₁)) (Point.pi Q m.E₂) = Point.pi (Sum.elim (fun j => Λ.move z (P j)) Q) m.E := by
    rw [m.pi_eq (t z).on_distinct_sites.joint, h.left.on_distinct_sites.joint.pi_push _ fun j => (h.left.sharp j).mem]; rfl
  obtain ⟨w, cut⟩ := exists_cutting (Λ := Λ) (Y := Point.pi P m.E₁) (Y' := Point.pi Q m.E₂) s compact m.f
    (d := fun z => Z.exp z * degree P (block inl N) + degree Q (block inr N) + 2 * (∑ j, ∑ l, N (inl j) (inr l) * g j l z).re) (by fun_prop)
    (fun z => by simp [eq, LPoint.rk_eq _ m.bundle 0, ← Vect.rank_of m.bundle, m.of_eq])
    fun z w => by simp only [eq, (t z).h0_eq m.bundle m.of_eq, (t z).degree_elim, h.left.degree_tr, g, e, Flow.Seq.lim_const, le_rfl]
  obtain ⟨w', v⟩ := h.isCorner.2 m
  refine ⟨max w w', fun F G a l l' => ?_⟩
  have cut := cut F G (a.crossed h _ _) (le_of_max_le_left l) (le_of_max_le_left l')
  rw [integral_degrees s.continuous compact cont] at cut
  have v := v F G a (le_of_max_le_right l) (le_of_max_le_right l')
  rw [m.vol_eq h a, h.corner_eq, bulk] at v
  unfold defect cross; linarith

theorem Sharps.defect_nonneg (h : Sharps Λ (Sum.elim P Q)) (B : σ → τ → GaussianInt) : 0 ≤ defect Λ P Q ψ fun j l => B j l := by
  classical
  let N : Herm (σ ⊕ τ) := ⟨Sum.elim (fun j => Sum.elim 0 (B j)) fun l => Sum.elim (fun j => star (B j l)) 0, by simp⟩
  obtain ⟨n, e⟩ := (eventually_effective N).exists
  obtain ⟨m⟩ := nonempty_model k e
  obtain ⟨w, l⟩ := h.exists_loss p q s compact m
  obtain ⟨F, G, a⟩ := exists_wides c P Q
  obtain ⟨i, x, y⟩ := ((a.tendsto.eventually_ge_atTop (max w (mass ψ + degree P (block inl (n • 1 + N))))).and
    (a.tendsto'.eventually_ge_atTop (max w (comass ψ + degree Q (block inr (n • 1 + N)))))).exists
  have := (l _ _ (a.axes i) (le_of_max_le_left x) (le_of_max_le_left y)).trans
    (m.hodge h (a.axes i) s.isOpen ((F i).bundle_kernel s) (le_of_max_le_right x) (le_of_max_le_right y))
  simpa [N] using this

theorem defect_nonneg (a : ∀ j, (P j).Sharp) (b : ∀ j, (Q j).Sharp) (B : σ → τ → ℂ) : 0 ≤ defect Λ P Q ψ B := by
  obtain ⟨P', Q', h, u, v⟩ := exists_placed₂ (Λ := Λ) (fun j => ⟨a j, (p j).mem _⟩) fun j => ⟨b j, (q j).mem _⟩
  choose g x using id u
  choose g' y using id v
  have p' (j) : Λ.Continuous (P' j) := x j ▸ (p j).copy _
  have q' (j) : Λ.Continuous (Q' j) := y j ▸ (q j).copy _
  have e : defect Λ P Q ψ B = defect Λ P' Q' ψ B := by
    simp only [defect, cross, index, Λ.pairing_move _ (p _).toOver (q _), Λ.pairing_move _ (p' _).toOver (q' _),
      Ω_congr (h.left.sharp _) (h.left.sharp _) (h.right.sharp _) (h.right.sharp _) (u _) (u _) (v _) (v _)]
    simp only [x, y, Λ.cls_copy (a _).isBundleLine, Λ.cls_copy (b _).isBundleLine, pairing_copy (a _).isBundleLine (a _).isBundleLine, pairing_copy (b _).isBundleLine (b _).isBundleLine]
  have floor (x : ℝ) : Tendsto (fun r : ℝ => r⁻¹ * ⌊r * x⌋) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_inv_atTop_zero.const_sub x) tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with r p <;> field_simp
    exacts [(Int.sub_one_lt_floor _).le, Int.floor_le _]
  let A (r : ℝ) j l : GaussianInt := ⟨⌊r * (B j l).re⌋, ⌊r * (B j l).im⌋⟩
  have t : Tendsto (fun (r : ℝ) j l => (r⁻¹ : ℝ) * (A r j l : ℂ)) atTop (𝓝 B) := tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun l => by
    simpa [A, GaussianInt.toComplex_def, mul_add, mul_assoc] using (floor (B j l).re).ofReal.add ((floor (B j l).im).ofReal.mul_const .I)
  refine e ▸ ge_of_tendsto ((Continuous.tendsto (f := defect Λ P' Q' ψ) (by unfold defect cross index; fun_prop) B).comp t) ?_
  filter_upwards [eventually_gt_atTop 0] with r pos
  refine (mul_nonneg (sq_nonneg r⁻¹) (h.defect_nonneg p' q' (s.smul pos.le) compact.mul_left (A r))).trans_eq ?_
  have i (t : ℝ) (B : σ → τ → ℂ) : index Λ P' Q' (fun j l => t * B j l) = t ^ 2 * index Λ P' Q' B := by
    simp only [index, ← Complex.re_ofReal_mul, Finset.mul_sum]; congr! 5; simp; ring
  have j (t : ℝ) (B : σ → τ → ℂ) : cross Λ P' Q' ψ (fun j l => t * B j l) = t * cross Λ P' Q' ψ B := by
    simp only [cross, ← Complex.re_ofReal_mul, Finset.mul_sum, mul_assoc]
  have l (B) : cross Λ P' Q' (r • ψ) B = r * cross Λ P' Q' ψ B := by
    simp only [cross, ← Complex.re_ofReal_mul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, integral_const_mul, mul_left_comm (B _ _)]
  simp only [Function.comp_apply, defect, i, j, l, Zeros.Spectrum.energy_smul]; field_simp

end GaussianFoundations.Points.Square
