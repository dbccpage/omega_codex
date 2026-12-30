import Gln.GaussianModel.Foundations.CurveSquare.Composition.UpperBound
import Gln.GaussianModel.Foundations.CurveSquare.Composition.Convolution
import Gln.GaussianModel.Foundations.CurveSquare.Jets

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory Finset GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {φ φ' ρ β : Z → ℝ} {δ ε : ℝ}

theorem exists_cover (o : IsOpenProfile φ) (b : IsProfile β) (c : Continuous β) (p : 0 < β 1) : ∃ (r : ℕ) (z : ℕ → Z), φ ≤ ∑ i ∈ range r, Z.shift (z i) β := by
  have pos (l : List Z) σ : 0 ≤ (l.map fun z => Z.shift z β σ).sum := List.sum_nonneg (List.forall_mem_map.2 fun _ _ => b.1 _)
  obtain ⟨l, h⟩ : ∃ l : List Z, ∀ σ ∈ tsupport φ, φ σ ≤ (l.map fun z => Z.shift z β σ).sum := by
    refine IsCompact.induction_on (s := tsupport φ) o.compact (by simp) (fun _ _ l => .imp fun _ h σ m => h σ (l m))
      (fun _ _ ⟨l, h⟩ ⟨l', h'⟩ => ⟨l ++ l', fun σ m => ?_⟩) fun z _ => ?_
    · rw [List.map_append, List.sum_append]
      exact m.elim (fun m => le_add_of_le_of_nonneg (h σ m) (pos ..)) fun m => le_add_of_nonneg_of_le (pos ..) (h' σ m)
    · obtain ⟨M, m⟩ := o.bdd
      obtain ⟨n, h⟩ := exists_lt_nsmul p M
      exact ⟨{σ | M < n • β (σ * z⁻¹)}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using h)),
        .replicate n z, fun σ h => (m ⟨σ, rfl⟩).trans (by simpa [shift] using h.out.le)⟩
  refine ⟨l.length, (l.getD · 1), fun σ => ?_⟩
  have : φ σ ≤ (l.map fun z => Z.shift z β σ).sum := by
    by_cases m : σ ∈ tsupport φ
    exacts [h σ m, image_eq_zero_of_notMem_tsupport m ▸ pos l σ]
  simpa [sum_range, ← Fin.sum_univ_fun_getElem] using this

theorem exists_near (w : Within ρ φ) (o : IsOpenProfile φ) : ∃ δ > 0, ∀ a b, dist a b ≤ δ → ρ a ≤ φ b := by
  obtain ⟨δ, d, k⟩ := (IsCompact.image (f := fun a => (a, a)) w.1.compact (by fun_prop)).exists_cthickening_subset_open
    (((o.lsc.comp continuous_snd).add (w.2.fst'.neg).lowerSemicontinuous).isOpen_preimage 0) (Set.image_subset_iff.2 fun a m => by simpa using w.lt a m)
  refine ⟨δ, d, fun a b l => ?_⟩
  by_cases m : a ∈ tsupport ρ
  · exact le_of_lt (by simpa using k (Metric.mem_cthickening_of_dist_le (a, b) _ _ _ ⟨a, m, rfl⟩ (by simpa [dist_comm] using l)))
  · exact image_eq_zero_of_notMem_tsupport m ▸ o.1 b

variable [C.Wide] [C.Subadditive]

theorem fin_sum {α : Type*} (s : Finset α) {R : α → Z → ℝ} (h : ∀ i, C.Fin (R i)) : C.Fin (∑ i ∈ s, R i) :=
  sum_induction _ _ (fun _ _ a b => (Square.Subadditive.out a b).1) .zero fun i _ => h i

theorem exists_chain (f : C.Fin φ) (p : 0 < δ) :
    ∃ (r : ℕ) (ψ : ℕ → Z → ℝ) (z : ℕ → Z), ψ 0 = 0 ∧ ψ r = φ ∧ (∀ i, C.Fin (ψ i)) ∧ ∀ i, Thin δ (z i) (ψ (i + 1) - ψ i) := by
  obtain ⟨β, d⟩ := (C.eventually_diagonal p).exists
  obtain ⟨r, z, l⟩ := exists_cover f.1 d.fin.profile d.continuous d.pos
  have k n := (f.lattice (fin_sum (range n) fun i => (d.fin.shift (z i)).1)).2.1
  refine ⟨r, fun n => φ ⊓ ∑ i ∈ range n, Z.shift (z i) β, z, inf_eq_right.2 f.1.1, inf_eq_left.2 l, k, fun i => ?_⟩
  have t := d.thin.shift (z i); rw [one_mul] at t
  refine t.of_le ((k _).profile.sub (k _).profile fun σ => ?_) fun σ => ?_ <;> have := t.1.1 σ <;>
    simp only [sum_range_succ, Pi.sub_apply, Pi.inf_apply, Pi.add_apply] <;> grind

theorem exists_setting (f : C.Fin φ) (f' : C.Fin φ') (p : 0 < ε) : ∃ s : Setting C, s.φ = φ ∧ s.ψ s.r = φ' ∧
    ∑ i ∈ range s.r, (mass (s.ψ (i + 1)) - mass (s.ψ i)) • s.R i ≤ conv (Z.adj φ) φ' ∧ ∀ i, comass φ - ε ≤ mass (s.R i) := by
  obtain ⟨ρ₀, w₀, m, -⟩ := f.1.adj.exists_within p
  obtain ⟨ρ, e, w₁, w⟩ := C.exists_elementary w₀ f.1.adj
  obtain ⟨δ, p, lead⟩ := Factor.leading C (χ := Z.adj ρ) (by simpa using w.adj) f.1
  obtain ⟨δ', p', near⟩ := exists_near w f.1.adj
  obtain ⟨r, ψ, z, e₀, e₁, k, t⟩ := exists_chain f' (lt_min p p')
  refine ⟨⟨φ, r, ψ, fun i => Z.shift (z i) ρ, e₀, monotone_nat_of_le_succ fun i => sub_nonneg.1 (t i).1.1, f, k, fun i => (e.fin.shift _).1, fun i d => ?_⟩,
    rfl, e₁, fun σ => ?_, fun i => by simpa using m.le.trans (mass_mono w₀.1 w.1 (w₁.le w.isOpen))⟩
  · simpa using lead d ((t i).mono inf_le_left) (k i).profile .zero
  · have j i := integrable_conv f.1.adj (t i).1 σ
    rw [show φ' = ∑ i ∈ range r, (ψ (i + 1) - ψ i) by rw [sum_range_sub, e₀, e₁, sub_zero]]
    simp only [conv, Finset.sum_apply, mul_sum, ← mass_sub (k _).profile (k _).profile]
    rw [integral_finsetSum _ fun i _ => j i]
    refine sum_le_sum fun i _ => (integral_mul_const ..).ge.trans (integral_mono ((t i).1.2.mul_const _) (j i) fun y => ?_)
    obtain n | n := eq_or_ne ((ψ (i + 1) - ψ i) y) 0
    · simp only [n]; simp
    · exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right (near _ _ (by
        rw [dist_mul_left, dist_inv_inv, dist_comm]; exact ((t i).near n).trans inf_le_right)) ((t i).1.1 y))

end GaussianFoundations.Rules.Compose
