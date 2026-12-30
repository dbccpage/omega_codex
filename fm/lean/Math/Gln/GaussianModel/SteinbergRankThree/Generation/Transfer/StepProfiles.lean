import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Translation
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Defs

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter Function
open scoped NNReal

theorem finprod_pow_nnreal {α : Sort*} (f : α → ℝ≥0) (n : ℕ) : (∏ᶠ a, f a) ^ n = ∏ᶠ a, f a ^ n := by
  obtain rfl | h := eq_or_ne n 0
  · simp
  exact (powMonoidHom n).map_finprod_of_preimage_one (fun _ => (pow_eq_one_iff_of_nonneg zero_le h).1) f

variable [Datum] {σ : Scale} {s : ℝ} {S : Set Gt} {φ ψ : Gt → ℝ}

theorem cellWeight_indicator (h : IsSimple (S.indicator fun _ => s)) (x) (i : σ) (g z) :
    cellWeight x (S.indicator fun _ => s) i g z = cellGap x S g z ^ expo s i := by
  classical
  rw [cellGap, finprod_pow_nnreal]
  refine finprod_congr fun y => ?_
  rw [finprod_eq_if]
  by_cases n : thickness x (S.indicator fun _ => s) (place g y) = 0
  · split_ifs with m
    · obtain ⟨u, m, e⟩ := m
      simp [n, exponent_eq_zero_of_nonpos (t := s) (by simpa [m, n] using h.le_thickness e)]
    · simp [n]
  obtain ⟨u, e, k⟩ := h.exists_thickness n
  have m := Set.mem_of_indicator_ne_zero (k.trans_ne n)
  rw [ite_eq_left ⟨u, m, e⟩, ← k, Set.indicator_of_mem m]

theorem graphWeight_indicator {ι : Type} (a b : ι) (i : σ) (g z) :
    graphWeight a b (S.indicator fun _ => s) i g z = graphGap a b S g z ^ expo s i := by
  rw [graphGap, finprod_pow_nnreal]
  exact finprod_congr fun δ => by by_cases m : shift (g a) (g b) δ ∈ S <;> simp [m]

theorem cellWeight_anti (a : IsSimple φ) (b : IsSimple ψ) (l : φ ≤ ψ) (x) :
    ∀ᶠ i : σ in σ.𝒰, ∀ g z, cellWeight x ψ i g z ≤ cellWeight x φ i g z := by
  classical
  filter_upwards [(a.finite.insert 0).eventually_all.2 fun s _ => (b.finite.insert 0).eventually_all.2 fun t _ =>
    eventually_imp_distrib_left.2 (scaledExponent_mono (σ := σ) (s := s) (t := t))] with i h g z
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨F, -, d⟩ := a.exists_points (σ := σ) x (isCompact_singleton (x := g)) R
  obtain ⟨F', -, e⟩ := b.exists_points (σ := σ) x (isCompact_singleton (x := g)) R
  rw [d (F ∪ F') (by simp) i g rfl z r, e (F ∪ F') (by simp) i g rfl z r]
  refine Finset.prod_le_prod fun y _ => pow_le_pow_right_of_le_one' (gap_le_one ..) (h _ (a.thickness_mem ..) _ (b.thickness_mem ..) ?_)
  exact Real.sSup_le (Set.forall_mem_image.2 fun u m => (l u).trans (b.le_thickness m)) (thickness_nonneg b.nonneg)

theorem cellWeight_nat_smul (h : IsSimple ψ) (n : ℕ) (x) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, cellWeight x ((n : ℝ) • ψ) i g z = cellWeight x ψ i g z ^ n := by
  filter_upwards [(h.finite.insert 0).eventually_all.2 fun t _ => eventually_exponent_nat_mul (σ := σ) n t] with i e g z
  simp only [cellWeight, finprod_pow_nnreal, ← pow_mul', ← e _ (h.thickness_mem ..)]
  simp only [thickness, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (n.cast_nonneg (α := ℝ)), ← Set.image_smul, Set.image_image, Pi.smul_apply]

def Trial.step (t : Trial) (s : ℝ) (u : t.U) : Gt → ℝ := (t.cell u).indicator fun _ => s

theorem Trial.isEdge_step (t : Trial) (p : 0 ≤ s) (u) : IsEdge (t.step s u) :=
  ⟨(IsSimple.const p t.isOpen.measurableSet t.bounded).mul_right (G.toGt (t.move u))⁻¹,
    (t.sparse.translate 1 (G.toGt (t.move u))⁻¹).mono le_rfl (Set.support_indicator_subset.trans (by simp [cell]))⟩

variable {m : ℕ} {t : Fin m → Trial}

variable (t) in
def widths (s v : ℝ) : Factor m → ℝ := Option.elim' v fun a => (t (a.elim id id)).width * s

variable (σ) in
theorem Suffice.leafKills {R₀ E b} (h : Suffice t R₀ E b) : ∃ w : ℕ, ∀ z ∈ region Hs R₀, ∀ s > 0, ∀ v ≥ 0, ∀ A B,
    IsNef (metric v * cellWeight (σ := σ) (point z) A) →
      (∀ᶠ i : σ in σ.𝒰, ∀ g y, cellWeight (point z) B i g y ≤ cellWeight (point z) A i g y * (cellGap (point z) E g y ^ b) ^ expo s i) →
        LeafKills σ (point z) (widths t s (v + w * s)) A B (fun k => (t k).step s) fun k => (t k).step s := by
  classical
  obtain ⟨C, w, c, h⟩ := h
  refine ⟨w, fun z r s p v q A B nef le u₀ => ⟨c * s + 1, ?_⟩⟩
  filter_upwards [Coef.eventually_has z, nef.eventually_seq] with 𝕜 has nef R T
  set μ : σ → (Factor m → G) → (Factor m → Hs) → ℝ≥0 := piWeight fun a => metric (widths t s (v + w * s) a)
  obtain ⟨D, top⟩ := (IsWeight.pi fun _ => (isMetric_metric _).1 : IsWeight μ).le R 1
  obtain ⟨T', small⟩ := exists_lt_nsmul p (D - T)
  obtain ⟨R', h⟩ := h R T'
  refine ⟨R ⊔ R', fun g _ => ?_⟩
  obtain ⟨I, cell, graph, h⟩ := h z r 𝕜 has g
  obtain ⟨𝓡, n, e⟩ := (nef (R ⊔ R') (g none)).out
  filter_upwards [(tendsto_exponent_atTop p).eventually (h 𝓡 fun ρ m => (n ρ m).subset (region_mono le_sup_right)), e, le, top,
    scaledExponent_add q (t := w * s) (by positivity), eventually_all.2 fun k => eventually_exponent_nat_mul (t k).width s, eventually_exponent_nat_mul w s, eventually_exponent_nat_mul c s, eventually_exponent_nat_mul T' s,
    pow_exponent_le_size (s := c * s) (by positivity) (lt_add_one _), inv_pow_exponent_le_size (s := T' * s) (t := T - D) (by rw [nsmul_eq_mul] at small; linarith)]
    with i h ⟨τ, mem, e⟩ le top e₁ e₂ e₃ e₄ e₅ loss err f k
  rw [e₄] at loss; rw [e₅] at err
  have tot (y : Factor m → Hs) (r : y ∈ region _ (R ⊔ R')) :
      total (fun k => (t k).toPlot) (expo s i) (τ * (canon ^ w) ^ expo s i) y = μ i g y * cellOn none (point z) A i g y := by
    simp [total, ← e (mem_region_pi.1 r none), μ, piWeight, widths, metric, e₁, e₂, e₃, cellOn, canon₂, mul_pow, Finset.prod_mul_distrib]; ring
  obtain ⟨x₀, x₁, x₂, h₀, h₁, h₂, h⟩ := h τ mem (fun u => if u = u₀ then f else 0) fun u => by
    split_ifs
    · refine Sec_mono (region_mono le_sup_right) (fun y r => ?_) k
      grw [cellOn, le, ← mul_assoc, ← cellOn, ← tot y (region_mono le_sup_right r)]
      exact le_of_eq (by simp [total]; ring)
    · exact zero_mem _
  replace tot (y r) := tot y (region_mono le_sup_left r)
  have one (y r) := (tot y r).trans_le (mul_le_of_le_one_right' (cellWeight_le_one ..))
  refine ⟨fun b => ![x₀, x₁, x₂] b.1 b.2.1 b.2.2, fun ⟨c, k, u⟩ => ?_, fun u y r => le_trans (le_of_eq ?_) ((h u y r).trans ?_)⟩
  · match c with
    | 0 => exact Sec_mono le_rfl (fun y r => mul_le_mul' loss (tot y r).le) (h₀ k u)
    | 1 => exact Sec_mono le_rfl (fun y r => by
        grw [loss, one y r, cell, ← cellWeight_indicator ((t k).isEdge_step p.le (u k)).1, mul_assoc]; rfl) (h₁ k u)
    | 2 => exact Sec_mono le_rfl (fun y r => by grw [loss, one y r, graph, ← graphWeight_indicator, mul_assoc]; rfl) (h₂ k u)
  · simp [Fintype.sum_prod_type]; simp [Fin.sum_univ_three, entry, Finset.sum_add_distrib, ite_apply]
  · grw [err, one y r, show μ i g y ≤ _ from top y r, ← size_add]; simp

end SteinbergRankThree.CoordinateGeneration
