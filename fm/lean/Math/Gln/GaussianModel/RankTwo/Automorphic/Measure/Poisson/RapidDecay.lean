import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.MajorantEnvelope
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FourierSeries

noncomputable section
namespace Automorphic.Tate
open NumberField GaussianFoundations.Ideles Module Filter Topology Matrix
open MeasureTheory hiding integral
open scoped Classical
variable {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ] {N M : ℕ} {K : Set (Adele F)} {Φ Ψ : (ι → Adele F) → ℂ}

theorem integral_of_dvd {z : Adele F} (h : N * z ∈ integral F) (d : N ∣ M) : M * z ∈ integral F := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, mul_right_comm]; exact mul_mem h (natCast_mem ..)

theorem exists_denominator_compact (c : IsCompact K) : ∃ N : ℕ, N ≠ 0 ∧ ∀ z ∈ K, N * z ∈ integral F := by
  obtain ⟨N, h⟩ := c.elim_directed_cover (fun N : ℕ+ => {z : Adele F | (N : ℕ) * z ∈ integral F}) (fun _ => isOpen_nat_mul)
    (fun z _ => have ⟨N, n, m⟩ := exists_nat_mul_integral z; Set.mem_iUnion.2 ⟨⟨N, n.bot_lt⟩, m⟩)
    fun a b => ⟨a * b, fun _ h => integral_of_dvd h (dvd_mul_right a.1 b.1), fun _ h => integral_of_dvd h (dvd_mul_left b.1 a.1)⟩
  exact ⟨N, N.ne_zero, h⟩

namespace Rapid

theorem uniform (r : Rapid Φ) (κ : Type) [Fintype κ] (c : IsCompact K) : ∃ N ≠ 0, ∀ k, ∃ C ≥ 0, ∀ x (y : κ → Adele F),
    (∀ j, ∃ m, (∀ i, m i ∈ K) ∧ y j - x ⬝ᵥ m ∈ K) → ‖Φ x‖ ≤ C * ∏ j, envelope N k (y j) := by
  obtain ⟨N, n, s⟩ := r.support
  obtain ⟨M, m, d⟩ := exists_denominator_compact c
  obtain ⟨R, p, b⟩ : ∃ R ≥ 1, ∀ {z}, z ∈ K → ‖arch z‖ ≤ R :=
    have ⟨R, b⟩ := c.exists_bound_of_continuousOn continuous_arch.continuousOn
    ⟨max R 1, le_max_right .., fun m => le_max_of_le_left (b _ m)⟩
  refine ⟨M * N, mul_ne_zero m n, fun k => ?_⟩
  obtain ⟨C, l⟩ := r.decay (k * Fintype.card κ)
  have q : 0 ≤ C := (l 0).trans' (by positivity)
  refine ⟨((Fintype.card ι + 2) * R) ^ (k * Fintype.card κ) * C, by positivity, fun x y h => ?_⟩
  by_cases z : Φ x = 0
  · rw [z, norm_zero]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => envelope_nonneg)
  have key (j) : (((Fintype.card ι + 2) * R * (1 + ‖fun i => arch (x i)‖)) ^ k)⁻¹ ≤ envelope (M * N) k (y j) := by
    obtain ⟨a, u, v⟩ := h j
    rw [← sub_add_cancel (y j) (x ⬝ᵥ a), envelope, ite_eq_left]
    · gcongr
      grw [map_add, norm_add_le, b v, dotProduct, map_sum, norm_sum_le_of_le _ fun i _ =>
        map_mul arch (x i) (a i) ▸ norm_mul_le_of_le (norm_le_pi_norm (fun i => arch (x i)) i) (b (u i))]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [norm_nonneg fun i => arch (x i), (Fintype.card ι).cast_nonneg (α := ℝ)]
    · rw [mul_add]
      refine add_mem (integral_of_dvd (d _ v) (by simp)) ?_
      rw [dotProduct, Finset.mul_sum]
      exact sum_mem fun i _ => by convert mul_mem (s x z i) (d _ (u i)) using 1; push_cast; ring
  grw [← Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => key j, ← l x]
  simp only [Finset.prod_const, Finset.card_univ, inv_pow, ← pow_mul, mul_pow _ (1 + ‖fun i => arch (x i)‖), mul_pow (_ ^ k)]
  apply le_of_eq; field_simp

theorem of_envelope (c : Continuous Φ) (n : N ≠ 0) (h : ∀ k, ∃ C ≥ 0, ∀ y, ‖Φ y‖ ≤ C * ∏ i, envelope N k (y i)) : Rapid Φ := by
  refine ⟨c, ⟨N, n, fun y z i => by_contra fun m => ?_⟩, fun k => (h k).imp fun C ⟨p, l⟩ y => ?_⟩
  · obtain ⟨C, -, l⟩ := h 0
    simpa [z, Finset.prod_eq_zero (f := fun i => envelope N 0 (y i)) (Finset.mem_univ i) (ite_eq_right m)] using l y
  cases isEmpty_or_nonempty ι
  · simpa [Subsingleton.eq_zero fun i => arch (y i)] using l y
  obtain ⟨i, e⟩ := (IsGreatest.pi_norm fun i => arch (y i)).1
  have := envelope_nonneg (N := N) (k := k) (x := y i)
  grw [l, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_le_one₀ (fun _ _ => envelope_nonneg) fun _ _ => envelope_le_one, envelope_le, ← e]
  apply le_of_eq; field_simp

theorem le_envelope [DecidableEq ι] (r : Rapid Φ) {Ω : Set (GL ι (Adele F))} (c : IsCompact Ω) :
    ∃ N ≠ 0, ∀ k, ∃ C ≥ 0, ∀ g ∈ Ω, ∀ y, ‖Φ (y ᵥ* g.1)‖ ≤ C * ∏ i, envelope N k (y i) := by
  obtain ⟨N, n, h⟩ := r.uniform ι ((isCompact_iUnion fun p : ι × ι => c.image (Units.continuous_coe_inv.matrix_elem p.1 p.2)).insert 0)
  refine ⟨N, n, fun k => (h k).imp fun C => .imp_right fun l g m y => l _ _ fun j => ⟨(g⁻¹.1 · j), fun i => .inr (Set.mem_iUnion.2 ⟨(i, j), g, m, rfl⟩), .inl ?_⟩⟩
  change y j - (y ᵥ* g.1 ᵥ* g⁻¹.1) j = 0
  rw [vecMul_vecMul, g.mul_inv, vecMul_one, sub_self]

theorem le_envelope_add (r : Rapid Φ) {Ω : Set (ι → Adele F)} (c : IsCompact Ω) :
    ∃ N ≠ 0, ∀ k, ∃ C ≥ 0, ∀ z ∈ Ω, ∀ y, ‖Φ (y + z)‖ ≤ C * ∏ i, envelope N k (y i) := by
  obtain ⟨N, n, h⟩ := r.uniform ι (((isCompact_iUnion fun i => c.image (continuous_apply i).neg).insert 0).insert 1)
  exact ⟨N, n, fun k => (h k).imp fun C => .imp_right fun l z m y => l _ _ fun j =>
    ⟨Pi.single j 1, fun i => by by_cases i = j <;> simp [*], .inr (.inr (Set.mem_iUnion.2 ⟨j, z, m, by simp⟩))⟩⟩

theorem translate (r : Rapid Φ) (z) : Rapid fun y => Φ (y + z) :=
  have ⟨_, n, h⟩ := r.le_envelope_add (isCompact_singleton (x := z))
  of_envelope (r.1.comp (by fun_prop)) n (by simpa using h)

theorem comp (r : Rapid Φ) {f : (κ → Adele F) → ι → Adele F} (c : Continuous f) (m : Matrix ι κ (Adele F)) (e : ∀ y, f y ᵥ* m = y) :
    Rapid fun y => Φ (f y) :=
  have ⟨_, n, h⟩ := r.uniform κ ((Set.finite_range fun p : ι × κ => m p.1 p.2).insert 0).isCompact
  of_envelope (r.1.comp c) n fun k => (h k).imp fun _ => .imp_right fun l y => l _ _ fun j =>
    ⟨(m · j), fun i => .inr ⟨(i, j), rfl⟩, .inl (sub_eq_zero.2 (congrFun (e y) j).symm)⟩

theorem vecMul [DecidableEq ι] (r : Rapid Φ) (g : GL ι (Adele F)) : Rapid fun y => Φ (y ᵥ* g.1) :=
  r.comp (by fun_prop) g⁻¹.1 fun y => by rw [vecMul_vecMul, g.mul_inv, vecMul_one]

theorem dilate (r : Rapid Φ) (t : Idele F) : Rapid fun y => Φ (t.1 • y) :=
  r.comp (by fun_prop) (diagonal fun _ => t⁻¹.1) fun y => by ext1; rw [vecMul_diagonal, mul_comm]; exact t.inv_mul_cancel_left _

theorem reflect (r : Rapid Φ) : Rapid fun y => Φ (-y) := by simpa using r.dilate (-1)

theorem of_le (r : Rapid Φ) (c : Continuous Ψ) {B : ℝ} (p : 0 ≤ B) (l : ∀ y, ‖Ψ y‖ ≤ B * ‖Φ y‖) : Rapid Ψ :=
  ⟨c, r.support.imp fun _ => .imp_right fun s y n => s y fun z => by simpa [z, n] using l y,
    fun k => have ⟨C, h⟩ := r.decay k; ⟨B * C, fun y => by grw [l, mul_left_comm, h]⟩⟩

theorem modulate (r : Rapid Φ) (ξ) : Rapid fun y => Φ y * psi (ξ ⬝ᵥ y) := r.of_le (r.1.mul (by fun_prop)) zero_le_one (by simp)

theorem const_mul (r : Rapid Φ) (c : ℂ) : Rapid fun y => c * Φ y := r.of_le (r.1.const_mul c) (norm_nonneg c) (by simp)

theorem conjugate (r : Rapid Φ) : Rapid fun y => starRingEnd ℂ (Φ y) := r.of_le r.1.star zero_le_one (by simp)

theorem zero : Rapid (0 : (ι → Adele F) → ℂ) := ⟨continuous_const, ⟨1, by simp⟩, fun _ => ⟨0, by simp⟩⟩

theorem add (r : Rapid Φ) (s : Rapid Ψ) : Rapid fun y => Φ y + Ψ y := by
  obtain ⟨⟨N, n, p⟩, M, m, q⟩ := And.intro r.support s.support
  refine ⟨r.1.add s.1, ⟨N * M, mul_ne_zero n m, fun y z i => ?_⟩, fun k => ?_⟩
  · by_cases h : Φ y = 0
    exacts [integral_of_dvd (q y (by simpa [h] using z) i) (by simp), integral_of_dvd (p y h i) (by simp)]
  · obtain ⟨⟨C, p⟩, D, q⟩ := And.intro (r.decay k) (s.decay k)
    exact ⟨C + D, fun y => by grw [norm_add_le, mul_add, p, q]⟩

theorem majorant (r : Rapid Φ) : ∃ N ≠ 0, ∀ k, ∃ C ≥ 0, ∀ y, ‖Φ y‖ ≤ C * ∏ i, envelope N k (y i) := by
  simpa using r.le_envelope_add (isCompact_singleton (x := 0))

theorem integrable (r : Rapid Φ) : Integrable Φ :=
  have ⟨_, n, h⟩ := r.majorant
  have ⟨C, _, l⟩ := h (finrank ℚ F + 1)
  ((Integrable.fintype_prod fun _ => integrable_envelope n (lt_add_one _)).const_mul C).mono' r.1.aestronglyMeasurable (.of_forall l)

theorem dominated (r : Rapid Φ) {Ω : Set (ι → Adele F)} (c : IsCompact Ω) : ∃ b, Summable b ∧ ∀ v, ∀ z ∈ Ω, ‖Φ (rat v + z)‖ ≤ b v :=
  have ⟨_, n, h⟩ := r.le_envelope_add c
  have ⟨C, _, l⟩ := h (finrank ℚ F + 1)
  ⟨_, (summable_envelope n (lt_add_one _)).mul_left C, fun v z m => l z m (rat v)⟩

theorem summable (r : Rapid Φ) : Summable fun v => Φ (rat v) :=
  have ⟨_, s, l⟩ := r.dominated (isCompact_singleton (x := 0))
  s.of_norm_bounded (by simpa using l)

theorem onTorus (r : Rapid Φ) : OnTorus fun z => ∑' v, Φ (rat v + z) := by
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun w z => .trans (by simp [add_assoc]) ((Equiv.addRight w).tsum_eq _)⟩
  obtain ⟨Ω, c, m⟩ := exists_compact_mem_nhds z
  obtain ⟨b, s, l⟩ := r.dominated c
  exact (continuousOn_tsum (fun _ => (r.1.comp (continuous_const_add _)).continuousOn) s l).continuousAt m

theorem integral_sum (r : Rapid Φ) : ∫ z, ∑' v, Φ (rat v + z) ∂cell F ι = ∫ z, Φ z := by
  have := countable F
  let e : (ι → F) ≃ (rat (F := F) (ι := ι)).range := .ofInjective _ (AdeleRing.algebraMap_injective (𝓞 F) F).comp_left
  have := Countable.of_equiv _ e
  have m := MeasurableSet.univ_pi fun _ : ι => measurableSet_domain (K := F)
  have d : IsAddFundamentalDomain (rat (F := F) (ι := ι)).range _ volume :=
    .mk' m.nullMeasurableSet fun z => (e.existsUnique_congr fun _ => by rfl).1 (existsUnique_rat z)
  obtain ⟨R, -, h⟩ := exists_domain_subset F
  obtain ⟨b, s, l⟩ := r.dominated (isCompact_univ_pi fun _ => isCompact_cube (r := R))
  rw [d.integral_eq_tsum'' _ r.integrable, ← e.tsum_eq, ← cell_eq]
  exact (hasSum_integral_of_dominated_convergence (fun v _ => b v) (fun v => (r.1.comp (continuous_const_add (rat v))).aestronglyMeasurable)
    (fun v => by rw [cell_eq]; exact ae_restrict_of_forall_mem m fun z k => l v z fun i t => h (k i t)) (.of_forall fun _ => s) (integrable_const _)
    (.of_forall fun z => (r.translate z).summable.hasSum)).tsum_eq.symm

end Rapid
end Automorphic.Tate
