import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.TensorProducts
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.EulerProducts

namespace LanglandsGroupTheory.Forms
open Filter NumberField IsDedekindDomain GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Consequences
open Complex (I)

variable {F F' : ℕ → ℂ → ℂ}

structure Obeys (F : ℕ → ℂ → ℂ) : Prop where
  unit (p) : F p ∈ units
  prod : ∃ (L : ℂ → ℂ) (poles : Multiset ℝ), DifferentiableOn ℂ L {s | 0 < s.re} ∧
    (∀ s : ℂ, 1 < s.re → HasProd (F · s) (L s / (poles.map fun τ : ℝ => s - (1 + τ * I)).prod)) ∧ ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

theorem Obeys.mul : Obeys F → Obeys F' → Obeys (F * F') := fun ⟨u, L, P, d, p, r⟩ ⟨u', L', P', d', p', r'⟩ =>
  ⟨fun n => mul_mem (u n) (u' n), L * L', P + P', d.mul d', fun s l => by simpa [div_mul_div_comm] using (p s l).mul (p' s l),
    fun s l z => (mul_eq_zero.1 z).elim (r s l) (r' s l)⟩

theorem obeys_of_finite (u : ∀ p, F p ∈ units) (e : ∀ᶠ p in atTop, ∀ s : ℂ, 0 < s.re → F p s = 1) : Obeys F := by
  obtain ⟨n, e⟩ := eventually_atTop.1 e
  have m : ∏ p ∈ Finset.range n, F p ∈ units := prod_mem fun p _ => u p
  refine ⟨u, _, 0, fun s l => (m s l).1.differentiableWithinAt, fun s l => ?_, fun s l z => ((m s l).2 z).elim⟩
  simpa using hasProd_prod_of_ne_finset_one (s := .range n) (L := .unconditional _) fun p k => e p (by simpa using k) s (one_pos.trans l)

theorem Obeys.congr (h : Obeys F) (u : ∀ p, F' p ∈ units) (e : ∀ᶠ p in atTop, ∀ s, F p s = F' p s) : Obeys F' := by
  obtain ⟨-, L, P, d, p, r⟩ := h.mul (obeys_of_finite (fun p => mul_mem (inv_mem_units (h.unit p)) (u p))
    (e.mono fun p e s l => by simp [← e, (h.unit p s l).2]))
  exact ⟨u, L, P, d, fun s l => (p s l).congr_fun fun n => by simp [(h.unit n s (one_pos.trans l)).2], r⟩

theorem Obeys.riemann {E : Type} [Field E] [NumberField E] {α : HeightOneSpectrum (𝓞 E) → Multiset ℂ} {d : ℕ} (h : Obeys F)
    (b : ∀ᶠ v in cofinite, (α v).card ≤ d ∧ ∀ z ∈ α v, ‖z‖ ≤ 1)
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ s, F p s = factorsOver .univ α p s) (one : ∀ p, ¬p.Prime → ∀ s, F p s = 1) : Statement.Riemann α := by
  filter_upwards [eventually_ge_atTop (eventually_cofinite.1 b).toFinset] with S le
  have b v (m : v ∈ {v | v ∉ S}) : (α v).card ≤ d ∧ ∀ z ∈ α v, ‖z‖ ≤ 1 := by_contra fun n => m (le ((Set.Finite.mem_toFinset _).2 n))
  obtain ⟨-, L, P, d, p, r⟩ : Obeys fun p s => if p.Prime then factorsOver {v | v ∉ S} α p s else 1 := by
    refine h.congr (fun p => ?_) ?_
    · split_ifs with k
      exacts [factorsOver_mem (fun v m => (b v m).2) k, one_mem _]
    filter_upwards [e, eventually_over.1 S.eventually_cofinite_notMem] with p e out s
    split_ifs with k
    · rw [e k, factorsOver, factorsOver]
      congr! 4 with v
      ext w; simpa using out k w
    · exact one p k s
  refine ⟨L, P, d, fun s l => ?_, r⟩
  obtain ⟨x, k⟩ := multipliable_euler b l
  rw [(p s l).unique (hasProd_factorsOver k)]
  exact k.congr_fun fun v => Multiset.prod_map_inv

end LanglandsGroupTheory.Forms
