import Mathlib

noncomputable section
namespace QuaternionForms.Zeros
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {X ι A : Type} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]

def Rises (K : Set X) (f : ℕ → X → ℝ≥0∞) (ψ : X → ℝ≥0∞) : Prop := ∀ x ∈ K, Monotone (f · x) ∧ ⨆ k, f k x = ψ x

namespace Rises

variable {K : Set X} {f : ℕ → X → ℝ≥0∞} {ψ : X → ℝ≥0∞} {μ : Measure X}

omit [MeasurableSpace X] in
theorem le (r : Rises K f ψ) (k) {x} (h : x ∈ K) : f k x ≤ ψ x := (r x h).2 ▸ le_iSup (f · x) k

theorem aemeasurable (r : Rises K f ψ) (h : ∀ᵐ x ∂μ, x ∈ K) (m : ∀ k, AEMeasurable (f k) μ) : AEMeasurable ψ μ :=
  (AEMeasurable.iSup m).congr (h.mono fun x k => (r x k).2)

theorem lintegral (r : Rises K f ψ) (h : ∀ᵐ x ∂μ, x ∈ K) (m : ∀ k, AEMeasurable (f k) μ) : ∫⁻ x, ψ x ∂μ = ⨆ k, ∫⁻ x, f k x ∂μ := by
  rw [← lintegral_iSup' m (h.mono fun x k => (r x k).1)]
  exact lintegral_congr_ae (h.mono fun x k => (r x k).2.symm)

end Rises

variable (X ι A) in
structure System where
  space : Set X
  Mem : ι → ℝ≥0 → A → Prop
  fn : A → X → ℝ≥0∞
  μ : (ι → A) → Measure X
  measurable (a) : Measurable (fn a)
  mass {n : ι → ℝ≥0} {a : ι → A} : (∀ i, Mem i (n i) (a i)) → μ a univ = ↑(∏ i, n i)
  ae_mem {a : ι → A} : (∀ i, ∃ n, Mem i n (a i)) → ∀ᵐ x ∂μ a, x ∈ space
  symm {a : ι → A} {i n b} : (∀ i, ∃ n, Mem i n (a i)) → Mem i n b → ∫⁻ x, fn b x ∂μ a = ∫⁻ x, fn (a i) x ∂μ (update a i b)

namespace System

variable (S : System X ι A)

def All (a : ι → A) : Prop := ∀ i, ∃ n, S.Mem i n (a i)

structure Tends (i : ι) (n : ℝ≥0) (ψ : X → ℝ≥0∞) (a : ℕ → A) : Prop where
  mass : ∃ m : ℕ → ℝ≥0, (∀ k, S.Mem i (m k) (a k)) ∧ Tendsto m atTop (𝓝 n)
  rises : Rises S.space (fun k => S.fn (a k)) ψ

def Test (u : X → ℝ≥0∞) : Prop := ∀ i, ∀ ε > (0 : ℝ≥0), ∃ ψ, Rises S.space ψ (fun x => u x + ε) ∧ ∀ k, ∃ n a, S.Tends i n (ψ k) a

def pairing (ψ : ι → X → ℝ≥0∞) (u : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (a) (_ : S.All a ∧ ∀ i, ∀ x ∈ S.space, S.fn (a i) x ≤ ψ i x), ∫⁻ x, u x ∂S.μ a

variable {S} {c d : ι → A} {u φ : X → ℝ≥0∞} {i : ι} {m : ℝ≥0} {a : ℕ → A}

theorem All.update (h : S.All c) {b} (k : S.Mem i m b) : S.All (update c i b) :=
  (forall_update_iff c fun i a => ∃ n, S.Mem i n a).2 ⟨⟨m, k⟩, fun j _ => h j⟩

theorem tends_const {b} (h : S.Mem i m b) : S.Tends i m (S.fn b) fun _ => b :=
  ⟨⟨_, fun _ => h, tendsto_const_nhds⟩, fun _ _ => ⟨monotone_const, iSup_const⟩⟩

theorem Tends.lintegral (t : S.Tends i m φ a) (h : S.All c) : ∫⁻ x, φ x ∂S.μ c = ⨆ k, ∫⁻ x, S.fn (a k) x ∂S.μ c :=
  t.rises.lintegral (S.ae_mem h) fun _ => (S.measurable _).aemeasurable

theorem Tends.le_iSup (t : S.Tends i m φ a) (h : S.All c) (l : ∀ x ∈ S.space, S.fn (c i) x ≤ φ x) (p : S.Test u) :
    ∫⁻ x, u x ∂S.μ c ≤ ⨆ k, ∫⁻ x, u x ∂S.μ (update c i (a k)) := by
  obtain ⟨w, mem, lim⟩ := t.mass
  obtain ⟨M, pos, bound⟩ : ∃ M > (0 : ℝ≥0), ∀ k, S.μ (update c i (a k)) univ ≤ M := by
    choose n e using id h
    obtain ⟨M, b⟩ := lim.bddAbove_range
    refine ⟨∏ j, update n i M j + 1, by positivity, fun k => ?_⟩
    rw [S.mass (n := update n i (w k)) fun j => by obtain rfl | q := eq_or_ne j i <;> simp [*], ENNReal.coe_le_coe]
    exact le_add_right (Finset.prod_le_prod fun j _ => Function.update_mono (f := n) (i := i) (b (mem_range_self k)) j)
  refine ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_
  obtain ⟨ψ, r, q⟩ := p i (ε / M) (by positivity)
  choose n b q using q
  refine (lintegral_mono fun x => le_self_add (b := ((ε / M : ℝ≥0) : ℝ≥0∞))).trans ?_
  rw [r.lintegral (S.ae_mem h) fun j => (q j).rises.aemeasurable (S.ae_mem h) fun _ => (S.measurable _).aemeasurable]
  refine iSup_le fun j => ((q j).lintegral h).trans_le (iSup_le fun j' => ?_)
  have o := (q j).mass.choose_spec.1 j'
  rw [S.symm h o]
  refine (lintegral_mono_ae ((S.ae_mem (h.update o)).mono l)).trans ((t.lintegral (h.update o)).trans_le (iSup_le fun k => ?_))
  rw [S.symm (h.update o) (mem k), update_self, update_idem]
  refine (lintegral_mono_ae ((S.ae_mem (h.update (mem k))).mono fun x s => ((q j).rises.le j' s).trans (r.le j s))).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const]
  refine add_le_add (_root_.le_iSup (fun k => ∫⁻ x, u x ∂S.μ (update c i (a k))) k) ((mul_le_mul_right (bound k) _).trans ?_)
  rw [← ENNReal.coe_mul, div_mul_cancel₀ _ pos.ne']

variable {n : ι → ℝ≥0} {ψ : ι → X → ℝ≥0∞} {b : ι → ℕ → A}

theorem all_of_tends (t : ∀ i, S.Tends i (n i) (ψ i) (b i)) (k : ι → ℕ) : S.All fun i => b i (k i) := fun i => ⟨_, (t i).mass.choose_spec.1 _⟩

theorem le_iSup_pi (t : ∀ i, S.Tends i (n i) (ψ i) (b i)) (h : S.All c) (l : ∀ i, ∀ x ∈ S.space, S.fn (c i) x ≤ ψ i x) (p : S.Test u) :
    ∫⁻ x, u x ∂S.μ c ≤ ⨆ k : ι → ℕ, ∫⁻ x, u x ∂S.μ fun i => b i (k i) := by
  suffices ∀ s : Finset ι, ∫⁻ x, u x ∂S.μ c ≤ ⨆ k : ι → ℕ, ∫⁻ x, u x ∂S.μ (s.piecewise (fun i => b i (k i)) c) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s o ih =>
    refine ih.trans (iSup_le fun k => ((t i).le_iSup (fun j => ?_) (by simpa [o] using l i) p).trans (iSup_le fun j => ?_))
    · by_cases q : j ∈ s
      · simpa [q] using all_of_tends t k j
      · simpa [q] using h j
    refine le_iSup_of_le (update k i j) (le_of_eq ?_)
    congr 2; ext i'; obtain rfl | q := eq_or_ne i' i <;> simp [Finset.piecewise, *]

theorem mono (h : S.All c) (k : S.All d) (l : ∀ i, ∀ x ∈ S.space, S.fn (c i) x ≤ S.fn (d i) x) (p : S.Test u) :
    ∫⁻ x, u x ∂S.μ c ≤ ∫⁻ x, u x ∂S.μ d := by
  choose n k using k
  simpa using le_iSup_pi (fun i => tends_const (k i)) h l p

theorem monotone (t : ∀ i, S.Tends i (n i) (ψ i) (b i)) (p : S.Test u) : Monotone fun k => ∫⁻ x, u x ∂S.μ (b · k) := fun _ _ l =>
  mono (all_of_tends t _) (all_of_tends t _) (fun i x s => ((t i).rises x s).1 l) p

theorem pairing_eq (t : ∀ i, S.Tends i (n i) (ψ i) (b i)) (p : S.Test u) : S.pairing ψ u = ⨆ k, ∫⁻ x, u x ∂S.μ (b · k) := by
  refine le_antisymm (iSup₂_le fun c h => (le_iSup_pi t h.1 h.2 p).trans (iSup_le fun k => le_iSup_of_le (Finset.univ.sup k) ?_))
    (iSup_le fun k => le_iSup₂_of_le (b · k) ⟨all_of_tends t _, fun i _ => (t i).rises.le k⟩ le_rfl)
  exact mono (all_of_tends t _) (all_of_tends t _) (fun i x s => ((t i).rises x s).1 (Finset.le_sup (Finset.mem_univ i))) p

theorem tendsto_pairing (t : ∀ i, S.Tends i (n i) (ψ i) (b i)) (p : S.Test u) :
    Tendsto (fun k => ∫⁻ x, u x ∂S.μ (b · k)) atTop (𝓝 (S.pairing ψ u)) := pairing_eq t p ▸ tendsto_atTop_iSup (monotone t p)

theorem pairing_le_update (t : S.Tends i m φ a) : S.pairing ψ φ ≤ S.pairing (update ψ i φ) (ψ i) := by
  refine iSup₂_le fun c h => (t.lintegral h.1).trans_le (iSup_le fun k => ?_)
  have o := t.mass.choose_spec.1 k
  rw [S.symm h.1 o]
  refine le_iSup₂_of_le (update c i (a k)) ⟨h.1.update o, fun j x s => ?_⟩ (lintegral_mono_ae ((S.ae_mem (h.1.update o)).mono (h.2 i)))
  obtain rfl | q := eq_or_ne j i
  · simpa using t.rises.le k s
  · simpa [q] using h.2 j x s

end System
end QuaternionForms.Zeros
