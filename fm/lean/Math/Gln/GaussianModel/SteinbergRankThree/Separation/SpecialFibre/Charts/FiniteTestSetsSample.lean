import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Gaps

namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology Finset

variable [Datum] {ε η η' : ℝ}

namespace Sampling

def Steady (f : Addr → Addr → ℝ) (ε : ℝ) (w : Addr) : Prop := ∀ a b, |f (a + w) b - f a b| ≤ ε ∧ |f a (b + w) - f a b| ≤ ε

theorem exists_steady {f : Addr → Addr → ℝ} (c : Continuous fun x : Addr × Addr => f x.1 x.2) (ρ R : ℝ) (e : 0 < ε) : ∃ g : Addr → Addr → ℝ,
    (Continuous fun x : Addr × Addr => g x.1 x.2) ∧ (∀ a b, ‖a‖ ≤ ρ → ‖b‖ ≤ R → g (re a) (re b) = f (re a) (re b)) ∧ ∀ᶠ w in 𝓝 0, Steady g ε w := by
  obtain ⟨φ, one, -, s, -⟩ := exists_continuous_one_zero_of_isCompact ((isCompact_closedBall (0 : RealAddress) ρ).prod (isCompact_closedBall (0 : RealAddress) R))
    isClosed_empty (Set.disjoint_empty _)
  have k : Continuous fun x : RealAddress × RealAddress => φ x * f (re x.1) (re x.2) := φ.continuous.mul (c.comp (continuous_re.prodMap continuous_re))
  obtain ⟨r, p, h⟩ := Metric.uniformContinuous_iff.1 (s.mul_right.uniformContinuous_of_continuous k) ε e
  refine ⟨fun a b => φ (realPart₂ a, realPart₂ b) * f (re (realPart₂ a)) (re (realPart₂ b)), k.comp (continuous_realPart₂₂.prodMap continuous_realPart₂₂), fun a b i j => ?_, ?_⟩
  · simp [@one (a, b) ⟨by simpa, by simpa⟩]
  · filter_upwards [(continuous_size.tendsto' 0 0 size_zero).eventually_lt_const p] with w l a b
    exact ⟨(@h (_, _) (_, _) (by simpa [Prod.dist_eq, size_eq] using l)).le, (@h (_, _) (_, _) (by simpa [Prod.dist_eq, size_eq] using l)).le⟩

theorem exists_pairs (ρ R : ℝ) {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ (n : ℕ) (t v : Fin (n + 1) → RealAddress), (∀ p, ‖t p‖ ≤ |ρ| ∧ ‖v p‖ ≤ |R|) ∧
    ∀ (f : Addr → Addr → ℝ) ε, (Continuous fun x : Addr × Addr => f x.1 x.2) → (∀ w ∈ V, Steady f (ε / 2) w) →
      |(∑ p, f (re (t p)) (re (v p))) / (n + 1) - mean ρ fun t => mean R (f t)| ≤ ε := by
  obtain ⟨m, t, zm, lt, ht⟩ := exists_finite_mean ρ h
  obtain ⟨k, v, zk, lv, hv⟩ := exists_finite_mean R h
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero zm zk)
  let q : Fin (n + 1) ≃ Fin m × Fin k := (finCongr e.symm).trans finProdFinEquiv.symm
  refine ⟨n, fun p => t (q p).1, fun p => v (q p).2, fun p => ⟨lt _, lv _⟩, fun f ε c s => ?_⟩
  have c' a : Continuous (f a) := c.comp (.prodMk_right a)
  have A := ht (fun t => mean R (f t)) (ε / 2) (continuous_mean continuous_const c) fun u w i => abs_mean_sub_le (fun _ _ => (s w i _ _).1) (c' _) (c' _)
  have B : |(∑ i, mean R (f (re (t i)))) / m - (∑ i, (∑ j, f (re (t i)) (re (v j))) / k) / m| ≤ ε / 2 := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast, div_le_iff₀' (by positivity)]
    simpa using (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => hv (f (re (t i))) _ (c' _) fun u w i => (s w i _ _).2)
  rw [q.sum_comp fun x => f (re (t x.1)) (re (v x.2)), Fintype.sum_prod_type, show (n + 1 : ℝ) = k * m by rw [mul_comm]; exact_mod_cast e.symm, ← div_div,
    sum_div _ _ (k : ℝ), abs_sub_comm]
  exact (abs_sub_le _ _ _).trans ((add_le_add A B).trans_eq (add_halves _))

end Sampling

namespace Coords
open Sampling
variable {K : Lin} [Tensor K] {ι J I : Type} [Finite J] [Finite I] {𝒞 : Coords K} {Γ : 𝒞.Gauge ι J} {y : ι → CMPoint}

theorem Letter.eventually_steady (l : 𝒞.Letter ι) (y) (e : 0 < ε) : ∀ᶠ w in 𝓝 0, ∀ u : ι → Addr, Steady (fun t v => rk (l.val y (u · + t) v)) ε w := by
  have h := 𝒞.continuous l.coord e
  filter_upwards [((continuous_mul_const l.isogeny.1.1).tendsto' 0 0 (zero_mul _)).eventually h, h] with w p q u a b
  refine ⟨(abs_rk_sub_le _ _).trans ?_, (abs_rk_sub_le _ _).trans ?_⟩ <;> simp only [Letter.val]
  · convert p _ _ _ using 3; noncomm_ring
  · rw [← add_assoc]; exact q ..

theorem Gauge.Even.exists_sample (h : Γ.Even y η) (l : η < η') (e : 0 < ε) (f : I → Addr → Addr → ℝ)
    (c : ∀ i, Continuous fun x : Addr × Addr => f i x.1 x.2) : ∃ (n : ℕ) (t v : Fin (n + 1) → Addr), Γ.EvenOn y η' t v ∧
      ∀ i, |(∑ p, f i (t p) (v p)) / (n + 1) - mean Γ.outer fun t => mean Γ.inner (f i t)| ≤ ε := by
  choose g cg eg sg using fun i => exists_steady (c i) |Γ.outer| |Γ.inner| (half_pos e)
  obtain ⟨n, t, v, m, s⟩ := exists_pairs Γ.outer Γ.inner
    ((eventually_all.2 sg).and (eventually_all.2 fun j => (Γ.letter j).eventually_steady y (half_pos (sub_pos.2 l))))
  refine ⟨n, fun p => re (t p), fun p => re (v p), fun j => (h j).imp fun α a u => ?_, fun i => ?_⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add (s (fun t v => rk ((Γ.letter j).val y (u · + t) v)) _ (by fun_prop) fun w k => k.2 j u) (a u)).trans_eq (by ring))
  · convert s (g i) ε (cg i) fun w k => k.1 i using 3
    · simp only [eg i _ _ (m _).1 (m _).2]
    · exact mean_congr fun a p => mean_congr fun b q => (eg i a b p q).symm

theorem Gauge.Even.exists_gaps {δ δ' : ℝ} (h : Γ.Even y η) (l : η < η') (d : δ' < δ) (f : I → Addr → Addr → ℝ)
    (c : ∀ i, Continuous fun x : Addr × Addr => f i x.1 x.2) : ∃ (n : ℕ) (t v : Fin (n + 1) → Addr), Γ.EvenOn y η' t v ∧
      ∀ i j, (mean Γ.outer fun t => mean Γ.inner (f i t)) + δ ≤ (mean Γ.outer fun t => mean Γ.inner (f j t)) →
        ∑ p, f i (t p) (v p) + (n + 1) * δ' < ∑ p, f j (t p) (v p) := by
  obtain ⟨n, t, v, e, s⟩ := h.exists_sample l (div_pos (sub_pos.2 d) three_pos) f c
  refine ⟨n, t, v, e, fun i j g => ?_⟩
  rw [← div_lt_div_iff_of_pos_right (c := (n + 1 : ℝ)) (by positivity), add_div, mul_div_cancel_left₀ _ (by positivity)]
  linarith [(abs_le.1 (s i)).2, (abs_le.1 (s j)).1]

end Coords
end SteinbergRankThree.Separation
