import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Lin.Sub Module
variable {k : Type} [Field k] {ι κ β β' Ω Ω' V : Type} [Finite ι] [Finite κ] [Finite β] [Finite β'] [AddCommGroup V] [Module k V]

section
variable {w : β → Ω → k} {w' : β' → Ω → k} {m : Ω → k} {U : Submodule k (Ω → k)} {x : β × ι → V} {S T : Finset Ω}

theorem act_evalAt_mul (u) : act (evalAt ι (fun b => m * w b) u) x = m u • act (evalAt ι w u) x := by
  have := Fintype.ofFinite β
  ext; simp [act_evalAt, Finset.smul_sum, mul_smul]

theorem act_evalAt_kroneckerOneLeft (f : Matrix κ ι k) (u) : act (evalAt κ w u) (act (kroneckerOneLeft β f) x) = act f (act (evalAt ι w u) x) := by
  rw [evalAt, evalAt, act_scalarMatrix_of_formula, act_scalarMatrix_of_formula, act_kroneckerOneLeft]; exact funext fun _ => act_comm ..

def coeff (w : β → Ω → k) (x : β × ι → V) (i : ι) (g : Dual k V) (u : Ω) : k := g (act (evalAt ι w u) x i)

theorem coeff_eq [Fintype β] (i g) : coeff w x i g = ∑ b, g (x (b, i)) • w b := by ext; simp [coeff, act_evalAt, mul_comm]

theorem coeff_mem (h : ∀ b, w b ∈ U) (i g) : coeff w x i g ∈ U := by
  have := Fintype.ofFinite β
  rw [coeff_eq]; exact sum_mem fun b _ => U.smul_mem _ (h b)

theorem evalAt_eq_zero {u} : act (evalAt ι w u) x = 0 ↔ ∀ i g, coeff w x i g u = 0 := by
  simp only [coeff, forall_dual_apply_eq_zero_iff, funext_iff, Pi.zero_apply]

theorem Determined.evalAt (d : Determined U S) (h : ∀ b, w b ∈ U) (z : ∀ u ∈ S, act (evalAt ι w u) x = 0) (u) : act (evalAt ι w u) x = 0 :=
  evalAt_eq_zero.2 fun i g => congrFun (d _ (coeff_mem h i g) fun u m => evalAt_eq_zero.1 (z u m) i g) u

theorem eq_zero_of_evalAt (h : LinearIndependent k w) (z : ∀ u, act (evalAt ι w u) x = 0) : x = 0 := by
  have := Fintype.ofFinite β
  refine funext fun (b, i) => (forall_dual_apply_eq_zero_iff k _).1 fun g => Fintype.linearIndependent_iff.1 h (fun b => g (x (b, i))) ?_ b
  exact coeff_eq (x := x) i g ▸ funext fun u => evalAt_eq_zero.1 (z u) i g

variable (ι V w w') in
theorem exists_matrix_evalAt : ∃ f : Matrix (β' × ι) (β × ι) k, ∀ x : β × ι → V, (∀ i g, coeff w x i g ∈ Submodule.span k (.range w')) →
    ∀ u, act (evalAt ι w' u) (act f x) = act (evalAt ι w u) x := by
  have := Fintype.ofFinite β
  have := Fintype.ofFinite β'
  let T := Fintype.linearCombination k w'
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨P, rfl⟩ := s.exists_extend
  refine ⟨kroneckerOneRight ι (.of fun b' b => P (w b) b'), fun x h u => funext fun i => eval_apply_injective k (LinearMap.ext fun g => ?_)⟩
  have e : T (P (coeff w x i g)) = coeff w x i g := congrArg Subtype.val (LinearMap.congr_fun hs ⟨coeff w x i g, by simpa [T] using h i g⟩)
  refine .trans ?_ (congrFun e u)
  simp [T, coeff_eq, act_evalAt, Fintype.linearCombination_apply, Finset.mul_sum]
  simp [act_apply, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

omit [Finite β] in
theorem span_mul_eq : Submodule.span k (.range fun b => m * w b) = scaled m (.span k (.range w)) := by
  rw [scaled, Submodule.map_span, ← Set.range_comp]; rfl

theorem Determined.exists_subset [FiniteDimensional k U] (d : Determined U S) : ∃ T ⊆ S, T.card ≤ finrank k U ∧ Determined U T := by
  classical
  induction e : finrank k U using Nat.strong_induction_on generalizing U with | _ n ih
  by_cases! z : ∀ f ∈ U, ∀ u ∈ S, f u = 0
  · exact ⟨∅, by simp, by simp, fun f m _ => d f m (z f m)⟩
  obtain ⟨f, m, u, s, z⟩ := z
  have l : vanishing U {u} < U := inf_le_left.lt_of_not_ge fun l => z ((mem_vanishing.1 (l m)).2 u (Finset.mem_singleton_self u))
  have := Submodule.finiteDimensional_of_le l.le
  have r := Submodule.finrank_lt_finrank_of_lt l
  obtain ⟨T, t, c, d⟩ := ih _ (e ▸ r) (U := vanishing U {u}) (fun f m => d f m.1) rfl
  exact ⟨insert u T, Finset.insert_subset s t, (Finset.card_insert_le ..).trans (by omega), fun f m z => d f (by simp_all) (by simp_all)⟩

namespace Curve
variable {L : Lin} [Module k L.M] [Linear k L] {F : Ω → L.Sub ι} {N K : L.Sub (β × ι)} {r : ℝ}

@[simp] theorem mem_cut {x} : x ∈ cut w S F ↔ ∀ u ∈ S, act (evalAt ι w u) x ∈ F u := by simp [cut]
theorem le_cut : N ≤ cut w S F ↔ ∀ u ∈ S, N ≤ (F u).scalarComap (evalAt ι w u) := Finset.le_inf_iff
theorem cut_anti (l : T ⊆ S) : cut w S F ≤ cut w T F := Finset.inf_mono l

theorem map_cut {L' : Lin} [Module k L'.M] [Linear k L'] (φ : Hom L L') [φ.KeepsScalars k] : φ (cut w S F) = cut w S fun u => φ (F u) := by simp [cut]

variable [Ranked L]

theorem transfer (h : ∀ x ∈ N, ∀ i g, coeff w x i g ∈ scaled m (.span k (.range w'))) (z : ∀ x, (∀ u, act (evalAt ι w u) x = 0) → x ∈ K) :
    ∃ N' : L.Sub (β' × ι), exc N K ≤ rk N' ∧ ∀ u (Y : L.Sub ι), m u ≠ 0 → N ≤ Y.scalarComap (evalAt ι w u) → N' ≤ Y.scalarComap (evalAt ι w' u) := by
  obtain ⟨f, e⟩ := exists_matrix_evalAt ι L.M w fun b => m * w' b
  simp only [span_mul_eq, act_evalAt_mul] at e
  refine ⟨N.scalarMap₂ f, ?_, fun u Y n l => scalarMap_le_iff_le_scalarComap.2 fun x m => (smul_mem_iff Y n).1 (e x (h x m) u ▸ l m)⟩
  rw [rk_scalarMap_eq_exc_scalarKer, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  refine sub_le_sub_left (rk_mono fun x m => ⟨m.1, z x fun u => ?_⟩) _
  rw [← e x (h x m.1), show act f x = 0 from m.2]; simp

theorem rk_le_of_cut (l : N ≤ cut w T F) (h : ∀ u ∈ T, rk (F u) = r) : rk N ≤ rk (N ⊓ cut w T ⊥) + T.card * r := by
  have a := exc_finsetInf_le_sum₂ T (fun _ => N) fun u => scalarKer (evalAt ι w u)
  have b := Finset.sum_le_card_nsmul T (fun u => exc N (scalarKer (evalAt ι w u))) r fun u m => by
    rw [← rk_scalarMap_eq_exc_scalarKer, ← h u m]; exact rk_mono (scalarMap_le_iff_le_scalarComap.2 (le_cut.1 l u m))
  have c : exc N (cut w T ⊥) ≤ _ := (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans a
  rw [excess_eq_rank_sub_rank_inf₂] at c; simp at b; linarith

theorem coeff_mem_vanishing (h : ∀ b, w b ∈ U) {x} (m : x ∈ cut w T (⊥ : Ω → L.Sub ι)) (i g) : coeff w x i g ∈ vanishing U T :=
  mem_vanishing.2 ⟨coeff_mem h i g, fun u t => evalAt_eq_zero.1 (mem_cut.1 m u t) i g⟩

end Curve
end

variable [Ground k] {w : β → M k → k} {a : ℤ} {U : Submodule k (M k → k)} {S T : Finset (M k)}

omit [Finite β] [Ground k] in
theorem mem_span_self (w : β → Ω → k) (b) : w b ∈ Submodule.span k (.range w) := Submodule.subset_span ⟨b, rfl⟩

theorem IsSystem.exists_basis (h : IsSystem U a) : ∃ (n : ℕ) (w : Fin n → M k → k), IsBasis w a ∧ U = .span k (.range w) := by
  have := h.finite
  have e : U = .span k (.range (U.subtype ∘ finBasis k U)) := by rw [Set.range_comp, Submodule.span_image]; simp
  exact ⟨_, _, ⟨(finBasis k U).linearIndependent.map' U.subtype (by simp), e ▸ h⟩, e⟩

theorem IsBasis.finrank_eq (h : IsBasis w a) : finrank k (Submodule.span k (.range w)) = Nat.card β := by
  have := Fintype.ofFinite β
  rw [finrank_span_eq_card h.indep, Nat.card_eq_fintype_card]

theorem IsBasis.card_le (h : IsBasis w a) : Nat.card β ≤ a.toNat + if a = 0 then 1 else 0 := by
  rcases lt_trichotomy a 0 with n | rfl | n
  · rw [← h.finrank_eq, h.system.eq_bot n]; simp
  · simpa [h.finrank_eq] using h.system.finrank_le_one
  · have := h.card_eq n; omega

namespace Curve
variable {L : Lin} [Module k L.M] [Linear k L] [Ranked L] {F : M k → L.Sub ι} {r : ℝ}

theorem rk_cut_of_gt (h : IsBasis w a) (e : ∀ u ∈ S, rk (F u) = r) (n : a < S.card) (pos : 0 ≤ r) : rk (cut w S F) ≤ Nat.card β * r := by
  have := h.system.finite
  obtain ⟨T, t, c, d⟩ := (h.system.determined n).exists_subset
  have z : cut w T (⊥ : M k → L.Sub ι) = ⊥ := le_bot_iff.1 fun x m => eq_zero_of_evalAt h.indep (d.evalAt (mem_span_self w) (mem_cut.1 m))
  grw [rk_le_of_cut (cut_anti t) fun u m => e u (t m), z, c, h.finrank_eq]; simp [rk_bot]

theorem rk_cut_of_lt (h : IsBasis w a) (e : ∀ u ∈ S, rk (F u) = r) (n : S.card < a) : rk (cut w S F) ≤ (a - S.card) * Nat.card ι + S.card * r := by
  obtain ⟨W, s, v⟩ := h.system.vanishing S
  obtain ⟨j, w', b, rfl⟩ := s.exists_basis
  obtain ⟨N, l, -⟩ := transfer (N := cut w S F ⊓ cut w S ⊥) (K := ⊥) (fun x m i g => v ▸ coeff_mem_vanishing (mem_span_self w) m.2 i g)
    fun x => eq_zero_of_evalAt h.indep
  have c : (j : ℝ) = a - S.card := mod_cast (by simpa using b.card_eq (sub_pos.2 n) : (j : ℤ) = a - S.card)
  rw [excess_bot₂] at l
  grw [rk_le_of_cut le_rfl e, l, rk_le_card]; simp [c]

end Curve
end GaussianFoundations.Points.Construction
