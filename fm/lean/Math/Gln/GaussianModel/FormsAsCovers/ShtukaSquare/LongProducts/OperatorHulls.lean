import Gln.GaussianModel.AllRanks.Volume.StableMultiplicities
import Gln.GaussianModel.AllRanks.Volume.ExponentSpace
import Gln.GaussianModel.AllRanks.Volume.SystemIntersection
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.ReesLattice

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Volume Filter Topology
open Submodule (span subset_span)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {S A B V : Finset F} {Λ Λ' Λ₀ Λ₁ ε r : ℝ}

theorem corank_smul_le (q y : F) (S : Finset F) : corank K (q • S) (ideal K (q * y)) ≤ corank K S (ideal K y) := by
  rw [corank, finsetSpan_smul, Rk.map_left]
  exact corank_mono le_rfl fun x => mul_dvd_mul_left q

theorem exists_absorb (p : 0 < Λ') (h : tail K Λ' (V ∪ A) < tail K Λ' A + ε) (y : F) : ∃ s, ideal K y ≤ ideal K s ∧
    corank K (V ∪ A) (ideal K s) ≤ corank K A (ideal K y) + Λ' * ε ∧ ‖s‖ ≤ ‖y‖ + corank K A (ideal K y) / Λ' + ε := by
  obtain ⟨z, lt⟩ := exists_tail_lt p h
  obtain ⟨s, i, es, ei, e⟩ := exists_lattice (K := K) y z
  have le : sp K A ≤ sp K (V ∪ A) := finsetSpan_mono Finset.subset_union_right
  refine ⟨s, es ▸ le_sup_left, ?_, ?_⟩
  · rw [corank_add le, es]
    refine add_le_add (corank_mono le_rfl le_sup_left) ((corank_mono le_rfl (sup_le_sup_left le_sup_right _)).trans ((div_le_iff₀' p).1 ?_))
    linear_combination lt + tail_le (K := K) p A z - corank_add le (ideal K z) / Λ'
  · have := corank_submodular (K := K) (U := A) (V := A) (A := A) (B := V ∪ A) le_sup_left (le_inf le_rfl le) (ideal K y) (ideal K z)
    rw [← ei, ← es] at this
    linear_combination lt + tail_le (K := K) p A i + e + (this + corank_nonneg (S := A) (Y := ideal K s)) / Λ'

theorem tail_concave {u : F} (a : Sep (V ∪ A) {u}) (p₀ : 0 < Λ₀) (p₁ : 0 < Λ₁) (p : 0 < Λ') (e : 0 < ε) (m : Λ₀ + Λ₁ = 2 * Λ)
    (h : tail K Λ' (V ∪ A) < tail K Λ' A + ε) (h' : tail K Λ' (V ∪ u • A) < tail K Λ' (u • A) + ε) :
    Λ₀ * tail K Λ₀ V + Λ₁ * tail K Λ₁ (A ∪ u • A) ≤ 2 * (1 + 2 * Λ / Λ') * (Λ * (tail K Λ A + ε)) + (2 * Λ' + 4 * Λ) * ε := by
  have q : 0 < Λ := by linarith
  obtain ⟨y, lt⟩ := exists_tail_lt (K := K) (S := A) q (lt_add_of_pos_right _ e)
  wlog c : Commute u y generalizing u
  · obtain ⟨g, f, s⟩ := a.exists_copy {y}
    replace f {T} (l : T ⊆ V ∪ A) : g⁻¹ • T = T := inv_smul_eq_iff.2 (copy_eq fun s m => f s (l m)).symm
    have b : (g⁻¹ • u) • A = g⁻¹ • u • A := by
      simpa only [Finset.smul_finset_singleton, Finset.singleton_mul, f Finset.subset_union_right] using (copy_mul g⁻¹ {u} A).symm
    have t {T Λ} (l : T ⊆ V ∪ A) : tail K Λ (T ∪ (g⁻¹ • u) • A) = tail K Λ (T ∪ u • A) := by rw [← tail_copy g⁻¹ (T ∪ u • A), Finset.smul_finset_union, f l, b]
    rw [← t Finset.subset_union_right]
    exact this (by simpa only [f le_rfl, Finset.smul_finset_singleton] using a.copy g⁻¹) (by rwa [t Finset.subset_union_left, b, tail_copy])
      ((s.copy g⁻¹).symm _ (by simp) _ (by simp)).commute
  have b := (corank_mono le_rfl (ideal_mono (c.eq ▸ dvd_mul_right y u))).trans (corank_smul_le (K := K) u y A)
  obtain ⟨s, l, c₁, n₁⟩ := exists_absorb p h y
  obtain ⟨t, l', c₂, n₂⟩ := exists_absorb p h' s
  replace b := (corank_mono le_rfl l).trans b
  replace c₁ := (corank_mono le_rfl l').trans c₁
  have sub := corank_submodular (K := K) (U := A ∪ u • A) (V := V) (A := V ∪ A) (B := V ∪ u • A) (by rw [← finsetSpan_union]; exact finsetSpan_mono (by grind))
    (le_inf (finsetSpan_mono (by simp)) (finsetSpan_mono (by simp))) (ideal K t) (ideal K t)
  rw [sup_idem, inf_idem] at sub
  have up {Λ} (p : 0 < Λ) (S) : Λ * tail K Λ S ≤ corank K S (ideal K t) + Λ * ‖t‖ := by grw [tail_le p S t]; exact le_of_eq (by field_simp)
  rw [div_add' _ _ _ q.ne', div_lt_iff₀ q] at lt
  linear_combination up p₀ V + up p₁ (A ∪ u • A) + sub + ‖t‖ * m + c₁ + c₂ + b + 2 * Λ * (n₁ + n₂ + b / Λ') + 2 * (1 + 2 * Λ / Λ') * lt + 4 * Λ ^ 2 / Λ' * norm_nonneg y

variable {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {M N W : I → Finset F} {u q : I → F}

theorem counter_concave (a : Apt (N ⊔ M) (single u)) (h : 𝓒.StableHullLe N M) (h' : 𝓒.StableHullLe N (single u * M)) (p₀ : 0 < Λ₀) (p₁ : 0 < Λ₁) (m : Λ₀ + Λ₁ = 2 * Λ) :
    Λ₀ * 𝓒.tail N Λ₀ + Λ₁ * 𝓒.tail (M ⊔ single u * M) Λ₁ ≤ 2 * (Λ * 𝓒.tail M Λ) := by
  have q : 0 < Λ := by linarith
  obtain ⟨P, κ, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := 𝓒.exists_reads [N, M ⊔ single u * M, M, single u * M, N ⊔ M, N ⊔ single u * M, single u]
  refine ge_of_tendsto (f := fun Λ' => 2 * (1 + 2 * Λ / Λ') * (Λ * 𝓒.tail M Λ))
    (by simpa using (((tendsto_id.const_div_atTop (2 * Λ)).const_add 1).const_mul 2).mul_const (Λ * 𝓒.tail M Λ)) ((eventually_gt_atTop 0).mono fun Λ' p => ?_)
  refine (Count.le_of_small (f := fun ε => 2 * (1 + 2 * Λ / Λ') * (Λ * (𝓒.tail M Λ + ε)) + (2 * Λ' + 4 * Λ) * ε) (fun ε e _ => ?_) (by fun_prop)).trans_eq (by simp)
  refine le_of_tendsto_of_tendsto (((r₁.tendsto p₀).const_mul _).add ((r₂.tendsto p₁).const_mul _)) (((((r₃.tendsto q).add_const _).const_mul _).const_mul _).add_const _) ?_
  filter_upwards [(r₅.tendsto p).eventually_lt ((r₃.tendsto p).add_const ε) (by linarith [h _ p]),
    (r₆.tendsto p).eventually_lt ((r₄.tendsto p).add_const ε) (by linarith [h' _ p])] with n h h'
  have z := r₁.pos n
  have s := (a.mul r₇.apart.symm).1 n
  simp only [Pi.sup_apply, Pi.mul_apply, single_apply, Finset.sup_eq_union, Finset.union_mul, mul_assoc {u n}] at h h' s ⊢
  simp only [Finset.singleton_mul] at h' ⊢
  convert div_le_div_of_nonneg_right (tail_concave (Λ := Λ * κ n) s (mul_pos p₀ z) (mul_pos p₁ z) (mul_pos p z) e (by linear_combination κ n * m) h h') z.le using 1 <;> field_simp

theorem tail_le_quot (t : Tendsto (‖q ·‖) 𝒰 (𝓝 r)) (p : 0 < Λ) (M) : 𝓒.tail M Λ ≤ 1 - r + 𝓒.tail (single q * M) Λ := by
  choose i k e using fun n => exists_exact (q n) 1
  choose w reg using fun n => OpField.regular (q n)
  grw [← 𝓒.tail_single_mul p w (single q * M)]
  refine 𝓒.tail_le_add p (y := i) ((t.const_sub 1).congr fun n => by simpa [sub_eq_iff_eq_add'] using (e n).symm) (.of_forall fun n => finsetSpan_le.2 fun s m => ?_)
  rw [← add_sub_cancel (w n * (q n * s)) s]
  exact Submodule.add_mem_sup (subset_span (Finset.mul_mem_mul (by simp) (Finset.mul_mem_mul (by simp) m))) ((k n _).2 (by simp [mul_sub, ← mul_assoc, reg]))

theorem le_quot [Serves K F] (big : ∀ Λ > 0, ∃ W, 1 ≤ 𝓒.tail W Λ) (h : 𝓒.StableHullLe M N) (q) : 𝓒.StableHullLe (single q * M) (single q * N) := fun Λ p => by
  obtain ⟨r, -, t⟩ := exists_tendsto_norm 𝒰 q
  choose i k e using fun n => exists_exact (q n) 1
  obtain ⟨W, w⟩ := big Λ p
  obtain ⟨g, a⟩ := exists_separatedFamilies_smul W (single i)
  have z n : ∀ s ∈ (single i * g • W) n, q n * s = 0 := Finset.forall_mem_image₂.2 fun _ m s _ => ((k n _).1 ⟨s, by rw [Finset.mem_singleton.1 m]⟩).2
  have lo := 𝓒.le_tail_mul p ((t.const_sub 1).congr fun n => by simpa [sub_eq_iff_eq_add'] using (e n).symm) a.symm
  rw [𝓒.tail_copy p, (𝓒.tail_le_one p W).antisymm w] at lo
  have mid : 𝓒.StableHullLe (single i * g • W ⊔ (M ⊔ N)) (single i * g • W ⊔ N) := (Counter.StableHullLe.of_le le_sup_left).sup ((h.sup (.of_le le_rfl)).trans (.of_le le_sup_right))
  have hi : 𝓒.tail (single q * (single i * g • W ⊔ N)) Λ ≤ 𝓒.tail (single q * N) Λ := 𝓒.tail_mono p <| .of_forall fun n => finsetSpan_le.2 <| Finset.forall_mem_image₂.2 fun _ m s o => by
    obtain o | o := Finset.mem_union.1 o
    exacts [by simp [Finset.mem_singleton.1 m, z n s o], subset_span (Finset.mul_mem_mul m o)]
  rw [← mul_sup']
  linarith [𝓒.tail_add_le p z (M ⊔ N), mid.tail_le p, tail_le_quot (𝓒 := 𝓒) t p (single i * g • W ⊔ N)]

variable (K) in
structure Blade (u : F) (N : ℕ) (e : K) (v b : F) : Prop where
  rank : ‖e‖ = (N + 1 : ℝ)⁻¹
  apart : u ⫫ emb K F e
  left : emb K F e * v = v
  span : sp K {v} = sp K ({emb K F e} * (Finset.range (N + 1)).image (u ^ ·))
  pencil : b ∈ sp K (1 ∪ {u})
  zero : v * b = 0
  exact {q : F} : q * b = 0 → ∃ a, a * v = q

theorem exists_blade (u : F) (N : ℕ) (S : Finset F) (h : Sep {u} S) : ∃ e v b, Blade K u N e v b ∧ Sep {v} S ∧ Sep {b} S := by
  obtain ⟨E, m, a⟩ := Skoda.exists_matrixUnits K (Fin (N + 1)) ((↑) : ↥(insert u S) → F)
  replace a {s} (o : s ∈ insert u S) i j : s ⫫ emb K F (E i j) := ((emb K F).apart (((a.apply ⟨s, o⟩).symm.apply i).apply j)).symm
  have mul i j k l : emb K F (E i j) * emb K F (E k l) = if j = k then emb K F (E i l) else 0 := by rw [← map_mul, m.mul]; split_ifs <;> simp
  have c i j (n : ℕ) := ((a (Finset.mem_insert_self ..) i j).commute.pow_left n).eq
  have row j l : (∑ i : Fin (N + 1), u ^ i.1 * emb K F (E 0 i)) * emb K F (E j l) = u ^ j.1 * emb K F (E 0 l) := by simp [Finset.sum_mul, mul_assoc, mul]
  have mem {T : Finset F} {x} (o : x ∈ T) i j : x * emb K F (E i j) ∈ sp K T := Submodule.smul_mem _ (MulOpposite.op (E i j)) (subset_span o)
  refine ⟨E 0 0, ∑ i : Fin (N + 1), u ^ i.1 * emb K F (E 0 i), ∑ i : Fin N, (emb K F (E i.succ i.succ) - emb K F (E i.castSucc i.succ) * u ^ 1),
    ⟨by simpa using m.rank 0 0, a (by simp) 0 0, by simp [Finset.mul_sum, c, ← mul_assoc, mul], le_antisymm (finsetSpan_le.2 ?_) (finsetSpan_le.2 ?_), ?_, ?_, fun {q} z => ⟨q * emb K F (E 0 0), ?_⟩⟩, ?_, ?_⟩
  · simp only [Finset.mem_singleton, forall_eq]
    refine sum_mem fun i _ => ?_
    convert mem (Finset.mul_mem_mul (Finset.mem_singleton_self (emb K F (E 0 0))) (Finset.mem_image_of_mem (u ^ ·) (Finset.mem_range.2 i.2))) 0 i using 1
    simp [← c, mul_assoc, mul]
  · refine Finset.forall_mem_image₂.2 fun _ o => Finset.forall_mem_image.2 fun i l => ?_
    rw [Finset.mem_singleton.1 o, ← c, ← row ⟨i, Finset.mem_range.1 l⟩]; exact mem (by simp) _ _
  · exact sum_mem fun i _ => sub_mem (by simpa using mem (T := 1 ∪ {u}) (x := 1) (by simp) _ _) (by rw [← c]; exact mem (by simp) _ _)
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_sub, ← mul_assoc, row, row, mul_assoc, ← c, ← mul_assoc, ← pow_add]; simp
  · have step (j : Fin N) : q * emb K F (E j.succ 0) = q * emb K F (E j.castSucc 0) * u ^ 1 := by
      have := congrArg (· * emb K F (E j.succ 0)) z
      simp only [← c, mul_assoc, Finset.sum_mul, sub_mul, mul] at this ⊢
      simpa [mul_sub, sub_eq_zero] using this
    have all (j) : q * emb K F (E j 0) = q * emb K F (E 0 0) * u ^ j.1 := by
      induction j using Fin.induction with
      | zero => simp
      | succ j e => rw [step, e, mul_assoc _ (u ^ _), ← pow_add]; rfl
    simp only [Finset.mul_sum, ← mul_assoc, ← all]
    simp [mul_assoc, mul, ← Finset.mul_sum, ← map_sum, m.sum]
  all_goals
    simp only [Volume.Sep, Finset.mem_singleton, forall_eq] at h ⊢
    intro s o
    have h' := h s o
    have e (i j : Fin (N + 1)) := (a (Finset.mem_insert_of_mem o) i j).symm
    refine Apart.sum fun _ _ => ?_
  exacts [h'.pow.mul (e _ _), (e _ _).sub ((e _ _).mul h'.pow)]

end FormsAsCovers.Blur.Long
