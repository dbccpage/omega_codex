import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Existence
import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.BipartiteDeterminant
import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Existence
import Gln.Reciprocity.FontaineMazur.Zeros.Vanishing
import Gln.Reciprocity.FontaineMazur.Cover.Curve

namespace FontaineMazurTheory

open Cover Zeros TestAlgebra Finset

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {Q : Form K} {G : Ground Λ} {D : Pt K → ℝ}

theorem Zeros.bipartiteCount_nonneg (h : G.HasCurve V Q) {a : TestAlgebra K} {β α r : ℝ} {k : ℕ} (hβ : 0 < β)
    (ha : Bounded Q β β a.fn) (hr : r = k * deg a.fn) (pos : 0 < r) (large : 2 * k * β < α) (N : ℕ) :
    0 ≤ bipartiteCount (α * r) (Q.powerSum a.fn) k N := by
  obtain ⟨X, J, hX, hJ, apart, spare⟩ : ∃ X J : Finset (Option (Fin k ⊕ Fin (N + k))),
      #X = k ∧ #J = N + k ∧ Disjoint X J ∧ none ∉ X ∪ J :=
    ⟨univ.map (.trans .inl .some), univ.map (.trans .inr .some), by simp, by simp, by simp [disjoint_left], by simp⟩
  have out : ∀ j ∈ J, j ∉ X := fun _ h => apart.notMem_of_mem_right_finset h
  obtain ⟨t, ht, small⟩ := exists_pos_mul_lt one_pos (α + 4 * (#X + #J) * β)
  let M := bipartite X (t • a) (t • star a)
  have loop : ∀ j, M j j = 0 := bipartite_self _ _ _
  have symm : ∀ i j, M j i = star (M i j) := fun i j => by simp only [M, bipartite]; split_ifs <;> simp
  have edges : Edges Q (t * β) fun i j => (M i j).fn := by
    refine ⟨by positivity, fun i j => ?_, fun i j => congrArg fn (symm i j), fun j => congrArg fn (loop j)⟩
    have zero : Bounded Q (t * β) (t * β) 0 := .zero (by positivity) (by positivity)
    simp only [M, bipartite]
    split_ifs
    exacts [zero, ha.smul ht.le, ha.reflect.smul ht.le, zero]
  obtain ⟨χ, rank⟩ := exists_euler Q loop symm
  obtain ⟨Λ', G', ⟨C⟩⟩ := exists_curves h (Option (Fin k ⊕ Fin (N + k)))
  have key := C.rank_nonneg edges χ (α := t * α) (w := t * wt a.fn) apart spare
    (fun j hj l hl => by simp [M, bipartite, out j hj, out l hl]) (mul_nonneg ht.le (wt_nonneg ha.nonneg))
    (mul_le_mul_of_nonneg_left ha.wt_le ht.le) (fun j hj i hi => by simp [M, bipartite, out j hj, hi])
    (by rw [hX]; nlinarith) (by linarith)
  have factor : fixedFactor M (X ∪ J) (fun l => if l ∈ X then #J * (t * wt a.fn) + t * α else 0) =
      fun l => if l ∈ X then t / r * (α * r) else -(t * r) := by
    ext l
    rw [fixedFactor, sum_union apart]
    by_cases hl : l ∈ X
    · simp +contextual [M, bipartite, hl, out]; field_simp
    · simp +contextual [M, bipartite, hl, out, hX, hr]; ring
  rw [rank, factor, traceDet_bipartite (halfTrace_comm Q) (q := a * star a) (p := Q.powerSum a.fn) (k := k) (N := N)
    (by rw [smul_mul_smul_comm]; congr 1; field_simp) (fun m => (powerSum_fn a Q m).symm) (by simpa)
    (by rwa [union_sdiff_cancel_left apart]), ← mul_assoc] at key
  refine nonneg_of_mul_nonneg_right key ?_
  rw [bipartiteWeight, hJ, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg]
  positivity

theorem Ground.HasCurve.elementary_nonneg (h : G.HasCurve V Q) (hD : IsTest D) (k : ℕ) :
    0 ≤ Weil.elementary (Q.powerSum D) k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  obtain ⟨b, pos, lim⟩ := exists_divisors_tendsto Q (.mk D hD)
  refine ge_of_tendsto (Weil.tendsto_elementary (P := fun n => Q.powerSum (b n).fn) lim k) (pos.mono fun n ⟨nonneg, pos⟩ => ?_)
  obtain ⟨β, hβ, bound⟩ := exists_bounded (Q := Q) (fun D x hD hx => by simpa using h.choose_spec.sum_le_pairing hD hx ∅)
    ⟨(b n).isTest, nonneg⟩
  exact ge_of_tendsto' (tendsto_bipartiteCount ..) (bipartiteCount_nonneg h hβ bound rfl (by positivity) (lt_add_one _))

end FontaineMazurTheory
