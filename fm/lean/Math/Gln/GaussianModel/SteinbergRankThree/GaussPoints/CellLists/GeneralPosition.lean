import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericPoints

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Fibre Function

variable {F : Lin} [Tensor F] [Complete F] {G : HaarGroup} [SmallTileData G] {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var}

namespace Question
variable (q : Question v)

def Fills (x : Fin q.n → P) : Prop := rk (q.T.space ⊓ univ.inf fun j => q.T.K (q.g • x j) (q.α j)) < q.δ

theorem exists_fills : ∃ x, q.Fills x := let ⟨x, h⟩ := q.fills; ⟨q.g⁻¹ • x, by simpa [Fills] using h⟩

theorem Fills.update {q : Question v} {x} (h : q.Fills x) (j) : ∀ᶠ y in S.generic, q.Fills (update x j y) := by
  set X := q.T.space ⊓ (univ.erase j).inf fun i => q.T.K (q.g • x i) (q.α i)
  have e (y : P) : (q.T.space ⊓ univ.inf fun i => q.T.K (q.g • Function.update x j y i) (q.α i)) = X ⊓ (q.T.K (q.g • y) (q.α j)).pow Unit := by
    conv_lhs => rw [← insert_erase (mem_univ j), inf_insert, update_self, inf_congr rfl fun i m => by rw [update_of_ne (ne_of_mem_erase m)]]
    simp only [pow_unit, X]; ac_rfl
  rw [Fills, ← update_eq_self j x, e] at h
  simp only [Fills, e]
  have m := S.isMeet_pow (q.fits j).toWide X
  exact (m.tendsto.comp (S.tendsto_smul_generic q.g)).eventually_lt_const ((ciInf_le m.bddBelow _).trans_lt h)

end Question

theorem exists_filling {s : Set P} (h : ∃ᶠ x in S.generic, x ∈ s) (t : Finset (Question v)) (I : Type) [Fintype I] :
    ∃ x : I → P, (∀ i, x i ∈ s) ∧ ∀ q ∈ t, ∀ f : Fin q.n ↪ I, q.Fills fun j => x (f j) := by
  classical
  choose x₀ fills using fun q : Question v => q.exists_fills
  suffices ∀ J : Finset I, ∃ x : I → P, (∀ i, x i ∈ s) ∧ ∀ q ∈ t, ∀ f : Fin q.n ↪ I, q.Fills fun j => if f j ∈ J then x (f j) else x₀ q j by
    simpa using this univ
  intro J
  induction J using Finset.induction with
  | empty => obtain ⟨y, m⟩ := h.exists; exact ⟨fun _ => y, fun _ => m, fun q _ _ => by simpa [Question.Fills] using fills q⟩
  | insert i J _ old =>
    obtain ⟨x, m, old⟩ := old
    have : ∀ᶠ y in S.generic, ∀ q ∈ t, ∀ f : Fin q.n ↪ I, q.Fills fun j => if f j ∈ insert i J then update x i y (f j) else x₀ q j := by
      refine t.eventually_all.2 fun q k => eventually_all.2 fun f => ?_
      by_cases e : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := e
        refine ((old q k f).update j).mono fun y h => ?_
        convert h using 2 with a
        by_cases e : a = j <;> simp [e]
      · exact .of_forall fun y => by simpa [not_exists.1 e] using old q k f
    obtain ⟨y, k, h⟩ := (h.and_eventually this).exists
    exact ⟨update x i y, fun a => by by_cases e : a = i <;> simp [e, k, m], h⟩

theorem card_wrong_le {I : Type} [Fintype I] {n : ℕ} {a : I → Fin n → ℝ} {b : ℝ} (h : ∀ f : Fin n ↪ I, b ≤ ∑ j, a (f j) j) :
    #{i | ∑ j, a i j < b} ≤ n := by
  obtain - | n := n
  · simp [show b ≤ 0 by simpa using h .ofIsEmpty]
  by_contra! l
  obtain ⟨f, m⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (n + 1)) ((Fintype.card_fin _).trans_le l.le)
  refine lt_irrefl (∑ _ : Fin (n + 1), b) ((sum_le_sum fun c _ => h ((Equiv.addRight c).toEmbedding.trans f)).trans_lt ?_)
  rw [sum_comm, sum_congr rfl fun j _ => show ∑ c, a (((Equiv.addRight c).toEmbedding.trans f) j) j = ∑ c, a (f c) j from
    Equiv.sum_comp (.addLeft j) fun c => a (f c) j, sum_comm]
  exact sum_lt_sum_of_nonempty univ_nonempty fun c _ => by simpa using m ⟨c, rfl⟩

variable (v) in
def Reduces {B : Fibre v.const} (x : P) (y : B.Rat) : Prop := ∀ T ψ (g : G), S.Fits T ψ → y.x (T.K (g • v.pt) ψ) = y.x (T.K (g • x) ψ)

theorem eventually_answers {s : Set P} (h : ∃ᶠ x in S.generic, x ∈ s) (r : ∀ x ∈ s, v.Rational x) (t : Finset (Question v)) (k : ℕ) :
    ∀ᶠ B in faithful v.const, ∀ y : s → B.Rat, (∀ x, Reduces v x.1 (y x)) → ∀ Y : Fin k → _, ∃ x, ∀ a, Answers t (y x).type (Y a) := by
  classical
  obtain ⟨x, m, fills⟩ := exists_filling h t (Fin (∑ q ∈ univ (α := Fin k) ×ˢ t, q.2.n + 1))
  have c (q : Question v) (i j) := (r _ (m i)).smul q.g q.T q.mem (q.α j)
  filter_upwards [t.eventually_all.2 fun q k => eventually_all.2 fun f =>
    (faithful_finsetInf univ (fun j => c q _ j) (v.const_space q.mem)).eventually_le_const (fills q k f)] with B keep points reduces Y
  let y (i) := points ⟨_, m i⟩
  have e (i) : Reduces v (x i) (y i) := reduces ⟨_, m i⟩
  have few (q) (k : q ∈ t) (Y) : #{i | ¬q.Holds (y i).type Y} ≤ q.n := by
    simp only [Question.Holds, not_le, Rat.type, e _ _ _ _ (q.fits _), (y _).const (c q _ _), ← lt_sub_iff_add_lt']
    exact card_wrong_le fun f => sub_le_iff_le_add'.2 ((rk_le_sum _ (q.sub_le Y)).trans (add_le_add (keep q k f) le_rfl))
  obtain ⟨i, -, good⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (s := (univ ×ˢ t).biUnion fun q => {i | ¬q.2.Holds (y i).type (Y q.1)})
    ((card_biUnion_le.trans (sum_le_sum fun q k => few q.2 (mem_product.1 k).2 _)).trans_lt (by simp))
  exact ⟨⟨_, m i⟩, by simpa using good⟩

end SteinbergRankThree.Gauss.Lists
