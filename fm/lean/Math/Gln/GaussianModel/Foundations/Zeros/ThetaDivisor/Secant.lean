import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.RankOneFactors

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {A B M X : L.Sub Unit} {c l : ℕ} {J : Finset ℕ} {w w' : ℕ → ℝ}

theorem PointEnsembleRules.Γ_sup (P : PointEnsembleRules L T) {R} {v : ℝ} (p : 0 < v) (a : P.Alg A) (b : Bdl A) (k : P.Const M) (oA : On R A) (fA : On (P.S c)ᶜ A)
    (oM : On (P.S c ∪ R)ᶜ M) : P.Γ c v A ⊔ M = P.Γ c v (A ⊔ M) := by
  have fM : On (P.S c)ᶜ M := On.mono oM (by simp)
  have m := P.const_alg k; have n := P.const_neutral k
  refine eq_of_le_of_rk_le (sup_le (P.Γ_mono _ _ a (P.Alg.sup a m) le_sup_left)
    ((P.Γ_const v k fM).ge.trans (P.Γ_mono _ _ m (P.Alg.sup a m) le_sup_right))) (le_of_mul_le_mul_left ?_ p)
  have i : Indep A M := On.indep_compl (On.inr oA) oM
  have e : M.pow Unit = M := by ext x; simp
  have x := ((adds_sup_pow (isSubbundlePair_bot b) n.1).alike_left n (Class.top _)).h0_eq v
  have y := h0_subadd (isSubbundlePair_bot n.1) ⟨n.1, Bdl.sup b n.1, le_sup_right⟩ v
  rw [e, bot_sup_eq] at x
  rw [x, h0_neutral (Class.bot _) n bot_le, max_eq_left p.le, ← P.rk_Γ p a fA] at y
  rw [P.rk_Γ p (P.Alg.sup a m) (Class.sup _ fA fM), (On.indep_compl (P.on_Γ c v a oA) oM).rk_sup]
  simp [rk_bot] at y; linarith

structure Leaves (L : Lin) [World L] (T : Tr Z) extends PointEnsembleRules L T where
  C : Finset ℕ
  f : Test Z
  (width m m' : ℝ)
  nonneg : 0 ≤ f
  fits : T.Fits f m m'
  small : C.card * m < width

namespace Leaves
variable (P : Leaves L T)

def span (J : Finset ℕ) : L.Sub Unit := J.sup fun j => P.K j P.width P.f

def sec (o : Option ℕ) (w : ℕ → ℝ) (c : ℕ) (A : L.Sub Unit) : L.Sub Unit := if some c = o then A else P.Γ c (w c) A

def N (o : Option ℕ) (w : ℕ → ℝ) (J : Finset ℕ) : L.Sub Unit :=
  (J.finsupp fun _ => P.C).inf fun p => P.C.sup fun c => P.sec o w c (P.span {j ∈ J | p j = c})

theorem alg_span (J) : P.Alg (P.span J) := Class.finsetSup _ fun _ _ => P.alg_K ..
theorem bdl_secant_span (J) : Bdl (P.span J) := Class.finsetSup _ fun _ _ => P.bdl_K _ _ P.nonneg
theorem free_span (h : c ∉ J) : On (P.S c)ᶜ (P.span J) := Class.finsetSup _ fun _ _ => P.free_K (by grind) ..

theorem on_span (J) : On (⋃ j ∈ J, P.S j) (P.span J) :=
  Class.finsetSup _ fun j h => On.mono (P.on_K ..) (Set.subset_iUnion₂ (s := fun j _ => P.S j) j h)

theorem mem_N (Q : Class L) {o} (h : ∀ t ⊆ J, Q (P.span t)) (k : ∀ t ⊆ J, ∀ c ∈ P.C, some c ≠ o → Q (P.Γ c (w c) (P.span t))) : Q (P.N o w J) :=
  Q.finsetInf fun _ _ => Q.finsetSup fun c hc => by rw [sec]; split; exacts [h _ (filter_subset ..), k _ (filter_subset ..) c hc ‹_›]

theorem alg_N (o w J) : P.Alg (P.N o w J) := P.mem_N _ (fun _ _ => P.alg_span _) fun _ _ _ _ _ => P.const_alg (P.const_Γ ..)
theorem isBundle_layer (o w J) : Bdl (P.N o w J) := P.mem_N _ (fun _ _ => P.bdl_secant_span _) fun _ _ _ _ _ => (P.const_neutral (P.const_Γ ..)).1

theorem free_N (w) (h : l ∉ J) (k : l ∈ P.C → l = c) : On (P.S l)ᶜ (P.N c w J) :=
  P.mem_N _ (fun _ _ => P.free_span (by grind)) fun _ _ _ _ _ => P.free_Γ (by grind) _ (P.alg_span _) (P.free_span (by grind))

theorem sec_mono (o w c) {J'} (h : J ⊆ J') : P.sec o w c (P.span J) ≤ P.sec o w c (P.span J') := by
  unfold sec; split; exacts [sup_mono h, P.Γ_mono _ _ (P.alg_span _) (P.alg_span _) (sup_mono h)]

@[simp] theorem N_empty (o w) : P.N o w ∅ = ⊥ :=
  le_bot_iff.1 ((inf_le (b := 0) (by simp [mem_finsupp_iff])).trans (by simp [sec, span]))

theorem N_le_insert (o w) (h : l ∉ J) : P.N o w J ≤ P.N o w (insert l J) := Finset.le_inf fun p hp =>
  (inf_le (b := p.erase l) (by simp only [mem_finsupp_iff, Finsupp.support_erase, Finsupp.erase_apply] at *; grind)).trans
    (sup_mono_fun fun c _ => P.sec_mono _ _ _ fun j => by simp only [mem_filter, Finsupp.erase_apply]; grind)

theorem N_insert_le (w) (hc : c ∈ P.C) (h : l ∉ J) (k : l ∉ P.C) : P.N c w (insert l J) ≤ P.K l P.width P.f ⊔ P.N c w J := by
  refine le_sup_finsetInf (fun p _ => (On.indep_compl (P.on_K ..) (Class.finsetSup _ fun i hi => ?_)).symm) fun p hp => ?_
  · have o := P.free_span (J := {j ∈ J | p j = i}) (c := l) (by simp [h])
    rw [sec]; split; exacts [o, P.free_Γ (by grind) _ (P.alg_span _) o]
  refine (inf_le (b := p.update l c) ?_).trans (Finset.sup_le fun i hi => le_trans ?_ (sup_le_sup_left (le_sup hi) _))
  · simp only [mem_finsupp_iff, subset_iff, Finsupp.mem_support_iff, Finsupp.coe_update] at *; grind
  by_cases e : i = c
  · simp only [sec, e, ↓reduceIte]
    exact (sup_mono (s₂ := insert l _) fun j => by simp only [mem_filter, mem_insert, Finsupp.coe_update]; grind).trans_eq sup_insert
  · exact le_sup_of_le_right (P.sec_mono _ _ _ fun j => by simp only [mem_filter, Finsupp.coe_update]; grind)

theorem le_N_insert {o} (J) (h : ∀ c ∈ P.C, X ≤ P.sec o w c (P.K l P.width P.f)) : X ≤ P.N o w (insert l J) := Finset.le_inf fun p hp =>
  have m := (mem_finsupp_iff.1 hp).2 l (by simp)
  le_sup_of_le m (le_trans (by simpa [span] using h _ m) (P.sec_mono (J := {l}) _ _ _ (by simp)))

theorem N_eq_Γ (hc : c ∈ P.C) (d : ∀ j ∈ J, j ∉ P.C) (pos : 0 < w' c) (e : ∀ i ≠ c, w' i = w i) : P.N none w' J = P.Γ c (w' c) (P.N c w J) := by
  rw [N, N, P.Γ_finsetInf _ _ fun _ _ => Class.finsetSup _ fun _ _ => by rw [sec]; split; exacts [P.alg_span _, P.const_alg (P.const_Γ ..)]]
  refine inf_congr rfl fun p _ => ?_
  rw [← insert_erase hc, sup_insert, sup_insert]
  refine Eq.trans (congrArg₂ _ (by simp [sec]) (sup_congr rfl (by simp +contextual [sec, e]))) ((P.Γ_sup (c := c)
    (M := (P.C.erase c).sup fun i => P.Γ i (w i) (P.span {j ∈ J | p j = i})) pos (P.alg_span {j ∈ J | p j = c}) (P.bdl_secant_span _)
    (Class.finsetSup _ fun _ _ => P.const_Γ ..) (P.on_span _) (P.free_span (by grind))
    (Class.finsetSup _ fun i hi => On.compl (P.on_Γ _ _ (P.alg_span _) (P.on_span _)) ?_)).trans
    (congrArg _ (congrArg₂ _ (by simp [sec]) (sup_congr rfl (by simp +contextual [sec])))))
  simp only [← set_biUnion_insert, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  exact fun _ _ _ _ => P.disjoint (by grind)

end Leaves
end GaussianFoundations.Zeros.ThetaDivisorTraces
