import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Defs.Code

namespace SteinbergRankThree.Constants.Twists
open GaussianFoundations Filter Topology Function
variable {L : Lin} [World L] {P Q : Type} [Countable Q] [Infinite P]

theorem exists_labels (i : P ↪ Q) (s : Finset P) : ∃ σ : Q → P, Injective σ ∧ ∀ p ∈ s, σ (i p) = p := by
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat Q
  let e := s.finite_toSet.infinite_compl.natEmbedding
  have (q : Q) : ∃ p, p ∈ s ∧ i p = q ∨ p = e (c q) ∧ ∀ r ∈ s, i r ≠ q := by
    by_cases h : ∃ p ∈ s, i p = q
    exacts [h.imp fun _ => .inl, ⟨_, .inr ⟨rfl, by simpa using h⟩⟩]
  choose σ h using this
  have out (q) : (e (c q)).1 ∉ s := (e _).2
  have inj (q r) (k : (e (c q)).1 = e (c r)) : q = r := hc (e.injective (Subtype.ext k))
  exact ⟨σ, fun q r k => by have := h q; have := h r; have := out q; have := out r; have := inj q r; clear h out inj; grind,
    fun p m => (h (i p)).elim (fun k => i.injective k.2) fun k => (k.2 p m rfl).elim⟩

theorem exists_spare (i : P ↪ Q) (D : PrimeDivisors L P) (swaps : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (D' : PrimeDivisors L' Q), (Neutral : Class L').HasSwaps ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (p) (t : ℝ) (f : Mat ι κ) (X), lenAt (t • D'.div (i p)) f (φ X) = lenAt (t • D.div p) f X := by
  have := i.injective.countable
  obtain ⟨s, all⟩ := (atTop : Filter (Finset P)).exists_seq_tendsto
  choose σ inj eq using fun n => exists_labels i (s n)
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  choose V e using fun q => Λ.exists_div (fun n => D.div (σ n q)) (C := 1) (.of_forall fun n => by simp [abs_of_nonneg (D.div_nonneg _), D.divisorDegree_div])
  have inf (n) (U U' : L'.Div) : Λ.term n (U ⊓ U') = Λ.term n U ⊓ Λ.term n U' := by
    simpa [← neg_inf] using Λ.term_sup n (-U) (-U')
  refine ⟨L', ‹_›, Λ.emb, ⟨V, fun q => sup_eq_right.1 (Λ.div_ext fun n => ?_), fun q => ?_, fun {q r} d => Λ.div_ext fun n => ?_⟩,
    Λ.hasSwaps_neutral fun _ => swaps, fun p t f X => congrArg Neg.neg ?_⟩
  · rw [Λ.term_sup, map_zero, e, sup_eq_right.2 (D.div_nonneg _)]
  · exact tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [e, D.divisorDegree_div])
  · rw [inf, e, e, map_zero, D.div_inf ((inj n).ne d)]
  refine tendsto_nhds_unique (Λ.tendsto_vol _ (Λ.to_map _ (Λ.to_emb X))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Nat.hyperfilter_le_atTop (all.eventually_ge_atTop {p})] with n m
  rw [div_one]; congr 1; ext1 (_ | _) <;> simp [e, eq n p (by simpa using m)]

end SteinbergRankThree.Constants.Twists
