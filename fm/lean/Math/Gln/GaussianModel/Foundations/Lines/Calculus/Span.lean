import Gln.GaussianModel.Foundations.Lines.Calculus.Exactness

namespace GaussianFoundations.Lines
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {α : Type*} {R S T U : Set Λ} {i j : Λ}
  {X Y Z X' Y' V W C K C' K' : L}
include Λ

@[gcongr] theorem span_mono (m : K' ≤ K) (l : X ≤ Y) : span S K X ≤ span S K' Y :=
  sInf_le_sInf fun _ h => ⟨h.1, l.trans (h.2.trans (sup_le_sup_left m _))⟩
theorem lies_span_compl : Lies Sᶜ (span S K X) := lies_sInf fun _ h => h.1
theorem span_le (l : X ≤ Z ⊔ K) (hZ : Lies Sᶜ Z := by legs) : span S K X ≤ Z := sInf_le ⟨hZ, l⟩

private theorem span_spec (d : Disjoint R S) (hX : Lies (R ∪ S) X) (hK : Lies S K) : Lies R (span S K X) ∧ X ≤ span S K X ⊔ K ∧
    (∀ V Z, Lies (R ∪ S)ᶜ V → Lies Sᶜ Z → X ⊓ V ≤ Z ⊔ K → span S K X ⊓ V ≤ Z) ∧
    ∀ W ≤ span S K X, Lies R W → rank R W ≠ ∞ → ∀ η : ℝ≥0, 0 < η → ∃ C : ℝ≥0, ∀ {T} {V Z : L}, Disjoint (R ∪ S) T → Lies T V →
      Lies (R ∪ T) Z → excess (R ∪ T) (W ⊓ V) Z ≤ η * rank T V + C * excess (R ∪ S ∪ T) (X ⊓ V) (Z ⊔ K) := by
  obtain ⟨W, hW, l, h⟩ := Legs.exists_span d hX hK
  have k V Z (hV : Lies (R ∪ S)ᶜ V) (hZ : Lies Sᶜ Z) (m : X ⊓ V ≤ Z ⊔ K) : W ⊓ V ≤ Z := by
    refine le_of_inf_finRank R fun F f => le_of_inf_finRank (R ∪ S)ᶜ fun G g => le_trans (b := W ⊓ F ⊓ (V ⊓ G)) (by order) ?_
    replace f := f.inf_right hW; replace g := g.inf_right hV
    replace hZ : Lies (R ∪ (R ∪ S)ᶜ) Z := hZ.mono (by clear h; grind)
    refine le_of_excess_le_fun (R ∪ (R ∪ S)ᶜ) (· * rk (R ∪ S)ᶜ (V ⊓ G)) (eventually_nhdsWithin_of_forall fun η p => ?_)
      (hX := (f.1.mono Set.subset_union_left).inf (g.1.mono Set.subset_union_right))
    obtain ⟨C, c⟩ := h _ inf_le_left f.1 f.2 η.toNNReal (by simpa using p)
    refine (c disjoint_compl_right g.1 hZ).trans_eq ?_
    rw [Set.union_compl_self, excess_of_le .univ (le_trans (by order) m) (lies_univ _) (lies_univ _), mul_zero, add_zero,
      ENNReal.ofReal_mul (le_of_lt p), ofReal_rk _ _ g]
    rfl
  obtain rfl : span S K X = W := (span_le l (hW.mono d.subset_compl_right)).antisymm
    (le_sInf fun Z m => by simpa using k ⊤ Z lies_top m.1 (by simpa using m.2))
  exact ⟨hW, l, k, h⟩

theorem lies_span (hK : Lies S K) (hX : Lies (T ∪ S) X) : Lies T (span S K X) :=
  (span_spec (R := T \ S) (by legs) hX.mono hK).1.mono

macro_rules | `(tactic| lies_rule) => `(tactic| first | exact lies_span_compl | apply lies_span)

theorem le_span_sup (S : Set Λ) (K X : L) (hK : Lies S K := by legs) : X ≤ span S K X ⊔ K :=
  (span_spec disjoint_compl_left (lies_univ X).mono hK).2.1
theorem le_span (S : Set Λ) (X : L) : X ≤ span S ⊥ X := by simpa using le_span_sup S ⊥ X
theorem span_le_iff (hK : Lies S K := by legs) (hZ : Lies Sᶜ Z := by legs) : span S K X ≤ Z ↔ X ≤ Z ⊔ K :=
  ⟨fun l => (le_span_sup S K X).trans (sup_le_sup_right l K), fun l => span_le l⟩
theorem span_eq_bot (hK : Lies S K := by legs) : span S K X = ⊥ ↔ X ≤ K := by
  simpa using span_le_iff (X := X) hK lies_bot
@[simp] theorem span_bot : span S K (⊥ : L) = ⊥ := le_bot_iff.1 (span_le bot_le)
theorem span_sup_self : span S K (X ⊔ K) = span S K X := by simp [span]

theorem span_eq_of (h : ∀ Z, Lies Sᶜ Z → (X ≤ Z ⊔ K ↔ W ≤ Z)) (hW : Lies Sᶜ W := by legs) : span S K X = W :=
  (span_le ((h W hW).2 le_rfl)).antisymm (le_sInf fun Z m => (h Z m.1).1 m.2)

theorem span_sup (hK : Lies S K := by legs) : span S K (X ⊔ Y) = span S K X ⊔ span S K Y :=
  span_eq_of fun Z hZ => by simp only [sup_le_iff, span_le_iff hK hZ]
theorem span_iSup {X : ι → L} (hK : Lies S K := by legs) : span S K (⨆ n, X n) = ⨆ n, span S K (X n) :=
  span_eq_of fun Z hZ => by simp only [iSup_le_iff, span_le_iff hK hZ]
theorem span_prod (n : ¬V ≤ K) (hK : Lies S K := by legs) (hV : Lies S V := by legs) (hX : Lies Sᶜ X := by legs) :
    span S K (X ⊓ V) = X :=
  span_eq_of fun Z hZ => by rw [Exact.inf_le_sup_iff Sᶜ, or_iff_left n]
theorem span_of_lies (n : K ≠ ⊤) (hK : Lies S K := by legs) (hX : Lies Sᶜ X := by legs) : span S K X = X := by
  simpa using span_prod (V := ⊤) (by simpa) hK lies_top hX

theorem span_inf (T : Set Λ) (d : Disjoint S T := by legs) (hK : Lies S K := by legs) (hX : Lies Tᶜ X := by legs)
    (hV : Lies T V := by legs) : span S K (X ⊓ V) = span S K X ⊓ V := by
  refine span_eq_of fun Z hZ => ⟨(span_spec (R := (S ∪ T)ᶜ) (by legs) hX.mono hK).2.2.1 V Z hV.mono hZ, fun l => ?_⟩
  refine (inf_le_inf_right V (le_span_sup S K X)).trans ?_
  rw [inf_comm, Exact.inf_mixed Sᶜ, inf_comm]; exact sup_le_sup l inf_le_right

theorem span_proj (h : IsCompl C K') (hK : Lies S K := by legs) (hC : Lies Sᶜ C := by legs) (hK' : Lies Sᶜ K' := by legs) :
    span S K (proj C K' X) = proj C K' (span S K X) := span_eq_of fun Z hZ => by
  rw [proj_le_iff h, proj_le_iff h, span_le_iff, inf_comm, Exact.inf_mixed Sᶜ, sup_assoc, sup_comm _ K', Exact.sup_mixed Sᶜ hK' hC,
    h.symm.sup_eq_top, top_inf_eq, sup_assoc, inf_comm]

theorem span_bot_proj (h : IsCompl C K) (hC : Lies S C := by legs) (hK : Lies S K := by legs) :
    span S ⊥ (proj C K X) = span S K X := span_eq_of fun Z hZ => by
  rw [proj_le_iff h, span_le_iff, sup_bot_eq, sup_comm, inf_comm, Exact.sup_mixed S, h.symm.sup_eq_top, top_inf_eq, sup_comm]

theorem span_span (d : Disjoint S T := by legs) (hK : Lies S K := by legs) (hK' : Lies T K' := by legs) :
    span S K (span T K' X) = span (S ∪ T) (K ⊔ K') X :=
  (span_eq_of (fun Z hZ => by rw [span_le_iff, span_le_iff, sup_assoc]) (lies_span hK lies_span_compl.mono)).symm
theorem span_comm (d : Disjoint S T := by legs) (hK : Lies S K := by legs) (hK' : Lies T K' := by legs) :
    span S K (span T K' X) = span T K' (span S K X) := by rw [span_span, span_span, Set.union_comm, sup_comm]

theorem excess_le_span (R S U : Set Λ) (K Z : L) (l : X ≤ V) (d : Disjoint R S := by legs) (e : R ∪ S = U := by legs)
    (hX : Lies U X := by legs) (hV : Lies S V := by legs) (hK : Lies S K := by legs) (hZ : Lies R Z := by legs) :
    excess U X (Z ⊔ K) ≤ excess R (span S K X) Z * excess S V K := by
  rw [← excess_mul R S d e, ← excess_sup_self U (X := _ ⊓ _)]
  refine excess_mono U ((le_inf l (le_span_sup S K X)).trans ?_) le_rfl
  rw [sup_comm, Exact.inf_mixed S, inf_comm V (span ..)]; order

theorem corank_span_le (R S U : Set Λ) (K X Z V : L) (d : Disjoint R S := by legs) (e : R ∪ S = U := by legs)
    (hX : Lies U X := by legs) (hV : Lies S V := by legs) (hK : Lies S K := by legs) (hZ : Lies R Z := by legs) :
    excess R Z (span S K X) * excess S V K ≤ excess U (Z ⊓ V) (X ⊔ K) := by
  rw [← excess_mul R S d e]; exact excess_mono U le_rfl (sup_le (le_span_sup S K X) le_sup_right)

theorem span_approx (R : Set Λ) (l : W ≤ span S K X) {η : ℝ≥0} (p : 0 < η) (d : Disjoint R S := by legs)
    (hX : Lies (R ∪ S) X := by legs) (hK : Lies S K := by legs) (hW : FinRank R W := by legs) :
    ∃ C : ℝ≥0, ∀ {T} {V Z : L}, Disjoint (R ∪ S) T → Lies T V → Lies (R ∪ T) Z →
      excess (R ∪ T) (W ⊓ V) Z ≤ η * rank T V + C * excess (R ∪ S ∪ T) (X ⊓ V) (Z ⊔ K) :=
  (span_spec d hX hK).2.2.2 W l hW.1 hW.2 η p

theorem isGround_lies (T : Set Λ) : IsGround (Lies T : L → Prop) :=
  ⟨lies_sSup, lies_sInf, fun hK _ hX => lies_span hK hX.mono⟩

namespace Exact
variable (S)

theorem iInf_sup {X : ι → L} (hX : ∀ n, Lies S (X n) := by legs) (hV : Lies Sᶜ V := by legs) :
    (⨅ n, X n) ⊔ V = ⨅ n, X n ⊔ V :=
  le_antisymm (le_iInf fun n => sup_le_sup_right (iInf_le X n) V) ((span_le_iff hV).1 (le_iInf fun n => span_le (iInf_le _ n)))
theorem sup_iInf {X : ι → L} (hX : ∀ n, Lies S (X n) := by legs) (hV : Lies Sᶜ V := by legs) :
    V ⊔ ⨅ n, X n = ⨅ n, V ⊔ X n := by simpa only [sup_comm V] using iInf_sup S hX hV

end Exact
end GaussianFoundations.Lines
