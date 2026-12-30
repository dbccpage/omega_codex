import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Bipolar
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws

noncomputable section

namespace SteinbergRankThree.Lam.Dim

open GaussianFoundations Maass RankTwoForms Half Filter Topology Matrix MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H α : Type} [Leaf P] (J : Jets K P)

def IsTest (Ψ : (P → Bop K) → Bop K) (ψ : ∀ i, (P → Cl) → J.Idx i → Cl) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (z : α → P) (q : α → ∀ i, Matrix (J.Idx i) (J.Idx i) Cl), (∀ a, Ordinary (q a)) ∧
    (∀ s, Ψ s = ∑ a, ordOp K J.chart (q a) * s (z a)) ∧ ∀ i f, ψ i f = ∑ a, q a i *ᵥ J.jet i (z a) f

namespace IsTest

variable {J} {Φ Ψ : (P → Bop K) → Bop K} {φ ψ : ∀ i, (P → Cl) → J.Idx i → Cl} {Λ : σ → Set (P → Cl)} {s : P → Bop K}

variable (J) in
theorem jet (z) : IsTest J (· z) fun i => J.jet i z := ⟨Unit, inferInstance, fun _ => z, fun _ _ => 1, by simp [J.chart_one]⟩

theorem mul (h : IsTest J Ψ ψ) {p} (o : Ordinary p) : IsTest J (fun s => ordOp K J.chart p * Ψ s) fun i f => p i *ᵥ ψ i f := by
  obtain ⟨α, _, z, q, k, a, b⟩ := h
  exact ⟨α, ‹_›, z, fun a i => p i * q a i, fun a => o.mul (k a), by simp [a, ordOp_mul _ o (k _), Finset.mul_sum, mul_assoc], by simp [b, mulVec_sum]⟩

theorem sub (h : IsTest J Φ φ) (k : IsTest J Ψ ψ) : IsTest J (fun s => Φ s - Ψ s) fun i f => φ i f - ψ i f := by
  obtain ⟨α, _, z, q, o, a, b⟩ := h
  obtain ⟨β, _, y, p, k, c, d⟩ := k
  exact ⟨α ⊕ β, inferInstance, Sum.elim z y, Sum.elim q fun a i => -p a i, Sum.rec o fun a => (k a).neg, by simp [a, c, sub_eq_add_neg],
    by simp [b, d, sub_eq_add_neg, neg_mulVec]⟩

theorem sum {F : Finset α} {Ψ : α → _} {ψ : α → _} (h : ∀ a ∈ F, IsTest J (Ψ a) (ψ a)) :
    IsTest J (fun s => ∑ a ∈ F, Ψ a s) fun i f => ∑ a ∈ F, ψ a i f := by
  choose β _ z q o a b using fun a : F => h a a.2
  exact ⟨Σ a, β a, inferInstance, fun a => z a.1 a.2, fun a => q a.1 a.2, fun _ => o _ _,
    fun s => by simp only [Fintype.sum_sigma, ← a, ← F.sum_coe_sort], fun i f => by simp only [Fintype.sum_sigma, ← b, ← F.sum_coe_sort]⟩

theorem norm_le (h : IsTest J Ψ ψ) (m : J.In Λ s) {r : ℝ} (p : 0 ≤ r) (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ i, ‖ψ i f‖ ≤ r ^ σ.N i) : ‖Ψ s‖ ≤ r := by
  obtain ⟨α, _, z, q, o, a, b⟩ := h
  rw [a]
  refine (Spanned.comp (Λ' := fun i => (fun f a => J.jet i (z a) f) '' Λ i) m z (.of_forall ?_)).norm_le (fun a _ => o a) p ?_
  · rintro i _ ⟨f, m, rfl⟩; exact ⟨f, m, rfl⟩
  · simpa [b] using l

theorem eq (h : IsTest J Φ φ) (k : IsTest J Ψ ψ) (m : J.In Λ s) (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ i, φ i f = ψ i f) : Φ s = Ψ s := by
  simpa [sub_eq_zero] using (h.sub k).norm_le m le_rfl (l.mono fun i e f m => by simp [e f m])

end IsTest

open Classical in
def mask (D : ∀ i, Finset (α × J.Idx i)) (a : α) (i : σ) : Matrix (J.Idx i) (J.Idx i) Cl := diagonal fun u => if (a, u) ∈ D i then 1 else 0

@[fun_prop] theorem ordinary_mask (D) (a : α) : Ordinary (mask J D a) :=
  .of_int ⊥ fun i u v => by rw [mask, diagonal_apply]; split_ifs <;> simp

instance (i) : Nonempty (J.Idx i) := (J.exists_deg i (d := 0) (by simpa using σ.N_pos i)).nonempty

variable [TopologicalSpace H] [MeasureSpace H] (L : Cuts K P H) {Z : Set H}

def maskedSupportedOperators (Z : Set H) (D : ∀ i, Finset (α × L.Idx i)) : Submodule (Bop K)ᵐᵒᵖ (α → Bop K) :=
  .pi .univ fun a => .span _ {L.cut Z * ordOp K L.chart (mask L.toJets D a)}

theorem mem_maskedSupportedOperators {D} {x : α → Bop K} : x ∈ maskedSupportedOperators L Z D ↔ ∀ a, ∃ y, L.cut Z * ordOp K L.chart (mask L.toJets D a) * y = x a := by
  simp [maskedSupportedOperators, Submodule.mem_span_singleton]

theorem dim_maskedSupportedOperators [Fintype α] (m : MeasurableSet Z) (D : ∀ i, Finset (α × L.Idx i)) : ∃ d, dim (maskedSupportedOperators L Z D) = .ofReal d ∧
    Tendsto (fun i => L.unit * volume.real (Z ∩ L.window) * ((D i).card / σ.N i ^ Fintype.card (Var P))) σ.𝒰 (𝓝 d) := by
  classical
  have e (a) : (L.cut Z * ordOp K L.chart (mask L.toJets D a)).rank = (L.cut Z).rank * ordRank (mask L.toJets D a) := by
    rw [(L.on_cut Z).rank_mul (on_ordOp ..) L.disjoint, rank_ordOp _ (ordinary_mask ..), L.chart_one, Bop.rank_one, one_mul]
  have t (a) := tendsto_ordRank_of_regular (a := mask L.toJets D a) (b := fun _ => 1) (.of_forall fun _ => inferInstance)
    (.of_forall fun i => by simp +contextual [mask]) (ordinary_mask ..)
  refine ⟨_, ?_, ((L.rank_cut m).mul (tendsto_finsetSum .univ fun a _ => t a)).congr fun i => ?_⟩
  · simp only [maskedSupportedOperators, dim_pi, dim_span_op, Finset.mul_sum, ← e, ENNReal.ofReal_sum_of_nonneg fun _ _ => Bop.rank_nonneg _]
  · have : ∑ a, (mask L.toJets D a i).rank = (D i).card := by
      simp only [mask, rank_diagonal, Fintype.card_subtype, Finset.card_filter, ← Fintype.sum_prod_type']; simp
    have p : (Fintype.card (L.Idx i) : ℝ) ≠ 0 := by simp
    rw [← Finset.sum_div, ← Nat.cast_sum, this]; field_simp

theorem dim_maskedSupportedOperators_le [Fintype α] (m : MeasurableSet Z) {D : ∀ i, Finset (α × L.Idx i)} {r : ℝ}
    (h : ∀ᶠ i in σ.𝒰, (D i).card ≤ r * σ.N i ^ Fintype.card (Var P)) : dim (maskedSupportedOperators L Z D) ≤ .ofReal (L.unit * volume.real (Z ∩ L.window) * r) := by
  obtain ⟨d, e, t⟩ := dim_maskedSupportedOperators L m D
  refine e.trans_le (ENNReal.ofReal_le_ofReal (le_of_tendsto t (h.mono fun i h => ?_)))
  have := L.unit_pos
  have := σ.N_pos i
  gcongr; rwa [div_le_iff₀ (by positivity)]

end SteinbergRankThree.Lam.Dim
