import Gln.GaussianModel.Ramanujan.Gaussian.CentredLimit
import Gln.GaussianModel.Ramanujan.Gaussian.CommutingOperators
import Gln.GaussianModel.Ramanujan.Gaussian.Complement

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois Maass MeasureTheory ProbabilityTheory Filter Topology Finset
open Maass.HardSubspace₂.Charges (mid d2_mid gap)
open scoped RealInnerProductSpace

structure IsEntropyBounded {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {Ω : Type} [Fintype Ω] (ε : ℝ) (y : Var Ω → GaussianFoundations.Flag α) : Prop where
  mean (P) : (y P).mean = 0
  far (P Q) : 2 * (P ⊔ Q).H - P.H - Q.H - ε ≤ d2 (y P) (y Q) ^ 2
  near {P Q} : P ≤ Q → d2 (y P) (y Q) ^ 2 ≤ Q.H - P.H + ε

def HasEntropyBoundedFlags (L : Lin) [Ranked L] : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω], ∀ ε > 0, ∃ y : Var Ω → GaussianFoundations.Flag (L.Sub Unit), IsEntropyBounded ε y

variable {L : Lin} {Ω E : Type} [Fintype Ω] [Fintype E]

structure IsBox [Ranked L] [Complete L] [DecidableEq E] (h : E → ℝ) (z : Finset E → GaussianFoundations.Flag (L.Sub Unit)) : Prop where
  mean (A) : (z A).mean = 0
  opposite (A) : z A + z Aᶜ = 0
  pair (A B) : (∑ k, h k) / 4 - (∑ k ∈ A ∪ B, h k - ∑ k ∈ A ∩ B, h k) / 2 ≤ (z A).pair (z B)

theorem IsBox.exists_linear [Ranked L] [Complete L] [DecidableEq E] {h : E → ℝ} {z : Finset E → GaussianFoundations.Flag (L.Sub Unit)} (b : IsBox h z)
    (p : ∀ k, 0 ≤ h k) {C : Class L} (cl : C.Closed) (m : ∀ A, (z A).In (C ·)) :
    ∃ q : (E → ℝ) → GaussianFoundations.Flag (L.Sub Unit), (∀ ξ, (q ξ).In (C ·)) ∧ (∀ ξ, (q ξ).mean = 0) ∧ (∀ ξ η, (q ξ).pair (q η) = ∑ k, h k * (ξ k * η k)) ∧
      ∀ A, q (fun k => if k ∈ A then 1 else 0) = z A + z univ ∧ q (fun k => if k ∈ A then -1 else 0) = z Aᶜ + z ∅ := by
  let T := ((WithLp.linearEquiv 2 ℝ (E → ℝ)).symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ fun k => √(h k)).rangeRestrict
  have inn ξ η : ⟪T ξ, T η⟫ = ∑ k, h k * (ξ k * η k) := sum_congr rfl fun k _ => by
    change √(h k) * η k * (√(h k) * ξ k) = _; linear_combination ξ k * η k * Real.mul_self_sqrt (p k)
  let c (A : Finset E) k : ℝ := if k ∈ A then 2⁻¹ else -2⁻¹
  have e : Euclid (T ∘ c) z := ⟨fun A => ⟨Aᶜ, (congrArg T (by ext; simp [c, neg_ite])).trans (T.map_neg _), b.opposite A⟩, fun A B => by
    refine (inn ..).trans_le (le_trans (le_of_eq ?_) (b.pair A B))
    rw [← sum_ite_mem_eq (A ∪ B), ← sum_ite_mem_eq (A ∩ B)]; simp only [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases k ∈ A <;> by_cases k ∈ B <;> simp [*, c] <;> ring⟩
  have s : Submodule.span ℝ (.range (T ∘ c)) = ⊤ := by
    suffices Submodule.span ℝ (.range c) = ⊤ by rw [Set.range_comp, Submodule.span_image, this, Submodule.map_top, LinearMap.range_rangeRestrict]
    refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ E)).2 fun k => ?_
    convert sub_mem (Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := c) {k})) (Submodule.subset_span ⟨∅, rfl⟩)
    ext j; by_cases j = k <;> norm_num [*, c]
  refine ⟨fun ξ => ofVector (T ∘ c) z (T ξ), fun _ => e.isIn s (isLat_class C) (cl _) m _, fun _ => e.mean s b.mean _,
    fun _ _ => (e.pair_eq s _ _).trans (inn ..), fun A => ?_⟩
  have add A B : z A + z B = ofVector (T ∘ c) z (T (c A + c B)) := by rw [T.map_add, e.add s]; exact (congrArg₂ _ (e.single s A) (e.single s B)).symm
  simp only [add]
  constructor <;> congr 2 <;> ext k <;> by_cases m : k ∈ A <;> norm_num [m, c]

theorem exists_limit {f : ℕ → ℝ} {C : ℝ} (h : ∀ n, f n ∈ Set.Icc 0 C) : ∃ a, Tendsto f (hyperfilter ℕ) (𝓝 a) :=
  let ⟨a, _, t⟩ := isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (tendsto_principal.2 (.of_forall h)); ⟨a, t⟩

variable (Ω) in
theorem exists_corners [Tensor L] [Complete L] [IsRich L] [Nonempty Ω] (H : HasEntropyBoundedFlags L) :
    ∃ z : Set (Inc Ω) → GaussianFoundations.Flag ((Star (Star L)).Sub Unit), (∀ {A B P} C, Builds A P → Builds B P → z (C ∪ A) = z (C ∪ B)) ∧
      ∀ {E : Type} [Fintype E] [DecidableEq E] {e : E → Inc Ω}, IsFrame e ⊤ → IsBox (e · |>.H) fun A => z (e '' A) := by
  choose R r t using fun e : Inc Ω => Var.exists_complements (le_sup_left : e.1 ≤ e.1 ⊔ e.2)
  choose Y ent using fun M => H (Fin M → Ω) 1 one_pos
  let Q M (A : Set (Inc Ω)) := ⨆ e ∈ A, R e M
  have built M {A P} (h : Builds A P) : Q M A = P.pow M := h.iSup_eq (r · M)
  have un M A B : Q M (A ∪ B) = Q M A ⊔ Q M B := _root_.iSup_union
  let w (M : ℕ) P := (√M)⁻¹ • Y M P
  have dw M P Q : d2 (w M P) (w M Q) ^ 2 = d2 (Y M P) (Y M Q) ^ 2 / M := by rw [d2_smul _ _ (by positivity), mul_pow]; simp [inv_mul_eq_div]
  have mw M P : (w M P).mean = 0 := by rw [mean_smul _ (by positivity), (ent M).mean, mul_zero]
  let y M : Option (Set (Inc Ω)) → _ := (·.elim (mid (w M ⊥) (w M ⊤)) fun A => w M (Q M A))
  have bw M P : d2 (w M P) (w M ⊤) ^ 2 ≤ (⊤ : Var Ω).H + 1 := by
    have h := (⊤ : Var Ω).H_nonneg
    obtain rfl | p := M.eq_zero_or_pos
    · rw [dw]; simp; linarith
    have := Var.H_pow M (⊤ : Var Ω)
    rw [Var.pow_top] at this; rw [dw, div_le_iff₀ (by positivity)]; linarith [(ent M).near (le_top (a := P)), P.H_nonneg, Nat.one_le_cast (α := ℝ).2 p]
  have b M i : d2 (y M i) (w M ⊤) ≤ √((⊤ : Var Ω).H + 1) := Real.le_sqrt_of_sq_le <| by
    obtain _ | A := i
    · exact (d2_mid ..).trans (by unfold gap; linarith [bw M ⊥, bw M ⊤, sq_nonneg (d2 (w M ⊥) (w M ⊤))])
    · exact bw ..
  choose D lim using fun i j => exists_limit (f := fun M => d2 (y M i) (y M j)) fun M =>
    ⟨d2_nonneg .., (d2_triangle _ (w M ⊤) _).trans (add_le_add (b M i) ((d2_comm ..).trans_le (b M j)))⟩
  have := Fintype.ofFinite (Set (Inc Ω))
  obtain ⟨z, one, two⟩ := exists_centred (y := y) (by rintro M (_ | _) <;> simp [y, mid, mean_smul, mw]) lim none
  refine ⟨fun A => z (some A), fun {A B P} C a b => ?_, fun {E} _ _ e f => ?_⟩
  · have := (two (some (C ∪ A)) (some (C ∪ B))).1
    rw [tendsto_nhds_unique (b := 0) (lim _ _) (by simp [y, un, built _ a, built _ b])] at this; simpa using this
  let h (A : Finset E) := ∑ k ∈ A, (e k).H
  have full M : Q M (e '' ↑(univ : Finset E)) = ⊤ := by simpa using built M f.builds
  have sub M (A : Finset E) : (Q M (e '' A)).H ≤ ∑ k ∈ A, (R (e k) M).H := by
    simpa only [Q, iSup_image, Finset.sup_eq_iSup, mem_coe] using Var.H_finsetSup_le A (fun k => R (e k) M)
  have tQ (A : Finset E) : Tendsto (fun M => (Q M (e '' A)).H / M) (hyperfilter ℕ) (𝓝 (h A)) := by
    have s A : Tendsto (fun M => ∑ k ∈ A, (R (e k) M).H / M) atTop (𝓝 (h A)) := tendsto_finsetSum _ fun _ _ => t _
    have l := (s Aᶜ).const_sub (⊤ : Var Ω).H
    rw [show (⊤ : Var Ω).H - h Aᶜ = h A from sub_eq_of_eq_add (f.sum.symm.trans (sum_add_sum_compl ..).symm)] at l
    refine (l.squeeze' (s A) ((eventually_gt_atTop 0).mono fun M p => ?_) (.of_forall fun M => by grw [← sum_div, sub])).mono_left Nat.hyperfilter_le_atTop
    have := Var.H_sup_le (Q M (e '' A)) (Q M (e '' ↑Aᶜ))
    rw [← un, ← Set.image_union, ← coe_union, union_compl, full, ← Var.pow_top, Var.H_pow] at this
    rw [← sum_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith [sub M Aᶜ]
  let ι (A : Finset E) := some (e '' A)
  have small := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have far A B : 2 * h (A ∪ B) - h A - h B - 0 ≤ D (ι A) (ι B) ^ 2 :=
    le_of_tendsto_of_tendsto' (((((tQ _).const_mul 2).sub (tQ A)).sub (tQ B)).sub small) ((lim _ _).pow 2) fun M => by
      simp only [y, ι, Option.elim, dw, ← mul_div_assoc, ← sub_div, coe_union, Set.image_union, un]; grw [(ent M).far]
  have near {A B} (l : A ⊆ B) : D (ι A) (ι B) ^ 2 ≤ h B - h A + 0 :=
    le_of_tendsto_of_tendsto' ((lim _ _).pow 2) (((tQ B).sub (tQ A)).add small) fun M => by
      simp only [y, ι, Option.elim, dw, ← add_div, ← sub_div]
      exact div_le_div_of_nonneg_right ((ent M).near (biSup_mono (Set.image_mono l))) (by positivity)
  have symm i j : D i j = D j i := tendsto_nhds_unique (lim i j) ((lim j i).congr fun _ => d2_comm ..)
  have side A B : D (ι A) (ι B) ^ 2 ≤ h (A ∪ B) - h (A ∩ B) := by
    have q := le_of_tendsto_of_tendsto' (((lim _ _).pow 2).add ((lim _ _).pow 2)) (((((lim _ _).pow 2).add ((lim _ _).pow 2)).add ((lim _ _).pow 2)).add ((lim _ _).pow 2))
      fun M => quadrilateral (y M (ι (A ∩ B))) (y M (ι A)) (y M (ι (A ∪ B))) (y M (ι B))
    have k := far (A ∩ B) (A ∪ B)
    rw [union_eq_right.2 inter_subset_union] at k; rw [symm (ι (A ∪ B)), symm (ι B) (ι (A ∩ B))] at q
    linarith [@near (A ∩ B) A (by simp), @near (A ∩ B) B (by simp), @near A (A ∪ B) (by simp), @near B (A ∪ B) (by simp)]
  have long A : h univ ≤ D (ι A) (ι Aᶜ) ^ 2 := by
    have := far A Aᶜ; rw [union_compl] at this; linarith [show h A + h Aᶜ = h univ from sum_add_sum_compl ..]
  have h0 : h ∅ = 0 := sum_empty
  have radius A : D (ι A) none ^ 2 ≤ h univ / 4 := by
    have q := le_of_tendsto_of_tendsto' ((lim none (ι A)).pow 2)
      (((((lim (ι ∅) (ι A)).pow 2).add ((lim (ι univ) (ι A)).pow 2)).div_const 2).sub (((lim (ι ∅) (ι univ)).pow 2).div_const 4)) fun M => by
        simp only [y, ι, Option.elim, full, coe_empty, Set.image_empty, built M .empty, Var.pow_bot]; exact d2_mid ..
    rw [symm none, symm (ι univ)] at q; linarith [near (empty_subset A), near (subset_univ A), compl_empty (α := E) ▸ long ∅]
  have opp A : z (ι A) + z (ι Aᶜ) = 0 := (two _ _).2 (by linarith [radius A, radius Aᶜ, long A])
  have norm A : h univ / 4 ≤ ‖z (ι A)‖ ^ 2 := by
    have q := le_of_tendsto_of_tendsto' ((lim (ι A) (ι Aᶜ)).pow 2) (((lim (ι A) none).add (lim none (ι Aᶜ))).pow 2) fun M =>
      pow_le_pow_left₀ (d2_nonneg ..) (d2_triangle ..) 2
    rw [symm none] at q; linarith [(one (ι A)).2, radius Aᶜ, long A, sq_nonneg (D (ι A) none - D (ι Aᶜ) none)]
  refine ⟨fun A => ?_, opp, fun A B => ?_⟩
  · change (z (ι A)).mean = 0; linarith [mean_opposite (opp A), (one (ι A)).1, (one (ι Aᶜ)).1]
  · change h univ / 4 - (h _ - h _) / 2 ≤ (z (ι A)).pair (z (ι B))
    linarith [norm A, norm B, side A B, (two (ι A) (ι B)).1, d2_sq (z (ι A)) (z (ι B))]

variable (L Ω) in
structure Cubes [Ranked L] where
  pos : Set (Inc Ω) → GaussianFoundations.Flag (L.Sub Unit)
  neg : Set (Inc Ω) → GaussianFoundations.Flag (L.Sub Unit)
  congr {A B P} (C) : Builds A P → Builds B P → pos (C ∪ A) = pos (C ∪ B) ∧ neg (C ∪ A) = neg (C ∪ B)
  grading {E : Type} [Fintype E] {e : E → Inc Ω} : IsFrame e ⊤ → ∃ u : Label L (E → ℝ), u.law = normal (e · |>.H) ∧
    ∀ A : Finset E, HasWeight u (pos (e '' A)) (∑ k ∈ A, · k) ∧ HasWeight u (neg (e '' (↑A)ᶜ)) (-∑ k ∈ A, · k)

variable (Ω) in
theorem nonempty_cubes [Tensor L] [Complete L] [IsRich L] [Nonempty Ω] (H : HasEntropyBoundedFlags L) : Nonempty (Cubes (Star (Star (Star L))) Ω) := by
  classical
  obtain ⟨z, congr, box⟩ := exists_corners Ω H
  obtain ⟨S, c, o⟩ := exists_sites z
  obtain ⟨G, zero, g⟩ := exists_gaussian (Star (Star L)) c
  refine ⟨fun A => G (z A + z {(⊥, ⊤)}), fun A => G (z A + z ∅), fun C a b => by simp [congr C a b], fun {E} _ e f => ?_⟩
  obtain ⟨q, o, m, pair, corner⟩ := (box f).exists_linear (fun _ => Inc.H_nonneg _) (On.closed S) fun _ => o _
  have one ξ := g _ 0 (o ξ) (isLat_class _).zero (m ξ) mean_zero
  have norm ξ : ‖G (q ξ)‖ = ‖q ξ‖ := by simpa [zero] using (moments_of_diff (d2_nonneg ..) (one ξ)).2
  obtain ⟨add, smul⟩ := linear_of_pair (q := fun ξ => G (q ξ)) (Matrix.toLinearMap₂' ℝ (.diagonal (e · |>.H))) fun ξ η => by
    have := congrArg (· ^ 2) (moments_of_diff (d2_nonneg ..) (g _ _ (o ξ) (o η) (m ξ) (m η))).2
    simp only [d2_sq, norm] at this
    refine Eq.trans (by linarith) ((pair ξ η).trans ?_)
    simp [Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec_diagonal, mul_left_comm]
  obtain ⟨u, w⟩ := exists_grading add smul
  refine ⟨u, law_eq_normal w (fun _ => Inc.H_nonneg _) fun ξ => ?_, fun A => ⟨?_, ?_⟩⟩
  · have := one ξ
    rw [zero, diff_zero, d2_zero, ← Flag.pair_self, pair] at this; simpa only [sq] using this
  · have := congr ∅ f.builds (.single ⊤)
    simp only [Set.empty_union] at this
    simpa [(corner A).1, dotProduct, this] using w fun k => if k ∈ A then 1 else 0
  · simpa [(corner A).2, dotProduct] using w fun k => if k ∈ A then -1 else 0

end RamanujanBound.Gauss
