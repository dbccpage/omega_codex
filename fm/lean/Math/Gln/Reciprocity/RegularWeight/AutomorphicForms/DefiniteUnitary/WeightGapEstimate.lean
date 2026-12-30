import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Units.Equiv
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AbstractSeparation
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section
open Filter Topology
noncomputable section
namespace NonPolarizableAndCovers.WeightGapRealEstimate

theorem gapEx (c Q : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hQ0 : 0 < Q) (N : ℕ) (ν : Fin N → ℝ) (hν : ∀ j, 0 < ν j) :
    ∃ g : ℕ, ∀ i j, c ^ (g : ℤ) < ν i / ν j * Q ^ (N : ℤ) := by
  have ht : Tendsto (fun g : ℕ => c ^ g) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1
  have ev : ∀ᶠ g : ℕ in atTop, ∀ ij : Fin N × Fin N, c ^ g < ν ij.1 / ν ij.2 * Q ^ (N : ℤ) :=
    Filter.eventually_all.2 fun ij =>
      (tendsto_order.1 ht).2 _ (mul_pos (div_pos (hν _) (hν _)) (zpow_pos hQ0 _))
  obtain ⟨g, hg⟩ := ev.exists
  exact ⟨g, fun i j => by rw [zpow_natCast]; exact hg (i, j)⟩

theorem sepNe (c Q : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hQ0 : 0 < Q) (hQ1 : Q < 1) (N : ℕ) (ν : Fin N → ℝ)
    (hν : ∀ j, 0 < ν j) (g : ℕ) (hg : ∀ i j, c ^ (g : ℤ) < ν i / ν j * Q ^ (N : ℤ)) (i j : Fin N) (m D : ℤ)
    (hm1 : -(N : ℤ) ≤ m) (hm2 : m ≤ N)
    (hD : (i < j → (g : ℤ) ≤ D) ∧ (j < i → D ≤ -(g : ℤ)) ∧ (i = j → D = 0 ∧ m = 1)) :
    ν i ≠ Q ^ m * c ^ D * ν j := by
  intro h
  have qn := (zpow_pos hQ0 (N : ℤ)).ne'
  have vj := (hν j).ne'
  have vi := (hν i).ne'
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 : Q ^ m ≤ Q ^ (-(N : ℤ)) := zpow_le_zpow_right_of_le_one₀ hQ0 hQ1.le hm1
    have h2 : c ^ D ≤ c ^ (g : ℤ) := zpow_le_zpow_right_of_le_one₀ hc0 hc1.le (hD.1 hij)
    have h3 := hg i j
    have : Q ^ m * c ^ D * ν j < ν i := by
      calc Q ^ m * c ^ D * ν j ≤ Q ^ (-(N : ℤ)) * c ^ (g : ℤ) * ν j := by
            have := zpow_pos hQ0 m
            have := zpow_pos hc0 (g : ℤ)
            have := zpow_pos hc0 D
            have := zpow_pos hQ0 (-(N : ℤ))
            have := hν j
            gcongr
        _ < Q ^ (-(N : ℤ)) * (ν i / ν j * Q ^ (N : ℤ)) * ν j := by
            have := zpow_pos hQ0 (-(N : ℤ))
            have := hν j
            gcongr
        _ = ν i := by rw [zpow_neg]; field_simp
    linarith
  · subst hij
    obtain ⟨D0, m1⟩ := hD.2.2 rfl
    rw [D0, m1, zpow_one, zpow_zero, mul_one] at h
    nlinarith [mul_pos (sub_pos.2 hQ1) (hν i)]
  · have h1 : Q ^ (N : ℤ) ≤ Q ^ m := zpow_le_zpow_right_of_le_one₀ hQ0 hQ1.le hm2
    have h2 : 1 ≤ c ^ D * c ^ (g : ℤ) := by
      rw [← zpow_add₀ hc0.ne']
      have := zpow_le_zpow_right_of_le_one₀ hc0 hc1.le (show D + g ≤ 0 by have := hD.2.1 hij; omega)
      simpa using this
    have h3 := hg j i
    have h4 : c ^ (g : ℤ) * ν i < Q ^ (N : ℤ) * ν j := by
      have := mul_lt_mul_of_pos_right h3 (hν i)
      have e : ν j / ν i * Q ^ (N : ℤ) * ν i = Q ^ (N : ℤ) * ν j := by field_simp
      rw [e] at this
      linarith
    have h5 : Q ^ (N : ℤ) ≤ Q ^ m * (c ^ D * c ^ (g : ℤ)) :=
      h1.trans (le_mul_of_one_le_right (zpow_pos hQ0 m).le h2)
    have h6 : c ^ (g : ℤ) * ν i = Q ^ m * (c ^ D * c ^ (g : ℤ)) * ν j := by rw [h]; ring
    have h7 := mul_le_mul_of_nonneg_right h5 (hν j).le
    linarith

end NonPolarizableAndCovers.WeightGapRealEstimate
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.WeightAverage

theorem avg {G X : Type} [Group G] [Fintype G] [DecidableEq X] (e : G → X) (T : Finset X)
    (hT : ∀ τ ∈ T, ∃ g, e g = τ) (hT' : ∀ g, e g ∈ T) (hc : ∀ g h h', e h = e h' → e (g * h) = e (g * h'))
    (l : X → ℤ) : (T.card : ℤ) * ∑ g, l (e g) = (Fintype.card G : ℤ) * ∑ τ ∈ T, l τ := by
  choose! s hs using hT
  have h1 : ∀ τ ∈ T, ∑ g, l (e (g * s τ)) = ∑ g, l (e g) := fun τ _ =>
    Fintype.sum_equiv (Equiv.mulRight (s τ)) _ _ (fun g => rfl)
  have h2 : ∀ g : G, ∑ τ ∈ T, l (e (g * s τ)) = ∑ τ ∈ T, l τ := fun g => by
    refine Finset.sum_nbij (fun τ => e (g * s τ)) (fun τ _ => hT' _) ?_ ?_ (fun _ _ => rfl)
    · intro τ hτ τ' hτ' h
      have := hc g⁻¹ _ _ h
      rw [inv_mul_cancel_left, inv_mul_cancel_left, hs τ hτ, hs τ' hτ'] at this
      exact this
    · intro τ hτ
      obtain ⟨g', hg'⟩ : ∃ g', e g' = τ := ⟨_, hs τ (Finset.mem_coe.1 hτ)⟩
      refine ⟨e (g⁻¹ * g'), Finset.mem_coe.2 (hT' _), ?_⟩
      have := hc g _ _ (hs (e (g⁻¹ * g')) (hT' _))
      rw [mul_inv_cancel_left] at this
      exact this.trans hg'
  calc (T.card : ℤ) * ∑ g, l (e g) = ∑ τ ∈ T, ∑ g, l (e (g * s τ)) := by
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ g, ∑ τ ∈ T, l (e (g * s τ)) := Finset.sum_comm
    _ = _ := by rw [Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end NonPolarizableAndCovers.WeightAverage
end
end
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.WeightShiftBase
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.ExactGapStep NonPolarizableAndCovers.LowSubsetCombinatorics

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def HasLargeGapsSidonOn (s : T → Fin (n + 1) → ℝ) (g : ℕ) (U : Finset T) (x : X) : Prop :=
  F.sl x = s ∧ ∀ τ, F.pl τ ∈ U → F.Gap x (F.pl τ) g ∧ IsSidon (F.val x (F.pl τ))

theorem stage1_step (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (U : Finset T) (τw : E)
    (hw : F.pl τw ∉ U) (ih : ∀ y, HasLargeGapsSidonOn F s g (insert (F.pl τw) U) y → Exact F y)
    (x : X) (hx : HasLargeGapsSidonOn F s g U x) : Exact F x := by
  set w := F.pl τw with hwdef
  set R : ℝ := (((n + 1 : ℕ) : ℝ) + 1) * ∑ j, |F.val x w j| with hR
  set c0 : ℕ := ⌈R⌉₊ + 1 + g with hc0
  set c : Fin (n + 1) → ℕ := fun i => c0 * (n + 2) ^ (i.rev : ℕ) with hcdef
  have hc : Antitone c := by
    intro i j hij
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Fin.rev_le_rev.2 hij))
  obtain ⟨y, D, hy⟩ := mover F hF τw x c hc
  refine back F hF x y (fun m => (hy m).2.2.1) (fun m τ i => pow_dvd_weight_update_sub F (hy m).2.1 (hy m).2.2.2.1 τ i)
    (Filter.Eventually.of_forall fun m => ih _ ?_)
  obtain ⟨hD0, _, _, hH, hsl⟩ := hy m
  refine ⟨hsl.trans hx.1, fun τ hτ => ?_⟩
  rcases Finset.mem_insert.1 hτ with h1 | h1
  · rw [h1]
    constructor
    · refine ⟨τw, rfl, fun i j hij => ?_⟩
      rw [weight_update_self F hH]
      have h1 := hF.anti x τw hij
      have hp : (n + 2) ^ (j.rev : ℕ) < (n + 2) ^ (i.rev : ℕ) :=
        Nat.pow_lt_pow_right (by omega) (Fin.rev_lt_rev.2 hij)
      have h2 : D m * c j + g ≤ D m * c i := by
        simp only [hcdef]
        have h3 : c0 * (n + 2) ^ (j.rev : ℕ) + c0 ≤ c0 * (n + 2) ^ (i.rev : ℕ) := by nlinarith
        have h4 : g ≤ c0 := by omega
        nlinarith [hD0]
      have h3 : ((D m * c j : ℕ) : ℤ) + g ≤ ((D m * c i : ℕ) : ℤ) := by exact_mod_cast h2
      simp only; omega
    · have hv : F.val (y m) w = fun j => F.val x w j +
          ((D m * c0 : ℕ) : ℝ) * ((((n + 1) + 1) ^ (j : ℕ) : ℕ) : ℝ) := by
        funext j
        rw [val_weight_update F hH hsl w j, if_pos rfl]
        simp only [hcdef, Fin.rev_rev, add_sub_cancel_left]
        push_cast; ring
      rw [hv]
      apply sidon_digits
      have h5 : R < (c0 : ℝ) := by
        have := Nat.le_ceil R
        rw [hc0]; push_cast; have : (0 : ℝ) ≤ g := Nat.cast_nonneg g; linarith
      have h6 : (c0 : ℝ) ≤ ((D m * c0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left c0 hD0
      show R < _
      linarith
  · have hne : F.pl τw ≠ F.pl τ := fun h => hw (by rw [hwdef, h]; exact h1)
    obtain ⟨hg, hsd⟩ := hx.2 τ h1
    exact ⟨gap_weight_update F hc hH hg, by rw [val_weight_update_of_ne F hH hsl _ hne]; exact hsd⟩

theorem stage1_aux (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (V : Finset T) :
    V ⊆ Finset.univ.image F.pl → ∀ U : Finset T, Disjoint V U →
      (∀ y, HasLargeGapsSidonOn F s g (V ∪ U) y → Exact F y) → ∀ x, HasLargeGapsSidonOn F s g U x → Exact F x := by
  induction V using Finset.induction_on with
  | empty => intro _ U _ h x hx; exact h x (by simpa using hx)
  | insert w V hwV ih =>
    intro hsub U hdis h x hx
    obtain ⟨τw, _, hτw⟩ := Finset.mem_image.1 (hsub (Finset.mem_insert_self w V))
    have hwU : w ∉ U := Finset.disjoint_left.1 hdis (Finset.mem_insert_self w V)
    have ih' := ih ((Finset.subset_insert w V).trans hsub) (insert w U)
      (Finset.disjoint_insert_right.2 ⟨hwV, Finset.disjoint_of_subset_left (Finset.subset_insert w V) hdis⟩)
      (by
        intro y hy; apply h y
        have e : V ∪ insert w U = insert w V ∪ U := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rwa [← e])
    exact stage1_step F hF s g U τw (by rw [hτw]; exact hwU) (by rw [hτw]; exact ih') x hx

theorem stage1 (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
    (h : ∀ y, HasLargeGapsSidonOn F s g (Finset.univ.image F.pl) y → Exact F y) (x : X) (hx : F.sl x = s) : Exact F x :=
  stage1_aux F hF s g _ le_rfl ∅ (Finset.disjoint_empty_right _) (by simpa using h) x
    ⟨hx, fun τ hτ => by simp at hτ⟩

end NonPolarizableAndCovers.WeightShiftBase

namespace NonPolarizableAndCovers.WeightShiftBase
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.ExactGapStep NonPolarizableAndCovers.WeightShiftBase

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def HasLargeGapsSidon (s : T → Fin (n + 1) → ℝ) (g : ℕ) (x : X) : Prop :=
  F.sl x = s ∧ ∀ τ, F.Gap x (F.pl τ) g ∧ IsSidon (F.val x (F.pl τ))

theorem hasLargeGapsSidon_of_on_image {s : T → Fin (n + 1) → ℝ} {g : ℕ} {x : X}
    (h : HasLargeGapsSidonOn F s g (Finset.univ.image F.pl) x) : HasLargeGapsSidon F s g x :=
  ⟨h.1, fun τ => h.2 τ (Finset.mem_image_of_mem _ (Finset.mem_univ τ))⟩

theorem hasLargeGapsSidonOn_image {s : T → Fin (n + 1) → ℝ} {g : ℕ} {x : X}
    (h : HasLargeGapsSidon F s g x) : HasLargeGapsSidonOn F s g (Finset.univ.image F.pl) x :=
  ⟨h.1, fun τ _ => h.2 τ⟩

theorem sum_lowest_le_sum_val (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (hgG : Classical.choose (hF.good s) ≤ g)
    (x : X) (hx : HasLargeGapsSidon F s g x) :
    ∃ Mo : E → Multiset ℤ, (∀ τ, F.sen x τ = polM p (Mo τ) ∧ (Mo τ).card = n + 1 ∧
      (∀ z ∈ Mo τ, F.H x τ (Fin.last n) ≤ z ∧ z ≤ F.H x τ 0) ∧ (Mo τ).sum = ∑ i, F.H x τ i) ∧
      ∀ τ0 (J : Finset (Fin (n + 1))),
        ∑ τ with F.pl τ = F.pl τ0, (lowS (Mo τ) J.card : ℝ) ≤ ∑ j ∈ J, F.val x (F.pl τ0) j := by
  have hsp := Classical.choose_spec (hF.good s)
  have hW := fun τ => hsp x (F.pl τ) hx.1 (gap_mono F hgG (hx.2 τ).1) (hx.2 τ).2
  choose Wf hWf using hW
  refine ⟨fun τ => Finset.univ.val.map (Wf τ τ), fun τ => ?_, fun τ0 J => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hWf τ).1 τ rfl
    refine ⟨by rw [h1, weightPolynomial_eq_multisetPolynomial], by simp, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hz
      exact h2 i
    · rw [← h3, Finset.sum_eq_multiset_sum]
  · have h := (hWf τ0).2 J
    refine le_of_eq_of_le (Finset.sum_congr rfl fun τ hτ => ?_) h
    have hτ' : F.pl τ = F.pl τ0 := (Finset.mem_filter.1 hτ).2
    have e : Finset.univ.val.map (Wf τ0 τ) = Finset.univ.val.map (Wf τ τ) := by
      apply multisetPolynomial_injective (p := p)
      rw [← weightPolynomial_eq_multisetPolynomial, ← weightPolynomial_eq_multisetPolynomial, ← ((hWf τ0).1 τ hτ').1, ((hWf τ).1 τ rfl).1]
    rw [e]

def SenWeightGapBound (x : X) (Mo : E → Multiset ℤ) (τ0 : E) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < k), F.val x (F.pl τ0) j -
    ∑ τ with F.pl τ = F.pl τ0, (if τ = τ0 then 0 else (lowS (Mo τ) k : ℝ))

theorem low_bound {x : X} {Mo : E → Multiset ℤ} {τ0 : E} {k : ℕ} (hk : k ≤ n + 1)
    (h : ∀ J : Finset (Fin (n + 1)),
      ∑ τ with F.pl τ = F.pl τ0, (lowS (Mo τ) J.card : ℝ) ≤ ∑ j ∈ J, F.val x (F.pl τ0) j) :
    (lowS (Mo τ0) k : ℝ) ≤ SenWeightGapBound F x Mo τ0 k := by
  have h1 := h (Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < k))
  rw [card_filter_lt _ _ hk] at h1
  have e : ∀ τ, (lowS (Mo τ) k : ℝ) = (if τ = τ0 then (lowS (Mo τ0) k : ℝ) else 0) +
      (if τ = τ0 then 0 else (lowS (Mo τ) k : ℝ)) := by
    intro τ; by_cases hτ : τ = τ0
    · subst hτ; simp
    · simp [hτ]
  rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_add_distrib, Finset.sum_ite_eq'] at h1
  rw [if_pos (by simp)] at h1
  unfold SenWeightGapBound
  linarith

def StepInv (x : X) (Mo : E → Multiset ℤ) (τ0 : E) (k : ℕ) : Prop :=
  ∃ L U : Multiset ℤ, Mo τ0 = L + U ∧ L.card = k ∧ IsSeparatedMultiset L ∧ (∀ l ∈ L, F.H x τ0 (Fin.last n) ≤ l) ∧
    (∀ l ∈ L, ∀ u ∈ U, ((n + 1 : ℕ) : ℤ) * (l - F.H x τ0 (Fin.last n)) < u - F.H x τ0 (Fin.last n)) ∧
    ∀ u ∈ U, ∀ S' : Multiset ℤ, S'.card + 1 = k → (∀ z ∈ S', F.H x τ0 (Fin.last n) ≤ z) →
      SenWeightGapBound F x Mo τ0 k < (S'.sum : ℝ) + u

def StageCls (s : T → Fin (n + 1) → ℝ) (g : ℕ) (S : Finset E) (τ0 : E) (k : ℕ) (x : X) : Prop :=
  HasLargeGapsSidon F s g x ∧ ∃ Mo : E → Multiset ℤ, (∀ τ, F.sen x τ = polM p (Mo τ)) ∧ (∀ τ ∈ S, IsSeparatedMultiset (Mo τ)) ∧
    StepInv F x Mo τ0 k

def topWeightsStepShift (k c0 : ℕ) : Fin (n + 1) → ℕ := fun i => if (i : ℕ) + k < n then c0 else 0

theorem shiftv_anti (k c0 : ℕ) : Antitone (topWeightsStepShift (n := n) k c0) := by
  intro i j hij
  simp only [topWeightsStepShift]
  have : (i : ℕ) ≤ j := hij
  split_ifs <;> omega

theorem shiftv_rev (k c0 : ℕ) (j : Fin (n + 1)) :
    topWeightsStepShift (n := n) k c0 j.rev = if k < (j : ℕ) then c0 else 0 := by
  simp only [topWeightsStepShift, Fin.val_rev]
  have := j.2
  split_ifs <;> omega

theorem hasLargeGapsSidon_topWeightsStepShift {s : T → Fin (n + 1) → ℝ} {g : ℕ} {x y : X} (hx : HasLargeGapsSidon F s g x) (τ0 : E) (k D c0 : ℕ)
    (hD : 0 < D)
    (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * topWeightsStepShift k c0 i : ℕ) : ℤ)))
    (hsl : F.sl y = F.sl x) (ht : (((n + 1 : ℕ) : ℝ) + 1) * ∑ j, |F.val x (F.pl τ0) j| < c0) :
    HasLargeGapsSidon F s g y := by
  refine ⟨hsl.trans hx.1, fun τ => ⟨gap_weight_update F (shiftv_anti k c0) hH (hx.2 τ).1, ?_⟩⟩
  by_cases hw : F.pl τ0 = F.pl τ
  · have hv : F.val y (F.pl τ) = fun j => F.val x (F.pl τ) j +
        ((D * c0 : ℕ) : ℝ) * (((if k < (j : ℕ) then 1 else 0 : ℕ)) : ℝ) := by
      funext j
      rw [val_weight_update F hH hsl _ j, if_pos hw]
      simp only [add_sub_cancel_left, shiftv_rev]
      split_ifs <;> push_cast <;> ring
    rw [hv]
    refine sidon_shift (hx.2 τ).2 _ _ ?_
    have h6 : (c0 : ℝ) ≤ ((D * c0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left c0 hD
    rw [← hw]; linarith
  · rw [val_weight_update_of_ne F hH hsl _ hw]; exact (hx.2 τ).2

end NonPolarizableAndCovers.WeightShiftBase

end
end
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.RigiditySecondStep
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.ExactGapStep NonPolarizableAndCovers.WeightShiftBase

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

section
variable {x y : X} {τ0 : E} {k c0 D : ℕ}
  (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * topWeightsStepShift k c0 i : ℕ) : ℤ)))
include hH

theorem low_y : F.H y τ0 (Fin.last n) = F.H x τ0 (Fin.last n) := by
  rw [weight_update_self F hH]; simp [topWeightsStepShift]

theorem high_y (hk : k < n) : F.H y τ0 0 = F.H x τ0 0 + ((D * c0 : ℕ) : ℤ) := by
  rw [weight_update_self F hH]; simp [topWeightsStepShift, hk]

theorem sum_y (hk : k < n) :
    ∑ i, F.H y τ0 i = ∑ i, F.H x τ0 i + ((n - k : ℕ) : ℤ) * ((D * c0 : ℕ) : ℤ) := by
  rw [weight_update_self F hH, Finset.sum_add_distrib]
  congr 1
  have e : ∀ i : Fin (n + 1), ((D * topWeightsStepShift k c0 i : ℕ) : ℤ) =
      if (i : ℕ) < n - k then ((D * c0 : ℕ) : ℤ) else 0 := by
    intro i; simp only [topWeightsStepShift]; split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_filter, Finset.sum_const,
    card_filter_lt _ _ (by omega), nsmul_eq_mul]

theorem Kf_shift (hsl : F.sl y = F.sl x) {Mo My : E → Multiset ℤ} (hM : ∀ τ, τ ≠ τ0 → My τ = Mo τ)
    (j : ℕ) (hj : j ≤ k + 1) : SenWeightGapBound F y My τ0 j = SenWeightGapBound F x Mo τ0 j := by
  unfold SenWeightGapBound
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℕ) < j := (Finset.mem_filter.1 hi).2
    rw [val_weight_update F hH hsl _ i, if_pos rfl]
    simp only [add_sub_cancel_left, shiftv_rev]
    rw [if_neg (by omega)]; simp
  · refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : τ = τ0
    · simp [h]
    · simp [h, hM τ h]

end

theorem rigid_other (hF : F.Ok) {x : X} {y : ℕ → X} (hnear : ∀ m, F.near (y m) x (1 / ((m : ℝ) + 1)))
    {Mo : E → Multiset ℤ} (hMo : ∀ τ, F.sen x τ = polM p (Mo τ)) {My : ℕ → E → Multiset ℤ}
    (hMy : ∀ m τ, F.sen (y m) τ = polM p (My m τ) ∧ (My m τ).card = n + 1 ∧
      ∀ z ∈ My m τ, F.H (y m) τ (Fin.last n) ≤ z ∧ z ≤ F.H (y m) τ 0)
    (τ0 : E) (hH : ∀ m τ, τ ≠ τ0 → F.H (y m) τ = F.H x τ) :
    ∀ᶠ m in atTop, ∀ τ, τ ≠ τ0 → My m τ = Mo τ := by
  rw [Filter.eventually_all]
  intro τ
  by_cases hτ : τ = τ0
  · exact Filter.Eventually.of_forall fun _ h => (h hτ).elim
  · have h1 : ∀ᶠ m in atTop, My m τ = Mo τ := by
      refine eventually_eq_of_multisetPolynomial_tendsto (p := p) (fun m => My m τ) (Mo τ) (F.H x τ (Fin.last n)) (F.H x τ 0) (n + 1)
        (Filter.Eventually.of_forall fun m => ⟨(hMy m τ).2.1, fun z hz => ?_⟩) (fun i => ?_)
      · have := (hMy m τ).2.2 z hz; rw [hH m τ hτ] at this; exact this
      · have h2 := hF.lim x y _ tend_eps hnear τ i
        simp only [fun m => (hMy m τ).1, hMo τ] at h2
        exact h2
    filter_upwards [h1] with m hm _
    exact hm

end NonPolarizableAndCovers.RigiditySecondStep

namespace NonPolarizableAndCovers.RigiditySecondStep
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.ExactGapStep NonPolarizableAndCovers.WeightShiftBase NonPolarizableAndCovers.RigiditySecondStep

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

theorem step2 (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (hgG : Classical.choose (hF.good s) ≤ g)
    (S : Finset E) (τ0 : E) (hτ0 : τ0 ∉ S) (k : ℕ) (hk : k < n)
    (ih : ∀ y, StageCls F s g S τ0 (k + 1) y → Exact F y) (x : X) (hx : StageCls F s g S τ0 k x) : Exact F x := by
  obtain ⟨hb, Mo0, hMo0, hSep, hInv⟩ := hx
  obtain ⟨Mo, hMo, hlow⟩ := sum_lowest_le_sum_val F hF s g hgG x hb
  have eMo : Mo0 = Mo := funext fun τ => multisetPolynomial_injective ((hMo0 τ).symm.trans (hMo τ).1)
  subst eMo
  obtain ⟨L, U, hLU, hLc, hLsep, hLlo, hfar, hii⟩ := hInv
  set lo := F.H x τ0 (Fin.last n) with hlo
  set hi := F.H x τ0 0 with hhi
  set S0 := ∑ i, F.H x τ0 i with hS0
  set K0 := SenWeightGapBound F x Mo0 τ0 k with hK0
  set K1 := SenWeightGapBound F x Mo0 τ0 (k + 1) with hK1
  set Kz0 := ⌊K0⌋ with hKz0
  set Kz1 := ⌊K1⌋ with hKz1
  set r0 := n - k with hr0
  set a2 := S0 - Kz1 - ((r0 : ℤ) - 1) * hi with ha2
  set T1 : ℝ := (((n + 1 : ℕ) : ℝ) + 1) * ∑ j, |F.val x (F.pl τ0) j| with hT1
  set T2 : ℝ := ((((n + 1 : ℕ) : ℤ) * (Kz1 - k * lo - lo) + lo - a2 : ℤ) : ℝ) with hT2
  set T3 : ℝ := K1 - k * lo - a2 with hT3
  set T4 : ℝ := ((Kz0 - ((k : ℤ) - 1) * lo - a2 : ℤ) : ℝ) with hT4
  set c0 : ℕ := ⌈max (max T1 T2) (max T3 T4)⌉₊ + 1 with hc0
  have hMx : max (max T1 T2) (max T3 T4) < c0 := by
    have h := Nat.le_ceil (max (max T1 T2) (max T3 T4))
    rw [hc0]; push_cast; linarith
  have hc1 : T1 < c0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hMx
  have hc2 : T2 < c0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hMx
  have hc3 : T3 < c0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMx
  have hc4 : T4 < c0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMx
  have hc2z : ((n + 1 : ℕ) : ℤ) * (Kz1 - k * lo - lo) + lo - a2 < c0 := by
    have h := hc2; rw [hT2, ← Int.cast_natCast (R := ℝ)] at h; exact Int.cast_lt.1 h
  have hc4z : Kz0 - ((k : ℤ) - 1) * lo - a2 < c0 := by
    have h := hc4; rw [hT4, ← Int.cast_natCast (R := ℝ)] at h; exact Int.cast_lt.1 h
  obtain ⟨y, D, hy⟩ := mover F hF τ0 x (topWeightsStepShift k c0) (shiftv_anti k c0)
  have hnear := fun m => (hy m).2.2.1
  have hHy := fun m => (hy m).2.2.2.1
  have hsly := fun m => (hy m).2.2.2.2
  have hB2 : ∀ m, HasLargeGapsSidon F s g (y m) := fun m => hasLargeGapsSidon_topWeightsStepShift F hb τ0 k (D m) c0 (hy m).1 (hHy m) (hsly m) hc1
  have hgy := fun m => sum_lowest_le_sum_val F hF s g hgG (y m) (hB2 m)
  choose My hMy hlowy using hgy
  have hev1 := rigid_other F hF hnear (fun τ => (hMo τ).1)
    (fun m τ => ⟨(hMy m τ).1, (hMy m τ).2.1, (hMy m τ).2.2.1⟩) τ0 (fun m τ hτ => weight_update_of_ne F (hHy m) hτ)
  set tm : ℕ → ℤ := fun m => ((D m * c0 : ℕ) : ℤ) with htm
  have htc : ∀ m, (c0 : ℤ) ≤ tm m := fun m => by
    show (c0 : ℤ) ≤ ((D m * c0 : ℕ) : ℤ); exact_mod_cast Nat.le_mul_of_pos_left c0 (hy m).1
  have hdec : ∀ m, ∃ A R : Multiset ℤ, (∀ τ, τ ≠ τ0 → My m τ = Mo0 τ) →
      (My m τ0 = A + R.map (· + tm m) ∧ A.card = k + 1 ∧
        (∀ z ∈ A, lo ≤ z ∧ z ≤ Kz1 - (((k + 1 : ℕ) : ℤ) - 1) * lo) ∧ ∀ z ∈ R, a2 ≤ z ∧ z ≤ hi) := by
    intro m
    by_cases hm : ∀ τ, τ ≠ τ0 → My m τ = Mo0 τ
    · have hl1 : (lowS (My m τ0) (k + 1) : ℝ) ≤ K1 := by
        have := low_bound F (k := k + 1) (by omega) (hlowy m τ0)
        rwa [Kf_shift F (hHy m) (hsly m) hm (k + 1) le_rfl] at this
      obtain ⟨A, R, h1, h2, h3, h4⟩ := box_split (My m τ0) (k + 1) r0 lo hi (tm m) S0 Kz1
        (by have := (hMy m τ0).2.1; omega) (by omega)
        (fun z hz => by
          have := (hMy m τ0).2.2.1 z hz
          rw [low_y F (hHy m), high_y F (hHy m) hk] at this; exact this)
        (by rw [(hMy m τ0).2.2.2, sum_y F (hHy m) hk])
        (Int.le_floor.2 (by exact_mod_cast hl1))
      exact ⟨A, R, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, fun h => (hm h).elim⟩
  choose A R hAR using hdec
  have hev2 : ∀ᶠ m in atTop, A m + R m = L + U := by
    refine rigid_seq F hF x y hnear τ0 (L + U) (by rw [← hLU]; exact (hMo τ0).1) A R tm
      (fun m => ?_) (min lo a2) (max (Kz1 - (((k + 1 : ℕ) : ℤ) - 1) * lo) hi) (n + 1) ?_
    · have h := (hy m).2.1
      show (p : ℤ) ^ m ∣ ((D m * c0 : ℕ) : ℤ)
      exact_mod_cast Dvd.dvd.mul_right h c0
    · filter_upwards [hev1] with m hm
      obtain ⟨h1, h2, h3, h4⟩ := hAR m hm
      refine ⟨by rw [← h1]; exact (hMy m τ0).1, ?_, ?_⟩
      · have := (hMy m τ0).2.1
        rw [h1, Multiset.card_add, Multiset.card_map] at this
        rw [Multiset.card_add]; exact this
      · intro z hz
        rcases Multiset.mem_add.1 hz with hz | hz
        · have := h3 z hz
          exact ⟨le_trans (min_le_left _ _) this.1, le_trans this.2 (le_max_left _ _)⟩
        · have := h4 z hz
          exact ⟨le_trans (min_le_right _ _) this.1, le_trans this.2 (le_max_right _ _)⟩
  refine back F hF x y hnear (fun m τ i => pow_dvd_weight_update_sub F (hy m).2.1 (hHy m) τ i) ?_
  filter_upwards [hev1, hev2] with m hm1 hm2
  apply ih
  obtain ⟨h1, h2, h3, h4⟩ := hAR m hm1
  refine ⟨hB2 m, My m, fun τ => (hMy m τ).1, fun τ hτ => ?_, ?_⟩
  · rw [hm1 τ (fun h => hτ0 (by rw [← h]; exact hτ))]; exact hSep τ hτ
  have hlo_y : F.H (y m) τ0 (Fin.last n) = lo := low_y F (hHy m)
  obtain ⟨A1, hA1, hA1c, hA1s⟩ := exists_submultiset_sum_eq_lowestSum (My m τ0) k (by have := (hMy m τ0).2.1; omega)
  have hl0 : (lowS (My m τ0) k : ℝ) ≤ K0 := by
    have := low_bound F (k := k) (by omega) (hlowy m τ0)
    rwa [Kf_shift F (hHy m) (hsly m) hm1 k (by omega)] at this
  have hlowerBoundA : ∀ z ∈ A1, lo ≤ z := fun z hz => by
    have := ((hMy m τ0).2.2.1 z (Multiset.mem_of_le hA1 hz)).1; rwa [hlo_y] at this
  have hA1b := elem_bound hA1c
    (show A1.sum ≤ Kz0 by rw [← hA1s]; exact Int.le_floor.2 (by exact_mod_cast hl0)) hlowerBoundA
  have hA1A : A1 ≤ A m := by
    rw [h1] at hA1
    refine le_of_le_add hA1 (fun z hz hzR => ?_)
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hzR
    have e1 := hA1b _ hz
    have e2 := (h4 b hb).1
    have e3 := htc m
    linarith
  have hA1s' : (A1.sum : ℝ) ≤ K0 := by rw [← hA1s]; exact hl0
  obtain ⟨a, hAa, hUa⟩ := comb_step hm2 rfl hLc h2 hA1A hA1c hA1s' (fun z hz => (h3 z hz).1) hii
  have haU : a ∈ U := by rw [hUa]; exact Multiset.mem_cons_self _ _
  unfold StepInv
  rw [hlo_y]
  refine ⟨a ::ₘ L, (R m).map (· + tm m), by rw [h1, hAa], by simp [hLc], ?_, ?_, ?_, ?_⟩
  · exact isSeparatedMultiset_cons (N := n + 1) hLsep (by omega) hLlo (fun l hl => hfar l hl a haU)
  · intro l hl; rw [← hAa] at hl; exact (h3 l hl).1
  · intro l hl u hu
    rw [← hAa] at hl
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hu
    have e1 := (h3 l hl).2
    have e2 := (h4 b hb).1
    have e3 := htc m
    push_cast at e1
    have e4 : ((n + 1 : ℕ) : ℤ) * (l - lo) ≤ ((n + 1 : ℕ) : ℤ) * (Kz1 - k * lo - lo) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · intro u hu S' hS' hS'lo
    rw [Kf_shift F (hHy m) (hsly m) hm1 (k + 1) le_rfl]
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hu
    have e1 := sum_ge S' lo hS'lo
    have hcS : (S'.card : ℤ) = k := by exact_mod_cast (by omega : S'.card = k)
    rw [hcS] at e1
    have e2 := (h4 b hb).1
    have e5 : (c0 : ℝ) ≤ (tm m : ℝ) := by exact_mod_cast htc m
    have e6 : (k : ℝ) * lo ≤ ((S'.sum : ℤ) : ℝ) := by exact_mod_cast e1
    have e7 : (a2 : ℝ) ≤ b := by exact_mod_cast e2
    rw [Int.cast_add]
    linarith [hT3, hc3, hK1]

end NonPolarizableAndCovers.RigiditySecondStep

end
end
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.SeparationConclusion
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.ExactGapStep NonPolarizableAndCovers.WeightShiftBase NonPolarizableAndCovers.RigiditySecondStep

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def Done (s : T → Fin (n + 1) → ℝ) (g : ℕ) (S : Finset E) (x : X) : Prop :=
  HasLargeGapsSidon F s g x ∧ ∃ Mo : E → Multiset ℤ, (∀ τ, F.sen x τ = polM p (Mo τ)) ∧ ∀ τ ∈ S, IsSeparatedMultiset (Mo τ)

theorem separated_zero : IsSeparatedMultiset (0 : Multiset ℤ) :=
  ⟨Multiset.nodup_zero, fun A B hA hB _ _ => by
    rw [Multiset.le_zero.1 hA, Multiset.le_zero.1 hB]⟩

theorem cls_zero {s : T → Fin (n + 1) → ℝ} {g : ℕ} {S : Finset E} (τ0 : E) {x : X} (h : Done F s g S x) :
    StageCls F s g S τ0 0 x := by
  obtain ⟨hb, Mo, hMo, hS⟩ := h
  refine ⟨hb, Mo, hMo, hS, 0, Mo τ0, by simp, by simp, separated_zero, by simp, by simp, ?_⟩
  intro u _ S' hS'
  omega

theorem done_of_cls (hF : F.Ok) {s : T → Fin (n + 1) → ℝ} {g : ℕ} (hgG : Classical.choose (hF.good s) ≤ g)
    {S : Finset E} {τ0 : E} {x : X} (h : StageCls F s g S τ0 n x) : Done F s g (insert τ0 S) x := by
  obtain ⟨hb, Mo0, hMo0, hS, L, U, hLU, hLc, hLsep, hLlo, hfar, _⟩ := h
  obtain ⟨Mo, hMo, _⟩ := sum_lowest_le_sum_val F hF s g hgG x hb
  have eMo : Mo0 = Mo := funext fun τ => multisetPolynomial_injective ((hMo0 τ).symm.trans (hMo τ).1)
  refine ⟨hb, Mo0, hMo0, fun τ hτ => ?_⟩
  rcases Finset.mem_insert.1 hτ with h1 | h1
  · subst h1
    have hc : U.card = 1 := by
      have := (hMo τ).2.1; rw [← eMo, hLU, Multiset.card_add, hLc] at this; omega
    obtain ⟨u, hu⟩ := Multiset.card_eq_one.1 hc
    rw [hLU, hu, add_comm, Multiset.singleton_add]
    exact isSeparatedMultiset_cons (N := n + 1) hLsep (by omega) hLlo (fun l hl => hfar l hl u (by rw [hu]; simp))
  · exact hS τ h1

theorem stage2_embedding (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
    (hgG : Classical.choose (hF.good s) ≤ g) (S : Finset E) (τ0 : E) (hτ0 : τ0 ∉ S)
    (h : ∀ y, Done F s g (insert τ0 S) y → Exact F y) (x : X) (hx : Done F s g S x) : Exact F x := by
  have key : ∀ j, j ≤ n → ∀ y, StageCls F s g S τ0 (n - j) y → Exact F y := by
    intro j
    induction j with
    | zero => intro _ y hy; exact h y (done_of_cls F hF hgG hy)
    | succ j ih =>
      intro hj y hy
      refine step2 F hF s g hgG S τ0 hτ0 (n - (j + 1)) (by omega) ?_ y hy
      have e : n - (j + 1) + 1 = n - j := by omega
      rw [e]; exact ih (by omega)
  have := key n le_rfl x
  rw [Nat.sub_self] at this
  exact this (cls_zero F τ0 hx)

theorem stage2_aux (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
    (hgG : Classical.choose (hF.good s) ≤ g) (V : Finset E) :
    ∀ S : Finset E, Disjoint V S → (∀ y, Done F s g (V ∪ S) y → Exact F y) →
      ∀ x, Done F s g S x → Exact F x := by
  induction V using Finset.induction_on with
  | empty => intro S _ h x hx; exact h x (by simpa using hx)
  | insert τ V hτV ih =>
    intro S hdis h x hx
    have hτS : τ ∉ S := Finset.disjoint_left.1 hdis (Finset.mem_insert_self τ V)
    have ih' := ih (insert τ S)
      (Finset.disjoint_insert_right.2 ⟨hτV, Finset.disjoint_of_subset_left (Finset.subset_insert τ V) hdis⟩)
      (by
        intro y hy; apply h y
        have e : V ∪ insert τ S = insert τ V ∪ S := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rwa [← e])
    exact stage2_embedding F hF s g hgG S τ hτS ih' x hx

theorem exists_vec : ∀ (M : Multiset ℤ) (N : ℕ), M.card = N → ∃ v : Fin N → ℤ, Finset.univ.val.map v = M := by
  intro M
  induction M using Multiset.induction_on with
  | empty => intro N hN; rw [Multiset.card_zero] at hN; subst hN; exact ⟨Fin.elim0, by simp⟩
  | cons a M ih =>
    intro N hN
    rw [Multiset.card_cons] at hN; subst hN
    obtain ⟨v, hv⟩ := ih _ rfl
    refine ⟨Fin.cons a v, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe, ← Fin.univ_val_map]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hv]

theorem exact_of_done (hF : F.Ok) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
    (hgG : Classical.choose (hF.good s) ≤ g) (hgF : Classical.choose (hF.fin s) ≤ g) (x : X)
    (hx : Done F s g Finset.univ x) : Exact F x := by
  obtain ⟨hb, Mo0, hMo0, hS⟩ := hx
  obtain ⟨Mo, hMo, _⟩ := sum_lowest_le_sum_val F hF s g hgG x hb
  have eMo : Mo0 = Mo := funext fun τ => multisetPolynomial_injective ((hMo0 τ).symm.trans (hMo τ).1)
  subst eMo
  have hv := fun τ => exists_vec (Mo0 τ) (n + 1) (hMo τ).2.1
  choose W hW using hv
  intro τ
  refine Classical.choose_spec (hF.fin s) x W hb.1 (fun τ => gap_mono F hgF (hb.2 τ).1) (fun τ => ⟨?_, ?_⟩) τ
  · rw [weightPolynomial_eq_multisetPolynomial, hW τ]; exact hMo0 τ
  · rw [hW τ]; exact hS τ (Finset.mem_univ τ)

end NonPolarizableAndCovers.SeparationConclusion

namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.ExactGapStep NonPolarizableAndCovers.WeightShiftBase NonPolarizableAndCovers.SeparationConclusion

theorem sep_holds : Sep := by
  intro p n _ X E T _ F hF x τ
  set s := F.sl x
  set g := max (Classical.choose (hF.good s)) (Classical.choose (hF.fin s))
  have hgG : Classical.choose (hF.good s) ≤ g := le_max_left _ _
  have hgF : Classical.choose (hF.fin s) ≤ g := le_max_right _ _
  refine stage1 F hF s g (fun y hy => ?_) x rfl τ
  have hb := hasLargeGapsSidon_of_on_image F hy
  obtain ⟨Mo, hMo, _⟩ := sum_lowest_le_sum_val F hF s g hgG y hb
  exact stage2_aux F hF s g hgG Finset.univ ∅ (Finset.disjoint_empty_right _)
    (fun z hz => exact_of_done F hF s g hgG hgF z (by simpa using hz)) y
    ⟨hb, Mo, fun τ => (hMo τ).1, by simp⟩

end NonPolarizableAndCovers

end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.TraceCharpolyIso
open DworkFamily.St RegularReciprocity RegularReciprocity.St

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {d : J → ℕ} {N : ℕ}

def sEqv (h : ∑ i, d i = N) : (Σ i, Fin (d i)) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [h])

def bHom (h : ∑ i, d i = N) : (∀ i, Matrix (Fin (d i)) (Fin (d i)) (Ql p)) →* Matrix (Fin N) (Fin N) (Ql p) :=
  ((Matrix.reindexAlgEquiv (Ql p) (Ql p) (sEqv h)).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun i => Fin (d i)) (Ql p))).toMonoidHom

def repDirectSum₂ (h : ∑ i, d i = N) (ρ : ∀ i, Rep p (d i)) : Rep p N := fun g =>
  Units.map (bHom h) (MulEquiv.piUnits.symm fun i => ρ i g)

theorem blockSum_val₂ (h : ∑ i, d i = N) (ρ : ∀ i, Rep p (d i)) (g : AbsGaloisRat) :
    (repDirectSum₂ h ρ g).val = Matrix.reindex (sEqv h) (sEqv h) (Matrix.blockDiagonal' fun i => (ρ i g).val) := rfl

theorem isRep_bsum {k : Fld} (h : ∑ i, d i = N) (ρ : ∀ i, Rep p (d i)) (hρ : ∀ i, IsRep k (ρ i)) :
    IsRep k (repDirectSum₂ h ρ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · unfold repDirectSum₂
    rw [← map_mul (Units.map (bHom h)), ← map_mul MulEquiv.piUnits.symm]
    congr 2
    funext i
    exact (hρ i).1 a ha b hb
  · have hc : ∀ i, Continuous ((Gal k : Set AbsGaloisRat).restrict fun g => (ρ i g).val) := fun i =>
      continuousOn_iff_continuous_restrict.1 (hρ i).2
    rw [continuousOn_iff_continuous_restrict]
    exact (Continuous.matrix_blockDiagonal' (continuous_pi hc)).matrix_reindex _ _

theorem bd_mulVec (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Ql p)) (w : (Σ i, Fin (d i)) → Ql p) (i : J) (a : Fin (d i)) :
    (Matrix.blockDiagonal' B *ᵥ w) ⟨i, a⟩ = (B i *ᵥ fun b => w ⟨i, b⟩) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [Ne.symm hi']
  · simp

theorem re_mulVec {X : Type} [Fintype X] (e : X ≃ Fin N) (M : Matrix X X (Ql p)) (v : Fin N → Ql p) (x : X) :
    (Matrix.reindex e e M *ᵥ v) (e x) = (M *ᵥ (v ∘ e)) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv e.symm _ _ fun y => by simp

def eLin (h : ∑ i, d i = N) : (Fin N → Ql p) ≃ₗ[Ql p] ∀ i, Fin (d i) → Ql p :=
  (LinearEquiv.funCongrLeft (Ql p) (Ql p) (sEqv h)).trans (LinearEquiv.piCurry (Ql p) fun _ _ => Ql p)

theorem eLin_apply (h : ∑ i, d i = N) (v : Fin N → Ql p) (i : J) (a : Fin (d i)) : eLin h v i a = v (sEqv h ⟨i, a⟩) := rfl

theorem isSum_bsum (h : ∑ i, d i = N) (ρ : ∀ i, Rep p (d i)) (H : Subgroup AbsGaloisRat) : IsSum H (repDirectSum₂ h ρ) ρ := by
  refine ⟨eLin h, fun g _ v i => funext fun a => ?_⟩
  rw [eLin_apply, blockSum_val₂, re_mulVec, bd_mulVec]
  rfl

theorem sum_of_iso {k : Fld} {ρ ρ' : Rep p N} {σ : ∀ i, Rep p (d i)} (hi : Iso k ρ ρ') (hs : IsSum (Gal k) ρ' σ) :
    IsSum (Gal k) ρ σ := by
  obtain ⟨X, hX⟩ := hi
  obtain ⟨e, he⟩ := hs
  refine ⟨(LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin X)).trans e, fun g hg v i => ?_⟩
  have h1 : ∀ w, (LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin X)) w = X.val *ᵥ w :=
    fun w => rfl
  simp only [LinearEquiv.trans_apply, h1]
  rw [← he g hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX g hg]
  congr 2
  simp [mul_assoc]

theorem trace_eq_sum_of_charpoly (ι : Ql p ≃+* ℂ) {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) (Ql p)} {s : Multiset ℂ}
    (h : M.charpoly = ((s.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom) : ι M.trace = s.sum := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e := congrArg Polynomial.nextCoeff h
  rw [Polynomial.nextCoeff_map ι.symm.injective, Polynomial.multiset_prod_X_sub_C_nextCoeff] at e
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, e]
  simp

end NonPolarizableAndCovers.TraceCharpolyIso
end
end
