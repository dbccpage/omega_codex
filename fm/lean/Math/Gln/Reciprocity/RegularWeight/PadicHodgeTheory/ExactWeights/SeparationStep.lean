import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.EmbeddingSeparationStep
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.SeparationInduction NonPolarizableAndCovers.ExactGapUpdate NonPolarizableAndCovers.SidonSlopeWeightShift

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

section
variable {x y : X} {τ0 : E} {k c0 D : ℕ}
  (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * topWeightShift k c0 i : ℕ) : ℤ)))
include hH

theorem low_y : F.H y τ0 (Fin.last n) = F.H x τ0 (Fin.last n) := by
  rw [weight_update_self₂ F hH]; simp [topWeightShift]

theorem high_y (hk : k < n) : F.H y τ0 0 = F.H x τ0 0 + ((D * c0 : ℕ) : ℤ) := by
  rw [weight_update_self₂ F hH]; simp [topWeightShift, hk]

theorem sum_y (hk : k < n) :
    ∑ i, F.H y τ0 i = ∑ i, F.H x τ0 i + ((n - k : ℕ) : ℤ) * ((D * c0 : ℕ) : ℤ) := by
  rw [weight_update_self₂ F hH, Finset.sum_add_distrib]
  congr 1
  have e : ∀ i : Fin (n + 1), ((D * topWeightShift k c0 i : ℕ) : ℤ) =
      if (i : ℕ) < n - k then ((D * c0 : ℕ) : ℤ) else 0 := by
    intro i; simp only [topWeightShift]; split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_filter, Finset.sum_const,
    card_filter_lt _ _ (by omega), nsmul_eq_mul]

theorem Kf_shift (hsl : F.sl y = F.sl x) {Mo My : E → Multiset ℤ} (hM : ∀ τ, τ ≠ τ0 → My τ = Mo τ)
    (j : ℕ) (hj : j ≤ k + 1) : SmallestSenWeightsBound F y My τ0 j = SmallestSenWeightsBound F x Mo τ0 j := by
  unfold SmallestSenWeightsBound
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℕ) < j := (Finset.mem_filter.1 hi).2
    rw [val_update F hH hsl _ i, if_pos rfl]
    simp only [add_sub_cancel_left, shiftv_rev]
    rw [if_neg (by omega)]; simp
  · refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : τ = τ0
    · simp [h]
    · simp [h, hM τ h]

end

theorem rigid_other (hF : F.SeparatedFamilyCondition) {x : X} {y : ℕ → X} (hnear : ∀ m, F.near (y m) x (1 / ((m : ℝ) + 1)))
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

end NonPolarizableAndCovers.EmbeddingSeparationStep

namespace NonPolarizableAndCovers.EmbeddingSeparationStep
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.SeparationInduction NonPolarizableAndCovers.ExactGapUpdate NonPolarizableAndCovers.SidonSlopeWeightShift NonPolarizableAndCovers.EmbeddingSeparationStep

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

theorem step2 (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ) (hgG : Classical.choose (hF.good s) ≤ g)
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
  set K0 := SmallestSenWeightsBound F x Mo0 τ0 k with hK0
  set K1 := SmallestSenWeightsBound F x Mo0 τ0 (k + 1) with hK1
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
  obtain ⟨y, D, hy⟩ := mover F hF τ0 x (topWeightShift k c0) (shiftv_anti k c0)
  have hnear := fun m => (hy m).2.2.1
  have hHy := fun m => (hy m).2.2.2.1
  have hsly := fun m => (hy m).2.2.2.2
  have hB2 : ∀ m, LargeGapsSidonSlopes F s g (y m) := fun m => largeGapsSidonSlopes_topWeightShift F hb τ0 k (D m) c0 (hy m).1 (hHy m) (hsly m) hc1
  have hgy := fun m => sum_lowest_le_sum_val F hF s g hgG (y m) (hB2 m)
  choose My hMy hlowy using hgy
  have hev1 := rigid_other F hF hnear (fun τ => (hMo τ).1)
    (fun m τ => ⟨(hMy m τ).1, (hMy m τ).2.1, (hMy m τ).2.2.1⟩) τ0 (fun m τ hτ => weight_update_of_ne₂ F (hHy m) hτ)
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
  refine back F hF x y hnear (fun m τ i => pow_dvd_weight_sub_of_update F (hy m).2.1 (hHy m) τ i) ?_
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
  · exact isSeparatedProgressionFree_cons (N := n + 1) hLsep (by omega) hLlo (fun l hl => hfar l hl a haU)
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

end NonPolarizableAndCovers.EmbeddingSeparationStep

end
end
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.ExactWeightConclusion
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.LowSubsetCombinatorics NonPolarizableAndCovers.SeparationInduction NonPolarizableAndCovers.ExactGapUpdate NonPolarizableAndCovers.SidonSlopeWeightShift NonPolarizableAndCovers.EmbeddingSeparationStep

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def Done (s : T → Fin (n + 1) → ℝ) (g : ℕ) (S : Finset E) (x : X) : Prop :=
  LargeGapsSidonSlopes F s g x ∧ ∃ Mo : E → Multiset ℤ, (∀ τ, F.sen x τ = polM p (Mo τ)) ∧ ∀ τ ∈ S, IsSeparatedProgressionFree (Mo τ)

theorem cls_zero {s : T → Fin (n + 1) → ℝ} {g : ℕ} {S : Finset E} (τ0 : E) {x : X} (h : Done F s g S x) :
    StageCls F s g S τ0 0 x := by
  obtain ⟨hb, Mo, hMo, hS⟩ := h
  refine ⟨hb, Mo, hMo, hS, 0, Mo τ0, by simp, by simp, isSeparatedProgressionFree_zero, by simp, by simp, ?_⟩
  intro u _ S' hS'
  omega

theorem done_of_cls (hF : F.SeparatedFamilyCondition) {s : T → Fin (n + 1) → ℝ} {g : ℕ} (hgG : Classical.choose (hF.good s) ≤ g)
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
    exact isSeparatedProgressionFree_cons (N := n + 1) hLsep (by omega) hLlo (fun l hl => hfar l hl u (by rw [hu]; simp))
  · exact hS τ h1

theorem stage2_embedding (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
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

theorem stage2_aux (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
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

theorem exact_of_done (hF : F.SeparatedFamilyCondition) (s : T → Fin (n + 1) → ℝ) (g : ℕ)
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

end NonPolarizableAndCovers.ExactWeightConclusion

namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.ExactGapUpdate NonPolarizableAndCovers.SidonSlopeWeightShift NonPolarizableAndCovers.ExactWeightConclusion

theorem sep2_holds : Sep2 := by
  intro p n _ X E T _ F hF x τ
  set s := F.sl x
  set g := max (Classical.choose (hF.good s)) (Classical.choose (hF.fin s))
  have hgG : Classical.choose (hF.good s) ≤ g := le_max_left _ _
  have hgF : Classical.choose (hF.fin s) ≤ g := le_max_right _ _
  refine stage1 F hF s g (fun y hy => ?_) x rfl τ
  have hb := largeGapsSidonSlopes_of_on_image F hy
  obtain ⟨Mo, hMo, _⟩ := sum_lowest_le_sum_val F hF s g hgG y hb
  exact stage2_aux F hF s g hgG Finset.univ ∅ (Finset.disjoint_empty_right _)
    (fun z hz => exact_of_done F hF s g hgG hgF z (by simpa using hz)) y
    ⟨hb, Mo, fun τ => (hMo τ).1, by simp⟩

end NonPolarizableAndCovers

end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.WeightMoveConjugation
open PointDataEmbeddingTransport PlaceEmbeddingLimit
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {S T : Finset (Pl k)}

theorem cc_id (τ : k →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by
  ext x; simp

theorem c_ne (τ : k →+* ℂ) : ComplexEmbedding.conjugate τ ≠ τ := fun h =>
  InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk τ)) ⟨τ, h, rfl⟩

theorem embedding_ne_conjugate₂ (pl : IwahoriPlaceSets p S T) (τ₀ τ : EmT ι T) : τ.1 ≠ ComplexEmbedding.conjugate τ₀.1 := fun h => by
  have h1 := InverseTransposeAtComplexPlaces.over_conjugate (over_placeOfEmbedding τ₀)
  rw [← h] at h1
  have := InverseTransposeAtComplexPlaces.place_unique_of_over (over_placeOfEmbedding τ) h1
  exact (pl.iw _ (placeUnderEmbedding₂ ι T τ₀).2).2 (this ▸ (placeUnderEmbedding₂ ι T τ).2)

theorem absNorm_sub_one_pos (w : Pl k) : 0 < Ideal.absNorm w.asIdeal - 1 := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

def mvWt (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (τ₀ : k →+* ℂ) (h : Fin (n + 1) → ℤ) : (k →+* ℂ) → Fin (n + 1) → ℤ :=
  fun τ => if τ = τ₀ then (fun i => h i - ((n - i.val : ℕ) : ℤ)) else
    if τ = ComplexEmbedding.conjugate τ₀ then (fun i => -(h i.rev - ((n - i.rev.val : ℕ) : ℤ))) else a τ

theorem step {h : Fin (n + 1) → ℤ} (hh : StrictAnti h) (m : Fin n) :
    h m.succ - ((n - m.succ.val : ℕ) : ℤ) ≤ h m.castSucc - ((n - m.castSucc.val : ℕ) : ℤ) := by
  have h1 := hh (Fin.castSucc_lt_succ (i := m))
  have := m.2
  rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; omega

theorem movedWeight_antitone₂ (l : AlgebraicWeight₂ (A0 k n)) (τ₀ : k →+* ℂ) {h : Fin (n + 1) → ℤ} (hh : StrictAnti h) (τ : k →+* ℂ) :
    Antitone (mvWt l.a τ₀ h τ) := by
  unfold mvWt
  split_ifs
  · exact Fin.antitone_iff_succ_le.2 fun i => step hh i
  · refine Fin.antitone_iff_succ_le.2 fun i => ?_
    rw [Fin.rev_succ, Fin.rev_castSucc]
    have := step hh i.rev
    omega
  · exact l.anti τ

theorem movedWeight_conjugate₂ (l : AlgebraicWeight₂ (A0 k n)) (τ₀ : k →+* ℂ) (h : Fin (n + 1) → ℤ) (τ : k →+* ℂ) (i : Fin (n + 1)) :
    mvWt l.a τ₀ h (ComplexEmbedding.conjugate τ) i = -mvWt l.a τ₀ h τ i.rev := by
  unfold mvWt
  by_cases e0 : τ = τ₀
  · subst e0
    rw [if_neg (c_ne τ), if_pos rfl, if_pos rfl]
  by_cases e1 : τ = ComplexEmbedding.conjugate τ₀
  · subst e1
    rw [cc_id, if_pos rfl, if_neg (c_ne τ₀), if_pos rfl, Fin.rev_rev]
    ring
  have f0 : ComplexEmbedding.conjugate τ ≠ τ₀ := fun e => e1 (by rw [← e, cc_id])
  have f1 : ComplexEmbedding.conjugate τ ≠ ComplexEmbedding.conjugate τ₀ := fun e => e0 (by rw [← cc_id τ, e, cc_id])
  rw [if_neg f0, if_neg f1, if_neg e0, if_neg e1, l.cj]
theorem movedWeight_self (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (τ₀ : k →+* ℂ) (h : Fin (n + 1) → ℤ) :
    mvWt a τ₀ h τ₀ = fun i => h i - ((n - i.val : ℕ) : ℤ) := if_pos rfl

theorem mvWt_of_ne (a : (k →+* ℂ) → Fin (n + 1) → ℤ) {τ₀ τ : k →+* ℂ} (h : Fin (n + 1) → ℤ) (h1 : τ ≠ τ₀)
    (h2 : τ ≠ ComplexEmbedding.conjugate τ₀) : mvWt a τ₀ h τ = a τ := by
  simp only [mvWt, if_neg h1, if_neg h2]

theorem exists_near_point_update_weight (hI : GaloisWeightInterpolation) (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) : ∀ τ₀, ∃ Q : ℕ, 0 < Q ∧ ∀ x (ε : ℝ), 0 < ε →
    ∃ M : ℕ, ∀ h : Fin (n + 1) → ℤ, StrictAnti h → (∀ i, ((Q * p ^ M : ℕ) : ℤ) ∣ h i - (pointFamily₂ ι n S T).H x τ₀ i) →
    ∃ y, (pointFamily₂ ι n S T).H y = Function.update ((pointFamily₂ ι n S T).H x) τ₀ h ∧ (pointFamily₂ ι n S T).sl y = (pointFamily₂ ι n S T).sl x ∧
      (pointFamily₂ ι n S T).near y x ε := by
  intro τ₀
  refine ⟨Ideal.absNorm (placeUnderEmbedding₂ ι T τ₀).1.asIdeal - 1, absNorm_sub_one_pos _, fun x ε hε => ?_⟩
  obtain ⟨l, D, Y, lam, la, pg⟩ := x.2
  obtain ⟨M, hM⟩ := hI k p ι n l D S T Y lam x.1.2.1 x.1.2.2 τ₀.1 (placeUnderEmbedding₂ ι T τ₀).1 gF.bs pl (placeUnderEmbedding₂ ι T τ₀).2 (over_placeOfEmbedding τ₀) pg ε hε
  refine ⟨M, fun h hh hd => ?_⟩
  have nw : IsNearWeight₂ l.a (mvWt l.a τ₀.1 h) τ₀.1 (placeUnderEmbedding₂ ι T τ₀).1 p M := by
    refine ⟨fun τ h1 h2 => mvWt_of_ne _ _ h1 h2, fun j => ?_⟩
    have := hd j
    rw [movedWeight_self]
    have e : h j - ((n - j.val : ℕ) : ℤ) - l.a τ₀.1 j = h j - (pointFamily₂ ι n S T).H x τ₀ j := by
      show _ = h j - exW (x.1.1 τ₀.1) j
      rw [← la, exW]; ring
    rw [e]
    exact this
  obtain ⟨l', D', Y', lam', α', r', la', pg', htr, hnr⟩ :=
    hM (mvWt l.a τ₀.1 h) (movedWeight_antitone₂ l τ₀.1 hh) (movedWeight_conjugate₂ l τ₀.1 h) nw
  refine ⟨⟨(mvWt l.a τ₀.1 h, α', r'), l', D', Y', lam', la', pg'⟩, ?_, ?_, htr⟩
  · funext τ
    by_cases e : τ = τ₀
    · subst e
      rw [Function.update_self]
      funext i
      show exW (mvWt l.a τ.1 h τ.1) i = h i
      rw [movedWeight_self, exW]
      ring
    · rw [Function.update_of_ne e]
      show exW (mvWt l.a τ₀.1 h τ.1) = exW (x.1.1 τ.1)
      have e1 : τ.1 ≠ τ₀.1 := fun h' => e (Subtype.ext h')
      rw [← la]
      rw [mvWt_of_ne _ _ e1 (embedding_ne_conjugate₂ pl τ₀ τ)]
  · funext w j
    show Real.log ‖normalisedRefinement ι (mvWt l.a τ₀.1 h) w.1 (α' w.1) j‖ / _ + _ =
      Real.log ‖normalisedRefinement ι x.1.1 w.1 (x.1.2.1 w.1) j‖ / _ + _
    rw [(hnr w.1 w.2 j).2, la]
end NonPolarizableAndCovers.WeightMoveConjugation
end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.ReversedExactWeights
open PointDataEmbeddingTransport PlaceEmbeddingLimit
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {S T : Finset (Pl k)}

theorem uniformiserNorm_spec (hS : Slp) (gF : IsGoodField k p ι (n + 1)) {w : Pl k} (hw : w ∈ ovP k p) :
    0 < uNorm ι w ∧ uNorm ι w < 1 ∧ ∀ τ, OvT ι τ w → ‖uniformiserImage ι τ w‖ = uNorm ι w := by
  obtain ⟨τ, -, -, h1, -⟩ := gF.two w hw
  have e : OvT ι (Classical.epsilon fun τ => OvT ι τ w) w := Classical.epsilon_spec (p := fun τ => OvT ι τ w) ⟨τ, h1⟩
  obtain ⟨a1, a2, a3⟩ := (hS k p ι 1 w hw).1 _ e
  exact ⟨norm_pos_iff.2 a2, a1, fun τ' h' => a3 τ' h'⟩

theorem sum_E (w : T) (f : (k →+* ℂ) → ℝ) :
    ∑ τ : EmT ι T with placeUnderEmbedding₂ ι T τ = w, f τ.1 = ∑ τ with OvT ι τ w.1, f τ := by
  refine Finset.sum_bij (fun τ _ => τ.1) (fun τ hτ => ?_) (fun a _ b _ h => Subtype.ext h) (fun τ hτ => ?_)
    (fun _ _ => rfl)
  · have := (Finset.mem_filter.1 hτ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this ▸ over_placeOfEmbedding τ⟩
  · have h := (Finset.mem_filter.1 hτ).2
    refine ⟨⟨τ, w.1, w.2, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Subtype.ext (InverseTransposeAtComplexPlaces.place_unique_of_over (over_placeOfEmbedding (ι := ι) ⟨τ, w.1, w.2, h⟩) h)

theorem card_E (w : T) : ((cWt ι T w : ℕ) : ℝ) = ∑ τ : EmT ι T with placeUnderEmbedding₂ ι T τ = w, (1 : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

def beta (w : Pl k) (α : Fin (n + 1) → ℂ) (j : Fin (n + 1)) : Ql p :=
  ι.symm ((SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * α j)

theorem beta_eq₂ (w : Pl k) (α : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    beta (ι := ι) w α j = ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) ^ (j : ℕ) *
      ι.symm ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB (n + 1) j * α j) := by
  have q0 : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  rw [beta, ← SlopeNormRatio.q_eq ι w, ← map_pow, ← map_mul, ← mul_assoc, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ q0]
  congr 3
  unfold AutomorphicRepresentationsGL.rhoB
  push_cast
  ring
theorem shiftedWeight_rev (a : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : exW a j.rev = a j.rev + (j : ℕ) := by
  unfold exW
  rw [Fin.val_rev]
  congr 1
  have := j.2
  omega

theorem val_eq (hS : Slp) (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) (x : PtD ι n S T) (w : T)
    (hα : ∀ j, x.1.2.1 w.1 j ≠ 0) (j : Fin (n + 1)) :
    (pointFamily₂ ι n S T).val x w j = Real.log ‖beta (ι := ι) w.1 (x.1.2.1 w.1) j‖ / Real.log (uNorm ι w.1) := by
  obtain ⟨u0, u1, uτ⟩ := uniformiserNorm_spec hS gF (pl.iw w.1 w.2).1
  have L0 : Real.log (uNorm ι w.1) ≠ 0 := (Real.log_neg u0 u1).ne
  have hnrf := SlopeNormRatio.norm_normalisedRefinement ι w.1 (uNorm ι w.1) u0.ne' uτ x.1.1 (x.1.2.1 w.1) j
  have q0 : ((SymplecticTransfer.qv w.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w.1)
  have A0 : 0 < ‖ι.symm ((SymplecticTransfer.qv w.1 : ℂ) ^ AutomorphicRepresentationsGL.rhoB (n + 1) j * x.1.2.1 w.1 j)‖ := by
    refine norm_pos_iff.2 ((_root_.map_ne_zero _).2 (mul_ne_zero ?_ (hα j)))
    exact (Complex.cpow_eq_zero_iff _ _).not.2 fun h => q0 h.1
  have hQ : 0 < ‖((Ideal.absNorm w.1.asIdeal : ℕ) : Ql p)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (by have := WeightMoveConjugation.absNorm_sub_one_pos w.1; omega))
  have hb : ‖beta (ι := ι) w.1 (x.1.2.1 w.1) j‖ = ‖((Ideal.absNorm w.1.asIdeal : ℕ) : Ql p)‖ ^ (j : ℕ) *
      ‖ι.symm ((SymplecticTransfer.qv w.1 : ℂ) ^ AutomorphicRepresentationsGL.rhoB (n + 1) j * x.1.2.1 w.1 j)‖ := by
    rw [beta_eq₂, norm_mul, norm_pow]
  have hlb := congrArg Real.log hb
  rw [Real.log_mul (pow_ne_zero _ hQ.ne') A0.ne', Real.log_pow] at hlb
  have hln := congrArg Real.log hnrf
  rw [Real.log_div A0.ne' (zpow_ne_zero _ u0.ne'), Real.log_zpow] at hln
  have hsum : ∑ τ : EmT ι T with placeUnderEmbedding₂ ι T τ = w, (((pointFamily₂ ι n S T).H x τ j.rev : ℤ) : ℝ) =
      ((∑ τ with OvT ι τ w.1, x.1.1 τ j.rev : ℤ) : ℝ) + (cWt ι T w : ℝ) * (j : ℕ) := by
    calc ∑ τ : EmT ι T with placeUnderEmbedding₂ ι T τ = w, (((pointFamily₂ ι n S T).H x τ j.rev : ℤ) : ℝ)
        = ∑ τ : EmT ι T with placeUnderEmbedding₂ ι T τ = w, ((x.1.1 τ.1 j.rev : ℝ) + ((j : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun τ _ => by
            show ((exW (x.1.1 τ.1) j.rev : ℤ) : ℝ) = _
            rw [shiftedWeight_rev]; push_cast; ring
      _ = _ := by
          rw [Finset.sum_add_distrib, sum_E w (fun τ => (x.1.1 τ j.rev : ℝ)), Finset.sum_const, nsmul_eq_mul]
          push_cast
          rfl
  have hv : (pointFamily₂ ι n S T).val x w j = (pointFamily₂ ι n S T).sl x w j +
      (((∑ τ with OvT ι τ w.1, x.1.1 τ j.rev : ℤ) : ℝ) + (cWt ι T w : ℝ) * (j : ℕ)) := by
    unfold Fam.val
    congr 1
    convert hsum using 2
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [hv, hlb]
  show Real.log ‖normalisedRefinement ι x.1.1 w.1 (x.1.2.1 w.1) j‖ / Real.log (uNorm ι w.1) +
      ((j : ℕ) : ℝ) * (Real.log ‖((Ideal.absNorm w.1.asIdeal : ℕ) : Ql p)‖ / Real.log (uNorm ι w.1) - cWt ι T w) + _ = _
  rw [hln]
  field_simp
  ring
end NonPolarizableAndCovers.ReversedExactWeights
end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SphericityFromSlopes
open PointDataEmbeddingTransport PlaceEmbeddingLimit ReversedExactWeights
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {S T : Finset (Pl k)}

variable (ι n S T) in
def nuS (s : T → Fin (n + 1) → ℝ) (w : T) (j : Fin (n + 1)) : ℝ :=
  Real.exp ((s w j - (j : ℕ) * (logNormRatio ι w.1 - cWt ι T w)) * Real.log (uNorm ι w.1))

theorem nu_pos (s : T → Fin (n + 1) → ℝ) (w : T) (j : Fin (n + 1)) : 0 < nuS ι n T s w j := Real.exp_pos _

theorem norm_normalisedRefinement_eq_nuS (hS : Slp) (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) (x : PtD ι n S T) (w : T) (j : Fin (n + 1))
    (h0 : 0 < ‖normalisedRefinement ι x.1.1 w.1 (x.1.2.1 w.1) j‖) :
    ‖normalisedRefinement ι x.1.1 w.1 (x.1.2.1 w.1) j‖ = nuS ι n T ((pointFamily₂ ι n S T).sl x) w j := by
  obtain ⟨u0, u1, -⟩ := uniformiserNorm_spec hS gF (pl.iw w.1 w.2).1
  have L0 : Real.log (uNorm ι w.1) ≠ 0 := (Real.log_neg u0 u1).ne
  unfold nuS
  show _ = Real.exp ((Real.log ‖normalisedRefinement ι x.1.1 w.1 (x.1.2.1 w.1) j‖ / Real.log (uNorm ι w.1) +
    ((j : ℕ) : ℝ) * (logNormRatio ι w.1 - cWt ι T w) - (j : ℕ) * (logNormRatio ι w.1 - cWt ι T w)) * Real.log (uNorm ι w.1))
  rw [add_sub_cancel_right, div_mul_cancel₀ _ L0, Real.exp_log h0]

theorem alpha_ne (x : PtD ι n S T) (w : T) (j : Fin (n + 1)) : x.1.2.1 w.1 j ≠ 0 := by
  obtain ⟨l, D, Y, lam, -, pg⟩ := x.2
  obtain ⟨ρ, -, hρ⟩ := pg.pt.iw w.1 w.2
  exact hρ.1 j

theorem norm_normalisedRefinement_pos (hS : Slp) (pl : IwahoriPlaceSets p S T) (x : PtD ι n S T) (w : T) (j : Fin (n + 1)) :
    0 < ‖normalisedRefinement ι x.1.1 w.1 (x.1.2.1 w.1) j‖ :=
  norm_pos_iff.2 (EigenvalueInterpolation.normFactor_ne _ _ _ _ (alpha_ne x w j) fun τ hτ =>
    ((hS k p ι (n + 1) w.1 (pl.iw w.1 w.2).1).1 τ hτ).2.1)

theorem sph_of (hI : IwahoriRefinements) (hS : Slp) (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) (x : PtD ι n S T) (w : T) {g G : ℕ}
    (hg : ∀ (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (α : Fin (n + 1) → ℂ) τ₀, OvT ι τ₀ w.1 → (∀ τ, Antitone (a τ)) →
      (∀ i j, i < j → a τ₀ j + g ≤ a τ₀ i) → (∀ j, ‖normalisedRefinement ι a w.1 α j‖ = nuS ι n T ((pointFamily₂ ι n S T).sl x) w j) →
      SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w.1) α)
    (hG : g + n ≤ G) (hgap : (pointFamily₂ ι n S T).Gap x w G) :
    ∀ (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y) lam, l.a = x.1.1 → PointWithGaloisRep ι D S T Y lam x.1.2.1 x.1.2.2 →
      ∃ ρ, IsSplitLocalComponent D.q D.M Y w.1 ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = Finset.univ.val.map (x.1.2.1 w.1) := by
  intro l D Y lam la pg
  obtain ⟨ρ, hL, hIw⟩ := pg.pt.iw w.1 w.2
  obtain ⟨τ, hτ, hgp⟩ := hgap
  have hov : OvT ι τ.1 w.1 := hτ ▸ over_placeOfEmbedding τ
  have gap : ∀ i j, i < j → x.1.1 τ.1 j + g ≤ x.1.1 τ.1 i := fun i j hij => by
    have := hgp i j hij
    change exW (x.1.1 τ.1) j + G ≤ exW (x.1.1 τ.1) i at this
    unfold exW at this
    have hi := i.2
    have hj := j.2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    omega
  have un := hg x.1.1 (x.1.2.1 w.1) τ.1 hov (fun τ' => la ▸ l.anti τ') gap
    fun j => norm_normalisedRefinement_eq_nuS hS gF pl x w j (norm_normalisedRefinement_pos hS pl x w j)
  obtain ⟨h1, h2, -⟩ := (hI k w.1 (n + 1) ρ (Nat.succ_pos n) hL.1).2.2 _ hIw
  have sp := h1 un
  exact ⟨ρ, hL, sp, h2 sp⟩
theorem deRham_weights_of_spherical (hL : PlaceSplittingProperties) (hGl : Glue) (hM : SphericalPointProperty) (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) (x : PtD ι n S T) (w : T)
    (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y) lam (la : l.a = x.1.1) (pg : PointWithGaloisRep ι D S T Y lam x.1.2.1 x.1.2.2)
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1)) w.1)) (hρL : IsSplitLocalComponent D.q D.M Y w.1 ρ) (hsp : ρ.Sph) (τ : EmT ι T)
    (hτ : placeUnderEmbedding₂ ι T τ = w) :
    ∃ wt, DRj (chosenEmbeddingOver ι τ.1) x.1.2.2 wt ∧ (∀ i, exW (x.1.1 τ.1) (Fin.last n) ≤ wt i ∧ wt i ≤ exW (x.1.1 τ.1) 0) ∧
      ∑ i, wt i = ∑ i, exW (x.1.1 τ.1) i ∧ (pointFamily₂ ι n S T).sen x τ = weightPolynomial p wt := by
  obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) τ.1
  obtain ⟨w', v', hv⟩ := (hL.2.2.1 k).1 _ h1
  have h3' : LocalLiftingRing.Induces (chosenEmbeddingOver ι τ.1) v'.P := hv ▸ h3
  have hw' : w' = w.1 := InverseTransposeAtComplexPlaces.place_unique_of_over (e ▸ WeightGapFrobenius.ovT_of_induces (ι := ι) v' h3') (hτ ▸ over_placeOfEmbedding τ)
  subst hw'
  obtain ⟨bw, -, hsum, -, -⟩ := hM k p ι n l D S T Y lam x.1.2.1 x.1.2.2 gF pl pg w.1 v' ρ (pl.iw w.1 w.2).1 hρL hsp
  obtain ⟨-, M, hdR, hbox⟩ := bw
  have gl := hGl p (n + 1) k v'.P x.1.2.2 v'.max (hv ▸ h2) pg.att.1
  obtain ⟨wt, hwt, hMj⟩ := (gl.1 M).1 hdR _ h3'
  refine ⟨wt, hwt, fun i => ?_, ?_, ?_⟩
  · have hb := hbox _ h3' (wt i) (by rw [hMj]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
    have e' : ι.toRingHom.comp ((chosenEmbeddingOver ι τ.1).comp (algebraMap k Qb)) = τ.1 := e
    rw [e', la] at hb
    unfold exW
    simp only [Fin.val_last, Nat.sub_self, Fin.val_zero, Nat.sub_zero, Nat.cast_zero, add_zero]
    exact hb
  · have := hsum _ _ h3' hwt
    rw [e, la] at this
    exact this
  · obtain ⟨Q, -, hQ⟩ := gl.2.2.1 _ h3'
    exact (hQ _ (sen_spec hGl x τ.1)).trans (hQ _ (gl.2.1 _ wt h3' hwt)).symm
end NonPolarizableAndCovers.SphericityFromSlopes
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.CharpolyProductCount
variable {K : Type} [NormedField K] {N : ℕ}

theorem inj_of (v : Fin N → ℝ) (hS : IsSidon v) (β : Fin N → K) (hv : ∀ i j, β i = β j → v i = v j) :
    Function.Injective β := by
  intro i j h
  by_contra hne
  let m : Fin N → ℕ := fun t => if t = i then 2 else if t = j then 0 else 1
  have hm : ∀ t, (m t : ℝ) = 1 + (if t = i then 1 else 0) - (if t = j then 1 else 0) := fun t => by
    by_cases a : t = i
    · subst a; simp [m, hne]; norm_num
    · by_cases b : t = j
      · subst b; simp [m, a]
      · simp [m, a, b]
  have s1 : ((∑ t, m t : ℕ) : ℝ) = N := by
    push_cast
    simp only [hm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp
  have s2 : ∑ t, (m t : ℝ) * v t = ∑ t, v t := by
    simp only [hm, sub_mul, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hv i j h]
    ring
  have := hS m (by exact_mod_cast s1) s2 i
  simp [m] at this

theorem prod_count (β : Fin N → K) (hβ : Function.Injective β) (t : Multiset K) (ht : ∀ b ∈ t, ∃ j, β j = b) :
    t.prod = ∏ j, β j ^ t.count (β j) ∧ Multiset.card t = ∑ j, t.count (β j) := by
  have sub : t.toFinset ⊆ Finset.univ.image β := fun b hb => by
    obtain ⟨j, rfl⟩ := ht b (Multiset.mem_toFinset.1 hb)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  constructor
  · rw [Finset.prod_multiset_count, Finset.prod_subset sub fun b _ hb => by
      rw [Multiset.count_eq_zero_of_notMem (fun h => hb (Multiset.mem_toFinset.2 h)), pow_zero],
      Finset.prod_image fun a _ b _ e => hβ e]
  · rw [← Multiset.toFinset_sum_count_eq, Finset.sum_subset sub fun b _ hb =>
      Multiset.count_eq_zero_of_notMem (fun h => hb (Multiset.mem_toFinset.2 h)),
      Finset.sum_image fun a _ b _ e => hβ e]
theorem multiset_eq_of_card_mem_prod (v : Fin N → ℝ) (hS : IsSidon v) (β : Fin N → K) (hβ : Function.Injective β) (L : ℝ) (hL : L ≠ 0)
    (h0 : ∀ j, β j ≠ 0) (hv : ∀ j, v j = Real.log ‖β j‖ / L) : ∀ t : Multiset K, Multiset.card t = N →
    (∀ b ∈ t, b ∈ Finset.univ.val.map β) → t.prod = (Finset.univ.val.map β).prod → t = Finset.univ.val.map β := by
  intro t hc hin hp
  have ht : ∀ b ∈ t, ∃ j, β j = b := fun b hb => by
    obtain ⟨j, -, e⟩ := Multiset.mem_map.1 (hin b hb)
    exact ⟨j, e⟩
  obtain ⟨p1, p2⟩ := prod_count β hβ t ht
  have hsum : ∑ j, t.count (β j) = N := hc ▸ p2.symm
  have hlog : ∑ j, (t.count (β j) : ℝ) * v j = ∑ j, v j := by
    have e1 : Real.log ‖t.prod‖ / L = Real.log ‖(Finset.univ.val.map β).prod‖ / L := by rw [hp]
    rw [p1, Finset.prod_map_val, norm_prod, norm_prod] at e1
    simp only [norm_pow] at e1
    rw [Real.log_prod (fun j _ => pow_ne_zero _ (norm_ne_zero_iff.2 (h0 j))),
      Real.log_prod (fun j _ => norm_ne_zero_iff.2 (h0 j)), Finset.sum_div, Finset.sum_div] at e1
    simp only [norm_pow, Real.log_pow, mul_div_assoc] at e1
    simpa only [hv] using e1
  have hm := hS _ hsum hlog
  refine Multiset.ext.2 fun b => ?_
  by_cases hb : ∃ j, β j = b
  · obtain ⟨j, rfl⟩ := hb
    rw [Multiset.count_map_eq_count' _ _ hβ, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ_val j)]
    exact hm j
  · rw [Multiset.count_eq_zero.2 fun h => hb (ht b h), Multiset.count_eq_zero.2 fun h => hb (by
      obtain ⟨j, -, e⟩ := Multiset.mem_map.1 h
      exact ⟨j, e⟩)]
end NonPolarizableAndCovers.CharpolyProductCount
end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.HeckePolynomialCharpoly
open PointDataEmbeddingTransport PlaceEmbeddingLimit ReversedExactWeights
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ}

theorem hp_map (w : Pl k) (α : Fin (n + 1) → ℂ) :
    (NormalizedHeckePolynomial (n + 1) w (Finset.univ.val.map α)).map ι.symm.toRingHom =
      ((Finset.univ.val.map (beta (ι := ι) w α)).map fun b => X - C b).prod := by
  rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [beta]

theorem det_eq {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p)} (w : Pl k) (α : Fin (n + 1) → ℂ)
    (h : ι A.det = ((Finset.univ.val.map α).map fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * z).prod) :
    A.det = (Finset.univ.val.map (beta (ι := ι) w α)).prod := by
  apply ι.injective
  rw [h, Multiset.map_map, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [beta]

theorem char_A (hLF : LocalCrystallineInputs) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hov : w ∈ ovP k p) {r : Rep (n + 1) (Ol p)}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p)} (α : Fin (n + 1) → ℂ)
    (hES : EichlerShimuraIwahori.PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (Finset.univ.val.map α))) (hA : EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A)
    (hdet : ι A.det = ((Finset.univ.val.map α).map fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * z).prod)
    (ht : ∀ t : Multiset (Ql p), Multiset.card t = n + 1 → (∀ b ∈ t, b ∈ Finset.univ.val.map (beta (ι := ι) w α)) →
      t.prod = (Finset.univ.val.map (beta (ι := ι) w α)).prod → t = Finset.univ.val.map (beta (ι := ι) w α)) :
    A.charpoly = ∏ i, (X - C (beta (ι := ι) w α i)) := by
  have hp : (p : Zb) ∈ v.P := WeightGapFrobenius.p_mem v hov
  obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j (p := p) v.max hp
  obtain ⟨⟨f, hf⟩, hR⟩ := hLF.1 p k w v hp
  obtain ⟨hRD, -⟩ := hR j hj f hf
  have hkil := hES j hj f hf
  have hfm := hA j hj f hf
  have hae := ((hLF.2 p).1.iff (n + 1) _ _ f A _ (GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj) hRD hfm).1 hkil
  rw [hp_map] at hae
  have := (hLF.2 p).2.1 (n + 1) A (Finset.univ.val.map (beta (ι := ι) w α)) (by simp) hae (det_eq w α hdet) ht
  rw [this, Multiset.map_map, Finset.prod_map_val]
  rfl
end NonPolarizableAndCovers.HeckePolynomialCharpoly
end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.LogarithmicSlopeInequality
open PointDataEmbeddingTransport PlaceEmbeddingLimit ReversedExactWeights SphericityFromSlopes
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {S T : Finset (Pl k)}

theorem log_ineq {K : Type} [NormedField K] {N : ℕ} (β : Fin N → K) (h0 : ∀ i, β i ≠ 0) (u : ℝ) (u0 : 0 < u)
    (u1 : u < 1) (J : Finset (Fin N)) (Λ : ℤ) (h : ‖∏ i ∈ J, β i‖ ≤ u ^ Λ) :
    (Λ : ℝ) ≤ ∑ i ∈ J, Real.log ‖β i‖ / Real.log u := by
  have hp : 0 < ‖∏ i ∈ J, β i‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => h0 i)
  have hl := Real.log_le_log hp h
  rw [Real.log_zpow, norm_prod, Real.log_prod (fun i _ => norm_ne_zero_iff.2 (h0 i))] at hl
  rw [← Finset.sum_div, le_div_iff_of_neg (Real.log_neg u0 u1)]
  exact hl

theorem beta_ne₂ (x : PtD ι n S T) (w : T) (j : Fin (n + 1)) : beta (ι := ι) w.1 (x.1.2.1 w.1) j ≠ 0 := by
  have q0 : ((SymplecticTransfer.qv w.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w.1)
  refine (_root_.map_ne_zero _).2 (mul_ne_zero ?_ (alpha_ne x w j))
  exact (Complex.cpow_eq_zero_iff _ _).not.2 fun h => q0 h.1
theorem good (hL : PlaceSplittingProperties) (hLF : LocalCrystallineInputs) (hI : IwahoriRefinements) (hS : Slp) (hGl : Glue) (hM : SphericalPointProperty) (hNH : NewtonAboveHodge₂)
    (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) : ∀ s, ∃ g : ℕ, ∀ x w, (pointFamily₂ ι n S T).sl x = s →
    (pointFamily₂ ι n S T).Gap x w g → IsSidon ((pointFamily₂ ι n S T).val x w) → ∃ W : EmT ι T → Fin (n + 1) → ℤ,
    (∀ τ, (pointFamily₂ ι n S T).pl τ = w → (pointFamily₂ ι n S T).sen x τ = weightPolynomial p (W τ) ∧
      (∀ i, (pointFamily₂ ι n S T).H x τ (Fin.last n) ≤ W τ i ∧ W τ i ≤ (pointFamily₂ ι n S T).H x τ 0) ∧
      ∑ i, W τ i = ∑ i, (pointFamily₂ ι n S T).H x τ i) ∧
    ∀ J : Finset (Fin (n + 1)), (∑ τ with (pointFamily₂ ι n S T).pl τ = w, (lowS (Finset.univ.val.map (W τ)) J.card : ℝ)) ≤
      ∑ j ∈ J, (pointFamily₂ ι n S T).val x w j := by
  intro s
  have ex : ∀ w : T, ∃ g : ℕ, ∀ (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (α : Fin (n + 1) → ℂ) τ₀, OvT ι τ₀ w.1 →
      (∀ τ, Antitone (a τ)) → (∀ i j, i < j → a τ₀ j + g ≤ a τ₀ i) → (∀ j, ‖normalisedRefinement ι a w.1 α j‖ = nuS ι n T s w j) →
      SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w.1) α := fun w => (hS k p ι (n + 1) w.1 (pl.iw w.1 w.2).1).2 _ (nu_pos s w)
  choose gw hgw using ex
  refine ⟨Finset.univ.sup gw + n, fun x w hs hgap hsid => ?_⟩
  obtain ⟨l, D, Y, lam, la, pg⟩ := x.2
  have hg' : gw w + n ≤ Finset.univ.sup gw + n := Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ w)) n
  obtain ⟨ρ, hρL, hsp, hsat⟩ := sph_of hI hS gF pl x w (by rw [hs]; exact hgw w) hg' hgap l D Y lam la pg
  have hW : ∀ τ : EmT ι T, ∃ wt : Fin (n + 1) → ℤ, placeUnderEmbedding₂ ι T τ = w → (DRj (chosenEmbeddingOver ι τ.1) x.1.2.2 wt ∧
      (∀ i, exW (x.1.1 τ.1) (Fin.last n) ≤ wt i ∧ wt i ≤ exW (x.1.1 τ.1) 0) ∧
      ∑ i, wt i = ∑ i, exW (x.1.1 τ.1) i ∧ (pointFamily₂ ι n S T).sen x τ = weightPolynomial p wt) := fun τ => by
    by_cases h : placeUnderEmbedding₂ ι T τ = w
    · obtain ⟨wt, hwt⟩ := deRham_weights_of_spherical hL hGl hM gF pl x w l D Y lam la pg ρ hρL hsp τ h
      exact ⟨wt, fun _ => hwt⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose W hW using hW
  refine ⟨W, fun τ hτ => ⟨(hW τ hτ).2.2.2, (hW τ hτ).2.1, (hW τ hτ).2.2.1⟩, fun J => ?_⟩
  obtain ⟨v⟩ := (hL.2.2.1 k).2.2.1 w.1
  have hov := (pl.iw w.1 w.2).1
  obtain ⟨bw, hES, -, ⟨A, hA⟩, hdet⟩ := hM k p ι n l D S T Y lam x.1.2.1 x.1.2.2 gF pl pg w.1 v ρ hov hρL hsp
  rw [hsat] at hES hdet
  obtain ⟨u0, u1, uτ⟩ := uniformiserNorm_spec hS gF hov
  have L0 : Real.log (uNorm ι w.1) ≠ 0 := (Real.log_neg u0 u1).ne
  have hval := val_eq hS gF pl x w (alpha_ne x w)
  have hinj := CharpolyProductCount.inj_of _ hsid (beta (ι := ι) w.1 (x.1.2.1 w.1)) (fun i j e => by rw [hval, hval, e])
  have hch := HeckePolynomialCharpoly.char_A hLF v hov _ hES hA (hdet A hA)
    (CharpolyProductCount.multiset_eq_of_card_mem_prod _ hsid _ hinj _ L0 (beta_ne₂ x w) hval)
  obtain ⟨τ₀, hτ₀, -⟩ := hgap
  have o0 : OvT ι τ₀.1 w.1 := hτ₀ ▸ over_placeOfEmbedding τ₀
  let W' : (k →+* ℂ) → Fin (n + 1) → ℤ := fun τ => if h : ∃ w' ∈ T, OvT ι τ w' then W ⟨τ, h⟩ else 0
  have hdr : ∀ j, LocalLiftingRing.Induces j v.P → DRj j x.1.2.2 (W' (emb ι k j)) := by
    intro j hj
    have ho : OvT ι (emb ι k j) w.1 := WeightGapFrobenius.ovT_of_induces (ι := ι) v hj
    have hex : ∃ w' ∈ T, OvT ι (emb ι k j) w' := ⟨w.1, w.2, ho⟩
    have hpl : placeUnderEmbedding₂ ι T ⟨_, hex⟩ = w := Subtype.ext (InverseTransposeAtComplexPlaces.place_unique_of_over (over_placeOfEmbedding (ι := ι) ⟨_, hex⟩) ho)
    simp only [W', dif_pos hex]
    obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) (emb ι k j)
    exact (tr_j (ι := ι) hGl pg.att.1 h1 h2 h3 e).1 _ (hW _ hpl).1
  have hnh := hNH k p ι (n + 1) w.1 v x.1.2.2 A _ W' τ₀.1 hov o0 pg.att.1 bw.1 hA hch hinj hdr J
  rw [uτ _ o0] at hnh
  have key := log_ineq _ (beta_ne₂ x w) _ u0 u1 J _ hnh
  rw [Finset.sum_congr rfl fun j _ => hval j]
  refine le_trans (le_of_eq ?_) key
  push_cast
  rw [← sum_E w (fun τ => (lowS (Finset.univ.val.map (W' τ)) J.card : ℝ))]
  refine Finset.sum_congr ?_ fun τ _ => ?_
  · ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  · simp only [W', dif_pos τ.2]
    rfl
end NonPolarizableAndCovers.LogarithmicSlopeInequality
end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SeparatedSenWeightsExact
open PointDataEmbeddingTransport PlaceEmbeddingLimit ReversedExactWeights SphericityFromSlopes
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {S T : Finset (Pl k)}

theorem weightPolynomial_eq_prod {N : ℕ} (u : Fin N → ℤ) :
    weightPolynomial p u = ((Finset.univ.val.map u).map fun z : ℤ => X - C (z : PadicAlgCl p)).prod := by
  rw [weightPolynomial, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem weightPolynomial_congr {N : ℕ} {u u' : Fin N → ℤ} (h : Finset.univ.val.map u = Finset.univ.val.map u') :
    weightPolynomial p u = weightPolynomial p u' := by
  rw [weightPolynomial_eq_prod, weightPolynomial_eq_prod, h]

theorem em_of (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) {w : Pl k} (hw : w ∈ T) :
    ∃ τ : EmT ι T, placeUnderEmbedding₂ ι T τ = ⟨w, hw⟩ := by
  obtain ⟨τ, -, -, h1, -⟩ := gF.two w (pl.iw w hw).1
  exact ⟨⟨τ, w, hw, h1⟩, Subtype.ext (InverseTransposeAtComplexPlaces.place_unique_of_over (over_placeOfEmbedding (ι := ι) ⟨τ, w, hw, h1⟩) h1)⟩

theorem sen_eq_weightPolynomial_of_separated (R : ℕ → Prop) (hL : PlaceSplittingProperties) (hI : IwahoriRefinements) (hS : Slp) (hGl : Glue) (hM : SphericalPointProperty) (hE : ExactWeightsOfSphericalSeparated R)
    (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) (hR : R n) (hH : IsConjugatePlaceTransversal p T) :
    ∀ s, ∃ g : ℕ, ∀ x (W : EmT ι T → Fin (n + 1) → ℤ), (pointFamily₂ ι n S T).sl x = s →
    (∀ τ, (pointFamily₂ ι n S T).Gap x ((pointFamily₂ ι n S T).pl τ) g) →
    (∀ τ, (pointFamily₂ ι n S T).sen x τ = weightPolynomial p (W τ) ∧ IsSeparatedMultiset (Finset.univ.val.map (W τ))) →
    ∀ τ, (pointFamily₂ ι n S T).sen x τ = weightPolynomial p ((pointFamily₂ ι n S T).H x τ) := by
  intro s
  have ex : ∀ w : T, ∃ g : ℕ, ∀ (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (α : Fin (n + 1) → ℂ) τ₀, OvT ι τ₀ w.1 →
      (∀ τ, Antitone (a τ)) → (∀ i j, i < j → a τ₀ j + g ≤ a τ₀ i) → (∀ j, ‖normalisedRefinement ι a w.1 α j‖ = nuS ι n T s w j) →
      SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w.1) α := fun w => (hS k p ι (n + 1) w.1 (pl.iw w.1 w.2).1).2 _ (nu_pos s w)
  choose gw hgw using ex
  refine ⟨Finset.univ.sup gw + n, fun x W hs hgap hW τ => ?_⟩
  obtain ⟨l, D, Y, lam, la, pg⟩ := x.2
  have sph : ∀ w : T, ∃ ρ, IsSplitLocalComponent D.q D.M Y w.1 ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = Finset.univ.val.map (x.1.2.1 w.1) := by
    intro w
    obtain ⟨τ', hτ'⟩ := em_of gF pl w.2
    have hg' : gw w + n ≤ Finset.univ.sup gw + n := Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ w)) n
    have gp := hgap τ'
    change (pointFamily₂ ι n S T).Gap x (placeUnderEmbedding₂ ι T τ') _ at gp
    rw [hτ'] at gp
    exact sph_of hI hS gF pl x w (by rw [hs]; exact hgw w) hg' gp l D Y lam la pg
  have sep : ∀ w ∈ T, ∀ (v : UnitarySimilitudeShimura.Over k w) (j : Qb →+* Ql p) wt, LocalLiftingRing.Induces j v.P → DRj j x.1.2.2 wt →
      IsSeparatedMultiset (Finset.univ.val.map wt) := by
    intro w hw v j wt hj hd
    have ho : OvT ι (emb ι k j) w := WeightGapFrobenius.ovT_of_induces (ι := ι) v hj
    let τ' : EmT ι T := ⟨emb ι k j, w, hw, ho⟩
    obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) (emb ι k j)
    have hd' := (tr_j (ι := ι) hGl pg.att.1 v.max (WeightGapFrobenius.p_mem v (pl.iw w hw).1) hj e.symm).1 wt hd
    have gl := hGl p (n + 1) k _ x.1.2.2 h1 h2 pg.att.1
    obtain ⟨Q, -, hQ⟩ := gl.2.2.1 _ h3
    have e1 : (pointFamily₂ ι n S T).sen x τ' = PhiModuleTheory.T.wPol wt :=
      (hQ _ (sen_spec hGl x τ'.1)).trans (hQ _ (gl.2.1 _ wt h3 hd')).symm
    have e2 := (hW τ').1
    rw [e1] at e2
    rw [ConjugateEmbeddingsAndPlaces.polynomialUnipotentMatrix_inj e2]
    exact (hW τ').2
  obtain ⟨ρ, hρL, hsp, -⟩ := sph (placeUnderEmbedding₂ ι T τ)
  obtain ⟨wt, hDR, -, -, hsen⟩ := deRham_weights_of_spherical hL hGl hM gF pl x (placeUnderEmbedding₂ ι T τ) l D Y lam la pg ρ hρL hsp τ rfl
  obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) τ.1
  obtain ⟨w', v', hv⟩ := (hL.2.2.1 k).1 _ h1
  have h3' : LocalLiftingRing.Induces (chosenEmbeddingOver ι τ.1) v'.P := hv ▸ h3
  have hw' : w' = (placeUnderEmbedding₂ ι T τ).1 := InverseTransposeAtComplexPlaces.place_unique_of_over (e ▸ WeightGapFrobenius.ovT_of_induces (ι := ι) v' h3') (over_placeOfEmbedding τ)
  have hwT : w' ∈ T := hw' ▸ (placeUnderEmbedding₂ ι T τ).2
  have := hE k p ι n l D S T Y lam x.1.2.1 x.1.2.2 gF pl pg hR hH
    (fun w hw => (sph ⟨w, hw⟩).imp fun ρ h => ⟨h.1, h.2.1⟩) sep w' hwT v' _ wt h3' hDR
  rw [e, la] at this
  rw [hsen]
  exact weightPolynomial_congr this
end NonPolarizableAndCovers.SeparatedSenWeightsExact
end
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SenExactWeights
open PointDataEmbeddingTransport PlaceEmbeddingLimit

theorem sen_d (R : ℕ → Prop) (I : SpectralInputs) (hL : PlaceSplittingProperties) (hLF : LocalCrystallineInputs) (hI : IwahoriRefinements) (hS : Slp) (hIG : GaloisWeightInterpolation) (hGl : Glue)
    (hLim : LimitsOfPoints) (hM : SphericalPointProperty) (hNH : NewtonAboveHodge₂) (hSep : Sep) (hE : ExactWeightsOfSphericalSeparated R) : ExpectedSenPolynomials R := by
  intro k _ _ p _ ι n l D S T Y lam α r gF pl pg hR hH w hw v j hj
  let x : PtD ι n S T := ⟨(l.a, α, r), l, D, Y, lam, rfl, pg⟩
  have gd := LogarithmicSlopeInequality.good hL hLF hI hS hGl hM hNH gF pl
  have ok : (pointFamily₂ ι n S T).Ok := ⟨anti, WeightMoveConjugation.exists_near_point_update_weight hIG gF pl, tendsto_coeff_sen_of_near hGl hLim, fun s => ?_,
    SeparatedSenWeightsExact.sen_eq_weightPolynomial_of_separated R hL hI hS hGl hM hE gF pl hR hH⟩
  swap
  · obtain ⟨g, hg⟩ := gd s
    refine ⟨g, fun x w h1 h2 h3 => ?_⟩
    obtain ⟨W, a, b⟩ := hg x w h1 h2 h3
    refine ⟨W, a, fun J => ?_⟩
    convert b J
  let τ : EmT ι T := ⟨emb ι k j, w, hw, WeightGapFrobenius.ovT_of_induces (ι := ι) v hj⟩
  have hx := hSep p n _ _ _ (pointFamily₂ ι n S T) ok x τ
  obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) τ.1
  have := (tr_j (ι := ι) hGl pg.att.1 h1 h2 h3 e).2 _ (sen_spec hGl x τ.1)
  change HasSenPolynomialAt j r ((pointFamily₂ ι n S T).sen x τ) at this
  rw [hx] at this
  exact this
end NonPolarizableAndCovers.SenExactWeights
end
end
section
namespace NonPolarizableAndCovers

theorem senWeightsImplication_holds : NonPolarizableAndCovers.SenWeightsImplication := fun R I hL hLF hI hS hIG hGl hLim hM hNH hSep hE =>
  SenExactWeights.sen_d R I hL hLF hI hS hIG hGl hLim hM hNH hSep hE

theorem exactWeightsForPoints_holds : NonPolarizableAndCovers.ExactWeightsImplication := fun R hL hLM hGl hG hDet hS => ExactWeightsConjugation.exactWeightsForPoints_of_local_inputs R hL hLM hGl hG hDet hS

theorem geoPol_holds : NonPolarizableAndCovers.PolarisedGeometricImplication := fun R hL hGl hT hD hX => PolarisedGeometricWeights.geo_pol R hL hGl hT hD hX

end NonPolarizableAndCovers
end
section
open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SenExactWeightsVariant
open PointDataEmbeddingTransport PlaceEmbeddingLimit ReversedExactWeights SphericityFromSlopes SeparatedSenWeightsExact
section
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {S T : Finset (Pl k)}
theorem sen_eq_weightPolynomial_of_sepT (hL : PlaceSplittingProperties) (hI : IwahoriRefinements) (hS : Slp) (hGl : Glue) (hM : SphericalPointProperty) (hE : ExactWeightsOfProgressionFree)
    (gF : IsGoodField k p ι (n + 1)) (pl : IwahoriPlaceSets p S T) (hH : IsConjugatePlaceTransversal p T) :
    ∀ s, ∃ g : ℕ, ∀ x (W : EmT ι T → Fin (n + 1) → ℤ), (pointFamily₂ ι n S T).sl x = s →
    (∀ τ, (pointFamily₂ ι n S T).Gap x ((pointFamily₂ ι n S T).pl τ) g) →
    (∀ τ, (pointFamily₂ ι n S T).sen x τ = weightPolynomial p (W τ) ∧ IsSeparatedProgressionFree (Finset.univ.val.map (W τ))) →
    ∀ τ, (pointFamily₂ ι n S T).sen x τ = weightPolynomial p ((pointFamily₂ ι n S T).H x τ) := by
  intro s
  have ex : ∀ w : T, ∃ g : ℕ, ∀ (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (α : Fin (n + 1) → ℂ) τ₀, OvT ι τ₀ w.1 →
      (∀ τ, Antitone (a τ)) → (∀ i j, i < j → a τ₀ j + g ≤ a τ₀ i) → (∀ j, ‖normalisedRefinement ι a w.1 α j‖ = nuS ι n T s w j) →
      SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w.1) α := fun w => (hS k p ι (n + 1) w.1 (pl.iw w.1 w.2).1).2 _ (nu_pos s w)
  choose gw hgw using ex
  refine ⟨Finset.univ.sup gw + n, fun x W hs hgap hW τ => ?_⟩
  obtain ⟨l, D, Y, lam, la, pg⟩ := x.2
  have sph : ∀ w : T, ∃ ρ, IsSplitLocalComponent D.q D.M Y w.1 ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = Finset.univ.val.map (x.1.2.1 w.1) := by
    intro w
    obtain ⟨τ', hτ'⟩ := em_of gF pl w.2
    have hg' : gw w + n ≤ Finset.univ.sup gw + n := Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ w)) n
    have gp := hgap τ'
    change (pointFamily₂ ι n S T).Gap x (placeUnderEmbedding₂ ι T τ') _ at gp
    rw [hτ'] at gp
    exact sph_of hI hS gF pl x w (by rw [hs]; exact hgw w) hg' gp l D Y lam la pg
  have sep : ∀ w ∈ T, ∀ (v : UnitarySimilitudeShimura.Over k w) (j : Qb →+* Ql p) wt, LocalLiftingRing.Induces j v.P → DRj j x.1.2.2 wt →
      IsSeparatedProgressionFree (Finset.univ.val.map wt) := by
    intro w hw v j wt hj hd
    have ho : OvT ι (emb ι k j) w := WeightGapFrobenius.ovT_of_induces (ι := ι) v hj
    let τ' : EmT ι T := ⟨emb ι k j, w, hw, ho⟩
    obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) (emb ι k j)
    have hd' := (tr_j (ι := ι) hGl pg.att.1 v.max (WeightGapFrobenius.p_mem v (pl.iw w hw).1) hj e.symm).1 wt hd
    have gl := hGl p (n + 1) k _ x.1.2.2 h1 h2 pg.att.1
    obtain ⟨Q, -, hQ⟩ := gl.2.2.1 _ h3
    have e1 : (pointFamily₂ ι n S T).sen x τ' = PhiModuleTheory.T.wPol wt :=
      (hQ _ (sen_spec hGl x τ'.1)).trans (hQ _ (gl.2.1 _ wt h3 hd')).symm
    have e2 := (hW τ').1
    rw [e1] at e2
    rw [ConjugateEmbeddingsAndPlaces.polynomialUnipotentMatrix_inj e2]
    exact (hW τ').2
  obtain ⟨ρ, hρL, hsp, -⟩ := sph (placeUnderEmbedding₂ ι T τ)
  obtain ⟨wt, hDR, -, -, hsen⟩ := deRham_weights_of_spherical hL hGl hM gF pl x (placeUnderEmbedding₂ ι T τ) l D Y lam la pg ρ hρL hsp τ rfl
  obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) τ.1
  obtain ⟨w', v', hv⟩ := (hL.2.2.1 k).1 _ h1
  have h3' : LocalLiftingRing.Induces (chosenEmbeddingOver ι τ.1) v'.P := hv ▸ h3
  have hw' : w' = (placeUnderEmbedding₂ ι T τ).1 := InverseTransposeAtComplexPlaces.place_unique_of_over (e ▸ WeightGapFrobenius.ovT_of_induces (ι := ι) v' h3') (over_placeOfEmbedding τ)
  have hwT : w' ∈ T := hw' ▸ (placeUnderEmbedding₂ ι T τ).2
  have := hE k p ι n l D S T Y lam x.1.2.1 x.1.2.2 gF pl pg hH
    (fun w hw => (sph ⟨w, hw⟩).imp fun ρ h => ⟨h.1, h.2.1⟩) sep w' hwT v' _ wt h3' hDR
  rw [e, la] at this
  rw [hsen]
  exact weightPolynomial_congr this
end
theorem sen_d (I : SpectralInputs) (hL : PlaceSplittingProperties) (hLF : LocalCrystallineInputs) (hI : IwahoriRefinements) (hS : Slp) (hIG : GaloisWeightInterpolation) (hGl : Glue)
    (hLim : LimitsOfPoints) (hM : SphericalPointProperty) (hNH : NewtonAboveHodge₂) (hSep : Sep2) (hE : ExactWeightsOfProgressionFree) : ExpectedSenPolynomials fun _ => True := by
  intro k _ _ p _ ι n l D S T Y lam α r gF pl pg hR hH w hw v j hj
  let x : PtD ι n S T := ⟨(l.a, α, r), l, D, Y, lam, rfl, pg⟩
  have gd := LogarithmicSlopeInequality.good hL hLF hI hS hGl hM hNH gF pl
  have ok : (pointFamily₂ ι n S T).SeparatedFamilyCondition := ⟨anti, WeightMoveConjugation.exists_near_point_update_weight hIG gF pl, tendsto_coeff_sen_of_near hGl hLim, fun s => ?_,
    sen_eq_weightPolynomial_of_sepT hL hI hS hGl hM hE gF pl hH⟩
  swap
  · obtain ⟨g, hg⟩ := gd s
    refine ⟨g, fun x w h1 h2 h3 => ?_⟩
    obtain ⟨W, a, b⟩ := hg x w h1 h2 h3
    refine ⟨W, a, fun J => ?_⟩
    convert b J
  let τ : EmT ι T := ⟨emb ι k j, w, hw, WeightGapFrobenius.ovT_of_induces (ι := ι) v hj⟩
  have hx := hSep p n _ _ _ (pointFamily₂ ι n S T) ok x τ
  obtain ⟨e, h1, h2, h3⟩ := chosenEmbeddingOver_spec (ι := ι) τ.1
  have := (tr_j (ι := ι) hGl pg.att.1 h1 h2 h3 e).2 _ (sen_spec hGl x τ.1)
  change HasSenPolynomialAt j r ((pointFamily₂ ι n S T).sen x τ) at this
  rw [hx] at this
  exact this
end NonPolarizableAndCovers.SenExactWeightsVariant
theorem NonPolarizableAndCovers.senWeightsAllPlaces_holds : NonPolarizableAndCovers.SenWeightsImplicationVariant := fun I hL hLF hI hS hIG hGl hLim hM hNH hSep hE =>
  NonPolarizableAndCovers.SenExactWeightsVariant.sen_d I hL hLF hI hS hIG hGl hLim hM hNH hSep hE
end
end
