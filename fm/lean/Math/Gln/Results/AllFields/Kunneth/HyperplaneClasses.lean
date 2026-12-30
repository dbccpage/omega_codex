import Gln.Results.Clauses.Motives.Correspondences.ChowUnconditionalSteps
import Gln.Results.Clauses.Motives.TraceMap.Product
import Gln.Results.Clauses.Motives.TraceMap.LinearSubspaceWeights

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.One

open Formula (pull_pull exists_point)

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] {T : Scheme.{0}} {n N : ℕ}

theorem cup_prod (a b : H ℓ T 2) (d e : ℕ) : ∀ (N : ℕ) (_ : d + e = N) (h),
    adicCupProduct (2 * N) h (prod d fun _ => a) (prod e fun _ => b) = prod N fun i => if i.1 < d then a else b := by
  induction e with
  | zero =>
    intro N c h
    obtain rfl : d = N := c
    rw [Section.cup_one (st_cup ℓ) h _ _ rfl (Product.prod_nil _).symm]
    exact congrArg (prod d) (funext fun i => (ite_eq_left i.2).symm)
  | succ e ih =>
    intro N c h
    obtain rfl : d + e + 1 = N := c
    rw [Section.prod_succ, Product.prod_succ _ (fun i => if i.1 < d then a else b) rfl, ← ih (d + e) rfl (by omega), (st_cup ℓ).assoc _ (by omega) _ h,
      ite_eq_right (by simp)]

theorem prod_cover (n : ℕ) : ∀ (T : Scheme.{0}) (z : Fin n → H ℓ T 2) (U : Fin n → T.Opens), (∀ i, pull (U i).ι 2 (z i) = 0) → (∀ t, ∃ i, t ∈ U i) → prod n z = 0 := by
  induction n with
  | zero =>
    intro T z U _ cover
    have : IsEmpty T := ⟨fun t => (cover t).elim fun i _ => i.elim0⟩
    exact ((st_cup ℓ).empty T _).elim _ _
  | succ n ih =>
    intro T z U zero cover
    let ι := (Scheme.IdealSheafData.vanishingIdeal (X := T) (U (Fin.last n)).compl).subschemeι
    have range : Set.range ι = (U (Fin.last n) : Set T)ᶜ := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    rw [Product.prod_succ z _ rfl, (st_cup ℓ).comm _ (by omega), (Leaves.vanish.1 T _ _ (U (Fin.last n)).ι ι fun t => by
      rw [range, Scheme.Opens.range_ι]; exact em _).2 ℓ _ _ _ _ _ _ (zero _), smul_zero]
    rw [(st_cup ℓ).pull_prod]
    refine ih _ _ (fun i => ι ⁻¹ᵁ U i.castSucc) (fun i => ?_) fun t => ?_
    · rw [pull_pull, ← morphismRestrict_ι, ← pull_pull, Fin.init, zero, map_zero]
    · obtain ⟨i, hi⟩ := cover (ι t)
      cases i using Fin.lastCases with
      | last => exact (range.le ⟨t, rfl⟩ hi).elim
      | cast i => exact ⟨i, hi⟩

def Holds (U : T.Opens) (k : T ⟶ Space κ N) (l : Fin (N + 1)) : Prop :=
  ∀ (L : Type) [Field L] (s : Sp L ⟶ T) (a : Fin (N + 1) → L), HasCoords (B := .of L) (s ≫ k) a → a l ≠ 0 → Set.range s ⊆ U

theorem projection (k : T ⟶ Space κ N) (r : Fin (n + 1) → Fin (N + 1)) : ∃ (U : T.Opens) (k' : U.toScheme ⟶ Space κ n), IsLinear (U.ι ≫ k) k' ∧ (∀ l, Holds U k (r l)) ∧
    ∀ (L : Type) [Field L] (s : Sp L ⟶ U) (a : Fin (N + 1) → L), HasCoords (B := .of L) (s ≫ U.ι ≫ k) a → HasCoords (B := .of L) (s ≫ k') (a ∘ r) := by
  let M : Matrix (Fin (n + 1)) (Fin (N + 1)) κ := Matrix.of fun l m => if r l = m then 1 else 0
  have e (L : Type) [Field L] (ρ : κ →+* L) (a : Fin (N + 1) → L) : M.map ρ *ᵥ a = a ∘ r := funext fun l => by simp [M, Matrix.mulVec, dotProduct, apply_ite ρ]
  obtain ⟨U, k', hk, hU, -⟩ := LinearSegreMaps.linear M k
  refine ⟨U, k', ⟨hk.1, M, fun L _ => hk.2 L⟩, fun l L _ s a ha ne => ?_, fun L _ s a ha => ?_⟩
  · obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (B := .of L) (s ≫ k ≫ Space.π κ N)
    exact (hU L ρ s a hρ ha).2 fun zero => ne (congrFun ((e L ρ a).symm.trans zero) l)
  · obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (B := .of L) (s ≫ (U.ι ≫ k) ≫ Space.π κ N)
    exact e L ρ a ▸ hk.2 L ρ s a hρ ha

variable (h : Hyper ℓ κ) {k : T ⟶ Space κ N}

theorem agree [IsReduced T] {f : T ⟶ Space κ n} (base : k ≫ Space.π κ N = f ≫ Space.π κ n) {r : Fin (n + 1) → Fin (N + 1)} {L : Type} [Field L] {s : Sp L ⟶ T} [IsDominant s]
    {a : Fin (N + 1) → L} (hk : HasCoords (B := .of L) (s ≫ k) a) (hf : HasCoords (B := .of L) (s ≫ f) (a ∘ r)) :
    ∃ U : T.Opens, pull U.ι 2 (pull f 2 (h.h n) - pull k 2 (h.h N)) = 0 ∧ ∀ l, Holds U k (r l) := by
  obtain ⟨U, k', lin, hU, coords⟩ := projection k r
  obtain ⟨l, hl⟩ := hf.unit
  obtain ⟨s, rfl⟩ : ∃ s' : Sp L ⟶ U, s' ≫ U.ι = s := ⟨_, IsOpenImmersion.lift_fac U.ι s ((hU l L s a hk hl.ne_zero).trans U.range_ι.ge)⟩
  have := IsDominant.of_comp_of_isOpenImmersion s U.ι
  have := Formula.separated (κ := κ) n
  rw [Category.assoc] at hk hf
  obtain rfl : k' = U.ι ≫ f := ext_of_isDominant s ((coords L s a hk).ext hf (by simp only [Category.assoc, lin.1, base]))
  exact ⟨U, by rw [map_sub, pull_pull, pull_pull, h.linear lin, sub_self], hU⟩

theorem prod_eq [IsAlgClosed κ] (hℓ : (ℓ : κ) ≠ 0) (z : Fin N → H ℓ T 2)
    (hz : ∀ i, ∃ U : T.Opens, pull U.ι 2 (z i - pull k 2 (h.h N)) = 0 ∧ Holds U k 0 ∧ Holds U k i.succ) : prod N z = prod N fun _ => pull k 2 (h.h N) := by
  choose U zero h₀ h₁ using hz
  choose V k' lin h₂ _ using fun i : Fin N => projection (n := 0) k fun _ => i.succ
  have := Product.vanish st_cup Leaves.space (𝟙 (Space κ 0)) ℓ hℓ 2 two_pos
  obtain ⟨μ, hμ⟩ := (st_cup ℓ).multilinear T N
  rw [← hμ, ← hμ, ← sub_add_cancel z fun _ => pull k 2 (h.h N), μ.map_add_univ, Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _), Finset.piecewise_empty]
  intro S _ ne
  rw [hμ]
  refine prod_cover N T _ (S.piecewise U V) (fun i => ?_) fun t => ?_
  · by_cases c : i ∈ S
    · rw [S.piecewise_eq_of_mem _ _ c, S.piecewise_eq_of_mem _ _ c]
      exact zero i
    · rw [S.piecewise_eq_of_notMem _ _ c, S.piecewise_eq_of_notMem _ _ c, pull_pull, ← h.linear (lin i), Subsingleton.elim (h.h 0) 0, map_zero]
  · obtain ⟨L, _, s, hs⟩ := exists_point t
    obtain ⟨a, ha⟩ := exists_coords_field (s ≫ k)
    obtain ⟨l, hl⟩ := ha.unit
    obtain ⟨i, hi⟩ : ∃ i, Holds (S.piecewise U V i) k l := by
      cases l using Fin.cases with
      | zero => exact (Finset.nonempty_iff_ne_empty.2 ne).imp fun i c => S.piecewise_eq_of_mem U V c ▸ h₀ i
      | succ i => exact ⟨i, (em (i ∈ S)).elim (fun c => S.piecewise_eq_of_mem U V c ▸ h₁ i) fun c => S.piecewise_eq_of_notMem U V c ▸ h₂ i 0⟩
    exact ⟨i, hi L s a ha (IsUnit.ne_zero (M₀ := L) hl) (hs.ge rfl)⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor.One
