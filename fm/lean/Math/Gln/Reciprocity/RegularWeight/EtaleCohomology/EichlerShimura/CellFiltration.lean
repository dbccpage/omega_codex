import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorLocalisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.CornerCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.ReducedCountTransport
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.LowerHalfCellUnions
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V NearbyCycles.CuttableFiniteFamilies

section sys
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n B : ℕ}
  (S : ExtremeCellSystem (K := K) ν n B)

def lowerHalfUnion (𝒰 : Finset (S.J → ℕ)) : Set S.X.Pt := {y | ∃ d ∈ 𝒰, y ∈ S.low d (1 / 2)}

theorem memLow (d : S.J → ℕ) (y : S.X.Pt) : y ∈ S.low d (1 / 2) ↔ ∀ j, (d j : ℝ) - 1 / 2 < S.Δ.deg j y := by
  simp only [ExtremeCellSystem.low, Set.mem_ofPred_eq]; norm_num

theorem mem_upper_half_iff (d : S.J → ℕ) (y : S.X.Pt) : y ∈ S.upp d (1 / 2) ↔ ∃ j, (d j : ℝ) + 1 / 2 < S.Δ.deg j y := by
  simp only [ExtremeCellSystem.upp, Set.mem_ofPred_eq]; norm_num

theorem cuttable_lower (d : S.J → ℕ) (c : ℚ) : IsCuttable S.Δ (S.low d c) := by
  have := (cuttable_finset_exists_and_forall S.Δ Finset.univ (fun j y => (((d j : ℚ) - c : ℚ) : ℝ) < S.Δ.deg j y)
    (fun j _ => IsCuttable.up j _)).2
  convert this using 1; ext y; simp [ExtremeCellSystem.low]

theorem cuttable_upper (d : S.J → ℕ) (c : ℚ) : IsCuttable S.Δ (S.upp d c) := by
  have := (cuttable_finset_exists_and_forall S.Δ Finset.univ (fun j y => (((d j : ℚ) + c : ℚ) : ℝ) < S.Δ.deg j y)
    (fun j _ => IsCuttable.up j _)).1
  convert this using 1; ext y; simp [ExtremeCellSystem.upp]

theorem cuttable_lowerHalfUnion (𝒰 : Finset (S.J → ℕ)) : IsCuttable S.Δ (lowerHalfUnion S 𝒰) :=
  (cuttable_finset_exists_and_forall S.Δ 𝒰 (fun d y => y ∈ S.low d (1 / 2)) (fun d _ => by simpa using cuttable_lower S d (1 / 2))).1

def UpSt (T : Set S.X.Pt) : Prop := ∀ g y' y, (S.U g).Rel y' y → y ∈ T → y' ∈ T

theorem upLow (d : S.J → ℕ) (c : ℚ) : UpSt S (S.low d c) := fun g y' y h hy j =>
  lt_of_lt_of_le (hy j) (S.mono g j y' y h)

theorem upStable_upper (d : S.J → ℕ) (c : ℚ) : UpSt S (S.upp d c) := fun g y' y h ⟨j, hj⟩ =>
  ⟨j, lt_of_lt_of_le hj (S.mono g j y' y h)⟩

theorem upStable_lowerHalfUnion (𝒰 : Finset (S.J → ℕ)) : UpSt S (lowerHalfUnion S 𝒰) := fun g y' y h ⟨d, hd, hy⟩ =>
  ⟨d, hd, upLow S d _ g y' y h hy⟩

theorem stable_cut₂ (T T' : Set S.X.Pt) (hT : UpSt S T) (hT' : UpSt S T') : (AbstractPiece.cut T T').IsStablePiece S.U :=
  fun g y' y h => ⟨fun hy => absurd hy (Set.notMem_empty y), fun _ _ =>
    ⟨Set.notMem_empty y', hT g y' y h, hT' g y' y h⟩⟩

def TwSt (θ : SemilinearAutomorphism S.X) (T : Set S.X.Pt) : Prop := ∀ y, θ.pt y ∈ T ↔ y ∈ T

theorem twLow {θ : SemilinearAutomorphism S.X} (ok : S.Ok θ) (d : S.J → ℕ) (c : ℚ) : TwSt S θ (S.low d c) := fun y => by
  simp only [ExtremeCellSystem.low, Set.mem_ofPred_eq, ok.1]

theorem twistStable_upper {θ : SemilinearAutomorphism S.X} (ok : S.Ok θ) (d : S.J → ℕ) (c : ℚ) : TwSt S θ (S.upp d c) := fun y => by
  simp only [ExtremeCellSystem.upp, Set.mem_ofPred_eq, ok.1]

theorem twistStable_lowerHalfUnion {θ : SemilinearAutomorphism S.X} (ok : S.Ok θ) (𝒰 : Finset (S.J → ℕ)) : TwSt S θ (lowerHalfUnion S 𝒰) := fun y => by
  simp only [lowerHalfUnion, Set.mem_ofPred_eq]
  exact exists_congr fun d => and_congr_right fun _ => twLow S ok d _ y

theorem twInt {θ : SemilinearAutomorphism S.X} {T T' : Set S.X.Pt} (h : TwSt S θ T) (h' : TwSt S θ T') : TwSt S θ (T ∩ T') :=
  fun y => by simp only [Set.mem_inter_iff, h y, h' y]

theorem twistStable_empty (θ : SemilinearAutomorphism S.X) : TwSt S θ ∅ := fun y => by simp

theorem invCut {θ : SemilinearAutomorphism S.X} {T T' : Set S.X.Pt} (h : TwSt S θ T) (h' : TwSt S θ T') : θ.Inv (AbstractPiece.cut T T') :=
  fun y => ⟨twistStable_empty S θ y, twistStable_empty S θ y, h y, h' y⟩

end sys
end EichlerShimuraIwahori.LowerHalfCellUnions
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.RoundedDegreeUpSets
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.LowerHalfCellUnions

section sys
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n B : ℕ}
  (S : ExtremeCellSystem (K := K) ν n B)

theorem exists_rounded_degree (y : S.X.Pt) (h : ∀ j, (-1 / 2 : ℝ) < S.Δ.deg j y) :
    ∃ e ∈ S.Cl, ∀ j, (e j : ℝ) - 1 / 2 < S.Δ.deg j y ∧ S.Δ.deg j y ≤ e j + 1 / 2 := by
  let e : S.J → ℕ := fun j => (⌈S.Δ.deg j y - 1 / 2⌉).toNat
  have he : ∀ j, (e j : ℝ) = ((⌈S.Δ.deg j y - 1 / 2⌉ : ℤ) : ℝ) := by
    intro j
    have h0 : 0 ≤ ⌈S.Δ.deg j y - 1 / 2⌉ := by
      have h1 := Int.le_ceil (S.Δ.deg j y - 1 / 2)
      have h2 : ((-1 : ℤ) : ℝ) < ((⌈S.Δ.deg j y - 1 / 2⌉ : ℤ) : ℝ) := by push_cast; linarith [h j]
      have h3 : (-1 : ℤ) < ⌈S.Δ.deg j y - 1 / 2⌉ := by exact_mod_cast h2
      omega
    simp only [e]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hb : ∀ j, (e j : ℝ) - 1 / 2 < S.Δ.deg j y ∧ S.Δ.deg j y ≤ e j + 1 / 2 := by
    intro j
    rw [he]
    constructor
    · have := Int.ceil_lt_add_one (S.Δ.deg j y - 1 / 2); linarith
    · have := Int.le_ceil (S.Δ.deg j y - 1 / 2); linarith
  exact ⟨e, S.rounding₂ y e hb, hb⟩

def UpCl (𝒰 : Finset (S.J → ℕ)) : Prop := 𝒰 ⊆ S.Cl ∧ ∀ d ∈ 𝒰, ∀ e ∈ S.Cl, d ≤ e → e ∈ 𝒰

theorem upNext {𝒰 : Finset (S.J → ℕ)} (hU : UpCl S 𝒰) {d : S.J → ℕ} (hd : d ∈ 𝒰) {y : S.X.Pt}
    (hl : y ∈ S.low d (1 / 2)) (hu : y ∈ S.upp d (1 / 2)) : ∃ e ∈ 𝒰, e ≠ d ∧ y ∈ S.low e (1 / 2) := by
  rw [memLow] at hl
  rw [mem_upper_half_iff] at hu
  obtain ⟨e, he, hb⟩ := exists_rounded_degree S y (fun j => by have := hl j; have : (0 : ℝ) ≤ d j := Nat.cast_nonneg _; linarith)
  have hle : d ≤ e := by
    intro j
    have h1 : (d j : ℝ) < e j + 1 := by linarith [hl j, (hb j).2]
    have h2 : d j < e j + 1 := by exact_mod_cast h1
    show d j ≤ e j
    omega
  obtain ⟨j₀, hj₀⟩ := hu
  refine ⟨e, hU.2 d hd e he hle, fun h => ?_, (memLow S e y).2 fun j => (hb j).1⟩
  have := (hb j₀).2
  rw [h] at this
  linarith

theorem minEx {𝒰 : Finset (S.J → ℕ)} (hne : 𝒰.Nonempty) : ∃ d ∈ 𝒰, ∀ e ∈ 𝒰, e ≤ d → e = d := by
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image 𝒰 (fun d => ∑ j, d j) hne
  refine ⟨d, hd, fun e he hle => ?_⟩
  have h1 : ∑ j, e j ≤ ∑ j, d j := Finset.sum_le_sum fun j _ => hle j
  have h2 := hmin e he
  have h3 : ∑ j, e j = ∑ j, d j := le_antisymm h1 h2
  funext j
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 h3 j (Finset.mem_univ j)

section step
variable {𝒰 : Finset (S.J → ℕ)} (hU : UpCl S 𝒰) {d : S.J → ℕ} (hd : d ∈ 𝒰) (hmin : ∀ e ∈ 𝒰, e ≤ d → e = d)
include hU hd hmin

omit hd in
theorem upErase : UpCl S (𝒰.erase d) := by
  refine ⟨(Finset.erase_subset d 𝒰).trans hU.1, fun e he e' he' hle => ?_⟩
  rw [Finset.mem_erase] at he ⊢
  refine ⟨fun h => he.1 (hmin e he.2 (h ▸ hle)), hU.2 e he.2 e' he' hle⟩

omit hU hmin in
theorem subLow : S.low d (1 / 2) ⊆ lowerHalfUnion S 𝒰 := fun _ hy => ⟨d, hd, hy⟩

omit hmin in
theorem lower_inter_upper_subset : S.low d (1 / 2) ∩ S.upp d (1 / 2) ⊆ lowerHalfUnion S (𝒰.erase d) := fun y ⟨hl, hu⟩ => by
  obtain ⟨e, he, hne, hy⟩ := upNext S hU hd hl hu
  exact ⟨e, Finset.mem_erase.2 ⟨hne, he⟩, hy⟩

theorem diffEq : lowerHalfUnion S 𝒰 \ lowerHalfUnion S (𝒰.erase d) = S.low d (1 / 2) \ (S.low d (1 / 2) ∩ S.upp d (1 / 2)) := by
  ext y
  constructor
  · rintro ⟨⟨e, he, hy⟩, hn⟩
    have hed : e = d := by
      by_contra h
      exact hn ⟨e, Finset.mem_erase.2 ⟨h, he⟩, hy⟩
    subst hed
    exact ⟨hy, fun h => hn (lower_inter_upper_subset S hU hd h)⟩
  · rintro ⟨hy, hn⟩
    refine ⟨⟨d, hd, hy⟩, fun ⟨e, he, hye⟩ => ?_⟩
    rw [Finset.mem_erase] at he
    have hnu : y ∉ S.upp d (1 / 2) := fun h => hn ⟨hy, h⟩
    rw [mem_upper_half_iff] at hnu
    push Not at hnu
    rw [memLow] at hye
    have hle : e ≤ d := by
      intro j
      have h1 : (e j : ℝ) < d j + 1 := by linarith [hye j, hnu j]
      have h2 : e j < d j + 1 := by exact_mod_cast h1
      show e j ≤ d j
      omega
    exact he.1 (hmin e he.2 hle)
end step

theorem lowerHalfUnion_all (hnn : ∀ j y, 0 ≤ S.Δ.deg j y) : lowerHalfUnion S S.Cl = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨e, he, hb⟩ := exists_rounded_degree S y (fun j => by linarith [hnn j y])
  exact ⟨e, he, (memLow S e y).2 fun j => (hb j).1⟩

theorem lowerHalfUnion_empty : lowerHalfUnion S ∅ = ∅ := by
  ext y; simp [lowerHalfUnion]

end sys

end EichlerShimuraIwahori.RoundedDegreeUpSets
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.CellFiltrationKilling
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.LowerHalfCellUnions EichlerShimuraIwahori.RoundedDegreeUpSets
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  (hl : IsUnit (l : O)) (hL : LiftP O K)
include hl hL

theorem kills_of_trivial_piece (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) {I : Type} (U : I → ModelCorrespondence A A)
    (u : MvPolynomial I ℤ) (a : AbstractPiece A.Pt) (ha : a.T = a.T') (f : MvPolynomial (Option I) ℤ) (b : ℤ) :
    θ.KlT Λ U u f a b := by
  intro μ s ρ hs _ z
  obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := h1 O K hl hL A
  have hT : TruncationPiece.IsPieceTriple s s s := c8 μ s s s a a a hs hs hs ⟨rfl, rfl, rfl, rfl, rfl, rfl, ha, subset_rfl, ha.symm.le⟩
  have hB : Bdd (μ.B.Ψ Λ) := ⟨0, ((h.md O K hl hL).1 μ.B).2.2.1⟩
  obtain ⟨c, hc⟩ := h.pc.tri hT hB
  rw [h.pc.id s hB] at hc
  have hz : Subsingleton (HS Λ μ.B s b) :=
    Tri.subsingleton_HH_obj3_of_bijective ⟨DerivedArrowOver.id _, DerivedArrowOver.id _, c, hc⟩ (fun m => by simp only [DerivedArrowOver.id_comp]; exact Function.bijective_id) b
  exact ⟨0, Subsingleton.elim _ _⟩

variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

theorem repsCut (h1 : StA1 Λ l) (𝒮 : Finset (Set S.X.Pt)) (h𝒮 : ∀ T ∈ 𝒮, IsCuttable S.Δ T) :
    ∃ μ : ModelModification Λ S.X, ∀ T ∈ 𝒮, ∀ T' ∈ 𝒮, ∃ s, μ.Reps s (AbstractPiece.cut T T') := by
  obtain ⟨c1, c2, -, c4, -⟩ := h1 O K hl hL S.X
  obtain ⟨μ, -, -, hμ⟩ := c1 ν S.J S.Δ (ModelModification.refl Λ S.X) 𝒮 h𝒮
  exact ⟨μ, fun T hT T' hT' => c2 μ (AbstractPiece.cut T T') ⟨∅, (c4 μ).1⟩ ⟨∅, (c4 μ).1⟩ (hμ T hT) (hμ T' hT')⟩

theorem mainT5 (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (t2 : T2 Λ l) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ)
    (f : MvPolynomial (Option S.Gn) ℤ) (b : ℤ)
    (hthk : ∀ d ∈ S.Cl, θ.KlT Λ S.U S.u f (S.thickenedCellPiece d) b) :
    θ.KlT Λ S.U S.u (f ^ B) (AbstractPiece.cut Set.univ ∅) b := by
  have hfam : Fam Λ S.U := ⟨(h.md O K hl hL).2.1 S.X S.qp, S.comm⟩
  have hnn : ∀ j y, 0 ≤ S.Δ.deg j y := (h.mo O K hl hL ν S.X S.J S.Δ).2.2.2.2.2.1
  have hemp : UpSt S ∅ := fun _ _ _ _ h => h
  have iTu : ∀ 𝒰 𝒱 : Finset (S.J → ℕ), θ.Inv (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S 𝒱)) :=
    fun 𝒰 𝒱 => invCut S (twistStable_lowerHalfUnion S ok 𝒰) (twistStable_lowerHalfUnion S ok 𝒱)
  have iTe : ∀ 𝒰 : Finset (S.J → ℕ), θ.Inv (AbstractPiece.cut (lowerHalfUnion S 𝒰) ∅) :=
    fun 𝒰 => invCut S (twistStable_lowerHalfUnion S ok 𝒰) (twistStable_empty S θ)
  have key : ∀ (N : ℕ) (𝒰 : Finset (S.J → ℕ)), 𝒰.card = N → UpCl S 𝒰 →
      θ.KlT Λ S.U S.u (f ^ N) (AbstractPiece.cut (lowerHalfUnion S 𝒰) ∅) b := by
    intro N
    induction N with
    | zero =>
      intro 𝒰 hc _
      rw [Finset.card_eq_zero] at hc
      subst hc
      exact kills_of_trivial_piece hl hL h h1 θ S.U S.u _ (lowerHalfUnion_empty S) _ b
    | succ N ih =>
      intro 𝒰 hc hU
      have hne : 𝒰.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨d, hd, hmin⟩ := minEx S hne
      have hU' := upErase S hU hmin
      have hc' : (𝒰.erase d).card = N := by rw [Finset.card_erase_of_mem hd]; omega
      have hIH := ih _ hc' hU'
      classical
      let 𝒮 : Finset (Set S.X.Pt) := {lowerHalfUnion S 𝒰, lowerHalfUnion S (𝒰.erase d), ∅, S.low d (1 / 2),
        S.low d (1 / 2) ∩ S.upp d (1 / 2)}
      have h𝒮 : ∀ T ∈ 𝒮, IsCuttable S.Δ T := by
        intro T hT
        simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact cuttable_lowerHalfUnion S _
        · exact cuttable_lowerHalfUnion S _
        · exact IsCuttable.emp
        · exact cuttable_lower S d _
        · exact IsCuttable.inf (cuttable_lower S d _) (cuttable_upper S d _)
      obtain ⟨μ, hμ⟩ := repsCut hl hL S h1 𝒮 h𝒮
      have m1 : lowerHalfUnion S 𝒰 ∈ 𝒮 := Finset.mem_insert_self _ _
      have m2 : lowerHalfUnion S (𝒰.erase d) ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have m3 : (∅ : Set S.X.Pt) ∈ 𝒮 :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have m4 : S.low d (1 / 2) ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have m5 : S.low d (1 / 2) ∩ S.upp d (1 / 2) ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      have stThk : (S.thickenedCellPiece d).IsStablePiece S.U := stable_cut₂ S _ _ (upLow S d _)
        (fun g y' y hr hy => ⟨upLow S d _ g y' y hr hy.1, upStable_upper S d _ g y' y hr hy.2⟩)
      have iThk : θ.Inv (S.thickenedCellPiece d) :=
        invCut S (twLow S ok d _) (twInt S (twLow S ok d _) (twistStable_upper S ok d _))
      have hto : (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))).HasPieceMap (S.thickenedCellPiece d) := by
        intro y' y hyy
        subst hyy
        exact ⟨fun hy => absurd hy (Set.notMem_empty _), fun _ _ =>
          ⟨Set.notMem_empty _, fun hy => subLow S hd hy, fun hy => lower_inter_upper_subset S hU hd hy⟩⟩
      have hLeq : (S.thickenedCellPiece d).L = (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))).L := by
        show (∅ : Set S.X.Pt)ᶜ ∩ (S.low d (1 / 2) \ (S.low d (1 / 2) ∩ S.upp d (1 / 2))) =
          (∅ : Set S.X.Pt)ᶜ ∩ (lowerHalfUnion S 𝒰 \ lowerHalfUnion S (𝒰.erase d))
        rw [diffEq S hU hd hmin]
      have hA : θ.KlT Λ S.U S.u f (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))) b := by
        have hc2 := (t2 O K hl hL S.X θ S.Gn S.U hfam ok.2 S.u f 1 b).2.1 _ _ hto (Or.inl ⟨rfl, rfl, hLeq⟩)
          (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) (upStable_lowerHalfUnion S _)) stThk (iTu _ _) iThk
          ⟨μ, _, _, (hμ _ m1 _ m2).choose_spec, (hμ _ m4 _ m5).choose_spec⟩
        exact hc2.2 (hthk d (hU.1 hd))
      have htri := (t2 O K hl hL S.X θ S.Gn S.U hfam ok.2 S.u f (f ^ N) b).1
        (AbstractPiece.cut (lowerHalfUnion S 𝒰) (lowerHalfUnion S (𝒰.erase d))) (AbstractPiece.cut (lowerHalfUnion S 𝒰) ∅) (AbstractPiece.cut (lowerHalfUnion S (𝒰.erase d)) ∅)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Set.empty_subset _,
          fun y ⟨e, he, hy⟩ => ⟨e, Finset.mem_of_mem_erase he, hy⟩⟩
        (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) (upStable_lowerHalfUnion S _)) (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) hemp) (stable_cut₂ S _ _ (upStable_lowerHalfUnion S _) hemp)
        (iTu _ _) (iTe _) (iTe _)
        ⟨μ, _, _, _, (hμ _ m1 _ m2).choose_spec, (hμ _ m1 _ m3).choose_spec, (hμ _ m2 _ m3).choose_spec⟩
      rw [pow_succ']
      exact htri hA hIH
  have hfin := key _ S.Cl rfl ⟨subset_rfl, fun _ _ e he _ => he⟩
  rw [lowerHalfUnion_all S hnn] at hfin
  have hlast := (t2 O K hl hL S.X θ S.Gn S.U hfam ok.2 S.u (f ^ S.Cl.card) (f ^ (B - S.Cl.card)) b).2.2.1 _ hfin
  rwa [← pow_add, Nat.add_sub_cancel' S.card] at hlast

end EichlerShimuraIwahori.CellFiltrationKilling
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
set_option linter.unusedVariables false
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem t5_of (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (t1 : T1 Λ l) (t2 : T2 Λ l) : T5 Λ l := by
  intro O K _ _ _ _ _ hl hL ν n B S _ θ ok f b hthk
  exact EichlerShimuraIwahori.CellFiltrationKilling.mainT5 hl hL S h h1 t2 θ ok f b hthk

end EichlerShimuraIwahori.V

end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ClosedPointImage
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem twist_closedPoint_comp_structureMap {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) (x : A.SpecialFibrePoints₂) :
    (specMapOfRingHom₂ (ResidueField.mapEquiv θ.σ.symm).toRingHom ≫ x.1 ≫ θ.τ) ≫ A.f = specMapOfRingHom₂ (residue O) := by
  rw [Category.assoc, Category.assoc, θ.ov, ← Category.assoc x.1, x.2, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  simp

def twistClosedPointImage {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) (x : A.SpecialFibrePoints₂) : A.SpecialFibrePoints₂ := ⟨_, twist_closedPoint_comp_structureMap θ x⟩

theorem twistClosedPointImage_qr {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) (x : A.SpecialFibrePoints₂) : θ.IsImagePoint x (twistClosedPointImage θ x) := rfl

theorem qr_uniq {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) {x x₁ x₂ : A.SpecialFibrePoints₂} (h₁ : θ.IsImagePoint x x₁) (h₂ : θ.IsImagePoint x x₂) : x₁ = x₂ :=
  Subtype.ext (h₁.trans h₂.symm)

theorem twistClosedPointImage_pt {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) (x : A.SpecialFibrePoints₂) : (twistClosedPointImage θ x).pt = θ.τ.base x.pt := by
  have hc : ∀ p q : PrimeSpectrum (ResidueField O), p = q := fun p q => by
    apply PrimeSpectrum.ext; rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal]
  show θ.τ (x.1 ((specMapOfRingHom₂ (ResidueField.mapEquiv θ.σ.symm).toRingHom) (closedPoint (ResidueField O)))) =
    θ.τ (x.1 (closedPoint _))
  congr 2
  exact hc _ _

theorem val_one (ν : TraitValuation O) : ν.v 1 = 0 := by
  obtain ⟨a, ha, -⟩ := ν.sur 0 le_rfl
  have := nontrivial_of_ne a 0 ha
  have := ν.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  linarith

variable {Λ : Type} [CommRing Λ] {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type}

theorem refl_cut_zero (Δ : DegreeFunctions ν A J) (j : J) : (ModelModification.refl Λ A).Cut Δ j 0 := by
  intro x
  obtain ⟨a, ha⟩ := Δ.cov x
  obtain ⟨a0, ha0, -⟩ := ν.sur 0 le_rfl
  have := nontrivial_of_ne a0 0 ha0
  refine ⟨Δ.U a, a, le_of_eq (by simp [ModelModification.refl]), 1, ha, one_ne_zero, by rw [val_one]; simp, Or.inl ?_⟩
  have : (ModelModification.refl Λ A).B.cst (Δ.U a) 1 = 1 := by simp [IntegralModel₂.cst]
  rw [this]; exact one_dvd _

end EichlerShimuraIwahori.ClosedPointImage
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CellPieceInvariance
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.ClosedPointImage
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type}

theorem rep_union (Δ : DegreeFunctions ν A J)
    (h3 : ∀ T T' S S', (ModelModification.refl Λ A).Rep T S → (ModelModification.refl Λ A).Rep T' S' → (T ⊆ T' ↔ S ⊆ S') ∧
      (ModelModification.refl Λ A).Rep (T ∪ T') (S ∪ S') ∧ (ModelModification.refl Λ A).Rep (T ∩ T') (S ∩ S'))
    (h0 : (ModelModification.refl Λ A).Rep ∅ ∅)
    (hj : ∀ j, ∃ T, (ModelModification.refl Λ A).Rep T {y | ((0 : ℚ) : ℝ) < Δ.deg j y}) (Fs : Finset J) :
    ∃ T, (ModelModification.refl Λ A).Rep T {y | ∃ j ∈ Fs, ((0 : ℚ) : ℝ) < Δ.deg j y} := by
  classical
  refine Finset.induction_on Fs ⟨∅, by convert h0 using 1; ext y; simp⟩ ?_
  intro j Fs _ ih
  obtain ⟨T, hT⟩ := ih
  obtain ⟨T', hT'⟩ := hj j
  refine ⟨T' ∪ T, ?_⟩
  convert (h3 _ _ _ _ hT' hT).2.1 using 1
  ext y
  simp only [Finset.mem_insert, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨i, hi | hi, h⟩
    · subst hi; exact Or.inl h
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨j, Or.inl rfl, h⟩
    · exact ⟨i, Or.inr hi, h⟩

section
variable {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

theorem upp_zero_eq_of_mem_cl (d : S.J → ℕ) (hd : d ∈ S.Cl) :
    S.upp d 0 = {y | ∃ j ∈ Finset.univ.filter (fun j => d j = 0), ((0 : ℚ) : ℝ) < S.Δ.deg j y} := by
  ext y
  simp only [ExtremeCellSystem.upp, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, Rat.cast_zero, add_zero]
  constructor
  · rintro ⟨j, hj⟩
    rcases S.ext d hd j with h | h
    · exact ⟨j, h, by rw [h] at hj; simpa using hj⟩
    · exact absurd hj (not_lt.mpr (h y))
  · rintro ⟨j, h, hj⟩
    exact ⟨j, by rw [h]; simpa using hj⟩

theorem cell_stable (d : S.J → ℕ) : (S.cell₃ d).IsStablePiece S.U := by
  intro g y' y hR
  refine ⟨fun ⟨j, hj⟩ => ⟨j, lt_of_lt_of_le hj (S.mono g j y' y hR)⟩, fun hN hF => ⟨?_, fun _ => trivial, fun h => h.elim⟩⟩
  rintro ⟨j, hj⟩
  have e : S.Δ.deg j y = d j := by
    by_contra hne; exact hN ⟨j, hne⟩
  have h1 := S.mono g j y' y hR
  have h2 : S.Δ.deg j y' ≤ d j := by
    by_contra hlt; exact hF ⟨j, by simpa using lt_of_not_ge hlt⟩
  exact hj (le_antisymm h2 (e ▸ h1))

theorem cell_invariant_of_ok (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ) (d : S.J → ℕ) : θ.Inv (S.cell₃ d) := by
  intro y
  simp [ExtremeCellSystem.cell₃, ExtremeCellSystem.upp, ok.1]

variable {l : ℕ} [CharZero K]

theorem exists_piece_reps_cell (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (d : S.J → ℕ) (hd : d ∈ S.Cl) :
    ∃ s : TruncationPiece S.X.M, (ModelModification.refl Λ S.X).Reps s (S.cell₃ d) ∧ IsSmoothLocusPiece S.X s ∧
      ∀ x ∈ (s.Y : Set S.X.M), (ModelModification.refl Λ S.X).a x ∈ S.Y d := by
  have c := h1 O K hl hL S.X
  have hmo := (h.mo O K hl hL ν S.X S.J S.Δ).2.2.1
  have hj : ∀ j, ∃ T, (ModelModification.refl Λ S.X).Rep T {y | ((0 : ℚ) : ℝ) < S.Δ.deg j y} :=
    fun j => (hmo (ModelModification.refl Λ S.X) j 0 (refl_cut_zero S.Δ j)).1
  obtain ⟨TF, hTF⟩ := rep_union S.Δ (c.2.2.1 (ModelModification.refl Λ S.X)) (c.2.2.2.1 _).1 hj
    (Finset.univ.filter fun j => d j = 0)
  have hF : ∃ T, (ModelModification.refl Λ S.X).Rep T (S.cell₃ d).F := ⟨TF, by
    show (ModelModification.refl Λ S.X).Rep TF (S.upp d 0)
    rw [upp_zero_eq_of_mem_cl S d hd]; exact hTF⟩
  have hN : ∃ T, (ModelModification.refl Λ S.X).Rep T (S.cell₃ d).N := ⟨_, by
    convert SmoothLimitRepresentative.rep_lim (ModelModification.refl Λ S.X) (S.lim d hd) using 1
    ext y; simp [ExtremeCellSystem.cell₃, not_forall]⟩
  obtain ⟨s, hs⟩ := c.2.1 _ _ hF hN ⟨_, (c.2.2.2.1 _).2⟩ ⟨∅, (c.2.2.2.1 _).1⟩
  have : IsIso ((ModelModification.refl Λ S.X).a ∣_ S.Y d) := by
    dsimp only [ModelModification.refl]; infer_instance
  obtain ⟨hlim, hY⟩ := SmoothLimitRepresentative.isLimitPiece_of_offSet_superset (ModelModification.refl Λ S.X) (S.lim d hd) (c.2.2.1 _) s _ hs
    (fun y hy => by simpa [ExtremeCellSystem.cell₃, not_forall] using hy)
  exact ⟨s, hs, hlim, fun x hx => hY hx⟩

end
end EichlerShimuraIwahori.CellPieceInvariance
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IdentityTwistRelation
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.ClosedPointImage EichlerShimuraIwahori.CellPieceInvariance
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] [CharZero K]
  {ν : TraitValuation O} {l : ℕ}

theorem closedPoint_map_refl {A : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) : x.map (ModelModification.refl Λ A).a (ModelModification.refl Λ A).ov = x :=
  Subtype.ext (Category.comp_id x.1)

theorem refl_apply {A : IntegralModel₂ O K} (x : A.M) : (ModelModification.refl Λ A).a x = x := rfl

section
variable {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

theorem exists_correspondence_rl_op (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hg : RealizesWeightedCorrespondence Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    (d : S.J → ℕ) (s : TruncationPiece S.X.M) (hs : (ModelModification.refl Λ S.X).Reps s (S.cell₃ d)) (hlim : IsSmoothLocusPiece S.X s)
    (hY : ∀ x ∈ (s.Y : Set S.X.M), (ModelModification.refl Λ S.X).a x ∈ S.Y d) (g : S.Gn) (ρ : S.X.SpecialFibrePoints₂ → S.X.SpecialFibrePoints₂ →₀ ℤ)
    (hρ : (S.U g).Red (S.Y d) (S.Y d) ρ) :
    ∃ G : WeightedCorrespondence S.X S.X, IsLift (S.U g) (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X) G ∧
      IsRealisedByCorrespondence Λ S.X S.X s s (fun b => G.op Λ s s b) ρ := by
  obtain ⟨G, hG1, hG2, hG3, -⟩ := (h.gc O K hl hL).1 S.X S.X (S.U g) (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X)
  have hGL : IsLift (S.U g) (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X) G := ⟨hG1, hG2, hG3⟩
  have pb : S.X.HasProperBaseChange Λ := (h.md O K hl hL).2.1 _ S.qp
  have : IsIso ((ModelModification.refl Λ S.X).a ∣_ S.Y d) := by
    dsimp only [ModelModification.refl]; infer_instance
  have hinj := ((h.md O K hl hL).1 S.X).2.2.2.2.2.1
  have hfin := (correspondence_finite_fibres (S.U g) (((h.md O K hl hL).1 (S.U g).C).2.2.2.2.2.2.1)).1
  refine ⟨G, hGL, hg O K hl hL S.X S.X G s s ρ pb hlim hlim ?_ ?_ ?_⟩
  · exact (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 S.X (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X) G s s _ _ hs hs _
      (fun y' y hR => (hG1 y' y).mp hR) (cell_stable S d g)
  · exact PointMapFunctoriality.quasiFinite_lift_of_base_counts (S.U g) (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X) G hGL (S.Y d) (S.Y d) hinj ρ hρ hfin s.L (s.Y : Set S.X.M)
      (fun x hx => hY x hx.1) (fun x hx => hY x hx)
  · intro y hy x' hx'
    have := PointMapFunctoriality.red_lift (S.U g) (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X) G hGL (S.Y d) (S.Y d) hinj ρ hρ y
      (hY _ hy.1) x' (hY _ hx'.1)
    convert this using 2 <;> rfl

end

theorem rl_id_single (h : NearbyCycleOperatorFacts Λ l) (hg : RealizesWeightedCorrespondence Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (A : IntegralModel₂ O K) (pb : A.HasProperBaseChange Λ)
    (s : TruncationPiece A.M) (hlim : IsSmoothLocusPiece A s) :
    IsRealisedByCorrespondence Λ A A s s (fun _ => LinearMap.id) fun x => Finsupp.single x 1 := by
  obtain ⟨δ, hδ1, hδ2, hδop⟩ := (h.og O K hl hL).1 A
  have hadm : δ.Adm s s := ((hδop s s).1).mpr (DegreeLocusLimit.le_self s)
  have R := hg O K hl hL A A δ s s (fun x => Finsupp.single x 1) pb hlim hlim hadm ?_ ?_
  · have e : δ.op Λ s s = fun _ => LinearMap.id := by
      funext b; rw [(hδop s s).2 (DegreeLocusLimit.le_self s) b, DegreeLocusLimit.dgo_id h hl hL]
    rwa [e] at R
  · intro x _
    refine (Set.finite_singleton x).subset ?_
    rintro x' ⟨-, y', y, hr, rfl, rfl⟩
    rw [(hδ1 y' y).mp hr]; rfl
  · intro y _ x' _
    rw [hδ2, LinearMap.id_apply, Finsupp.mapDomain_single]

end EichlerShimuraIwahori.IdentityTwistRelation
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CellRelationImage
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.ClosedPointImage EichlerShimuraIwahori.CellPieceInvariance EichlerShimuraIwahori.IdentityTwistRelation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] [CharZero K]
  {ν : TraitValuation O} {l : ℕ}

theorem twistClosedPointImage_L {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) (s : TruncationPiece A.M) (hpre : s.pre θ.τ = s) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L) :
    (twistClosedPointImage θ x).pt ∈ s.L := by
  rw [twistClosedPointImage_pt]
  have eY : θ.τ.base ⁻¹' (s.Y : Set A.M) = s.Y := congrArg (fun s : TruncationPiece A.M => (s.Y : Set A.M)) hpre
  have eT : θ.τ.base ⁻¹' s.t.T = s.t.T := congrArg (fun s : TruncationPiece A.M => s.t.T) hpre
  have eT' : θ.τ.base ⁻¹' s.t.T' = s.t.T' := congrArg (fun s : TruncationPiece A.M => s.t.T') hpre
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · have : x.pt ∈ θ.τ.base ⁻¹' (s.Y : Set A.M) := by rw [eY]; exact h1
    exact this
  · have : x.pt ∈ θ.τ.base ⁻¹' s.t.T := by rw [eT]; exact h2
    exact this
  · intro h
    apply h3
    have : x.pt ∈ θ.τ.base ⁻¹' s.t.T' := h
    rwa [eT'] at this

section
variable {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

theorem rel_cell (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (ht : T1 Λ l) (hτ : PullbackRealisedByPointCounts Λ l) (hg : RealizesWeightedCorrespondence Λ l) (hc : RealisationComposition Λ l)
    (hn : RealizesLinearCombination Λ l) (hz : RealisationZeroWeights Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (θ : SemilinearAutomorphism S.X) (p r : ℕ) (ok : S.Ok θ)
    (fr : θ.Fr p r) (d : S.J → ℕ) (hd : d ∈ S.Cl) (g₁ g₂ : S.Gn) (c : ℤ) (hcr : S.CellTwistedOperatorRelation θ d g₁ g₂ c) (b : ℤ) :
    θ.KlT Λ S.U S.u (S.pol g₁ g₂ c) (S.cell₃ d) b := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, hrel⟩ := hcr
  obtain ⟨s, hs, hlim, hY⟩ := exists_piece_reps_cell S h h1 hl hL d hd
  have fam : Fam Λ S.U := ⟨(h.md O K hl hL).2.1 _ S.qp, S.comm⟩
  have T1c := ht O K hl hL S.X θ S.Gn S.U fam ok.2
  obtain ⟨ρ₀, hρ₀, -⟩ := T1c.1 (ModelModification.refl Λ S.X) s (S.cell₃ d) b hs (cell_stable S d) (cell_invariant_of_ok S θ ok d)
  obtain ⟨hpre, hT⟩ := T1c.2.2.2 s (S.cell₃ d) b _ hs (cell_invariant_of_ok S θ ok d) hρ₀.2
  refine T1c.2.2.1 (ModelModification.refl Λ S.X) s (S.cell₃ d) b ρ₀ _ _ hs (cell_stable S d) (cell_invariant_of_ok S θ ok d) hρ₀ fun z => ⟨0, ?_⟩
  obtain ⟨G1, hG1, R1⟩ := exists_correspondence_rl_op S h h1 hg hl hL d s hs hlim hY g₁ ρ₁ h₁
  obtain ⟨G2, hG2, R2⟩ := exists_correspondence_rl_op S h h1 hg hl hL d s hs hlim hY g₂ ρ₂ h₂
  have pb : S.X.HasProperBaseChange Λ := fam.pb
  have Rθ := hτ O K hl hL S.X θ p r s (twistClosedPointImage θ) fr hlim hpre (twistClosedPointImage_qr θ)
  have RA := hc O K hl hL S.X S.X S.X s s s _ _ _ _ pb pb R1 Rθ
    (fun x hx x' hx' => Finsupp.single_eq_of_ne (fun e => hx' (e ▸ twistClosedPointImage_L θ s hpre x hx)))
  have RD := hn O K hl hL S.X S.X s s _ _ _ _ 1 (-c) pb RA R2
  have hz0 := hz O K hl hL S.X S.X s s _ _ RD (fun x hx x' hx' => by
    have hxY : x.pt ∈ S.Y d := hY _ hx.1
    have e := hrel x (twistClosedPointImage θ x) hxY (twistClosedPointImage_qr θ x)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, lin, Finsupp.linearCombination_single, one_smul, e,
      smul_eq_mul]
    ring) b
  have e1 : ρ₀ (MvPolynomial.X (some g₁)) = G1.op Λ s s b := by
    refine Eq.trans ?_ (hρ₀.1 g₁ G1 hG1); simp
  have e2 : ρ₀ (MvPolynomial.X (some g₂)) = G2.op Λ s s b := by
    refine Eq.trans ?_ (hρ₀.1 g₂ G2 hG2); simp
  have eC : ρ₀ (MvPolynomial.C c) = (c : Module.End Λ _) := eq_intCast (ρ₀.comp MvPolynomial.C) c
  have key : ∀ w : HS Λ S.X s b, (TruncationPiece.lo s s (psi Λ θ.τ θ.τG θ.w)).act (G1.op Λ s s b w) b +
      -(c • G2.op Λ s s b w) = 0 := fun w => by
    have hzz := congrArg (fun f => f w) hz0
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, one_smul, neg_smul,
      LinearMap.zero_apply, LinearMap.neg_apply] at hzz
    exact hzz
  rw [pow_zero, one_mul, ExtremeCellSystem.pol, mul_comm (MvPolynomial.X (some g₁)), map_sub, map_mul, map_mul, e1, e2, eC]
  change ρ₀ (MvPolynomial.X none) (G1.op Λ s s b z) -
    (c : Module.End Λ (HS Λ (ModelModification.refl Λ S.X).B s b)) (G2.op Λ s s b z) = 0
  have a1 := hT (G1.op Λ s s b z)
  have a2 : (c : Module.End Λ (HS Λ (ModelModification.refl Λ S.X).B s b)) (G2.op Λ s s b z) = c • G2.op Λ s s b z :=
    Module.End.intCast_apply _ _
  exact (congrArg₂ (· - ·) a1 a2).trans ((sub_eq_add_neg _ _).trans (key z))

end
end EichlerShimuraIwahori.CellRelationImage
end
end
