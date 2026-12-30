import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace IwahoriModel.FrobeniusReducedCount
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def redCnt {A : IntegralModel₂ O K} (γ : ModelCorrespondence A A) (L : Set A.M) (y : A.Pt) : A.SpecialFibrePoints₂ →₀ ℤ :=
  Finsupp.filter (fun x' => x'.pt ∈ L) ((γ.hk (Finsupp.single y 1)).mapDomain Pt.red)

def redOf {A : IntegralModel₂ O K} (γ : ModelCorrespondence A A) (L : Set A.M) (x : A.SpecialFibrePoints₂) : A.SpecialFibrePoints₂ →₀ ℤ :=
  if h : x.pt ∈ L ∧ ∃ y : A.Pt, y.red = x then redCnt γ L h.2.choose else 0

theorem redOf_eq {A : IntegralModel₂ O K} (γ : ModelCorrespondence A A) (L : Set A.M)
    (W : ∀ y y₂ : A.Pt, y.red = y₂.red → y.red.pt ∈ L → redCnt γ L y = redCnt γ L y₂)
    (y : A.Pt) (hy : y.red.pt ∈ L) : redOf γ L y.red = redCnt γ L y := by
  have h : y.red.pt ∈ L ∧ ∃ y' : A.Pt, y'.red = y.red := ⟨hy, y, rfl⟩
  rw [redOf, dif_pos h]
  have hc := h.2.choose_spec
  exact W _ _ hc (by rw [hc]; exact hy)

theorem red_of {A : IntegralModel₂ O K} (γ : ModelCorrespondence A A) (L : Set A.M)
    (W : ∀ y y₂ : A.Pt, y.red = y₂.red → y.red.pt ∈ L → redCnt γ L y = redCnt γ L y₂) :
    γ.Red L L (redOf γ L) := by
  intro y hy
  rw [redOf_eq γ L W y hy]
  exact ⟨fun x' hx => by rw [redCnt, Finsupp.filter_apply, if_pos hx],
    fun x' hx => by rw [redCnt, Finsupp.filter_apply, if_neg hx]⟩

theorem qr_red {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) (y : A.Pt) (x' : A.SpecialFibrePoints₂) (h : θ.IsImagePoint y.red x') : x' = (θ.pt y).red := by
  apply Subtype.ext
  rw [h]
  change specMapOfRingHom₂ (ResidueField.mapEquiv θ.σ.symm).toRingHom ≫ (specMapOfRingHom₂ (residue O) ≫ y.1) ≫ θ.τ =
    specMapOfRingHom₂ (residue O) ≫ (specMapOfRingHom₂ θ.σ.symm.toRingHom ≫ y.1 ≫ θ.τ)
  have e : specMapOfRingHom₂ (ResidueField.mapEquiv θ.σ.symm).toRingHom ≫ specMapOfRingHom₂ (residue O) =
      specMapOfRingHom₂ (residue O) ≫ specMapOfRingHom₂ θ.σ.symm.toRingHom := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
  simp only [Category.assoc]
  rw [reassoc_of% e]

variable {ν : TraitValuation O} {n B : ℕ}
def ReducedCountsCompatible (S : ExtremeCellSystem (K := K) ν n B) (θ : SemilinearAutomorphism S.X) (d : S.J → ℕ) (g₁ g₂ : S.Gn) (c : ℤ) : Prop :=
  (∀ y y₂ : S.X.Pt, y.red = y₂.red → y.red.pt ∈ S.Y d →
    redCnt (S.U g₁) (S.Y d) y = redCnt (S.U g₁) (S.Y d) y₂) ∧
  (∀ y y₂ : S.X.Pt, y.red = y₂.red → y.red.pt ∈ S.Y d →
    redCnt (S.U g₂) (S.Y d) y = redCnt (S.U g₂) (S.Y d) y₂) ∧
  ∀ y : S.X.Pt, y.red.pt ∈ S.Y d → redCnt (S.U g₁) (S.Y d) (θ.pt y) = c • redCnt (S.U g₂) (S.Y d) y
theorem cell_relation_of_reduced_counts (S : ExtremeCellSystem (K := K) ν n B) (θ : SemilinearAutomorphism S.X) (d : S.J → ℕ) (g₁ g₂ : S.Gn) (c : ℤ)
    (lift : ∀ x : S.X.SpecialFibrePoints₂, x.pt ∈ S.Y d → ∃ y : S.X.Pt, y.red = x)
    (hL : ∀ y : S.X.Pt, y.red.pt ∈ S.Y d → (θ.pt y).red.pt ∈ S.Y d)
    (W₁ : ∀ y y₂ : S.X.Pt, y.red = y₂.red → y.red.pt ∈ S.Y d →
      redCnt (S.U g₁) (S.Y d) y = redCnt (S.U g₁) (S.Y d) y₂)
    (W₂ : ∀ y y₂ : S.X.Pt, y.red = y₂.red → y.red.pt ∈ S.Y d →
      redCnt (S.U g₂) (S.Y d) y = redCnt (S.U g₂) (S.Y d) y₂)
    (R : ∀ y : S.X.Pt, y.red.pt ∈ S.Y d →
      redCnt (S.U g₁) (S.Y d) (θ.pt y) = c • redCnt (S.U g₂) (S.Y d) y) :
    S.CellTwistedOperatorRelation θ d g₁ g₂ c := by
  refine ⟨redOf (S.U g₁) (S.Y d), redOf (S.U g₂) (S.Y d), red_of _ _ W₁, red_of _ _ W₂, fun x x' hx hq => ?_⟩
  obtain ⟨y, rfl⟩ := lift x hx
  rw [qr_red θ y x' hq, redOf_eq _ _ W₁ _ (hL y hx), redOf_eq _ _ W₂ _ hx]
  exact R y hx
end IwahoriModel.FrobeniusReducedCount
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure

theorem FrobeniusReducedCount.mapDomain_finsum {α β γ : Type*} (h : β → γ) (u : α → ℤ) (a : α → β) :
    (∑ᶠ i, u i • Finsupp.single (a i) (1 : ℤ)).mapDomain h = ∑ᶠ i, u i • Finsupp.single (h (a i)) (1 : ℤ) := by
  have e1 : ∀ (b : β) (n : ℤ), n • Finsupp.single b (1 : ℤ) = Finsupp.single b n := fun b n => by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have e2 : ∀ (b : γ) (n : ℤ), n • Finsupp.single b (1 : ℤ) = Finsupp.single b n := fun b n => by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [e1, e2]
  by_cases hs : (Function.support fun i => Finsupp.single (a i) (u i)).Finite
  · rw [← Finsupp.mapDomain.addMonoidHom_apply, (Finsupp.mapDomain.addMonoidHom h).map_finsum hs]
    congr 1; funext i
    simp [Finsupp.mapDomain_single]
  · have hs' : ¬ (Function.support fun i => Finsupp.single (h (a i)) (u i)).Finite := by
      have : (Function.support fun i => Finsupp.single (h (a i)) (u i)) =
          Function.support fun i => Finsupp.single (a i) (u i) := by
        ext i; simp [Finsupp.single_eq_zero]
      rw [this]; exact hs
    rw [finsum_of_infinite_support hs, finsum_of_infinite_support hs', Finsupp.mapDomain_zero]

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem FrobeniusReducedCount.reducedCount_integralPoint_eq {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) (c : UnitarySimilitudeGroupType B C)
    (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X) (hU : ActsByHeckeFunctions b c U) (g : Fin (N + 1) × Bool) (L : Set b.X.M)
    (p : T.Pt) : FrobeniusReducedCount.redCnt (U g) L (b.ptI p) = Finsupp.filter (fun x' => x'.pt ∈ L)
      (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (b.ptI (T.act p δ.out)).red (1 : ℤ)) := by
  rw [FrobeniusReducedCount.redCnt, hU.1 g p, FrobeniusReducedCount.mapDomain_finsum]

theorem FrobeniusReducedCount.wd_of {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) (c : UnitarySimilitudeGroupType B C)
    (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X) (hU : ActsByHeckeFunctions b c U) (g : Fin (N + 1) × Bool) (L : Set b.X.M)
    (h : ∀ p p₂ : T.Pt, (b.ptI p).red = (b.ptI p₂).red → (b.ptI p).red.pt ∈ L →
      Finsupp.filter (fun x' => x'.pt ∈ L)
        (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (b.ptI (T.act p δ.out)).red (1 : ℤ)) =
      Finsupp.filter (fun x' => x'.pt ∈ L)
        (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (b.ptI (T.act p₂ δ.out)).red (1 : ℤ))) :
    ∀ y y₂ : b.X.Pt, y.red = y₂.red → y.red.pt ∈ L → FrobeniusReducedCount.redCnt (U g) L y = FrobeniusReducedCount.redCnt (U g) L y₂ := by
  intro y y₂ he hy
  obtain ⟨p, rfl⟩ := b.ptI_surj y
  obtain ⟨p₂, rfl⟩ := b.ptI_surj y₂
  rw [FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU, FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU]
  exact h p p₂ he hy
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure

def FrobeniusReducedCount.cellIndex₂ {N : ℕ} [NeZero N] (d : Fin (N - 1) → ℕ) : Fin N :=
  ⟨Nat.find (⟨N - 1, Or.inl le_rfl⟩ : ∃ m, N - 1 ≤ m ∨ ∃ h : m < N - 1, d ⟨m, h⟩ = 1),
    lt_of_le_of_lt (Nat.find_min' _ (Or.inl le_rfl)) (Nat.sub_lt (NeZero.pos N) one_pos)⟩

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def CellReducedFrobeniusCount : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → EtOne → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd
  (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict comm card rounding₂ lim ext, ActsByHeckeFunctions b c U → DegF D b Δ → ∀ tw,
  IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw → ∀ (g : G) hg, IsFrob k v.P g⁻¹ → ∀ d ∈ Cl,
  ∀ y : b.X.Pt, y.red.pt ∈ (Y d : Set b.X.M) →
    FrobeniusReducedCount.redCnt (U ((FrobeniusReducedCount.cellIndex₂ d).succ, false)) (Y d) ((tw g hg).pt y) =
      ((qw w : ℤ) ^ (N - 1 - (FrobeniusReducedCount.cellIndex₂ d : ℕ))) • FrobeniusReducedCount.redCnt (U ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true)) (Y d) y
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem FrobeniusReducedCount.finsum_mem_add_le_of_subset {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {A B : Set α} (hAB : A ⊆ B)
    (hB : (B ∩ Function.support f).Finite) {x : α} (hx : x ∈ B) (hxA : x ∉ A) :
    ∑ᶠ y ∈ A, f y + f x ≤ ∑ᶠ y ∈ B, f y := by
  have hA' : insert x A ⊆ B := Set.insert_subset hx hAB
  have hfA : (A ∩ Function.support f).Finite := hB.subset (Set.inter_subset_inter_left _ hAB)
  have e1 : ∑ᶠ y ∈ insert x A, f y = f x + ∑ᶠ y ∈ A, f y := finsum_mem_insert' f hxA hfA
  have hsplit : B = insert x A ∪ (B \ insert x A) := (Set.union_sdiff_cancel hA').symm
  have e2 : ∑ᶠ y ∈ B, f y = ∑ᶠ y ∈ insert x A, f y + ∑ᶠ y ∈ B \ insert x A, f y := by
    conv_lhs => rw [hsplit]
    exact finsum_mem_union' Set.disjoint_sdiff_right (hB.subset (Set.inter_subset_inter_left _ hA'))
      (hB.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))
  have h0 : 0 ≤ ∑ᶠ y ∈ B \ insert x A, f y := finsum_nonneg fun y => finsum_nonneg fun _ => hf y
  linarith

theorem FrobeniusReducedCount.tor_zero (y : Fin N → Ew k w) : ((y : Fin N → Ew k w) : TorsionPointQuotient k w N) = 0 ↔ IsIntegralVector₆ y :=
  QuotientAddGroup.eq_zero_iff y

theorem FrobeniusReducedCount.lt_one_le {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.mpr (by omega)

theorem FrobeniusReducedCount.exists_exp_one (k : Fld) [NumberField k] (w : Pl k) :
    ∃ t : Ew k w, Valued.v t = WithZero.exp (1 : ℤ) := by
  obtain ⟨u, hu⟩ := w.valuation_exists_uniformizer k
  have hv : Valued.v (u : Ew k w) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    simpa using hu
  refine ⟨(u : Ew k w)⁻¹, ?_⟩
  rw [map_inv₀, hv, ← WithZero.exp_neg, neg_neg]

theorem FrobeniusReducedCount.hf_mono {i i' : ℕ} (h : i ≤ i') : TorsionFlagSubgroup k w N i ⊆ TorsionFlagSubgroup k w N i' := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, fun l => ⟨fun h' => (hy l).1 (le_trans h h'), (hy l).2⟩, rfl⟩

theorem FrobeniusReducedCount.mem_hf {t : Ew k w} (ht : Valued.v t = WithZero.exp (1 : ℤ)) {a : Fin N → Ew k w} (ha : IsIntegralVector₆ a)
    (i : ℕ) (hi : ∀ l : Fin N, i ≤ l.val → Valued.v (a l) < 1) :
    ((t • a : Fin N → Ew k w) : TorsionPointQuotient k w N) ∈ TorsionFlagSubgroup k w N i := by
  refine ⟨fun l => if i ≤ l.val then 0 else t * a l, fun l => ⟨fun h => if_pos h, ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    · rw [map_zero]; exact zero_le
    · rw [map_mul, ht]; calc WithZero.exp (1 : ℤ) * Valued.v (a l) ≤ WithZero.exp 1 * 1 := by gcongr; exact ha l
        _ = WithZero.exp 1 := mul_one _
  · rw [QuotientAddGroup.eq_iff_sub_mem]
    change IsIntegralVector₆ _
    intro l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [sub_zero, map_mul, ht]
      calc WithZero.exp (1 : ℤ) * Valued.v (a l) ≤ WithZero.exp 1 * WithZero.exp (-1) :=
            by gcongr; exact FrobeniusReducedCount.lt_one_le (hi l h)
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · simp

theorem FrobeniusReducedCount.hf_coord {y' : Fin N → Ew k w} {i : ℕ}
    (h : ((y' : Fin N → Ew k w) : TorsionPointQuotient k w N) ∈ TorsionFlagSubgroup k w N i) (l : Fin N) (hl : i ≤ l.val) :
    Valued.v (y' l) ≤ 1 := by
  obtain ⟨y, hy, e⟩ := h
  have h2 : IsIntegralVector₆ (y' - y) := QuotientAddGroup.eq_iff_sub_mem.1 e
  have := h2 l
  rwa [Pi.sub_apply, (hy l).1 hl, sub_zero] at this

theorem FrobeniusReducedCount.pivot {a : Fin N → Ew k w} (ha : a ≠ 0) : ∃ l₀ : Fin N, a l₀ ≠ 0 ∧
    (∀ l, Valued.v (a l) ≤ Valued.v (a l₀)) ∧ ∀ l, l₀ < l → Valued.v (a l) < Valued.v (a l₀) := by
  set s := Finset.univ.filter (fun l : Fin N => ∀ l', Valued.v (a l') ≤ Valued.v (a l)) with hs
  have hne : s.Nonempty := by
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => Valued.v (a l)) Finset.univ_nonempty
    exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l' => hl l' (Finset.mem_univ _)⟩⟩
  have hmax := (Finset.mem_filter.1 (s.max'_mem hne)).2
  refine ⟨s.max' hne, ?_, hmax, fun l hl => ?_⟩
  · intro h0
    apply ha; funext l
    have := hmax l
    rw [h0, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_antisymm this zero_le)
  · by_contra hc'
    have hc := not_lt.1 hc'
    have hls : l ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l' => (hmax l').trans hc⟩
    exact absurd (s.le_max' l hls) (not_le.2 hl)

theorem FrobeniusReducedCount.pivot_norm {a : Fin N → Ew k w} (ha : a ≠ 0) : ∃ (l₀ : Fin N) (c : Ew k w), c ≠ 0 ∧
    (c • a) l₀ = 1 ∧ IsIntegralVector₆ (c • a) ∧ ∀ l, l₀ < l → Valued.v ((c • a) l) < 1 := by
  obtain ⟨l₀, h0, hle, hlt⟩ := FrobeniusReducedCount.pivot ha
  have hv0 : 0 < Valued.v (a l₀) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  refine ⟨l₀, (a l₀)⁻¹, inv_ne_zero h0, by simp [h0], fun l => ?_, fun l hl => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, map_div₀]
    exact (div_le_one₀ hv0).2 (hle l)
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, map_div₀]
    exact (div_lt_one₀ hv0).2 (hlt l hl)

theorem FrobeniusReducedCount.exists_connected_line_of_integral_degree (D : TorsionValuationDeterminantData M) (hD : HfLe D) (v : Over k w) (p : T.Pt) (d : Fin (N - 1) → ℕ)
    (hfin : (TorsionFlagSubgroup k w N N ∩ Function.support (D.val v p)).Finite)
    (hd : ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = d j) :
    ∃ u : Fin N → Ew k w, M.W v p = Submodule.span (Ew k w) {u} ∧ (∀ l, Valued.v (u l) ≤ 1) ∧
      Valued.v (u (FrobeniusReducedCount.cellIndex₂ d)) = 1 ∧ ∀ l : Fin N, FrobeniusReducedCount.cellIndex₂ d < l → Valued.v (u l) < 1 := by
  obtain ⟨t, ht⟩ := FrobeniusReducedCount.exists_exp_one k w
  have hnn : ∀ x, 0 ≤ D.val v p x := D.val_nn v p
  have hpos : ∀ α : Fin N → Ew k w, α ∈ M.W v p → ∀ l₀ : Fin N, α l₀ = 1 →
      0 < D.val v p ((t • α : Fin N → Ew k w) : TorsionPointQuotient k w N) := by
    intro α hα l₀ h1
    refine (D.val_pos v p _ fun h0 => ?_).2 ⟨t • α, M.W_ne v p |> fun _ => (M.W v p).smul_mem t hα, rfl⟩
    have := ((FrobeniusReducedCount.tor_zero _).1 h0) l₀
    rw [Pi.smul_apply, smul_eq_mul, h1, mul_one, ht, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
  have hout : ∀ α : Fin N → Ew k w, ∀ l₀ : Fin N, α l₀ = 1 → ∀ i : ℕ, i ≤ l₀.val →
      ((t • α : Fin N → Ew k w) : TorsionPointQuotient k w N) ∉ TorsionFlagSubgroup k w N i := by
    intro α l₀ h1 i hi hm
    have := FrobeniusReducedCount.hf_coord hm l₀ hi
    rw [Pi.smul_apply, smul_eq_mul, h1, mul_one, ht, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
  have hnat : ∀ j : Fin (N - 1), 0 < ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x →
      1 ≤ ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x := by
    intro j h
    rw [hd j] at h ⊢
    have : 0 < d j := by exact_mod_cast h
    exact_mod_cast this
  have key : ∀ (α β : Fin N → Ew k w) (lα lβ : Fin N), α ∈ M.W v p → β ∈ M.W v p → α lα = 1 → β lβ = 1 →
      IsIntegralVector₆ α → IsIntegralVector₆ β → (∀ l, lα < l → Valued.v (α l) < 1) → lα < lβ → False := by
    intro α β lα lβ hα hβ h1 h1' hiα hiβ hlt hl
    have hm : lα.val < N - 1 := by have := lβ.isLt; have : lα.val < lβ.val := hl; omega
    have hx : ((t • α : Fin N → Ew k w) : TorsionPointQuotient k w N) ∈ TorsionFlagSubgroup k w N (lα.val + 1) :=
      FrobeniusReducedCount.mem_hf ht hiα _ fun l hl' => hlt l (by show lα.val < l.val; omega)
    have hx' : ((t • β : Fin N → Ew k w) : TorsionPointQuotient k w N) ∈ TorsionFlagSubgroup k w N N :=
      FrobeniusReducedCount.mem_hf ht hiβ _ fun l hl' => absurd l.isLt (by omega)
    have hx'o := hout β lβ h1' (lα.val + 1) (by show lα.val + 1 ≤ lβ.val; exact hl)
    have hsub := FrobeniusReducedCount.hf_mono (k := k) (w := w) (N := N) (show lα.val + 1 ≤ N by omega)
    have e1 := FrobeniusReducedCount.finsum_mem_add_le_of_subset hnn (Set.empty_subset _) (hfin.subset (Set.inter_subset_inter_left _ hsub)) hx
      (Set.notMem_empty _)
    have e2 := FrobeniusReducedCount.finsum_mem_add_le_of_subset hnn hsub hfin hx' hx'o
    have e3 := hD v p N
    have p1 := hpos α hα lα h1
    have p2 := hpos β hβ lβ h1'
    rw [finsum_mem_empty] at e1
    have e4 := hnat ⟨lα.val, hm⟩ (by show 0 < ∑ᶠ x ∈ TorsionFlagSubgroup k w N (lα.val + 1), D.val v p x; linarith)
    change 1 ≤ ∑ᶠ x ∈ TorsionFlagSubgroup k w N (lα.val + 1), D.val v p x at e4
    linarith
  obtain ⟨a0, ha0W, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (M.W_ne v p)
  obtain ⟨l₀, c, hc, hb1, hbIV, hblt⟩ := FrobeniusReducedCount.pivot_norm ha0
  have hbW : c • a0 ∈ M.W v p := (M.W v p).smul_mem c ha0W
  have hspan : M.W v p = Submodule.span (Ew k w) {c • a0} := by
    refine le_antisymm (fun a' ha' => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 hbW))
    by_contra hn
    have ha''W : a' - a' l₀ • (c • a0) ∈ M.W v p := (M.W v p).sub_mem ha' ((M.W v p).smul_mem _ hbW)
    have ha'' : a' - a' l₀ • (c • a0) ≠ 0 := by
      intro h0
      apply hn
      rw [sub_eq_zero] at h0
      rw [h0]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨l₁, c', hc', hb1', hbIV', hblt'⟩ := FrobeniusReducedCount.pivot_norm ha''
    have hz : (c' • (a' - a' l₀ • (c • a0))) l₀ = 0 := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hb1 ⊢
      rw [hb1]; ring
    have hne : l₁ ≠ l₀ := by
      intro h; rw [h, hz] at hb1'; exact zero_ne_one hb1'
    have hbW' : c' • (a' - a' l₀ • (c • a0)) ∈ M.W v p := (M.W v p).smul_mem c' ha''W
    rcases lt_or_gt_of_ne hne with h | h
    · exact key _ _ l₁ l₀ hbW' hbW hb1' hb1 hbIV' hbIV hblt' h
    · exact key _ _ l₀ l₁ hbW hbW' hb1 hb1' hbIV hbIV' hblt h
  set b := c • a0 with hbdef
  have hzero : ∀ j : Fin (N - 1), j.val < l₀.val → d j = 0 := by
    intro j hj
    have hS : ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
      rw [finsum_eq_if]
      split_ifs with hx
      swap
      · rfl
      by_cases h0 : x = 0
      · rw [h0]; exact D.val_zero v p
      refine le_antisymm (not_lt.1 fun hp => ?_) (hnn x)
      obtain ⟨a, ha, rfl⟩ := (D.val_pos v p x h0).1 hp
      rw [hspan] at ha
      obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 ha
      have h1 := FrobeniusReducedCount.hf_coord hx l₀ (by omega)
      rw [Pi.smul_apply, smul_eq_mul, hb1, mul_one] at h1
      apply h0
      refine (FrobeniusReducedCount.tor_zero _).2 fun l => ?_
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
      calc Valued.v e * Valued.v (b l) ≤ 1 * 1 := by gcongr; exact hbIV l
        _ = 1 := one_mul 1
    have := hd j
    rw [hS] at this
    exact_mod_cast this.symm
  have hone : ∀ h : l₀.val < N - 1, d ⟨l₀.val, h⟩ = 1 := by
    intro h
    have hx := FrobeniusReducedCount.mem_hf ht hbIV (l₀.val + 1) fun l hl => hblt l (by show l₀.val < l.val; omega)
    have hsub := FrobeniusReducedCount.hf_mono (k := k) (w := w) (N := N) (show l₀.val + 1 ≤ N by omega)
    have e1 := FrobeniusReducedCount.finsum_mem_add_le_of_subset hnn (Set.empty_subset _) (hfin.subset (Set.inter_subset_inter_left _ hsub)) hx
      (Set.notMem_empty _)
    rw [finsum_mem_empty] at e1
    have p1 := hpos b hbW l₀ hb1
    have e3 := hD v p (l₀.val + 1)
    have e4 := hd ⟨l₀.val, h⟩
    change ∑ᶠ x ∈ TorsionFlagSubgroup k w N (l₀.val + 1), D.val v p x = d ⟨l₀.val, h⟩ at e4
    have h1 : 0 < d ⟨l₀.val, h⟩ := by exact_mod_cast (show (0 : ℝ) < d ⟨l₀.val, h⟩ by linarith)
    have h2 : d ⟨l₀.val, h⟩ ≤ 1 := by exact_mod_cast (show (d ⟨l₀.val, h⟩ : ℝ) ≤ 1 by linarith)
    omega
  have hcix : FrobeniusReducedCount.cellIndex₂ d = l₀ := by
    apply Fin.ext
    unfold FrobeniusReducedCount.cellIndex₂
    dsimp only
    rw [Nat.find_eq_iff]
    refine ⟨?_, fun m hm hpm => ?_⟩
    · by_cases h : l₀.val < N - 1
      · exact Or.inr ⟨h, hone h⟩
      · exact Or.inl (by omega)
    · rcases hpm with h | ⟨h, h1⟩
      · have := l₀.isLt; omega
      · rw [hzero ⟨m, h⟩ hm] at h1; exact zero_ne_one h1
  refine ⟨b, hspan, hbIV, ?_, fun l hl => hblt l (hcix ▸ hl)⟩
  rw [hcix, hb1, map_one]

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura IntegralTowerCharts
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem FrobeniusReducedCount.tot_one (D : TorsionValuationDeterminantData M) {δ : UnitarySimilitudeGroupType B C} {c : Ew k w}
    (hδ : cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w))) (hc : Valued.v c = WithZero.exp (-1 : ℤ))
    (v : Over k w) (p : T.Pt) : ∑ᶠ x ∈ kerS ψ δ, D.val v p x = 1 := by
  obtain ⟨a, ha⟩ := chart D (M.red v p).1
  obtain ⟨a', ha'⟩ := chart D (M.red v (T.act p δ)).1
  have hint : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) := fun r s => by
    rw [hδ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, hc]; exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    · simp
  have e1 := D.θ_val v p δ a a' hint ha ha'
  have e2 := D.θ_pi v p δ a a' c 1 hδ hc ha ha'
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [e1] at e2
  exact mul_left_cancel₀ hN (by rw [e2]; simp)

theorem FrobeniusReducedCount.pos_line (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) {u : Fin N → Ew k w}
    (hW : M.W v p = Submodule.span (Ew k w) {u}) (x : TorsionPointQuotient k w N) (hx : D.val v p x ≠ 0) :
    x ≠ 0 ∧ ∃ s : Ew k w, x = ((s • u : Fin N → Ew k w) : TorsionPointQuotient k w N) := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact D.val_zero v p)
  have hpos : 0 < D.val v p x := lt_of_le_of_ne (D.val_nn v p x) (Ne.symm hx)
  obtain ⟨a, ha, rfl⟩ := (D.val_pos v p x hx0).1 hpos
  rw [hW] at ha
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha
  exact ⟨hx0, s, rfl⟩

theorem FrobeniusReducedCount.deg_line (hC : LocalComponentSurjective C ψ) (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) {u : Fin N → Ew k w}
    (hW : M.W v p = Submodule.span (Ew k w) {u}) (hint : ∀ l, Valued.v (u l) ≤ 1) {i : Fin N} (hui : u i = 1)
    (hlt : ∀ l : Fin N, i < l → Valued.v (u l) < 1) (j : ℕ) :
    ∑ᶠ x ∈ TorsionFlagSubgroup k w N j, D.val v p x = if i.val < j then 1 else 0 := by
  obtain ⟨δ, c, hδ, hc⟩ := scalar_exists_of_localComponentSurjective hC
  have htot := FrobeniusReducedCount.tot_one D hδ hc v p
  have hfin : (kerS ψ δ ∩ Function.support (D.val v p)).Finite := by
    by_contra h
    rw [finsum_mem_eq_zero_of_infinite h] at htot
    exact zero_ne_one htot
  have hsub := hf_sub hδ hc (ψ := ψ) j
  have hc1 : Valued.v c ≤ 1 := by
    rw [hc, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  have hc0 : c ≠ 0 := by intro h; rw [h, map_zero] at hc; exact WithZero.zero_ne_coe hc
  have hm : c • cw ψ δ = 1 := by
    have := mul_eq_one_comm.mp (cw_mul_cw_inv (ψ := ψ) δ)
    rwa [hδ, Matrix.smul_mul, Matrix.one_mul] at this
  have hkill : ∀ s : Ew k w, ((s • u : Fin N → Ew k w) : TorsionPointQuotient k w N) ∈ kerS ψ δ → Valued.v (c * s) ≤ 1 := by
    rintro s ⟨y, hy, e⟩
    have h2 : IsIntegralVector₆ (s • u - cw ψ δ *ᵥ y) := QuotientAddGroup.eq_iff_sub_mem.1 e
    have hy' : c • (cw ψ δ *ᵥ y) = y := by
      calc c • (cw ψ δ *ᵥ y) = (c • cw ψ δ) *ᵥ y := by
            ext l; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        _ = y := by rw [hm, Matrix.one_mulVec]
    have he : c * s = c * (s • u - cw ψ δ *ᵥ y) i + (c • (cw ψ δ *ᵥ y)) i := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hui]; ring
    rw [he, hy']
    refine le_trans (Valued.v.map_add _ _) (max_le ?_ (hy i))
    rw [map_mul]; exact mul_le_one' hc1 (h2 i)
  have hz : ∀ x ∈ (if i.val < j then kerS ψ δ \ TorsionFlagSubgroup k w N j else TorsionFlagSubgroup k w N j), D.val v p x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨hx0, s, rfl⟩ := FrobeniusReducedCount.pos_line D v p hW x hne
    split_ifs at hx with hij
    · apply hx.2
      have ht : Valued.v c⁻¹ = WithZero.exp (1 : ℤ) := by rw [map_inv₀, hc, ← WithZero.exp_neg, neg_neg]
      have hcs := hkill s hx.1
      have hIV : IsIntegralVector₆ ((c * s) • u) := fun l => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hcs (hint l)
      have hmem := FrobeniusReducedCount.mem_hf ht hIV j (fun l hl => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hcs) (hlt l (by rw [Fin.lt_def]; omega)))
      rwa [smul_smul, inv_mul_cancel_left₀ hc0] at hmem
    · obtain ⟨y, hy, e⟩ := hx
      have h2 : IsIntegralVector₆ (s • u - y) := QuotientAddGroup.eq_iff_sub_mem.1 e
      have hs : Valued.v s ≤ 1 := by
        have := h2 i
        rwa [Pi.sub_apply, (hy i).1 (by omega), sub_zero, Pi.smul_apply, smul_eq_mul, hui, mul_one] at this
      apply hx0
      rw [FrobeniusReducedCount.tor_zero]
      intro l
      rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hs (hint l)
  split_ifs with hij
  · have hsplit : kerS ψ δ = TorsionFlagSubgroup k w N j ∪ (kerS ψ δ \ TorsionFlagSubgroup k w N j) := (Set.union_sdiff_cancel hsub).symm
    rw [hsplit, finsum_mem_union' Set.disjoint_sdiff_right
      (hfin.subset (Set.inter_subset_inter_left _ hsub))
      (hfin.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))] at htot
    have h0 : ∑ᶠ x ∈ kerS ψ δ \ TorsionFlagSubgroup k w N j, D.val v p x = 0 := by
      rw [finsum_mem_congr rfl (fun x hx => hz x (by rw [if_pos hij]; exact hx))]; simp
    linarith
  · rw [finsum_mem_congr rfl (fun x hx => hz x (by rw [if_neg hij]; exact hx))]; simp

theorem FrobeniusReducedCount.W_act_line (v : Over k w) (p : T.Pt) {u : Fin N → Ew k w}
    (hW : M.W v p = Submodule.span (Ew k w) {u}) (δ : UnitarySimilitudeGroupType B C) :
    M.W v (T.act p δ) = Submodule.span (Ew k w) {cw ψ δ⁻¹ *ᵥ u} := by
  rw [M.W_act, hW]
  have h1 : cw ψ δ * cw ψ δ⁻¹ = 1 := cw_mul_cw_inv δ
  have h2 : cw ψ δ⁻¹ * cw ψ δ = 1 := mul_eq_one_comm.mp h1
  ext x
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [← Matrix.mulVec_smul, hs, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]⟩

theorem FrobeniusReducedCount.deg_tgt (hC : LocalComponentSurjective C ψ) (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) {u : Fin N → Ew k w}
    (hW : M.W v p = Submodule.span (Ew k w) {u}) (δ : UnitarySimilitudeGroupType B C) {s : Ew k w} (hs : s ≠ 0) {i : Fin N}
    (hint : ∀ l, Valued.v ((s • (cw ψ δ⁻¹ *ᵥ u)) l) ≤ 1) (hui : (s • (cw ψ δ⁻¹ *ᵥ u)) i = 1)
    (hlt : ∀ l : Fin N, i < l → Valued.v ((s • (cw ψ δ⁻¹ *ᵥ u)) l) < 1) (j : ℕ) :
    ∑ᶠ x ∈ TorsionFlagSubgroup k w N j, D.val v (T.act p δ) x = if i.val < j then 1 else 0 := by
  refine FrobeniusReducedCount.deg_line hC D v (T.act p δ) ?_ hint hui hlt j
  rw [FrobeniusReducedCount.W_act_line v p hW δ, Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs)]

attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
theorem FrobeniusReducedCount.mem_cell {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)}
    {Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))} (D : TorsionValuationDeterminantData M) (hD : DegF D b Δ) {d : Fin (N - 1) → ℕ} {Y : b.X.M.Opens}
    (hL : Δ.Lim (N - 1) d Y) (q : T.Pt) : (b.ptI q).red.pt ∈ (Y : Set b.X.M) ↔
      ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v q x = d j := by
  refine (hL.mem (b.ptI q)).trans (forall_congr' fun j => ?_)
  rw [hD j q]

theorem FrobeniusReducedCount.tgt_cell_iff (hC : LocalComponentSurjective C ψ) {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v)
    {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)} {Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))} (D : TorsionValuationDeterminantData M) (hD : DegF D b Δ) {d : Fin (N - 1) → ℕ}
    {Y : b.X.M.Opens} (hL : Δ.Lim (N - 1) d Y) (p : T.Pt) (hp : (b.ptI p).red.pt ∈ (Y : Set b.X.M))
    {u : Fin N → Ew k w} (hW : M.W v p = Submodule.span (Ew k w) {u}) (hint : ∀ l, Valued.v (u l) ≤ 1) {i : Fin N}
    (hui : u i = 1) (hlt : ∀ l : Fin N, i < l → Valued.v (u l) < 1) (δ : UnitarySimilitudeGroupType B C) {s : Ew k w} (hs : s ≠ 0)
    {i' : Fin N} (hint' : ∀ l, Valued.v ((s • (cw ψ δ⁻¹ *ᵥ u)) l) ≤ 1) (hui' : (s • (cw ψ δ⁻¹ *ᵥ u)) i' = 1)
    (hlt' : ∀ l : Fin N, i' < l → Valued.v ((s • (cw ψ δ⁻¹ *ᵥ u)) l) < 1) :
    (b.ptI (T.act p δ)).red.pt ∈ (Y : Set b.X.M) ↔ i' = i := by
  have hp' := (FrobeniusReducedCount.mem_cell b D hD hL p).1 hp
  have e1 : ∀ j : Fin (N - 1), ((d j : ℕ) : ℝ) = if i.val < j.val + 1 then 1 else 0 := fun j => by
    rw [← hp' j, FrobeniusReducedCount.deg_line hC D v p hW hint hui hlt]
  rw [FrobeniusReducedCount.mem_cell b D hD hL]
  simp only [FrobeniusReducedCount.deg_tgt hC D v p hW δ hs hint' hui' hlt', e1]
  have hi := i.isLt
  have hi' := i'.isLt
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · have h3 := h ⟨i'.val, by rw [Fin.lt_def] at h2; omega⟩
      rw [if_pos (by simp), if_neg (by rw [Fin.lt_def] at h2; simp only; omega)] at h3
      norm_num at h3
    · have h3 := h ⟨i.val, by rw [Fin.lt_def] at h2; omega⟩
      rw [if_neg (by rw [Fin.lt_def] at h2; simp only; omega), if_pos (by simp)] at h3
      norm_num at h3
  · rintro rfl _
    rfl

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def TwistedPointTranslates : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1)))
  U Cl Y mono strict comm card rounding₂ lim ext tw, IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw →
  ∀ (g : G) hg (p : T.Pt) (S : Finset (UnitarySimilitudeGroupType B C)), ∃ p' : T.Pt, (tw g hg).pt (b.ptI p) = b.ptI p' ∧ ∀ δ ∈ S,
    spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v (T.act p' δ)).1 =
      spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom ≫ spectrumMap₂ (IsLocalRing.residue _) ≫
        (Z.pt KI v (T.act p δ)).1

def CellFrobeniusTwistedHeckeSum : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → EtOne → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd
  (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict comm card rounding₂ lim ext, ActsByHeckeFunctions b c U → DegF D b Δ → ∀ tw,
  IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw → ∀ (g : G) hg, IsFrob k v.P g⁻¹ → ∀ d ∈ Cl,
  ∀ p p'' : T.Pt, (tw g hg).pt (b.ptI p) = b.ptI p'' → (b.ptI p).red.pt ∈ (Y d : Set b.X.M) →
  (∀ S : Finset (UnitarySimilitudeGroupType B C), ∃ p' : T.Pt, b.ptI p' = b.ptI p'' ∧ ∀ δ ∈ S,
    spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v (T.act p' δ)).1 =
      spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom ≫ spectrumMap₂ (IsLocalRing.residue _) ≫
        (Z.pt KI v (T.act p δ)).1) →
  Finsupp.filter (fun x' => x'.pt ∈ (Y d : Set b.X.M)) (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI,
    EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out •
      Finsupp.single (b.ptI (T.act p'' δ.out)).red (1 : ℤ)) =
  ((qw w : ℤ) ^ (N - 1 - (FrobeniusReducedCount.cellIndex₂ d : ℕ))) • Finsupp.filter (fun x' => x'.pt ∈ (Y d : Set b.X.M))
    (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).1 ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).2 δ.out •
      Finsupp.single (b.ptI (T.act p δ.out)).red (1 : ℤ))

theorem cellReducedFrobeniusCount_of (h1 : TwistedPointTranslates Z KI v c) (h2 : CellFrobeniusTwistedHeckeSum Z KI v c D) : CellReducedFrobeniusCount Z KI v c D := by
  intro hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd y hy
  obtain ⟨p, rfl⟩ := b.ptI_surj y
  obtain ⟨p'', hp''⟩ := b.ptI_surj ((tw g hg).pt (b.ptI p))
  rw [← hp'', FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU, FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU]
  refine h2 hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p p'' hp''.symm hy
    fun S => ?_
  obtain ⟨p', e1, e2⟩ := h1 hs b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw htw g hg p S
  exact ⟨p', e1.symm.trans hp''.symm, e2⟩
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def CellTwistedTargetCount : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → EtOne → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd
  (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict comm card rounding₂ lim ext, ActsByHeckeFunctions b c U → DegF D b Δ → ∀ tw,
  IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw → ∀ (g : G) hg, IsFrob k v.P g⁻¹ → ∀ d ∈ Cl,
  ∀ p : T.Pt, (b.ptI p).red.pt ∈ (Y d : Set b.X.M) → ∀ tq : b.X.SpecialFibrePoints₂ → b.X.SpecialFibrePoints₂,
  (∀ δ : UnitarySimilitudeGroupType B C, (tq (b.ptI (T.act p δ)).red).1 ≫ b.e =
    spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom ≫ (b.ptI (T.act p δ)).red.1 ≫ b.e) →
  Finsupp.filter (fun x' => x'.pt ∈ (Y d : Set b.X.M)) (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI,
    EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out •
      Finsupp.single (tq (b.ptI (T.act p δ.out)).red) (1 : ℤ)) =
  ((qw w : ℤ) ^ (N - 1 - (FrobeniusReducedCount.cellIndex₂ d : ℕ))) • Finsupp.filter (fun x' => x'.pt ∈ (Y d : Set b.X.M))
    (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).1 ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).2 δ.out •
      Finsupp.single (b.ptI (T.act p δ.out)).red (1 : ℤ))

theorem FrobeniusReducedCount.cellTwistedHeckeSum_of_targetCount (hE : CellTwistedTargetCount Z KI v c D) : CellFrobeniusTwistedHeckeSum Z KI v c D := by
  intro hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p p'' hp'' hy hS
  set σ' := spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom with hσ'
  have hred : ∀ q : T.Pt, (b.ptI q).red.1 ≫ b.e = spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v q).1 := fun q => by
    simp only [NearbyCycles.IntegralModel₂.Pt.red, Category.assoc, b.ptI_e]
  let tq : b.X.SpecialFibrePoints₂ → b.X.SpecialFibrePoints₂ := fun x =>
    if h : ∃ x' : b.X.SpecialFibrePoints₂, x'.1 ≫ b.e = σ' ≫ x.1 ≫ b.e then h.choose else x
  have hext : ∀ x x' : b.X.SpecialFibrePoints₂, x.1 ≫ b.e = x'.1 ≫ b.e → x = x' := fun x x' h =>
    Subtype.ext (b.e_isPullback.hom_ext h (by rw [x.2, x'.2]))
  have htq : ∀ δ : UnitarySimilitudeGroupType B C, (tq (b.ptI (T.act p δ)).red).1 ≫ b.e = σ' ≫ (b.ptI (T.act p δ)).red.1 ≫ b.e := by
    intro δ
    obtain ⟨p', -, h2⟩ := hS {δ}
    have hex : ∃ x' : b.X.SpecialFibrePoints₂, x'.1 ≫ b.e = σ' ≫ (b.ptI (T.act p δ)).red.1 ≫ b.e :=
      ⟨(b.ptI (T.act p' δ)).red, by rw [hred, hred]; exact h2 δ (Finset.mem_singleton_self _)⟩
    simp only [tq, dif_pos hex]
    exact hex.choose_spec
  rw [← hE hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p hy tq htq]
  set u : UnitarySimilitudeGroupType B C ⧸ KI → ℤ := fun δ =>
    EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out with hu
  have hsupp : ∀ f : UnitarySimilitudeGroupType B C ⧸ KI → b.X.SpecialFibrePoints₂, (Function.support fun δ => u δ • Finsupp.single (f δ) (1 : ℤ)) =
      Function.support u := by
    intro f; ext δ
    simp only [Function.mem_support, ne_eq, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_zero]
  by_cases hfin : (Function.support u).Finite
  · obtain ⟨p', hp', h2⟩ := hS (hfin.toFinset.image Quotient.out)
    rw [← FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU ((FrobeniusReducedCount.cellIndex₂ d).succ, false) (Y d : Set b.X.M) p'', ← hp',
      FrobeniusReducedCount.reducedCount_integralPoint_eq b c U hU]
    congr 1
    apply finsum_congr; intro δ
    by_cases h0 : u δ = 0
    · have h0' : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ : ℕ) false δ.out = 0 := h0
      rw [h0', zero_smul, zero_smul]
    · have he : (b.ptI (T.act p' δ.out)).red = tq (b.ptI (T.act p δ.out)).red := by
        apply hext
        rw [hred, htq, hred]
        exact h2 _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 h0))
      rw [he]
  · rw [finsum_of_infinite_support (by rw [hsupp]; exact hfin),
      finsum_of_infinite_support (by rw [hsupp]; exact hfin)]
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura

theorem FrobeniusReducedCount.filt_sum {α β : Type*} (u : α → ℤ) (f : α → β) (P : β → Prop)
    (hfin : (Function.support u).Finite) (h01 : ∀ a, u a ≠ 0 → u a = 1) :
    Finsupp.filter P (∑ᶠ a, u a • Finsupp.single (f a) (1 : ℤ)) =
      ∑ a ∈ hfin.toFinset.filter (fun a => P (f a)), Finsupp.single (f a) (1 : ℤ) := by
  have hs : (Function.support fun a => u a • Finsupp.single (f a) (1 : ℤ)) ⊆ hfin.toFinset := by
    intro a ha
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    intro h0; apply ha; simp [h0]
  rw [finsum_eq_sum_of_support_subset _ hs]
  have e1 : Finsupp.filter P (∑ a ∈ hfin.toFinset, u a • Finsupp.single (f a) (1 : ℤ)) =
      ∑ a ∈ hfin.toFinset, Finsupp.filter P (u a • Finsupp.single (f a) (1 : ℤ)) :=
    map_sum (Finsupp.filterAddHom P) _ _
  rw [e1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hu : u a ≠ 0 := by simpa using ha
  rw [Finsupp.smul_single, h01 a hu, one_smul]
  split_ifs with hp
  · exact Finsupp.filter_single_of_pos _ hp
  · exact Finsupp.filter_single_of_neg _ hp

theorem FrobeniusReducedCount.fib_cnt {α β : Type*} (u u₀ : α → ℤ) (f f₀ : α → β) (P : β → Prop) (φ : α → α) (n : ℤ)
    (hfin : (Function.support u).Finite) (hfin₀ : (Function.support u₀).Finite) (h01 : ∀ a, u a ≠ 0 → u a = 1)
    (h01₀ : ∀ a, u₀ a ≠ 0 → u₀ a = 1)
    (hφ : ∀ a, u a ≠ 0 → P (f a) → u₀ (φ a) ≠ 0 ∧ P (f₀ (φ a)) ∧ f a = f₀ (φ a))
    (hn : ∀ a₀, u₀ a₀ ≠ 0 → P (f₀ a₀) → (({a | u a ≠ 0 ∧ P (f a) ∧ φ a = a₀} : Set α).ncard : ℤ) = n) :
    Finsupp.filter P (∑ᶠ a, u a • Finsupp.single (f a) (1 : ℤ)) =
      n • Finsupp.filter P (∑ᶠ a, u₀ a • Finsupp.single (f₀ a) (1 : ℤ)) := by
  rw [FrobeniusReducedCount.filt_sum u f P hfin h01, FrobeniusReducedCount.filt_sum u₀ f₀ P hfin₀ h01₀, Finset.smul_sum]
  set s := hfin.toFinset.filter (fun a => P (f a))
  set s₀ := hfin₀.toFinset.filter (fun a => P (f₀ a))
  have hmaps : ∀ a ∈ s, φ a ∈ s₀ := by
    intro a ha
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at ha
    obtain ⟨h1, h2, -⟩ := hφ a ha.1 ha.2
    simp only [s₀, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
    exact ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
  simp only [s₀, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at ha₀
  have e : ∀ a ∈ s.filter (fun a => φ a = a₀), Finsupp.single (f a) (1 : ℤ) = Finsupp.single (f₀ a₀) 1 := by
    intro a ha
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at ha
    rw [(hφ a ha.1.1 ha.1.2).2.2, ha.2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, ← hn a₀ ha₀.1 ha₀.2, ← Set.ncard_coe_finset]
  · rw [natCast_zsmul]
    congr 2
    ext a
    simp [s, Set.Finite.mem_toFinset, and_assoc]

theorem FrobeniusReducedCount.heckeFunction_eq_one_of_ne_zero {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] {N : ℕ} {C : AdConj k} (KI : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) (c : UnitarySimilitudeGroupType B C)
    (j : ℕ) (b : Bool) (δ : UnitarySimilitudeGroupType B C) (h : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j b δ ≠ 0) : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j b δ = 1 := by
  unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction UnitarySimilitudeShimura.upW at *
  revert h
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def HeckeFunctionFiniteSupport : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (j : ℕ) (b : Bool),
  (Function.support fun δ : UnitarySimilitudeGroupType B C ⧸ KI => EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j b δ.out).Finite

def CellCosetCount : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → EtOne → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd
  (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict comm card rounding₂ lim ext, ActsByHeckeFunctions b c U → DegF D b Δ → ∀ tw,
  IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw → ∀ (g : G) hg, IsFrob k v.P g⁻¹ → ∀ d ∈ Cl,
  ∀ p : T.Pt, (b.ptI p).red.pt ∈ (Y d : Set b.X.M) → ∀ tq : b.X.SpecialFibrePoints₂ → b.X.SpecialFibrePoints₂,
  (∀ δ : UnitarySimilitudeGroupType B C, (tq (b.ptI (T.act p δ)).red).1 ≫ b.e =
    spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom ≫ (b.ptI (T.act p δ)).red.1 ≫ b.e) →
  ∃ φ : UnitarySimilitudeGroupType B C ⧸ KI → UnitarySimilitudeGroupType B C ⧸ KI,
    (∀ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out ≠ 0 →
      (tq (b.ptI (T.act p δ.out)).red).pt ∈ (Y d : Set b.X.M) →
      EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).1 ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).2 (φ δ).out ≠ 0 ∧
      (b.ptI (T.act p (φ δ).out)).red.pt ∈ (Y d : Set b.X.M) ∧
      tq (b.ptI (T.act p δ.out)).red = (b.ptI (T.act p (φ δ).out)).red) ∧
    ∀ δ₀ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).1 ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).2 δ₀.out ≠ 0 →
      (b.ptI (T.act p δ₀.out)).red.pt ∈ (Y d : Set b.X.M) →
      ({δ : UnitarySimilitudeGroupType B C ⧸ KI | EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out ≠ 0 ∧
        (tq (b.ptI (T.act p δ.out)).red).pt ∈ (Y d : Set b.X.M) ∧ φ δ = δ₀}.ncard : ℤ) =
        (qw w : ℤ) ^ (N - 1 - (FrobeniusReducedCount.cellIndex₂ d : ℕ))

theorem FrobeniusReducedCount.cellTwistedTargetCount_of_finiteSupport (hF : HeckeFunctionFiniteSupport (E₀ := E₀) (T := T) (K := K) (ψ := ψ) KI c) (hC : CellCosetCount Z KI v c D) :
    CellTwistedTargetCount Z KI v c D := by
  intro hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p hy tq htq
  obtain ⟨φ, hφ, hn⟩ :=
    hC hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p hy tq htq
  exact FrobeniusReducedCount.fib_cnt _ _ (fun δ : UnitarySimilitudeGroupType B C ⧸ KI => tq (b.ptI (T.act p δ.out)).red)
    (fun δ : UnitarySimilitudeGroupType B C ⧸ KI => (b.ptI (T.act p δ.out)).red) _ φ _ (hF hs _ _) (hF hs _ _)
    (fun δ => FrobeniusReducedCount.heckeFunction_eq_one_of_ne_zero KI ψ c _ _ δ.out) (fun δ => FrobeniusReducedCount.heckeFunction_eq_one_of_ne_zero KI ψ c _ _ δ.out) hφ hn
end
end IwahoriModel.IwahoriLevelModel₂
end
end
