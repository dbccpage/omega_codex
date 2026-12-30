import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.LatticeMonomialCochains
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.SplitPolynomialNorms
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.FiveLemma
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.AnnihilatedModules
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
section

open CategoryTheory

namespace Classicality
namespace LatticeRestrictionStatements
def LatRes : Prop := ∀ (Γ Λ : Type) [Group Γ] [CommRing Λ] (l k R : ℕ) (Λ₀ Λ₁ : Subgroup Γ) (h : Λ₀ ≤ Λ₁) (y : Γ → Fin R → Λ)
  (M : Rep Λ Λ₁), l.Prime → (l : Λ) ^ k = 0 → (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) →
  (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) → ArithmeticGroupCohomology.IsLatticeSubgroup Λ Λ₀ y → (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) →
  Finite M.V → (∃ N : Subgroup Λ₁, (∀ x ∈ N, M.ρ x = 1) ∧ ∃ e, Nat.card (Λ₁ ⧸ N) = l ^ e) →
  ∀ b, Function.Bijective (groupCohomology.map (Subgroup.inclusion h) (𝟙 (Rep.res (Subgroup.inclusion h) M)) b).hom
def LatRes0 : Prop := ∀ (Γ Λ : Type) [Group Γ] [CommRing Λ] (l k R : ℕ) (Λ₀ Λ₁ : Subgroup Γ) (h : Λ₀ ≤ Λ₁) (y : Γ → Fin R → Λ)
  (M : Rep Λ Λ₁), l.Prime → (l : Λ) ^ k = 0 → (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) →
  (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) → ArithmeticGroupCohomology.IsLatticeSubgroup Λ Λ₀ y → (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) →
  (∀ x v, M.ρ x v = v) →
  ∀ b, Function.Bijective (groupCohomology.map (Subgroup.inclusion h) (𝟙 (Rep.res (Subgroup.inclusion h) M)) b).hom
def RestrictionDevissage : Prop := ∀ (Γ Λ : Type) [Group Γ] [CommRing Λ] (l k : ℕ) (Λ₀ Λ₁ : Subgroup Γ) (h : Λ₀ ≤ Λ₁) (M : Rep Λ Λ₁),
  l.Prime → (l : Λ) ^ k = 0 → (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a) → Finite M.V →
  (∃ N : Subgroup Λ₁, (∀ x ∈ N, M.ρ x = 1) ∧ ∃ e, Nat.card (Λ₁ ⧸ N) = l ^ e) →
  (∀ M' : Rep Λ Λ₁, (∀ x v, M'.ρ x v = v) →
    ∀ b, Function.Bijective (groupCohomology.map (Subgroup.inclusion h) (𝟙 (Rep.res (Subgroup.inclusion h) M')) b).hom) →
  ∀ b, Function.Bijective (groupCohomology.map (Subgroup.inclusion h) (𝟙 (Rep.res (Subgroup.inclusion h) M)) b).hom
end LatticeRestrictionStatements
end Classicality
end
section

open CategoryTheory groupCohomology

namespace Classicality
namespace CocycleRestrictionBijective
variable {k G H : Type} [CommRing k] [Group G] [Group H]
theorem isCocycle_iCocycles₂ (M : Rep k G) (n : ℕ) (z : cocycles M n) : ArithmeticGroupCohomology.IsCoc M n (iCocycles M n z) := by
  have := congr(($(HomologicalComplex.iCycles_d (inhomogeneousCochains M) n (n + 1))).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this
theorem i_map (ι : H →* G) (M : Rep k G) (n : ℕ) (z : cocycles M n) :
    iCocycles _ n (cocyclesMap ι (𝟙 (Rep.res ι M)) n z) = fun g => iCocycles M n z (ι ∘ g) :=
  congr(($(HomologicalComplex.cyclesMap_i (cochainsMap ι (𝟙 (Rep.res ι M))) n)).hom z)
theorem cob_neg (A : Rep k G) (n : ℕ) (f : (Fin n → G) → A.V) (h : ArithmeticGroupCohomology.IsCob A n f) : ArithmeticGroupCohomology.IsCob A n (-f) := by
  cases n with
  | zero => show -f = 0; rw [show f = 0 from h, neg_zero]
  | succ n => obtain ⟨g, hg⟩ := h; exact ⟨-g, by rw [map_neg, hg]⟩
theorem bij_of (ι : H →* G) (M : Rep k G) (n : ℕ)
    (hi : ∀ w : (Fin n → G) → M.V, ArithmeticGroupCohomology.IsCoc M n w → ArithmeticGroupCohomology.IsCob (Rep.res ι M) n (fun g => w (ι ∘ g)) → ArithmeticGroupCohomology.IsCob M n w)
    (hs : ∀ z : (Fin n → H) → M.V, ArithmeticGroupCohomology.IsCoc (Rep.res ι M) n z →
      ∃ w, ArithmeticGroupCohomology.IsCoc M n w ∧ ArithmeticGroupCohomology.IsCob (Rep.res ι M) n (z - fun g => w (ι ∘ g))) :
    Function.Bijective (map ι (𝟙 (Rep.res ι M)) n).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M n c
    rw [← ModuleCat.comp_apply, π_map, ModuleCat.comp_apply, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, i_map] at hc
    rw [ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff]
    exact hi _ (isCocycle_iCocycles₂ M n z) hc
  · intro c
    obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj _ n c
    obtain ⟨w, hw, hb⟩ := hs _ (isCocycle_iCocycles₂ _ n z)
    refine ⟨π M n (cocyclesMk w hw), ?_⟩
    rw [← ModuleCat.comp_apply, π_map, ModuleCat.comp_apply, ← sub_eq_zero, ← map_sub, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, map_sub, i_map]
    have h2 := cob_neg _ n _ hb
    rw [neg_sub] at h2
    convert h2 using 2
    funext g
    rw [iCocycles_mk _ hw]
end CocycleRestrictionBijective
end Classicality
end
section

open CategoryTheory groupCohomology

namespace Classicality
namespace CochainRestriction
variable {k G H : Type} [CommRing k] [Group G] [Group H]
theorem d_triv (A : Rep k G) (hA : ∀ g v, A.ρ g v = v) (n : ℕ) (f : (Fin n → G) → A.V) :
    (inhomogeneousCochains.d A n).hom f = (inhomogeneousCochains.d (Rep.trivial k G A.V) n).hom f := by
  funext x
  simp [inhomogeneousCochains.d_hom_apply, hA]
theorem isCocycle_iff_trivial (A : Rep k G) (hA : ∀ g v, A.ρ g v = v) (n : ℕ) (f : (Fin n → G) → A.V) :
    ArithmeticGroupCohomology.IsCoc A n f ↔ ArithmeticGroupCohomology.IsCoc (Rep.trivial k G A.V) n f := by
  unfold ArithmeticGroupCohomology.IsCoc
  rw [d_triv A hA]
theorem cob_triv (A : Rep k G) (hA : ∀ g v, A.ρ g v = v) (n : ℕ) (f : (Fin n → G) → A.V) :
    ArithmeticGroupCohomology.IsCob A n f ↔ ArithmeticGroupCohomology.IsCob (Rep.trivial k G A.V) n f := by
  cases n with
  | zero => exact Iff.rfl
  | succ n => exact exists_congr fun g => by rw [d_triv A hA]
theorem cob_add (A : Rep k G) (n : ℕ) (f f' : (Fin n → G) → A.V) (h : ArithmeticGroupCohomology.IsCob A n f) (h' : ArithmeticGroupCohomology.IsCob A n f') :
    ArithmeticGroupCohomology.IsCob A n (f + f') := by
  cases n with
  | zero => show f + f' = 0; rw [show f = 0 from h, show f' = 0 from h', add_zero]
  | succ n => obtain ⟨g, hg⟩ := h; obtain ⟨g', hg'⟩ := h'; exact ⟨g + g', by rw [map_add, hg, hg']⟩
theorem cob_sub (A : Rep k G) (n : ℕ) (f f' : (Fin n → G) → A.V) (h : ArithmeticGroupCohomology.IsCob A n f) (h' : ArithmeticGroupCohomology.IsCob A n f') :
    ArithmeticGroupCohomology.IsCob A n (f - f') := by
  rw [sub_eq_add_neg]; exact cob_add A n f _ h (CocycleRestrictionBijective.cob_neg A n f' h')
theorem pre_d (ι : H →* G) (A : Rep k G) (n : ℕ) (g : (Fin n → G) → A.V) :
    (fun x => (inhomogeneousCochains.d A n).hom g (ι ∘ x)) =
      (inhomogeneousCochains.d (Rep.res ι A) n).hom (fun x => g (ι ∘ x)) := by
  funext x
  simp [inhomogeneousCochains.d_hom_apply, Fin.comp_contractNth]
  rfl
theorem cob_pre (ι : H →* G) (A : Rep k G) (n : ℕ) (f : (Fin n → G) → A.V) (h : ArithmeticGroupCohomology.IsCob A n f) :
    ArithmeticGroupCohomology.IsCob (Rep.res ι A) n (fun x => f (ι ∘ x)) := by
  cases n with
  | zero => show (fun x => f (ι ∘ x)) = 0; rw [show f = 0 from h]; rfl
  | succ n => obtain ⟨g, rfl⟩ := h; exact ⟨_, (pre_d ι A n g).symm⟩
end CochainRestriction
end Classicality
end
section

open CategoryTheory groupCohomology

namespace Classicality
namespace LatticeRestrictionTrivial
theorem latRes0 : LatticeRestrictionStatements.LatRes0 := by
  intro Γ Λ _ _ l k R Λ₀ Λ₁ h y M hl hk hy ht hL hc hM b
  have hP₁ : WeightedShifting.HasLatticeOfIndexPrimeTo l Λ Λ₁ y := ⟨hy, ht, Λ₀, h, hL, hc⟩
  have hP₀ : WeightedShifting.HasLatticeOfIndexPrimeTo l Λ Λ₀ y := ⟨fun a ha c hc' => hy a (h ha) c (h hc'), fun a ha => ht a (h ha), Λ₀, le_rfl, hL,
    fun a ha => ⟨1, Nat.coprime_one_left l, by simpa using ha⟩⟩
  have B₁ := WeightedShifting.altCoh_holds Γ Λ l k R Λ₁ y hl hk hP₁ M.V b
  have B₀ := WeightedShifting.altCoh_holds Γ Λ l k R Λ₀ y hl hk hP₀ M.V b
  have hR : ∀ (g : Λ₀) (v : (Rep.res (Subgroup.inclusion h) M).V), (Rep.res (Subgroup.inclusion h) M).ρ g v = v :=
    fun g v => hM _ v
  have hpre : ∀ f : (Fin b → Fin R) → M.V, (fun x : Fin b → Λ₀ => WeightedShifting.LatticeMonomialCochains.cf Λ₁ y f (Subgroup.inclusion h ∘ x)) =
      WeightedShifting.LatticeMonomialCochains.cf Λ₀ y f := fun f => rfl
  apply CocycleRestrictionBijective.bij_of
  · intro w hw hw0
    rw [CochainRestriction.isCocycle_iff_trivial M hM] at hw
    obtain ⟨f, hf⟩ := B₁.2 w hw
    have h1 := CochainRestriction.cob_pre (Subgroup.inclusion h) _ b _ hf
    rw [CochainRestriction.cob_triv _ (fun g v => rfl)] at h1
    rw [CochainRestriction.cob_triv _ hR] at hw0
    have h2 := CochainRestriction.cob_sub _ b _ _ hw0 h1
    have hf0 : ∀ e, StrictMono e → f e = 0 := B₀.1 f (by convert h2 using 1; funext x; simp)
    have hz : WeightedShifting.LatticeMonomialCochains.cf Λ₁ y f = 0 := by
      funext x
      refine Finset.sum_eq_zero fun e he => ?_
      rw [hf0 e (Finset.mem_filter.1 he).2, smul_zero]
    rw [CochainRestriction.cob_triv M hM]
    have : w = w - WeightedShifting.LatticeMonomialCochains.cf Λ₁ y f := by rw [hz, sub_zero]
    rw [this]
    exact hf
  · intro z hz
    rw [CochainRestriction.isCocycle_iff_trivial _ hR] at hz
    obtain ⟨f, hf⟩ := B₀.2 z hz
    refine ⟨WeightedShifting.LatticeMonomialCochains.cf Λ₁ y f, (CochainRestriction.isCocycle_iff_trivial M hM b _).2 (WeightedShifting.LatticeMonomialCochains.isCocycle_monomialCochain Λ₁ y (fun a ha c hc' => (hy a ha c hc').2) f), ?_⟩
    rw [CochainRestriction.cob_triv _ hR, hpre]
    exact hf
end LatticeRestrictionTrivial
end Classicality
end
section

namespace Classicality
namespace LatticeRestrictionAssembly
theorem latRes_of (hD : LatticeRestrictionStatements.RestrictionDevissage) : LatticeRestrictionStatements.LatRes := by
  intro Γ Λ _ _ l k R Λ₀ Λ₁ h y M hl hk hy ht hL hc hM hN b
  exact hD Γ Λ l k Λ₀ Λ₁ h M hl hk (fun a ha c hc' => (hy a ha c hc').1) hM hN
    (fun M' hM' => LatticeRestrictionTrivial.latRes0 Γ Λ l k R Λ₀ Λ₁ h y M' hl hk hy ht hL hc hM') b
end LatticeRestrictionAssembly
end Classicality
end
section

open CategoryTheory groupCohomology

namespace Classicality
namespace RestrictionConnectingSquare
variable {k G H : Type} [CommRing k] [Group G] [Group H] (ι : H →* G)
noncomputable def restrictCochainsShortComplex (X : ShortComplex (Rep k G)) :
    X.map (cochainsFunctor k G) ⟶ (X.map (Rep.resFunctor ι)).map (cochainsFunctor k H) where
  τ₁ := cochainsMap ι (𝟙 _)
  τ₂ := cochainsMap ι (𝟙 _)
  τ₃ := cochainsMap ι (𝟙 _)
  comm₁₂ := by ext n x; rfl
  comm₂₃ := by ext n x; rfl
theorem exact_le {S : ShortComplex (ModuleCat k)} (h : S.Exact) : Function.Exact S.f.hom S.g.hom := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at h
  rw [LinearMap.exact_iff]
  exact h.symm
theorem inj0 (X : ShortComplex (Rep k G)) (hX : X.ShortExact) : Function.Injective (map (MonoidHom.id G) X.f 0).hom := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj _ 0 c
  rw [← ModuleCat.comp_apply, π_map, ModuleCat.comp_apply, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff] at hc
  rw [ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff]
  have e := congr(($(HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id G) X.f) 0)).hom z)
  have hinj : Function.Injective X.f.hom := (Rep.mono_iff_injective X.f).1 hX.mono_f
  show iCocycles _ 0 z = 0
  funext g
  apply hinj
  have := congrFun (e.symm.trans hc) g
  simp at this
  rw [Pi.zero_apply, map_zero]
  exact this
theorem sq (X : ShortComplex (Rep k G)) (m : ℕ) :
    map (MonoidHom.id G) X.f m ≫ map ι (𝟙 (X.map (Rep.resFunctor ι)).X₂) m =
      map ι (𝟙 (X.map (Rep.resFunctor ι)).X₁) m ≫ map (MonoidHom.id H) (X.map (Rep.resFunctor ι)).f m :=
  by
    have h := congrArg (fun u => HomologicalComplex.homologyMap u m) (restrictCochainsShortComplex ι X).comm₁₂
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact h.symm
theorem sq' (X : ShortComplex (Rep k G)) (m : ℕ) :
    map (MonoidHom.id G) X.g m ≫ map ι (𝟙 (X.map (Rep.resFunctor ι)).X₃) m =
      map ι (𝟙 (X.map (Rep.resFunctor ι)).X₂) m ≫ map (MonoidHom.id H) (X.map (Rep.resFunctor ι)).g m :=
  by
    have h := congrArg (fun u => HomologicalComplex.homologyMap u m) (restrictCochainsShortComplex ι X).comm₂₃
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact h.symm
theorem sqδ (X : ShortComplex (Rep k G)) (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    δ hX i j hij ≫ map ι (𝟙 (X.map (Rep.resFunctor ι)).X₁) j =
      map ι (𝟙 (X.map (Rep.resFunctor ι)).X₃) i ≫ δ ((Rep.shortExact_res ι).2 hX) i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality (restrictCochainsShortComplex ι X)
    (map_cochainsFunctor_shortExact hX) (map_cochainsFunctor_shortExact ((Rep.shortExact_res ι).2 hX)) i j hij
theorem lin {A B C D : ModuleCat k} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} (e : a ≫ b = c ≫ d) :
    b.hom ∘ₗ a.hom = d.hom ∘ₗ c.hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, e]
end RestrictionConnectingSquare
end Classicality
end
section

open CategoryTheory groupCohomology

namespace Classicality
namespace ExactLadder
variable {k G H : Type} [CommRing k] [Group G] [Group H] (ι : H →* G)
theorem exact0 {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N)
    (hf : Function.Injective f) : Function.Exact (0 : PUnit →ₗ[k] M) f := fun y =>
  ⟨fun h => ⟨PUnit.unit, (hf (h.trans (map_zero f).symm)).symm⟩, by rintro ⟨_, rfl⟩; simp⟩
theorem ladder (X : ShortComplex (Rep k G)) (hX : X.ShortExact)
    (h1 : ∀ n, Function.Bijective (map ι (𝟙 (X.map (Rep.resFunctor ι)).X₁) n).hom)
    (h3 : ∀ n, Function.Bijective (map ι (𝟙 (X.map (Rep.resFunctor ι)).X₃) n).hom) (n : ℕ) :
    Function.Bijective (map ι (𝟙 (X.map (Rep.resFunctor ι)).X₂) n).hom := by
  have hY := (Rep.shortExact_res ι).2 hX
  have c₂ := RestrictionConnectingSquare.lin (RestrictionConnectingSquare.sq ι X n).symm
  have c₃ := RestrictionConnectingSquare.lin (RestrictionConnectingSquare.sq' ι X n).symm
  have c₄ := RestrictionConnectingSquare.lin (RestrictionConnectingSquare.sqδ ι X hX n (n + 1) rfl).symm
  have e₂ := RestrictionConnectingSquare.exact_le (mapShortComplex₂_exact hX n)
  have e₃ := RestrictionConnectingSquare.exact_le (mapShortComplex₃_exact hX (i := n) (j := n + 1) rfl)
  have d₂ := RestrictionConnectingSquare.exact_le (mapShortComplex₂_exact hY n)
  have d₃ := RestrictionConnectingSquare.exact_le (mapShortComplex₃_exact hY (i := n) (j := n + 1) rfl)
  cases n with
  | zero =>
    have c₁ : (0 : PUnit →ₗ[k] groupCohomology (X.map (Rep.resFunctor ι)).X₁ 0).comp (0 : PUnit →ₗ[k] PUnit) =
        (map ι (𝟙 (X.map (Rep.resFunctor ι)).X₁) 0).hom.comp (0 : PUnit →ₗ[k] groupCohomology X.X₁ 0) := by
      ext x
      simp
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ c₁ c₂ c₃ c₄
      (exact0 _ (RestrictionConnectingSquare.inj0 X hX)) e₂ e₃ (exact0 _ (RestrictionConnectingSquare.inj0 _ hY)) d₂ d₃ (fun _ => ⟨PUnit.unit, rfl⟩) (h1 0) (h3 0) (h1 1).1
  | succ m =>
    have c₁ := RestrictionConnectingSquare.lin (RestrictionConnectingSquare.sqδ ι X hX m (m + 1) rfl).symm
    have e₁ := RestrictionConnectingSquare.exact_le (mapShortComplex₁_exact hX (i := m) (j := m + 1) rfl)
    have d₁ := RestrictionConnectingSquare.exact_le (mapShortComplex₁_exact hY (i := m) (j := m + 1) rfl)
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ c₁ c₂ c₃ c₄
      e₁ e₂ e₃ d₁ d₂ d₃ (h3 m).2 (h1 (m + 1)) (h3 (m + 1)) (h1 (m + 1 + 1)).1
end ExactLadder
end Classicality
end
section

namespace Classicality
namespace NonzeroFixedVector
theorem fix_ne (l k : ℕ) (hl : l.Prime) {Λ : Type} [CommRing Λ] (hk : (l : Λ) ^ k = 0) {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup l Q) {V : Type} [AddCommGroup V] [Module Λ V] [Finite V] [MulAction Q V] (hV : ∃ v : V, v ≠ 0)
    (h0 : ∀ q : Q, q • (0 : V) = 0) : ∃ v : V, v ≠ 0 ∧ ∀ q : Q, q • v = v := by
  have : Fact l.Prime := ⟨hl⟩
  have hc := hQ.card_modEq_card_fixedPoints V
  have hdiv : l ∣ Nat.card V := by
    obtain ⟨v, hv⟩ := hV
    have h1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.2 ⟨⟨v, 0, hv⟩⟩
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h1)
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨w, hw⟩ := exists_prime_addOrderOf_dvd_card' q hqd
    have hlk : addOrderOf w ∣ l ^ k :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, hk, zero_smul])
    rw [hw] at hlk
    rwa [(Nat.prime_dvd_prime_iff_eq hq hl).1 (hq.dvd_of_dvd_pow hlk)] at hqd
  have hfix : l ∣ Nat.card (MulAction.fixedPoints Q V) :=
    Nat.modEq_zero_iff_dvd.1 (hc.symm.trans (Nat.modEq_zero_iff_dvd.2 hdiv))
  have hne : Nonempty (MulAction.fixedPoints Q V) := ⟨⟨0, h0⟩⟩
  have h2 : 1 < Nat.card (MulAction.fixedPoints Q V) := lt_of_lt_of_le hl.one_lt (Nat.le_of_dvd Nat.card_pos hfix)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := (Finite.one_lt_card_iff_nontrivial.1 h2).exists_pair_ne
  by_cases ha0 : a = 0
  · refine ⟨b, fun hb0 => hab (Subtype.ext (ha0.trans hb0.symm)), hb⟩
  · exact ⟨a, ha0, ha⟩
end NonzeroFixedVector
end Classicality
end
section

open CategoryTheory groupCohomology

namespace Classicality
namespace InvariantsShortExact
variable {Λ G : Type} [CommRing Λ] [Group G]
theorem le_comap (M : Rep Λ G) (g : G) : M.ρ.invariants ≤ M.ρ.invariants.comap (M.ρ g) := fun x hx =>
  (Representation.mem_invariants _ _).2 fun g' => by
    rw [(Representation.mem_invariants _ _).1 hx g, (Representation.mem_invariants _ _).1 hx g']
noncomputable def invariantsShortComplex (M : Rep Λ G) : ShortComplex (Rep Λ G) where
  X₁ := Rep.subrepresentation M M.ρ.invariants (le_comap M)
  X₂ := M
  X₃ := Rep.quotient M M.ρ.invariants (le_comap M)
  f := Rep.subtype M M.ρ.invariants (le_comap M)
  g := Rep.mkQ M M.ρ.invariants (le_comap M)
  zero := by ext x; exact (Submodule.Quotient.mk_eq_zero _).2 x.2
theorem shortExact_sesI (M : Rep Λ G) : (invariantsShortComplex M).ShortExact where
  exact := (forget₂ (Rep Λ G) (ModuleCat Λ)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).1 hx⟩, rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h => Subtype.ext h
  epi_g := (Rep.epi_iff_surjective _).2 <| Submodule.mkQ_surjective _
end InvariantsShortExact
end Classicality
end
section

open CategoryTheory groupCohomology

namespace Classicality
namespace RestrictionDevissageProof
theorem resDev : LatticeRestrictionStatements.RestrictionDevissage := by
  intro Γ Λ _ _ l k Λ₀ Λ₁ h M hl hk hcm hfin hN hT
  suffices H : ∀ n (M : Rep Λ Λ₁), Nat.card M.V = n → Finite M.V →
      (∃ N : Subgroup Λ₁, (∀ x ∈ N, M.ρ x = 1) ∧ ∃ e, Nat.card (Λ₁ ⧸ N) = l ^ e) →
      ∀ b, Function.Bijective (groupCohomology.map (Subgroup.inclusion h) (𝟙 (Rep.res (Subgroup.inclusion h) M)) b).hom from
    H _ M rfl hfin hN
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hn hfin hN b
  by_cases hW : M.ρ.invariants = ⊤
  · exact hT M (fun x v => (Representation.mem_invariants _ _).1 (hW ▸ Submodule.mem_top) x) b
  obtain ⟨N, hN1, e, hcard⟩ := hN
  have hNn : N.Normal := ⟨fun a ha g => by
    have hg : g * a * g⁻¹ = a := Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hcm _ g.2 _ a.2, mul_inv_cancel_right])
    rw [hg]; exact ha⟩
  let φ : Λ₁ ⧸ N →* Module.End Λ M.V := QuotientGroup.lift (N := N) M.ρ fun x hx => MonoidHom.mem_ker.2 (hN1 x hx)
  let _ : MulAction (Λ₁ ⧸ N) M.V := MulAction.compHom M.V φ
  have hfinQ : Finite (Λ₁ ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hl.ne_zero)
  have hQ : IsPGroup l (Λ₁ ⧸ N) := IsPGroup.of_card hcard
  obtain ⟨v, hv⟩ : ∃ v, v ∉ M.ρ.invariants := by
    by_contra hc
    push Not at hc
    exact hW (eq_top_iff.2 fun x _ => hc x)
  have hv0 : v ≠ 0 := fun e0 => hv (e0 ▸ Submodule.zero_mem _)
  obtain ⟨w, hw0, hw⟩ := NonzeroFixedVector.fix_ne l k hl hk hQ ⟨v, hv0⟩ (fun q => map_zero (φ q))
  have hwI : w ∈ M.ρ.invariants := (Representation.mem_invariants _ _).2 fun x => hw (QuotientGroup.mk x)
  have hlt : Nat.card (M.V ⧸ M.ρ.invariants) < n := by
    have h1 := Submodule.card_eq_card_quotient_mul_card M.ρ.invariants
    have h2 : 1 < Nat.card M.ρ.invariants :=
      Finite.one_lt_card_iff_nontrivial.2 ⟨⟨⟨w, hwI⟩, 0, fun e0 => hw0 (congrArg Subtype.val e0)⟩⟩
    have : Finite (M.V ⧸ M.ρ.invariants) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have hpos : 0 < Nat.card (M.V ⧸ M.ρ.invariants) := Nat.card_pos
    rw [← hn, h1]
    nlinarith
  have hfinC : Finite (M.V ⧸ M.ρ.invariants) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hC : ∀ x ∈ N, (InvariantsShortExact.invariantsShortComplex M).X₃.ρ x = 1 := fun x hx => by
    refine LinearMap.ext fun (u : M.V ⧸ M.ρ.invariants) => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective M.ρ.invariants u
    show M.ρ.invariants.mapQ M.ρ.invariants (M.ρ x) (InvariantsShortExact.le_comap M x) (Submodule.mkQ _ u) = Submodule.mkQ _ u
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, hN1 x hx]
    rfl
  exact ExactLadder.ladder (Subgroup.inclusion h) (InvariantsShortExact.invariantsShortComplex M) (InvariantsShortExact.shortExact_sesI M)
    (fun m => hT (InvariantsShortExact.invariantsShortComplex M).X₁ (fun x (u : M.ρ.invariants) => Subtype.ext ((Representation.mem_invariants _ _).1 u.2 x)) m)
    (fun m => ih _ hlt _ rfl hfinC ⟨N, hC, e, hcard⟩ m) b
end RestrictionDevissageProof
theorem latRes_holds : LatticeRestrictionStatements.LatRes := LatticeRestrictionAssembly.latRes_of RestrictionDevissageProof.resDev
end Classicality
end
section

namespace Classicality
theorem unipotentAwayQuasiIso_holds (hJ : UnipotentQuasiIsoStatements.UnipotentQuasiIsoKilled) : T.UnipotentAwayQuasiIso := UnipotentQuasiIsoAssembly.unipotentAwayQuasiIso_of IntegralDuality.filtrationDevissage_holds KernelOperatorLinearity.linearOverHeckeRing_holds hJ
end Classicality

end
section

open ChangeOfWeight CategoryTheory
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FunctionDecompositionStatements
section
variable {T Λ Nn X : Type} [CommRing T] [CommRing Λ] [Group Nn]
structure CoDec {M₁ M₀ : Rep.{0} T Nn} (f : M₁ ⟶ M₀) (Λ₀ Λ₁ : X → Subgroup Nn) (hle : ∀ x, Λ₀ x ≤ Λ₁ x) (a : ∀ x, Rep.{0} Λ (Λ₁ x))
    (E₁ : M₁.V →+ ∀ x, Nn → (a x).V) (E₀ : M₀.V →+ ∀ x, Nn → (a x).V) : Prop where
  inj₁ : Function.Injective E₁
  inj₀ : Function.Injective E₀
  rng₁ : ∀ φ, φ ∈ Set.range E₁ ↔ ∀ x (c : Λ₁ x) g, φ x (g * c) = (a x).ρ c⁻¹ (φ x g)
  rng₀ : ∀ φ, φ ∈ Set.range E₀ ↔ ∀ x (c : Λ₀ x) g, φ x (g * c) = (a x).ρ (Subgroup.inclusion (hle x) c)⁻¹ (φ x g)
  act₁ : ∀ γ v x g, E₁ (M₁.ρ γ v) x g = E₁ v x (γ⁻¹ * g)
  act₀ : ∀ γ v x g, E₀ (M₀.ρ γ v) x g = E₀ v x (γ⁻¹ * g)
  cmp : ∀ v, E₀ (f.hom v) = E₁ v
end
def LatticeRestrictionHypotheses {Γ : Type} [Group Γ] (Λ : Type) [CommRing Λ] (l : ℕ) (Λ₀ Λ₁ : Subgroup Γ) (M : Rep.{0} Λ Λ₁) : Prop :=
  ∃ (k R : ℕ) (y : Γ → Fin R → Λ), l.Prime ∧ (l : Λ) ^ k = 0 ∧ (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) ∧
    (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧ ArithmeticGroupCohomology.IsLatticeSubgroup Λ Λ₀ y ∧ (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) ∧
    Finite M.V ∧ ∃ N : Subgroup Λ₁, (∀ x ∈ N, M.ρ x = 1) ∧ ∃ e, Nat.card (Λ₁ ⧸ N) = l ^ e

def ProductShapiro : Prop := ∀ (T Λ Nn X : Type) [CommRing T] [CommRing Λ] [Group Nn] (M₁ M₀ : Rep.{0} T Nn) (f : M₁ ⟶ M₀)
  (Λ₀ Λ₁ : X → Subgroup Nn) (hle : ∀ x, Λ₀ x ≤ Λ₁ x) (a : ∀ x, Rep.{0} Λ (Λ₁ x)) E₁ E₀, CoDec f Λ₀ Λ₁ hle a E₁ E₀ →
  (∀ x b, Function.Bijective (groupCohomology.map (Subgroup.inclusion (hle x)) (𝟙 (Rep.res (Subgroup.inclusion (hle x)) (a x))) b).hom) →
  ∀ j, Function.Bijective ((groupCohomology.functor T Nn j).map f).hom

def FunDec : Prop := Classicality.T.ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ σ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (Classicality.hU l S Jt) Z₁] [MulAction (siegel L) Z₁]
    (b : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → Z₁) (J : Ideal A) (h : ℕ) (η : Fin h → A) (c : ℕ → Classicality.PlaceRankIndex q (2 * Rank.r) → Fin h → Classicality.LaurentRingAtQ O' q (2 * Rank.r))
    (Pk₁ : Classicality.CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₀ : Classicality.CochainPackage 𝒬t J (siegel L) (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) η c) τC τ
    (P : Classicality.HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ), Classicality.IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) →
    (l : A) ∈ J → Classicality.IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ → Classicality.UnitaryDataAtPrime l 𝒢.jU Jt P → (∀ n r, Classicality.IsIntertwined τ n r r) →
    ∀ n (a : FiniteCoefficientModule A (P.comapGlobalGroup (siegel L).subtype).bare.Δ)
      (f : Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a ⟶ Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a),
    (Pk₁.𝒟.I • ⊤ : Submodule A a.X) = ⊥ →
    (∀ (v : Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a) g,
      (show Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
    ∃ (Λc X : Type) (_ : CommRing Λc) (Λ₀ Λ₁ : X → Subgroup 𝒢.π.ker) (hle : ∀ x, Λ₀ x ≤ Λ₁ x) (ax : ∀ x, Rep.{0} Λc (Λ₁ x))
      (E₁ : ((Rep.resFunctor 𝒢.π.ker.subtype).obj (Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a)).V →+ ∀ x, 𝒢.π.ker → (ax x).V)
      (E₀ : ((Rep.resFunctor 𝒢.π.ker.subtype).obj (Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a)).V →+ ∀ x, 𝒢.π.ker → (ax x).V),
      CoDec ((Rep.resFunctor 𝒢.π.ker.subtype).map f) Λ₀ Λ₁ hle ax E₁ E₀ ∧ ∀ x, LatticeRestrictionHypotheses Λc l (Λ₀ x) (Λ₁ x) (ax x)
end FunctionDecompositionStatements
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory NumberField
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OrbitFunctionStatements
section
variable {Λc UA H Ω : Type} [CommRing Λc] [Group UA] [Group H] [MulAction UA Ω] [MulAction H Ω]
def FnL (Ω : Type) [MulAction H Ω] (K : Subgroup H) (W : Rep.{0} Λc K) : AddSubgroup (Ω → W.V) where
  carrier := {φ | ∀ (k : K) z, φ ((k : H) • z) = W.ρ k (φ z)}
  zero_mem' := fun k z => (map_zero (W.ρ k)).symm
  add_mem' := fun {φ ψ} hφ hψ k z => by simp only [Pi.add_apply, hφ k z, hψ k z, map_add]
  neg_mem' := fun {φ} hφ k z => by simp only [Pi.neg_apply, hφ k z, map_neg]
def FnU (Ω : Type) [MulAction UA Ω] (Ul : Subgroup UA) (V : Type) [AddCommGroup V] : AddSubgroup (Ω → V) where
  carrier := {φ | ∀ u ∈ Ul, ∀ z, φ (u • z) = φ z}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {φ ψ} hφ hψ u hu z => by simp only [Pi.add_apply, hφ u hu z, hψ u hu z]
  neg_mem' := fun {φ} hφ u hu z => by simp only [Pi.neg_apply, hφ u hu z]
end
def OrbDec : Prop := ∀ (Λc Nn UA H Ω : Type) [CommRing Λc] [Group Nn] [Group UA] [Group H] [MulAction UA Ω] [MulAction H Ω]
  (ι : Nn →* UA) (K : Subgroup H) (Ul : Subgroup UA) (W : Rep.{0} Λc K),
  (∀ u v : UA, u * v = v * u) → (∀ (u : UA) (x : H) (z : Ω), u • x • z = x • u • z) →
  (∀ (z : Ω) (u : UA), ∃ γ : Nn, ∃ k : K, u • z = ι γ • (k : H) • z) →
  ∃ (X : Type) (zx : X → Ω), (∀ φ ∈ FnL Ω K W, (∀ x g, φ (ι g • zx x) = 0) → φ = 0) ∧
    (∀ ψ : X → Nn → W.V, (∀ x g (c : Nn) (k : K), ι c • zx x = (k : H) • zx x → ψ x (g * c) = W.ρ k (ψ x g)) →
      ∃ φ ∈ FnL Ω K W, ∀ x g, φ (ι g • zx x) = ψ x g) ∧
    (∀ ψ : X → Nn → W.V, (∀ x g (c : Nn) (u : UA) (k : K), u ∈ Ul → ι c • zx x = u • (k : H) • zx x → ψ x (g * c) = W.ρ k (ψ x g)) →
      ∃ φ ∈ FnL Ω K W ⊓ FnU Ω Ul W.V, ∀ x g, φ (ι g • zx x) = ψ x g)
def UlC [Rank] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
    [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → AdelicSymplecticBasics.Pl L} {κ : ∀ v, Lc.K v ≃+* AdelicSymplecticBasics.Fv L (pv v)} (𝒢 : Glob Lc pv κ) :
    Subgroup 𝒢.prA.ker := (𝒢.jU.comp ((siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).subtype.comp 𝒢.prA.ker.subtype)).ker
abbrev UnitaryLevelSubgroup [Rank] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] (l : ℕ) (S : Finset (AdelicSymplecticBasics.Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) : Subgroup (Classicality.hU l S Jt) :=
  (unitaryProductLevel₂ Jt).subgroupOf (Classicality.hU l S Jt)
def OrbHypC : Prop := Classicality.T.ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∃ ι : 𝒢.π.ker →* 𝒢.prA.ker, (∀ γ, ((ι γ : 𝒢.prA.ker) : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) = Classicality.siegelRationalToAdelic L γ) ∧ (∀ u v : 𝒢.prA.ker, u * v = v * u) ∧
    ∀ (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (u : 𝒢.prA.ker), ∃ γ : 𝒢.π.ker, ∃ k : UnitaryLevelSubgroup l S Jt, u • z = ι γ • ((k : Classicality.hU l S Jt) • z)
def IndFnC : Prop := Classicality.T.ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ σ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (Classicality.hU l S Jt) Z₁] [MulAction (siegel L) Z₁]
    (b : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → Z₁) (J : Ideal A) (h : ℕ) (η : Fin h → A) (c : ℕ → Classicality.PlaceRankIndex q (2 * Rank.r) → Fin h → Classicality.LaurentRingAtQ O' q (2 * Rank.r))
    (Pk₁ : Classicality.CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₀ : Classicality.CochainPackage 𝒬t J (siegel L) (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) η c) τC τ
    (P : Classicality.HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ), Classicality.IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) →
    (l : A) ∈ J → Classicality.IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ → Classicality.UnitaryDataAtPrime l 𝒢.jU Jt P → (∀ n r, Classicality.IsIntertwined τ n r r) →
    ∀ n (a : FiniteCoefficientModule A (P.comapGlobalGroup (siegel L).subtype).bare.Δ)
      (f : Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a ⟶ Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a),
    (Pk₁.𝒟.I • ⊤ : Submodule A a.X) = ⊥ →
    (∀ (v : Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a) g,
      (show Classicality.IndS (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
    ∃ (Λc : Type) (_ : CommRing Λc) (W : Rep.{0} Λc (UnitaryLevelSubgroup l S Jt))
      (G₁ : (Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a).V →+ (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → W.V))
      (G₀ : (Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a).V →+ (Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → W.V)),
      Function.Injective G₁ ∧ Function.Injective G₀ ∧
      (∀ φ, φ ∈ Set.range G₀ ↔ φ ∈ FnL _ (UnitaryLevelSubgroup l S Jt) W) ∧ (∀ φ, φ ∈ Set.range G₁ ↔ φ ∈ FnL _ (UnitaryLevelSubgroup l S Jt) W ⊓ FnU _ (UlC 𝒢) W.V) ∧
      (∀ γ ∈ 𝒢.π.ker, ∀ v z, G₁ ((Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₁.𝒟.F n) a).ρ γ v) z = G₁ v (γ⁻¹ • z)) ∧
      (∀ γ ∈ 𝒢.π.ker, ∀ v z, G₀ ((Classicality.indRep (P.comapGlobalGroup (siegel L).subtype).bare (Pk₀.𝒟.F n) a).ρ γ v) z = G₀ v (γ⁻¹ • z)) ∧
      (∀ v, G₀ (f.hom v) = G₁ v) ∧
      (∀ u ∈ UlC 𝒢, ∀ (k : UnitaryLevelSubgroup l S Jt) (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)), u • z = (k : Classicality.hU l S Jt) • z → W.ρ k = 1) ∧
      ∀ (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (Λ₀ Λ₁ : Subgroup 𝒢.π.ker) (hle : Λ₀ ≤ Λ₁) (ρ : Representation Λc Λ₁ W.V),
        (∀ c, c ∈ Λ₀ ↔ ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = (k : Classicality.hU l S Jt) • z) →
        (∀ c, c ∈ Λ₁ ↔ ∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = u • (k : Classicality.hU l S Jt) • z) →
        (∀ (c : Λ₁) (u : 𝒢.prA.ker) (k : UnitaryLevelSubgroup l S Jt), u ∈ UlC 𝒢 → ((c : 𝒢.π.ker) : siegel L) • z = u • (k : Classicality.hU l S Jt) • z →
          ρ c = W.ρ k⁻¹) →
        FunctionDecompositionStatements.LatticeRestrictionHypotheses Λc l Λ₀ Λ₁ (Rep.of ρ)
end OrbitFunctionStatements
end Classicality
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OrbitStabilizerRep
open FunctionDecompositionStatements OrbitFunctionStatements
section
variable {Λc Nn UA H Ω : Type} [CommRing Λc] [Group Nn] [Group UA] [Group H] [MulAction UA Ω] [MulAction H Ω]
  (ι : Nn →* UA) (K : Subgroup H) (Ul : Subgroup UA) (W : Rep.{0} Λc K)
  (hcomm : ∀ u v : UA, u * v = v * u) (hc : ∀ (u : UA) (x : H) (z : Ω), u • x • z = x • u • z)

def levelStabilizer (z : Ω) : Subgroup Nn where
  carrier := {c | ∃ k : K, ι c • z = (k : H) • z}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro c d ⟨k, hk⟩ ⟨k', hk'⟩
    refine ⟨k' * k, ?_⟩
    rw [map_mul, mul_smul, hk', hc, hk, Subgroup.coe_mul, mul_smul]
  inv_mem' := by
    rintro c ⟨k, hk⟩
    refine ⟨k⁻¹, ?_⟩
    have h1 : z = ι c⁻¹ • (k : H) • z := by rw [← hk, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    conv_rhs => rw [h1, ← hc, ← mul_smul, InvMemClass.coe_inv, inv_mul_cancel, one_smul]

include hcomm hc in
theorem sw2 (c : Nn) (u : UA) (k : H) (w : Ω) : ι c • u • k • w = u • k • ι c • w := by
  rw [← mul_smul, hcomm, mul_smul, hc (ι c) k w]

include hcomm hc in
theorem mul_eq {z : Ω} {c d : Nn} {u u' : UA} {k k' : K} (h : ι c • z = u • (k : H) • z) (h' : ι d • z = u' • (k' : H) • z) :
    ι (c * d) • z = (u' * u) • ((k' * k : K) : H) • z := by
  rw [map_mul, mul_smul, h', sw2 ι hcomm hc, h, Subgroup.coe_mul, mul_smul, mul_smul, hc u (k' : H)]

def stabilizerModUnipotent (z : Ω) : Subgroup Nn where
  carrier := {c | ∃ u ∈ Ul, ∃ k : K, ι c • z = u • (k : H) • z}
  one_mem' := ⟨1, one_mem _, 1, by simp⟩
  mul_mem' := by
    rintro c d ⟨u, hu, k, hk⟩ ⟨u', hu', k', hk'⟩
    exact ⟨u' * u, mul_mem hu' hu, k' * k, mul_eq ι K hcomm hc hk hk'⟩
  inv_mem' := by
    rintro c ⟨u, hu, k, hk⟩
    have e1 : u • (k : H) • ι c⁻¹ • z = z := by
      rw [← sw2 ι hcomm hc, ← hk, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    refine ⟨u⁻¹, inv_mem hu, k⁻¹, ?_⟩
    calc ι c⁻¹ • z = u⁻¹ • ((k⁻¹ : K) : H) • (u • (k : H) • ι c⁻¹ • z) := by
          rw [InvMemClass.coe_inv, ← hc u (k : H)⁻¹, inv_smul_smul, inv_smul_smul]
      _ = _ := by rw [e1]

theorem rinv {k k' : K} (h : W.ρ k = W.ρ k') : W.ρ k⁻¹ = W.ρ k'⁻¹ := by
  calc W.ρ k⁻¹ = W.ρ k⁻¹ * (W.ρ k * W.ρ k'⁻¹) := by rw [h, ← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = W.ρ k'⁻¹ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

variable (htriv : ∀ u ∈ Ul, ∀ (k : K) (z : Ω), u • z = (k : H) • z → W.ρ k = 1)
include hc htriv in
theorem wd {z : Ω} {u u' : UA} (hu : u ∈ Ul) (hu' : u' ∈ Ul) (k k' : K) (h : u • (k : H) • z = u' • (k' : H) • z) :
    W.ρ k = W.ρ k' := by
  have e : (u'⁻¹ * u) • z = ((k⁻¹ * k' : K) : H) • z := by
    have h2 := congrArg (fun w => (k : H)⁻¹ • u'⁻¹ • w) h
    simp only [inv_smul_smul] at h2
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, mul_smul, mul_smul, ← h2, hc u (k : H), ← hc u'⁻¹ (k : H)⁻¹, inv_smul_smul]
  have h1 := htriv _ (mul_mem (inv_mem hu') hu) _ z e
  calc W.ρ k = W.ρ k * (W.ρ k⁻¹ * W.ρ k') := by rw [← map_mul, h1, mul_one]
    _ = W.ρ k' := by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
theorem mem1 {z : Ω} {c : Nn} : c ∈ stabilizerModUnipotent ι K Ul hcomm hc z ↔ ∃ u ∈ Ul, ∃ k : K, ι c • z = u • (k : H) • z := Iff.rfl
def uc {z : Ω} (c : stabilizerModUnipotent ι K Ul hcomm hc z) : UA := ((mem1 ι K Ul hcomm hc).1 c.2).choose
def kc {z : Ω} (c : stabilizerModUnipotent ι K Ul hcomm hc z) : K := ((mem1 ι K Ul hcomm hc).1 c.2).choose_spec.2.choose
theorem uc_mem_subgroup {z : Ω} (c : stabilizerModUnipotent ι K Ul hcomm hc z) : uc ι K Ul hcomm hc c ∈ Ul :=
  ((mem1 ι K Ul hcomm hc).1 c.2).choose_spec.1
theorem stabilizerModUnipotent_smul_eq {z : Ω} (c : stabilizerModUnipotent ι K Ul hcomm hc z) :
    ι c • z = uc ι K Ul hcomm hc c • (kc ι K Ul hcomm hc c : H) • z :=
  ((mem1 ι K Ul hcomm hc).1 c.2).choose_spec.2.choose_spec

def stabilizerRep (z : Ω) : Representation Λc (stabilizerModUnipotent ι K Ul hcomm hc z) W.V where
  toFun c := W.ρ (kc ι K Ul hcomm hc c)⁻¹
  map_one' := by
    have h := wd K Ul W hc htriv (uc_mem_subgroup ι K Ul hcomm hc (1 : stabilizerModUnipotent ι K Ul hcomm hc z)) (one_mem Ul) _ 1
      ((stabilizerModUnipotent_smul_eq ι K Ul hcomm hc (1 : stabilizerModUnipotent ι K Ul hcomm hc z)).symm.trans (by simp))
    rw [rinv K W h, inv_one, map_one]
  map_mul' c d := by
    have h := wd K Ul W hc htriv (uc_mem_subgroup ι K Ul hcomm hc (c * d)) (mul_mem (uc_mem_subgroup ι K Ul hcomm hc d) (uc_mem_subgroup ι K Ul hcomm hc c)) _ _
      ((stabilizerModUnipotent_smul_eq ι K Ul hcomm hc (c * d)).symm.trans
        (by rw [Subgroup.coe_mul]; exact mul_eq ι K hcomm hc (stabilizerModUnipotent_smul_eq ι K Ul hcomm hc c) (stabilizerModUnipotent_smul_eq ι K Ul hcomm hc d)))
    rw [rinv K W h, mul_inv_rev, map_mul]

theorem stabilizerRep_eq_of_smul_eq {z : Ω} (c : stabilizerModUnipotent ι K Ul hcomm hc z) {u : UA} {k : K} (hu : u ∈ Ul) (h : ι c • z = u • (k : H) • z) :
    stabilizerRep ι K Ul W hcomm hc htriv z c = W.ρ k⁻¹ :=
  rinv K W (wd K Ul W hc htriv (uc_mem_subgroup ι K Ul hcomm hc c) hu _ _ ((stabilizerModUnipotent_smul_eq ι K Ul hcomm hc c).symm.trans h))

theorem stabilizerRep_inv_apply {z : Ω} (c : stabilizerModUnipotent ι K Ul hcomm hc z) {u : UA} {k : K} (hu : u ∈ Ul) (h : ι c • z = u • (k : H) • z)
    (v : W.V) : stabilizerRep ι K Ul W hcomm hc htriv z c⁻¹ v = W.ρ k v := by
  have e : stabilizerRep ι K Ul W hcomm hc htriv z c (W.ρ k v) = v := by
    rw [stabilizerRep_eq_of_smul_eq ι K Ul W hcomm hc htriv c hu h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  conv_lhs => rw [← e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl
end
end OrbitStabilizerRep
end Classicality
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EvaluationGluing
open FunctionDecompositionStatements OrbitFunctionStatements OrbitStabilizerRep
section
variable {Λc Nn UA H Ω : Type} [CommRing Λc] [Group Nn] [Group UA] [Group H] [MulAction UA Ω] [MulAction H Ω]
  (ι : Nn →* UA) (K : Subgroup H) (Ul : Subgroup UA) (W : Rep.{0} Λc K)
  (hcomm : ∀ u v : UA, u * v = v * u) (hc : ∀ (u : UA) (x : H) (z : Ω), u • x • z = x • u • z)
  (htriv : ∀ u ∈ Ul, ∀ (k : K) (z : Ω), u • z = (k : H) • z → W.ρ k = 1)

theorem le01 (z : Ω) : levelStabilizer ι K hc z ≤ stabilizerModUnipotent ι K Ul hcomm hc z := by
  rintro c ⟨k, hk⟩
  exact ⟨1, one_mem _, k, by rw [one_smul]; exact hk⟩

def evE {X M : Type} [AddCommGroup M] (zx : X → Ω) (G : M →+ (Ω → W.V)) : M →+ (∀ _ : X, Nn → W.V) where
  toFun v x g := G v (ι g • zx x)
  map_zero' := by funext x g; simp
  map_add' v v' := by funext x g; simp

theorem evE_apply {X M : Type} [AddCommGroup M] (zx : X → Ω) (G : M →+ (Ω → W.V)) (v : M) (x : X) (g : Nn) :
    evE ι K W zx G v x g = G v (ι g • zx x) := rfl

include htriv in
theorem glue {T X : Type} [CommRing T] (zx : X → Ω)
    (hA : ∀ φ ∈ FnL Ω K W, (∀ x g, φ (ι g • zx x) = 0) → φ = 0)
    (hB : ∀ ψ : X → Nn → W.V, (∀ x g (c : Nn) (k : K), ι c • zx x = (k : H) • zx x → ψ x (g * c) = W.ρ k (ψ x g)) →
      ∃ φ ∈ FnL Ω K W, ∀ x g, φ (ι g • zx x) = ψ x g)
    (hC : ∀ ψ : X → Nn → W.V, (∀ x g (c : Nn) (u : UA) (k : K), u ∈ Ul → ι c • zx x = u • (k : H) • zx x →
      ψ x (g * c) = W.ρ k (ψ x g)) → ∃ φ ∈ FnL Ω K W ⊓ FnU Ω Ul W.V, ∀ x g, φ (ι g • zx x) = ψ x g)
    {M₁ M₀ : Rep.{0} T Nn} (f : M₁ ⟶ M₀) (G₁ : M₁.V →+ (Ω → W.V)) (G₀ : M₀.V →+ (Ω → W.V))
    (i₁ : Function.Injective G₁) (i₀ : Function.Injective G₀) (r₀ : ∀ φ, φ ∈ Set.range G₀ ↔ φ ∈ FnL Ω K W)
    (r₁ : ∀ φ, φ ∈ Set.range G₁ ↔ φ ∈ FnL Ω K W ⊓ FnU Ω Ul W.V)
    (a₁ : ∀ γ v z, G₁ (M₁.ρ γ v) z = G₁ v (ι γ⁻¹ • z)) (a₀ : ∀ γ v z, G₀ (M₀.ρ γ v) z = G₀ v (ι γ⁻¹ • z))
    (cm : ∀ v, G₀ (f.hom v) = G₁ v) :
    CoDec f (fun x => levelStabilizer ι K hc (zx x)) (fun x => stabilizerModUnipotent ι K Ul hcomm hc (zx x)) (fun x => le01 ι K Ul hcomm hc (zx x))
      (fun x => Rep.of (stabilizerRep ι K Ul W hcomm hc htriv (zx x))) (evE ι K W zx G₁) (evE ι K W zx G₀) := by
  have mem1' : ∀ v, G₁ v ∈ FnL Ω K W ⊓ FnU Ω Ul W.V := fun v => (r₁ _).1 ⟨v, rfl⟩
  have mem0' : ∀ v, G₀ v ∈ FnL Ω K W := fun v => (r₀ _).1 ⟨v, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v v' h
    apply i₁
    have := hA (G₁ v - G₁ v') (sub_mem (AddSubgroup.mem_inf.1 (mem1' v)).1 (AddSubgroup.mem_inf.1 (mem1' v')).1) fun x g => by
      have e := congrFun (congrFun h x) g
      rw [evE_apply, evE_apply] at e
      simp [e]
    exact sub_eq_zero.1 this
  · intro v v' h
    apply i₀
    have := hA (G₀ v - G₀ v') (sub_mem (mem0' v) (mem0' v')) fun x g => by
      have e := congrFun (congrFun h x) g
      rw [evE_apply, evE_apply] at e
      simp [e]
    exact sub_eq_zero.1 this
  · intro φ
    constructor
    · rintro ⟨v, rfl⟩ x c g
      obtain ⟨u, hu, k, hk⟩ := (mem1 ι K Ul hcomm hc).1 c.2
      rw [evE_apply, evE_apply]
      show G₁ v (ι (g * c) • zx x) = stabilizerRep ι K Ul W hcomm hc htriv (zx x) c⁻¹ (G₁ v (ι g • zx x))
      rw [stabilizerRep_inv_apply ι K Ul W hcomm hc htriv c hu hk, map_mul, mul_smul, hk, sw2 ι hcomm hc,
        (AddSubgroup.mem_inf.1 (mem1' v)).2 u hu, (AddSubgroup.mem_inf.1 (mem1' v)).1 k]
    · intro hφ
      obtain ⟨φ', hm, hφ'⟩ := hC φ fun x g c u k hu h => by
        rw [hφ x ⟨c, (mem1 ι K Ul hcomm hc).2 ⟨u, hu, k, h⟩⟩ g]
        exact stabilizerRep_inv_apply ι K Ul W hcomm hc htriv ⟨c, _⟩ hu h _
      obtain ⟨v, hv⟩ := (r₁ φ').2 hm
      exact ⟨v, funext fun x => funext fun g => by rw [evE_apply, hv, hφ']⟩
  · intro φ
    constructor
    · rintro ⟨v, rfl⟩ x c g
      obtain ⟨k, hk⟩ := c.2
      have hk' : ι (Subgroup.inclusion (le01 ι K Ul hcomm hc (zx x)) c : Nn) • zx x = (1 : UA) • (k : H) • zx x := by
        rw [one_smul]; exact hk
      rw [evE_apply, evE_apply]
      show G₀ v (ι (g * c) • zx x) = stabilizerRep ι K Ul W hcomm hc htriv (zx x) (Subgroup.inclusion (le01 ι K Ul hcomm hc (zx x)) c)⁻¹
        (G₀ v (ι g • zx x))
      rw [stabilizerRep_inv_apply ι K Ul W hcomm hc htriv _ (one_mem _) hk', map_mul, mul_smul, hk, hc (ι g), (mem0' v) k]
    · intro hφ
      obtain ⟨φ', hm, hφ'⟩ := hB φ fun x g c k h => by
        have h' : ι c • zx x = (1 : UA) • (k : H) • zx x := by rw [one_smul]; exact h
        rw [hφ x ⟨c, ⟨k, h⟩⟩ g]
        exact stabilizerRep_inv_apply ι K Ul W hcomm hc htriv _ (one_mem _) h' _
      obtain ⟨v, hv⟩ := (r₀ φ').2 hm
      exact ⟨v, funext fun x => funext fun g => by rw [evE_apply, hv, hφ']⟩
  · intro γ v x g
    show G₁ (M₁.ρ γ v) (ι g • zx x) = G₁ v (ι (γ⁻¹ * g) • zx x)
    rw [a₁, map_mul, mul_smul]
  · intro γ v x g
    show G₀ (M₀.ρ γ v) (ι g • zx x) = G₀ v (ι (γ⁻¹ * g) • zx x)
    rw [a₀, map_mul, mul_smul]
  · intro v
    funext x g
    show G₀ (f.hom v) (ι g • zx x) = G₁ v (ι g • zx x)
    rw [cm]
end
end EvaluationGluing
end Classicality
end
end
section

open CategoryTheory NormFunctor ChangeOfWeight
set_option linter.unusedSectionVars false

noncomputable section
namespace Classicality
namespace IntertwiningNaturality
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A Γ Γ' Z Z' O : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group Γ'] [MulAction ℋ Z] [MulAction Γ Z]
  [MulAction ℋ Z'] [MulAction Γ Z'] [MulAction Γ' Z'] {J : Ideal A} {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem intertwines_self_of_isKernelInducedMap [Fact l.Prime] {Pk : CochainPackage 𝒬 J Γ Z η c} {Pk' : CochainPackage 𝒬 J Γ Z' η c} {k : Z' → Multiset Z} {τC τ}
    (hK : IsKernelInducedMap Pk Pk' k τC τ) (hop : ∀ n i, KerOp 𝒬 𝒬 k n i i) (n : ℕ) (r : 𝒬.WeylInvariantLevelRing J n) : IsIntertwined τ n r r := by
  apply hK.inv n r r
  have g := hK.gen n
  exact IntertwinedSubring₂.isIntertwined_self_of_generators 𝒬 J τC n (IntertwinedSubring₂.intertwines_algebraMap 𝒬 J τC n g.1 fun i => g.2.2 i i (hop n i))
    (fun z => (g.2.1 z).1) (fun z => (g.2.1 z).2.1) (fun z => (g.2.1 z).2.2) _

theorem val_s (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) : InvariantRing.val _ _ (Pk.𝒟.s n a) = 𝒬.o J n a := by
  rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
theorem cochainPackage_ideal_eq_J (Pk : CochainPackage 𝒬 J Γ Z η c) : Pk.𝒟.I = J := by rw [Pk.hD.I, Pk.hE.I, Pk.hC.I]
theorem cochainPackage_kappa_eq (Pk : CochainPackage 𝒬 J Γ Z η c) : Pk.𝒟.κ = Λ.κ := by rw [Pk.hD.κ, Pk.hE.κ, Pk.hC.κ]
theorem cochainPackage_s_eq_s (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J Γ' Z' η c) : Pk.𝒟.s = Pk'.𝒟.s :=
  funext fun n => RingHom.ext fun a => Subtype.ext ((val_s Pk n a).trans (val_s Pk' n a).symm)

theorem cls_of [Fact l.Prime] (hg : HeckeValueSums.Good 𝒬 J) (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A)
    (v : ((Pk.𝒟.F n).obj X).V) : ∃ x, Pk.i n X v = eliminationClass Pk.hE n X x := by
  obtain ⟨y, hy⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  obtain ⟨x, rfl⟩ := QuotientClassAdditivity.cls_surj Pk.hE n X y
  have hw : ∀ w, Pk.s n w X (eliminationClass Pk.hE n X x) = eliminationClass Pk.hE n X (WeylValueOnFunctions.weylOperator₃ Pk.hC n X hg w x) := fun w => by
    obtain ⟨Y, hY⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg (permElementPi w))
    exact Pk.weylOperator₃ n w X x _ Y hY fun z => WeylValueOnFunctions.wey_apply_eq_sum_translates Pk.hC n X hg w Y hY x z
  refine ⟨∑ w, WeylValueOnFunctions.weylOperator₃ Pk.hC n X hg w x, ?_⟩
  rw [← hy]
  exact (Finset.sum_congr rfl fun w _ => hw w).trans (map_sum (QuotientClassAdditivity.classAddHom Pk.hE n X) _ _).symm

theorem comp_id [Fact l.Prime] (hg : HeckeValueSums.Good 𝒬 J) {Pk : CochainPackage 𝒬 J Γ Z η c} {Pk' : CochainPackage 𝒬 J Γ Z' η c} {k : Z → Multiset Z'}
    {k' : Z' → Multiset Z} {τC τ τC' τ'} (hK : IsKernelInducedMap Pk' Pk k τC τ) (hK' : IsKernelInducedMap Pk Pk' k' τC' τ')
    (hk : ∀ (V : Type) [AddCommGroup V] (f : Z → V) z, kernelSum k (kernelSum k' f) z = f z) (n : ℕ) (X : ModuleCat.{0} A)
    (v : ((Pk.𝒟.F n).obj X).V) : τ n X (τ' n X v) = v := by
  obtain ⟨x, hx⟩ := cls_of hg Pk n X v
  have h2 := hK.cls n X _ _ (hK'.cls n X v x hx)
  have h3 : τC n X (τC' n X x) = x := Pk.hC.inj n X (by rw [hK.val, hK'.val]; exact funext fun z => hk _ _ z)
  rw [h3, ← hx] at h2
  exact Pk.hD.inj n X h2
end

theorem snat_eq_of_isIntertwined_self {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 𝒴 : PrimeToPFunctor A Γ U R}
    {τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V} (h : SemilinearNatMap 𝒳 𝒴 (IsIntertwined τ) τ) (hr : ∀ n r, IsIntertwined τ n r r) :
    SemilinearNatMap 𝒳 𝒴 (fun _ => Eq) τ :=
  ⟨h.nat, h.rho, fun n X r r' v e => by subst e; exact hr n r X v⟩

theorem good_of {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (hm : 0 < m) (hl : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) :
    HeckeValueSums.Good 𝒬 J := by
  refine ⟨hm, fun n => ?_⟩
  have : ((l ^ n : ℕ) : A ⧸ J ^ Λ.κ n) = 0 := by
    rcases hl n with h0 | h1
    · rw [h0, pow_zero, Ideal.one_eq_top]; exact Subsingleton.elim _ _
    · rw [← map_natCast (Ideal.Quotient.mk (J ^ Λ.κ n)), Ideal.Quotient.eq_zero_iff_mem]; push_cast; exact h1
  rw [← map_natCast (MvPolynomial.C : A ⧸ J ^ Λ.κ n →+* 𝒬.T J n), this, map_zero]
end IntertwiningNaturality
end Classicality
end
end
