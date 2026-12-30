import Gln.GaussianModel.Foundations.Statement.TangentLines
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers
import Gln.GaussianModel.Foundations.Statement.LinesOfPrimes

namespace GaussianFoundations.Moduli
open Filter Galois Lines Places Integers
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L']

def IsomorphicLines {Ω : Lin} [Tensor Ω] [Complete Ω] (A A' : Flags Ω) : Prop := A.HasGraph A' ∧ ((⊤ : SubField Ω).Rich → A.StrictlyIsomorphic A')

structure HasTangent (c : SmoothCurve L) {Φ : Lin} [Tensor Φ] (x : c.Valued Φ) : Prop where
  exists_line : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (y : c.Valued Ω) (A : Flags Ω),
    (⊤ : SubField Ω).Rich ∧ c.SamePoint x y ∧ A.unit = 1 ∧ c.IsTangent y A
  enlarge {K : Lin} [Tensor K] {y : c.Valued K} : c.SamePoint x y → ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding K Ω) (A : Flags Ω),
    ((⊤ : SubField K).Rich → (⊤ : SubField Ω).Rich) ∧ A.unit = 1 ∧ c.IsTangent (c.extend j y) A
  rescale {Ω : Lin} [Tensor Ω] [Complete Ω] {y : c.Valued Ω} {A A' : Flags Ω} {ξ : ℝ} : c.SamePoint x y → c.IsTangent y A →
    c.IsTangent (c.shift ξ y) A' → IsomorphicLines A (A'.rescale (Real.exp ξ))
  converse {Ω : Lin} [Tensor Ω] [Complete Ω] {y : c.Valued Ω} {A A' : Flags Ω} {ξ : ℝ} : c.SamePoint x y → c.IsTangent y A →
    A'.IsLine → A.HasGraph (A'.rescale (Real.exp ξ)) → c.IsTangent (c.shift ξ y) A'

structure HasTangentOfPeriodsNeTop (c : SmoothCurve L) {Φ : Lin} [Tensor Φ] (x : c.Valued Φ) : Prop where
  tangent : c.periods x ≠ ⊤ → HasTangent c x
  length {ℓ : ℝ} : Flow.line.HasLength (c.periods x) ℓ → ∃ p n : ℕ, p.Prime ∧ ℓ = Real.log (p ^ n)
  char {p n : ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {y : c.Valued Ω} {A : Flags Ω} : p.Prime →
    Flow.line.HasLength (c.periods x) (Real.log (p ^ n)) → c.SamePoint x y → c.IsTangent y A → IsomorphicLines A (A.rescale p)

structure CurveModuliProperties (c : SmoothCurve L) : Prop where
  stages : c.stages.NeBot
  place (v : L.Place) : HasTangentOfPeriodsNeTop c (c.place v)
  regular {Φ : Lin} [Tensor Φ] (x : c.Valued Φ) : c.IsRegular x → HasTangentOfPeriodsNeTop c x
  infinite : {p | c.HasChar p}.Infinite

def Extends {L₀ : Lin} [World L₀] {k F : SubField L₀} (τ : PartialFieldEmb F L) (e : PartialFieldEmb k L) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄, k X → τ X = e X

structure CurveModuliStructure (c : SmoothCurve L) : Prop where
  generic : HasTangent c (c.embed ((SitedFieldEmbedding.id L).toPartialFieldEmb c.field))
  unique : ∃! M, c.IsModuli M
  consts_lt {M} : c.IsModuli M → c.consts < M
  flow {M} {ι : Type} [Finite ι] (ξ) {X : L.Sub ι} : c.IsModuli M → M X → M (c.flow ξ X)
  rich {F} : c.consts ≤ F → F ≤ c.field → F.Rich
  finite {M} : c.IsModuli M → FiniteOver M c.field
  integers {M} {L₀ : Lin} [World L₀] [Large L₀] (Θ : Integers.Theta L₀) (e : PartialFieldEmb (constants L₀) L) : c.IsModuli M → e.range ≤ c.consts →
    ∃ τ : PartialFieldEmb Θ.field L, Extends τ e ∧ M = c.consts ⊔ τ.range ∧ ∀ t ξ, τ (Θ.A (t + ξ)) = c.flow ξ (τ (Θ.A t))

def NotApproximableByMatrices (c : SmoothCurve L) : Prop := ∃ (m : ℕ) (B : Fin m → L.Sub Unit) (ε : ℝ), (∀ i, c.consts (B i)) ∧ 0 < ε ∧
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (B' : Fin m → Submodule K (Fin n → K)), 0 < n →
    ¬∀ i j, |(Module.finrank K ↥(B' i ⊓ B' j) : ℝ) / n - rk (B i ⊓ B j)| ≤ ε

def Commutes (c : SmoothCurve L) (c' : SmoothCurve L') {M : SubField L} (τ : PartialFieldEmb M L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (ξ), M X → τ (c.flow ξ X) = c'.flow ξ (τ X)

def CurvesEmbedWithCommonTangent (c : SmoothCurve L) (c' : SmoothCurve L') : Prop := ∀ M M' (e : PartialFieldEmb c.consts L'),
  c.IsModuli M → c'.IsModuli M' → e.range ≤ c'.consts → {p | c.HasChar p ∧ c'.HasChar p}.Infinite →
    ∃ τ : PartialFieldEmb M L', Extends τ e ∧ Commutes c c' τ ∧ τ.range ≤ M' ∧ (e.range = c'.consts ∨ M = c.field → M' = c'.consts ⊔ τ.range) ∧
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (σ : PartialFieldEmb c.field Ω) (σ' : PartialFieldEmb c'.field Ω) (A : Flags Ω), (⊤ : SubField Ω).Rich ∧ A.unit = 1 ∧
      c.IsTangent (c.embed σ) A ∧ c'.IsTangent (c'.embed σ') A ∧ ∀ (ι : Type) [Finite ι], (∀ X : L.Sub ι, M X → σ' (τ X) = σ X) ∧
        ∀ X : L'.Sub ι, M' X → (σ.range ⊔ (σ'.restrict (F := c'.consts) fun _ _ _ => c'.alg_of_const).range) (σ' X)

def Proportional {F : SubField L} (τ : PartialFieldEmb F L') : Prop := ∃ a > 0, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X →
  (Bdl (τ X) ↔ Bdl X) ∧ (Bdl X → ht (τ X) = a * ht X) ∧ ∀ X', F X' → IsSubbundlePair X' X → ∀ w, h0 (τ X') (τ X) (a * w) = a * h0 X' X w

def OneCurve (c : SmoothCurve L) (c' : SmoothCurve L') : Prop := ∀ (τ : PartialFieldEmb c.field L') (e : PartialFieldEmb c.consts L'),
  Extends τ e → e.range = c'.consts → τ.range = c'.field → Commutes c c' τ → Proportional τ

structure CurveModuliLaws (c : SmoothCurve L) : Prop where
  curve : ∃ c₀ : SmoothCurve L, c.IsModuli c₀.field ∧ c₀.IsModuli c₀.field ∧ c.Covers c₀ ∧ c₀.AlmostAllPrimes ∧ ∀ p, c₀.HasChar p → c.HasChar p
  shared {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L') : {p | c.HasChar p ∧ c'.HasChar p}.Infinite
  same {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L') {M M'} (e : PartialFieldEmb c.consts L') :
    c.IsModuli M → c'.IsModuli M' → e.range = c'.consts → ∃ τ : PartialFieldEmb M L', Extends τ e ∧ Commutes c c' τ ∧ τ.range = M'
  covers {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L') (e : PartialFieldEmb c.consts L') : e.range = c'.consts →
    ∃ (d : SmoothCurve L) (d' : SmoothCurve L') (τ : PartialFieldEmb d.field L'),
      c.Covers d ∧ c'.Covers d' ∧ Extends τ e ∧ Commutes d d' τ ∧ τ.range = d'.field ∧ Proportional τ

def ConstantsIsomorphismExtends : Prop := ∀ (L L' : Lin) [World L] [World L'] [Large L] [Large L'] (Θ : Integers.Theta L) (Θ' : Integers.Theta L')
  (e : PartialFieldEmb (constants L) L'), e.range = constants L' → ∃ τ : PartialFieldEmb Θ.field L', Extends τ e ∧ τ.range = Θ'.field ∧
    (∃ F : Above Θ' .line, ∀ t ξ, τ (Θ.A (t + ξ)) = F.act (Flow.line.real ξ) (τ (Θ.A t))) ∧
    ∀ (N N') (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
      [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] [T2Space G'],
      IsClosure Θ.field N → IsClosure Θ'.field N' → ∀ (E : GalExt Θ.field N G) (E' : GalExt Θ'.field N' G'),
        ∃ (ρ : PartialFieldEmb N L') (f : G ≃ₜ* G'), Extends ρ τ ∧ ρ.range = N' ∧ ∀ g (ι : Type) [Finite ι] (X : L.Sub ι), N X → E' (f g) (ρ X) = ρ (E g X)

def ModuliFieldGeneratesIntegerField (c : SmoothCurve L) : Prop := ∀ M (L₀ : Lin) [World L₀] [Large L₀] (Θ : Integers.Theta L₀) (e : PartialFieldEmb c.consts L₀),
  c.IsModuli M → e.range ≤ constants L₀ → ∃ (L₁ : Lin) (_ : World L₁) (_ : Large L₁) (j : Ext L₀ L₁) (Θ₁ : Integers.Theta L₁),
    j.KeepsSlopes ∧ (∀ p, Θ₁.primes.div p = j.div (Θ.primes.div p)) ∧ (∀ t, Θ₁.A t = j (Θ.A t)) ∧
    ∃ (ρ : PartialFieldEmb M L₁) (N : Above Θ₁ .line), Θ₁.field = constants L₁ ⊔ ρ.range ∧
      (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, (c.consts X → ρ X = j (e X)) ∧ (M X → ∀ ξ, ρ (c.flow ξ X) = N.act (Flow.line.real ξ) (ρ X))) ∧
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (σ : PartialFieldEmb c.field Ω) (τ : PartialFieldEmb Θ₁.field Ω),
      let F := σ.range ⊔ (τ.restrict (F := constants L₁) le_sup_left).range
      (⊤ : SubField Ω).Rich ∧ (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, M X → σ X = τ (ρ X)) ∧ τ.range ≤ F ∧ FiniteOver τ.range F

def LiesInLarge (c : SmoothCurve L) : Prop := Integers.Theta L → (Neutral : Class L).HasSwaps →
  ∃ (L₀ : Lin) (_ : World L₀) (_ : Large L₀) (_ : Integers.Theta L₀) (e : PartialFieldEmb c.consts L₀), e.range ≤ constants L₀

def IntegersAreSmooth : Prop := ∀ (L₀ : Lin) [World L₀] [Large L₀] (Θ : Integers.Theta L₀),
  ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (j : Ext L₀ L) (c : SmoothCurve L), j.KeepsSlopes ∧ (Neutral : Class L).HasSwaps ∧
    let i : SitedFieldEmbedding L₀ L := ⟨j.toEmb, j.map_perm⟩
    (constants L₀).image i ≤ c.consts ∧ c.field = c.consts ⊔ Θ.field.image i ∧ (∀ t ξ, j (Θ.A (t + ξ)) = c.flow ξ (j (Θ.A t))) ∧
      ∀ᶠ p in atTop, p.Prime → c.HasChar p

def ProperCover : Prop := ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (c : SmoothCurve L) (M : SubField L),
  c.IsModuli M ∧ c.consts < M ∧ M < c.field

end GaussianFoundations.Moduli
