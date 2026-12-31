import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.Subcovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.ExhaustedBases

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Powers FormsAsCovers.Near
open GaussianFoundations.Integers (Realisation)
open Grand (Arith thetaCode HasField Fld InvertibleMatrixClass)
open Grand.Volume (Exact)
open FormsAsCovers.Cover.ClassField (sqMap)

variable {L : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))]
  [FormsAsCovers.Graph.IsGauss (Fld n)] {Λ : LanglandsGroupTheory.Labels W (Fld n)}

def MatchesAllCovers {F : CoverField L} [Closed.IsCover F] {𝓣 : F.Two} {S} (B : Diagonal.Base 𝓣 S) {Y : ℕ → GaussianFoundations.Flow} {M : ∀ j, Integers.Cover (thetaCode L) (Y j)}
    (Γ : ∀ j, LanglandsGroupTheory.Labels (M j) (Fld n)) (s : ∀ j, Set ((FormsAsCovers.Close.flow (Γ j) → ℝ) × (ℕ → InvertibleMatrixClass F.Sq))) : Prop :=
  ∀ ⦃L₂ : Lin⦄ [World L₂] [Sheaves L₂] [Places L₂] (R : Realisation (absolute L) L₂), ∃ c, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] [Products Ω] ⦃k : SubField Ω⦄ [Exact k] ⦃σ⦄
    (H : ContainsCurveConstants R k σ), 0 < c ∧ ∀ ⦃G : Type⦄ [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (z : Zone (Weil L) G) (j), H.BandEquationsMatch z B (Γ j) (s j) c

variable (L n) in
def AreTied : LieCover.SubcoverPredicate L n := fun F _ M Γ s => ∀ [Closed.IsCover F] (le : ∀ j, (CoverField.of (M j)).field ≤ F.field), F.Two →
  ∃ (𝓣 : F.Two) (S : _) (B : Diagonal.Base 𝓣 S), (∀ x, Yoneda.Fixes B x) ∧ MatchesAllCovers B Γ fun j => Prod.map id (fun x i => InvertibleMatrixClass.emb (sqMap (le j)) (x i)) '' s j

theorem isUsual_areTied (abs : LanglandsGroupTheory.IsAbsolute W) : (AreTied L n).IsUsual Λ := by
  intro Y M C inside L' _ _ _ R₀ R rich same D u eqs
  obtain _ | ⟨⟨𝓣⟩⟩ := isEmpty_or_nonempty (CoverField.of M).Two
  · exact .of_forall fun _ _ _ => isEmptyElim
  obtain ⟨S, ext, const⟩ := FormsAsCovers.Cover.Link.exists_smaller R₀ (Maass.Legs.exists_restricts W M (abs.le M)).choose_spec
  choose π res using fun j => Maass.Legs.exists_restricts M (C j).cover (inside j)
  choose f near using eqs
  choose g has copy using fun x : ℕ × ℕ => FormsAsCovers.Cover.Link.exists_same_formula (res x.1) ((same _).1.trans ext.symm) ((same _).2.trans const.symm) (f x.1 x.2)
  rw [← ext]
  filter_upwards [eventually_exists_isListed n 𝓣 (by rwa [show Powers.Bands.consts S.curve = Powers.Bands.consts R₀.curve by simp only [Powers.Bands.consts, const]]) g,
    eventually_countable_forall.2 copy] with p ⟨T, B, fixes, ties⟩ copy
  refine fun le _ => ⟨𝓣, T, B, fixes, fun _ _ _ _ R => (ties R).imp fun c ties _ _ _ _ _ _ _ H => (ties H).imp_right fun ties _ _ _ _ z j => ties z (C j).labels (res j) ?_⟩
  rintro _ ⟨_, ⟨⟨ψ, v⟩, ⟨mem, low⟩, rfl⟩, rfl⟩
  exact ⟨((D j v).1 ∘ π j, (D j v).2), ⟨(continuous_of_mem mem :).comp (π j).2, (adj_comp (res j) _).symm ▸
    (Motives.Onto.measurePreserving ⟨π j, (res j).surjective, (res j).pos_eq⟩).integrable_comp_of_integrable (FormsAsCovers.Cover.hasDegrees_of_mem mem).adj, fun i =>
      let ⟨k, a, b⟩ := near j v i; ⟨(j, k), has (j, k) a, (copy (j, k)).symm ▸ (b p).emb _⟩⟩, fun y => low (π j y)⟩

end FormsAsCovers.Summit.Prime
