import Gln.Reciprocity.FontaineMazur.Windows.DigitProfiles
import Gln.Reciprocity.FontaineMazur.Model.CentredPointBundle
import Gln.Reciprocity.FontaineMazur.Registers.EntropyCone

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

variable (G V X) in
structure ReceivesPaths where
  filter : Ultrafilter ℝ
  point : (ℝ → X) → RealFiltration G.Sub
  mean_eq : ∀ {x}, IsTame x → (point x).mean = 0
  tendsto_inner : ∀ {x y}, IsTame x → IsTame y → Tendsto (fun u => ⟪x u, y u⟫) filter (𝓝 ⟪point x, point y⟫)
  tendsto_pairing : ∀ {y x}, IsTame y → IsTame x → ∀ 𝔭 {s : ℝ}, 0 ≤ s →
    Tendsto (fun u => conePairing 𝔭 (s * exp u) (y u) (x u) / exp u) filter (𝓝 (pairing (s • V 𝔭) (point y) (point x)))
  dist_truncate : ∀ {x}, IsTame x → ∀ {R : ℝ≥0} {ε : ℝ}, (∀ u, dist (x u) ((x u).truncate R) ≤ ε) →
    dist (point x) ((point x).truncate R) ≤ ε
  exists_near : ∀ {x}, IsTame x → ∀ {r r' D D' : ℝ}, (∀ u, NearHeightLE r (x u) (D * exp u)) → r < r' → D < D' →
    ∃ y, dist (point x) y ≤ r' ∧ HtLE y D'
  point_perm : ∀ {x}, IsTame x → ∀ g : LocalPerm, point (fun u => g • x u) = g • point x
  point_const : ∀ z, point (fun _ => EntropyCone.point X z) = Registers.point z
  onSites : ∀ {x}, IsTame x → ∀ {I}, (∀ u, DependsOnVar (x u) (pattern I)) → G.OnSites (point x)

def ReceivesPaths.window (W : ReceivesPaths X G V) (a : κ → DigitProfile) (U : SampleSpace → κ → 𝓞 F) :
    RealFiltration G.Sub := W.point (path X a U)

def Models := ∀ (F : Type) [Field F] [NumberField F], (F →+* AlgebraicClosure ℚ) → FiltrationCone F

variable (G) in
def HasWindows (V : Places Λ) (M : Models) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* AlgebraicClosure ℚ), Nonempty (ReceivesPaths (M F σ) G (V.field σ))

end FontaineMazurTheory.Window
