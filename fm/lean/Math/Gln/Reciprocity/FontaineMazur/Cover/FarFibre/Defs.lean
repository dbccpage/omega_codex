import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ}

abbrev Scales.point (X : Scales ℕ) (n : ℕ) : Pt K := .central (log (X.factor n))

class Cover.FrobeniusLaw.Along (law : FrobeniusLaw K) (X : Scales ℕ) : Prop where
  tendsto : ∀ D : Pt K → ℝ, Continuous D → HasCompactSupport D →
    Tendsto (fun n => frobeniusSum law.measure D (X.point n)) X.filter (𝓝 (deg D))

theorem Cover.FrobeniusLaw.exists_along (law : FrobeniusLaw K) : ∃ X : Scales ℕ, X.IsFar ∧ law.Along X := by
  obtain ⟨X, far, h⟩ := law.equidistributed
  exact ⟨.ofSeq (fun n => exp (X n)) fun _ => exp_pos _, Scales.isFar_ofSeq _ (tendsto_exp_atTop.comp far),
    ⟨fun D a b => by simpa [Scales.point] using (h D a b).mono_left (Scales.ofSeq_le _ _)⟩⟩

def Cover.Places.depthAt (V : Places P law) (D : Pt K → ℝ) (x : Pt K) : Λ :=
  ∑ᶠ p, V.chart p fun g => ((Pt.frob p g)⁻¹ * x).freq * D ((Pt.frob p g)⁻¹ * x)

namespace Scales

variable (X : Scales ℕ)

def farDepths (Λ : DepthSpace) : DepthSpace := (X.exists_depthLimit fun _ => Λ).choose

def farDepthLimit (Λ : DepthSpace) : X.DepthLimit (fun _ => Λ) (X.farDepths Λ) :=
  (X.exists_depthLimit fun _ => Λ).choose_spec.some

variable [X.IsFar]

def farBundle (E : Bundle Λ) : Bundle (X.farDepths Λ) := (X.exists_bundleLimit (X.farDepthLimit Λ) fun _ => E).choose

def farLimit (E : Bundle Λ) : X.BundleLimit (X.farDepthLimit Λ) (fun _ => E) (X.farBundle E) :=
  (X.exists_bundleLimit (X.farDepthLimit Λ) fun _ => E).choose_spec.some

abbrev old : BoundedLatticeHom E.Sub (X.farBundle E).Sub := (X.farLimit E).old

instance : (X.farBundle E).IsNeutral := (X.farLimit E).isNeutral_of_isFar

@[simp] theorem dim_farBundle : (X.farBundle E).dim = E.dim := (X.farLimit E).dim_const

instance [IsSpace E] : IsSpace (X.farBundle E) := { dim_eq := X.dim_farBundle.trans IsSpace.dim_eq }

def farTensor (t : Tensor E W T) : Tensor (X.farBundle E) (X.farBundle W) (X.farBundle T) :=
  (X.exists_tensorLimit (X.farLimit E) (X.farLimit W) (X.farLimit T) fun _ => t).choose

theorem tensorLimit_farTensor (t : Tensor E W T) :
    X.TensorLimit (X.farLimit E) (X.farLimit W) (X.farLimit T) (fun _ => t) (X.farTensor t) :=
  (X.exists_tensorLimit (X.farLimit E) (X.farLimit W) (X.farLimit T) fun _ => t).choose_spec

def farEmbedding (e : Embedding E T) : Embedding (X.farBundle E) (X.farBundle T) :=
  (X.exists_embeddingLimit (X.farLimit E) (X.farLimit T) fun _ => e).choose

theorem embeddingLimit_farEmbedding (e : Embedding E T) :
    X.EmbeddingLimit (X.farLimit E) (X.farLimit T) (fun _ => e) (X.farEmbedding e) :=
  (X.exists_embeddingLimit (X.farLimit E) (X.farLimit T) fun _ => e).choose_spec

@[simp] theorem farSubspace_left (t : Tensor E W T) (U : E.Sub) : X.old (t.left U) = (X.farTensor t).left (X.old U) :=
  (X.tensorLimit_farTensor t).constLimit_left_of_tensorLimit U

@[simp] theorem farSubspace_right (t : Tensor E W T) (U : W.Sub) : X.old (t.right U) = (X.farTensor t).right (X.old U) :=
  (X.tensorLimit_farTensor t).constLimit_right_of_tensorLimit U

@[simp] theorem farSubspace_sub (e : Embedding E T) (U : E.Sub) : X.old (e.sub U) = (X.farEmbedding e).sub (X.old U) :=
  (X.embeddingLimit_farEmbedding e).constLimit_embedding_sub U

def farSections (S : (Pt K → ℝ) → E.Sub) (D : Pt K → ℝ) : (X.farBundle E).Sub :=
  (X.farLimit E).limSub fun n => S (left (X.point n) D)

def IsFarChart (V : Places P law) (C : Chart (X.farDepths Λ) (volume : Measure (Pt K))) : Prop :=
  ∀ D, Continuous D → HasCompactSupport D → (X.farDepthLimit Λ).Lim (fun n => V.depthAt D (X.point n)) (C D)

open Classical in
def farDepth (V : Places P law) (D : Pt K → ℝ) : X.farDepths Λ := if h : ∃ C, X.IsFarChart V C then h.choose D else 0

def IsRational (V : Places P law) (Y : (X.farBundle W).Sub) (fibre : Pt K → W.Sub) : Prop :=
  ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ y δ, 0 ≤ δ → δ ≤ θ • X.farDepth V ((Metric.ball y θ).indicator 1) →
    dist (Y.red δ) ((X.old (fibre y)).red δ) ≤ ε * size δ

def farRank (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (t : Tensor E W T) (U : T.Sub) (Y : (X.farBundle W).Sub) : ℝ :=
  limsup (fun ψ => d / deg ψ *
    relVal (X.old U) ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y)) (thin K)

end Scales

end FontaineMazurTheory
