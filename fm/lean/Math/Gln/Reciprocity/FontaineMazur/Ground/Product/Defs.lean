import Gln.Reciprocity.FontaineMazur.Ground.Copies
import Gln.ForMathlib.ValuedLattice.RealFiltration.Map
import Gln.ForMathlib.CatZeroCone.FiniteSum

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

section Reading

variable {L M : Type*} [CompleteMetricLattice L] [CompleteMetricLattice M]

class IsDimensionScalingReading (f : BoundedLatticeHom L M) (c : outParam ℝ) : Prop where
  nonneg : 0 ≤ c
  val_map : ∀ a, val (f a) = c * val a

namespace IsDimensionScalingReading

theorem layerCakeIntegrand_map (χ : M → ℝ) (s : ℝ → L) (f : BoundedLatticeHom L M) :
    layerCakeIntegrand χ (fun a => f (s a)) = layerCakeIntegrand (fun S => χ (f S)) s := by
  ext a; simp [layerCakeIntegrand, apply_ite f]

variable (f : BoundedLatticeHom L M) {c : ℝ} [reading : IsDimensionScalingReading f c]
include reading

theorem relVal_map (a b : L) : relVal (f a) (f b) = c * relVal a b := by
  rw [relVal, relVal, ← map_inf f, val_map (f := f), val_map (f := f), mul_sub]

theorem dist_map (a b : L) : dist (f a) (f b) = c * dist a b := by
  simp only [dist_eq_relVal_add_relVal, relVal_map f, mul_add]

theorem continuous : Continuous f :=
  (LipschitzWith.of_dist_le' fun a b => (dist_map f a b).le).continuous

theorem map_iSup {ι : Sort*} (a : ι → L) : f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine le_antisymm ?_ (iSup_le fun i => OrderHomClass.mono f (le_iSup a i))
  have mono : Monotone fun s : Finset (PLift ι) => s.sup fun i => a i.down := fun _ _ h => Finset.sup_mono h
  have e : ⨆ s : Finset (PLift ι), s.sup (fun i => a i.down) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup]; exact (iSup_eq_iSup_finset' a).symm
  refine le_of_tendsto' (((continuous f).tendsto _).comp (e ▸ tendsto_atTop_iSup mono)) fun s => ?_
  simp only [Function.comp, map_finset_sup]
  exact Finset.sup_le fun i _ => le_iSup (fun i => f (a i)) i.down

theorem map_iInf {ι : Sort*} (a : ι → L) : f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine le_antisymm (le_iInf fun i => OrderHomClass.mono f (iInf_le a i)) ?_
  have anti : Antitone fun s : Finset (PLift ι) => s.inf fun i => a i.down := fun _ _ h => Finset.inf_mono h
  have e : ⨅ s : Finset (PLift ι), s.inf (fun i => a i.down) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf]; exact (iInf_eq_iInf_finset' a).symm
  refine ge_of_tendsto' (((continuous f).tendsto _).comp (e ▸ tendsto_atTop_iInf anti)) fun s => ?_
  simp only [Function.comp, map_finset_inf]
  exact Finset.le_inf fun i _ => iInf_le (fun i => f (a i)) i.down

def filt (x : RealFiltration L) : RealFiltration M where
  step a := f (x.step a)
  antitone_step := (OrderHomClass.mono f).comp_antitone x.antitone_step
  iInf_le_step a := by simpa only [map_iInf f] using OrderHomClass.mono f (x.iInf_le_step a)
  integrable_mul := by
    rw [layerCakeIntegrand_map]
    convert x.integrable_mul.const_mul c using 2 with a
    simp only [layerCakeIntegrand, val_map (f := f)]; ring

@[simp] theorem step_filt (x : RealFiltration L) (a : ℝ) : (filt f x).step a = f (x.step a) := rfl

end IsDimensionScalingReading

end Reading

section RunningMean

variable {X : Type*} [CatZeroCone X]

def runningSum (ξ : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => runningSum ξ n ∔ ξ n

def runningMean (ξ : ℕ → X) (n : ℕ) : X := (n : ℝ≥0)⁻¹ • runningSum ξ n

@[simp] theorem runningSum_zero (ξ : ℕ → X) : runningSum ξ 0 = 0 := rfl

theorem runningSum_succ (ξ : ℕ → X) (n : ℕ) : runningSum ξ (n + 1) = runningSum ξ n ∔ ξ n := rfl

end RunningMean

variable {Λ : DepthSpace} {E F P : Bundle Λ}

namespace Embedding

variable (e : Embedding E F)

instance : IsDimensionScalingReading e.sub 1 := ⟨zero_le_one, by simp⟩

def hom : MetricLatticeHom E.Sub F.Sub := ⟨⟨e.sub, OrderHomClass.mono e.sub⟩, e.val_sub, map_top e.sub⟩

def filt (x : RealFiltration E.Sub) : RealFiltration F.Sub := x.map e.hom

@[simp] theorem step_filt (x : RealFiltration E.Sub) (a : ℝ) : (e.filt x).step a = e.sub (x.step a) := rfl

end Embedding

namespace Tensor

variable (t : Tensor E F P) (x : RealFiltration E.Sub) (y : RealFiltration F.Sub)

instance isReading_productLeft : IsDimensionScalingReading t.left F.dim := ⟨F.dim_nonneg, by simp [mul_comm]⟩

instance isReading_productRight : IsDimensionScalingReading t.right E.dim := ⟨E.dim_nonneg, by simp⟩

def inl : RealFiltration P.Sub := IsDimensionScalingReading.filt t.left x

def inr : RealFiltration P.Sub := IsDimensionScalingReading.filt t.right y

def sum : RealFiltration P.Sub := t.inl x ∔ t.inr y

@[simp] theorem step_inl (a : ℝ) : (t.inl x).step a = t.left (x.step a) := rfl

@[simp] theorem step_inr (a : ℝ) : (t.inr y).step a = t.right (y.step a) := rfl

@[simp] theorem swap_inl : t.swap.inl y = t.inr y := rfl

@[simp] theorem swap_inr : t.swap.inr x = t.inl x := rfl

@[simp] theorem swap_sum : t.swap.sum y x = t.sum x y := coneAdd_comm ..

theorem inf_le_step_sum (a b : ℝ) : t.left (x.step a) ⊓ t.right (y.step b) ≤ (t.sum x y).step (a + b) :=
  RealFiltration.step_inf_step_le_step_coneAdd (t.inl x) (t.inr y) a b

theorem step_sum_le_sup (a b : ℝ) : (t.sum x y).step (a + b) ≤ t.left (x.step a) ⊔ t.right (y.step b) :=
  RealFiltration.step_coneAdd_le_sup (t.inl x) (t.inr y) a b

end Tensor

namespace Ground

variable {ι : Type*} [Countable ι] (G : Ground Λ)

def FiltOn (s : Set ι) (x : RealFiltration G.Sub) : Prop := ∀ a, G.IsSupportedOnFactors s (x.step a)

def copySum (s : Finset ι) (x : ι → RealFiltration G.Sub) : RealFiltration G.Sub :=
  coneSum s fun i => (G.copy i).filt (x i)

end Ground

end FontaineMazurTheory
