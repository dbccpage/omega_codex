import Gln.GaussianModel.Foundations.Flow.HaarVolume
import Gln.Motives.AbelianVarieties.Primes

noncomputable section
namespace AbelianMotives
open MeasureTheory Measure Topology

structure QGroup : Type 1 where
  carrier : Type
  [group : Group carrier]
  [metric : MetricSpace carrier]
  [compact : CompactSpace carrier]
  [left : IsIsometricSMul carrier carrier]
  [right : IsIsometricSMul carrierᵐᵒᵖ carrier]

namespace QGroup

instance : CoeSort QGroup Type := ⟨carrier⟩
attribute [coe] carrier
attribute [instance] group metric compact left right

variable (G : QGroup)

theorem dist_mul_mul_le (a b a' b' : G) : dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  simpa using dist_triangle (a * b) (a' * b) (a' * b')

instance : IsUniformGroup G where
  uniformContinuous_div := Metric.uniformContinuous_iff.2 fun ε e => ⟨ε / 2, half_pos e, fun p q h => by
    have := G.dist_mul_mul_le p.1 p.2⁻¹ q.1 q.2⁻¹
    rw [dist_inv_inv] at this
    rw [Prod.dist_eq, max_lt_iff] at h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linarith [h.1, h.2]⟩

instance : IsTopologicalGroup G := inferInstance
instance : MeasurableSpace G := borel G
instance : BorelSpace G := ⟨rfl⟩

def haar : Measure G := haarMeasure ⊤

instance : IsHaarMeasure G.haar := isHaarMeasure_haarMeasure _
instance : IsProbabilityMeasure G.haar := ⟨haarMeasure_self⟩

theorem eq_haar (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] : μ = G.haar := by
  simpa [haar] using haarMeasure_unique μ ⊤

instance : IsMulRightInvariant G.haar := ⟨fun g =>
  have : IsProbabilityMeasure (G.haar.map (· * g)) := ⟨by simp [Measure.map_apply (measurable_mul_const g)]⟩
  G.eq_haar _⟩

instance : IsInvInvariant G.haar := ⟨
  have : IsProbabilityMeasure G.haar.inv := ⟨by simp [Measure.inv_apply]⟩
  G.eq_haar _⟩

end QGroup

@[ext] structure Z (G : QGroup) : Type where
  t : ℝ
  g : G

namespace Z
variable {G : QGroup}

instance instMul : Mul (Z G) := ⟨fun x y => ⟨x.t + y.t, x.g * y.g⟩⟩
instance instOne : One (Z G) := ⟨⟨0, 1⟩⟩
instance instInv : Inv (Z G) := ⟨fun x => ⟨-x.t, x.g⁻¹⟩⟩

@[simp] theorem t_mul (x y : Z G) : (x * y).t = x.t + y.t := rfl
@[simp] theorem g_mul (x y : Z G) : (x * y).g = x.g * y.g := rfl
@[simp] theorem t_one : (1 : Z G).t = 0 := rfl
@[simp] theorem g_one : (1 : Z G).g = 1 := rfl
@[simp] theorem t_inv (x : Z G) : x⁻¹.t = -x.t := rfl
@[simp] theorem g_inv (x : Z G) : x⁻¹.g = x.g⁻¹ := rfl

instance instGroup : Group (Z G) := .ofLeftAxioms (fun _ _ _ => Z.ext (add_assoc ..) (mul_assoc ..))
  (fun _ => Z.ext (zero_add _) (one_mul _)) fun _ => Z.ext (neg_add_cancel _) (inv_mul_cancel _)

@[simp] theorem t_div (x y : Z G) : (x / y).t = x.t - y.t := by rw [div_eq_mul_inv, sub_eq_add_neg]; rfl
@[simp] theorem g_div (x y : Z G) : (x / y).g = x.g / y.g := by rw [div_eq_mul_inv, div_eq_mul_inv]; rfl

instance instMetricSpace : MetricSpace (Z G) := .induced (fun z => (z.t, z.g))
  (fun _ _ h => Z.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) inferInstance

theorem dist_eq (x y : Z G) : dist x y = max (dist x.t y.t) (dist x.g y.g) := rfl

def equivProd : Z G ≃ᵢ ℝ × G where
  toFun z := (z.t, z.g)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

@[simp] theorem equivProd_apply (z : Z G) : equivProd z = (z.t, z.g) := rfl
@[simp] theorem equivProd_symm_apply (x : ℝ × G) : equivProd.symm x = ⟨x.1, x.2⟩ := rfl

instance : IsIsometricSMul (Z G) (Z G) := ⟨fun _ => .of_dist_eq fun _ _ => by simp [dist_eq]⟩
instance : IsIsometricSMul (Z G)ᵐᵒᵖ (Z G) := ⟨fun _ => .of_dist_eq fun _ _ => by simp [dist_eq]⟩

instance : ProperSpace (Z G) := ⟨fun x r => by
  have := equivProd.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (equivProd x) r)
  exact this⟩

@[fun_prop] theorem continuous_t : Continuous (t : Z G → ℝ) := equivProd.continuous.fst
@[fun_prop] theorem continuous_g : Continuous (g : Z G → G) := equivProd.continuous.snd

@[fun_prop] theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → ℝ} {k : X → G} (hf : Continuous f)
    (hk : Continuous k) : Continuous fun x => (⟨f x, k x⟩ : Z G) :=
  equivProd.symm.continuous.comp (hf.prodMk hk)

theorem isCompact_t {s : Set ℝ} (h : IsCompact s) : IsCompact {z : Z G | z.t ∈ s} := by
  convert (equivProd (G := G)).toHomeomorph.isCompact_preimage.2 (h.prod isCompact_univ) using 1
  ext z
  exact (and_iff_left trivial).symm

theorem isProperMap_t : IsProperMap (t : Z G → ℝ) :=
  isProperMap_iff_isCompact_preimage.2 ⟨continuous_t, fun _ => isCompact_t⟩

def tau (s : ℝ) : Z G := ⟨s, 1⟩

@[simp] theorem tau_t (s : ℝ) : (tau s : Z G).t = s := rfl
@[simp] theorem tau_g (s : ℝ) : (tau s : Z G).g = 1 := rfl
@[simp] theorem tau_zero : (tau 0 : Z G) = 1 := rfl
theorem tau_add (s u : ℝ) : (tau (s + u) : Z G) = tau s * tau u := by ext <;> simp
theorem tau_neg (s : ℝ) : (tau (-s) : Z G) = (tau s)⁻¹ := by ext <;> simp
theorem tau_sub (s u : ℝ) : (tau (s - u) : Z G) = tau s / tau u := by ext <;> simp
theorem tau_comm (s : ℝ) (z : Z G) : tau s * z = z * tau s := by ext <;> simp [add_comm]
@[fun_prop] theorem continuous_tau : Continuous (tau : ℝ → Z G) := continuous_mk continuous_id continuous_const

def R (z : Z G) : ℝ := Real.exp z.t

theorem R_pos (z : Z G) : 0 < z.R := Real.exp_pos _
@[simp] theorem R_one : (1 : Z G).R = 1 := Real.exp_zero
@[simp] theorem R_mul (x y : Z G) : (x * y).R = x.R * y.R := Real.exp_add ..
@[simp] theorem R_inv (x : Z G) : x⁻¹.R = x.R⁻¹ := Real.exp_neg _
@[simp] theorem R_tau (s : ℝ) : (tau s : Z G).R = Real.exp s := rfl
@[fun_prop] theorem continuous_R : Continuous (R : Z G → ℝ) := continuous_t.rexp

variable (G) in
def flow : GaussianFoundations.Flow where
  carrier := Z G
  pos := t
  pos_mul := t_mul
  abs_pos_sub_le _ _ := le_max_left ..
  isCompact_ker := isCompact_t isCompact_singleton
  real := tau
  real_add := tau_add
  pos_real := tau_t
  real_comm := tau_comm
  dist_real s u := by simp [dist_eq, Real.dist_eq]

@[simp] theorem flow_pos (z : Z G) : (flow G).pos z = z.t := rfl
@[simp] theorem flow_real (s : ℝ) : (flow G).real s = tau s := rfl

instance : IsUniformGroup (Z G) := (inferInstance : IsUniformGroup (flow G))
instance instIsTopologicalGroup : IsTopologicalGroup (Z G) := inferInstance
instance instMeasurableSpace : MeasurableSpace (Z G) := borel (Z G)
instance instBorelSpace : BorelSpace (Z G) := ⟨rfl⟩

@[fun_prop] theorem measurable_t : Measurable (t : Z G → ℝ) := continuous_t.measurable
@[fun_prop] theorem measurable_g : Measurable (g : Z G → G) := continuous_g.measurable
@[fun_prop] theorem measurable_R : Measurable (R : Z G → ℝ) := continuous_R.measurable

@[fun_prop] theorem measurable_mk {X : Type*} [MeasurableSpace X] {f : X → ℝ} {k : X → G} (hf : Measurable f)
    (hk : Measurable k) : Measurable fun x => (⟨f x, k x⟩ : Z G) :=
  equivProd.symm.continuous.measurable.comp (hf.prodMk hk)

end Z

def kappa (G : QGroup) : Measure (Z G) := (volume.prod G.haar).map Z.equivProd.symm

variable {G : QGroup}

theorem kappa_fromProd : MeasurePreserving Z.equivProd.symm (volume.prod G.haar) (kappa G) :=
  ⟨Z.equivProd.symm.continuous.measurable, rfl⟩

theorem kappa_toProd : MeasurePreserving Z.equivProd (kappa G) (volume.prod G.haar) :=
  MeasurePreserving.symm Z.equivProd.symm.toHomeomorph.toMeasurableEquiv kappa_fromProd

theorem kappa_time : MeasurePreserving Z.t (kappa G) volume :=
  (measurePreserving_fst (μ := volume) (ν := G.haar)).comp kappa_toProd

theorem integral_kappa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Z G → E} (hf : Integrable f (kappa G)) :
    ∫ z, f z ∂kappa G = ∫ t, ∫ g, f ⟨t, g⟩ ∂G.haar :=
  (kappa_fromProd.integral_comp Z.equivProd.symm.toHomeomorph.measurableEmbedding f).symm.trans
    (integral_prod _ (kappa_fromProd.integrable_comp_of_integrable hf))

instance : IsMulLeftInvariant (kappa G) := ⟨fun z => (kappa_fromProd.comp
  (((measurePreserving_add_left volume z.t).prod (measurePreserving_mul_left G.haar z.g)).comp kappa_toProd)).map_eq⟩

theorem kappa_eq_volume : kappa G = (volume : Measure (Z.flow G)) :=
  @GaussianFoundations.Flow.eq_volume (Z.flow G) (kappa G) (inferInstance : IsMulLeftInvariant (kappa G)) kappa_time

instance : IsHaarMeasure (kappa G) := by
  rw [kappa_eq_volume]; exact (inferInstance : IsHaarMeasure (volume : Measure (Z.flow G)))
instance : IsMulRightInvariant (kappa G) := by
  rw [kappa_eq_volume]; exact (inferInstance : IsMulRightInvariant (volume : Measure (Z.flow G)))
instance : IsInvInvariant (kappa G) := by
  rw [kappa_eq_volume]; exact (inferInstance : IsInvInvariant (volume : Measure (Z.flow G)))
instance : NullSingletonClass (kappa G) := by
  rw [kappa_eq_volume]; exact (inferInstance : NullSingletonClass (volume : Measure (Z.flow G)))

end AbelianMotives
