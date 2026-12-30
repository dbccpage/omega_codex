import Mathlib

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory

class Scaled (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] where
  pos : D → ℝ
  pos_mul (σ τ : D) : pos (σ * τ) = pos σ + pos τ
  continuous_pos : Continuous pos
  isCompact_pos (a b : ℝ) : IsCompact (pos ⁻¹' Icc a b)
  exists_pos : ∃ σ, 0 < pos σ
  [group : IsTopologicalGroup D]
  [t2 : T2Space D]
  [second : SecondCountableTopology D]
  [borel : BorelSpace D]

export Scaled (pos pos_mul continuous_pos)
attribute [simp] pos_mul
attribute [fun_prop] continuous_pos
attribute [instance 40] Scaled.group Scaled.t2 Scaled.second Scaled.borel

variable {D D' D'' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] [Group D''] [TopologicalSpace D''] [MeasurableSpace D''] [Scaled D'']
  {σ τ : D}

instance (priority := 40) Scaled.weaklyLocallyCompact : WeaklyLocallyCompactSpace D :=
  ⟨fun σ => ⟨_, Scaled.isCompact_pos (pos σ - 1) (pos σ + 1), continuous_pos.continuousAt (Icc_mem_nhds (by simp) (by simp))⟩⟩

variable (D) in
def posHom : D →* Multiplicative ℝ := .mk' (fun σ => .ofAdd (pos σ)) pos_mul

@[simp] theorem pos_one : pos (1 : D) = 0 := map_one (posHom D)
@[simp] theorem pos_inv (σ : D) : pos σ⁻¹ = -pos σ := map_inv (posHom D) σ
@[simp] theorem pos_div (σ τ : D) : pos (σ / τ) = pos σ - pos τ := map_div (posHom D) σ τ
@[simp] theorem pos_zpow (σ : D) (n : ℤ) : pos (σ ^ n) = n * pos σ := (map_zpow (posHom D) σ n).trans (zsmul_eq_mul (pos σ) n)
@[simp] theorem pos_pow (σ : D) (n : ℕ) : pos (σ ^ n) = n * pos σ := by simpa using pos_zpow σ n

def expo (σ : D) : ℝ := Real.exp (pos σ)

@[simp] theorem expPosition_pos (σ : D) : 0 < expo σ := Real.exp_pos _
@[simp] theorem expPosition_nonneg (σ : D) : 0 ≤ expo σ := (expPosition_pos σ).le
@[simp] theorem discExp_ne_zero (σ : D) : expo σ ≠ 0 := (expPosition_pos σ).ne'
@[simp] theorem expPosition_one : expo (1 : D) = 1 := by simp [expo]
@[simp] theorem exponent_mul₂ (σ τ : D) : expo (σ * τ) = expo σ * expo τ := by simp [expo, Real.exp_add]
@[simp] theorem discExp_inv (σ : D) : expo σ⁻¹ = (expo σ)⁻¹ := by simp [expo, Real.exp_neg]
@[simp] theorem expPosition_pow (σ : D) (n : ℕ) : expo (σ ^ n) = expo σ ^ n := by simp [expo, Real.exp_nat_mul]
@[simp] theorem discExp_eq_one_iff_pos_eq_zero : expo σ = 1 ↔ pos σ = 0 := by simp [expo]
@[fun_prop] theorem continuous_expMap₂ : Continuous (expo : D → ℝ) := by unfold expo; fun_prop

variable (D) in
def inertia : Subgroup D := (posHom D).ker

@[simp] theorem mem_inertia : σ ∈ inertia D ↔ pos σ = 0 := .rfl
instance : (inertia D).Normal := (posHom D).normal_ker
theorem isCompact_inertia : IsCompact (inertia D : Set D) := by convert Scaled.isCompact_pos (D := D) 0 0; ext; simp
instance : CompactSpace (inertia D) := isCompact_iff_compactSpace.1 isCompact_inertia
instance : IsClosed (inertia D : Set D) := isCompact_inertia.isClosed

variable (D) in
def Scaled.Line : Prop := Surjective (pos : D → ℝ)

variable (D) in
structure Scaled.Cyclic (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  range_eq : range (QuaternionForms.pos : D → ℝ) = range fun n : ℤ => n * ℓ

open Classical in
variable (D) in
def Scaled.posMeasure : Measure ℝ := if Scaled.Line D then volume else Measure.count.restrict (range (pos : D → ℝ))

variable (D) in
def haar : Measure D := Classical.epsilon fun μ => μ.IsHaarMeasure ∧ μ.map pos = Scaled.posMeasure D

variable (D D') in
structure ScaledHom extends D →ₜ* D' where
  pos_map' (σ : D) : pos (toFun σ) = pos σ

namespace ScaledHom

instance instFunLike : FunLike (ScaledHom D D') D D' where
  coe π := π.toFun
  coe_injective := by rintro ⟨f, _⟩ ⟨g, _⟩ h; obtain rfl : f = g := DFunLike.coe_injective h; rfl

instance : MonoidHomClass (ScaledHom D D') D D' where
  map_one π := π.map_one'
  map_mul π := π.map_mul'

instance : ContinuousMapClass (ScaledHom D D') D D' := ⟨fun π => π.continuous_toFun⟩

variable (π : ScaledHom D D')

@[ext] theorem ext {π ρ : ScaledHom D D'} (h : ∀ σ, π σ = ρ σ) : π = ρ := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : D →ₜ* D') (h) : ⇑(mk f h) = f := rfl
@[simp] theorem pos_map (σ : D) : pos (π σ) = pos σ := π.pos_map' σ
@[simp] theorem discExp_map (σ : D) : expo (π σ) = expo σ := by simp [expo]
@[fun_prop] theorem continuous : Continuous π := map_continuous π

theorem isCompact_preimage {K : Set D'} (h : IsCompact K) : IsCompact (π ⁻¹' K) := by
  obtain ⟨a, b, s⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨(h.image continuous_pos).bddBelow, (h.image continuous_pos).bddAbove⟩
  exact (Scaled.isCompact_pos a b).of_isClosed_subset (h.isClosed.preimage π.continuous) fun σ m => s ⟨_, m, by simp⟩

variable (D) in
protected def id : ScaledHom D D := ⟨.id D, fun _ => rfl⟩

def comp (ρ : ScaledHom D' D'') (π : ScaledHom D D') : ScaledHom D D'' := ⟨ρ.1.comp π.1, fun σ => (ρ.pos_map _).trans (π.pos_map σ)⟩

@[simp] theorem id_apply : ScaledHom.id D σ = σ := rfl
@[simp] theorem comp_apply (ρ : ScaledHom D' D'') : ρ.comp π σ = ρ (π σ) := rfl

end ScaledHom

structure Profile (D : Type) [TopologicalSpace D] where
  toFun : D → ℝ
  continuous' : Continuous toFun
  nonneg' (σ : D) : 0 ≤ toFun σ
  compact' : HasCompactSupport toFun

namespace Profile
set_option linter.unusedSectionVars false

instance : FunLike (Profile D) D ℝ := ⟨toFun, fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ => by congr⟩

variable (P Q : Profile D) {c : ℝ}

@[ext] theorem ext {P Q : Profile D} (h : ∀ σ, P σ = Q σ) : P = Q := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : D → ℝ) (a b c) : ⇑(mk f a b c) = f := rfl
@[fun_prop] theorem continuous : Continuous P := P.continuous'
@[simp] theorem nonneg (σ : D) : 0 ≤ P σ := P.nonneg' σ
theorem compact : HasCompactSupport P := P.compact'

instance instZero : Zero (Profile D) := ⟨0, continuous_const, by simp, .zero⟩
instance instAdd : Add (Profile D) := ⟨fun P Q => ⟨fun σ => P σ + Q σ, by fun_prop, fun σ => add_nonneg (by simp) (by simp), P.compact.add Q.compact⟩⟩

instance instSub : Sub (Profile D) :=
  ⟨fun P Q => ⟨fun σ => max (P σ - Q σ) 0, by fun_prop, by simp, P.compact.comp₂_left (m := fun a b : ℝ => max (a - b) 0) Q.compact (by simp)⟩⟩

instance : SMul ℝ (Profile D) := ⟨fun c P => ⟨fun σ => max c 0 * P σ, by fun_prop, fun σ => mul_nonneg (by simp) (by simp), P.compact.mul_left⟩⟩

instance : Lattice (Profile D) where
  le P Q := ∀ σ, P σ ≤ Q σ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k σ := (h σ).trans (k σ)
  le_antisymm _ _ h k := ext fun σ => (h σ).antisymm (k σ)
  sup P Q := ⟨fun σ => max (P σ) (Q σ), by fun_prop, by simp, P.compact.comp₂_left (m := max) Q.compact (by simp)⟩
  inf P Q := ⟨fun σ => min (P σ) (Q σ), by fun_prop, by simp, P.compact.comp₂_left (m := min) Q.compact (by simp)⟩
  le_sup_left _ _ _ := le_max_left ..
  le_sup_right _ _ _ := le_max_right ..
  sup_le _ _ _ h k σ := max_le (h σ) (k σ)
  inf_le_left _ _ _ := min_le_left ..
  inf_le_right _ _ _ := min_le_right ..
  le_inf _ _ _ h k σ := le_min (h σ) (k σ)

theorem le_def {P Q : Profile D} : P ≤ Q ↔ ∀ σ, P σ ≤ Q σ := .rfl
@[simp] theorem zero_apply : (0 : Profile D) σ = 0 := rfl
@[simp] theorem add_apply : (P + Q) σ = P σ + Q σ := rfl
@[simp] theorem sub_apply : (P - Q) σ = max (P σ - Q σ) 0 := rfl
@[simp] theorem smul_apply : (c • P) σ = max c 0 * P σ := rfl
@[simp] theorem sup_apply : (P ⊔ Q) σ = max (P σ) (Q σ) := rfl
@[simp] theorem inf_apply : (P ⊓ Q) σ = min (P σ) (Q σ) := rfl
@[simp] protected theorem zero_le : 0 ≤ P := P.nonneg

instance instAddCommMonoid : AddCommMonoid (Profile D) where
  add_assoc _ _ _ := ext fun _ => add_assoc ..
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm ..
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Profile D) where
  add_le_add_left _ _ h _ σ := by simpa using h σ

open Classical in
def of (f : D → ℝ) : Profile D :=
  if h : Continuous f ∧ HasCompactSupport f then ⟨fun σ => max (f σ) 0, h.1.max continuous_const, by simp, h.2.comp_left (g := (max · 0)) (by simp)⟩ else 0

theorem of_apply {f : D → ℝ} (h : Continuous f) (k : HasCompactSupport f) : of f σ = max (f σ) 0 := by simp [of, h, k]

def mass : ℝ := ∫ σ, P σ ∂haar D

def measure : Measure D := (haar D).withDensity fun σ => .ofReal (P σ)

def shift (τ : D) : Profile D := ⟨fun σ => P (σ * τ⁻¹), by fun_prop, by simp, P.compact.comp_homeomorph (.mulRight τ⁻¹)⟩

def sharp (τ : D) : Profile D :=
  ⟨fun σ => expo τ * P (τ * σ), by fun_prop, by simp, (P.compact.comp_homeomorph (.mulLeft τ)).mul_left⟩

def adj : Profile D :=
  ⟨fun σ => expo σ⁻¹ * P σ⁻¹, by fun_prop, by simp, (P.compact.comp_homeomorph (.inv D)).mul_left⟩

def conv (B C : Profile D) : Profile D := of fun σ => ∫ τ, B (σ * τ⁻¹) * C τ ∂haar D

def ind (V : Set D) : Profile D := of (V.indicator 1)

def comap (π : ScaledHom D' D) : Profile D' :=
  ⟨fun σ => P (π σ), by fun_prop, by simp, .intro (π.isCompact_preimage P.compact) fun _ => image_eq_zero_of_notMem_tsupport⟩

@[simp] theorem shift_apply : P.shift τ σ = P (σ * τ⁻¹) := rfl
@[simp] theorem sharp_apply : P.sharp τ σ = expo τ * P (τ * σ) := rfl
@[simp] theorem adj_apply : P.adj σ = (expo σ)⁻¹ * P σ⁻¹ := by simp [adj]
@[simp] theorem comap_apply (π : ScaledHom D' D) (σ : D') : P.comap π σ = P (π σ) := rfl
@[simp] theorem adj_adj : P.adj.adj = P := by ext; simp
@[simp] theorem adj_add : (P + Q).adj = P.adj + Q.adj := by ext; simp [mul_add]
@[simp] theorem adj_smul : (c • P).adj = c • P.adj := by ext; simp [mul_left_comm]
@[simp] theorem adj_zero : (0 : Profile D).adj = 0 := by ext; simp
@[simp] theorem mass_nonneg : 0 ≤ P.mass := integral_nonneg P.nonneg
@[simp] theorem mass_zero : (0 : Profile D).mass = 0 := by simp [mass]

def Inside (P Q : Profile D) : Prop := ∀ σ ∈ tsupport P, P σ < Q σ

def Fits (B C P : Profile D) : Prop := ∀ σ τ, 0 < B σ → 0 < C τ → B σ + C τ / expo σ ≤ P (σ * τ)

def FitsInside (B C P : Profile D) : Prop := ∀ σ ∈ tsupport B, ∀ τ ∈ tsupport C, B σ + C τ / expo σ < P (σ * τ)

def thin (σ : D) : Filter (Profile D) :=
  (𝓝 σ).smallSets.comap (fun P : Profile D => tsupport P) ⊓ (𝓝 (0 : ℝ)).smallSets.comap (fun P : Profile D => range P) ⊓ 𝓟 {P | P ≠ 0}

end Profile

@[inherit_doc] scoped infix:50 " ⋐ " => Profile.Inside

end QuaternionForms
