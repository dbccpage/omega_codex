import Mathlib

noncomputable section

open MeasureTheory

namespace FontaineMazurTheory

structure DepthSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℝ carrier]
  [lattice : Lattice carrier]
  [isOrderedAddMonoid : IsOrderedAddMonoid carrier]
  [isOrderedModule : IsOrderedModule ℝ carrier]
  [completeSpace : CompleteSpace carrier]
  [nontrivial : Nontrivial carrier]
  size' : carrier →ₗ[ℝ] ℝ
  norm_eq' : ∀ δ, ‖δ‖ = size' |δ|

instance : CoeSort DepthSpace Type := ⟨DepthSpace.carrier⟩

attribute [instance] DepthSpace.normedAddCommGroup DepthSpace.normedSpace DepthSpace.lattice
  DepthSpace.isOrderedAddMonoid DepthSpace.isOrderedModule DepthSpace.completeSpace
  DepthSpace.nontrivial

variable {Λ Λ' : DepthSpace} {δ δ' : Λ}

def size (δ : Λ) : ℝ := Λ.size' δ

@[simp] theorem size_zero : size (0 : Λ) = 0 := map_zero Λ.size'

@[simp] theorem size_add (δ δ' : Λ) : size (δ + δ') = size δ + size δ' := map_add Λ.size' δ δ'

@[simp] theorem size_neg (δ : Λ) : size (-δ) = -size δ := map_neg Λ.size' δ

@[simp] theorem size_sub (δ δ' : Λ) : size (δ - δ') = size δ - size δ' := map_sub Λ.size' δ δ'

@[simp] theorem size_smul (a : ℝ) (δ : Λ) : size (a • δ) = a * size δ := map_smul Λ.size' a δ

@[simp] theorem size_sum {ι : Type*} (s : Finset ι) (δ : ι → Λ) :
    size (∑ i ∈ s, δ i) = ∑ i ∈ s, size (δ i) := map_sum Λ.size' δ s

theorem norm_eq_size_abs (δ : Λ) : ‖δ‖ = size |δ| := Λ.norm_eq' δ

theorem norm_eq_size (h : 0 ≤ δ) : ‖δ‖ = size δ := by rw [norm_eq_size_abs, abs_of_nonneg h]

theorem size_nonneg (h : 0 ≤ δ) : 0 ≤ size δ := norm_eq_size h ▸ norm_nonneg δ

theorem size_pos (h : 0 < δ) : 0 < size δ := norm_eq_size h.le ▸ norm_pos_iff.2 h.ne'

@[gcongr] theorem size_mono (h : δ ≤ δ') : size δ ≤ size δ' := by
  simpa using size_nonneg (sub_nonneg.2 h)

theorem size_sup_add_size_inf (δ δ' : Λ) : size (δ ⊔ δ') + size (δ ⊓ δ') = size δ + size δ' := by
  rw [← size_add, add_comm, inf_add_sup, size_add]

theorem abs_size_le (δ : Λ) : |size δ| ≤ ‖δ‖ := by
  rw [norm_eq_size_abs, abs_le']
  exact ⟨size_mono (le_abs_self δ), size_neg δ ▸ size_mono (neg_le_abs δ)⟩

@[fun_prop] theorem continuous_size : Continuous (size : Λ → ℝ) :=
  AddMonoidHomClass.continuous_of_bound Λ.size' 1 fun δ => (abs_size_le δ).trans (one_mul _).ge

instance : HasSolidNorm Λ :=
  ⟨fun δ δ' h => by simpa only [norm_eq_size_abs] using size_mono h⟩

variable (Λ) in
theorem exists_size_eq {a : ℝ} (h : 0 ≤ a) : ∃ δ : Λ, 0 ≤ δ ∧ size δ = a := by
  obtain ⟨δ, ne⟩ := exists_ne (0 : Λ)
  refine ⟨(a / ‖δ‖) • |δ|, smul_nonneg (by positivity) (abs_nonneg δ), ?_⟩
  rw [size_smul, ← norm_eq_size_abs, div_mul_cancel₀ _ (norm_ne_zero_iff.2 ne)]

variable (Λ Λ') in
structure DepthHom extends Λ →ₗ[ℝ] Λ' where
  map_inf' : ∀ δ δ', toFun (δ ⊓ δ') = toFun δ ⊓ toFun δ'
  size_map' : ∀ δ, size (toFun δ) = size δ

instance : FunLike (DepthHom Λ Λ') Λ Λ' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (DepthHom Λ Λ') ℝ Λ Λ' where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

instance : LatticeHomClass (DepthHom Λ Λ') Λ Λ' where
  map_inf f := f.map_inf'
  map_sup f a b := by
    have h : f (-a ⊓ -b) = f (-a) ⊓ f (-b) := f.map_inf' _ _
    rwa [← neg_sup, map_neg, map_neg, map_neg, ← neg_sup, neg_inj] at h

@[simp] theorem DepthHom.size_map (f : DepthHom Λ Λ') (δ : Λ) : size (f δ) = size δ := f.size_map' δ

theorem DepthHom.nonneg (f : DepthHom Λ Λ') (h : 0 ≤ δ) : 0 ≤ f δ := by
  simpa using OrderHomClass.mono f h

variable (Λ) in
def DepthHom.id : DepthHom Λ Λ := ⟨.id, fun _ _ => rfl, fun _ => rfl⟩

def DepthHom.comp {Λ'' : DepthSpace} (g : DepthHom Λ' Λ'') (f : DepthHom Λ Λ') : DepthHom Λ Λ'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_inf' δ δ' := show g (f _) = g (f _) ⊓ g (f _) by rw [map_inf, map_inf]
  size_map' δ := (g.size_map _).trans (f.size_map δ)

@[simp] theorem DepthHom.id_apply (δ : Λ) : DepthHom.id Λ δ = δ := rfl

@[simp] theorem DepthHom.comp_apply {Λ'' : DepthSpace} (g : DepthHom Λ' Λ'') (f : DepthHom Λ Λ')
    (δ : Λ) : g.comp f δ = g (f δ) := rfl

variable (Λ) in
structure Chart {X : Type} [MeasurableSpace X] (μ : Measure X) where
  toFun : (X → ℝ) → Λ
  map_add : ∀ {f g}, Integrable f μ → Integrable g μ → toFun (f + g) = toFun f + toFun g
  map_smul : ∀ (a : ℝ) {f}, Integrable f μ → toFun (a • f) = a • toFun f
  map_inf : ∀ {f g}, Integrable f μ → Integrable g μ → toFun (f ⊓ g) = toFun f ⊓ toFun g
  size_eq : ∀ {f}, Integrable f μ → size (toFun f) = ∫ x, f x ∂μ

instance {X : Type} [MeasurableSpace X] {μ : Measure X} :
    CoeFun (Chart Λ μ) fun _ => (X → ℝ) → Λ := ⟨Chart.toFun⟩

variable (Λ) in
structure PrimeDepths where
  toFun : ℕ → Λ
  nonneg : ∀ p, 0 ≤ toFun p
  size_eq : ∀ {p}, p.Prime → size (toFun p) = Real.log p
  eq_zero : ∀ {p}, ¬p.Prime → toFun p = 0
  disjoint : ∀ {p q}, p ≠ q → toFun p ⊓ toFun q = 0

instance : CoeFun (PrimeDepths Λ) fun _ => ℕ → Λ := ⟨PrimeDepths.toFun⟩

structure PlaceDepths (P : PrimeDepths Λ) {K : Type} [Fintype K] (bad : Finset ℕ)
    (law : ℕ → K → ℝ) where
  toFun : ℕ → K → Λ
  nonneg : ∀ p g, 0 ≤ toFun p g
  size_eq : ∀ {p}, p.Prime → p ∉ bad → ∀ g, size (toFun p g) = Real.log p * law p g
  sum_eq : ∀ {p}, p ∉ bad → ∑ g, toFun p g = P p
  eq_zero : ∀ {p}, p ∈ bad → ∀ g, toFun p g = 0
  disjoint : ∀ p {g g'}, g ≠ g' → toFun p g ⊓ toFun p g' = 0

variable {P : PrimeDepths Λ} {K : Type} [Fintype K] {bad : Finset ℕ} {law : ℕ → K → ℝ}

instance : CoeFun (PlaceDepths P bad law) fun _ => ℕ → K → Λ := ⟨PlaceDepths.toFun⟩

attribute [coe] Chart.toFun PrimeDepths.toFun PlaceDepths.toFun

@[simps] def Chart.map {X : Type} [MeasurableSpace X] {μ : Measure X} (c : Chart Λ μ)
    (φ : DepthHom Λ Λ') : Chart Λ' μ where
  toFun f := φ (c f)
  map_add hf hg := by rw [c.map_add hf hg, _root_.map_add]
  map_smul a _ hf := by rw [c.map_smul a hf, _root_.map_smul]
  map_inf hf hg := by rw [c.map_inf hf hg, InfHomClass.map_inf]
  size_eq hf := by rw [φ.size_map, c.size_eq hf]

@[simps] def PrimeDepths.map (P : PrimeDepths Λ) (φ : DepthHom Λ Λ') : PrimeDepths Λ' where
  toFun p := φ (P p)
  nonneg p := φ.nonneg (P.nonneg p)
  size_eq h := by rw [φ.size_map, P.size_eq h]
  eq_zero h := by rw [P.eq_zero h, map_zero]
  disjoint h := by rw [← map_inf, P.disjoint h, map_zero]

@[simps] def PlaceDepths.map (V : PlaceDepths P bad law) (φ : DepthHom Λ Λ') :
    PlaceDepths (P.map φ) bad law where
  toFun p g := φ (V p g)
  nonneg p g := φ.nonneg (V.nonneg p g)
  size_eq h h' g := by rw [φ.size_map, V.size_eq h h']
  sum_eq h := by rw [← map_sum, V.sum_eq h]; rfl
  eq_zero h g := by rw [V.eq_zero h, map_zero]
  disjoint p _ _ h := by rw [← map_inf, V.disjoint p h, map_zero]

end FontaineMazurTheory
