import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Function
open Bundles (IsUnitFn)
open scoped NNReal

variable [Datum]

namespace Line

variable {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasurableSpace H] [MulAction Γ H] {μ ν κ μ' ν' : Line P Γ H}

structure Below (μ ν : Line P Γ H) : Prop where
  factor : μ.factor = ν.factor
  le : ∃ C, ∀ g z, μ.ω g z ≤ C * ν.ω g z

theorem Below.of_le (e : μ.factor = ν.factor) (l : ∀ g z, μ.ω g z ≤ ν.ω g z) : μ.Below ν := ⟨e, 1, by simpa⟩

@[refl] theorem Below.rfl : μ.Below μ := .of_le (Eq.refl _) fun _ _ => le_rfl

theorem Below.trans : μ.Below ν → ν.Below κ → μ.Below κ :=
  fun ⟨a, C, h⟩ ⟨b, D, k⟩ => ⟨a.trans b, C * D, fun g z => by grw [h, k, mul_assoc]⟩

theorem Below.add : μ.Below ν → μ'.Below ν' → (μ + μ').Below (ν + ν') :=
  fun ⟨a, C, h⟩ ⟨b, D, k⟩ => ⟨by ext; simp [a, b], C * D, fun g z => by grw [add_ω, h, k, mul_mul_mul_comm]; rfl⟩

def Like : AddCon (Line P Γ H) where
  r μ ν := μ.Below ν ∧ ν.Below μ
  iseqv := ⟨fun _ => ⟨.rfl, .rfl⟩, And.symm, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
  add' h k := ⟨h.1.add k.1, h.2.add k.2⟩

theorem like_const (n) : Like (const P Γ H n) 0 :=
  ⟨⟨rfl, _, fun _ _ => (mul_one _).ge⟩, rfl, ((ℓ : ℝ≥0) ^ n)⁻¹, fun _ _ => (inv_mul_cancel₀ (zpow_pos ell_pos n).ne').ge⟩

theorem Below.like_sup (h : ν.Below μ) : Like (μ.sup ν h.factor.symm) μ :=
  ⟨⟨Eq.refl _, h.le.elim fun C l => ⟨1 ⊔ C, fun g z => by grw [sup_ω, l, max_mul, one_mul]⟩⟩, .of_le (Eq.refl _) fun _ _ => le_sup_left⟩

end Line

variable (ι : Type) [Fintype ι]

structure Edge where
  (a b : ι)
  ne : a ≠ b
  U : Set Gt
  measurable : MeasurableSet U
  bounded : IsCompact (closure U)
  sparse : Sparse graphSpread U

abbrev PiLine := Line (ι → Hs) (ι → Γ) (ι → G)

variable {ι}

namespace Line

@[simps] protected def canon (a : ι) : PiLine ι where
  factor γ z := ((z a).factor (unitMat (γ a))⁻¹)⁻¹ ^ 3
  ω _ z := canon (z a)
  unit γ := .pow (.inv ⟨by is_fn, by is_fn, by simp⟩) 3
  factor_mul _ _ _ := by rw [Pi.mul_apply, factor_mul_inv, mul_inv, mul_pow]; rfl
  keeps γ _ z := by rw [nnnorm_pow]; exact canon_inv_smul ..
  step _ := .const _
  nef _ := (nef_canon ⊥).semiample.comp (isFn_apply a)

def twist (e : Edge ι) : PiLine ι := graphCostWidth • (.canon e.a + .canon e.b)

@[simps] def graph (e : Edge ι) : PiLine ι where
  __ := twist e
  ω g z := (twist e).ω g z * graphGap e.a e.b e.U g z
  keeps γ g z := by rw [← mul_assoc, keeps, graphGap_smul]
  step R := by
    refine ((twist e).step R).map₂ (f' := fun g (z : region _ R) => graphGap e.a e.b e.U g z) (fun C c => ?_) (· * ·)
    obtain ⟨F, h⟩ := finite_graphs e.a e.b e.bounded c R
    refine (IsStep.pi (fun δ : F => isStep_mem (measurable_shift e.a e.b δ e.measurable)) C c).imp fun S ⟨m, k⟩ => ⟨m, fun g p g' q s => ?_⟩
    classical
    refine funext fun z => finprod_congr fun δ => ?_
    have a := fun u => h g p z z.2 δ (subset_closure u); have b := fun u => h g' q z z.2 δ (subset_closure u)
    have := fun u => congrFun (k g p g' q s) ⟨δ, u⟩
    simp only [mem_preimage, finprod_eq_if] at *; grind
  nef g := by
    have := (nef_graphs.choose_spec.choose_spec ⊥ (unitMat '' (shift (g e.a) (g e.b) ⁻¹' e.U))
      (Set.Pairwise.image ((e.sparse.shift _ _).imp fun _ _ h z => le_sup_left.trans (h z)))).comp (φ := fun z : ι → Hs => (z e.a, z e.b)) (by is_fn)
    simp only [finprod_mem_image (show Injective unitMat from Units.map_injective matL.injective).injOn] at this
    simp only [twist, nsmul_ω]; exact this.semiample

def basic : ι ⊕ Edge ι → PiLine ι := Sum.elim .canon graph

end Line

variable (ι) in
def admissible : AddSubmonoid (PiLine ι) where
  carrier := {μ | ∃ ν ∈ AddSubmonoid.closure (range Line.basic), ν.Below μ}
  zero_mem' := ⟨0, zero_mem _, .rfl⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, add_mem a b, h.add k⟩

variable {μ ν : PiLine ι}

theorem admissible_of_below (h : ν.Below μ) : ν ∈ admissible ι → μ ∈ admissible ι := Exists.imp fun _ => And.imp_right (·.trans h)

theorem admissible_of_like (h : Line.Like μ ν) : ν ∈ admissible ι → μ ∈ admissible ι := admissible_of_below h.2

theorem sup_mem_admissible (e) : μ ∈ admissible ι → μ.sup ν e ∈ admissible ι := admissible_of_below (.of_le rfl fun _ _ => le_sup_left)

theorem basic_mem (c) : Line.basic c ∈ admissible ι := ⟨_, AddSubmonoid.subset_closure ⟨c, rfl⟩, .rfl⟩

@[simp] theorem canon_mem (a) : Line.canon a ∈ admissible ι := basic_mem (.inl a)
@[simp] theorem graph_mem (e) : Line.graph e ∈ admissible ι := basic_mem (.inr e)
@[simp] theorem twist_mem (e) : Line.twist e ∈ admissible ι := nsmul_mem (add_mem (canon_mem _) (canon_mem _)) _
@[simp] theorem const_mem (n) : Line.const _ _ _ n ∈ admissible ι := admissible_of_like (Line.like_const n) (zero_mem _)

end SteinbergRankThree.Picard
