import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Complex.Module
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Module Submodule
variable {R H X Y : Type} [Ring R] [AddCommGroup H] [Module R H] [Module ℂ H] {E F : Submodule ℂ (X → ℂ)} {Φ : X → H} {α : Sort*}

variable (R H) in
def tensor (E : Submodule ℂ (X → ℂ)) : Submodule R (X → H) := span R {Φ | ∃ g ∈ E, ∃ v : H, Φ = fun x => g x • v}

theorem smul_mem_tensor {g} (m : g ∈ E) (v : H) : (fun x => g x • v) ∈ tensor R H E := subset_span ⟨g, m, v, rfl⟩

theorem tensor_le {A} : tensor R H E ≤ A ↔ ∀ g ∈ E, ∀ v : H, (fun x => g x • v) ∈ A :=
  ⟨fun h _ m v => h (smul_mem_tensor m v), fun h => span_le.2 fun _ ⟨g, m, v, e⟩ => e ▸ h g m v⟩

@[gcongr] theorem tensor_mono (h : E ≤ F) : tensor R H E ≤ tensor R H F := tensor_le.2 fun _ m => smul_mem_tensor (h m)

@[simp] theorem tensor_bot : tensor R H (⊥ : Submodule ℂ (X → ℂ)) = ⊥ := eq_bot_iff.2 (tensor_le.2 (by simp [funext_iff]; simp +contextual))

theorem tensor_span_le {s : Set (X → ℂ)} {A} : tensor R H (span ℂ s) ≤ A ↔ ∀ g ∈ s, ∀ v : H, (fun x => g x • v) ∈ A := by
  refine tensor_le.trans ⟨fun h g m => h g (subset_span m), fun h g m => ?_⟩
  induction m using span_induction with
  | mem g m => exact h g m
  | zero => simp [← Pi.zero_def]
  | add f g _ _ a b => exact fun v => by simpa [add_smul, Pi.add_def] using add_mem (a v) (b v)
  | smul r g _ a => exact fun v => by simpa [smul_smul, mul_comm] using a (r • v)

theorem tensor_iSup (E : α → Submodule ℂ (X → ℂ)) : tensor R H (⨆ a, E a) = ⨆ a, tensor R H (E a) := by
  refine le_antisymm ?_ (iSup_le fun a => tensor_mono (le_iSup E a))
  rw [iSup_eq_span E, tensor_span_le]
  exact fun g m v => (Set.mem_iUnion.1 m).elim fun a m => mem_iSup_of_mem a (smul_mem_tensor m v)

theorem tensor_sup (E F : Submodule ℂ (X → ℂ)) : tensor R H (E ⊔ F) = tensor R H E ⊔ tensor R H F := by
  rw [sup_eq_iSup, tensor_iSup, iSup_bool_eq]; rfl

theorem map_tensor {L : (X → H) →ₗ[R] Y → H} (l : (X → ℂ) →ₗ[ℂ] Y → ℂ) (h : ∀ g ∈ E, ∀ v, L (fun x => g x • v) = fun y => l g y • v) :
    (tensor R H E).map L = tensor R H (E.map l) :=
  le_antisymm (map_le_iff_le_comap.2 (tensor_le.2 fun g m v => by rw [mem_comap, h g m]; exact smul_mem_tensor (mem_map_of_mem m) v))
    (tensor_le.2 (by rintro _ ⟨g, m, rfl⟩ v; exact ⟨_, smul_mem_tensor m v, h g m v⟩))

theorem map_funLeft_tensor (y : Y → X) : (tensor R H E).map (.funLeft R H y) = tensor R H (E.map (.funLeft ℂ ℂ y)) := map_tensor _ fun _ _ _ => rfl

theorem eq_of_duals {v w : H} (h : ∀ l : Dual ℂ H, l v = l w) : v = w := eval_apply_injective ℂ (LinearMap.ext h)

theorem exists_sum_of_duals {n} (b : Basis (Fin n) ℂ E) (h : ∀ l : Dual ℂ H, l ∘ Φ ∈ E) : ∃ v : Fin n → H, Φ = ∑ i, fun x => (b i).1 x • v i := by
  have t := span_flip_eq_top_iff_linearIndependent.2 (b.linearIndependent.map' E.subtype E.ker_subtype)
  choose c e using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (t.ge (mem_top (x := Pi.single i 1)))
  have k (i) : (∑ x ∈ (c i).support, c i x • LinearMap.proj x) ∘ₗ E.subtype = b.coord i := b.ext fun j => by
    simpa [Finsupp.sum, flip, Pi.single_apply, Finsupp.single_apply] using congrFun (e i) j
  refine ⟨fun i => ∑ x ∈ (c i).support, c i x • Φ x, funext fun x => eq_of_duals fun l => ?_⟩
  have := congrArg (fun g : E => g.1 x) (b.sum_repr ⟨_, h l⟩).symm
  simp only [← b.coord_apply, ← k] at this
  simpa [mul_comm] using this

variable [Algebra ℂ R] [IsScalarTower ℂ R H]

theorem dual_mem_of_tensor (m : Φ ∈ tensor R H E) (l : Dual ℂ H) : l ∘ Φ ∈ E := by
  induction m using span_induction generalizing l with
  | mem _ m => obtain ⟨g, m, v, rfl⟩ := m; convert E.smul_mem (l v) m using 1; ext; simp [mul_comm]
  | zero => convert E.zero_mem; ext; simp
  | add f g _ _ a b => convert add_mem (a l) (b l); ext; simp
  | smul r g _ a => exact a (l ∘ₗ DistribSMul.toLinearMap ℂ H r)

theorem mem_tensor [FiniteDimensional ℂ E] : Φ ∈ tensor R H E ↔ ∀ l : Dual ℂ H, l ∘ Φ ∈ E := ⟨dual_mem_of_tensor, fun h => by
  obtain ⟨v, rfl⟩ := exists_sum_of_duals (finBasis ℂ E) h
  exact sum_mem fun i _ => smul_mem_tensor (Subtype.prop _) _⟩

@[simp] theorem tensor_top [Finite X] : tensor R H (⊤ : Submodule ℂ (X → ℂ)) = ⊤ := by ext; simp [mem_tensor]

theorem tensor_inf (E F : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E] : tensor R H (E ⊓ F) = tensor R H E ⊓ tensor R H F :=
  le_antisymm (le_inf (tensor_mono inf_le_left) (tensor_mono inf_le_right)) fun _ m =>
    mem_tensor.2 fun l => ⟨dual_mem_of_tensor m.1 l, dual_mem_of_tensor m.2 l⟩

theorem tensor_iInf [Finite X] (E : α → Submodule ℂ (X → ℂ)) : tensor R H (⨅ a, E a) = ⨅ a, tensor R H (E a) := by
  ext; simp only [mem_tensor, mem_iInf]; exact forall_comm

theorem comap_funLeft_tensor [Finite X] (F : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ F] (y : Y → X) :
    (tensor R H F).comap (.funLeft R H y) = tensor R H (F.comap (.funLeft ℂ ℂ y)) := by ext; simp only [mem_comap, mem_tensor]; rfl

variable [HasDim R]

theorem dim_tensor (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E] : dim (tensor R H E) = finrank ℂ E * dim (⊤ : Submodule R H) := by
  let b := finBasis ℂ E
  let L : (Fin (finrank ℂ E) → H) →ₗ[R] X → H := .pi fun x => ∑ i, (b i).1 x • .proj i
  have e (v) : L v = ∑ i, fun x => (b i).1 x • v i := by ext; simp [L]
  have : tensor R H E = Submodule.map L ⊤ := le_antisymm
    (fun Φ m => (exists_sum_of_duals b (dual_mem_of_tensor m)).imp fun v k => ⟨trivial, (e v).trans k.symm⟩)
    (by rintro _ ⟨v, -, rfl⟩; rw [e]; exact sum_mem fun i _ => smul_mem_tensor (Subtype.prop _) _)
  rw [this, dim_map_eq, ← pi_top .univ, dim_pi]
  · simp
  refine fun v _ z => funext fun i => eq_of_duals fun l => ?_
  simpa using Fintype.linearIndependent_iff.1 (b.linearIndependent.map' E.subtype E.ker_subtype) (l ∘ v)
    (funext fun x => by simpa [e, mul_comm] using congrArg l (congrFun z x)) i

theorem realDim_tensor (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E] : realDim (tensor R H E) = finrank ℂ E * realDim (⊤ : Submodule R H) := by
  simp [realDim, dim_tensor]

instance [FiniteDimensional ℂ E] [FinMod R H] : FinDim (tensor R H E) := ⟨by rw [dim_tensor]; exact ENNReal.mul_ne_top (by simp) (by simp)⟩
