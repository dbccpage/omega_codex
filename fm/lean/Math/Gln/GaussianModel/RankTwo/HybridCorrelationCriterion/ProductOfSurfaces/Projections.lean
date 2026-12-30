import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.SeveralSurfaces

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {ι : Type} [Finite ι]

namespace MultiSurfaceFunctions
variable (n : ℕ) (k : Lin) {k' k'' : Lin} [Tensor k] [Tensor k'] [Tensor k'']

theorem tendsto_init : Tendsto (fun t : Fin (n + 1) → ℕ => Fin.init t) (Fun.tuples (n + 1)) (Fun.tuples n) := fun s h =>
  Fun.eventually_tuples (p := fun z => Fin.init z ∈ s) |>.2 (by simpa)

theorem tendsto_snoc : Tendsto (fun p => Fin.snoc (α := fun _ => ℕ) p.1 p.2) (uiter (Fun.tuples n) fun _ => hyperfilter ℕ).toFilter (Fun.tuples (n + 1)) := fun s h =>
  eventually_uiter.2 (Fun.eventually_tuples (p := (· ∈ s)) |>.1 h)

def init : SitedFieldEmbedding (MultiSurfaceFunctions n k) (MultiSurfaceFunctions (n + 1) k) := FieldUltraproduct.reindex (fun _ => k) (tendsto_init n)

def front : SitedFieldEmbedding (MultiSurfaceFunctions (n + 1) k) (MultiSurfaceFunctions n (Fun k)) := (FieldUltraproduct.iterate _ _ fun _ _ => k).comp (FieldUltraproduct.reindex (fun _ => k) (tendsto_snoc n))

variable {n k}

@[simp] theorem init_ultralimit (y : (Fin n → ℕ) → k.Sub ι) : init n k (ulim _ y) = ulim _ fun t => y (Fin.init (α := fun _ => ℕ) t) := FieldUltraproduct.reindex_ultralimit ..

@[simp] theorem curryLast_ultralimit (y : (Fin (n + 1) → ℕ) → k.Sub ι) : front n k (ulim _ y) = ulim _ fun t => ulim _ fun m => y (Fin.snoc t m) := by simp [front]

@[simp] theorem init_const (X : k.Sub ι) : init n k (const n k X) = const _ k X := by simp only [← ulim_const_eq_ultrapowerDiagonal, init_ultralimit]

@[simp] theorem init_value (j : Fin n) (Y : (Fun k).Sub ι) : init n k (Fun.value k j Y) = Fun.value k j.castSucc Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp [Fin.init]

@[simp] theorem curryLast_const (X : k.Sub ι) : front n k (const _ k X) = const n _ (Fun.const k X) := by simp only [← ulim_const_eq_ultrapowerDiagonal, curryLast_ultralimit]

@[simp] theorem curryLast_init (Y : (MultiSurfaceFunctions n k).Sub ι) : front n k (init n k Y) = map n (Fun.const k) Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

@[simp] theorem curryLast_value_last (Y : (Fun k).Sub ι) : front n k (Fun.value k (.last n) Y) = const n _ Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

@[simp] theorem map_const (σ : SitedFieldEmbedding k k') (X : k.Sub ι) : map n σ (const n k X) = const n k' (σ X) := SitedFieldEmbedding.uprod_udiag _ X |>.trans (ulim_const_eq_ultrapowerDiagonal _)

@[simp] theorem map_value (σ : SitedFieldEmbedding k k') (j : Fin n) (Y : (Fun k).Sub ι) : map n σ (Fun.value k j Y) = Fun.value k' j (Fun.map σ Y) := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

@[simp] theorem curryLast_value_castSucc (j : Fin n) (Y : (Fun k).Sub ι) : front n k (Fun.value k j.castSucc Y) = Fun.value _ j (Fun.map (Fun.const k) Y) := by
  rw [← init_value, curryLast_init, map_value]

theorem map_init (σ : SitedFieldEmbedding k k') (Y : (MultiSurfaceFunctions n k).Sub ι) : map _ σ (init n k Y) = init n k' (map n σ Y) := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

theorem map_curryLast (σ : SitedFieldEmbedding k k') (Y : (MultiSurfaceFunctions (n + 1) k).Sub ι) : map n (Fun.map σ) (front n k Y) = front n k' (map _ σ Y) := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

theorem map_map (σ : SitedFieldEmbedding k k') (τ : SitedFieldEmbedding k' k'') (Y : (MultiSurfaceFunctions n k).Sub ι) : map n τ (map n σ Y) = map n (τ.comp σ) Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

@[simp] theorem map_id (Y : (MultiSurfaceFunctions n k).Sub ι) : map n (.id k) Y = Y := by obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

end MultiSurfaceFunctions

namespace Multi
variable {A B : Multi} {n : ℕ}

theorem field_const (X : A.k.Sub ι) : A.field n (MultiSurfaceFunctions.const n A.k X) := SubField.sup_left (SitedFieldEmbedding.range_self _ X)

theorem field_value {j : Fin n} {Y : (Fun A.k).Sub ι} (y : (A.S j).V.field Y) : A.field n (Fun.value A.k j Y) :=
  SubField.sup_right (le_iSup (fun j : Fin n => (A.S j).V.field.image (Fun.value A.k j)) j ⟨Y, y, rfl⟩)

theorem field_le {F : SubField (MultiSurfaceFunctions n A.k)} (c : ∀ ⦃ι : Type⦄ [Finite ι] (X : A.k.Sub ι), F (MultiSurfaceFunctions.const n A.k X))
    (v : ∀ (j : Fin n) ⦃ι : Type⦄ [Finite ι] ⦃Y : (Fun A.k).Sub ι⦄, (A.S j).V.field Y → F (Fun.value A.k j Y)) : A.field n ≤ F :=
  sup_le ((SitedFieldEmbedding.range_le _).2 c) (iSup_le fun j => by rintro _ _ _ ⟨Y, y, rfl⟩; exact v j y)

structure IsSlice (f : A.Hom B) (j : Fin n) (σ : PartialFieldEmb (A.field n) (Fun B.k)) : Prop where
  const {ι : Type} [Finite ι] (X : A.k.Sub ι) : σ (MultiSurfaceFunctions.const n A.k X) = Fun.const B.k (f.emb X)
  same {ι : Type} [Finite ι] {Y : (Fun A.k).Sub ι} : (A.S j).V.field Y → σ (Fun.value A.k j Y) = Fun.map f.emb Y
  other {ι : Type} [Finite ι] {Y : (Fun A.k).Sub ι} {i : Fin n} : i ≠ j → (A.S i).V.field Y → (Fun.const B.k).range (σ (Fun.value A.k i Y))

end Multi

def subsheaf {Ω : Lin} [Tensor Ω] {κ : Type} [Fintype κ] (V : Variety Ω κ) : Class Ω where
  Mem Y := V.field Y ∧ ∀ i, Bdl ((V.height i).emb Y)
  top := ⟨V.field.top, fun i => by simp⟩
  inf x y := ⟨V.field.inf x.1 y.1, fun i => by rw [PHom.map_inf _ x.1 y.1]; exact Class.inf _ (x.2 i) (y.2 i)⟩
  map x := ⟨V.field.map x.1, fun i => by rw [PHom.map_map _ _ x.1]; exact Class.map _ (x.2 i)⟩
  comap x := ⟨V.field.comap x.1, fun i => by rw [PHom.map_comap _ _ x.1]; exact Class.comap _ (x.2 i)⟩

end RankTwoForms.Hybrid
