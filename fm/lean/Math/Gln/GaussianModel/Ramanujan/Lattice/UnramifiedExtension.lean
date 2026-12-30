import Gln.GaussianModel.Ramanujan.Primitive.ResidueLattices
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.LatticePairOrbits

noncomputable section

namespace RamanujanBound.Lat

open Matrix

variable (O K O' K' : Type) [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [CommRing O'] [Field K'] [Algebra O' K'] [IsDomain O'] [IsDiscreteValuationRing O'] [IsFractionRing O' K'] {n : ℕ}

structure Unram where
  int : O →+* O'
  frac : K →+* K'
  comm (a : O) : frac (algebraMap O K a) = algebraMap O' K' (int a)
  irreducible : Irreducible (int (unif O))

variable {O K O' K'} (f : Unram O K O' K') {A B : Lat O K n} {x : Fin n → K}

def map (A : Lat O K n) : Lat O' K' n := GeneralLinearGroup.map f.frac A.rep • std O' K' n

theorem map_smul_std (g : GL (Fin n) K) : (g • std O K n).map f = GeneralLinearGroup.map f.frac g • std O' K' n := by
  obtain ⟨h, e⟩ := smul_std_eq.1 (show (g⁻¹ * (g • std O K n).rep) • std O K n = _ by rw [mul_smul, rep_smul, inv_smul_smul])
  rw [map, ← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul, ← e]
  exact smul_std_eq.2 ⟨.map f.int h, by ext; simp [f.comm]⟩

theorem map_smul (g : GL (Fin n) K) (A : Lat O K n) : (g • A).map f = GeneralLinearGroup.map f.frac g • A.map f := by
  rw [← A.rep_smul, ← mul_smul, map_smul_std, map_smul_std, map_mul, mul_smul]

@[simp] theorem map_std : (std O K n).map f = std O' K' n := by simpa using map_smul_std f (1 : GL (Fin n) K)

@[simp] theorem map_diag (μ : Fin n → ℤ) : (diag O K μ).map f = diag O' K' μ := by
  obtain ⟨u, e⟩ := IsDiscreteValuationRing.associated_of_irreducible O' (irreducible_unif O') f.irreducible
  rw [diag, map_smul_std, ← torus_unit_smul (μ := μ) fun i => u ^ μ i, diag, ← mul_smul, ← map_mul]
  congr 1; ext i j
  simp only [GeneralLinearGroup.map_apply, torus_val, diagonal_apply, apply_ite f.frac, map_zero, map_zpow]
  simp [unifUnit, f.comm, ← e, mul_zpow, mul_comm]

@[simp] theorem map_le_map : A.map f ≤ B.map f ↔ A ≤ B := by
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted A B
  rw [← diag_zero]; simp only [map_smul, map_diag, smul_le_smul, diag_le_diag]

@[simp] theorem map_inj : A.map f = B.map f ↔ A = B := by simp [le_antisymm_iff]

@[simp] theorem map_scale (a : ℤ) : (A.scale a).map f = (A.map f).scale a := by
  obtain ⟨g, μ, -, rfl⟩ := exists_adapted A A
  simp only [← smul_scale, scale_diag, map_smul, map_diag]

@[simp] theorem level_map : (A.map f).level = A.level := by
  obtain ⟨g, μ, e, rfl⟩ := exists_adapted (std O K n) A
  rw [map_smul, level_smul, level_smul g, ← map_smul_std, e]; simp

theorem diag_inf_diag (μ ν : Fin n → ℤ) : diag O K μ ⊓ diag O K ν = diag O K (μ ⊔ ν) := by
  refine le_antisymm (fun x ⟨h, h'⟩ => mem_diag.2 fun i => ?_) (by simp)
  rcases max_choice (μ i) (ν i) with e | e <;> rw [Pi.sup_apply, e]
  exacts [mem_diag.1 h i, mem_diag.1 h' i]

@[simp] theorem map_inf : (A ⊓ B).map f = A.map f ⊓ B.map f := by
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted A B
  rw [← diag_zero]; simp only [← smul_inf, diag_inf_diag, map_smul, map_diag]

@[simp] theorem map_sup : (A ⊔ B).map f = A.map f ⊔ B.map f := by
  refine (eq_of_level_le (by simp) ?_).symm
  have h := level_sup_add_inf (A.map f) (B.map f)
  have := level_sup_add_inf A B
  simp only [← map_inf, level_map] at h ⊢; omega

theorem Unram.mem_range {t : K} : f.frac t ∈ (algebraMap O' K').range ↔ t ∈ (algebraMap O K).range := by
  obtain rfl | h := eq_or_ne t 0
  · simp only [map_zero, zero_mem]
  simpa [map_smul_std, smul_std_le, torus_val] using map_le_map f (A := torus (fun _ : Fin 1 => .mk0 t h) • std O K 1) (B := std O K 1)

theorem Unram.comp_smul (g : GL (Fin n) K) : f.frac ∘ (g • x) = GeneralLinearGroup.map f.frac g • (f.frac ∘ x) :=
  funext fun i => RingHom.map_mulVec ..

@[simp] theorem comp_mem_map : f.frac ∘ x ∈ (A.map f).sub ↔ x ∈ A.sub := by
  rw [← A.rep_smul, map_smul_std, mem_smul, mem_smul, ← map_inv, ← f.comp_smul, mem_std, mem_std]
  exact forall_congr' fun _ => f.mem_range

theorem sub_map_of_span {s : Set (Fin n → K)} (e : A.sub = .span O s) : (A.map f).sub = .span O' ((f.frac ∘ ·) '' s) := by
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.image_subset_iff.2 fun x h => (comp_mem_map f).2 (e ▸ Submodule.subset_span h)))
  have (x) (h : x ∈ Submodule.span O s) : f.frac ∘ x ∈ Submodule.span O' ((f.frac ∘ ·) '' s) := by
    induction h using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
    | zero => convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ h h' => convert add_mem h h'; ext; simp
    | smul a _ _ h => convert Submodule.smul_mem _ (f.int a) h; ext; simp [Algebra.smul_def, f.comm]
  rw [map, sub_smul_std, Submodule.span_le, Set.range_subset_iff]
  refine fun j => this (A.rep.1.col j) ?_
  rw [← e]; nth_rw 1 [← A.rep_smul]; rw [sub_smul_std]; exact Submodule.subset_span ⟨j, rfl⟩

theorem sub_map : (A.map f).sub = .span O' ((f.frac ∘ ·) '' A.sub) := sub_map_of_span f (Submodule.span_eq _).symm

theorem map_le_iff {C : Lat O' K' n} : A.map f ≤ C ↔ ∀ x ∈ A.sub, f.frac ∘ x ∈ C.sub := by
  rw [le_def, sub_map, Submodule.span_le, Set.image_subset_iff]; rfl

variable {κ κ' : Type} [Field κ] [Algebra O κ] [RingHomSurjective (algebraMap O κ)] [Field κ'] [Algebra O' κ']
  [RingHomSurjective (algebraMap O' κ')]

theorem map_ofSub (r : κ → κ') (h : ∀ a, r (algebraMap O κ a) = algebraMap O' κ' (f.int a)) (g : GL (Fin n) K) (U : Submodule κ (Fin n → κ)) :
    (ofSub O g U).map f = ofSub O' (.map f.frac g) (Submodule.span κ' ((r ∘ ·) '' U)) := by
  have a (y : Fin n → O) : f.frac ∘ (g • (algebraMap O K ∘ y)) = GeneralLinearGroup.map f.frac g • (algebraMap O' K' ∘ f.int ∘ y) := by
    rw [f.comp_smul]; simp [Function.comp_def, f.comm]
  have b (y : Fin n → O) : r ∘ algebraMap O κ ∘ y = algebraMap O' κ' ∘ f.int ∘ y := funext fun _ => h _
  refine le_antisymm ((map_le_iff f).2 fun x l => ?_) ?_
  · obtain ⟨y, m, rfl⟩ := mem_ofSub.1 l
    rw [a, smul_mem_ofSub, ← b]; exact Submodule.subset_span ⟨_, m, rfl⟩
  obtain ⟨V, e⟩ := exists_ofSub κ' (g := .map f.frac g) (A := (ofSub O g U).map f)
    (by rw [← map_smul_std, ← map_scale, map_le_map]; exact le_ofSub) (by rw [← map_smul_std, map_le_map]; exact ofSub_le)
  rw [← e, ofSub_le_ofSub, Submodule.span_le]
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨y, rfl⟩ := (algebraMap O κ).surjective.comp_left x
  dsimp only
  rwa [b, SetLike.mem_coe, ← smul_mem_ofSub (g := .map f.frac g), e, ← a, comp_mem_map, smul_mem_ofSub]

end RamanujanBound.Lat
