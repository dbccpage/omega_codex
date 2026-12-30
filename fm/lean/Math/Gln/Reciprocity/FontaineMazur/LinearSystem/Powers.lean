import Gln.Reciprocity.FontaineMazur.LinearSystem.Defs

noncomputable section

open MetricLattice ValuedModule Matrix
open scoped Kronecker

namespace FontaineMazurTheory

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {M N : RankModule ℚ}

def reindexSub (e : ι ≃ κ) (A : M.Sub ι) : M.Sub κ := A.comap (selectionMatrix ℚ e)

variable (e : ι ≃ κ) (A B : M.Sub ι) (φ : M.toValuedModule.Hom N.toValuedModule)

@[simp] theorem val_hom_app : val (φ.app A) = val A := φ.dim_app A
theorem hom_app_comap (t : Matrix ι κ ℚ) : φ.app (A.comap t) = (φ.app A).comap t := by
  simp [Sub.comap, φ.app_infComap]
@[simp] theorem val_top_sub : val (⊤ : M.Sub ι) = Fintype.card ι := M.val_top ι
@[simp] theorem val_bot_sub : val (⊥ : M.Sub ι) = 0 := M.valuation_bot ι
theorem val_le_card : val A ≤ Fintype.card ι := (val_mono le_top).trans_eq val_top_sub
@[simp] theorem mem_reindexSub {x} : x ∈ reindexSub e A ↔ x ∘ e ∈ A := by
  simp [reindexSub, onTuples_selectionMatrix]
theorem reindexSub_eq_map : reindexSub e A = A.map (selectionMatrix ℚ e.symm) := by
  ext x
  rw [mem_reindexSub, Sub.mem_map_selectionMatrix]
  refine ⟨fun h => ⟨_, h, by simp [Function.comp_assoc]⟩, ?_⟩
  rintro ⟨y, h, rfl⟩
  simpa [Function.comp_assoc] using h
@[simp] theorem reindexSub_symm : reindexSub e.symm (reindexSub e A) = A := by
  ext; simp [Function.comp_assoc]
theorem reindexSub_inf : reindexSub e (A ⊓ B) = reindexSub e A ⊓ reindexSub e B := by
  ext; simp
theorem reindexSub_sup : reindexSub e (A ⊔ B) = reindexSub e A ⊔ reindexSub e B := by
  simp only [reindexSub_eq_map, (Sub.gc_map_comap _).l_sup]
@[simp] theorem val_reindexSub : val (reindexSub e A) = val A := by
  rw [reindexSub_eq_map]
  refine RankModule.dim_map_of_infKer_eq_bot (le_bot_iff.1 (Sub.le_def.2 fun x hx => ?_))
  rw [Sub.mem_infKer, onTuples_selectionMatrix] at hx
  exact Sub.mem_bot.2 (e.symm.surjective.injective_comp_right hx.2)
theorem app_reindexSub : φ.app (reindexSub e A) = reindexSub e (φ.app A) := hom_app_comap ..
@[simp] theorem onFst_bot : onFst κ (⊥ : M.Sub ι) = ⊥ := Sub.pi_bot
@[simp] theorem onSnd_bot : onSnd κ (⊥ : M.Sub ι) = ⊥ := Sub.pi_bot
@[simp] theorem onFst_top : onFst κ (⊤ : M.Sub ι) = ⊤ := Sub.pi_top
@[simp] theorem onSnd_top : onSnd κ (⊤ : M.Sub ι) = ⊤ := Sub.pi_top
theorem onFst_inf : onFst κ (A ⊓ B) = onFst κ A ⊓ onFst κ B := Sub.pi_inf_pi.symm
theorem onSnd_inf : onSnd κ (A ⊓ B) = onSnd κ A ⊓ onSnd κ B := Sub.pi_inf_pi.symm
theorem onFst_sup : onFst κ (A ⊔ B) = onFst κ A ⊔ onFst κ B := Sub.pi_sup_pi.symm
theorem onSnd_sup : onSnd κ (A ⊔ B) = onSnd κ A ⊔ onSnd κ B := Sub.pi_sup_pi.symm
@[simp] theorem val_onFst : val (onFst κ A) = Fintype.card κ * val A := by
  simp [RankModule.val_eq_dim, onFst, RankModule.dim_pi]
@[simp] theorem val_onSnd : val (onSnd κ A) = Fintype.card κ * val A := by
  simp [RankModule.val_eq_dim, onSnd, RankModule.dim_pi]
theorem app_onFst : φ.app (onFst κ A) = onFst κ (φ.app A) := φ.isLax.map_pi ..
theorem app_onSnd : φ.app (onSnd κ A) = onSnd κ (φ.app A) := φ.isLax.map_pi ..
theorem onTuples_kronecker_one [DecidableEq κ] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix μ ι ℚ) (x : ι × κ → W) (m k) :
    (t ⊗ₖ (1 : Matrix κ κ ℚ)).onTuples W x (m, k) = t.onTuples W (fun i => x (i, k)) m := by
  simp [onTuples_apply, Fintype.sum_prod_type, one_apply]
theorem onTuples_one_kronecker [DecidableEq κ] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix μ ι ℚ) (x : κ × ι → W) (k m) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ t).onTuples W x (k, m) = t.onTuples W (fun i => x (k, i)) m := by
  simp [onTuples_apply, Fintype.sum_prod_type, one_apply]
theorem onFst_mapSup [DecidableEq κ] (t : Matrix μ ι ℚ) (C) : onFst κ (A.mapSup t C) = (onFst κ A).mapSup (t ⊗ₖ 1) (onFst κ C) := by
  ext x
  simp only [mem_onFst, Sub.mem_mapSup]
  constructor
  · intro h
    choose a ha c hc eq using h
    refine ⟨fun p => a p.2 p.1, ha, fun p => c p.2 p.1, hc, funext fun ⟨m, k⟩ => ?_⟩
    simpa [onTuples_kronecker_one] using congrFun (eq k) m
  · rintro ⟨a, ha, c, hc, rfl⟩ k
    exact ⟨_, ha k, _, hc k, funext fun m => by simp [onTuples_kronecker_one]⟩
theorem onSnd_mapSup [DecidableEq κ] (t : Matrix μ ι ℚ) (C) : onSnd κ (A.mapSup t C) = (onSnd κ A).mapSup (1 ⊗ₖ t) (onSnd κ C) := by
  ext x
  simp only [mem_onSnd, Sub.mem_mapSup]
  constructor
  · intro h
    choose a ha c hc eq using h
    refine ⟨fun p => a p.1 p.2, ha, fun p => c p.1 p.2, hc, funext fun ⟨k, m⟩ => ?_⟩
    simpa [onTuples_one_kronecker] using congrFun (eq k) m
  · rintro ⟨a, ha, c, hc, rfl⟩ k
    exact ⟨_, ha k, _, hc k, funext fun m => by simp [onTuples_one_kronecker]⟩
theorem onFst_infComap [DecidableEq κ] (t : Matrix μ ι ℚ) (C) : onFst κ (A.infComap t C) = (onFst κ A).infComap (t ⊗ₖ 1) (onFst κ C) := by
  ext; simp [onTuples_kronecker_one, forall_and]
theorem onSnd_infComap [DecidableEq κ] (t : Matrix μ ι ℚ) (C) : onSnd κ (A.infComap t C) = (onSnd κ A).infComap (1 ⊗ₖ t) (onSnd κ C) := by
  ext; simp [onTuples_one_kronecker, forall_and]
theorem onTuples_mem_of_forall (t : Matrix μ κ ℚ) (x : ι → κ → M.Carrier) (h : ∀ k, (x · k) ∈ A) (m : μ) :
    (fun i => t.onTuples M.Carrier (x i) m) ∈ A := by
  have : ∑ k, t m k • (x · k) ∈ A := sum_mem fun k _ => (points A).smul_mem _ (h k)
  convert this using 1
  ext; simp [onTuples_apply]

theorem one_kronecker_mem_hom [DecidableEq ι] (t : Matrix μ κ ℚ) : (1 : Matrix ι ι ℚ) ⊗ₖ t ∈ (onFst κ A).hom (onFst μ A) := by
  simp only [Sub.mem_hom, mem_onFst, onTuples_one_kronecker]
  exact fun x hx m => onTuples_mem_of_forall A t (fun i k => x (i, k)) hx m
theorem kronecker_one_mem_hom [DecidableEq ι] (t : Matrix μ κ ℚ) : t ⊗ₖ (1 : Matrix ι ι ℚ) ∈ (onSnd κ A).hom (onSnd μ A) := by
  simp only [Sub.mem_hom, mem_onSnd, onTuples_kronecker_one]
  exact fun x hx m => onTuples_mem_of_forall A t (fun i k => x (k, i)) hx m

end FontaineMazurTheory
