import Gln.GaussianModel.RationalPoints.Scalars.InheritedScalars

noncomputable section
namespace GaussianFoundations
open Lin.Sub Points Module
variable {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {L L' : Lin} [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L']
  {E F : Submodule k (ι → k)} {x : ι → L.M}

namespace Points

theorem exists_matrix_ker (E : Submodule k (ι → k)) : ∃ f : Matrix ι ι k, ∀ v, act f v = 0 ↔ v ∈ E := by
  obtain ⟨s, h⟩ := E.mkQ.exists_rightInverse_of_surjective E.range_mkQ
  exact ⟨matrixOf (s ∘ₗ E.mkQ), by simp [map_eq_zero_iff s (LinearMap.injective_of_comp_eq_id _ _ h)]⟩

variable (L) in
def ofSpace (E : Submodule k (ι → k)) : L.Sub ι := scalarKer (exists_matrix_ker E).choose

omit [Finite ι] [Linear k L] in
private theorem ext_dual {x y : ι → L.M} (h : ∀ φ : Dual k L.M, (fun i => φ (x i)) = fun i => φ (y i)) : x = y :=
  funext fun i => eval_apply_injective k (LinearMap.ext fun φ => congrFun (h φ) i)

theorem mem_ofSpace : x ∈ ofSpace L E ↔ ∀ φ : Dual k L.M, (fun i => φ (x i)) ∈ E := by
  refine Iff.trans ?_ (forall_congr' fun _ => (exists_matrix_ker E).choose_spec _)
  generalize e : (exists_matrix_ker E).choose = f
  rw [ofSpace, e]; simp only [funext_iff, act_natural]
  rw [forall_comm]; simp only [mem_scalarComap, mem_bot, funext_iff, Pi.zero_apply, forall_dual_apply_eq_zero_iff]

theorem smul_mem_ofSpace {v} (h : v ∈ E) (w : L.M) : (fun i => v i • w) ∈ ofSpace L E :=
  mem_ofSpace.2 fun φ => by convert E.smul_mem (φ w) h; simp [mul_comm]

@[gcongr] theorem ofSpace_mono (h : E ≤ F) : ofSpace L E ≤ ofSpace L F := fun _ m => mem_ofSpace.2 fun φ => h (mem_ofSpace.1 m φ)
@[simp] theorem ofSpace_top : ofSpace L (⊤ : Submodule k (ι → k)) = ⊤ := by ext; simp [mem_ofSpace]
@[simp] theorem ofSpace_bot : ofSpace L (⊥ : Submodule k (ι → k)) = ⊥ :=
  le_bot_iff.1 fun _ m => mem_bot.2 (ext_dual fun φ => (mem_ofSpace.1 m φ).trans (by ext; simp))
@[simp] theorem ofSpace_inf (E F : Submodule k (ι → k)) : ofSpace L (E ⊓ F) = ofSpace L E ⊓ ofSpace L F := by ext; simp [mem_ofSpace, forall_and]

@[simp] theorem ofSpace_comap (f : Matrix ι κ k) (E) : ofSpace L (.comap (actₗ k f) E) = (ofSpace L E).scalarComap f := by
  ext; simp [mem_ofSpace, ← act_natural]

@[simp] theorem ofSpace_map (f : Matrix κ ι k) (E) : ofSpace L (.map (actₗ k f) E) = (ofSpace L E).scalarMap₂ f := by
  refine le_antisymm (fun y m => ?_) (scalarMap_le_iff_le_scalarComap.2 (ofSpace_comap (L := L) f _ ▸ ofSpace_mono (Submodule.le_comap_map ..)))
  obtain ⟨s, h⟩ := ((actₗ k f).submoduleMap E).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
  obtain ⟨t, rfl⟩ := s.exists_extend
  refine mem_scalarMap.2 ⟨act (matrixOf (E.subtype ∘ₗ t)) y, mem_ofSpace.2 (by simp [← act_natural]), ext_dual (k := k) fun φ => ?_⟩
  simpa [← act_natural] using congr($h ⟨_, mem_ofSpace.1 m φ⟩ |>.1)

@[simp] theorem ofSpace_ker (f : Matrix κ ι k) : ofSpace L (LinearMap.ker (actₗ k f)) = scalarKer f := (ofSpace_comap f ⊥).trans (by simp)
@[simp] theorem ofSpace_range (f : Matrix κ ι k) : ofSpace L (LinearMap.range (actₗ k f)) = scalarMap₂ f ⊤ := by
  rw [LinearMap.range_eq_map, ofSpace_map, ofSpace_top]

theorem exists_matrix_range (E : Submodule k (ι → k)) :
    ∃ f : Matrix ι (Fin (finrank k E)) k, LinearMap.ker (actₗ k f) = ⊥ ∧ LinearMap.range (actₗ k f) = E := by
  refine ⟨matrixOf (E.subtype ∘ₗ (finBasis k E).equivFun.symm.toLinearMap), ?_⟩
  rw [show actₗ k (matrixOf _) = _ from LinearMap.ext (act_matrixOf _)]; simp [LinearMap.ker_comp]

theorem ofSpace_le_iff {X : L.Sub ι} : ofSpace L E ≤ X ↔ ∀ v ∈ E, ∀ w : L.M, (fun i => v i • w) ∈ X := by
  refine ⟨fun l v m w => l (smul_mem_ofSpace m w), fun h => ?_⟩
  obtain ⟨f, -, e⟩ := exists_matrix_range E
  refine (ofSpace_mono e.ge).trans ?_
  rw [ofSpace_range, scalarMap_le_iff_le_scalarComap]; intro x _
  rw [mem_scalarComap]
  convert sum_mem (t := .univ) fun a _ => h (f · a) (e.le ⟨Pi.single a 1, by ext; simp [act_eq_mulVec]⟩) (x a)
  ext; simp [act_apply]

@[simp] theorem ofSpace_sup (E F : Submodule k (ι → k)) : ofSpace L (E ⊔ F) = ofSpace L E ⊔ ofSpace L F := by
  refine le_antisymm (ofSpace_le_iff.2 fun v m w => ?_) (sup_le (ofSpace_mono le_sup_left) (ofSpace_mono le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
  exact mem_sup.2 ⟨_, smul_mem_ofSpace ha w, _, smul_mem_ofSpace hb w, by ext; simp [add_smul]⟩

@[simp] theorem rk_ofSpace [Ranked L] (E : Submodule k (ι → k)) : rk (ofSpace L E) = finrank k E := by
  obtain ⟨f, i, e⟩ := exists_matrix_range E
  simpa [← ofSpace_ker, ← ofSpace_range, i, e] using rk_scalarKer_add (L := L) f

@[simp] theorem ofSpace_le_ofSpace [Ranked L] : ofSpace L E ≤ ofSpace L F ↔ E ≤ F := by
  refine ⟨fun h => inf_eq_left.1 (Submodule.eq_of_le_of_finrank_eq inf_le_left (Nat.cast_injective (R := ℝ) ?_)), ofSpace_mono⟩
  rw [← rk_ofSpace (L := L), ofSpace_inf, inf_eq_left.2 h, rk_ofSpace]

theorem rank_scalarMap_top [Ranked L] {ι : Type} [Fintype ι] (f : Matrix κ ι k) : rk (scalarMap₂ f ⊤ : L.Sub κ) = f.rank := by
  rw [← ofSpace_range, rk_ofSpace, show actₗ k f = f.mulVecLin from LinearMap.ext (act_eq_mulVec f)]; rfl

theorem scalarMap_top_eq_scalarKer {μ : Type} [Finite μ] {f : Matrix κ ι k} {g : Matrix μ κ k} (h : Function.Exact (act (V := k) f) (act g)) :
    (scalarMap₂ f ⊤ : L.Sub κ) = scalarKer g := by
  rw [← ofSpace_range, ← ofSpace_ker, (LinearMap.exact_iff (f := actₗ k f) (g := actₗ k g)).1 h]
theorem scalarKer_eq_bot {f : Matrix κ ι k} (h : Function.Injective (act (V := k) f)) : (scalarKer f : L.Sub ι) = ⊥ := by
  rw [← ofSpace_ker, (LinearMap.ker_eq_bot (f := actₗ k f)).2 h, ofSpace_bot]
theorem scalarMap_top_eq_top {f : Matrix κ ι k} (h : Function.Surjective (act (V := k) f)) : (scalarMap₂ f ⊤ : L.Sub κ) = ⊤ := by
  rw [← ofSpace_range, (LinearMap.range_eq_top (f := actₗ k f)).2 h, ofSpace_top]

end Points

protected theorem Class.ofSpace (P : Class L) [P.HasScalars k] (E : Submodule k (ι → k)) : P (ofSpace L E) := P.kcomap P.bot

macro_rules | `(tactic| in_class_step) => `(tactic| exact Class.ofSpace _ _)

@[simp] theorem Lax.map_ofSpace (φ : Lax L L') [φ.KeepsScalars k] (E : Submodule k (ι → k)) : φ (ofSpace L E) = ofSpace L' E := by
  refine le_antisymm ((φ.kcomap_le ..).trans (by simp [ofSpace])) ?_
  obtain ⟨f, -, e⟩ := exists_matrix_range E
  simpa [← ofSpace_range, e] using φ.scalarMap_map_le ⊤ f

@[simp] theorem PHom.map_ofSpace {P : Class L} (φ : PHom P L') [φ.KeepsScalars k] (E : Submodule k (ι → k)) : φ (ofSpace L E) = ofSpace L' E := by
  simp [ofSpace]

theorem Lax.map_scalarKer (φ : Lax L L') [φ.KeepsScalars k] (f : Matrix κ ι k) : φ (scalarKer f) = scalarKer f := by simp only [← ofSpace_ker, map_ofSpace]
theorem Lax.map_scalarMap_top (φ : Lax L L') [φ.KeepsScalars k] (f : Matrix κ ι k) : φ (scalarMap₂ f ⊤) = scalarMap₂ f ⊤ := by simp only [← ofSpace_range, map_ofSpace]

end GaussianFoundations
