import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Value
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations Lin.Sub
open Adic (Scalars)
noncomputable section

variable {F k : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {τ : F.Map Unit Unit}

variable (ι) in
def diag : F.Map Unit Unit →+* F.Map ι ι where
  toFun τ := (Lin.Map.ofMat (.pull (·, ()))).comp ((τ.right ι).comp (.ofMat (.pull Prod.fst)))
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

theorem diag_eq (τ : F.Map Unit Unit) : diag ι τ = (Lin.Map.ofMat (.pull (·, ()))).comp ((τ.right ι).comp (.ofMat (.pull Prod.fst))) := rfl
theorem diag_apply (u) : diag ι τ u = fun i => τ (fun _ => u i) () := by simp [diag_eq]
@[simp] theorem diag_unit : diag Unit τ = τ := by ext; simp [diag_apply]
theorem hasMap_diag {P : Class F} (h : P.HasMap τ) : P.HasMap (diag ι τ) := .comp (.ofMat _) (.comp h.right (.ofMat _))
@[simp] theorem onMap_diag (φ : Hom F k) : φ.onMap (diag ι τ) = diag ι (φ.onMap τ) := by simp [diag_eq]

theorem pOnMap_diag {P : Class F} (φ : PHom P k) (h : P.HasMap τ) : φ.onMap (diag ι τ) = diag ι (φ.onMap τ) := by
  rw [diag_eq, φ.onMap_comp (.ofMat _) (.comp h.right (.ofMat _)), φ.onMap_comp h.right (.ofMat _)]; simp [h, diag_eq]

theorem HasValue.diag [Ranked F] [Ranked k] {x : Spec F k} {τ'} (h : HasValue x τ τ') : HasValue x (diag ι τ) (diag ι τ') :=
  .comp (.ofMat _) (.comp (.pi fun _ => h) (.ofMat _))

theorem pol_diag [Ranked F] [Ranked k] {x : Spec F k} (h : pol x τ ≤ 0) : pol x (diag ι τ) = 0 := (exists_value h).choose_spec.diag.pol_eq

variable [Tensor F]

theorem diag_mem {X : F.Sub ι} (i : Indep X τ.graph) {u} (m : u ∈ X) : diag ι τ u ∈ X := by
  obtain ⟨t, e⟩ := Laurent.Op.exists_graph.2 ⟨τ.graph_total, τ.graph_functional⟩
  convert! Laurent.Op.apply_mem (e ▸ i) m using 1
  ext j; rw [diag_apply]; exact ((Laurent.Op.rel_graph (v := fun _ => u j)).1 (e ▸ Lin.Map.rel_graph.2 rfl)).symm

theorem apply_diag {a : F.Map ι κ} (i : Indep a.graph τ.graph) (u) : a (diag ι τ u) = diag κ τ (a u) := by
  simpa [Lin.Map.mem_graph, diag_apply] using diag_mem i (Lin.Map.rel_graph.2 (rfl (a := a u)))

instance : Module (Scalars F) (F.Map ι κ) where
  smul z a := (diag κ z.val).comp a
  one_smul a := show (diag κ (Scalars.val 1)).comp a = a by simp
  mul_smul y z a := show (diag κ (Scalars.val (y * z))).comp a = _ by simp only [map_mul]; rfl
  smul_zero _ := Lin.Map.comp_zero _
  smul_add _ _ _ := Lin.Map.comp_add ..
  add_smul y z a := show (diag κ (Scalars.val (y + z))).comp a = _ by simp only [map_add]; rfl
  zero_smul a := show (diag κ (Scalars.val 0)).comp a = 0 by simp

variable (z : Scalars F) (a : F.Map ι κ) (b : F.Map κ μ)

theorem smul_def : z • a = (diag κ (Scalars.val z)).comp a := rfl
theorem indep_scalar (X : F.Sub ι) : Indep X (Scalars.val z).graph := Indep.symm ⟨∅, z.on_val, by simp⟩
@[simp] theorem smul_comp : (z • b).comp a = z • b.comp a := rfl
@[simp] theorem comp_smul : b.comp (z • a) = z • b.comp a := Lin.Map.ext fun _ => apply_diag (indep_scalar ..) _

instance : Algebra (Scalars F) (F.Map ι ι) := .ofModule (fun _ _ _ => smul_comp ..) fun _ _ _ => comp_smul ..

@[simp] theorem diag_smul : diag ι (z • τ) = z • diag ι τ := by rw [smul_def, diag_unit]; exact map_mul ..

theorem smul_mem {a : F.Map ι κ} {X : F.Sub κ} {u} (m : a u ∈ X) : (z • a) u ∈ X := diag_mem (indep_scalar ..) m

theorem smul_mem_iff {z : Scalars F} (n : z ≠ 0) {a : F.Map ι κ} {X : F.Sub κ} {u} : (z • a) u ∈ X ↔ a u ∈ X :=
  ⟨fun m => by simpa [n] using smul_mem z⁻¹ m, smul_mem z⟩

theorem range_smul {z : Scalars F} (n : z ≠ 0) (a : F.Map ι κ) : (z • a).range = a.range :=
  eq_of_forall_ge_iff fun X => by simp only [Lin.Map.image_le_iff]; simp [SetLike.le_def, smul_mem_iff n]

theorem hasMap_smul {P : Class F} {z : Scalars F} {a : F.Map ι κ} (h : P.HasMap (Scalars.val z)) (m : P.HasMap a) : P.HasMap (z • a) := (hasMap_diag h).comp m
theorem on_smul {S} {a : F.Map ι κ} (m : (On S).HasMap a) : (On S).HasMap (z • a) := hasMap_smul (On.mono z.on_val (by simp)) m
theorem indep_smul {a : F.Map ι κ} {X : F.Sub μ} (i : Indep a.graph X) : Indep (z • a).graph X := hasMap_smul (P := Apart X) (indep_scalar z X).symm i

@[simp] theorem perm_smul (g) : (perm g).onMap (z • a) = z • (perm g).onMap a := by
  have : (perm g).onMap (Scalars.val z) = Scalars.val z := Lin.Map.graph_injective (by
    obtain ⟨T, l, -, e⟩ := z.on_val; rw [← Hom.map_graph]; exact e g fun _ m => (l m).elim)
  simp [smul_def, this]

theorem right_smul : (z • a).right μ = z • a.right μ := by ext; simp [smul_def, diag_apply]

end
end Maass.Reduction.ValuationRanks.Valuations
