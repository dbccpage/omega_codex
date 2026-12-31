import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.InfiniteProducts
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Defs
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.OperatorGaloisTheory
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Main
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers GaussianFoundations.Galois Set
variable {Λ : Lin} [World Λ] [HasCopies Λ]

theorem hasProducts_large {F : SubField Λ} (h : constants Λ ≤ F) : HasProducts F :=
  hasProducts_iff.2 ⟨Integers.hasPackings h, (exchanges_constants Λ).mono h (subset_univ _)⟩

instance products_large : Products Λ := ⟨hasProducts_large le_top⟩

instance cField : CField (Op Λ) :=
  haveI := (hasProducts_large (Λ := Λ) le_rfl).lin
  { const := opsOf Neutral
    isClosed_const := (closed_neutral ..).preimage Op.continuous_graph
    smul_const g x m := show Neutral (g • x).graph by rw [Op.graph_smul]; exact (constants Λ).perm_mem g m
    regular_const {x} m := by
      obtain ⟨X, e⟩ := (constants Λ).exists_incl m
      obtain ⟨x, rfl⟩ := (range_graph_iff (constants Λ).incl).1 ⟨X, trivial, e⟩
      obtain ⟨y, e⟩ := OpField.regular x
      exact ⟨OpHom.ofFEmb (constants Λ).incl y, (graph_ofFEmb ..).symm.subst (motive := (Neutral ·)) ((constants Λ).incl_mem _), by simp [← map_mul, e]⟩
    fraction_const := let ⟨y, h⟩ := OpField.exists_fraction (R := Op (constants Λ).lin)
      ⟨OpHom.ofFEmb (constants Λ).incl y, (graph_ofFEmb ..).symm.subst (motive := (Neutral ·)) ((constants Λ).incl_mem _), by simpa using h⟩
    swaps_const g T x c f := by
      obtain ⟨θ, m, u, l, e⟩ := exchanges_constants Λ (range fun n => ⟨(x n).graph⟩) (subset_univ _) (countable_range _) g T c f
      exact ⟨θ, m, u, l, fun n => (Op.turn_graph u).1 (by simpa using e _ ⟨n, rfl⟩)⟩ }

@[simp] theorem mem_consts_op {x : Op Λ} : x ∈ consts (Op Λ) ↔ Neutral x.graph := .rfl

def ops (F : SubField Λ) (h : constants Λ ≤ F) : ConstSubfield (Op Λ) where
  toSubring := opsOf F.toClass
  const_le := fun _ m => h m
  smul_mem' g x m := show F (g • x).graph by rw [Op.graph_smul]; exact F.perm_mem g m
  isClosed' := (F.closed ..).preimage Op.continuous_graph
  inverse_mem' {x} m := by
    by_cases u : IsUnit x
    · change F _; rw [Op.graph_of_inverse (Ring.mul_inverse_cancel x u) (Ring.inverse_mul_cancel x u)]; exact F.relSymm m
    · simp [Ring.inverse_non_unit _ u]

@[simp] theorem mem_ops {F : SubField Λ} {h} {x : Op Λ} : x ∈ ops F h ↔ F x.graph := .rfl

omit [HasCopies Λ] in
theorem World.image_incl (F : SubField Λ) : SubField.image F.incl ⊤ = F :=
  le_antisymm (by rintro _ _ _ ⟨X, -, rfl⟩; exact F.incl_mem X) (by intro _ _ _ m; exact (F.exists_incl m).imp fun _ => .intro trivial)

end Global

namespace OpsIn
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers GaussianFoundations.Galois Set Function
variable {Λ : Lin} [World Λ] [HasCopies Λ] {L : Type} [CField L] {φ : OpsIn L Λ} {F : SubField Λ}

variable (φ) in
def toOpHom : L →ₒ Op Λ := ⟨φ.toRingHom, φ.map_smul', φ.rank_map'⟩

@[simp] theorem coe_toOpHom : ⇑φ.toOpHom = φ := rfl

theorem Presents.exists_iso [Products F.lin] (p : φ.Presents F) : ∃ e : Op F.lin →ₒ L, φ.toOpHom.comp e = .ofFEmb F.incl :=
  OpHom.exists_comp_eq _ _ fun _ => p.mem_range.2 (by simp)

theorem Presents.algClosed (p : φ.Presents F) (h : constants Λ ≤ F) : AlgClosed (Const L) := by
  set k := constants Λ
  have := (Global.hasProducts_large (le_refl k)).lin
  have top := Global.World.image_incl k
  have : AlgClosed (Op k.lin) := algClosed_op.2 (.of_image k.incl (by rw [top]; exact isClosure_constants Λ) Products.out.rich)
  obtain ⟨e, s⟩ := OpHom.exists_comp_eq (.ofFEmb k.incl) (φ.toOpHom.comp (Const.incl L)) fun x => by
    have m : k (OpHom.ofFEmb k.incl x).graph := by simp
    obtain ⟨a, e⟩ := p.mem_range.2 (h m)
    exact ⟨.mk a (p.mem_consts.2 (e ▸ m)), e⟩
  refine .of_surjective (φ := e) fun c => ((range_graph_iff k.incl).1 (top.ge (p.mem_consts.1 c.mem))).imp fun x h => ?_
  exact (φ.toOpHom.comp (Const.incl L)).injective ((DFunLike.congr_fun s x).trans h)

end QuaternionForms.OpsIn
