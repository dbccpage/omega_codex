import Gln.Results.AllFields.WeilFormLifts.UnitarySimilitudes
import Gln.Results.AllFields.WeilFormLifts.IrreducibleExponent
import Gln.Results.AllFields.BlockLifts.Embedding
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open FunctorialOperations.Trick (IsHolomorphicInEntries IsHolomorphicAlongEntireCurves incl)
open SemidirectProduct (inl inr)
open WeilForm (IsContinuous)
open WeilForm (complexWeilFormToGalois twist)

section
variable {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  (C : Chart F E n) {A : ∀ i, AutomorphicTensorProduct.Isob (C.K i)} (S : BlockLifts.Splitting C.k A n)

theorem embed_entries (i t p q) : (∀ b, ((embed 𝒲 C S b).left i t).val p q = 0) ∨ ∃ j u p' q', ∀ b, ((embed 𝒲 C S b).left i t).val p q = (b.left j u).val p' q' := by
  obtain ⟨t, rfl⟩ := (C.emb i).surjective t
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
  have e (b) : ((embed 𝒲 C S b).left i (C.emb i u)).val p q = ((S.β (complexWeilFormToGalois b)).left i u).val p q := congrArg (·.val p q) (C.Φ_left _ i u)
  exact (S.isBlockEmbedding.entries i p q).imp (fun z b => (e b).trans (z _ u)) fun ⟨j, p', q', _, z⟩ => ⟨j, u, p', q', fun b => (e b).trans (z _ u)⟩

theorem embed_compact {b} (h : ∀ j u, (b.left j u).val ∈ unitaryGroup _ ℂ) : galois (embed 𝒲 C S b) ∈ compact F E n := fun i t => by
  obtain ⟨t, rfl⟩ := (C.emb i).surjective t
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨e, z⟩ := S.isBlockEmbedding
  rw [show (galois (embed 𝒲 C S b)).left i (C.emb i u) = _ from C.Φ_left _ i u, (z _).2, mem_unitaryGroup_iff, star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  exact (congrArg (submatrix · _ _) ((congrArg blockDiagonal' (funext fun j => (h j.1 u).2)).trans blockDiagonal'_one)).trans (submatrix_one_equiv _)

theorem embed_continuous : IsContinuous fun b => (embed 𝒲 C S b).left := by
  refine continuous_pi fun i => continuous_pi fun t => FunctorialOperations.Std.continuous_of_val (continuous_matrix fun p q => ?_)
  obtain z | ⟨j, u, p', q', z⟩ := embed_entries (𝒲 := 𝒲) C S i t p q
  · exact continuous_const.congr fun b => (z ⟨b.1, b.2⟩).symm
  · exact ((Units.continuous_val.comp ((continuous_apply u).comp ((continuous_apply j).comp continuous_fst))).matrix_elem p' q').congr fun b => (z ⟨b.1, b.2⟩).symm

variable (𝒲) in
def scalars (z : ℂ) : WeilForm.LC 𝒲 C.k S.f := ⟨(FunctorialOperations.central S.x z).left, 1⟩

theorem scalars_comm (z b) : embed 𝒲 C S (scalars 𝒲 C S z) * embed 𝒲 C S b = embed 𝒲 C S b * embed 𝒲 C S (scalars 𝒲 C S z) := by
  have g : complexWeilFormToGalois (scalars 𝒲 C S z) = FunctorialOperations.central S.x z := SemidirectProduct.ext rfl (map_one (WeilForm.toGal 𝒲 C.k))
  have : complexWeilFormToGalois (scalars 𝒲 C S z * b) = complexWeilFormToGalois (b * scalars 𝒲 C S z) := by rw [complexWeilFormToGalois.map_mul, complexWeilFormToGalois.map_mul, g, FunctorialOperations.central_comm]
  rw [← (embed 𝒲 C S).map_mul, ← (embed 𝒲 C S).map_mul]
  exact congrArg _ (SemidirectProduct.ext (congrArg (·.left) this) ((one_mul _).trans (mul_one _).symm))

theorem scalars_entire (i t p q) : Differentiable ℂ fun z => ((embed 𝒲 C S (scalars 𝒲 C S z)).left i t).val p q := by
  obtain z | ⟨j, u, p', q', z⟩ := embed_entries (𝒲 := 𝒲) C S i t p q
  · simp only [z]
    fun_prop
  · simp only [z, scalars, FunctorialOperations.central_val, Matrix.smul_apply, smul_eq_mul]
    fun_prop

theorem scalars_compact (t : ℝ) : galois (embed 𝒲 C S (scalars 𝒲 C S (t * I))) ∈ compact F E n := by
  obtain ⟨b, e⟩ := FunctorialOperations.central_compact (k := C.k) (E := fun j => C.K (S.p j)) (n := fun j => AutomorphicTensorProduct.rank (S.f j)) S.x t
  refine embed_compact C S fun j u => ?_
  rw [scalars, ← e]
  exact (b.left j u).2

theorem twist_eq (b : WeilForm.L 𝒲 C.k S.f) : embed 𝒲 C S (twist S.x b) = embed 𝒲 C S ⟨incl b.left, b.right⟩ * embed 𝒲 C S (scalars 𝒲 C S (WeilForm.logNorm b.right)) := by
  rw [← (embed 𝒲 C S).map_mul]
  refine congrArg _ (SemidirectProduct.ext (funext₂ fun j u => Units.ext ?_) (mul_one b.right).symm)
  rfl
end

theorem s_pull (H : St_chart) (_ : St_alg) (_ : A_places) : St_pull := fun a ε rec L 𝒲 W F _ _ s E _ _ _ n C _ A S m r _ h => by
  refine ⟨h.1.comp ((embed_continuous C S).prodMk ((eqv 𝒲 C.lies).continuous.comp continuous_snd)), ?_⟩
  have d (p q) : Differentiable ℂ fun z => (r (embed 𝒲 C S (scalars 𝒲 C S z))).val p q := fun z =>
    (IsHolomorphicInEntries.ent (F := fun a => (r ⟨a, 1⟩).val) h.2.1 _ (scalars_entire C S) p q z).congr_of_eventuallyEq (.of_forall fun z =>
      congrArg (fun b => (r b).val p q) (SemidirectProduct.ext rfl (map_one (eqv 𝒲 C.lies))))
  obtain ⟨T, e⟩ := normal_basis (H := fun b => galois b ∈ compact F E n) h.2.2 (fun d τ p q e irr => by
    obtain ⟨y, T, u⟩ := exponent C (WeilForm.s_pieces WeilForm.inputs (WeilForm.s_norm WeilForm.inputs)) W ((H a ε rec L 𝒲 W F C.J s E n).2 C.k C.σ C.lies).1
      (FunctorialOperations.Std.continuous_of_val (((continuous_const.matrix_mul (Units.continuous_val.comp h.1)).matrix_mul continuous_const).congr fun b => e ⟨b.1, b.2⟩)) irr
    exact ⟨T, fun b k => similitude (exp_ne_zero _) (u b k)⟩) d (scalars_compact C S) fun z z' => scalars_comm C S z _
  refine ⟨T, fun b => ?_⟩
  rw [pull, twist_eq]
  exact e _ _ (embed_compact C S fun j u => (b.left j u).2) (scalars_comm C S _ _)

end SectionsAndComplements.Close.Gr
