import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section

namespace RamanujanBound

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

class HasChar (L : Lin) (p : ℕ) : Prop where
  nsmul_eq_zero (x : L.M) : p • x = 0

def nsmulMat (ι : Type) (p : ℕ) : Mat ι ι := .of fun x i => p • x i

@[simp] theorem nsmulMat_app {ι M : Type} [AddCommGroup M] (p : ℕ) (x : ι → M) : (nsmulMat ι p).app x = p • x := Mat.of_app ..

variable {L L' : Lin} {p : ℕ}

theorem hasChar_iff : HasChar L p ↔ (ker (nsmulMat Unit p) : L.Sub Unit) = ⊤ := by
  refine ⟨fun h => by ext x; simp [funext_iff, h.nsmul_eq_zero], fun h => ⟨fun x => ?_⟩⟩
  have : (fun _ => x) ∈ (ker (nsmulMat Unit p) : L.Sub Unit) := h ▸ mem_top
  simpa [funext_iff] using this

namespace HasChar

theorem of_hom [HasChar L p] (φ : Hom L L') : HasChar L' p :=
  hasChar_iff.2 (by simpa using congrArg (φ ·) (hasChar_iff.1 ‹_›))

theorem of_emb [Ranked L] [Ranked L'] [HasChar L' p] (φ : Emb L L') : HasChar L p :=
  hasChar_iff.2 (φ.eq_iff.1 (by simpa using hasChar_iff.1 ‹HasChar L' p›))

instance uprod {I : Type} (𝒰 : Ultrafilter I) (K : I → Lin) [∀ i, Tensor (K i)] [h : ∀ i, HasChar (K i) p] : HasChar (FieldUltraproduct 𝒰 K) p :=
  hasChar_iff.2 (by simpa using congrArg (ulim 𝒰) (funext fun i => hasChar_iff.1 (h i)))

instance lin [Tensor L] [HasChar L p] (F : SubField L) : HasChar F.lin p := of_emb F.incl.toEmb

abbrev module (L : Lin) (p : ℕ) [h : HasChar L p] : Module (ZMod p) L.M := AddCommGroup.zmodModule h.nsmul_eq_zero

end HasChar

structure Fld (p : ℕ) where
  of ::
  L : Lin
  [tensor : Tensor L]
  [complete : Complete L]
  [isRich : IsRich L]
  [hasChar : HasChar L p]

attribute [instance] Fld.tensor Fld.complete Fld.isRich Fld.hasChar

namespace Fld

instance : Preorder (Fld p) where
  le F F' := Nonempty (SitedFieldEmbedding F.L F'.L)
  le_refl _ := ⟨.id _⟩
  le_trans _ _ _ := fun ⟨i⟩ ⟨j⟩ => ⟨j.comp i⟩

theorem le_def {F F' : Fld p} : F ≤ F' ↔ Nonempty (SitedFieldEmbedding F.L F'.L) := .rfl

structure Ext (F : Fld p) extends Fld p where
  j : SitedFieldEmbedding F.L L

abbrev Ext.of {F : Fld p} [Tensor L] [Complete L] [IsRich L] (j : SitedFieldEmbedding F.L L) : F.Ext := ⟨@Fld.of p L _ _ _ (.of_hom j.toHom), j⟩

theorem Ext.le {F : Fld p} (E : F.Ext) : F ≤ E.toFld := ⟨E.j⟩

abbrev uprod {I : Type} (𝒰 : Ultrafilter I) (F : I → Fld p) : Fld p := .of (FieldUltraproduct 𝒰 fun i => (F i).L)

abbrev upow {I : Type} (F : Fld p) (𝒰 : Ultrafilter I) : Fld p := .of (FieldUltrapower 𝒰 F.L)

theorem le_uprod {I : Type} (𝒰 : Ultrafilter I) {F : Fld p} {G : I → Fld p} (h : ∀ i, F ≤ G i) : F ≤ uprod 𝒰 G :=
  ⟨(FieldUltraproduct.ultra 𝒰 _).into fun i => (h i).some⟩

theorem le_ultrapower {I : Type} (F : Fld p) (𝒰 : Ultrafilter I) : F ≤ F.upow 𝒰 := ⟨udiag 𝒰 F.L⟩

end Fld

end RamanujanBound
