import Gln.GaussianModel.Foundations.Classes.GeneratedClasses
import Gln.GaussianModel.Foundations.Classes.Metric
import Gln.GaussianModel.Foundations.Classes.LinearEmbeddings
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {K L Ω N : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

section
variable [Sited K] [Sited L] [Sited Ω] [Sited N]

structure Point (L Ω : Lin) [Sited L] [Sited Ω] extends Spec L Ω where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

structure SitedFieldEmbedding (L Ω : Lin) [Sited L] [Sited Ω] extends Emb L Ω where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance : CoeFun (Point L Ω) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
instance : CoeFun (SitedFieldEmbedding L Ω) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
attribute [simp] Point.map_perm SitedFieldEmbedding.map_perm

theorem Point.on (x : Point L Ω) {X : L.Sub ι} : On S X → On S (x X) :=
  fun ⟨T, l, c, h⟩ => ⟨T, l, c, fun g f => by rw [← x.map_perm, h g f]⟩

namespace SitedFieldEmbedding
variable (σ : SitedFieldEmbedding L Ω) {X : L.Sub ι}

@[ext] theorem ext {σ τ : SitedFieldEmbedding L Ω} (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), σ X = τ X) : σ = τ := by
  obtain ⟨⟨⟨⟨f⟩⟩⟩⟩ := σ; obtain ⟨⟨⟨⟨g⟩⟩⟩⟩ := τ
  obtain rfl : @f = @g := by funext ι _ X; exact h ι X
  rfl

def toPoint : Point L Ω := ⟨σ.toSpec, σ.map_perm⟩
def id (L : Lin) [Sited L] : SitedFieldEmbedding L L := ⟨.id L, fun _ _ => rfl⟩
def comp (σ : SitedFieldEmbedding L Ω) (i : SitedFieldEmbedding K L) : SitedFieldEmbedding K Ω := ⟨σ.toEmb.comp i.toEmb, by simp⟩

@[simp] theorem toPoint_apply : σ.toPoint X = σ X := rfl
@[simp] theorem id_apply : id L X = X := rfl
@[simp] theorem comp_apply (i : SitedFieldEmbedding K L) (X : K.Sub ι) : σ.comp i X = σ (i X) := rfl

@[simp] theorem on_iff : On S (σ X) ↔ On S X :=
  ⟨fun ⟨T, l, c, h⟩ => ⟨T, l, c, fun g f => σ.eq_iff.1 (by rw [σ.map_perm, h g f])⟩, σ.toPoint.on⟩

theorem on (h : On S X) : On S (σ X) := σ.on_iff.2 h

end SitedFieldEmbedding

structure SubField (L : Lin) [Sited L] extends Class L where
  closed : toClass.Closed
  perm_mem {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Mem X → Mem (perm g X)

instance : CoeFun (SubField L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨fun F => @Class.Mem _ F.toClass⟩

namespace SubField
variable {F F' : SubField L} {X : L.Sub ι}

@[ext] theorem ext (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X ↔ F' X) : F = F' := by
  cases F; cases F'; congr; exact Class.ext h

instance : PartialOrder (SubField L) where
  le F F' := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → F' X
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ x := h' (h x)
  le_antisymm _ _ h h' := ext fun _ _ _ => ⟨fun x => h x, fun x => h' x⟩

instance : InfSet (SubField L) where
  sInf s := ⟨⨅ F : s, F.1.toClass, Class.closed_iInf fun F => F.1.closed, fun g _ h =>
    Class.iInf_apply.2 fun F => F.1.perm_mem g (Class.iInf_apply.1 h F)⟩

@[simp] theorem sInf_apply {s : Set (SubField L)} : (sInf s) X ↔ ∀ F ∈ s, F X := Class.iInf_apply.trans Subtype.forall

instance instCompleteLattice : CompleteLattice (SubField L) where
  __ := completeLatticeOfInf (SubField L) fun _ =>
    ⟨fun F m => by intro ι _ X h; exact sInf_apply.1 h F m, fun _ h => by intro ι _ X x; exact sInf_apply.2 fun _ m => h m x⟩
  inf F F' := ⟨F.toClass ⊓ F'.toClass, F.closed.inf F'.closed, fun g _ h => ⟨F.perm_mem g h.1, F'.perm_mem g h.2⟩⟩
  inf_le_left _ _ _ _ _ h := h.1
  inf_le_right _ _ _ _ _ h := h.2
  le_inf _ _ _ h h' _ _ _ x := ⟨h x, h' x⟩
  top := ⟨⊤, Class.closed_top, fun _ _ h => h⟩
  le_top _ _ _ _ _ := trivial

@[simp] theorem top_apply : (⊤ : SubField L) X := trivial
@[simp] theorem inf_apply : (F ⊓ F') X ↔ F X ∧ F' X := .rfl
@[simp] theorem iInf_apply {I : Sort*} {F : I → SubField L} : (⨅ i, F i) X ↔ ∀ i, F i X := sInf_apply.trans Set.forall_mem_range
@[simp] theorem perm_iff (g) : F (perm g X) ↔ F X := ⟨fun h => by simpa using F.perm_mem g⁻¹ h, F.perm_mem g⟩
theorem mono (l : F ≤ F') (h : F X) : F' X := l h
theorem sup_left (h : F X) : (F ⊔ F') X := mono le_sup_left h
theorem sup_right (h : F' X) : (F ⊔ F') X := mono le_sup_right h
theorem mem_iSup {I : Sort*} {F : I → SubField L} (i) (h : F i X) : (⨆ i, F i) X := mono (le_iSup F i) h

def single (X : L.Sub ι) : SubField L := sInf {F | F X}

@[simp] theorem single_self (X : L.Sub ι) : single X X := sInf_apply.2 fun _ h => h
@[simp] theorem single_le : single X ≤ F ↔ F X := ⟨fun h => h (single_self X), fun h => sInf_le h⟩

theorem iSup_toClass {I : Sort*} (F : I → SubField L) : (⨆ i, F i).toClass = (⨆ i, (F i).toClass).closure := by
  have l i := (le_iSup (fun i => (F i).toClass) i).trans (Class.le_closure _)
  refine le_antisymm (iSup_le (f := F) (a := ⟨_, Class.closed_closure _, fun g _ h => ?_⟩) l)
    ((⨆ i, F i).closed.closure_le.2 (iSup_le fun i => le_iSup F i))
  exact ((Class.closed_closure _).preimage (perm g)).closure_le.2 (iSup_le fun i _ _ _ h => l i ((F i).perm_mem g h)) h

def preimage (σ : SitedFieldEmbedding K L) (F : SubField L) : SubField K :=
  ⟨F.toClass.preimage σ.toHom, F.closed.preimage σ.toEmb, by simp⟩

def image [Complete L] (σ : SitedFieldEmbedding L Ω) (F : SubField L) : SubField Ω :=
  ⟨F.toClass.image σ.toHom, F.closed.image σ.toEmb, fun g _ ⟨X, h, e⟩ => ⟨perm g X, by simp [h, e]⟩⟩

def equalizer (σ τ : SitedFieldEmbedding L Ω) : SubField L :=
  ⟨.equalizer σ.toHom τ.toHom, Class.closed_equalizer σ.toEmb τ.toEmb, by simp⟩

@[simp] theorem preimage_apply {σ : SitedFieldEmbedding K L} {X : K.Sub ι} : F.preimage σ X ↔ F (σ X) := .rfl
@[simp] theorem image_apply [Complete L] {σ : SitedFieldEmbedding L Ω} {Y : Ω.Sub ι} : F.image σ Y ↔ ∃ X, F X ∧ σ X = Y := .rfl
@[simp] theorem equalizer_apply {σ τ : SitedFieldEmbedding L Ω} : equalizer σ τ X ↔ σ X = τ X := .rfl

theorem gc [Complete L] (σ : SitedFieldEmbedding L Ω) : GaloisConnection (image σ) (preimage σ) := fun _ _ =>
  ⟨fun h _ _ X x => h ⟨X, x, rfl⟩, fun h _ _ _ ⟨_, x, e⟩ => e ▸ h x⟩

@[simp] theorem preimage_image [Complete L] (σ : SitedFieldEmbedding L Ω) : (F.image σ).preimage σ = F := by ext; simp

end SubField

namespace SitedFieldEmbedding
variable [Complete L] (σ : SitedFieldEmbedding L Ω)

def range : SubField Ω := .image σ ⊤

@[simp] theorem range_apply {Y : Ω.Sub ι} : σ.range Y ↔ ∃ X, σ X = Y := by simp [range]
theorem range_self (X : L.Sub ι) : σ.range (σ X) := by simp
theorem range_le {F : SubField Ω} : σ.range ≤ F ↔ ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), F (σ X) :=
  ⟨fun h _ _ X => h (σ.range_self X), fun h _ _ _ ⟨X, _, e⟩ => e ▸ h X⟩

theorem exists_lift (τ : SitedFieldEmbedding K Ω) (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), σ.range (τ X)) :
    ∃ i : SitedFieldEmbedding K L, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), σ (i X) = τ X := by
  choose f e using fun (ι : Type) [Finite ι] (X : K.Sub ι) => σ.range_apply.1 (h X)
  exact ⟨⟨⟨.mk' (f _) (by simp [← σ.eq_iff, -Emb.eq_iff, e]) (by simp [← σ.eq_iff, -Emb.eq_iff, e]) (by simp [← σ.eq_iff, -Emb.eq_iff, e]),
    fun X => (σ.rk_eq _).symm.trans ((congrArg rk (e _ X)).trans (τ.rk_eq X))⟩,
    fun g X => σ.eq_iff.1 (show σ (f _ _) = σ (perm g (f _ _)) by simp only [map_perm, e])⟩, e _⟩

end SitedFieldEmbedding
end

namespace SubField
variable [Tensor L] (F : SubField L)

def lin : Lin := F.toClass.lin

instance : Tensor F.lin := F.toClass.linTensor F.perm_mem
instance [Complete L] : Complete F.lin := F.toClass.complete_lin F.closed

def incl : SitedFieldEmbedding F.lin L := ⟨F.toClass.emb, F.toClass.incl_perm F.perm_mem⟩

@[simp] theorem incl_mem (X : F.lin.Sub ι) : F (F.incl X) := F.toClass.incl_mem X
theorem exists_incl {X : L.Sub ι} (h : F X) : ∃ Y, F.incl Y = X := ⟨_, F.toClass.incl_toLin X h⟩
@[simp] theorem range_incl [Complete L] : F.incl.range = F :=
  le_antisymm (F.incl.range_le.2 fun _ _ => F.incl_mem) fun _ _ _ h => F.incl.range_apply.2 (F.exists_incl h)

end SubField
end GaussianFoundations.Galois
