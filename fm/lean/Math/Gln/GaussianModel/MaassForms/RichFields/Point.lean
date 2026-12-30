import Gln.GaussianModel.MaassForms.RichFields.PointCalculus
import Gln.GaussianModel.Foundations.Galois.EmbeddingExtension
import Gln.GaussianModel.Foundations.Galois.Conjugate
import Gln.GaussianModel.Foundations.Fibres.Packings

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {K Ω Ω' Ω'' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

section
variable [Sited K] [Sited Ω] [Sited Ω'] [Sited Ω''] {k k' F N : SubField Ω} {X : Ω.Sub ι} {Y : Ω.Sub κ}

structure PPoint (F : SubField Ω) (Ω' : Lin) [Sited Ω'] extends PSpec F.toClass Ω' where
  map_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : F X → toFun (perm g X) = perm g (toFun X)

instance : CoeFun (PPoint F Ω') fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω'.Sub ι := ⟨fun x => @PSpec.toFun _ _ _ _ _ x.toPSpec⟩

def _root_.GaussianFoundations.Galois.Point.toPPoint (x : Point Ω Ω') (F : SubField Ω) : PPoint F Ω' := ⟨x.toPSpec _, fun g X _ => x.map_perm g X⟩

def _root_.GaussianFoundations.Galois.PartialFieldEmb.toPPoint (σ : PartialFieldEmb F Ω') : PPoint F Ω' :=
  ⟨⟨fun X => σ X, σ.rk_eq, fun h h' l => (σ.mono h (F.comap h') l).trans (σ.map_comap _ h').le⟩, σ.map_perm⟩

def _root_.GaussianFoundations.PPoint.toPPoint {C : Class Ω} (x : GaussianFoundations.PPoint C F.toClass Ω') : PPoint F Ω' := ⟨⟨fun X => x X, x.rk_eq, x.le_comap⟩, x.map_perm⟩

@[simp] theorem _root_.GaussianFoundations.PPoint.toPPoint_apply {C : Class Ω} (x : GaussianFoundations.PPoint C F.toClass Ω') : x.toPPoint X = x X := rfl

def _root_.GaussianFoundations.Galois.Point.comp (y : Point Ω' Ω'') (x : Point Ω Ω') : Point Ω Ω'' := ⟨⟨y.toLax.comp x.toLax, by simp⟩, by simp⟩

@[simp] theorem _root_.GaussianFoundations.Galois.Point.toPPoint_apply (x : Point Ω Ω') : x.toPPoint F X = x X := rfl
@[simp] theorem _root_.GaussianFoundations.Galois.PartialFieldEmb.toPPoint_apply (σ : PartialFieldEmb F Ω') : σ.toPPoint X = σ X := rfl
@[simp] theorem _root_.GaussianFoundations.Galois.Point.comp_apply (y : Point Ω' Ω'') (x : Point Ω Ω') : y.comp x X = y (x X) := rfl

@[ext] theorem _root_.GaussianFoundations.Galois.Point.ext {x y : Point Ω Ω'} (h : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), x X = y X) : x = y := by
  obtain ⟨⟨⟨f⟩⟩⟩ := x; obtain ⟨⟨⟨g⟩⟩⟩ := y
  obtain rfl : @f = @g := by funext ι _ X; exact h ι X
  rfl

namespace PPoint
variable (x : PPoint F Ω')

protected theorem on (h : F X) : On S X → On S (x X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g hg => by rw [← x.map_perm g h, e g hg]⟩
protected theorem indep (h : F X) (h' : F Y) : Indep X Y → Indep (x X) (x Y) := fun ⟨S, o, o'⟩ => ⟨S, x.on h o, x.on h' o'⟩

def restrict (l : N ≤ F) : PPoint N Ω' :=
  ⟨⟨fun X => x X, fun h => x.rk_eq (l h), fun h h' => x.le_comap (l h) (l h')⟩, fun g _ h => x.map_perm g (l h)⟩

def comp {N : SubField Ω'} (y : PPoint N Ω'') (x : PPoint F Ω') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → N (x X)) : PPoint F Ω'' :=
  ⟨⟨fun X => y (x X), fun h => (y.rk_eq (m h)).trans (x.rk_eq h), fun h h' l => y.le_comap (m h) (m h') (x.le_comap h h' l)⟩,
    fun g _ h => (congrArg _ (x.map_perm g h)).trans (y.map_perm g (m h))⟩

def push (j : SitedFieldEmbedding Ω' Ω'') : PPoint F Ω'' := (j.toPoint.toPPoint ⊤).comp x fun _ _ _ _ => trivial

def after (i : SitedFieldEmbedding K Ω) (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), F (i X)) : Point K Ω' :=
  let y := x.comp (i.toPoint.toPPoint ⊤) fun _ _ X _ => m X
  ⟨⟨⟨fun X => y X, y.map_top, y.map_bot, y.le_comap trivial trivial⟩, fun _ => y.rk_eq trivial⟩, fun g _ => y.map_perm g trivial⟩

def total (x : PPoint (⊤ : SubField Ω) Ω') : Point Ω Ω' := x.after (.id Ω) fun _ _ _ => trivial

@[simp] theorem restrict_apply (l : N ≤ F) : x.restrict l X = x X := rfl
@[simp] theorem comp_apply {N : SubField Ω'} (y : PPoint N Ω'') (m) : y.comp x m X = y (x X) := rfl
@[simp] theorem push_apply (j : SitedFieldEmbedding Ω' Ω'') : x.push j X = j (x X) := rfl
@[simp] theorem after_apply (i : SitedFieldEmbedding K Ω) (m) (X : K.Sub ι) : x.after i m X = x (i X) := rfl
@[simp] theorem total_apply (x : PPoint (⊤ : SubField Ω) Ω') : x.total X = x X := rfl

def toPartialFieldEmb (s : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : Ω.Sub ι⦄, F X → F Y → rk (X ⊔ Y) ≤ rk (x X ⊔ x Y)) : PartialFieldEmb F Ω' :=
  ⟨GaussianFoundations.PPoint.const (P := F.toClass) ⟨fun X => x X, le_rfl, x.rk_eq, x.le_comap, x.map_perm, fun f _ => x.map_map_of_sups le_rfl s f⟩,
    x.map_perm⟩

@[simp] theorem toPartialFieldEmb_apply (s) : x.toPartialFieldEmb s X = x X := rfl

structure Extends (x : PPoint F Ω') (σ : PartialFieldEmb k Ω') : Prop where
  le : k ≤ F
  eq {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X → x X = σ X

structure Fixes (x : PPoint F Ω) (k : SubField Ω) : Prop where
  le : k ≤ F
  eq {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X → x X = X

structure Over (x : PPoint F Ω') (i : SitedFieldEmbedding K Ω) (j : SitedFieldEmbedding K Ω') : Prop where
  mem {ι : Type} [Finite ι] (X : K.Sub ι) : F (i X)
  eq {ι : Type} [Finite ι] (X : K.Sub ι) : x (i X) = j X

namespace Extends
variable {x} {σ : PartialFieldEmb k Ω'} (e : x.Extends σ) {f : Ω.Map ι κ} {R : Ω.Sub (ι ⊕ κ)}
include e

theorem graph (m : k.HasMap f) : x f.graph = (σ.onMap f).graph := (e.eq m).trans (σ.graph_onMap m).symm
theorem image_le (m : k.HasMap f) (h : F X) : (σ.onMap f).image (x X) ≤ x (f.image X) := x.image_le (e.le m) (e.graph m) h
theorem preimage_le (m : k.HasMap f) (h : F Y) : x (f.preimage Y) ≤ (σ.onMap f).preimage (x Y) := x.preimage_le (e.le m) (e.graph m) h

theorem relImage_le (r : k R) (h : F X) (l : X ≤ R.map .fst) : (σ R).relImage (x X) ≤ x (R.relImage X) :=
  e.eq r ▸ x.relImage_le (e.le r) h l (by rw [e.eq r, ← σ.map_comap _ r, σ.rk_eq (k.comap r)])

end Extends

namespace Fixes
variable {x : PPoint F Ω} (e : x.Fixes k) {f : Ω.Map ι κ}
include e

theorem «extends» : x.Extends ((SitedFieldEmbedding.id Ω).toPartialFieldEmb k) := ⟨e.le, e.eq⟩
theorem mono (l : k' ≤ k) : x.Fixes k' := ⟨l.trans e.le, fun h => e.eq (l h)⟩
theorem image_le (m : k.HasMap f) (h : F X) : f.image (x X) ≤ x (f.image X) := x.image_le (e.le m) (e.eq m) h
theorem preimage_le (m : k.HasMap f) (h : F Y) : x (f.preimage Y) ≤ f.preimage (x Y) := x.preimage_le (e.le m) (e.eq m) h
theorem map_image (m : k.HasMap f) (h : F X) (i : Function.Injective f) : x (f.image X) = f.image (x X) := x.map_image (e.le m) (e.eq m) h i
theorem map_preimage (m : k.HasMap f) (h : F Y) (s : Function.Surjective f) : x (f.preimage Y) = f.preimage (x Y) :=
  x.map_preimage (e.le m) (e.eq m) h s

end Fixes

namespace Over
variable {x} {i : SitedFieldEmbedding K Ω} {j : SitedFieldEmbedding K Ω'} (e : x.Over i j) (f : K.Map ι κ)
include e

theorem exists_extends [Complete K] : ∃ σ : PartialFieldEmb i.range Ω', x.Extends σ :=
  have l := i.range_le.2 fun _ _ => e.mem
  ⟨(x.restrict l).toPartialFieldEmb (by rintro _ _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; simp [-Hom.map_sup, e.eq, ← Hom.map_sup]), l, fun _ => rfl⟩

theorem hasMap : F.HasMap (i.onMap f) := by simpa [Class.HasMap] using e.mem f.graph
theorem graph : x (i.onMap f).graph = (j.onMap f).graph := by simpa using e.eq f.graph
theorem image_le (h : F X) : (j.onMap f).image (x X) ≤ x ((i.onMap f).image X) := x.image_le (e.hasMap f) (e.graph f) h
theorem preimage_le (h : F Y) : x ((i.onMap f).preimage Y) ≤ (j.onMap f).preimage (x Y) := x.preimage_le (e.hasMap f) (e.graph f) h
theorem push (τ : SitedFieldEmbedding Ω' Ω'') : (x.push τ).Over i (τ.comp j) := ⟨e.mem, by simp [e.eq]⟩

end Over
end PPoint

structure _root_.GaussianFoundations.Galois.Point.Over (x : Point Ω Ω') (i : SitedFieldEmbedding K Ω) (j : SitedFieldEmbedding K Ω') : Prop where
  eq {ι : Type} [Finite ι] (X : K.Sub ι) : x (i X) = j X

theorem _root_.GaussianFoundations.Galois.Point.Over.toPPoint {x : Point Ω Ω'} {i : SitedFieldEmbedding K Ω} {j : SitedFieldEmbedding K Ω'} (e : x.Over i j) : (x.toPPoint ⊤).Over i j :=
  ⟨fun _ => trivial, e.eq⟩

def _root_.GaussianFoundations.Galois.Point.toSitedFieldEmbedding (x : Point Ω Ω') (s : ∀ ⦃ι : Type⦄ [Finite ι] (X Y : Ω.Sub ι), rk (X ⊔ Y) ≤ rk (x X ⊔ x Y)) : SitedFieldEmbedding Ω Ω' :=
  ⟨((x.toPPoint ⊤).toPartialFieldEmb fun _ _ X Y _ _ => s X Y).compEmb (.id Ω) fun _ _ _ => trivial, x.map_perm⟩

@[simp] theorem _root_.GaussianFoundations.Galois.Point.toFEmb_apply (x : Point Ω Ω') (s) : x.toSitedFieldEmbedding s X = x X := rfl

end

section
variable [Tensor Ω] [Sited Ω'] {F : SubField Ω}

def PPoint.toPoint (x : PPoint F Ω') : Point F.lin Ω' := x.after F.incl fun _ _ => F.incl_mem
def PPoint.ofLin (x : Point F.lin Ω') : PPoint F Ω' := (x.toPPoint ⊤).comp F.toLin.toPPoint fun _ _ _ _ => trivial

@[simp] theorem PPoint.toPoint_apply (x : PPoint F Ω') (X : F.lin.Sub ι) : x.toPoint X = x (F.incl X) := rfl
@[simp] theorem PPoint.ofLin_apply (x : Point F.lin Ω') (X : Ω.Sub ι) : PPoint.ofLin x X = x (F.toLin X) := rfl

end

namespace PPoint
variable [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} (x : PPoint F Ω') {X X' : Ω.Sub ι} {Y Y' : Ω.Sub κ} {Q Q' : Ω.Sub Unit}

theorem map_tens (h : F X) (h' : F Y) (i : Indep X Y) : x (X.tens Y) = (x X).tens (x Y) :=
  x.eq_of_le (F.tens h h') ((x.inf_le (F.left h) (F.right h')).trans (by rw [x.map_left h, x.map_right h', tens]))
    (by rw [rk_tens (x.indep h h' i), rk_tens i, x.rk_eq h, x.rk_eq h'])

theorem map_inf_pow (h : F X) (q : F Q) (i : Indep X Q) : x (X ⊓ Q.pow ι) = x X ⊓ (x Q).pow ι :=
  x.eq_of_le (by in_class) (x.map_pow (κ := ι) q ▸ x.inf_le h (F.pow q)) (by rw [rk_inf_pow (x.indep h q i), rk_inf_pow i, x.rk_eq h, x.rk_eq q])

theorem map_sup_pow (h : F X) (q : F Q) (i : Indep X Q) : x (X ⊔ Q.pow ι) = x X ⊔ (x Q).pow ι := by
  rw [← x.map_pow q, ← x.map_inf_iff h (F.pow q), x.map_inf_pow h q i, x.map_pow q]

theorem map_inf_of_indep (q : F Q) (q' : F Q') (i : Indep Q Q') : x (Q ⊓ Q') = x Q ⊓ x Q' := by simpa using x.map_inf_pow q q' i
theorem map_sup_of_indep (q : F Q) (q' : F Q') (i : Indep Q Q') : x (Q ⊔ Q') = x Q ⊔ x Q' := by simpa using x.map_sup_pow q q' i

theorem map_left_sup_right (h : F X) (h' : F Y) (i : Indep X Y) : x (X.left κ ⊔ Y.right ι) = (x X).left κ ⊔ (x Y).right ι := by
  rw [← x.map_left h, ← x.map_right h', ← x.map_inf_iff (F.left h) (F.right h'), x.map_left h, x.map_right h']
  exact x.map_tens h h' i

theorem map_finsetInf {β : Type} {B : β → Ω.Sub Unit} (h : ∀ i, F (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (s : Finset β) :
    x (s.inf B) = s.inf fun i => x (B i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [Finset.inf_cons, x.map_inf_of_indep (h i) (by in_class) (Indep.finsetInf fun j m => I (ne_of_mem_of_not_mem m n)).symm, ih,
      Finset.inf_cons]

theorem map_finsetSup {β : Type} {B : β → Ω.Sub Unit} (h : ∀ i, F (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (s : Finset β) :
    x (s.sup B) = s.sup fun i => x (B i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    have a : Indep (s.sup B) (B i) := (Apart (B i)).finsetSup fun j m => I (ne_of_mem_of_not_mem m n)
    rw [Finset.sup_cons, x.map_sup_of_indep (h i) (by in_class) a.symm, ih, Finset.sup_cons]

theorem map_layer_pow (h : F X) (q : F Q) (q' : F Q') (i : Indep X Q) (i' : Indep X Q') (l : Q' ≤ Q) :
    x (Q'.pow ι ⊔ X ⊓ Q.pow ι) = (x Q').pow ι ⊔ x X ⊓ (x Q).pow ι := by
  refine x.eq_of_ge (by in_class) (by rw [← x.map_inf_pow h q i, ← x.map_pow q']; apply x.sup_le <;> in_class) ?_
  rw [rk_layer_pow i i' l, rk_layer_pow (x.indep h q i) (x.indep h q' i') (x.mono q' q l), x.rk_eq h, x.rk_eq q, x.rk_eq q']

theorem map_layer_tens (h : F X) (q : F Y) (q' : F Y') (i : Indep X Y) (i' : Indep X Y') (l : Y' ≤ Y) :
    x (Y'.right ι ⊔ X.tens Y) = (x Y').right ι ⊔ (x X).tens (x Y) := by
  refine x.eq_of_ge (by in_class) (by rw [← x.map_tens h q i, ← x.map_right q']; apply x.sup_le <;> in_class) ?_
  rw [rk_layer_tens i i' l, rk_layer_tens (x.indep h q i) (x.indep h q' i') (x.mono q' q l), x.rk_eq h, x.rk_eq q, x.rk_eq q']

theorem map_sup_inf_pow (h : F X) (h' : F X') (q : F Q) (i : Indep X Q) (i' : Indep X' Q) (l : X' ≤ X) :
    x (X' ⊔ X ⊓ Q.pow ι) = x X' ⊔ x X ⊓ (x Q).pow ι := by
  refine x.eq_of_ge (by in_class) (by rw [← x.map_inf_pow h q i]; apply x.sup_le <;> in_class) ?_
  rw [rk_sup_inf_pow i i' l, rk_sup_inf_pow (x.indep h q i) (x.indep h' q i') (x.mono h' h l), x.rk_eq h, x.rk_eq q, x.rk_eq h']

theorem map_tens_sup_tens (h : F X) (h' : F X') (q : F Y) (q' : F Y') (a : Indep X Y') (b : Indep X' Y) (c : Indep X' Y') (l : X' ≤ X)
    (l' : Y' ≤ Y) : x (X'.tens Y ⊔ X.tens Y') = (x X').tens (x Y) ⊔ (x X).tens (x Y') := by
  refine x.eq_of_ge (by in_class) (by rw [← x.map_tens h q' a, ← x.map_tens h' q b]; apply x.sup_le <;> in_class) ?_
  rw [rk_tens_sup_tens a b c l l', rk_tens_sup_tens (x.indep h q' a) (x.indep h' q b) (x.indep h' q' c) (x.mono h' h l) (x.mono q' q l'),
    x.rk_eq h, x.rk_eq q, x.rk_eq h', x.rk_eq q']

variable {x} {σ : PartialFieldEmb k Ω'}

def Extends.toFound (e : x.Extends σ) : GaussianFoundations.PPoint k.toClass F.toClass Ω' :=
  ⟨fun X => x X, e.le, x.rk_eq, x.le_comap, x.map_perm, fun f _ h => by rw [e.eq h, e.eq (k.map h), σ.map_map f h]⟩

@[simp] theorem Extends.toFound_apply (e : x.Extends σ) : e.toFound X = x X := rfl

theorem Extends.map_pack (e : x.Extends σ) {Φ : Ω.Sub (ι ⊕ Unit)} (m : k Φ) (p : IsPacking Φ) (h : F X) (i : Indep X Φ) :
    x (pack Φ X) = pack (σ Φ) (x X) := e.eq m ▸ e.toFound.map_pack m p h i

end PPoint
end Maass

namespace GaussianFoundations.Galois.Point
open Lin.Sub
variable {Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {X X' : Ω.Sub ι} {Y Y' : Ω.Sub κ} {Q Q' : Ω.Sub Unit}

protected theorem indep [Sited Ω] [Sited Ω'] (x : Point Ω Ω') : Indep X Y → Indep (x X) (x Y) := (x.toPPoint ⊤).indep trivial trivial

variable [Tensor Ω] [Tensor Ω'] (x : Point Ω Ω')

theorem map_tens : Indep X Y → x (X.tens Y) = (x X).tens (x Y) := (x.toPPoint ⊤).map_tens trivial trivial
theorem map_inf_pow : Indep X Q → x (X ⊓ Q.pow ι) = x X ⊓ (x Q).pow ι := (x.toPPoint ⊤).map_inf_pow trivial trivial
theorem map_sup_pow : Indep X Q → x (X ⊔ Q.pow ι) = x X ⊔ (x Q).pow ι := (x.toPPoint ⊤).map_sup_pow trivial trivial
theorem map_inf_of_indep : Indep Q Q' → x (Q ⊓ Q') = x Q ⊓ x Q' := (x.toPPoint ⊤).map_inf_of_indep trivial trivial
theorem map_sup_of_indep : Indep Q Q' → x (Q ⊔ Q') = x Q ⊔ x Q' := (x.toPPoint ⊤).map_sup_of_indep trivial trivial
theorem map_left_sup_right : Indep X Y → x (X.left κ ⊔ Y.right ι) = (x X).left κ ⊔ (x Y).right ι :=
  (x.toPPoint ⊤).map_left_sup_right trivial trivial
theorem map_finsetInf {β : Type} {B : β → Ω.Sub Unit} (I : Pairwise fun i j => Indep (B i) (B j)) (s : Finset β) :
    x (s.inf B) = s.inf fun i => x (B i) := (x.toPPoint ⊤).map_finsetInf (fun _ => trivial) I s
theorem map_finsetSup {β : Type} {B : β → Ω.Sub Unit} (I : Pairwise fun i j => Indep (B i) (B j)) (s : Finset β) :
    x (s.sup B) = s.sup fun i => x (B i) := (x.toPPoint ⊤).map_finsetSup (fun _ => trivial) I s
theorem map_layer_pow : Indep X Q → Indep X Q' → Q' ≤ Q → x (Q'.pow ι ⊔ X ⊓ Q.pow ι) = (x Q').pow ι ⊔ x X ⊓ (x Q).pow ι :=
  (x.toPPoint ⊤).map_layer_pow trivial trivial trivial
theorem map_layer_tens : Indep X Y → Indep X Y' → Y' ≤ Y → x (Y'.right ι ⊔ X.tens Y) = (x Y').right ι ⊔ (x X).tens (x Y) :=
  (x.toPPoint ⊤).map_layer_tens trivial trivial trivial
theorem map_sup_inf_pow : Indep X Q → Indep X' Q → X' ≤ X → x (X' ⊔ X ⊓ Q.pow ι) = x X' ⊔ x X ⊓ (x Q).pow ι :=
  (x.toPPoint ⊤).map_sup_inf_pow trivial trivial trivial
theorem map_tens_sup_tens : Indep X Y' → Indep X' Y → Indep X' Y' → X' ≤ X → Y' ≤ Y →
    x (X'.tens Y ⊔ X.tens Y') = (x X').tens (x Y) ⊔ (x X).tens (x Y') := (x.toPPoint ⊤).map_tens_sup_tens trivial trivial trivial trivial

end GaussianFoundations.Galois.Point
