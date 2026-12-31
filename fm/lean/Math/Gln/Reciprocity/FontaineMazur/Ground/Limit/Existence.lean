import Gln.Reciprocity.FontaineMazur.Ground.Limit.DepthExists
import Gln.Reciprocity.FontaineMazur.Ground.Limit.BundleExists
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Tensor

noncomputable section

open Filter MetricLattice

namespace FontaineMazurTheory.Scales

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E F P Q R : ∀ i, Bundle (Λ i)} {E' F' P' Q' R' : Bundle Λ'}

section

variable {A : c.BundleLimit D E E'} {B : c.BundleLimit D F F'} {C : c.BundleLimit D P P'}
  {K : c.BundleLimit D Q Q'} {M : c.BundleLimit D R R'} {e : ∀ i, Embedding (E i) (F i)}
  {e' e'' : Embedding E' F'} {t : ∀ i, Tensor (E i) (F i) (P i)} {t' : Tensor E' F' P'}

theorem EmbeddingLimit.refl : c.EmbeddingLimit A A (fun _ => .refl _) (.refl _) := ⟨id, id⟩

theorem EmbeddingLimit.trans {f f'} (h : c.EmbeddingLimit A B e e') (k : c.EmbeddingLimit B C f f') :
    c.EmbeddingLimit A C (fun i => (e i).trans (f i)) (e'.trans f') :=
  ⟨fun l => k.sub (h.sub l), fun l => k.lat (h.lat l)⟩

theorem EmbeddingLimit.eq {f} (h : c.EmbeddingLimit A B e e') (k : c.EmbeddingLimit A B f e'')
    (eq : ∀ᶠ i in c.filter, e i = f i) : e' = e'' := by
  ext X
  · obtain ⟨S, l⟩ := A.exists_family X
    exact (h.sub l).eq (k.sub l) (eq.mono fun i eq => by rw [eq])
  · obtain ⟨Y, l⟩ := A.lat_exists_family X
    exact (h.lat l).eq (k.lat l) (eq.mono fun i eq => by rw [eq])

theorem TensorLimit.swap (h : c.TensorLimit A B C t t') :
    c.TensorLimit B A C (fun i => (t i).swap) t'.swap := ⟨h.right, h.left, fun l m => h.lat m l⟩

theorem TensorLimit.map {f f'} (h : c.TensorLimit A B C t t') (k : c.EmbeddingLimit C K f f') :
    c.TensorLimit A B K (fun i => (t i).map (f i)) (t'.map f') :=
  ⟨fun l => k.sub (h.left l), fun l => k.sub (h.right l), fun l m => k.lat (h.lat l m)⟩

theorem TensorLimit.comap {f f' g g'} (h : c.TensorLimit A B C t t') (k : c.EmbeddingLimit K A f f')
    (k' : c.EmbeddingLimit M B g g') :
    c.TensorLimit K M C (fun i => (t i).comap (f i) (g i)) (t'.comap f' g') :=
  ⟨fun l => h.left (k.sub l), fun l => h.right (k'.sub l), fun l m => h.lat (k.lat l) (k'.lat m)⟩

end

namespace BundleLimit

section

variable [c.IsTame E] (A : c.BundleLimit D E E') (B : c.BundleLimit D F F') (C : c.BundleLimit D P P')

def embedding (e : ∀ i, Embedding (E i) (F i)) : Embedding E' F' := (c.exists_embeddingLimit A B e).choose

theorem embeddingLimit (e : ∀ i, Embedding (E i) (F i)) : c.EmbeddingLimit A B e (A.embedding B e) :=
  (c.exists_embeddingLimit A B e).choose_spec

variable [c.IsTame F]

def product (t : ∀ i, Tensor (E i) (F i) (P i)) : Tensor E' F' P' := (c.exists_tensorLimit A B C t).choose

theorem tensorLimit (t : ∀ i, Tensor (E i) (F i) (P i)) : c.TensorLimit A B C t (A.product B C t) :=
  (c.exists_tensorLimit A B C t).choose_spec

end

variable {G : ∀ i, Ground (Λ i)} (A : c.BundleLimit D (fun i => (G i).toBundle) E')

include A in
theorem exists_constants (n : ℕ) (pos : 0 < n) :
    ∃ k : BoundedLatticeHom (Submodule ℚ (Fin n → ℚ)) E'.Sub,
      ∀ V, val (k V) = (Module.finrank ℚ V : ℝ) / n ∧ (k V).DegGE 0 := by
  choose k val deg using fun i => (G i).exists_constants n pos
  have ge (V) : ∀ᶠ i in c.filter, (k i V).DegGE (0 * c.factor i) :=
    .of_forall fun i => by simpa using deg i V
  have l (V) := (HasLim.of_degGE (A := A) (ge V)).subLim
  exact ⟨{ toFun V := A.limSub fun i => k i V
           map_sup' V W := (l _).eq ((l V).sup (l W)) (by simp)
           map_inf' V W := (l _).eq ((l V).inf (l W)) (by simp)
           map_top' := by simp
           map_bot' := by simp },
    fun V => ⟨(l V).val_eq (.of_forall fun i => val i V), (l V).degGE (ge V)⟩⟩

@[reducible] def ground : Ground Λ' :=
  haveI r (f) := A.embeddingLimit A fun i => (G i).rename f
  haveI t := A.tensorLimit A A fun i => (G i).tensor
  { toBundle := E'
    isNeutral := A.isNeutral
    dim_eq := A.dim_eq (by simp)
    rename f := A.embedding A fun i => (G i).rename f
    rename_refl := (r _).eq .refl (by simp)
    rename_trans f g := (r _).eq ((r f).trans (r g)) (.of_forall fun i => (G i).rename_trans f g)
    tensor := A.product A A fun i => (G i).tensor
    left_eq := by
      ext X
      obtain ⟨S, l⟩ := A.exists_family X
      exact (t.left l).eq ((r _).sub l) (.of_forall fun i => by rw [Ground.left_eq])
    right_eq := by
      ext X
      obtain ⟨S, l⟩ := A.exists_family X
      exact (t.right l).eq ((r _).sub l) (.of_forall fun i => by rw [Ground.right_eq])
    lat_unit Y := by
      obtain ⟨_, l⟩ := A.lat_exists_family Y
      exact (t.lat l .o).eq ((r _).lat l) (.of_forall fun i => (G i).lat_unit _)
    lat_natural h₁ h₂ Y Z := by
      obtain ⟨_, l⟩ := A.lat_exists_family Y
      obtain ⟨_, m⟩ := A.lat_exists_family Z
      exact ((r _).lat (t.lat l m)).eq (t.lat ((r _).lat l) ((r _).lat m))
        (.of_forall fun i => (G i).lat_natural h₁ h₂ _ _)
    lat_comm h₁ h₂ Y Z := by
      obtain ⟨_, l⟩ := A.lat_exists_family Y
      obtain ⟨_, m⟩ := A.lat_exists_family Z
      exact ((r _).lat (t.lat l m)).eq (t.lat m l) (.of_forall fun i => (G i).lat_comm h₁ h₂ _ _)
    lat_assoc h₁ h₂ h₃ X Y Z := by
      obtain ⟨_, k⟩ := A.lat_exists_family X
      obtain ⟨_, l⟩ := A.lat_exists_family Y
      obtain ⟨_, m⟩ := A.lat_exists_family Z
      exact ((r _).lat (t.lat (t.lat k l) m)).eq (t.lat k (t.lat l m))
        (.of_forall fun i => (G i).lat_assoc h₁ h₂ h₃ _ _ _)
    exists_constants := A.exists_constants }

@[reducible] def groundLimit : c.GroundLimit D G A.ground :=
  ⟨A, fun _ => A.embeddingLimit A _, A.tensorLimit A A _⟩

end BundleLimit

variable (c Λ) in
def Depth : DepthSpace := (c.exists_depthLimit Λ).choose

variable (c Λ) in
def depthLimit : c.DepthLimit Λ (c.Depth Λ) := (c.exists_depthLimit Λ).choose_spec.some

namespace DepthLimit

variable (D) [c.IsTame E] [c.IsTame F] [c.IsTame P]

variable (E) in
def bundle : Bundle Λ' := (c.exists_bundleLimit D E).choose

variable (E) in
def bundleLimit : c.BundleLimit D E (D.bundle E) := (c.exists_bundleLimit D E).choose_spec.some

instance [∀ i, (E i).IsNeutral] : (D.bundle E).IsNeutral := (D.bundleLimit E).isNeutral

abbrev embedding (e : ∀ i, Embedding (E i) (F i)) : Embedding (D.bundle E) (D.bundle F) :=
  (D.bundleLimit E).embedding (D.bundleLimit F) e

theorem embeddingLimit (e : ∀ i, Embedding (E i) (F i)) :
    c.EmbeddingLimit (D.bundleLimit E) (D.bundleLimit F) e (D.embedding e) := BundleLimit.embeddingLimit ..

abbrev tensor (t : ∀ i, Tensor (E i) (F i) (P i)) : Tensor (D.bundle E) (D.bundle F) (D.bundle P) :=
  (D.bundleLimit E).product (D.bundleLimit F) (D.bundleLimit P) t

theorem tensorLimit (t : ∀ i, Tensor (E i) (F i) (P i)) :
    c.TensorLimit (D.bundleLimit E) (D.bundleLimit F) (D.bundleLimit P) t (D.tensor t) :=
  BundleLimit.tensorLimit ..

def ground (G : ∀ i, Ground (Λ i)) : Ground Λ' := (D.bundleLimit fun i => (G i).toBundle).ground

def groundLimit (G : ∀ i, Ground (Λ i)) : c.GroundLimit D G (D.ground G) := BundleLimit.groundLimit _

end DepthLimit

variable (c D) in
theorem exists_groundLimit (G : ∀ i, Ground (Λ i)) : ∃ G', Nonempty (c.GroundLimit D G G') :=
  ⟨_, ⟨D.groundLimit G⟩⟩

end FontaineMazurTheory.Scales
