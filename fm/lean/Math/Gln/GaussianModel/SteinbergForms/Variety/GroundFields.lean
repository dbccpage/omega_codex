import Gln.GaussianModel.SteinbergForms.Variety.Defs
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.Specialisation
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {ι : Type} [Finite ι]

def Frame.block (T : ι → Frame Ω G P) (ψ : ι → Cell G) (x : P) : Ω.Sub (ι × Unit) := pi fun i => (T i).K x (ψ i)

def Frame.diagonals (T₀ : Frame Ω G P) (T : ι → Frame Ω G P) (ψ : ι → Cell G) : Ω.Sub (ι × Unit) := pi fun i => T₀.D (T i) (ψ i)

variable (G) in
@[ext] structure Scaling where
  scale : Width
  aut : G ≃ₜ* G
  scale_pos : scale.Pos
  preserving : MeasurePreserving aut

instance : One (Scaling G) := ⟨1, .refl _, fun _ => one_pos, .id _⟩

def Scaling.app (τ : Scaling G) (ψ : Cell G) : Cell G := ψ.comap τ.aut.symm.toHomeomorph τ.scale⁻¹ fun i => inv_pos.2 (τ.scale_pos i)

@[simp] theorem Scaling.mem_app (τ : Scaling G) (ψ : Cell G) (u a) : (u, a) ∈ τ.app ψ ↔ (τ.aut.symm u, a / τ.scale) ∈ ψ := .rfl

@[simp] theorem Scaling.one_scale : (1 : Scaling G).scale = 1 := rfl

@[simp] theorem Scaling.one_aut (g) : (1 : Scaling G).aut g = g := rfl

@[simp] theorem Scaling.one_app (ψ : Cell G) : (1 : Scaling G).app ψ = ψ := by ext; rw [mem_app, one_scale, div_one]; rfl

namespace Variety
variable (S : Variety Ω G P)

def generic : Filter P := ⨅ (n : ℕ) (T : Fin n → Frame Ω G P) (ψ : Fin n → Cell G) (_ : ∀ i, S.Fits (T i) (ψ i)) (X) (ε > (0 : ℝ)),
  𝓟 {x | ∀ y, exc (Frame.block T ψ y) X ≤ exc (Frame.block T ψ x) X + ε}

structure Ground where
  const : SubField Ω
  frames : Set (Frame Ω G P)
  rich : const.Rich
  subset : frames ⊆ S.frames
  exists_frame {w : Width} : w.Pos → ∃ T ∈ frames, T.width = w
  translate_mem {T} : T ∈ frames → ∀ g, T.translate g ∈ frames
  move_mem {T} : T ∈ frames → ∀ g, T.move g ∈ frames
  const_space {T} : T ∈ frames → const T.space
  const_D {T T' ψ} : T ∈ frames → T' ∈ frames → Disjoint T.sites T'.sites → S.Fits T ψ → S.Fits T' ψ → const (T.D T' ψ)

@[simps] def ground [IsRich Ω] : S.Ground :=
  ⟨⊤, S.frames, rich_top, le_rfl, S.exists_frame, S.translate_mem, S.move_mem, fun _ => trivial, fun _ _ _ _ _ => trivial⟩

variable {S} {S' : Variety Ω' G P'}

namespace Ground
variable (F : S.Ground)

@[simps const frames] def enlarge (N : SubField Ω) (l : F.const ≤ N) (r : N.Rich) : S.Ground :=
  { F with const := N, rich := r, const_space m := l (F.const_space m), const_D m n d a b := l (F.const_D m n d a b) }

structure GroundFieldLe (F F' : S.Ground) : Prop where
  const : F.const ≤ F'.const
  frames : F.frames ⊆ F'.frames

def Rational (x : P) : Prop := ∀ T ∈ F.frames, ∀ ψ, F.const (T.K x ψ)

def adjoin (x : P) : SubField Ω := F.const.adjoin fun p : F.frames × Cell G => p.1.1.K x p.2

def Generic (x : P) : Prop := ∀ (ι : Type) [Finite ι] (T : ι → Frame Ω G P) (ψ X), (∀ i, T i ∈ F.frames) → F.const X →
  Tendsto (fun y => exc (Frame.block T ψ y) X) S.generic (𝓝 (exc (Frame.block T ψ x) X))

structure Hom (F : S.Ground) (F' : S'.Ground) (τ : Scaling G := 1) where
  emb : PartialFieldEmb F.const Ω'
  frame : Frame Ω G P → Frame Ω' G P'
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : F.const X → F'.const (emb X)
  mem {T} : T ∈ F.frames → frame T ∈ F'.frames
  width_eq {T} : T ∈ F.frames → (frame T).width = τ.scale * T.width
  sites_eq {T} : T ∈ F.frames → (frame T).sites = T.sites
  frame_translate {T} : T ∈ F.frames → ∀ g, frame (T.translate g) = (frame T).translate (τ.aut g)
  frame_move {T} : T ∈ F.frames → ∀ g, frame (T.move g) = (frame T).move g
  map_space {T} : T ∈ F.frames → emb T.space = (frame T).space
  map_D {T T' ψ} : T ∈ F.frames → T' ∈ F.frames → Disjoint T.sites T'.sites → S.Fits T ψ → S.Fits T' ψ →
    emb (T.D T' ψ) = (frame T).D (frame T') (τ.app ψ)

end Ground

variable (S) in
structure Var extends S.Ground where
  pt : P
  generic : toGround.Generic pt

namespace Var
variable (v : S.Var)

def field : SubField Ω := v.adjoin v.pt

end Var

variable (S S') in
structure Ext where
  emb : SitedFieldEmbedding Ω Ω'
  pt : P →[G] P'
  frame : Frame Ω G P → Frame Ω' G P'
  bound_eq : S'.bound = S.bound
  nhd_eq : S'.nhd = S.nhd
  mem {T} : T ∈ S.frames → frame T ∈ S'.frames
  width_eq {T} : T ∈ S.frames → (frame T).width = T.width
  sites_eq {T} : T ∈ S.frames → (frame T).sites = T.sites
  frame_translate {T} : T ∈ S.frames → ∀ g, frame (T.translate g) = (frame T).translate g
  frame_move {T} : T ∈ S.frames → ∀ g, frame (T.move g) = (frame T).move g
  space_eq {T} : T ∈ S.frames → (frame T).space = emb T.space
  K_eq {T} : T ∈ S.frames → ∀ x ψ, (frame T).K (pt x) ψ = emb (T.K x ψ)
  D_eq {T T'} : T ∈ S.frames → T' ∈ S.frames → Disjoint T.sites T'.sites → ∀ ψ, (frame T).D (frame T') ψ = emb (T.D T' ψ)

end Variety
end SteinbergForms
