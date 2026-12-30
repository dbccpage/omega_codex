import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.RationalPoints
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.GroundFieldComparison

noncomputable section

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass

variable {G : HaarGroup} {A : Base G} {B C E : A.Over} {k : Lin} [Tensor k] [Complete k] [IsRich k] {I ι : Type} [Finite ι]

variable (A) in
structure Change (j : SitedFieldEmbedding A.k k) where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  P : Type
  [action : MulAction G P]
  S : Surface Ω G P
  v : S.Var
  [pointed : v.Pointed]
  connected : v.Connected
  const : SitedFieldEmbedding k Ω
  const_eq : v.const = const.range
  ground : A.v.toGround.Hom v.toGround
  ground_const {ι : Type} [Finite ι] (X : A.k.Sub ι) : ground.emb (A.const X) = const (j X)
  frames_eq : v.frames = ground.frame '' A.v.frames
  bound_eq : S.bound = A.S.bound
  nhd_eq : S.nhd = A.S.nhd
  rational : ∃ᶠ x in S.generic, ∀ T ∈ v.frames, ∀ ψ, (const.comp j).range (T.K x ψ)

attribute [instance] Change.tensor Change.complete Change.rich Change.action Change.pointed

theorem nonempty_change (j : SitedFieldEmbedding A.k k) : Nonempty (A.Change j) := by
  obtain ⟨Ω, _, _, _, P, _, S, i, v, f, h, c, all, r, e⟩ := A.v.exists_pointed A.connected ((A.const.transfer j).restrict A.const_eq.le)
  have := h.pointed A.pointed
  exact ⟨⟨Ω, P, S, v, Surface.Ground.connected_of_eq all, i, c, f, fun X =>
    (e (A.const_eq.ge (A.const.range_self X))).trans congr(i (j $A.const.invOn_apply)), h.frames_eq, h.bound_eq, h.nhd_eq,
    r.mono fun _ r T m ψ => have ⟨_, _, x⟩ := r T m ψ; ⟨_, trivial, x⟩⟩⟩

variable (A) in
@[irreducible] def change (j : SitedFieldEmbedding A.k k) : A.Change j := (nonempty_change j).some

variable (A) in
abbrev extend (j : SitedFieldEmbedding A.k k) : A.Over where
  k := k
  Ω := (A.change j).Ω
  P := (A.change j).P
  S := (A.change j).S
  v := (A.change j).v
  connected := (A.change j).connected
  const := (A.change j).const
  const_eq := (A.change j).const_eq
  base := j
  ground := (A.change j).ground
  ground_const := (A.change j).ground_const
  frames_eq := (A.change j).frames_eq
  bound_eq := (A.change j).bound_eq
  nhd_eq := (A.change j).nhd_eq

namespace Over

variable (B)

abbrev map (j : SitedFieldEmbedding B.k k) : A.Over := A.extend (j.comp B.base)
abbrev toMap (j : SitedFieldEmbedding B.k k) : B.Hom (B.map j) := ⟨j, rfl⟩
abbrev upow (𝒰 : Ultrafilter I) : A.Over := B.map (udiag 𝒰 B.k)
abbrev diag (𝒰 : Ultrafilter I) : B.Hom (B.upow 𝒰) := B.toMap _

namespace Hom

variable {B} (f : B.Hom C)

@[simps] def upow (𝒰 : Ultrafilter I) : (B.upow 𝒰).Hom (C.upow 𝒰) :=
  ⟨f.emb.upow 𝒰, show ((f.emb.upow 𝒰).comp (udiag 𝒰 B.k)).comp B.base = (udiag 𝒰 C.k).comp C.base by
    rw [← f.comm, show (f.emb.upow 𝒰).comp (udiag 𝒰 B.k) = (udiag 𝒰 C.k).comp f.emb by simp]; rfl⟩

theorem exists_map : ∃ φ : B.v.Map C.v, (∀ (ι : Type) [Finite ι] (X : B.k.Sub ι), φ.emb (B.const X) = C.const (f.emb X)) ∧
    ∀ T ∈ A.v.frames, ∀ ψ, φ.emb ((B.ground.frame T).K B.v.pt ψ) = (C.ground.frame T).K C.v.pt ψ := by
  let σ := (B.const.transfer (C.const.comp f.emb)).restrict B.const_eq.le
  have e {ι : Type} [Finite ι] (X : B.k.Sub ι) : σ (B.const X) = C.const (f.emb X) := B.const.transfer_apply (C.const.comp f.emb)
  obtain ⟨h, emb, frame⟩ := B.ground.exists_between C.ground B.bound_eq B.nhd_eq B.frames_eq σ
    (fun c => by obtain ⟨X, -, rfl⟩ := B.const_eq.le c; exact C.const_eq.ge ⟨_, trivial, (e X).symm⟩)
    (fun c => by
      obtain ⟨X, -, rfl⟩ := A.const_eq.le c
      exact congr(σ $(B.ground_const X)).trans (((e _).trans congr(C.const ($f.comm X))).trans (C.ground_const X).symm))
  refine ⟨.ofHom h (C.bound_eq.trans B.bound_eq.symm).le, fun _ _ X => ?_, fun T m ψ => ?_⟩
  · rw [Surface.Var.Map.ofHom_const _ _ (B.const_eq.ge (B.const.range_self X)), emb, e]
  · rw [Surface.Var.Map.ofHom_K _ _ (B.ground.mem m), frame T m, Scaling.one_app]

@[irreducible] def fn : B.v.Map C.v := f.exists_map.choose

@[simp] theorem fn_const (X : B.k.Sub ι) : f.fn.emb (B.const X) = C.const (f.emb X) := by rw [fn]; exact f.exists_map.choose_spec.1 ι X

theorem fn_K {T} (m : T ∈ A.v.frames) (ψ) : f.fn.emb ((B.ground.frame T).K B.v.pt ψ) = (C.ground.frame T).K C.v.pt ψ := by
  rw [fn]; exact f.exists_map.choose_spec.2 T m ψ

abbrev sys (X : Sys B.Ω) : Sys C.Ω := X.map f.fn.emb.toPPoint

end Hom
end Over
end SteinbergRankThree.Descent.Base
