import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.ConstantApproximation

noncomputable section

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Base

variable {G : HaarGroup} {A : Base G} {B C : A.Over} (f : B.Hom C) {X : Sys B.Ω} {K : B.Ω.Sub Unit} {ε Λ : ℝ}

theorem const_mem {ι : Type} [Finite ι] (X : A.k.Sub ι) : A.v.const (A.const X) := A.const_eq ▸ A.const.range_self X

theorem exists_const {ι : Type} [Finite ι] {X : A.Ω.Sub ι} (c : A.v.const X) : ∃ Y, A.const Y = X := by simpa [A.const_eq] using c

def ground : C.S.Ground := (C.ground.image C.bound_eq.ge).enlarge (C.const.comp f.emb).range ((PartialFieldEmb.range_le _).2 fun _ _ _ c => by
  obtain ⟨X, rfl⟩ := exists_const c
  rw [C.ground_const, ← f.comm]; exact (C.const.comp f.emb).range_self (B.base X)) (rich_top.image _)

theorem ground_le : (ground f).GroundLe C.v.toGround := ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ _ => const_mem _, C.frames_eq.ge⟩

def var : C.S.Var := ⟨ground f, C.v.pt, C.v.generic.anti (ground_le f)⟩

theorem field_var (k : B.v.field K) : (var f).field (f.fn.emb K) := by
  refine PartialFieldEmb.mem_of_adjoin f.fn.emb (fun _ c => ?_) (fun ⟨⟨T, m⟩, ψ⟩ => ?_) k
  · obtain ⟨X, rfl⟩ := exists_const c
    exact (var f).const_le ((SitedFieldEmbedding.range_apply _).2 ⟨X, (f.fn_const X).symm⟩)
  obtain ⟨T, a, rfl⟩ := B.frames_eq.le m
  convert (var f).field_K ⟨T, a, rfl⟩ ψ using 1
  exact f.fn_K a ψ

theorem hull_sys (x : X.Over B.v.const B.v.field) (l : 0 ≤ Λ) : (f.sys X).hull C.v.const Λ = X.hull B.v.const Λ := by
  have onto (K' : C.Ω.Sub Unit) : (var f).const K' ↔ ∃ K, B.v.const K ∧ f.fn.emb K = K' := (SitedFieldEmbedding.range_apply _).trans (by simp [B.const_eq])
  rw [(var f).hull_eq (ground_le f) C.v.generic (x.map _ B.v.const_le (fun K k => (onto _).2 ⟨K, k, rfl⟩) fun _ => field_var f) l,
    Sys.hull_map _ B.v.const_le onto x]

theorem exists_imitation (k : B.v.field K) {U : Set Site} (c : U.Countable) (e : 0 < ε) :
    ∃ D, ∀ X, On U X → |exc (f.emb D) X - exc (f.fn.emb K) (C.const X)| ≤ ε := by
  obtain ⟨R, _, -, d, m, h⟩ := (var f).exists_imitation (ground_le f) C.v.generic (field_var f k) c e
  obtain ⟨D, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 m
  exact ⟨D, fun X o => by simpa using h _ (const_mem X) (C.const.on (On.mono o d.subset_compl_left))⟩

theorem sys_pad {T} (m : T ∈ A.v.frames) (α) : f.sys (B.v.pad (B.ground.frame T) α) = C.v.pad (C.ground.frame T) α := by
  have z := f.fn_K m 0
  simp only [Frame.K_zero] at z
  exact (Sys.map_sys _ (B.v.const_le (B.v.const_space (B.ground.mem m))) (B.v.field_K (B.ground.mem m) α)).trans congr(sys $z $(f.fn_K m α))

theorem eventually_pads {η} {Q : Sys B.Ω × ℝ → Prop} : (∀ᶠ p in B.V.pads η, Q p) ↔
    ∀ T ∈ A.v.frames, T.width = η → ∀ᶠ α in thin G, Q (B.v.pad (B.ground.frame T) α, 1 / α.area) := by
  simp +contextual [B.v.tower.eventually_pads, B.frames_eq, B.ground.width_eq, Level.thin_bot]

theorem map_pads (η) : (B.V.pads η).map (fun p => (f.sys p.1, p.2)) = C.V.pads η :=
  Filter.ext' fun Q => by simp +contextual only [eventually_map, eventually_pads, sys_pad]

end SteinbergRankThree.Descent.Ultra
