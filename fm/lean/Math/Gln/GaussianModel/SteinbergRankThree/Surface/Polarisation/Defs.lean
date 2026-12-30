import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T : Frame Ω G P} {α : Profile G} {U : Level G}

def pad (T : Frame Ω G P) (α : Profile G) : Sys Ω := sys T.space (T.K v.pt α)

@[simp] theorem pad_move (T : Frame Ω G P) (g α) : v.pad (T.move g) α = v.pad T α := sys_perm ..

@[simp] theorem pad_translate (T : Frame Ω G P) (g : G) (α : Profile G) : v.pad (T.translate g) α = v.pad T (g • α) := rfl

@[simp] theorem size_pad (T : Frame Ω G P) (α) : (v.pad T α).size = T.unit * T.width ^ 2 := (Sys.size_sys ..).trans T.rk_space

theorem rank_pad (f : S.Fits T α) : (v.pad T α).rank = T.unit * α.area := (Sys.rank_sys ..).trans (S.exc_K f _)

theorem over_pad_of {F : SubField Ω} (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (k : F (T.K v.pt α)) : (v.pad T α).Over v.const F :=
  Sys.over_sys.2 ⟨v.const_space m, k, S.exc_K f _ ▸ mul_pos T.unit_pos (Divisor.area_pos.2 z)⟩

theorem over_pad (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) : (v.pad T α).Over v.const v.field :=
  v.over_pad_of m f z (v.const.adjoin_self (fun p : v.frames × Profile G => p.1.1.K v.pt p.2) (⟨T, m⟩, α))

theorem over_pad_at (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (u : U.Fixes α) : (v.pad T α).Over v.const (v.fieldAt U) :=
  v.over_pad_of m f z (v.const.adjoin_self (fun p : v.frames × {ψ : Profile G // U.Fixes ψ} => p.1.1.K v.pt p.2.1) (⟨T, m⟩, ⟨α, u⟩))

structure Leaves {ι : Type} (U : Level G) (L : ι → Frame Ω G P) (α : ι → Profile G) : Prop where
  mem (i) : L i ∈ v.frames
  fits (i) : S.Fits (L i) (α i)
  fixes (i) : U.Fixes (α i)
  ne_zero (i) : α i ≠ 0

def Width (U : Level G) (X : Sys Ω) (w : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (L : _) (α : ι → Profile G),
  v.Leaves U L α ∧ ∑ i, ((L i).width + 2 * S.bound * (α i).peak) ≤ w ∧ ∏ i, v.pad (L i) (α i) = X

variable {v} {X Y : Sys Ω} {w w' : ℝ}

theorem Leaves.width {ι : Type} [Fintype ι] {L} {α : ι → Profile G} (s : v.Leaves U L α) :
    v.Width U (∏ i, v.pad (L i) (α i)) (∑ i, ((L i).width + 2 * S.bound * (α i).peak)) := ⟨ι, _, L, α, s, le_rfl, rfl⟩

theorem width_pad (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (u : U.Fixes α) : v.Width U (v.pad T α) (T.width + 2 * S.bound * α.peak) := by
  simpa using Leaves.width (v := v) (ι := Unit) ⟨fun _ => m, fun _ => f, fun _ => u, fun _ => z⟩

namespace Width

theorem one : v.Width U 1 0 := ⟨Empty, inferInstance, nofun, nofun, ⟨nofun, nofun, nofun, nofun⟩, by simp, by simp⟩

variable (h : v.Width U X w)
include h

theorem «over» : X.Over v.const (v.fieldAt U) :=
  let ⟨_, _, _, _, s, _, e⟩ := h; e ▸ .prod fun i _ => v.over_pad_at (s.mem i) (s.fits i) (s.ne_zero i) (s.fixes i)

theorem nonneg : 0 ≤ w := let ⟨_, _, L, α, _, l, _⟩ := h
  le_trans (sum_nonneg fun i _ => by have := (L i).width_pos; have := (α i).peak_nonneg; have := S.bound_pos; positivity) l

theorem mono (l : w ≤ w') : v.Width U X w' := let ⟨ι, _, L, α, s, k, e⟩ := h; ⟨ι, _, L, α, s, k.trans l, e⟩

theorem mul (k : v.Width U Y w') : v.Width U (X * Y) (w + w') := by
  obtain ⟨ι, _, L, α, s, l, rfl⟩ := h
  obtain ⟨κ, _, M, β, t, k, rfl⟩ := k
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim L M, Sum.elim α β, ⟨(Sum.rec s.1 t.1 ·), (Sum.rec s.2 t.2 ·), (Sum.rec s.3 t.3 ·), (Sum.rec s.4 t.4 ·)⟩,
    (Fintype.sum_sum_type _).trans_le (add_le_add l k), Fintype.prod_sum_type _⟩

theorem pow (n : ℕ) : v.Width U (X ^ n) (n * w) := by
  induction n with
  | zero => simpa using one
  | succ n i => simpa [pow_succ, add_mul] using i.mul h

end Width
end SteinbergRankThree.Surface.Var
