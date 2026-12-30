import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergForms.Variety.Frames
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {T : Frame Ω G P} {α : Cell G}

def pad (T : Frame Ω G P) (α : Cell G) : Sys Ω := sys T.space (T.K v.pt α)

@[simp] theorem pad_move (T : Frame Ω G P) (g α) : v.pad (T.move g) α = v.pad T α := sys_perm ..

@[simp] theorem pad_translate (T : Frame Ω G P) (g : G) (α : Cell G) : v.pad (T.translate g) α = v.pad T (g • α) := rfl

@[simp] theorem size_pad (T : Frame Ω G P) (α) : (v.pad T α).size = T.unit * G.vol T.width := (Sys.size_sys ..).trans T.rk_space

theorem rank_pad (f : S.Fits T α) : (v.pad T α).rank = T.unit * α.area := (Sys.rank_sys ..).trans (S.exc_K f _)

theorem over_pad_of {F : SubField Ω} (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (k : F (T.K v.pt α)) : (v.pad T α).Over v.const F :=
  Sys.over_sys.2 ⟨v.const_space m, k, S.exc_K f _ ▸ mul_pos T.unit_pos (Cell.area_pos.2 z)⟩

theorem over_pad (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) : (v.pad T α).Over v.const v.field :=
  v.over_pad_of m f z (v.const.adjoin_self (fun p : v.frames × Cell G => p.1.1.K v.pt p.2) (⟨T, m⟩, α))

structure Leaves {ι : Type} (L : ι → Frame Ω G P) (α : ι → Cell G) : Prop where
  mem (i) : L i ∈ v.frames
  fits (i) : S.Fits (L i) (α i)
  ne_zero (i) : α i ≠ 0

def HasWidth (X : Sys Ω) (w : Width) : Prop := ∃ (ι : Type) (_ : Fintype ι) (L : _) (α : ι → Cell G),
  v.Leaves L α ∧ ∑ i, ((L i).width + 2 * S.bound • (α i).peak) ≤ w ∧ ∏ i, v.pad (L i) (α i) = X

variable {v} {X Y : Sys Ω} {w w' : Width}

theorem Leaves.width {ι : Type} [Fintype ι] {L} {α : ι → Cell G} (s : v.Leaves L α) :
    v.HasWidth (∏ i, v.pad (L i) (α i)) (∑ i, ((L i).width + 2 * S.bound • (α i).peak)) := ⟨ι, _, L, α, s, le_rfl, rfl⟩

theorem width_pad (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) : v.HasWidth (v.pad T α) (T.width + 2 * S.bound • α.peak) := by
  simpa using Leaves.width (v := v) (ι := Unit) ⟨fun _ => m, fun _ => f, fun _ => z⟩

namespace HasWidth

theorem one : v.HasWidth 1 0 := ⟨Empty, inferInstance, nofun, nofun, ⟨nofun, nofun, nofun⟩, by simp, by simp⟩

variable (h : v.HasWidth X w)
include h

theorem «over» : X.Over v.const v.field :=
  let ⟨_, _, _, _, s, _, e⟩ := h; e ▸ .prod fun i _ => v.over_pad (s.mem i) (s.fits i) (s.ne_zero i)

theorem nonneg : 0 ≤ w := let ⟨_, _, L, α, _, l, _⟩ := h
  le_trans (sum_nonneg fun i _ => add_nonneg (L i).width_pos.le (mul_nonneg zero_le_two (smul_nonneg S.bound_pos.le (α i).peak_nonneg))) l

theorem mono (l : w ≤ w') : v.HasWidth X w' := let ⟨ι, _, L, α, s, k, e⟩ := h; ⟨ι, _, L, α, s, k.trans l, e⟩

theorem mul (k : v.HasWidth Y w') : v.HasWidth (X * Y) (w + w') := by
  obtain ⟨ι, _, L, α, s, l, rfl⟩ := h
  obtain ⟨κ, _, M, β, t, k, rfl⟩ := k
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim L M, Sum.elim α β, ⟨(Sum.rec s.1 t.1 ·), (Sum.rec s.2 t.2 ·), (Sum.rec s.3 t.3 ·)⟩,
    (Fintype.sum_sum_type _).trans_le (add_le_add l k), Fintype.prod_sum_type _⟩

theorem pow (n : ℕ) : v.HasWidth (X ^ n) (n * w) := by
  induction n with
  | zero => simpa using one
  | succ n i => simpa [pow_succ, add_mul] using i.mul h

end HasWidth
end SteinbergForms.Variety.Var
