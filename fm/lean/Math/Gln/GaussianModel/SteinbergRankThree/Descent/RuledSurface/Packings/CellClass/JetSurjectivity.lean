import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs

noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Finset
variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T : Frame Ω G P} {ψ : Profile G} {z : ℕ → P} {Y : Ω.Sub Unit}

theorem excess_single_block (T : Frame Ω G P) (ψ x) (Y : Ω.Sub Unit) :
    exc (Frame.block (fun _ : Unit => T) (fun _ => ψ) x) (Y.comap (.sumFst Unit)) = rk (T.K x ψ) - rk (T.K x ψ ⊓ Y) := by
  rw [Generation.excess_comap₇, Frame.block, map_sumFst_pi, sup_const univ_nonempty, excess_eq_rank_sub_rank_inf₂]

variable [Complete Ω] {S : Surface Ω G P} {F : S.Ground} [p : F.Pointed]

namespace Ground.Independent
variable (i : F.Independent z)
include i

theorem rk_inf_le (m : T ∈ F.frames) (f : S.Fits T ψ) {n : ℕ} (x : Fin n → P) (c : F.const Y) :
    rk (Y ⊓ (range n).inf fun j => T.K (z j) ψ) ≤ rk (Y ⊓ univ.inf fun j => T.K (x j) ψ) := by
  induction n generalizing Y with
  | zero => simp
  | succ n h =>
    refine le_of_forall_pos_le_add fun ε e => ?_
    set X := (Y ⊓ univ.inf fun j : Fin n => T.K (x j.succ) ψ) with hX
    obtain ⟨y, r, near⟩ := (p.out.and_eventually ((S.tendsto_excess₂ (fun _ : Unit => f) (X.comap (.sumFst Unit))).eventually_const_lt
      ((sub_lt_self _ e).trans_le (le_ciSup ⟨_, Set.forall_mem_range.2 fun _ => excess_mono₃ le_top le_rfl⟩ (x 0))))).exists
    obtain ⟨F', l, g, old⟩ := i n
    have a := g.excess_block_le (fun _ : Unit => l.frames m) (fun _ => f) (Class.comap (f := .sumFst Unit) _ (F'.const.inf (l.const c)
      (inf_induction (s := range n) (Class.top _) (fun _ a _ b => Class.inf _ a b) fun j k => old j (mem_range.1 k) T (l.frames m) ψ))) y
    have b := h (fun j => x j.succ) (F.const.inf (r T m ψ) c)
    simp only [excess_single_block, S.rk_K f, inf_assoc, hX] at a b near
    rw [range_add_one, inf_insert, Fin.univ_succ, inf_cons, inf_map, inf_left_comm Y, inf_left_comm Y]
    simp only [Function.comp_def, Function.Embedding.coeFn_mk]
    linarith

theorem exists_spanning (s : tsupport ψ ⊆ S.nhd) : ∃ δ > 0, ∀ᶠ w in atTop, ∀ T ∈ F.frames, T.width = w → ∀ n : ℕ, n < δ * w ^ 2 →
    T.space ≤ T.K (z n) ψ ⊔ T.space ⊓ (range n).inf fun j => T.K (z j) ψ := by
  obtain ⟨δ, d, w, h⟩ := S.exists_grid s
  refine ⟨δ, d, ?_⟩
  filter_upwards [eventually_ge_atTop w, eventually_ge_atTop (S.bound * ψ.peak)]
  rintro _ a b T m rfl n l
  obtain ⟨k, x, le, h⟩ := h T (F.subset m) a
  have c := i.rk_inf_le m ⟨F.subset m, s, b⟩ x (F.const_space m)
  let I n := T.space ⊓ (range n).inf fun j => T.K (z j) ψ
  have step n : exc T.space (T.K (z n) ψ ⊔ I n) ≤ T.unit * ψ.area - rk (I n) + rk (I (n + 1)) := by
    grw [Hulls.exc_sup_eq_sub_of_le inf_le_left, T.excess_space_le₂, excess_eq_rank_sub_rank_inf₂, show I (n + 1) = I n ⊓ T.K (z n) ψ by simp only [I, range_add_one, inf_insert]; ac_rfl]
    simp only [I]; linarith
  have mono : Monotone fun n : ℕ => rk (I n) + T.unit * (n * ψ.area) := monotone_nat_of_le_succ fun n => by
    push_cast; linarith [(exc_nonneg ..).trans (step n)]
  have lo := mono n.zero_le; have hi := mono (Nat.add_one_le_of_lt (Nat.cast_lt.1 (l.trans_le le)))
  replace step := step n
  rw [excess_eq_rank_sub_rank_inf₂] at h
  simp only [I, range_zero, inf_empty, inf_top_eq, Nat.cast_zero, Nat.cast_succ] at lo hi step
  exact excess_eq_zero₂.1 (le_antisymm (by linarith) (exc_nonneg ..))

end Ground.Independent
end SteinbergRankThree.Surface
