import Gln.GaussianModel.SteinbergForms.Variety.Extension.GenericPoints
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Star
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {T T' : Frame Ω G P} {ψ : Cell G}

@[simps] def Frame.restrict (T : Frame Ω G P) (Q : SubMulAction G P) : Frame Ω G Q :=
  { T with
    K x := T.K x, on_K x := T.on_K x, K_zero x := T.K_zero x, K_sup x := T.K_sup x, K_smul g x := T.K_smul g x, exc_le x _ _ := T.exc_le x }

theorem Frame.exists_descent (T : Frame Ω G P) {N : SubField Ω} (s : N T.space) (k : ∀ x ψ, N (T.K x ψ)) : ∃ U : Frame N.lin G P, U.map N.incl = T := by
  obtain ⟨X, a⟩ := N.exists_incl s
  choose K b using fun x ψ => N.exists_incl (k x ψ)
  exact ⟨⟨X, K, _, _, _, T.width_pos, T.unit_pos, T.countable, N.incl.on_iff.1 (a ▸ T.on_space), fun x ψ => N.incl.on_iff.1 (b x ψ ▸ T.on_K x ψ),
    by rw [← N.incl.rk_eq, a, T.rk_space], fun x => N.incl.eq_iff.1 (by rw [a, b, T.K_zero]),
    fun x _ _ => N.incl.eq_iff.1 (by rw [N.incl.map_inf, b, b, b, T.K_sup]), fun _ _ _ => N.incl.eq_iff.1 (by rw [b, b, T.K_smul]),
    fun x _ _ l => by rw [← N.incl.excess_hom_eq, b, b]; exact T.exc_le x l⟩, Frame.ext a (funext₂ b) rfl rfl rfl⟩

namespace Variety
theorem Ground.Independent.frequently [Complete Ω] {S : Variety Ω G P} {F : S.Ground} {z : ℕ → P} (h : F.Independent z) :
    ∃ᶠ x in S.generic, x ∈ Set.range z := fun s => by
  obtain ⟨C, c⟩ := S.excess_special_le s
  obtain ⟨T, m, w⟩ := F.exists_frame (w := fun _ => |C| + 1) fun _ => by positivity
  obtain ⟨α, c, f, n⟩ := (c.and ((S.thin_fits (F.subset m)).and Cell.thin_ne_zero)).exists
  suffices b : ⨅ y ∉ {x | x ∉ Set.range z}, T.K y α ≤ ⊥ by
    have l := (excess_mono₃ le_rfl b).trans (c _ f.mem)
    rw [excess_bot₂, le_mul_iff_one_le_left T.rk_pos, one_le_div T.width_pos.least, w, Width.least_const] at l
    linarith [le_abs_self C]
  rw [← S.iInf_K_eq_bot f.mem n]
  refine le_iInf fun y => excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))
  let X (n) := (range n).inf fun j => T.K (z j) α
  obtain ⟨n, a⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ n, rk (X n)) p)
  have b := ciInf_le (f := fun n => rk (X n)) ⟨0, Set.forall_mem_range.2 fun _ => rk_nonneg _⟩ (n + 1)
  rw [show X (n + 1) = T.K (z n) α ⊓ X n by simp [X, range_add_one]] at b
  obtain ⟨F', l, g, o⟩ := h n
  have k := (Var.specialises ⟨F', _, g⟩ (fun _ : Unit => l.frames m) (fun _ => f) y).le_rk_inf ()
    (show F'.const (X n) from F'.const.finsetInf fun j u => o j (mem_range.1 u) T (l.frames m) α)
  refine (excess_mono₃ (show _ ≤ X n from Finset.le_inf fun j _ => iInf₂_le (z j) (by simp)) le_rfl).trans ?_
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm]; linarith [b.trans k, show rk (T.K y α ⊓ PartialFieldEmb.refl F'.const (X n)) = rk (T.K y α ⊓ X n) from rfl]

end Variety
end SteinbergForms
