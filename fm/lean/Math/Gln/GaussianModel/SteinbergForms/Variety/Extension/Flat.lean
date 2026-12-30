import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Flatness
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SubField

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P]

export SteinbergRankThree (FlatOver)

theorem Variety.Var.flatOver {S : Variety Ω G P} (v : S.Var) : FlatOver v.const v.field := by
  choose W m w using fun n : ℕ => v.exists_frame (w := fun _ => n + 1) fun _ => by positivity
  have cancel (n) := v.rich.exists_cancel (le_baseConstantPart v.const.toClass.bot) (v.const_space (m n)) (W n).space_ne_bot.bot_lt (W n).countable (Class.bot _)
    (W n).on_space Set.countable_empty
  choose q k _ using cancel
  let R := ⋃ n, (W n).sites ∪ (q n).new
  have r : R.Countable := Set.countable_iUnion fun n => (W n).countable.union (q n).countable
  have sub (n) : (W n).sites ∪ (q n).new ⊆ R := Set.subset_iUnion_of_subset n le_rfl
  let J := {p : v.Tiny .univ 0 // Disjoint R p.T.sites}
  have e : v.field = v.const.adjoin fun p : J => p.1.T.K v.pt p.1.ψ := by
    refine le_antisymm (v.field_le_of_fits (le_adjoin _ _) univ_mem fun T m ψ f s => ?_) (adjoin_le.2 ⟨v.const_le, fun p => v.field_K p.1.mem _⟩)
    obtain ⟨g, d⟩ := Site.exists_disjoint T.countable r
    exact (perm_iff g).1 (adjoin_self _ (fun p : J => p.1.T.K v.pt p.1.ψ) ⟨⟨_, ψ, v.move_mem m g, f.move g, s, by simpa using T.width_pos.le⟩, d⟩)
  rw [e]
  classical
  refine .of_tendsto (B := fun n p => if S.Fits (W n) p.1.ψ then (q n).down ((W n).D p.1.T p.1.ψ) else ⊤) r (·.1.T.countable) (·.2)
    (fun _ => Frame.on_K ..) (fun n p => ?_) fun l p g X fix c o => ?_
  · split_ifs with f
    · exact ⟨(k n).down (Class.bot _) (v.const_D (m n) p.1.mem (p.2.mono_left (Set.subset_union_left.trans (sub n))) f p.1.fits),
        On.mono ((q n).on_down (Frame.on_D ..)) (by have := sub n; grind)⟩
    · simp
  let T (i) := (g i).1.T.move (p i); let ψ (i) := (g i).1.ψ
  have f (i) : S.Fits (T i) (ψ i) := (g i).1.fits.move _
  have d (i) : Disjoint R (T i).sites := Site.image_of_fix (fix i) ▸ (Set.disjoint_image_iff (p i).injective).2 (g i).2
  obtain ⟨C, h⟩ := S.rk_diagonals_inf fun i => (f i).toWide
  have sub' (n) := Set.union_subset_iff.1 (sub n)
  replace h (n) := h _ (v.subset (m n)) (fun i => (d i).mono_left (sub' n).1) X (On.mono o (Set.compl_subset_compl.2 (sub' n).1))
  have i : ⨅ x, rk (Frame.block T ψ x ⊓ X) = rk (Frame.block T ψ v.pt ⊓ X) := IsLeast.csInf_eq
    ⟨⟨_, rfl⟩, Set.forall_mem_range.2 (v.rk_block_inf_le (fun i => v.move_mem (g i).1.mem _) (fun i => (f i).toWide) c)⟩
  simp only [i, w, Width.least_const] at h
  have t := (squeeze_zero (h · |>.1) (h · |>.2) (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_sub
    (rk (Frame.block T ψ v.pt ⊓ X))
  simp only [sub_sub_cancel, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖S.bound • (ψ i).peak‖] with n b
  have a (i) : S.Fits (W n) (g i).1.ψ := ⟨v.subset (m n), (f i).small, fun k => (Width.le_norm _ k).trans ((b i).trans (by simp [w]))⟩
  have u : (pi fun i => perm (p i) ((q n).down ((W n).D (g i).1.T (g i).1.ψ))) = (q n).down ((W n).diagonals T ψ) := by
    simp only [(q n).perm_down fun s h => fix _ s (sub n h), ← Frame.D_move, (W n).move_eq_self fun s h => fix _ s ((sub' n).1 h)]
    ext; simpa [Cancel.mem_down, Frame.diagonals, mem_pi] using forall_comm
  have le : (W n).diagonals T ψ ≤ (W n).space.pow _ := fun z a => mem_pow.2 fun i => (W n).D_le_left _ _ (mem_pi.1 a i.1)
  have off : On (q n).newᶜ ((W n).diagonals T ψ ⊓ X) := Class.inf _
    (Class.pi _ fun i => On.compl (Frame.on_D ..) ((q n).disjoint.symm.union_right ((d i).mono_left (sub' n).2)))
    (On.mono o (Set.compl_subset_compl.2 (sub' n).2))
  simp [a, u, ← (q n).down_inf_off (On.mono o (Set.compl_subset_compl.2 (sub n))), (q n).rk_down off, inf_eq_left.2 (inf_le_of_left_le le)]

end SteinbergForms
