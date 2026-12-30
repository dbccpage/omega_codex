import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Roots
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SingleFactor.Radius

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Family Filter Topology Numbers Flat

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

theorem _root_.SteinbergRankThree.Hodge.Family.Filled.eventually_le_excess {V : Variety Ω} {𝓕 : Family V} {κ ω : ℕ → ℝ} {N A B C : ℕ → Ω.Sub Unit} {c : ℝ}
    (h : 𝓕.Filled κ ω N A) (t : 𝓕.Tempered κ N A) (p : ∀ n, 0 < ω n) (b : ∀ n, V.field (B n)) (l : ∀ n, A n ≤ B n) (k : ∀ n, V.const (C n))
    (z : 𝓕.Little κ fun n => exc (N n ⊓ C n) (B n)) (lt : c < 𝓕.dimOf κ N B) : ∀ᶠ n in 𝓕.𝒰, c * (ω n * κ n) ≤ exc (N n) (C n) := by
  have f : Carries V (fun _ => 1) N A N B := ⟨fun _ => .one, by simp, by simpa using l⟩
  have i := t.inside.inf k
  have le := t.dimOf_image_add_le .one (by simpa using t.image f.const b fun n => by simpa using inf_le_right.trans (l n)) f t.inside i (by simpa using z)
  simp only [Lin.Map.image_one] at le
  filter_upwards [h.little_dim_sub_excess t (.of_forall p) i _ (sub_pos.2 lt)] with n h
  rw [Pi.inf_apply, Hulls.excess_self_inf₃, Pi.mul_apply] at h
  linarith [mul_le_mul_of_nonneg_right le (mul_pos (p n) (t.pos n)).le]

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {β ψ : Profile G}

noncomputable def Root.single (r : Root Ω G P) (T : Frame Ω G P) (u : ℝ) (β : Profile G) : ℝ :=
  exc (T.space ⊓ r.source) (r.rootRelations T (u • β)) / (β.area * (T.unit * u ^ 2 * r.unit))

theorem IsCell.of_le (c : IsCell S β) (l : ψ ≤ β) (z : ψ ≠ 0) : IsCell S ψ :=
  have mono {ψ β : Profile G} (l : ψ ≤ β) : tsupport ψ ⊆ tsupport β := closure_mono fun g z => ((ψ.nonneg g).lt_of_ne' z |>.trans_le (l g)).ne'
  ⟨z, (mono l).trans c.small, (mono (ψ := ψ.star) (β := β.star) (l ·⁻¹)).trans c.small_star, le_trans (by have := S.bound_pos; gcongr) c.wide⟩

variable [IsRich Ω] {v : S.Var} [v.Pointed] {𝓕 : Family v.variety} {R T : ℕ → Frame Ω G P} {γ : ℕ → Profile G} {s : IsStem 𝓕 R γ}
  {L L' Y Z : ℕ → Sys Ω} {p : ℕ → Sys Ω × ℝ} {w c ρ : ℝ} (r : Rooted s Y p) (cell : IsCell S β) (one : 1 ≤ w) (m : ∀ n, T n ∈ v.frames)
  (t : ∀ᶠ n in 𝓕.𝒰, (T n).width = w * 𝓕.unit n) (d : ∀ n, Disjoint (r.root n).sites (T n).sites)
  (lim : Tendsto (fun n => (r.root n).single (T n) (𝓕.unit n) β) 𝓕.𝒰 (𝓝 c))
include cell one m t d lim

theorem Flat.Rooted.mul_dim_le (i : ψ.Inside β) (z : ψ ≠ 0) :
    ψ.area * 𝓕.dim ((fun n => v.pad (T n) (𝓕.unit n • ψ)) * s.copy.sys * Y) ≤ β.area * c := by
  classical
  have area := Divisor.area_pos.2 cell.ne_zero
  have wide := t.mono fun n t => And.intro (m n) t
  have q := constants_frame (𝓕 := 𝓕) m d
  have o (n) := And.intro (r.on_all n).1 (r.on_all n).2.1
  have off {n} {X : Ω.Sub Unit} (x : On (T n).sites X) := On.compl x (d n)
  have big := r.tempered.const q o
  let B (n) := (s.copy.mul r.copy).kernel n ⊔ (T n).K v.pt (𝓕.unit n • ψ)
  have b (n) : v.field (B n) := Class.sup _ ((s.copy.mul r.copy).field n) (v.field_K (m n) _)
  have dim := (big.of_le (B := B) big.source b fun n => excess_mono₃ le_rfl (sup_le_sup_left bot_le _)).dimOf_eq .one
  have eq (n) : sys (((s.copy.mul r.copy).source ⊓ fun n => (T n).space) n) (B n) = v.pad (T n) (𝓕.unit n • ψ) * s.copy.sys n * r.copy.sys n :=
    (sys_mul (o n).1 (o n).2 (off (T n).on_space) (off ((T n).on_K ..))).symm.trans <| by
      rw [mul_rotate]; exact congr($(r.off.sys_mul) n * _)
  rw [𝓕.lim_congr (g := fun _ => ψ.area / w ^ 2) (by
    filter_upwards [Single.fits (cell.of_le i.le z) one wide, t] with n f t
    have := 𝓕.unit_pos n; have := (T n).unit_pos; have := s.rank_pos n; have := r.off.pos n
    rw [← Sys.rank_sys, eq, Sys.rank_mul, Sys.rank_mul, v.rank_pad f.fits]
    simp only [Pi.mul_apply, Sys.rank_sys, Frame.rk_space, t, Divisor.area_smul, max_eq_left (𝓕.unit_pos n).le, Copy.rank] at *
    field), lim_const, funext eq, show 𝓕.dim _ = 𝓕.dim ((fun n => v.pad (T n) (𝓕.unit n • ψ)) * s.copy.sys * Y) from iSup_congr fun Λ => by
      rw [mul_one]; exact r.equivalent.hull_eq ((Mild.of_width (Single.width (cell.of_le i.le z) one wide)).mul s.mild).modest Λ.cast_nonneg] at dim
  suffices ψ.area / w ^ 2 * 𝓕.dim ((fun n => v.pad (T n) (𝓕.unit n • ψ)) * s.copy.sys * Y) ≤ β.area / w ^ 2 * c by
    linear_combination (norm := (apply le_of_eq; field)) w ^ 2 * this
  refine le_of_forall_lt_imp_le_of_dense fun x lt => ge_of_tendsto (lim.const_mul _) ?_
  let C (n) := (r.root n).rootRelations (T n) (𝓕.unit n • β)
  have const : ∀ᶠ n in 𝓕.𝒰, v.const (C n) := by
    filter_upwards [Single.fits cell one wide, Single.fits (T := R) (𝓕 := 𝓕) cell le_rfl (.of_forall fun n => ⟨s.mem n, by simp [s.width]⟩)] with n f g
    exact Class.sup _ (v.const_D (s.mem n) (m n) ((d n).mono_left Set.subset_union_left) g.fits f.fits) (r.relations.const n)
  have := (r.filled.const r.tempered.toSized q o).eventually_le_excess (C := fun n => if v.const (C n) then C n else ⊥) big r.pos b
    (fun _ => sup_le_sup_left bot_le _) (fun n => by split; exacts [‹_›, Class.bot _]) (fun ε e => ?_) (lt.trans_eq dim.symm)
  · filter_upwards [this, const, t] with n h k t
    have := 𝓕.unit_pos n; have := (T n).unit_pos; have := r.unit_pos n
    replace h : x * ((r.root n).unit * rk (T n).space) ≤ exc ((T n).space ⊓ (r.root n).source) (C n) := by
      rw [ite_eq_left k] at h; rw [inf_comm, Rooted.root_unit, mul_assoc (weight ..)]; exact h
    rw [Frame.rk_space, t] at h
    exact ((le_div_iff₀ (by positivity)).2 h).trans_eq (by unfold Root.single C; field)
  filter_upwards [r.relations.null ε e, const, 𝓕.le_atTop (s.thin.tendsto.eventually i.inGraphs)] with n h k (i : InGraphs ..)
  have le : (R n).D (T n) (𝓕.unit n • β) ≤ B n := (Frame.D_le_box _ _ v.pt ((i.smul (𝓕.unit n)).mono le_rfl (fun g => by
    simpa [(𝓕.unit_pos n).le] using! le_mul_of_one_le_left ((γ n).nonneg g) (s.one_le n)) le_rfl)).trans
      (sup_le_sup (inf_le_left.trans le_sup_left) inf_le_right)
  calc _ ≤ exc (B n ⊔ r.null n ⊓ (T n).space) (B n) := excess_mono₃ (by
        grw [ite_eq_left k, ← le, ← sup_inf_assoc_of_le _ ((Frame.le_D.1 le_rfl).1.trans inf_le_right)]
        exact le_inf inf_le_right (inf_le_of_left_le inf_le_right)) le_rfl
    _ ≤ exc (r.null n ⊓ (T n).space) ((s.copy.mul r.copy).kernel n ⊔ ⊥) := (excess_sup_le₂ ..).trans <| by
      rw [excess_self₃, zero_add]; exact excess_mono₃ le_rfl (sup_le_sup_left bot_le _)
    _ ≤ _ := by
      rw [inf_of_le_right (r.le n)] at h
      rw [Maass.excess_inf_sup_of_on_compl₂ (r.on_all n).2.2 (o n).2 (off (T n).on_space) (Class.bot _), excess_bot₂]
      exact (mul_le_mul_of_nonneg_right h (rk_nonneg _)).trans_eq (mul_assoc ..)

theorem Flat.Rooted.le_single (i : 𝓕.Inverse L L') (e : Y = Z * (L * L')) (y : 𝓕.Mild Z) (z : 0 ≤ ρ) (full : ρ ^ 2 ≤ 𝓕.hull Z (ρ ^ 2)) :
    (1 + ρ + (1 + w - 14 * S.bound * β.peak)) ^ 2 ≤ c := by
  have area := Divisor.area_pos.2 cell.ne_zero
  have near : Tendsto (fun δ => (β.lower δ).area) (𝓝[>] 0) (𝓝 β.area) := β.tendsto_area_lower.mono_left nhdsWithin_le_nhds
  refine le_of_mul_le_mul_left (le_of_tendsto (near.mul_const _) ?_) area
  filter_upwards [near.eventually_const_lt area, eventually_mem_nhdsWithin] with δ a p
  have n := Divisor.area_pos.1 a
  have l := β.lower_le_self δ
  refine le_trans (mul_le_mul_of_nonneg_left ?_ a.le) (r.mul_dim_le cell one m t d lim (β.inside_lower p) n)
  rw [e, ← mul_assoc _ Z, mul_assoc _ _ Z]
  refine le_trans (pow_le_pow_left₀ (by linarith [cell.wide]) (by have := S.bound_pos; gcongr) 2)
    (Single.le_dim (cell.of_le l n) one (t.mono fun n t => ⟨m n, t⟩) i (s.mild.mul y) (by positivity)
      (Single.radiiAdd s.mild.over y.over zero_le_one z ?_ full))
  simpa using! le_hull_pads (I := Unit) (fun _ => s.hasWidth) (fun _ => s.thin) zero_le_one

end SteinbergRankThree.Picard.Modules
