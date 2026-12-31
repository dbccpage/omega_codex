import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Ruling
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.UltraproductTypes

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
variable {G : HaarGroup}

namespace Surface
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {S : Surface Ω G P}

private theorem excess_kernel_le_generic (v : S.Var) {T ψ X} (m : T ∈ v.frames) (f : S.Fits T ψ) (c : v.const X) (x) :
    exc X (T.K x ψ) ≤ exc X (T.K v.pt ψ) := by
  have k := S.isMeet_pow f.toWide X
  simp only [Generation.pow_unit] at k
  have := (tendsto_nhds_unique (v.tendsto_rk ((v.values_const c).inf (v.values_K m ψ))) k.tendsto).trans_le (ciInf_le k.bddBelow x)
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith

theorem Ground.Independent.tendsto_generic {F : S.Ground} {z} (h : F.Independent z) : Tendsto z atTop S.generic := fun s m => by
  obtain ⟨C, k⟩ := S.excess_special_le m
  obtain ⟨T, t, w⟩ := F.exists_frame (w := |C| + 1) (by positivity)
  obtain ⟨α, k, f, ne⟩ := (k.and ((S.thin_fits (F.subset t)).and thin_ne_zero)).exists
  set Y := T.space ⊓ ⨅ x ∉ s, T.K x α with e
  obtain ⟨x, d⟩ : ∃ x, 0 < exc Y (T.K x α) := by
    by_contra! n
    have b : Y = ⊥ := le_bot_iff.1 <| S.iInf_K_generic f.mem (Eventually.frequently m) ne ▸
      le_iInf₂ fun x _ => excess_eq_zero₂.1 ((n x).antisymm (exc_nonneg ..))
    have p : 0 < rk T.space := T.rk_space ▸ mul_pos T.unit_pos (pow_pos T.width_pos 2)
    replace k := (k T f.mem).trans_lt (mul_lt_of_lt_one_left p ((div_lt_one T.width_pos).2 (by linarith [le_abs_self C])))
    simp [excess_eq_rank_sub_rank_inf₂, ← e, b] at k
  have y (x) (o : x ∉ s) : Y ≤ T.K x α := inf_le_of_right_le (iInf₂_le x o)
  clear_value Y
  by_contra n
  replace n : ∀ m, ∃ i ≥ m, z i ∉ s := frequently_atTop.1 (not_eventually.1 n)
  have (j : ℕ) : ∃ m Z, Y ≤ Z ∧ rk Z ≤ 1 - j * exc Y (T.K x α) ∧ ∀ F', F.GroundLe F' → (∀ i < m, F'.Rational (z i)) → F'.const Z := by
    induction j with
    | zero => exact ⟨0, ⊤, by simp⟩
    | succ j ih =>
      obtain ⟨m, Z, l, r, c⟩ := ih
      obtain ⟨i, le, o⟩ := n m
      obtain ⟨F', a, g, b⟩ := h i
      have := (excess_mono₃ l le_rfl).trans (excess_kernel_le_generic (X := Z) (T := T) ⟨F', z i, g⟩ (a.frames t) f (c F' a fun _ p => b _ (by omega)) x)
      rw [excess_eq_rank_sub_rank_inf₂ Z] at this
      exact ⟨i + 1, Z ⊓ T.K (z i) α, le_inf l (y _ o), by push_cast; linarith,
        fun F' a b => Class.inf _ (c F' a fun _ p => b _ (by omega)) (b i i.lt_succ_self T (a.frames t) α)⟩
  obtain ⟨j, l⟩ := exists_lt_nsmul d 1
  obtain ⟨-, Z, -, r, -⟩ := this j
  linarith [rk_nonneg Z, nsmul_eq_mul j (exc Y (T.K x α))]

end Surface

theorem Descent.Base.Packings.nonempty_values {B : Base G} (R : B.Packings) : Nonempty (B.Values R.point) := by
  let j := (B.const.transfer (.id _)).restrict B.const_eq.le
  have e {ι : Type} [Finite ι] (X : B.k.Sub ι) : j (B.const X) = X := B.const.transfer_apply (.id _)
  have z := R.independent.tendsto_generic
  have t : TendsToType (hyperfilter ℕ) (fun _ => j) (fun n g => j (B.v.kernels (R.point n) g)) (B.v.kernels B.v.pt) := fun α _ p g K c =>
    (((B.v.tendsToType p g K c).comp z).mono_left Nat.hyperfilter_le_atTop).congr fun n =>
      (SameType.of_emb (j := j) (A := B.v.kernels (R.point n)) j le_rfl (fun g => (R.fixes n).rational _ g.1.2 _) (fun _ _ => rfl) (fun _ => rfl) p g K c).symm
  obtain ⟨σ, a, b⟩ := (RankTwoForms.Generic.sameType_ultralimit t).exists_emb
  refine ⟨z, σ, fun X => (a _ (B.const_eq.ge (B.const.range_self X))).trans (by simp [e]), fun {T ψ Y} m y => (b (⟨T, m⟩, ψ)).trans ?_⟩
  simp only [Surface.Ground.kernels, ← y, e]

end SteinbergRankThree
