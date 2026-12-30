import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.SystemSequences
import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.FullSystems.Main
import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaFamily
import Gln.GaussianModel.RankTwo.Descent.Pairing.Defs

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent Volumes Varieties
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {U : Set Lattices.Lat} {s : ℝ × ℝ} {c : Fin 2 → ℝ} {z ε : ℝ} (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U)
include s0 u

theorem exists_tilt (e : 0 < ε) : ∃ δ > 0, ∃ Λ > 0, ∀ᶠ a in atTop, ∀ᶠ p in Descent.late, ∀ X Y, Q.Typed s X U a p δ → Q.Typed s Y Uᶜ a p δ →
    ∀ i, (S.surf.map f).degrees X i - ε ≤ ((S.surf.map f).V.height i).tilt X Λ := by
  suffices ∃ n : ℕ, ∀ᶠ a in atTop, ∀ᶠ p in Descent.late, ∀ X, Q.Typed s X U a p (1 / (n + 1)) → ∀ i, (S.surf.map f).degrees X i - ε ≤ ((S.surf.map f).V.height i).tilt X (n + 1) from
    let ⟨n, h⟩ := this; ⟨1 / (n + 1), by positivity, n + 1, by positivity, h.mono fun _ h => h.mono fun _ h X _ x _ => h X x⟩
  refine exists_eventually_of_sequences Q fun a p l => not_forall_not.1 fun no => ?_
  choose X t no using fun n => not_forall₂.1 (no n)
  have x : IsTyped Q s a p X U := ⟨l, s0, u, t⟩
  have r := x.converges.rational
  refine ((eventually_all (l := hyperfilter ℕ)).2 fun i => ?_).exists.elim no
  obtain ⟨Λ, l, h⟩ := ((eventually_ge_atTop 0).and ((r.tendsto_deg i).eventually_const_lt (sub_lt_self _ (half_pos e)))).exists
  filter_upwards [r.over.eventually_le_tilt l h, (x.degrees i).2.eventually_le_const (lt_add_of_pos_right _ (half_pos e)),
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop Λ)] with n h k large
  simp only [Variety.family_unit, mul_one] at h
  linarith [h.trans (((S.surf.map f).V.height i).tilt_mono (X n) l (show Λ ≤ n + 1 by linarith))]

theorem exists_embeds (c0 : ∀ i, 0 < c i) (sum : 2 * c 0 + 3 * s.1 = z ∧ 2 * c 1 + 3 * s.2 = z) (e : 0 < ε) : letI T := S.surf.map f
    ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ p in Descent.late, ∀ A A' F W, Q.Typed s A U a p δ → Q.Typed s A' Uᶜ a p δ → Q.Framed F c a p δ →
      T.Fixed W → (∀ i, (T.cls W).1 i ≤ δ) → ∀ᶠ q in T.V.pads (z + ε), Sys.Embeds T.V.const ε (A * F * W * (A' * F)) q.1 := by
  refine exists_error Q fun a p l => not_forall_not.1 fun no => ?_
  simp only [not_forall] at no
  choose X Y F W x y fr w small no using no
  replace x : IsTyped Q s a p X U := ⟨l, s0, u, x⟩
  replace y : IsTyped Q s a p Y Uᶜ := ⟨l, s0, u.compl, y⟩
  have m (i : Prop) : MeasurableSet ((· ∈ U) ⁻¹' {i}) := u.mem trivial
  have box : (family S f).Box F c := fun ε e => (tendsto_small.eventually_le_const e).mono fun n l => (fr n).box.imp fun _ h => ⟨by simpa using! h.1.mono l l, h.2⟩
  have r := box.even.rational
  have ⟨r', d⟩ := rational_of_degrees (d := 0) w fun i _ l => (tendsto_small.eventually_le_const l).mono fun n => (small n i).trans
  have b : Volumes.Sided Q a p (· ∈ U) F (fun _ => c 0) fun _ => c 1 := fun θ t => ⟨l, m, r, fun _ => ⟨(mul_pos t.1 (c0 0)).le, (mul_pos t.1 (c0 1)).le⟩, fun e => by
    filter_upwards [tendsto_small.eventually_le_const e, tendsto_small.eventually_le_const (sub_pos.2 t.2), l.large 0] with n e t a0
    have k (i) := mul_le_mul_of_nonneg_right (le_sub_comm.1 t) (c0 i).le
    exact (fr n).lattice.imp fun _ h => ⟨h.1, fun i => rect_mono (h.2 _ (m i)) (k 0) (k 1) e a0⟩⟩
  have o : Volumes.Sided Q a p (· ∈ U) W 0 0 := fun θ _ => ⟨l, m, r', by simp, fun e => .of_forall fun n =>
    (Q.generic.exists_isLattice (over_iff_fnField.1 (w n).isOver)).imp fun _ h => ⟨h.1, fun _ => by
      simpa using rect_zero ((h.1.fibreRank.generates (w n).isOver.pos).mono e.le)⟩⟩
  have k := (((x.sided m {i | i} rfl).mul b).mul o).mul ((y.sided m {i | i}ᶜ rfl).mul b)
  have full : ∏ _ : Fin 2, z ≤ (family S f).hull (X * F * W * (Y * F)) (∏ _ : Fin 2, z) := by
    have h := k.le_hull
    rwa [show mean Q _ _ = ∏ _ : Fin 2, z from Eq.trans (congrArg _ (funext fun i => by by_cases h : i <;> simp [Set.indicator, h] <;> grind)) (mean_const _)] at h
  have even := k.rational.even_of_full (fun _ => by linarith [c0 0]) (fun i => by
    have ⟨u, v⟩ := And.intro x.converges.rational y.converges.rational
    rw [← degree_cls k.rational, cls_mul ((u.mul r).mul r') (v.mul r), cls_mul (u.mul r) r', cls_mul u r, cls_mul v r]
    simp only [map_add, degree_cls r, degree_cls r']
    have : 2 * c i + 3 * ![s.1, s.2] i = z := by fin_cases i <;> simp [sum]
    linarith [x.degree_add y i, show _ ≤ (0 : ℝ) from d i, congrFun box.even.deg_eq i]) full
  exact (even.embeds (z := z + ε) full (by simpa) e).exists.elim fun n h => no n (by simpa using! h)

end RankTwoForms.Points.Quadrics
