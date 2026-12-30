import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OperatorCopies
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.StageHypotheses
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OreCondition
import Gln.GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells
import Gln.GaussianModel.RankTwo.Foundations.TypicalSequences.Basic

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Small)
open Divisor (volume)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type}

namespace Limit

theorem lenIn_of_le {s t : ℝ} (l : s ≤ t) (a : Bop K) : lenIn s t a = a.len t - a.len s := by
  rw [lenIn_eq_max, max_eq_left (sub_nonneg.2 (a.len_depth_mono l))]

theorem lenIn_of_ge {s t : ℝ} (l : t ≤ s) (a : Bop K) : lenIn s t a = 0 := by rw [lenIn_eq_max, max_eq_right (sub_nonpos.2 (a.len_depth_mono l))]

theorem tendsto_lenIn (V : ValuedPow 𝒰 1 K) [IsScaled V] {a : I → Bop K} (h : Limited 𝒰 a) (s t) :
    Tendsto (fun i => lenIn s t (a i)) 𝒰 (𝓝 (lenIn s t (limitBoundedOperator V a))) := by
  simp only [lenIn_eq_max]; exact ((tendsto_len_limitBoundedOperator V t).sub (tendsto_len_limitBoundedOperator V s)).max tendsto_const_nhds

theorem tendsto_rank (a : Bop K) : Tendsto (fun m : ℕ => lenIn 0 m a / m) atTop (𝓝 a.rank) := by
  have := ((tendsto_len_div_atTop a.lattice a.lattice_within).comp tendsto_natCast_atTop_atTop).sub (tendsto_const_div_atTop_nhds_zero_nat (a.len 0))
  simpa [lenIn_of_le, sub_div, Bop.len, Bop.rank] using this

theorem len_le_abs {a : Bop K} {s t ε : ℝ} (h : Small t ε a) (d : Deep s a) : a.len t ≤ |t - s| * ε := by
  obtain l | l := le_total s t
  · rw [abs_of_nonneg (sub_nonneg.2 l)]; exact h.len_le d
  · rw [(d.mono l).len]; exact mul_nonneg (abs_nonneg _) h.nonneg

end Limit

structure RegularFormGerms.Fine (Z : RegularFormGerms n K 𝒰 X Λ) (a : I → X → Bop K) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ i x, (a i x).On S
  off (i x) : (a i x).On Z.sitesᶜ
  limited : ∃ W, ∀ x ∈ Z.pts W, Limited 𝒰 fun i => a i (x i)

theorem RegularFormGerms.fine (Z : RegularFormGerms n K 𝒰 X Λ) {D a} (h : a ∈ Z.regular D) : Z.Fine a :=
  let ⟨S, l, c, o⟩ := Z.exists_on h; let ⟨_, W, b⟩ := Z.bounded h
  ⟨⟨S, c, o⟩, fun i x => (o i x).mono l, W, fun x m => ⟨⟨S, c, fun _ => o ..⟩, _, b x m⟩⟩

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) (V : ValuedPow 𝒰 1 K) [IsScaled V] (v : Λ) {a b : I → X → Bop K}

def dim (D : Divisor n) : ℕ := ⌈Z.unit * volume D⌉₊ + 1

theorem le_dim (D) : Z.unit * volume D + 1 ≤ Z.dim D := by simp [dim, Nat.le_ceil]

theorem exists_blow {d : ℕ} {e : I → Bop K} {P : ∀ i, K.Map (Fin (Z.copies i)) (Fin d) → Prop} (p : ∀ i, IsProj (e i)) (o : ∀ i, (e i).On Z.core)
    (h : ∀ᶠ i in 𝒰, ∃ u w, Retract (rep _ (e i)) 1 u w ∧ On Z.sites u.graph ∧ On Z.sites w.graph ∧ P i u) :
    ∃ β : Blow 𝒰 Z.copies Z.sites d e, ∀ᶠ i in 𝒰, P i (β.up i) := by
  obtain ⟨s, m, h⟩ := h.exists_mem
  replace h (i) : ∃ u w, On Z.sites u.graph ∧ On Z.sites w.graph ∧ (i ∈ s → Retract (rep _ (e i)) 1 u w ∧ P i u) := by
    by_cases m : i ∈ s
    exacts [let ⟨u, w, a, b, c, d⟩ := h i m; ⟨u, w, b, c, fun _ => ⟨a, d⟩⟩, ⟨0, 0, by sites, by sites, (m · |>.elim)⟩]
  choose u w x y h using h
  exact ⟨⟨u, w, Z.countable, p, fun i => (o i).mono Z.core_subset, x, y, eventually_of_mem m fun i m => (h i m).1⟩, eventually_of_mem m fun i m => (h i m).2⟩

theorem nonempty_blow (D) : Nonempty (Blow 𝒰 Z.copies Z.sites (Z.dim D) (Z.proj D)) := by
  refine (Z.exists_blow (P := fun _ _ => True) (Z.isProj D) (Z.on_proj D) ?_).nonempty
  filter_upwards [(Z.rank_proj D).eventually_le_const ((lt_add_one _).trans_le (Z.le_dim D))] with i l
  simpa only [_root_.map_one, and_true] using exists_retract_on (ι := Fin (Z.copies i)) (κ := Fin (Z.dim D)) (Z.isProj D i) .one
    (Z.countable.mono Z.core_subset) Z.spare Z.core_subset (Z.on_proj D i) .one (by simpa)

def frame (D) := (Z.nonempty_blow D).some

theorem exists_parts : ∃ π : ∀ i, Z.Idx v i → Bop K, (∀ i, Blocks Z.sites (π i) ∧ ∑ j, π i j = 1 ∧ ∀ j, (π i j).rank = (Z.mass v i).prob {j}) ∧
    ∀ E, ∃ β : Blow 𝒰 Z.copies Z.sites (Z.dim E) fun i => ∑ j, Z.block v E i j,
      ∀ᶠ i in 𝒰, ∀ j, (rep _ (π i j)).comp (β.up i) = (β.up i).comp (rep _ (Z.block v E i j)) := by
  obtain ⟨S, s, c, a, b⟩ := exists_half Z.spare
  have l : Z.core ∪ S ⊆ Z.sites := Set.union_subset Z.core_subset (s.trans Set.sdiff_subset)
  choose π o h using fun i => exists_blocks (K := K) (m := fun j => (Z.mass v i).prob {j}) a (by simp)
    (by simpa using ((Z.mass v i).apply_fintype fun _ => 1).symm)
  refine ⟨π, fun i => ⟨⟨(o i).1, fun j => ((o i).on j).mono (s.trans Set.sdiff_subset)⟩, h i⟩, fun E =>
    Z.exists_blow (P := fun i u => ∀ j, (rep _ (π i j)).comp u = u.comp (rep _ (Z.block v E i j))) (fun i => (Z.blocks v E i).proj_sum)
      (fun i => (Z.blocks v E i).on_sum) ((Z.rank_block v E 1 one_pos).mono fun i r => ?_)⟩
  refine exists_retract_blocks ⟨(Z.blocks v E i).1, fun j => On.inl ((Z.blocks v E i).on j)⟩ ⟨(o i).1, fun j => On.inr ((o i).on j)⟩
    (Z.countable.mono l) (Set.sdiff_sdiff ▸ b) l fun j => ?_
  simp only [Nat.card_fin, (h i).2]
  nlinarith [le_of_abs_le (r j), Z.le_dim E, (Z.mass v i).prob_nonneg {j}]

def part := (Z.exists_parts v).choose
def jets (E) := ((Z.exists_parts v).choose_spec.2 E).choose

theorem blocks_part (i) : Blocks Z.sites (Z.part v i) := ((Z.exists_parts v).choose_spec.1 i).1
theorem sum_part (i) : ∑ j, Z.part v i j = 1 := ((Z.exists_parts v).choose_spec.1 i).2.1
theorem rank_part (i j) : (Z.part v i j).rank = (Z.mass v i).prob {j} := ((Z.exists_parts v).choose_spec.1 i).2.2 j
theorem blocks_sites (E i) : Blocks Z.sites (Z.block v E i) := ⟨(Z.blocks v E i).1, fun j => ((Z.blocks v E i).on j).mono Z.core_subset⟩

abbrev point (j : ∀ i, Z.Idx v i) (i : I) : X := Z.pt v i (j i)

theorem limited_point (h : Z.Fine a) (j) : Limited 𝒰 fun i => a i (Z.point v j i) := let ⟨W, h⟩ := h.limited; h _ (Z.pt_mem v j W)

def mean : Weight (I → X) := (Weight.ulim 𝒰 (Z.mass v)).map (Z.point v)

instance : (Z.mean v).IsMean := inferInstanceAs (Weight.map ..).IsMean
instance (i) : Nonempty (Z.Idx v i) := (Z.mass v i).nonempty

theorem ae_mean {p : (I → X) → Prop} (h : ∀ j, p (Z.point v j)) : ∀ᶠ x in (Z.mean v).ae, p x := by simpa [mean] using .of_forall h

def value (a : I → X → Bop K) : Bop V.K := limitBoundedOperator V fun i => mix (Z.part v i) (a i ∘ Z.pt v i)

variable {Z v} in
theorem limited_mix {π : ∀ i, Z.Idx v i → Bop K} (o : ∀ i, Blocks Z.sites (π i)) (h : Z.Fine a) :
    (∃ t, ∀ᶠ i in 𝒰, ∀ j, Deep t (a i (Z.pt v i j))) ∧ Limited 𝒰 fun i => mix (π i) (a i ∘ Z.pt v i) := by
  choose j m using fun i => Finite.exists_max fun j => ‖a i (Z.pt v i j)‖
  obtain ⟨⟨t, l⟩, S, s, x⟩ := And.intro (Z.limited_point v h j).exists_le h.sites
  replace l := l.mono fun i l j => (m i j).trans l
  exact ⟨⟨t, l⟩, ⟨_, Z.countable.union s, fun i => .sum fun j _ => .mul (On.inl ((o i).on j)) (On.inr (x ..))⟩, _, l.mono fun i => (o i).deep⟩

theorem limited_value (h : Z.Fine a) : Limited 𝒰 fun i => mix (Z.part v i) (a i ∘ Z.pt v i) := (limited_mix (Z.blocks_part v) h).2
theorem limited_jets (h : Z.Fine a) (E) : Limited 𝒰 fun i => mix (Z.block v E i) (a i ∘ Z.pt v i) := (limited_mix (Z.blocks_sites v E) h).2

theorem value_add (h : Z.Fine a) (k : Z.Fine b) : Z.value V v (a + b) = Z.value V v a + Z.value V v b := by
  simp only [value, ← limitBoundedOperator_add V (Z.limited_value v h) (Z.limited_value v k)]; simp [mix, mul_add, Finset.sum_add_distrib]

theorem value_mul (h : Z.Fine a) (k : Z.Fine b) : Z.value V v (a * b) = Z.value V v a * Z.value V v b := by
  simp only [value, ← limitBoundedOperator_mul V (Z.limited_value v h) (Z.limited_value v k)]
  exact congrArg _ (funext fun i => ((Z.blocks_part v i).mix_mul_mix (fun _ => h.off ..) _).symm)

omit [IsScaled V] in
theorem value_const (c : I → Bop K) : Z.value V v (fun i _ => c i) = limitBoundedOperator V c := by simp [value, Function.comp_def, mix_const, sum_part]

theorem value_perm {g : Equiv.Perm Site} (f : ∀ s ∈ Z.sites, g s = s) : Z.value V v (g • a) = g • Z.value V v a := by
  simp [value, ← limitBoundedOperator_perm, mix, Finset.smul_sum, ((Z.blocks_part v _).on _).fixed f]

theorem tendsto_len_value (h : Z.Fine a) (t) : Tendsto (fun i => Z.mass v i fun j => (a i (Z.pt v i j)).len t) 𝒰 (𝓝 ((Z.value V v a).len t)) :=
  (tendsto_len_limitBoundedOperator V t (Z.limited_value v h)).congr fun i => ((Z.blocks_part v i).len_mix (Z.blocks_part v i).on (fun _ => h.off ..) t).trans <| by
    rw [Weight.apply_fintype]; simp [rank_part]

theorem tendsto_mean (h : ∀ j, Limited 𝒰 fun i => a i (Z.point v j i)) (s t) :
    Tendsto (fun i => Z.mass v i fun j => lenIn s t (a i (Z.pt v i j))) 𝒰 (𝓝 (Z.mean v fun x => lenIn s t (limFun V a x))) :=
  Weight.tendsto_ultralimit₃ (Z.mass v) (F := fun j => lenIn s t (limFun V a (Z.point v j))) fun j => tendsto_lenIn V (h j) s t

theorem lenIn_value (h : Z.Fine a) (s t) : lenIn s t (Z.value V v a) = Z.mean v fun x => lenIn s t (limFun V a x) := by
  obtain l | l := le_total s t
  · refine tendsto_nhds_unique ?_ (Z.tendsto_mean V v (Z.limited_point v h) s t)
    simpa [lenIn_of_le l] using (Z.tendsto_len_value V v h t).sub (Z.tendsto_len_value V v h s)
  · simp [lenIn_of_ge l]

include Z in
theorem unbounded : Unbounded (𝒰 : Filter I) := ⟨_, Z.tendsto_copies⟩

theorem isLoeb (h : Z.Fine a) {φ : ℝ → ℝ} (c : Continuous φ) (s t) : Weight.IsLoeb 𝒰 (Z.mass v) fun j => φ (lenIn s t (limFun V a (Z.point v j))) :=
  .of_tendsto (f := fun i j => φ (lenIn s t (a i (Z.pt v i j)))) (fun j => (c.tendsto _).comp (tendsto_lenIn V (Z.limited_point v h j) s t))
    ((FilledFibreForms.bdd_lenIn ..).map c)

theorem rank_value (h : Z.Fine a) : (Z.value V v a).rank = Z.mean v fun x => (limFun V a x).rank := by
  have := Z.unbounded
  refine tendsto_nhds_unique (tendsto_rank _) (((Weight.isSigma_ulim_isLoeb 𝒰 _).lim (C := 1) (fun m : ℕ => Z.isLoeb V v h (φ := (· / m)) (by fun_prop) 0 m)
    (fun m j => ?_) fun _ => tendsto_rank _).2.congr fun m => ?_)
  · rw [abs_div]; exact div_le_one_of_le₀ (by simpa [lenIn_of_ge le_rfl] using abs_lenIn_sub_le 0 m 0 0 (limFun V a (Z.point v j))) (abs_nonneg _)
  · simp [Z.lenIn_value V v h, mean]

theorem magnus_limitOperator_mix_mul {d e} (α : Blow 𝒰 Z.copies Z.sites d e) (h : Z.Fine a) {x} (l : Limited 𝒰 x) (E) :
    α.magnusAuxiliaryRingMap V (Z.jets v E) ((fun i => mix (Z.block v E i) (a i ∘ Z.pt v i)) * x) = (rep _ (Z.value V v a)).comp (α.magnusAuxiliaryRingMap V (Z.jets v E) x) := by
  refine α.magnus_limitOperator_mul V _ l (Z.limited_jets v h E) (Z.limited_value v h) ?_
  filter_upwards [((Z.exists_parts v).choose_spec.2 E).choose_spec] with i r
  have p (j u) : (Z.jets v E).up i (rep _ (Z.block v E i j) u) = rep _ (Z.part v i j) ((Z.jets v E).up i u) := congr($(r j) u).symm
  have q (x u) : (Z.jets v E).up i (rep _ (a i x) u) = rep _ (a i x) ((Z.jets v E).up i u) := congr($(comp_diag ((Z.jets v E).on_up i) (h.off i x)) u)
  ext1; simp [-RingHom.coe_comp, mix, p, q]

theorem len_jets (h : Z.Fine a) (E t) :
    len ((rep _ (Z.value V v a)).act (((Z.jets v E).magnusAuxiliaryRingMap V (Z.jets v E) 1).act (ball 0))) (ball t) = Z.unit * volume E * (Z.value V v a).len t := by
  rw [← act_comp, ← Z.magnus_limitOperator_mix_mul V v _ h (x := 1) (.const 1), mul_one]
  obtain ⟨s, l⟩ := (limited_mix (Z.blocks_part v) h).1
  refine eq_of_forall_dist_le fun ε p => le_of_tendsto ((Blow.tendsto_len V _ _ (Z.limited_jets v h E) t).dist ((Z.tendsto_len_value V v h t).const_mul _)) ?_
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt p |t - s|
  filter_upwards [l, Z.rank_block v E δ p] with i l r
  have o := Z.blocks_sites v E i
  rw [← mul_one (∑ j, Z.block v E i j), ← mix_const, o.mix_mul_mix (by simp), o.mix_mul_mix (by simp [h.off]), mix, o.len_mix o.on (by simp [h.off]),
    Weight.apply_fintype, Finset.mul_sum, Finset.mul_sum]
  refine (dist_sum_sum_le_of_le _ (d := fun j => (Z.mass v i).prob {j} * ε) fun j _ => ?_).trans (by rw [← Weight.apply_fintype]; simp)
  simp only [one_mul, mul_one, Function.comp]
  grw [Real.dist_eq, ← mul_assoc, ← mul_assoc, ← sub_mul, abs_mul, r j, abs_of_nonneg (Bop.len_nonneg ..),
    len_le_abs (Bop.small_of_rank (Bop.rank_le_one _)) (l j), ← q]
  all_goals first | linarith | simp [p]

theorem null_of_acts {W D E} {u w : I → Bop K} (h : Z.Acts (Z.pts W) a (fun _ => D) (fun _ => E) u w) (f : Z.Fine a) (x : Limited 𝒰 u) (y : Limited 𝒰 w) (F t) :
    Tendsto (fun i => Z.copies i * (mix (Z.block v F i) (a i ∘ Z.pt v i) * (Z.read v D F i * u i) - Z.read v E F i * w i).len t) 𝒰 (𝓝 0) := by
  obtain ⟨N, near, τ, T, h⟩ := h
  obtain ⟨b, B⟩ := (((Z.limited_jets v f F).mul ((Z.limited_read v D F).mul x)).sub ((Z.limited_read v E F).mul y)).exists_le
  obtain ⟨⟨p, x⟩, ⟨q, y⟩, r, z⟩ := And.intro x.exists_le (And.intro y.exists_le (limited_mix (Z.blocks_part v) f).1)
  obtain ⟨s, R⟩ := Z.read_rel v D E F (min (r + p) q) t near
  refine (tendsto_zero_iff_le fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)).2 fun ε e => ?_
  obtain ⟨δ, d, e⟩ := exists_pos_mul_lt e (|t - b| * (Z.dim F + 1))
  have H := Weight.eventually_forall (p := fun i j => Z.Weak i {y | (i, Z.pt v i j, y) ∈ N} D E s δ (a i (Z.pt v i j) * (u i * τ i)) (w i * τ i))
    fun j => h _ (Z.pt_mem v j W) s δ d
  filter_upwards [H, R, B, x, y, z, T.null.eventually_le_const d, (Z.jets v F).retract] with i H R B x y z k J
  choose m o c n H using H
  have O := Z.blocks_sites v F i
  set Δ := mix (Z.block v F i) (a i ∘ Z.pt v i) * (Z.read v D F i * u i) - Z.read v E F i * w i
  have M {m} (o : ∀ j, Bop.On Z.sitesᶜ (m j)) : mix (Z.block v F i) m * Δ =
      mix (Z.block v F i) fun j => Z.read v D F i * (m j * (a i (Z.pt v i j) * u i)) - Z.read v E F i * (m j * w i) := by
    have C (D) {c : Bop K} (o : c.On Z.sitesᶜ) := (((Z.on_read v D F i).mono Z.core_subset).commute o disjoint_compl_right).left_comm
    rw [mul_sub, ← mul_assoc, O.mix_mul_mix o, mix_mul, mix_mul, mix_sub]; simp only [C _ (o _), C _ (f.off _ _), mul_assoc, Function.comp]
  have S₁ : Deep t (mix (Z.block v F i) m * Δ * τ i) := by
    rw [M o, mix_mul]
    refine .sum fun j _ => ?_
    simpa only [sub_mul, mul_assoc] using R j _ _ ((c j).mul ((z j).mul (x.mul (T.deep i) le_rfl) le_rfl) (by simp))
      ((c j).mul (y.mul (T.deep i) le_rfl) (by simp)) (H j)
  have S₂ := Bop.small_of_rank (θ := t) ((Bop.rank_mul_le_left _ (Δ * τ i)).trans (O.rank_le (fun j => Bop.On.one.sub (o j)) n))
  have one : mix (Z.block v F i) (fun _ => 1) * Δ = Δ := by
    rw [mul_sub, ← mul_assoc, O.mix_mul_mix (by simp), mix_const, mul_one, ← mul_assoc _ (Z.read v E F i), Z.sum_read]; simp only [one_mul]; rfl
  have S := ((S₁.small le_rfl).add S₂).add (Bop.small_of_rank (Bop.rank_mul_le_right Δ (1 - τ i)))
  rw [← mix_sub, ← mul_assoc, sub_mul, one] at S
  replace J : Z.copies i * (∑ j, Z.block v F i j).rank ≤ Z.dim F := by
    have := rk_rep (ι := Fin (Z.copies i)) (∑ j, Z.block v F i j)
    rw [← J.down_up, Lin.Map.range, Lin.Map.image_comp, Nat.card_fin] at this
    grw [← this, Lin.Map.rk_image_le, rk_le_card, Nat.card_fin]
  grw [len_le_abs (S.of_eq (by noncomm_ring)) B, ← e, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

end Stages
end SteinbergForms.Filling
