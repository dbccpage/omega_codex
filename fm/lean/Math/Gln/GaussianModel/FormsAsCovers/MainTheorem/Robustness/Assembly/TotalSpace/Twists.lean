import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.TwistsOnModels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.ModelOutlines

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Compare
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Diagonal Diagonal.Seeds Diagonal.True
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open Grand.Limit (IsConvex Divisors)
open Matrix (single)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι]
  {B : Fibred 𝓖 X ι} [NeZero d] (h : B.IsPlain)
include h

theorem exists_turn_along (r : B.T.E →+ B.T.E) (A : Finset B.T.E) {ε : ℝ} (pos : 0 < ε) : ∃ (φ θ : _) (u : X.Fˣ), IsTurn B φ θ ∧
    (∀ w, r w = 0 → φ (B.T.z w) = B.T.z w) ∧ X.self.IsNearly ε 0 (X.self.embed u) ∧
    ∀ w, ∃ f ∈ uncovered B, w ∈ A ∧ r w = w → ‖od u.1 * φ (B.T.z w) * od u⁻¹.1 - f‖ ≤ ε := by
  obtain ⟨k, _, c, σ, ψ, bad, tri, few, good⟩ := PartialClassEmbedding.exists_pascal A pos
  obtain ⟨κ⟩ := Transport.Toeplitz.nonempty_units X.k (Fin k)
  obtain ⟨φ, θ, turn, new⟩ := exists_exact h (.comp od κ) (c.compAddMonoidHom r) fun _ => tri _
  choose q sec mem using exists_ratio h
  let e₀ : _ →+* X.F := .comp od ((emb X.k X.F).toRingHom.comp κ)
  have const (a) : emb X.k X.F (od (κ a)) = e₀ a := PartialClassEmbedding.op_move ..
  have comm (s a) : Commute (ev s) (e₀ a) := commute_evenEmbedding_oddEmbedding ..
  clear_value e₀
  let diag (x : Fin k → X.Fˣ) := ∑ i, ev (x i).1 * e₀ (σ (single i i 1))
  have on (x i j) : diag x * e₀ (σ (single i j 1)) = ev (x i).1 * e₀ (σ (single i j 1)) := by
    simp only [diag, Finset.sum_mul, mul_assoc, ← map_mul e₀, ← map_mul σ]
    rw [Fintype.sum_eq_single i fun k n => by simp [n], Matrix.single_mul_single_same, one_mul]
  have one : ∑ i, e₀ (σ (single i i 1)) = 1 := by simp only [← map_sum, Matrix.sum_single_one, map_one]
  have inv (x) : diag x * diag x⁻¹ = 1 := (Finset.mul_sum ..).trans <| .trans (Finset.sum_congr rfl fun i _ => by
    rw [comm, ← mul_assoc, on, comm, mul_assoc, ← map_mul]; simp) one
  obtain ⟨p, narrow⟩ := (((mk_mem_secs' (z := fun p => diag fun i => q (ψ i) p) (Divisors.unit_mem (zero_mem _))).1 (by
    convert sum_mem (t := .univ) fun (i : Fin k) _ => Diagonal.mul_mem_sections₂ (show ev _ ∈ _ from smul_mem_sections₃ _ (sec (ψ i))) (PartialClassEmbedding.const_mem (X := X) (od (κ (σ (single i i 1))))) using 1; · simp
    simp only [const, ev, moveHom_apply, move_mk₂, show ∀ a, X.self.embed a = mk₂ fun _ => a from fun _ => rfl, ← map_mul, ← map_sum]
    exact congrArg mk₂ (funext fun p => by rw [Finset.sum_apply]; rfl))).eventually_mem ((Model.Over.hasBasis_nearby _).mem_of_mem pos)).exists
  let u : X.Fˣ := ⟨_, _, inv fun i => q (ψ i) p, by simpa using inv (fun i => q (ψ i) p)⁻¹⟩
  refine ⟨φ, θ, u, turn, fun w z => by simp [new, z], narrow, fun w => ?_⟩
  by_cases m : w ∈ A ∧ r w = w; swap; · exact ⟨0, zero_mem _, m.elim⟩
  obtain ⟨m, same⟩ := m
  specialize new w; rw [AddChar.compAddMonoidHom_apply, same] at new
  have copy {J a} (m : a ∈ uncovered B) : move J a ∈ uncovered B := copy_mem_field (copy_mem B) _ m
  have central (s : X.F) : Commute (B.T.z w) s := (Apart.of_fixed (B.T.scalar · w)).commute
  have fix : ev (B.T.z w) = B.T.z w ∧ od (B.T.z w) = B.T.z w := ⟨B.T.scalar .., B.T.scalar ..⟩
  let g := u * (B.T.z w * e₀ (c w)) * u⁻¹.1
  refine ⟨od (∑ i ∈ badᶜ, g * e₀ (σ (single i i 1))), copy (sum_mem fun i o => ?_), fun _ => ?_⟩
  · obtain ⟨j, sum, shift⟩ := good w m i (Finset.mem_compl.1 o)
    obtain ⟨z, eq : _ = B.T.z _⟩ := h.torus.x.val_isUnit (ψ i)
    have ratio := mul_mem (mem (ψ j) p) ((isSub_field _).inv (u := z * q (ψ i) p) (show _ ∈ uncovered B by rw [Units.val_mul, eq]; exact mem (ψ i) p))
    nth_rw 1 [sum, h.add, mul_assoc (B.T.z w), (Apart.of_fixed (B.T.scalar · (ψ i))).commute.eq] at ratio
    rw [Commute.eq (a := z) (Units.ext (by simp only [Units.val_mul, eq]; exact (Apart.of_fixed (B.T.scalar · (ψ i))).commute)), ← eq] at ratio
    convert mul_mem (copy (J := TestsBoundedBy.even) ratio) (show e₀ (σ (single j i 1)) ∈ uncovered B from subset_field _ (Or.inl (B.le (B.const ⟨_, const _⟩)))) using 1
    change diag _ * _ * diag _ * _ = ev _ * _
    rw [mul_assoc, on, comm, ← (central _).left_comm, ← mul_assoc, mul_assoc (B.T.z w), mul_assoc (diag _), ← map_mul e₀, shift, on]
    simp only [mul_inv_rev, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, map_mul, fix, (comm _ _).eq, (comm _ _).left_comm, Pi.inv_apply]
  have eq : od u.1 * φ (B.T.z w) * od u⁻¹.1 = od (g * ∑ i, e₀ (σ (single i i 1))) := by rw [one]; simp only [mul_one, g, map_mul, new, fix, ← const]; rfl
  grw [eq, ← map_sub, norm_hom, ← Finset.mul_sum, ← mul_sub, OpField.rank_mul_le_right, ← bad.sum_add_sum_compl, add_sub_cancel_right, norm_sum_le,
    Finset.sum_le_card_nsmul _ (fun i => ‖e₀ (σ (single i i 1))‖) _ fun i _ => (eq_inv_of_mul_eq_one_right (Transport.Toeplitz.norm_single (e₀.comp σ) i)).le, Fintype.card_fin, nsmul_eq_mul, few,
    mul_inv_cancel_right₀ (NeZero.ne _)]

theorem _root_.FormsAsCovers.Summit.Far.Halves.Kept.Outline.nonempty_turns (G : Far.Halves.Kept.Outline B) (o : ι) :
    Nonempty (Turns (mk₂ '' {z | ∀ p, z p ∈ True.field (G.gens o)}) (True.field (G.gens o) : Set X.F)) := by
  classical
  obtain ⟨r, zero, left⟩ : ∃ r : B.T.E →+ B.T.E, (∀ w, G.p o w = 0 → r w = 0) ∧ ∀ w, G.p o (w - r w) = 0 := by
    let N := (G.p o).toRatLinearMap.ker
    obtain ⟨s, e⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
    exact ⟨(s ∘ₗ N.mkQ).toAddMonoidHom, fun w z => (congrArg s ((Submodule.Quotient.mk_eq_zero N).2 z)).trans s.map_zero, fun w => (Submodule.Quotient.eq N).1 congr($e (N.mkQ w)).symm⟩
  obtain ⟨w, onto⟩ := exists_surjective_nat B.T.E
  choose φ θ u turn fix narrow f mem near using fun k : ℕ => exists_turn_along h r ((Finset.range k).image (r <| w ·)) (Nat.one_div_pos_of_nat (n := k))
  have old (k) {a} (m : a ∈ True.field (G.gens o)) : φ k a = ev a := field_le (isSub_eq (φ k) ev)
    (union_subset (fun a m => (turn k).old a (subset_field _ m)) (image_subset_iff.2 fun w z => (fix k w (zero w z)).trans (B.T.scalar ..).symm)) m
  have copy (g : 𝔖) : ∀ a ∈ G.gens o, g • a ∈ G.gens o := fun a => Or.imp (copy_mem B g a) fun ⟨w, m, e⟩ => ⟨w, m, e ▸ (B.T.scalar ..).symm⟩
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨K, _, j, range⟩ := exists_subfield (emb X.k X.F) (swaps_range _ _) (fun _ m => subset_field _ (.inl (.inl (B.le (B.const m))))) copy
  let Ψ : X.F →+* UltraPower X.F late := (UltraPower.mk late).comp (.pi fun k => .comp (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct ((u k).map od.toMonoidHom))) (φ k))
  have iff (c) : Ψ c ∈ (UltraPower.map late j).toRingHom.range ↔ ∃ f : ℕ → True.field (G.gens o), Agree late.1 (fun k => od (u k).1 * φ k c * od (u k)⁻¹.1) (f ·) := by
    have eq (z) : UltraPower.map late j (.mk late z) = Ψ c ↔ Agree late.1 (fun k => od (u k).1 * φ k c * od (u k)⁻¹.1) (j <| z ·) := by
      rw [UltraPower.map_mk, eq_comm, ← sub_eq_zero, RingHom.comp_apply, ← map_sub, UltraPower.mk_eq_zero, tendsto_zero_iff_norm_tendsto_zero]; rfl
    refine (UltraPower.mk_surjective late).exists.trans ⟨fun ⟨z, e⟩ => ⟨fun k => ⟨_, range.le ⟨z k, rfl⟩⟩, (eq z).1 e⟩, fun ⟨f, a⟩ => ?_⟩
    choose z e using fun k => range.ge (f k).2
    exact ⟨z, (eq z).2 (by simpa only [e])⟩
  have one {a} (m : a ∈ G.gens o) := (iff a).2 ⟨fun _ => ⟨ev a, copy_mem_field copy _ (subset_field _ m)⟩, by
    simpa only [old _ (subset_field _ m), ← (commute_evenEmbedding_oddEmbedding a _).eq, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] using .rfl⟩
  have all (c) := (iff c).1 <| field_le ((isSub_range _).comap Ψ) (by
    rw [union_right_comm]
    rintro a (m | ⟨v, rfl⟩); · exact one (.inl m)
    rw [← add_sub_cancel (r v) v, h.add]
    refine Subring.mul_mem _ ?_ (one (.inr ⟨_, left v, rfl⟩))
    obtain ⟨v, rfl⟩ := onto v
    exact (iff _).2 ⟨fun k => ⟨_, field_mono subset_union_left (mem k (r (w v)))⟩, squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (Nat.hyperfilter_le_atTop ((eventually_gt_atTop v).mono fun k l => near k _ ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 l),
        (sub_eq_zero.1 ((map_sub ..).symm.trans (zero _ (left _)))).symm⟩)) lim⟩) (B.T.top.ge trivial)
  obtain ⟨z, frac, agree, unit⟩ := exists_fractions (X := X) (l := late.1) (s := (X.self.embed <| u ·)) (Divisors.unit_mem (zero_mem _))
    ((Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun ε p => (lim.eventually_le_const p).mono fun k l => (narrow k).mono l le_rfl)
  choose v eq using unit (tendsto_const_nhds.congr fun k => (isUnit_iff_rank.1 ((u k).isUnit.map _)).symm)
  obtain rfl := funext eq
  refine ⟨_, (θ ·.2), fun p => ((v p).map od.toMonoidHom)⁻¹, AreFractions.inv fun ε p => (frac ε p).mono fun _ => .copy _, fun p => ?_, fun c => ?_⟩
  · rintro _ ⟨s, m, rfl⟩
    refine ⟨show _ = move _ _ from ?_, commute_evenEmbedding_oddEmbedding ..⟩
    rw [(turn _).terms, move_mk₂]; exact congrArg _ (funext fun _ => old _ (m _))
  obtain ⟨f, near⟩ := all c
  have inv : Agree ((𝓝[>] 0).curry late.1) (fun p => (v p)⁻¹.1) fun p => X.self.embed (u p.2)⁻¹.1 := by
    simpa only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, Units.inv_mul_cancel_left] using
      ((Agree.rfl (a := fun p => (v p)⁻¹.1)).mul agree.symm).mul (.rfl (a := fun p => X.self.embed (u p.2)⁻¹.1))
  refine ⟨(f ·.2), (((agree.map od).mul .rfl).mul (inv.map od)).trans ((Tendsto.comp (near.map X.self.embed.toRingHom) (tendsto_snd.mono_left curry_le_prod)).congr fun p => ?_)⟩
  simp only [Function.comp, map_mul]
  exact congr(‖$(PartialClassEmbedding.op_move X.self.embed _ (u p.2).1) * $(((turn p.2).terms fun _ => c).symm) * $(PartialClassEmbedding.op_move X.self.embed _ (u p.2)⁻¹.1) - _‖)

end FormsAsCovers.Summit.Robustness.Compare
