import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.UnipotentConjugation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ThinDiagonals

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Diagonal Diagonal.Seeds Diagonal.True
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open Grand.Limit (IsConvex Divisors)
open Matrix (single)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {D : P → ℝ}

open Summit.Free Model.Over in
theorem term_mem (θ : X.F →+* X.F) (chart : ∀ {m D s}, s ∈ (X.self.variety m).𝒜 D → termMap late θ s ∈ (X.self.variety m).𝒜 D) :
    ∀ s ∈ X.self.all.sec D, (termMap late θ).compLeft ℕ s ∈ X.self.all.sec D := by
  intro s m
  have fn (s) : X.self.fn ((termMap late θ).compLeft ℕ s) = termMap late (termMap late θ) (X.self.fn s) := (termMap_mk late (termMap late θ) s).symm
  have exact {D Q} (q : X.Near D Q) {s : X.self.Ring} (m : ∀ n, s n ∈ (X.self.variety n).𝒜 (Q n)) : (termMap late θ).compLeft ℕ s ∈ X.self.all.sec D :=
    (Tests.Tower.mem_sec (T := X.self.tower) q).2 (.of_mem fun n => chart (m n))
  obtain ⟨g, e⟩ : ∃ g : X.self.Ring →+* X.self.Ring, (termMap late θ).compLeft ℕ = g := ⟨_, rfl⟩
  rw [e] at fn exact ⊢; clear e
  obtain rfl | ⟨V, Q, q, l, m⟩ := m
  · simp
  refine X.self.sec_le l ((Tests.Tower.mem_sec (T := X.self.tower) q).2 fun R N near => ?_)
  suffices z : Free.defect X.self (g s) R (V + R) = 0 by
    have t := tendsto_defect near (q.add near) (g s) 1
    rw [map_one, Module.End.one_eq_id, Submodule.map_id, ← Free.defect, z] at t
    exact t.congr fun n => congrArg _ (by ext; simp)
  have lim {V} (c : IsConvex V) := ENNReal.tendsto_ofReal ((X.tendsto_vol X.isConvex_first c).sub_const (X.vol V))
  simp only [sub_self, ENNReal.ofReal_zero] at lim
  refine le_zero_iff.1 ((ge_of_tendsto ((lim near.1).add (lim (q.add near).1)) (eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => ?_)).trans_eq (add_zero _))
  have big := X.isBig_first.smul p
  have gap {V} (c : IsConvex V) := gap_le (Y := X.self) (ε := X.vol (t • X.first + V) - X.vol V) c (Divisors.add_mem big.1 c)
    (by rw [sup_of_le_left (le_add_of_nonneg_left big.nonneg), sub_add_cancel])
  obtain ⟨N, n⟩ := X.exists_near big.convex
  obtain ⟨τ, a, b, u⟩ := Model.Over.exists_terms q n big.pos ((Tests.Tower.mem_sec (T := X.self.tower) q).2 m)
  obtain ⟨c, small, σ, e⟩ := Free.exists_unit (g τ)
  rw [fn, norm_hom, isUnit_iff_rank.1 u, sub_self, norm_le_zero_iff] at small
  have null : Free.defect X.self (-g s * X.self.const c) R (V + R) ≤ 0 := by
    grw [Free.defect, map_mul, Module.End.mul_eq_comp, Submodule.map_comp, Rk.map_left, Rk.anti_right bot_le, Free.Rk_map_le (Divisors.unit_mem (zero_mem _)) near.1 (Free.const_mem _ c),
      fn_const, small]
    simp
  grw [← σ.mul_inv_cancel_right (g s), defect_mul _ _ _ R, defect_inv near.1, e, defect_le (add_mem (exact n a) (X.self.sec_le big.nonneg (Free.const_mem _ c))), gap near.1,
    mul_add, ← sub_neg_eq_add (_ * _), ← neg_mul, defect_sub, null, ← map_mul, defect_le (exact (q.add n) b), add_comm V, add_assoc, gap (q.add near).1, add_zero]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] (B : Fibred 𝓖 X ι)

abbrev uncovered : Subring X.F := True.field (range (emb B.L X.F) ∪ ⋃ i, range (B.T.f i))

abbrev based : Set X.self.Fn := range (twice (emb B.L X.F))

theorem copy_mem (g : 𝔖) : ∀ a ∈ range (emb B.L X.F) ∪ ⋃ i, range (B.T.f i), g • a ∈ range (emb B.L X.F) ∪ ⋃ i, range (B.T.f i) := by
  rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩); exacts [.inl ⟨g • a, map_smul ..⟩, .inr (mem_iUnion.2 ⟨i, g • a, map_smul ..⟩)]

structure IsTurn (φ : X.F →+* X.F) (θ : Twister X) : Prop where
  terms (z) : θ.fn (mk₂ z) = mk₂ (φ <| z ·)
  old : ∀ a ∈ uncovered B, φ a = ev a

variable {B} [NeZero d] (h : B.IsPlain)
include h

theorem exists_exact {k : ℕ} (κ : Matrix (Fin k) (Fin k) ℚ →+* X.k) (c : AddChar B.T.E (Matrix (Fin k) (Fin k) ℚ))
    (low : ∀ w i j, i ≤ j → c w i j = (1 : Matrix (Fin k) (Fin k) ℚ) i j) : ∃ φ θ, IsTurn B φ θ ∧ ∀ w, φ (B.T.z w) = B.T.z w * od (emb X.k X.F (κ (c w))) := by
  obtain ⟨j, tower⟩ := Variety.exists_lift (emb B.L X.F) (emb X.k X.F) fun a => B.le (B.const ⟨a, rfl⟩)
  obtain ⟨θ, old, new⟩ := B.T.exists_twist h.add ((j.toRingHom.comp κ).toMonoidHom.compAddChar c)
  let e := (od.comp (emb X.k X.F).toRingHom).comp κ
  replace new (w) : θ (B.T.z w) = B.T.z w * e (c w) := (new w).trans (congrArg (_ * od ·) (tower _))
  have fix (w) : ev (B.T.z w) = B.T.z w := B.T.scalar ..
  have core (f) (m : f ∈ B.core) := old f (field_mono (union_subset_union_left _ B.le) m)
  have term (w f) (m : f ∈ B.core) : θ (B.T.z w * f) = B.T.z w * ev f * e (c w) := by rw [map_mul, new, core f m]; exact (commute_evenEmbedding_oddEmbedding ..).symm.right_comm _
  have tri := unipotent (e := fun i => e (.single i i 1)) (by rw [← map_sum, Matrix.sum_single_one, map_one]) (fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm) (by simp [← map_mul]) θ B.T.top <| by
    rw [union_right_comm]
    rintro a (m | ⟨w, rfl⟩) i j l; · simp [old a (subset_field _ m)]
    rw [new, fix, ← mul_sub_one, ← (Apart.of_fixed (B.T.scalar · w)).commute.left_comm, mul_assoc, ← e.map_one, ← map_sub, ← map_mul, ← map_mul]
    simp [low w i j l]
  let Θ : X.self.Fn →+* X.self.Fn := termMap late (termMap late θ)
  have mk (z) : Θ (mk₂ z) = mk₂ (θ <| z ·) := by simp [Θ, mk₂_apply]
  have chart {m D s} (k : s ∈ (X.self.variety m).𝒜 D) := twist_mem (X.self.variety m) θ (fun a => (core _ (B.small_mem (B.const ⟨a, rfl⟩))).trans (True.hom_move ..).symm)
    (fun ε q => (h.pad m (half_pos q)).mono fun i ⟨y, l, h⟩ => by
      obtain ⟨v, a, b, n⟩ := exists_gcd (θ y) (ev y)
      refine ⟨v, by simp only [norm_hom] at n; linarith, fun D s k => ?_⟩
      obtain ⟨w, f, m, dvd⟩ := h D s ((((X.chart m).pad_map (K := X.k) (K' := X.k) (.id _) D i).trans (image_id _)).le k)
      refine ⟨(((c.val_isUnit w).map κ).map od).unit, (((Dvd.intro _ a).trans (map_dvd θ dvd)).sub (((Dvd.intro _ b).trans (map_dvd ev dvd)).mul_right (e (c w)))).trans (dvd_of_eq ?_)⟩
      rw [map_sub, map_sub, term w f m, map_mul, fix, sub_mul, sub_sub_sub_cancel_right]
      exact congrArg (θ s - ev s * ·) (True.hom_move (emb X.k X.F) ..).symm) k
  have const (a) : θ (emb X.k _ a) = emb X.k _ (ev a) := (core _ (B.small_mem (B.const ⟨a, rfl⟩))).trans (True.hom_move ..).symm
  have smul (g : 𝔖) (a) : θ (g • a) = TestsBoundedBy.spare g • θ a := field_le (isSub_eq (θ.comp (MulSemiringAction.toRingHom 𝔖 _ g)) ((MulSemiringAction.toRingHom 𝔖 _ (TestsBoundedBy.spare g)).comp θ)) (by
    rw [union_right_comm]
    rintro a (m | ⟨w, rfl⟩) <;> change θ (g • _) = TestsBoundedBy.spare g • θ _
    · rw [old _ (subset_field _ (copy_mem B g a m)), old _ (subset_field _ m), spare_ev]
    rw [B.T.scalar, new, smul_mul', B.T.scalar]; exact congrArg _ (smul_od_eq ..).symm) (B.T.top.ge trivial)
  let p (i : ℕ) : Matrix (Fin k) (Fin k) ℚ := .diagonal fun k => if k < i then 1 else 0
  replace tri (i s) : e (p (i + 1)) * (θ s - ev s) * (1 - e (p i)) = 0 := by
    rw [← map_one e, ← map_sub, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    simp only [p, ← Matrix.sum_single_eq_diagonal, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> simp only [sub_self, sub_zero, Matrix.single_zero, map_zero, mul_zero, zero_mul]
    exact tri s _ _ (by omega)
  refine ⟨θ, ⟨(termMap late θ).compLeft ℕ, Θ, fun s => (termMap_mk late (termMap late θ) s).symm, term_mem θ chart _, fun c => funext fun n => ?_, fun g s => funext fun n => ?_, k, _,
    IsFlag.map (e := p) ⟨by simp [p], by simp [p], by simp only [p, Matrix.diagonal_mul_diagonal, ite_zero_mul_ite_zero, lt_min_iff, mul_one, implies_true]⟩ κ,
    fun i s => funext fun n => ?_⟩, ⟨mk, old⟩, new⟩
  · obtain ⟨a, eq⟩ := UltraPower.mk_surjective late (c n)
    change termMap late θ (UltraPower.map late (emb X.k X.F) (c n)) = UltraPower.map late (emb X.k X.F) (ev (c n))
    simp only [← eq, ev_mk, UltraPower.map_mk, termMap_mk]; exact congrArg _ (funext fun _ => const _)
  · obtain ⟨a, eq⟩ := UltraPower.mk_surjective late (s n)
    change termMap late θ (g • s n) = TestsBoundedBy.spare g • termMap late θ (s n)
    simp only [← eq, UltraPower.smul_mk, termMap_mk]; exact congrArg _ (funext fun _ => smul ..)
  obtain ⟨a, eq⟩ := UltraPower.mk_surjective late (s n)
  change UltraPower.mk late (fun _ => e _) * (termMap late θ (s n) - ev (s n)) * (1 - UltraPower.mk late fun _ => e _) = 0
  rw [← eq, termMap_mk, ev_mk, ← map_one (UltraPower.mk (F := X.F) late), ← map_sub, ← map_sub, ← map_mul, ← map_mul]
  exact (congrArg _ (funext fun q => tri i (a q))).trans (map_zero _)

theorem exists_ratio (w) : ∃ q : ℕ × ℕ → X.Fˣ, mk₂ (q · |>.1) ∈ secs X 0 ∧ ∀ p, B.T.z w * q p ∈ uncovered B := by
  obtain ⟨m, -, -, some⟩ := h.chart w
  choose q unit narrow mem using fun k : ℕ => some _ (Model.sections_le_systems .zero ((Model.hasBasis_systems (X := X) _).mem_of_mem (Nat.one_div_pos_of_nat (n := k))))
  exact ⟨fun p => (unit p.2).unit, (mk_mem_secs' (Divisors.unit_mem (zero_mem _))).2 ((Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun ε p =>
    (tendsto_snd_pairFilter.eventually (Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p))).mono fun p l =>
      (Model.IsSystem.isNearly (narrow p.2) rfl).mono l le_rfl), fun p => field_mono (union_subset_union_left _ B.le) (mem p.2)⟩

theorem exists_turn (A : Finset B.T.E) {ε : ℝ} (pos : 0 < ε) : ∃ (φ θ : _) (u : X.Fˣ), IsTurn B φ θ ∧ X.self.IsNearly ε 0 (X.self.embed u) ∧
    ∀ w, ∃ f ∈ uncovered B, w ∈ A → ‖od u.1 * φ (B.T.z w) * od u⁻¹.1 - f‖ ≤ ε := by
  obtain ⟨k, _, c, σ, ψ, bad, tri, few, good⟩ := PartialClassEmbedding.exists_pascal A pos
  obtain ⟨κ⟩ := Transport.Toeplitz.nonempty_units X.k (Fin k)
  obtain ⟨φ, θ, turn, new⟩ := exists_exact h (.comp od κ) c tri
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
  refine ⟨φ, θ, u, turn, narrow, fun w => ?_⟩
  by_cases m : w ∈ A; swap; · exact ⟨0, zero_mem _, m.elim⟩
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

theorem nonempty_turns : Nonempty (Turns (based B) (uncovered B : Set X.F)) := by
  classical
  obtain ⟨w, onto⟩ := exists_surjective_nat B.T.E
  choose φ θ u turn narrow f mem near using fun k : ℕ => exists_turn h ((Finset.range k).image w) (Nat.one_div_pos_of_nat (n := k))
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨K, _, j, range⟩ := exists_subfield (emb X.k X.F) (swaps_range _ _) (fun _ m => subset_field _ (.inl (B.le (B.const m)))) (copy_mem B)
  let Ψ : X.F →+* UltraPower X.F late := (UltraPower.mk late).comp (.pi fun k => .comp (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct ((u k).map od.toMonoidHom))) (φ k))
  have iff (c) : Ψ c ∈ (UltraPower.map late j).toRingHom.range ↔ ∃ f : ℕ → uncovered B, Agree late.1 (fun k => od (u k).1 * φ k c * od (u k)⁻¹.1) (f ·) := by
    have eq (z) : UltraPower.map late j (.mk late z) = Ψ c ↔ Agree late.1 (fun k => od (u k).1 * φ k c * od (u k)⁻¹.1) (j <| z ·) := by
      rw [UltraPower.map_mk, eq_comm, ← sub_eq_zero, RingHom.comp_apply, ← map_sub, UltraPower.mk_eq_zero, tendsto_zero_iff_norm_tendsto_zero]; rfl
    refine (UltraPower.mk_surjective late).exists.trans ⟨fun ⟨z, e⟩ => ⟨fun k => ⟨_, range.le ⟨z k, rfl⟩⟩, (eq z).1 e⟩, fun ⟨f, a⟩ => ?_⟩
    choose z e using fun k => range.ge (f k).2
    exact ⟨z, (eq z).2 (by simpa only [e])⟩
  have all (c) := (iff c).1 <| field_le ((isSub_range _).comap Ψ) (by
    rw [union_right_comm]
    rintro a (m | ⟨v, rfl⟩)
    · exact (iff a).2 ⟨fun _ => ⟨ev a, copy_mem_field (copy_mem B) _ (subset_field _ m)⟩, by
        simpa only [(turn _).old a (subset_field _ m), ← (commute_evenEmbedding_oddEmbedding a _).eq, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] using .rfl⟩
    obtain ⟨v, rfl⟩ := onto v
    exact (iff _).2 ⟨fun k => ⟨_, mem k (w v)⟩, squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (Nat.hyperfilter_le_atTop ((eventually_gt_atTop v).mono fun k l => near k _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l)))) lim⟩) (B.T.top.ge trivial)
  obtain ⟨z, frac, agree, unit⟩ := exists_fractions (X := X) (l := late.1) (s := (X.self.embed <| u ·)) (Divisors.unit_mem (zero_mem _))
    ((Model.Over.hasBasis_nearby _).tendsto_right_iff.2 fun ε p => (lim.eventually_le_const p).mono fun k l => (narrow k).mono l le_rfl)
  choose v eq using unit (tendsto_const_nhds.congr fun k => (isUnit_iff_rank.1 ((u k).isUnit.map _)).symm)
  obtain rfl := funext eq
  refine ⟨_, (θ ·.2), fun p => ((v p).map od.toMonoidHom)⁻¹, AreFractions.inv fun ε p => (frac ε p).mono fun _ => .copy _, fun p => ?_, fun c => ?_⟩
  · rintro _ ⟨s, rfl⟩
    have e : (θ p.2).fn (twice (emb B.L X.F) s) = ev (twice (emb B.L X.F) s) := by
      obtain ⟨s, rfl⟩ := mk₂_surjective s
      change (θ p.2).fn (twice _ _) = move _ _
      rw [twice_mk, (turn _).terms, move_mk₂]; exact congrArg _ (funext fun _ => (turn _).old _ (subset_field _ (.inl ⟨_, rfl⟩)))
    exact ⟨e, commute_evenEmbedding_oddEmbedding ..⟩
  obtain ⟨f, near⟩ := all c
  have inv : Agree ((𝓝[>] 0).curry late.1) (fun p => (v p)⁻¹.1) fun p => X.self.embed (u p.2)⁻¹.1 := by
    simpa only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, Units.inv_mul_cancel_left] using
      ((Agree.rfl (a := fun p => (v p)⁻¹.1)).mul agree.symm).mul (.rfl (a := fun p => X.self.embed (u p.2)⁻¹.1))
  refine ⟨(f ·.2), (((agree.map od).mul .rfl).mul (inv.map od)).trans ((Tendsto.comp (near.map X.self.embed.toRingHom) (tendsto_snd.mono_left curry_le_prod)).congr fun p => ?_)⟩
  simp only [Function.comp, map_mul]
  exact congr(‖$(PartialClassEmbedding.op_move X.self.embed _ (u p.2).1) * $(((turn p.2).terms fun _ => c).symm) * $(PartialClassEmbedding.op_move X.self.embed _ (u p.2)⁻¹.1) - _‖)

end FormsAsCovers.Summit.Robustness.Compare
