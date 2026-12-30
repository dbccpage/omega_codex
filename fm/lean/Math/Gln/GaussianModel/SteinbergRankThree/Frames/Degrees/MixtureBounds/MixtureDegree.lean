import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.ChernoffBound
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Variety Finset Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {θ x ε : ℝ} {R T : Set Site} {N W K C X A Y : Ω.Sub Unit}
  {F : ℝ → Ω.Sub Unit} {Z : Sys Ω} {U : ℕ → Ω.Sub Unit}

theorem exists_twist (f : V.Finite (sys W K)) (r : R.Countable) (w : On Rᶜ W) (k : On Rᶜ K) (A : Ω.Sub Unit) :
    ∃ T C, Twist V T W K C ∧ T.Countable ∧ Disjoint R T ∧ On (R ∪ T) A := by
  have o := Sys.over_sys.1 f.over
  obtain ⟨C, c, l, z, -, e⟩ := V.polarised_const_rich.exists_compl_in (V.polarised_const_rich.swaps_iff_le_exchangeable.1 V.swaps o.2.1) o.1
  obtain ⟨g, fix, off⟩ := exists_perm_off_family (X := fun i : Bool => cond i W K) r (Bool.forall_bool.2 ⟨k, w⟩) fun _ : Unit => C
  obtain ⟨T, t, a, b, d, h⟩ := Site.exists_large ((eventually_on W).and ((eventually_on K).and ((eventually_on (perm g C)).and (eventually_on A))))
  refine ⟨T ∩ Rᶜ, perm g C, ⟨f, V.const.perm_mem _ c, ((perm g).mono l).trans_eq (fix true), ?_, by simp [e], On.inter a w, On.inter b k,
    On.inter d (off ())⟩, t.mono Set.inter_subset_left, by grind, On.mono h (by grind)⟩
  rw [← show perm g K = K from fix false, Emb.excess_hom_eq, excess_eq_rank_sub_rank_inf₂, inf_comm, z]; simp

theorem Twist.inf_kernel (t : Twist V T W K C) (l : W ⊓ K ≤ A) : W ⊓ (C ⊓ A ⊔ K) = W ⊓ A := by
  have := RankLattice.isModular (α := Ω.Sub Unit)
  conv_rhs => rw [← t.sup_eq, sup_comm, sup_inf_assoc_of_le _ l]
  rw [inf_comm W, sup_inf_assoc_of_le _ (inf_le_left.trans t.le), sup_comm, inf_comm]

theorem Twist.good (t : Twist V T W K C) (n : Nef ξ) (l : W ⊓ K ≤ A) (a : Tame V (sys W A))
    (d : ξ ⬝ V.chern (sys W A) ≤ exc W A * (ξ ⬝ V.cls (sys W K) + θ)) : Good V W K C (C ⊓ A) ∧ surplus ξ θ W K (C ⊓ A) ≤ 0 := by
  have f : V.field (C ⊓ A) := Class.inf _ (V.le t.const) (tame_sys.1 a).2.1
  have ⟨b, c⟩ := a.congr (Class.sup _ f t.field_K) (t.inf_kernel l)
  refine ⟨⟨inf_le_left, f, b⟩, sub_nonpos.2 ((n.dot_le c).trans ?_)⟩
  rwa [← excess_self_inf₃, t.inf_kernel l, excess_self_inf₃]

theorem Twist.excess_kernel (t : Twist V T W K C) (l : N ⊓ W ⊓ K ≤ A) (o : On Tᶜ Y) (y : Y ≤ N) : exc (Y ⊓ C) (N ⊓ C ⊓ A) = exc (Y ⊓ W) A := by
  conv_rhs => rw [← t.sup_eq, Indep.inf_sup (On.indep_compl t.on_C o).symm (On.indep_compl (Class.inf _ t.on_W t.on_K) o).symm]
  rw [excess_inf_right_of_le₂ (inf_le_inf_right _ y), exc, exc, sup_assoc, sup_eq_right.2 (show Y ⊓ (W ⊓ K) ≤ A by order)]

open Nullstellensatz in
theorem exists_shadow (k : SubField Ω) (o : On (R ∪ T) X) : ∃ F : ℝ → Ω.Sub Unit, ∀ p, k (F p) ∧ On R (F p) ∧ ∀ Y, k Y → On Tᶜ Y →
    exc (Y ⊓ X) (F p) ≤ p * exc Y (F p) ∧ p * exc (F p) Y ≤ exc (F p ⊓ X) Y := by
  obtain ⟨E, s, h⟩ := Shadow.exists_over (T := R) (U := R ∪ T) k (Shadow.lawSupportedIn_ind X) fun t => by
    rw [GaussianFoundations.Flag.ind_apply]; split_ifs <;> in_class
  refine ⟨E, fun p => ⟨(s.mem p).1, On.mono (h p) Set.inter_subset_left, fun Y y o => ?_⟩⟩
  replace o : On (R ∪ (R ∪ T)ᶜ) Y := On.mono o (by grind)
  have a := s.max p (Z := Y ⊔ E p) ⟨Class.sup _ y (s.mem p).1, Class.sup _ o (s.mem p).2⟩
  have b := s.max p (Z := E p ⊓ Y) ⟨Class.inf _ (s.mem p).1 y, Class.inf _ (s.mem p).2 o⟩
  simp only [GaussianFoundations.Flag.meanOn_ind] at a b
  constructor
  · grw [show Y ⊓ X ≤ X ⊓ (Y ⊔ E p) by order, excess_eq_rank_sub_rank_inf₂, show X ⊓ (Y ⊔ E p) ⊓ E p = X ⊓ E p by order, exc]; linarith
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ X, inf_assoc]; linarith

theorem Chain.mix {k : ℕ} [NeZero k] (c : Chain ξ θ x R N F Z k T W K C U) (nef : Nef ξ) {Q : Partition Ω (Fin k)} (q : Q.In V.const.toClass)
    (o : Q.In (On (R ∪ T)ᶜ)) (n : Twist V R N ⊥ N) (e : ∀ a, rk (Q a) = (k : ℝ)⁻¹) : Good V (N ⊓ W) K (N ⊓ C) (Q.mix fun a => U (a + 1)) ∧
      surplus ξ θ (N ⊓ W) K (Q.mix fun a => U (a + 1)) ≤ 0 ∧ x * rk C ≤ rk (Q.mix fun a => U (a + 1)) := by
  have t := n.source c.toTwist c.disjoint
  have u (a : Fin k) := o.off_compl (c.on (a + 1))
  have on (a : Fin k) : On (R ∪ T) (U (a + 1) ⊔ K) := Class.sup _ (c.on _) t.on_K
  have ⟨a, b⟩ := tame_mix q o t.const_W t.on_W on fun a => (c.good _).tame
  have s := Q.mix_sup_const u (o.off_compl t.on_K)
  have p : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  refine ⟨⟨Q.mix_le_iff'.2 fun a => inf_le_left.trans (c.good _).le, (q.mono V.le).mix fun a => (c.good _).field, s ▸ a⟩, ?_, ?_⟩
  · have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 p.le) c.degree
    grw [surplus, ← s, nef.dot_le b, Q.excess_mix_right (o.off_compl t.on_W) fun a => o.off_compl (on a)]
    simp only [sum_range, surplus, sum_sub_distrib, e, dot_sum, dot_smul, ← mul_sum, ← sum_mul] at this ⊢
    linarith
  simpa only [Q.rk_mix u, e, ← mul_sum, le_inv_mul_iff₀ p, mul_assoc, sum_range] using c.rank

theorem eventually_chernoff (e : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ (p : ℝ) (s : ℕ), 0 ≤ p → s ≤ k → (p + 2 * ε) * k ≤ s →
    (1 + ε * p) ^ k ≤ ε * (ε * (1 + ε) ^ s) := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-ε ^ 2)) (by simp [e])).eventually_le_const (mul_pos e e)]
    with k h p s p0 l m
  have a : Real.exp (ε - ε ^ 2) ≤ 1 + ε := (Real.le_log_iff_exp_le (by positivity)).1 <| (Real.one_sub_inv_le_log_of_pos (by positivity)).trans' <| by
    field_simp; nlinarith [pow_pos e 3]
  grw [← mul_assoc, ← h, ← a, add_comm, Real.add_one_le_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [Real.exp_le_exp]
  linear_combination ε * m + ε ^ 2 * (Nat.cast_le (α := ℝ)).2 l

theorem exists_slots (k : ℕ) [NeZero k] : ∃ (f : ℝ → Fin k) (_ : ∀ a, MeasurableSet (f ⁻¹' {a})), (∀ t > 0, k * (1 - t) < f t + 1) ∧
    ∀ a, (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).real (f ⁻¹' {a}) = (k : ℝ)⁻¹ := by
  have p : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  let f (t : ℝ) := Fin.ofNat k ⌊k * (1 - t)⌋₊
  have m : Measurable f := (measurable_from_nat (f := Fin.ofNat k)).comp (Measurable.nat_floor (by fun_prop))
  have e {t : ℝ} (h : 0 < t) : f t = ⌊k * (1 - t)⌋₊ := Nat.mod_eq_of_lt ((Nat.floor_lt' (NeZero.ne k)).2 (by nlinarith))
  refine ⟨f, fun a => m trivial, fun t h => e h ▸ Nat.lt_floor_add_one _, fun a => ?_⟩
  have l : (a : ℝ) + 1 ≤ k := mod_cast a.2
  have z : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have : f ⁻¹' {a} ∩ Set.Ioc 0 1 = Set.Ioc ((k - a - 1) / k : ℝ) ((k - a) / k) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc, div_lt_iff₀ p, le_div_iff₀ p, Fin.ext_iff]
    refine ⟨fun ⟨h, b, c⟩ => ?_, fun ⟨b, c⟩ => ?_⟩
    · rw [e b, Nat.floor_eq_iff (by nlinarith)] at h; constructor <;> linarith
    have t0 : 0 < t := by nlinarith
    rw [e t0, Nat.floor_eq_iff (by linarith)]; exact ⟨⟨by linarith, by linarith⟩, t0, by nlinarith⟩
  rw [MeasureTheory.measureReal_restrict_apply (m trivial), this, Real.volume_real_Ioc_of_le (by gcongr ?_ / _; linarith)]; ring

end SteinbergRankThree.Twisted
