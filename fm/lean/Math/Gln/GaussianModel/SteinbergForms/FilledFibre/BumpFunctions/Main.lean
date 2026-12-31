import Gln.GaussianModel.SteinbergForms.FilledFibre.BumpFunctions.StageFraction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SequenceSections

noncomputable section
namespace SteinbergForms.Leaf.Bumps
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory Filling.Limit
open Filling (Divisor Limited limitBoundedOperator limFun IsScaled)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {I O : Type} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V]

theorem ball_le_limitBoundedOperator {a : I → Bop K} {s : ℝ} (l : Limited 𝒰 a) (h : ∀ t > s, ∀ r < 1, ∀ᶠ i in 𝒰, r ≤ (a i).count t) : ball s ≤ (limitBoundedOperator V a).lattice := by
  have : 1 ≤ (limitBoundedOperator V a).count s := le_of_forall_lt_imp_le_of_dense fun r o => not_lt.1 fun k => by
    obtain ⟨ε, k, e⟩ := exists_between k
    obtain ⟨θ, p, k⟩ := Bop.exists_small_of_count k
    obtain ⟨t, p, q⟩ := exists_between p
    obtain ⟨u, q, v⟩ := exists_between q
    have z := sub_pos.2 q
    have := ge_of_tendsto ((Filling.tendsto_len_limitBoundedOperator V u l).sub (Filling.tendsto_len_limitBoundedOperator V t l))
      ((h t p r o).mono fun i h => (mul_le_mul_of_nonneg_left h z.le).trans ((a i).len_sub_len_mem q.le).1)
    exact e.not_ge ((le_of_mul_le_mul_left (this.trans (Bop.len_sub_len_mem _ q.le).2) z).trans (k.count_le v))
  obtain ⟨b, d, p, -, r, -⟩ := (limitBoundedOperator V a).exists_right_inverse s
  have e := sub_eq_zero.1 (Bop.rank_eq_zero.1 ((1 - limitBoundedOperator V a * b).rank_nonneg.antisymm' (by rw [Bop.rank_one_sub p.idem]; linarith)))
  simpa [← e] using (twist s).toLax.mono (d.lattice_mul_le (limitBoundedOperator V a))

variable [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L}
  {D : Divisor (m + 1)} {c : ℝ} {A U : Set G}

theorem eventually_frac {P : Outline} [P.Slight m] {f y k S Ω} (h : Filling.IsBump (L.toG.prod L.toSL).range y (k • D) (k * c) A f)
    (centre : P.area.centre = Roots.up y) (k0 : 0 < k) (c0 : 0 < c) (nef : 0 ≤ Divisor.deg D) (opn : IsOpen A) (cpt : IsCompact (closure A))
    (b : Filling.Stage.Back L) (u : U ∈ 𝓝 1) (F : Fresh C (C.room 4) S Ω) : let s := P.spec (wallsOf D)
    ∀ᶠ d in s.designs G, Level.Eventually C P fun N => ∃ a, (∀ x, (a x).On (S ∪ Ω \ (C.room 4 ∪ S))) ∧
      N.IsFrac b (1, 0) d (wallsOf D) (D + (2 * P.slack) • coordinateWallSum m) a ∧ ∀ x, x.2 ∈ s.set N.depth → Serves L f D k c A U s.loss s.err x (a x) := by
  intro s
  obtain ⟨g, swap⟩ := Filling.Stage.exists_swap (S := C.room 4 \ C.room 3) ((C.countable 4).mono sdiff_subset) (F.countable.mono (by grind)) F.spare
    (Set.disjoint_left.2 fun _ a b => b.2 (.inl a.1))
  filter_upwards [eventually_bump C.two h centre k0 c0 nef opn cpt b s rfl u, (P.spec ∅).eventually_stage_bound b C.two] with d x z
  filter_upwards [x, z] with q x z
  refine .of_forall fun X => x.mono fun Q x α β => ?_
  let N : Level C P := ⟨q, X, Q, α, β⟩
  obtain ⟨p, o, r⟩ := N.exists_cut.choose_spec
  have sub : C.room 3 ⊆ C.room 4 := C.room.mono (by simp)
  obtain ⟨t⟩ := z Q (L.sites ∪ C.room 2 \ C.room 1) _ S N.cut (C.countable 3) (F.countable.mono (subset_union_right.trans subset_union_left)) F.infinite
    (F.disjoint.mono_left sub) subset_union_left (union_subset (C.sites_subset 3) (sdiff_subset.trans (C.room.mono (by simp))))
    ((C.infinite 1).mono fun x k => ⟨.inr k, fun i => k.2 (C.sites_subset 1 i)⟩) p
    (o.mono fun x k => ⟨C.room.mono (by simp) k.1, not_or_intro k.2 (·.2 k.1)⟩) ((div_pos (inv_pos.2 C.unit_pos) N.copies_pos).trans_eq r.symm)
  have := exists_enlarge t swap (by have := Set.disjoint_left.1 F.disjoint; rw [Set.disjoint_left]; clear * - this sub; grind)
  rw [union_sdiff_cancel sub] at this; obtain ⟨T, e⟩ := this
  obtain ⟨φ, v, sharp, on, ov, dv, H⟩ := x (T.restrict (Finset.empty_subset _) le_rfl) (show T.fractionData.narrow.On _ from e ▸ t.fractionData.on_narrow) (C.sites_subset 3) sub
    (C.infinite 3)
  exact ⟨_, T.fractionData.on_frac (on.mono (subset_union_left.trans subset_union_left)) ov le_rfl,
    ⟨_, T, φ, v, sharp, on, ov.mono T.fractionData.fractionConstruction.disjoint.subset_compl_left, dv, rfl⟩, fun x i => T.frac_restrict (Finset.empty_subset _) le_rfl i.1 v φ ▸ H x i⟩

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {out : I → O} {Z : Levels C 𝒰 out} {y : O → Roots Cl}

theorem _root_.SteinbergForms.Filling.Limit.Levels.Orders.bumps [(m + 1).AtLeastTwo] [Unbounded (𝒰 : Filter I)] (R : Z.Orders)
    (h : ∀ o, (Z.outline o).area.centre = Roots.up (y o)) : ((R.twigs h).filled V).Bumps := by
  rintro D c A f k c0 k0 opn cpt ⟨r, r1, bump⟩ nef
  have := L.second; have := R.slight
  obtain ⟨⟨U, basis⟩, S, Ω, F⟩ := And.intro (𝓝 (1 : G)).exists_antitone_basis (exists_fresh (C := C) (C.countable 4) le_rfl)
  have poles (t : ℝ) : (D + t • coordinateWallSum m).support ⊆ wallsOf D := by
    classical exact Finsupp.support_add.trans (Finset.union_subset (support_subset D) (Finsupp.support_smul.trans (support_coordWallDivisor_subset D)))
  choose d made works small using fun o => have := ((Z.outline o).spec (wallsOf D)).neBot R.back
    ((eventually_imp_distrib_left.2 fun b => eventually_frac (f := f o) b (h o) (k0 o) c0 nef opn cpt R.back (basis.mem ⌈(Z.outline o).slack⁻¹⌉₊) F).and
      ((Level.eventually_works C (Z.outline o) R.back (1, 0) (R.asks o) (poles (2 * (Z.outline o).slack))).and (Spec.eventually_small _ univ_mem one_pos))).exists
  let Good (o) (N : Level C (Z.outline o)) (a) := let s := (Z.outline o).spec (wallsOf D)
    N.IsFrac R.back (1, 0) (d o) (wallsOf D) (D + (2 * (Z.outline o).slack) • coordinateWallSum m) a ∧
      ∀ x, x.2 ∈ s.set N.depth → Serves L (f o) D (k o) c A (U s.size) s.loss s.err x (a x)
  replace made := Z.fine (p := fun o N => Filling.IsBump (L.toG.prod L.toSL).range (y o) (k o • D) (k o * c) A (f o) →
      ∃ a : {a : G × Pt (m + 1) → Bop K // ∀ x, (a x).On (S ∪ Ω \ (C.room 4 ∪ S))}, Good o N a.1) fun o => (eventually_imp_distrib_left.2 (made o)).mono fun _ h =>
    (eventually_imp_distrib_left.2 h).mono fun _ h => (eventually_imp_distrib_left.2 h).mono fun _ h α β b => exists_subtype (h b α β)
  have : Nonempty {a : G × Pt (m + 1) → Bop K // ∀ x, (a x).On (S ∪ Ω \ (C.room 4 ∪ S))} := ⟨0, by simp⟩
  rw [Ultrafilter.coe_map, eventually_map] at bump
  obtain ⟨a, good⟩ := skolem.1 ((bump.and made).mono fun _ h => h.2 h.1.1)
  have frac : R.Frac (1, 0) (wallsOf D) D (a ·) := ⟨⟨_, union_subset F.disjoint.subset_compl_left fun _ h k => h.2 (.inl k), F.countable.mono (by clear * -; grind),
    fun i => (a i).2⟩, _, fun o => ((d o).leaves, (d o).modulus), ⟨fun o => poles (2 * (Z.outline o).slack), support_subset D, fun l => by
      simpa using ((Z.slack_arbitrarily_small.const_mul 2).mul_const (coordinateWallSum m l)).const_add (D l)⟩, fun o => ⟨(small o).2.2.1, (small o).2.2.2.2.1⟩,
    good.mp ((Z.fine (p := fun o N => ∀ a, N.IsFrac R.back (1, 0) (d o) _ (D + (2 * (Z.outline o).slack) • coordinateWallSum m) a → Divisor.Ample _ → N.Works ..) works).mono
      fun i w g => w _ g.1 (ample_add_smul_coordWallDivisor nef (mul_pos two_pos (Z.plan i).slack_pos)))⟩
  have reg : (fun i => (a i).1) ∈ ((R.twigs h).filled V).regular D := ⟨1, _, frac.mem, one_smul ..⟩
  refine ⟨_, ⟨((R.twigs h).filled V).regular_mem reg, ?_⟩, ?_⟩
  · obtain ⟨W, l⟩ := frac.deep
    exact eventually_of_mem (Z.stages.pts_large V W) fun (x : I → G × Pt (m + 1)) i => (deep_limitBoundedOperator V (l x i)).trans_eq (by
      simp only [Filling.limMetric_gauss, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, neg_neg]; rfl)
  obtain ⟨W, lim⟩ := (Filling.Scene.plain frac.mem).limited.exists
  filter_upwards [Z.stages.pts_large V W, Z.stages.pts_large V (wallsOf D)] with (x : I → G × Pt (m + 1)) w p g t (T : Tendsto (fun i => (x i).1) _ _)
  have size := tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨Z.slack_arbitrarily_small, .of_forall fun i => (Z.plan i).slack_pos⟩))
  replace good := (good.and (Z.mem_zone size p)).mono fun i h => h.1.2 (x i) h.2
  have near {N} (n : N ∈ 𝓝 g) : ∀ᶠ i in 𝒰, ∀ u ∈ U ⌈(Z.plan i).slack⁻¹⌉₊, (x i).1 * u ∈ N := by
    obtain ⟨_, a, _, b, l⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (g, (1 : G)) g (mul_one g) n)
    filter_upwards [T a, size.eventually (basis.eventually_subset b)] with i a b u m using l (mk_mem_prod a (b m))
  have O := Z.tendsto_ordAt p (support_subset D)
  have E (n : ℝ) := (Z.slack_arbitrarily_small.const_mul 4).mul ((Z.tendsto_ordAt p (support_coordWallDivisor_subset D)).add_const n)
  simp only [mul_zero, zero_mul] at E
  refine ⟨fun l H => Bop.deep_iff.1 (deep_limitBoundedOperator V fun s e => ?_), ?_⟩
  · obtain ⟨⟨N, cN, nN⟩, ⟨ρ, ρ1, bd⟩, δ, δ0, off⟩ := And.intro (exists_compact_mem_nhds g) (And.intro p.1.2 Z.off)
    have B {r} (l : r < 1) : Bounded {z : Pt (m + 1) | ‖z.entry‖ ≤ r ∧ δ ≤ ‖Roots.log z.base‖} := ⟨r, l, δ, δ0, fun _ => id⟩
    obtain ⟨M, cM, mM⟩ := (B ρ1).exists_isCompact (B r1)
    have one (γ) : ∀ᶠ i in 𝒰, ∀ u ∈ U ⌈(Z.plan i).slack⁻¹⌉₊, L.toG γ * (x i).1 * u ∈ A →
        ‖f (out i) (L.toSL γ • (x i).2)‖₊ ≤ pw (t - ordAt (x i).2 D) ^ k (out i) := by
      by_cases m : L.toG γ * g ∈ closure A; · exact (H _ ⟨γ, rfl⟩ m).mono fun _ h _ _ _ => h.trans_eq (bound_rpow ..)
      exact (near ((isClosed_closure.isOpen_compl.preimage (continuous_const_mul _)).mem_nhds m)).mono fun _ h u a b =>
        (h u a (subset_closure (by simpa only [mul_assoc] using b))).elim
    filter_upwards [good, bump, bd, off, p.1.base, near nN, (L.proper (cpt.mul cN.inv) cM).eventually_all.2 fun γ _ => one γ,
      ((O.const_sub t).sub (E 2)).eventually_const_le (e.trans_eq (sub_zero _).symm)] with i good bump bd off base near all e
    refine (good.deep l fun γ u a b => not_lt.1 fun o => o.not_ge (all γ ⟨⟨_, subset_closure b, _, inv_mem_inv.2 (near u a), by group⟩, ?_⟩ u a b)).mono e
    replace off := off _ (Z.disc_subset i base)
    exact mM _ _ ⟨bd, off⟩ ⟨bump.2 _ (nnnorm_pos.1 o.pos), by rwa [base_move]⟩
  rintro l _ ⟨γ, rfl⟩ i H
  refine ball_le_limitBoundedOperator V (lim x w) fun s e r o => ?_
  filter_upwards [good, H, near ((opn.preimage (continuous_const_mul _)).mem_nhds i), ((E 4).const_add t).eventually_le_const ((add_zero t).trans_lt l),
    ((O.const_sub t).add ((Z.slack_arbitrarily_small.const_mul 4).const_mul 3)).eventually_le_const (lt_of_eq_of_lt (by simp; rfl) e),
    (((Z.slack_arbitrarily_small.const_mul (4 * (m + 1) : ℝ)).const_mul 4).const_sub 1).eventually_const_le (o.trans_eq (by simp))] with i good H near l e o
  exact o.trans ((good.count γ l (fun u m => (mul_assoc _ _ u).symm ▸ near u m) ((bound_rpow ..).ge.trans H)).trans (Bop.count_mono _ e))

end SteinbergForms.Leaf.Bumps
