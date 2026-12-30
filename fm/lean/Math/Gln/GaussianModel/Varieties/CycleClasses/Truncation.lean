import Gln.GaussianModel.Varieties.CycleClasses.ConcentratedComplex
import Gln.GaussianModel.Varieties.CycleClasses.Convolution
import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Limits Family Cut

variable {R : Type} {I : Type*} [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {s : Stages S I} {o : Order I}
  {M : Family X R I} {y : I → ClassSpace X R} {N : I → ℝ}

theorem Kernel.schanuel (K : Kernel X s N) {m} (h : Res o (s.axes X) (m + 1) (K.conv M) y) :
    ∃ A B : Family X R I, (∀ i, Seq (B i) (K.free M 1 i) (K.conv M i)) ∧ Res o (s.axes X) m A (fun i => (K.free M 1 i).cl - y i) ∧ Near o (s.axes X) A B := by
  let p (i) : K.free M 1 i ⟶ K.conv M i := Rep.pushMap (Rep.toCoker _) _
  have onto (i) : Surjective (p i).hom := (X.snd X).pushMap_surjective (Submodule.mkQ_surjective _)
  refine (h.schanuel s.ample (K.free_honest_axes 1) p onto fun i B v l => ?_).imp fun A h => ⟨_, fun i => seq_ker _ (onto i), h⟩
  obtain ⟨u, b, -⟩ := exists_free (Y := X) (M i) ((K.cx i).V 1) (K.tw 1 • (s.axes₂ X i).deg)
  have := (epi_rep v).2 l
  exact (Projective.of_iso (Rep.isoOfBijective u b) inferInstance).factors (p i) v

variable (X s) in
def Stages.polar (i : I) : Polar X S.width := ⟨s.axes X i, e.polarises (s.pos i)⟩

theorem Faint.all {E : I → Cx X R} (f : ∀ i, isFin _ (E i)) {p : ℤ} (h : ∀ q ∈ Finset.Icc (p - 4 * (S.width + 1)) (p + 4 * (S.width + 1)), Faint o (s.axes X) E q) (j : ℤ) :
    o fun i => ((E i).hl (j • (s.axes X i).deg) p).toReal := by
  obtain ⟨b, h⟩ := eventually_atTop.1 ((eventually_all_finset _).2 h)
  obtain ⟨ε, small, le⟩ := o.window (Finset.Iic S.width ×ˢ _) (fun _ _ => ENNReal.toReal_nonneg) fun a m => h (a.1 + b) (by omega) a.2 (Finset.mem_product.1 m).2
  obtain ⟨C, H⟩ := exists_cohomologyLength_le_near (Axes.space S.width) (j - b)
  refine o.le (o.mul C.cast_nonneg small) fun i => ?_
  have k (a q) : (((s.polar X i).axes.toSpace.push R).obj (((s.polar X i).toLarge R).obj ((Cx.twist X R (b • (s.axes X i).deg)).obj (E i)))).hl a q =
      (E i).hl ((a + b) • (s.axes X i).deg) q := by simp [add_smul]; rfl
  have := H R _ p (.ofReal (ε i)) fun q l m n => (k ..).trans_le <| (ENNReal.ofReal_toReal (Cx.cohomologyLength_ne_top (f i) _ _)).ge.trans <|
    ENNReal.ofReal_le_ofReal (by simpa [Axes.space] using le i (m, q) (by simp; grind))
  rw [k, sub_add_cancel, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul C.cast_nonneg] at this
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg C.cast_nonneg (ENNReal.toReal_nonneg.trans (le i (0, p) (by simp; omega)))) this

variable (o s) in
structure Cuts (E B : I → Cx X R) (b a : ℤ) : Prop where
  fin (i) : isFin _ (B i)
  ext (i) : ∃ A, IsExt A (E i) (B i) ∧ ∀ p > a, A.ExactAt p
  exact (i) : ∀ p < b, (B i).ExactAt p
  faint : ∀ p < 0, Faint o (s.axes X) B p

variable (X R) in
theorem exists_top : ∃ (C : ℕ) (A B : (S.ι → ℕ) → ℤ → Cx X R → Cx X R), ∀ u (h : ∀ j, 0 < u j) q E, isFin _ E → let P : Polar X S.width := ⟨e.axes u, e.polarises h⟩
    IsExt (A u q E) E (B u q E) ∧ isFin _ (A u q E) ∧ isFin _ (B u q E) ∧ (∀ p > q + C, (A u q E).ExactAt p ∧ ∀ a, (A u q E).hl a p = 0) ∧
    (∀ p < q - C, (B u q E).ExactAt p ∧ ∀ a, (B u q E).hl a p = 0) ∧ ∀ p, P.row (A u q E) p + P.row (B u q E) p ≤ C * ∑ l ∈ .Icc (-C : ℤ) C, P.row E (p + l) := by
  obtain ⟨m, good⟩ := (Jets.eventually_goodFrom X X.O).exists
  obtain ⟨C, H⟩ := exists_cut S.width m
  have this (u) (h : ∀ j, 0 < u j) (q) (E : Cx X R) (f : isFin _ E) := H ⟨e.axes u, e.polarises h⟩ (fun n l => by
    obtain ⟨n, rfl⟩ := exists_add_of_le l
    have := (good u h (n • u)).higher; rwa [unit_nsmul, ← add_nsmul] at this) f q
  have _ : Nonempty (Cx X R) := ⟨(Cx.of X R).obj (X.O.times R R)⟩
  choose! A B h using this
  exact ⟨C, A, B, h⟩

variable (X R) in
@[irreducible] def truncationMargin : ℕ := 3 * (exists_top R X).choose + 13 * (S.width + 1)

@[irreducible] def top : (S.ι → ℕ) → ℤ → Cx X R → Cx X R := (exists_top R X).choose_spec.choose_spec.choose

theorem cuts_top {E : I → Cx X R} {q : ℤ} (f : ∀ i, isFin _ (E i)) (l : q + truncationMargin R X < 0) (h : ∀ p < 0, q - truncationMargin R X ≤ p → Faint o (s.axes X) E p) :
    Cuts s o E (fun i => top (s.u i) q (E i)) (q - truncationMargin R X) (q + truncationMargin R X) := by
  have := (exists_top R X).choose_spec.choose_spec.choose_spec
  unfold truncationMargin top at *
  generalize (exists_top R X).choose_spec.choose_spec.choose = B at *
  generalize (exists_top R X).choose_spec.choose = A at *
  generalize (exists_top R X).choose = C at *
  choose t a b top bot row using this
  have fin (i) := b _ (s.pos i) q _ (f i)
  refine ⟨fin, fun i => ⟨_, t _ (s.pos i) q _ (f i), fun p l => (top _ (s.pos i) q _ (f i) p (by omega)).1⟩, fun i p l => (bot _ (s.pos i) q _ (f i) p (by omega)).1, fun p n => ?_⟩
  by_cases lo : p < q - C
  · exact .of_forall fun j => o.le o.zero fun i => by simp [(bot _ (s.pos i) q _ (f i) p lo).2]
  by_cases hi : q + C < p
  · refine (h p n (by omega)).mono fun j h => o.le h fun i => ENNReal.toReal_mono (Cx.cohomologyLength_ne_top (f i) _ _) ?_
    simpa [(top _ (s.pos i) q _ (f i) (p + 1) (by omega)).2] using Cx.cohomologyLength_right_le_add (t _ (s.pos i) q _ (f i)) (j • (s.axes X i).deg) p
  refine .of_forall fun j => ?_
  obtain ⟨D, H⟩ := exists_cohomologyLength_le_near (Axes.space S.width) j
  obtain ⟨ε, small, le⟩ := o.window (Finset.Iic S.width ×ˢ Finset.Icc (q - 2 * C - 4 * (S.width + 1)) (q + 2 * C + 4 * (S.width + 1))) (fun _ _ => ENNReal.toReal_nonneg)
    fun a m => Faint.all f (p := a.2) (fun r l => h r (by simp at m l; omega) (by simp at m l; omega)) a.1
  refine o.le (o.mul (D * (C * ((Finset.Icc (-C : ℤ) C).card * (S.width + 1)))).cast_nonneg small) fun i => ?_
  have k (a r) : (((s.polar X i).axes.toSpace.push R).obj (((s.polar X i).toLarge R).obj (B (s.u i) q (E i)))).hl a r = (B (s.u i) q (E i)).hl (a • (s.axes X i).deg) r := by
    simp; rfl
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) (ENNReal.toReal_nonneg.trans (le i (0, q) (by simp; omega)))) ?_
  rw [← k, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [Nat.cast_mul, mul_assoc]
  refine H R _ p _ fun r l m n => le_trans ?_ (le_add_self.trans ((row _ (s.pos i) q _ (f i) r).trans (mul_le_mul_right ?_ _)))
  · exact le_trans (by rw [k]; simp [Axes.space]) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range_succ_iff.2 n))
  refine (Finset.sum_le_card_nsmul _ _ _ fun d a => ?_).trans (nsmul_eq_mul ..).le
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (ε i)) fun n b => ?_).trans (by simp)
  exact (ENNReal.ofReal_toReal (Cx.cohomologyLength_ne_top (f i) _ _)).ge.trans <| ENNReal.ofReal_le_ofReal (by simpa using le i (n, r + d) (by simp at a b ⊢; grind))

theorem Cuts.extend {E E' E'' B' B'' : I → Cx X R} {a' b' a'' b''} (h' : Cuts s o E' B' b' a') (h'' : Cuts s o E'' B'' b'' a'') (t : ∀ i, IsExt (E' i) (E i) (E'' i))
    (l : a'' + 1 < b' ∧ a'' ≤ a' ∧ b'' ≤ b') : ∃ B, Cuts s o E B b'' a' ∧ ∀ i, (B i).cl = (B' i).cl + (B'' i).cl := by
  have this (i) : ∃ A B, IsExt A (E i) B ∧ (∀ p > a', A.ExactAt p) ∧ IsExt (B' i) B (B'' i) := by
    obtain ⟨A', t', x'⟩ := h'.ext i
    obtain ⟨A'', t'', x''⟩ := h''.ext i
    obtain ⟨W, a, b⟩ := t'.assoc (t i)
    obtain ⟨V, ⟨f, g, h, T⟩, c⟩ := b.assoc' t''
    obtain ⟨j, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ T
      (Derived.perp a'' x'' (fun p _ => Derived.exactAt_shift.2 (h'.exact i _ (by omega))) h)
    obtain ⟨B, b, c⟩ := ((IsExt.biprod A'' (B' i)).iso₂ (biprod.braiding .. ≪≫ j.symm)).assoc c
    obtain ⟨A, a, b⟩ := a.assoc' b
    exact ⟨A, B, b, fun p k => .ext a (x' p k) (x'' p (by omega)), c⟩
  choose A B a x b using this
  exact ⟨B, ⟨fun i => (b i).fin₂ (h'.fin i) (h''.fin i), fun i => ⟨_, a i, x i⟩, fun i p k => .ext (b i) (h'.exact i p (by omega)) (h''.exact i p k),
    fun p n => ((h'.faint p n).and (h''.faint p n)).mono fun _ h => o.le (o.add h.1 h.2) fun i =>
      ENNReal.toReal_le_add (Cx.cohomologyLength_middle_le_add (b i) ..) (Cx.cohomologyLength_ne_top (h'.fin i) _ _) (Cx.cohomologyLength_ne_top (h''.fin i) _ _)⟩, fun i => (b i).cl (h'.fin i) (h''.fin i)⟩

theorem Cuts.res {E B : I → Cx X R} {a} {m : ℕ} (h : Cuts s o E B (-m) a) (l : a + S.width < 0) (f : ∀ i, isFin _ (E i))
    (z : ∀ᶠ j : ℤ in atTop, ∀ i, ∀ p > 0, (E i).hl (j • (s.axes X i).deg) p = 0) :
    ∃ M, Res o (s.axes X) (m + 1) M (fun i => (B i).cl) ∧ Near o (s.axes X) M (sections E f) := by
  choose A t x using h.ext
  have k (i p) (l : 0 ≤ p) := (s.polar X i).cohomologyLength_eq_zero_of_exactAt (j := p) fun q _ _ => x i q (by omega)
  refine (exists_res s.ample h.fin (z.mono fun j z i p l => ?_) h.faint).imp fun M r => ⟨r.1, r.2.trans (.symm ?_)⟩
  · obtain l | l := l
    · simpa [z i p l, k i (p + 1) (by omega)] using Cx.cohomologyLength_right_le_add (t i) (j • (s.axes X i).deg) p
    · exact (s.polar X i).cohomologyLength_eq_zero_of_exactAt (fun q _ _ => h.exact i q (by omega)) _
  choose u v t using t
  exact .of_ray (fun i => (Cx.H X R 0).map (v i)) (.of_forall fun j i => bijective_H (t i).rot.choose_spec (by simp [k]) (by simp [k]))

variable [IsHard (lin R)] [AlgClosed R]

variable (X R s) in
theorem exists_kernels : ∃ (N : I → ℝ) (K K' : Kernel X s N), ∃ w ∈ multipliers R X s, (∀ i, 0 < N i) ∧
    ∀ i y, w i * (N i)⁻¹ • (CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) y - CorrespondenceSpace.app (ClassSpace.ord R (K'.sheaf i)) y) = y := by
  obtain ⟨c, C, C0, H⟩ := Class.exists_diagonal R X s
  choose r V B B' r0 nil _ _ _ v b b' eq using H
  obtain ⟨w, m, inv⟩ := exists_inverse (bundle_mem (R := R) (s := s) (m := 1) C0 r0 v fun i => generated_cast .zero (by rw [one_smul]; exact (sub_self _).symm)) nil
  obtain ⟨K, h⟩ := exists_kernel C0.le r0 b
  obtain ⟨K', h'⟩ := exists_kernel C0.le r0 b'
  refine ⟨r, K, K', w, m, r0, fun i y => ?_⟩
  rw [h, h', ← ContinuousLinearMap.map_sub₂, ← eq, CorrespondenceSpace.app_mult, ← smul_mul_assoc, ← mul_assoc, show w i * _ = 1 from congrFun inv i, one_mul]

theorem small_twist (h : o fun i => e.norm R (s.u i) (y i)) (g : ℤ) : o fun i => e.norm R (s.u i) (ClassSpace.twist (g • (s.axes X i).deg) (y i)) :=
  have ⟨_, C0, l⟩ := exists_norm_twist_le R X 1 g
  o.le (o.mul C0.le h) fun _ => l _ _ (generated_unit X _) (by simpa using Variety.Generated.zero) _

theorem small_diff {w z : I → ClassSpace X R} (m : w ∈ multipliers R X s) (N0 : ∀ i, 0 < N i) (a : o.times N fun i => e.norm R (s.u i) (y i))
    (b : o.times N fun i => e.norm R (s.u i) (z i)) : o fun i => e.norm R (s.u i) (w i * (N i)⁻¹ • (y i - z i)) := by
  obtain ⟨C, C0, l⟩ := m
  refine o.le (o.mul C0 ((o.times_iff N0).1 (Order.add _ a b))) fun i => ?_
  have := N0 i
  grw [l, map_smul_eq_mul, Real.norm_of_nonneg (by positivity), map_sub_le_add, inv_mul_eq_div]

theorem Family.Small.norm (h : M.Small o (s.axes X)) (g : ∀ᶠ j : ℤ in atTop, ∀ i v, (M i).Good (j • (s.axes X i).deg + e.unit v)) : o fun i => e.norm R (s.u i) (M i).cl := by
  obtain ⟨j, good, honest, small⟩ := (g.and (((tendsto_atTop_add_const_left _ (S.width + 1 : ℤ) tendsto_id).eventually (g.and h)))).exists
  obtain ⟨C, C0, l⟩ := exists_norm_cl_le R X j
  refine o.le (o.mul C0.le small) fun i => (l (s.u i) (M i) fun v => Rep.fine_twist.2 ((Rep.Fine.of_good (good i v) inferInstance inferInstance).cast (add_comm ..))).trans_eq ?_
  exact congrArg _ (Rep.dimH_of_good (by have := honest i 0; rwa [unit_zero, add_zero] at this))

theorem Family.Res.norm {m} (h : Res o (s.axes X) m M y) (small : M.Small o (s.axes X)) : o fun i => e.norm R (s.u i) (y i) := by
  obtain ⟨N, K, K', w, mem, N0, eq⟩ := exists_kernels R X s
  have key {o : Order I} {y : I → ClassSpace X R} (h : ∀ K : Kernel X s N, ∀ᶠ g : ℤ in atTop,
      o.times N fun i => e.norm R (s.u i) (CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (g • (s.axes X i).deg) (y i)))) : o fun i => e.norm R (s.u i) (y i) := by
    obtain ⟨g, a, b⟩ := ((h K).and (h K')).exists
    exact o.le (small_twist (small_diff mem N0 a b) (-g)) fun i => by rw [eq]; simp
  induction m generalizing o M y with refine key fun K => ?_
  | zero =>
    obtain ⟨h⟩ := h
    filter_upwards [K.convolution_of_regular h, K.small_conv small] with g ⟨good, c⟩ small
    simpa only [c] using small.norm good
  | succ m ih =>
    filter_upwards [K.res h, K.small_free small 1] with g r small
    obtain ⟨A, B, t, r, n⟩ := K.schanuel r
    exact Order.le _ (Order.add _ (small.norm (K.good_free 1)) (ih r (n.small.2 (small.of_le fun i d => by linarith [(t i).dim d, dim_nonneg (K.conv (M.twist (s.axes X) g) i) d])))) fun i =>
      (congrArg _ (sub_sub_cancel ..).symm).trans_le (map_sub_le_add ..)

theorem Cuts.compare {E B B' : I → Cx X R} {a b a' b'} (h : Cuts s o E B b a) (h' : Cuts s o E B' b' a') (l : a' < b ∧ a' ≤ a ∧ a + S.width < 0) :
    o fun i => e.norm R (s.u i) ((B' i).cl - (B i).cl) := by
  have this (i) : ∃ G, IsExt G (B' i) (B i) ∧ ∀ p > a, G.ExactAt p := by
    obtain ⟨A, ⟨f, g, t⟩, x⟩ := h.ext i
    obtain ⟨A', ⟨f', g', t'⟩, x'⟩ := h'.ext i
    obtain ⟨v, rfl⟩ := t'.desc g (Derived.perp a' x' (fun p _ => h.exact i p (by omega)) _)
    obtain ⟨G, w, T⟩ := IsTri.cocone v
    obtain ⟨_, _, U, -⟩ := t'.octahedral_cocone T t
    exact ⟨G, T.isExt, fun p k => .ext U.isExt.rot (x p k) (Derived.exactAt_shift.2 (x' _ (by omega)))⟩
  choose G t x using this
  have fin (i) := (t i).fin₁ (h'.fin i) (h.fin i)
  have top (i p) (l : 0 ≤ p) := (s.polar X i).cohomologyLength_eq_zero_of_exactAt (j := p) fun q _ _ => x i q (by omega)
  obtain ⟨M, r, n⟩ := exists_res (o := o) s.ample fin (m := b.natAbs + b'.natAbs) (.of_forall fun j i p l => l.elim (fun l => top i p l.le _) fun l =>
    (s.polar X i).cohomologyLength_eq_zero_of_exactAt (fun q _ _ => .ext (t i).inv (Derived.exactAt_shift.2 (h.exact i _ (by omega))) (h'.exact i _ (by omega))) _) fun p n =>
    ((h.faint (p - 1) (by omega)).and (h'.faint p n)).mono fun _ k => o.le (o.add k.1 k.2) fun i =>
      ENNReal.toReal_le_add (Cx.cohomologyLength_left_le_add (t i) ..) (Cx.cohomologyLength_ne_top (h.fin i) _ _) (Cx.cohomologyLength_ne_top (h'.fin i) _ _)
  refine o.le (r.norm (n.small.2 (small_of_zero fun i g => (congrArg ENNReal.toReal (top i 0 le_rfl g)).le))) fun i => ?_
  rw [(t i).cl (fin i) (h.fin i), add_sub_cancel_right]

end GaussianVarieties.Class
