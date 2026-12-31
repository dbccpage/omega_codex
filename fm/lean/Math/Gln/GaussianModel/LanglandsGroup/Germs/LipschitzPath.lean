import Gln.GaussianModel.LanglandsGroup.AmbientFields.RationalPoint
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Covers
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.ThetaCodeGaloisExtension

namespace LanglandsGroupTheory.Germs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter MeasureTheory
open GaussianFoundations.Flow (line)
open GaussianFoundations.Crossings (intervalSlab isProfile_band intervalSlab_apply mass_intervalSlab shift_band_eq)
open SteinbergRankThree (SmallField)
open RankTwoForms (finitary)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {ι : Type} [Finite ι] {A B : ℝ → L.Sub Unit}

theorem dist_shift_band_le (t : ℝ) : line.dist₁ (line.shift (line.real t) (intervalSlab line 1 0 1)) (intervalSlab line 1 0 1) ≤ 8 * |t| := by
  have i a b := (isProfile_band (Z := line) (a := a) (b := b) zero_le_one).integrable
  have m a : ∫ z, intervalSlab line 1 (a - 2 * |t|) (a + 2 * |t|) z = 4 * |t| := (mass_intervalSlab (by linarith [abs_nonneg t])).trans (by ring)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((i (0 - 2 * |t|) (0 + 2 * |t|)).add (i (1 - 2 * |t|) (1 + 2 * |t|)))
    (.of_forall fun z => ?_)).trans_eq (by rw [integral_add' (i ..) (i ..), m, m]; ring)
  simp only [shift_band_eq, Pi.add_apply, intervalSlab_apply, Flow.pos_real]; grind

theorem exists_kernel [Sheaves L] [Places L] (c : Curve L line) (h : c.Arithmetic) :
    ∃ Y : L.Sub Unit, c.Alg Y ∧ Bdl Y ∧ c.tr (line.real 1) Y ≠ Y ∧ ∀ t, dist (c.tr (line.real t) Y) Y ≤ 4 * |t| := by
  have := GaussianFoundations.Zeros.riemann Main.riemann
  have := Crossings.arith h
  let F := c.factor 2
  have w : F.width = 2 := c.width_factor two_pos
  have p a b := isProfile_band (Z := line) (a := a) (b := b) zero_le_one
  have tr u : c.tr u (F.K (intervalSlab line 1 0 1)) = _ := F.tr_K (p 0 1) u
  refine ⟨F.K (intervalSlab line 1 0 1), F.alg_K _, F.bundle_kernel_of_finite (Crossings.square_finite_band c zero_le_one), fun e => ?_, fun t => ?_⟩
  · have s : intervalSlab line 1 1 2 ⊔ intervalSlab line 1 0 1 = intervalSlab line 1 1 2 + intervalSlab line 1 0 1 := by ext; simp only [Pi.sup_apply, Pi.add_apply, intervalSlab_apply]; grind
    have m : Rules.mass (intervalSlab line 1 1 2 + intervalSlab line 1 0 1) = Rules.mass _ + Rules.mass _ := integral_add' (p ..).integrable (p ..).integrable
    have r := F.rk_K ((p 1 2).sup (p 0 1))
    rw [tr, shift_band_eq, Flow.pos_real, zero_add, one_add_one_eq_two] at e
    rw [F.K_sup (p ..) (p ..), e, inf_idem, F.rk_K (p ..), s, m, mass_intervalSlab zero_le_one, mass_intervalSlab one_le_two, w] at r; norm_num at r
  · have := (F.dist_K_le ((p 0 1).shift (line.real t)) (p 0 1)).trans (dist_shift_band_le t)
    rw [tr]; rw [w] at this; linarith

structure IsPath (Θ : Integers.Theta L) (A : ℝ → L.Sub Unit) : Prop where
  lipschitz : LipschitzWith 4 A
  finite (t) : finitary (A t)
  field_eq : fieldOf A = Θ.field
  act {Z : Flow} (N : Cover Θ Z) (z t) : N.act z (A t) = A (t + Z.pos z)

variable [HasCopies L]

theorem exists_lipschitz (N : Cover Θ line) :
    ∃ B : L.Sub Unit, N.field B ∧ Bdl B ∧ finitary B ∧ ¬Neutral B ∧ ∀ t, dist (N.act (line.real t) B) B ≤ 4 * |t| := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨Y, a, b, ne, lip⟩ := exists_kernel R.curve (R.arithmetic line.lie)
  have := R.ext.neBot_copies R.keeps R.swaps
  obtain ⟨c, d, m, h⟩ := ((R.ext.eventually_dom Y).and ((R.ext.above_iff.1 (R.alg_le_above a)).and (eventually_countable_forall.2 fun q : ℚ =>
    (R.eventually_tr a (line.real q)).and (R.ext.eventually_dom (R.curve.tr (line.real q) Y))))).exists
  obtain ⟨T, n, -, p, o⟩ := RankTwoForms.exists_merge (fun _ : Unit => c Y) Set.countable_empty (Set.notMem_empty (Classical.arbitrary Site))
  have e (q : ℚ) : dist (N.act (line.real q) (turn T (c Y))) (turn T (c Y)) = dist (R.curve.tr (line.real q) Y) Y := by
    rw [N.act.apply_turn _ n m, ← (h q).1, ← turnEmb_apply p, ← turnEmb_apply p, Emb.dist_eq, c.emb.dist_eq (h q).2 d]
  have mem := N.act.turn_mem n m
  refine ⟨_, mem, Bdl.turn n.1 (c.ht_le d b).1, ⟨_, by simp, o ()⟩, fun k => ne (by simpa [N.act.const _ k] using e 1), fun t => ?_⟩
  exact Rat.denseRange_cast.induction_on (p := fun t => dist (N.act (line.real t) (turn T (c Y))) _ ≤ 4 * |t|) t
    (isClosed_le (((N.act.continuous mem).comp line.continuous_real).dist continuous_const) (by fun_prop)) fun q => (e q).trans_le (lip q)

theorem exists_path (Θ : Integers.Theta L) : ∃ A, IsPath Θ A := by
  obtain ⟨B, m, b, ⟨S, s, o⟩, n, lip⟩ := exists_lipschitz Θ.cover
  refine ⟨fun t => Θ.cover.act (line.real t) B, .of_dist_le_mul fun s t => ?_, fun t => ⟨S, s, Θ.cover.act.on _ m o⟩,
    le_antisymm (fieldOf_le.2 ⟨Θ.constants_le, fun _ => Θ.cover.act.mem _ m⟩) (Motives.GaloisCurveConstruction.le_fieldOf Θ.cover m (HostFields.finiteHeight _ m b) n),
    fun {Z} N z t => ?_⟩
  · have := (Θ.cover.act.dist_mul m m (line.real (s - t)) 1 (line.real t)).trans_le (by simpa only [Θ.cover.act.one_apply m] using lip (s - t))
    simpa [← Flow.real_add, Real.dist_eq] using this
  · rw [N.apply_eq Θ.cover.toAbove (u' := line.real (Z.pos z)) rfl (Θ.cover.act.mem _ m), Acts.apply_apply _ _ _ m, Flow.real_add]

variable (N : Cover Θ Z) (fin : ∀ t, finitary (A t))
include fin

theorem eventually_adjoin {X : L.Sub ι} (x : fieldOf A X) (f : finitary X) : ∀ᶠ 𝔽 : SmallField N in atTop, (𝔽.field ⊓ constants L).adjoin A X := by
  suffices ∀ n : ℕ, ∀ᶠ 𝔽 : SmallField N in atTop, ∃ Y, (𝔽.field ⊓ constants L).adjoin A Y ∧ dist X Y < 1 / (n + 1) from
    (eventually_countable_forall.2 this).mono fun 𝔽 h => (((𝔽.field ⊓ constants L).adjoin A).closed ι).closure_subset <| Metric.mem_closure_iff.2 fun ε e =>
      (exists_nat_one_div_lt e).elim fun n l => (h n).imp fun _ h => ⟨h.1, h.2.trans l⟩
  intro n
  obtain ⟨k, p, t, R, r, d⟩ := SubField.exists_expr_pi (k := constants L) (A := A) x (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨S, s, o⟩ := f
  obtain ⟨T, s', o'⟩ := finitary.pi fun a => RankTwoForms.finitary_perm (p a) (fin (t a))
  obtain ⟨u, new⟩ := (s.union s').exists_notMem
  obtain ⟨Φ, c, apart, packing, merged⟩ := RankTwoForms.exists_merge (fun _ : Unit => R) (s.union s').countable new
  have neutral := Neutral.turn c r
  filter_upwards [SmallField.eventually_mem (N.act.constants_le neutral) ((s.union s').insert u) (merged ())] with 𝔽 mem
  rw [← (turnEmb packing).dist_eq, Hom.map_relImage, turnEmb_of_indep _ (On.indep_compl (On.inl o) apart),
    turnEmb_of_indep _ (On.indep_compl (On.inr o') apart), turnEmb_apply] at d
  exact ⟨_, Class.relImage _ (SubField.adjoin_const ⟨mem, neutral⟩) (Class.pi _ fun _ => SubField.perm_mem _ _ (SubField.adjoin_self _ A _)), d⟩

theorem eventually_adjoin_le (c : Continuous B) (f : ∀ t, finitary (B t)) (l : fieldOf B ≤ fieldOf A) :
    ∀ᶠ 𝔽 : SmallField N in atTop, (𝔽.field ⊓ constants L).adjoin B ≤ (𝔽.field ⊓ constants L).adjoin A :=
  (eventually_countable_forall.2 fun q : ℚ => eventually_adjoin N fin (l (fieldOf_self B q)) (f q)).mono fun _ h =>
    (SubField.adjoin_dense Rat.denseRange_cast c).ge.trans (SubField.adjoin_le_adjoin h)

end LanglandsGroupTheory.Germs
