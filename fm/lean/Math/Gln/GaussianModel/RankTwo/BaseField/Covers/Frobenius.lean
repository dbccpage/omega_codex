import Gln.GaussianModel.RankTwo.BaseField.Covers.Chebotarev
import Gln.GaussianModel.RankTwo.BaseField.Covers.Periods
import Gln.GaussianModel.RankTwo.BaseField.RayClass.FrobeniusCycles

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Θ : Integers.Theta L} (N : Cover Θ Z)

structure Cover.AreClasses (Fr : RayPrime → Z) : Prop where
  posn (p) : N.posn (Fr p) = p.frob
  period : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u
  central (f : Z → ℝ) : Continuous f → HasCompactSupport f → (∀ x y, f (x * y) = f (y * x)) →
    Tendsto (fun c : Z => ∑' p : RayPrime, Real.log p / p * f (Fr p * c⁻¹)) (comap Z.pos atTop ⊓ 𝓟 {c | ∀ z, c * z = z * c}) (𝓝 (∫ z, f z))
  spread : ∀ᶠ p in cofinite, ∀ z, .ofReal (2 * Fintype.card RayClass : ℝ)⁻¹ ≤
    placesOver Θ.primes p {v | ∃ k, N.posn k = N.posn z ∧ k * Fr p * k⁻¹ ∈ N.act.periods v}

namespace Cover.AreClasses
variable {N} {Fr : RayPrime → Z} (F : N.AreClasses Fr)
include F

theorem pos (p) : Z.pos (Fr p) = Real.log p := by rw [← N.toLogPosition_fst, F.posn, p.frob_fst]

variable (f : Z → ℝ) (c : Continuous f) (k : HasCompactSupport f) (comm : ∀ x y, f (x * y) = f (y * x))
include c k comm

theorem chebotarev : Tendsto (fun t => ∑' p : RayPrime, Real.log p / p * f (Fr p * Z.real (-t))) atTop (𝓝 (∫ z, f z)) := by
  simpa only [Z.real_neg, Function.comp_def] using (F.central f c k comm).comp (f := Z.real)
    (tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_id.congr fun t => (Z.pos_real t).symm), tendsto_principal.2 (.of_forall Z.real_comm)⟩)

theorem chebotarev_leg : Tendsto (fun t : LogLeg => ∑' p : RayPrime, Real.log p / p * f (Fr p * (N.leg t)⁻¹)) (comap Prod.fst atTop) (𝓝 (∫ z, f z)) :=
  (F.central f c k comm).comp (f := N.leg)
    (tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_comap.congr fun t => by simp [← N.toLogPosition_fst]), tendsto_principal.2 (.of_forall N.leg_comm)⟩)

end Cover.AreClasses

theorem Integers.Theta.Over.spread [HasCopies L] (O : Θ.Over) : ∀ᶠ p : RayPrime in cofinite, ∀ c, .ofReal (2 * Fintype.card RayClass : ℝ)⁻¹ ≤
    placesOver Θ.primes p {v | ∃ k, (O.posn k).2.2 = c ∧ (k * O.part.Fr p.degOne * k⁻¹).1 ∈ O.N.act.periods v} := by
  let T : Subgroup O.part.S := ⟨⟨⟨{u | (O.posn u).2.2 = 0}, by simp +contextual⟩, by simp⟩, by simp⟩
  have := O.part.spread O.classField (T := T) ((isOpen_discrete {0}).preimage O.continuous_toLogPosition.snd.snd) <| (RayPrime.eventually_degOne O.position_frobenius).mono <| by
    rintro _ ⟨p, e, rfl⟩ h u c
    exact congr($((O.position_eq_of_isConj c).symm.trans e).2.2).trans (h p rfl)
  filter_upwards [RayPrime.tendsto_rat.eventually (this.and (RayClassTheory.withDensity_eq O.part.factors))] with p ⟨h, law⟩ c
  obtain ⟨z, e⟩ := O.position_surjective (0, 0, c)
  rw [placesOver, O.div_eq, law _ p.pnorm_ideal]
  refine le_trans ?_ (mul_le_mul' le_rfl ((h p.degOne p.pnorm_ideal z).trans (measure_mono fun v => .imp_left fun ⟨t, (m : _ = _), per⟩ => ⟨_, by simp [m, e], per⟩)))
  have := fldDeg_pos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem HasFrobenius.out [HasCopies L] [o : Nonempty Θ.Over] (lie : Z.Lie) : ∃ Fr, N.AreClasses Fr := by
  obtain ⟨O, le, -⟩ := o.some.exists_lie N lie
  obtain ⟨ρ, onto, posn, act⟩ := O.exists_res N le
  have pos u : Z.pos (ρ u) = O.Z.pos u := by rw [← N.toLogPosition_fst, posn, O.toLogPosition_fst]
  have (p : RayPrime) : ∃ z, N.posn z = p.frob ∧ (O.posn (O.part.Fr p.degOne) = p.frob → z = ρ (O.part.Fr p.degOne)) := by
    by_cases h : O.posn (O.part.Fr p.degOne) = p.frob
    exacts [⟨_, (posn _).trans h, fun _ => rfl⟩, (N.position_surjective _).imp fun _ e => ⟨e, h.elim⟩]
  choose Fr e same using this
  refine ⟨Fr, e, ?_, tendsto_central (fun p => by rw [← N.toLogPosition_fst, e, p.frob_fst]) (by simp [pos])
    (fun t => onto.forall.2 fun u => .map (Subtype.ext (O.Z.real_comm t u)) ρ) (O.chebotarev_res ρ onto pos (O.position_frobenius.mono same)), ?_⟩
  · filter_upwards [O.likely_period] with x ⟨u, conj, per, h⟩
    exact ⟨ρ u, fun _ _ B m => by rw [act u m, per _ _ (le m)], same _ ((O.position_eq_of_isConj conj).trans h) ▸ ρ.toMonoidHom.map_isConj conj⟩
  filter_upwards [O.spread, O.position_frobenius.mono same] with p h e z
  refine (h (N.posn z).2.2).trans (measure_mono fun v ⟨k, c, per⟩ => ⟨ρ k * N.leg (N.posn z - O.posn k).lift, ?_, fun _ _ B m => ?_⟩)
  · rw [N.toLogPosition_mul, posn, ← eq_sub_iff_add_eq', N.position_leg]
    exact Prod.ext rfl (Prod.ext congr($(position_lift (N.posn z - O.posn k)).2.1) ((map_zero rayClass).trans (sub_eq_zero.2 c.symm).symm))
  rw [← per _ _ (le m), ← act _ m, mul_assoc (ρ k), N.leg_comm]; simp [e, mul_assoc]

theorem Cover.period_unique [HasCopies L] [Nonempty Θ.Over] (lie : Z.Lie) :
    ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ w ∈ N.act.periods x.2, N.posn u = N.posn w → u = w := by
  obtain ⟨ι, _, X, m, inj⟩ := (GaussianFoundations.Integers.facts N.galExt Θ.constants_le).primitive
    (noSmallSubgroups_of_injective ⟨N.ker.subtype, continuous_subtype_val⟩ Subtype.val_injective lie)
  obtain ⟨V, n, small⟩ := lie
  obtain ⟨δ, d, far⟩ := (N.isCompact_ker.diff (isOpen_interior (s := V))).exists_forall_le' ((continuous_const (y := X)).dist (N.act.continuous m)).continuousOn
    fun g h => dist_pos.2 fun e => h.2 (by rwa [show g = 1 from congrArg Subtype.val (inj ⟨g, h.1⟩ e.symm), mem_interior_iff_mem_nhds])
  filter_upwards [N.dist_period m d] with x h u a w b e
  let S : Subgroup Z := ⟨⟨⟨N.act.periods x.2, fun a b _ _ _ m => (N.act.val_mul b m _).trans (a _ _ m)⟩, fun _ _ _ m => by rw [N.act.one_apply m]⟩,
    fun {u} a _ _ _ m => by simpa [m] using (N.act.val_mul a m u⁻¹).symm⟩
  refine mul_inv_eq_one.1 ((small (S ⊓ N.ker) fun g k => interior_subset (by_contra fun n => (far g ⟨k.2, n⟩).not_gt ?_)).le ⟨S.mul_mem a (S.inv_mem b), by simp [e]⟩)
  simpa [m] using h g k.1 1 (by simpa using k.2)

theorem Cover.AreClasses.exists_part [HasCopies L] {N : Cover Θ Z} {Fr} (F : N.AreClasses Fr) (O : Θ.Over) (lie : Z.Lie) :
    ∃ (Z' : Flow) (M : GaussianFoundations.Integers.Cover O.old Z') (P : RayClassTheory.Part O.div M) (ρ : P.S →ₜ* Z), ∀ᶠ p : RayPrime in cofinite, IsConj (Fr p) (ρ (P.Fr p.degOne)) := by
  obtain ⟨O, le, a, b⟩ := O.exists_lie N lie
  obtain ⟨ρ, -, posn, act⟩ := O.exists_res N le
  have := Nonempty.intro O
  rw [← a, ← b]
  refine ⟨_, _, O.part, ρ, (exists_of_likely (F.period.and (O.likely_period.and (N.period_unique lie)))).mono fun p ⟨v, ⟨u, m, c⟩, ⟨w, k, per, e⟩, h⟩ => ?_⟩
  refine c.trans (h u m (ρ w) (fun _ _ B m => by rw [act w m, per _ _ (le m)]) ?_ ▸ ρ.toMonoidHom.map_isConj k.symm)
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  simp [posn, e, F.posn]

end RankTwoForms
