import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.StableSubfield
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter
open RankTwoForms (IsPart finitary)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {X : L.Sub ι} {𝔽 : SmallField N}

def thetaField (𝔽 : SmallField N) : SubField L := (𝔽.field ⊓ constants L).adjoin Θ.A

theorem thetaField_le : thetaField 𝔽 ≤ Θ.field := SubField.adjoin_le.2 ⟨inf_le_right.trans Θ.constants_le, Θ.mem⟩

structure IsCover (𝔽 : SmallField N) : Prop where
  generate : N.field ≤ constants L ⊔ 𝔽.field
  ground : 𝔽.field ⊓ Θ.field = thetaField 𝔽

namespace IsCover
variable (h : IsCover 𝔽)
include h

theorem le : thetaField 𝔽 ≤ 𝔽.field := h.ground ▸ inf_le_left

theorem theta (t) : 𝔽.field (Θ.A t) := h.le (SubField.adjoin_self _ Θ.A t)

theorem rich : (thetaField 𝔽).Rich := ⟨𝔽.packings.mono le_sup_left, 𝔽.swaps.mono le_sup_left h.le⟩

theorem eq_of_act_eq {z u : Z} (p : Z.pos z = Z.pos u) (e : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), 𝔽.field X → N.act z X = N.act u X) : z = u :=
  Legs.eq_of_act_eq N p fun _ _ _ x => (h.generate.trans (sup_le (c := agree (N.act z) (N.act u))
    (fun _ _ _ n => ⟨⟨N.act.constants_le n, N.act.constants_le n⟩, (N.act.const z n).trans (N.act.const u n).symm⟩)
    fun _ _ X x => ⟨⟨𝔽.le x, 𝔽.le x⟩, e _ X x⟩) x).2

def galExt : GalExt (thetaField 𝔽) 𝔽.field Z.ker where
  toFun g := (N.act g).restrict 𝔽.le
  mem g := 𝔽.act_mem g
  one_apply x := N.act.one_apply (𝔽.le x)
  mul_apply _ _ _ x := N.act.mul_apply _ _ (𝔽.le x)
  continuous x := N.galExt.continuous (𝔽.le x)
  faithful g e := Subtype.ext <| h.eq_of_act_eq (by simp [Z.mem_ker.1 g.2]) fun _ _ X x => (e _ X x).trans (N.act.one_apply (𝔽.le x)).symm
  fixed_iff := h.ground ▸ and_congr_right fun x => N.galExt.fixed_iff.trans (and_iff_right (𝔽.le x))

end IsCover

variable [HasCopies L] (N) (theta : ∀ t, finitary (Θ.A t))
include theta

theorem eventually_thetaField (x : Θ.field X) (f : finitary X) : ∀ᶠ 𝔽 : SmallField N in atTop, thetaField 𝔽 X := by
  suffices ∀ n : ℕ, ∀ᶠ 𝔽 : SmallField N in atTop, ∃ Y, thetaField 𝔽 Y ∧ dist X Y < 1 / (n + 1) from (eventually_countable_forall.2 this).mono
    fun 𝔽 h => ((thetaField 𝔽).closed ι).closure_subset <| Metric.mem_closure_iff.2 fun ε e =>
      (exists_nat_one_div_lt e).elim fun n l => (h n).imp fun _ h => ⟨h.1, h.2.trans l⟩
  intro n
  obtain ⟨k, p, t, R, r, d⟩ := SubField.exists_expr_pi (k := constants L) (A := Θ.A) x (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨S, s, o⟩ := f
  obtain ⟨T, s', o'⟩ := finitary.pi fun a => RankTwoForms.finitary_perm (p a) (theta (t a))
  obtain ⟨u, new⟩ := (s.union s').exists_notMem
  obtain ⟨Φ, c, apart, packing, merged⟩ := RankTwoForms.exists_merge (fun _ : Unit => R) (s.union s').countable new
  have neutral := Neutral.turn c r
  filter_upwards [SmallField.eventually_mem (N.act.constants_le neutral) ((s.union s').insert u) (merged ())] with 𝔽 mem
  rw [← (turnEmb packing).dist_eq, Hom.map_relImage, turnEmb_of_indep _ (On.indep_compl (On.inl o) apart),
    turnEmb_of_indep _ (On.indep_compl (On.inr o') apart), turnEmb_apply] at d
  exact ⟨_, Class.relImage _ (SubField.adjoin_const ⟨mem, neutral⟩) (Class.pi _ fun _ => SubField.perm_mem _ _ (SubField.adjoin_self _ Θ.A _)), d⟩

theorem eventually_isCover : ∀ᶠ 𝔽 : SmallField N in atTop, IsCover 𝔽 := by
  obtain ⟨F, le, part, gen⟩ := exists_generating_part N
  obtain ⟨_, inside, ⟨I, _, _, _, K, fin, rfl⟩, served⟩ := exists_kernels Θ.cover
  filter_upwards [SmallField.eventually_ge part le,
    eventually_countable_forall.2 fun i => eventually_thetaField N theta (SubField.gen_le.1 inside i) (fin i),
    SmallField.eventually_forall_mem (N := N) (TopologicalSpace.isSeparable_range Θ.uniformContinuous.continuous) (fun t => N.le (Θ.mem t)) theta]
    with 𝔽 le kernels mem
  have le' : thetaField 𝔽 ≤ 𝔽.field ⊓ Θ.field := le_inf (SubField.adjoin_le.2 ⟨inf_le_left, mem⟩) thetaField_le
  have large : IsStable Θ.cover (𝔽.field ⊓ Θ.field) := ⟨inf_le_right, fun z _ x => ⟨by
    have := 𝔽.act_mem (Z.real (Flow.line.pos z)) x.1
    rwa [N.apply_eq Θ.cover.toAbove (Z.pos_real _) x.2] at this, Θ.cover.act.mem z x.2⟩⟩
  have small : IsStable Θ.cover (thetaField 𝔽) := ⟨thetaField_le, fun z _ => ((Θ.cover.act z).restrict (thetaField_le (𝔽 := 𝔽))).mem_of_adjoin
    (M := thetaField 𝔽) (fun X x => (congrArg (thetaField 𝔽 ·) (Θ.cover.act.const z x.2)).mpr (SubField.adjoin_const x))
    fun t => (congrArg (thetaField 𝔽 ·) (Θ.cover.act_theta z t)).mpr (SubField.adjoin_self _ Θ.A _)⟩
  exact ⟨gen.trans (sup_le_sup_left le _), le'.antisymm' <| large.le_of_constants served ((SubField.gen_le.2 kernels).trans le') small
    (𝔽.packings.mono le_sup_left) (SubField.gen_le.2 kernels) fun _ _ _ x => SubField.adjoin_const ⟨x.1.1, x.2⟩⟩

end SteinbergRankThree.Constants.Small
