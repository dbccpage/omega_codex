import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Main
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.SystemAtTwoPrimes
import Gln.GaussianModel.RankTwo.Planes.FactorExchange
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.BoundedPencils
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.GenericProportions
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Constants
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.CommonUnit

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Series Equiv

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (Y : Coordinate W) {ι : Type} [Finite ι] {T : Set Site}

theorem isPart_steps {Q : Width τ} [Q.Linear] (Ψ : Frame W Q) (κ : Type) [Finite κ] (v α) : IsPart (.gen (Ψ.polys κ) ⊔ .gen (Ψ.kernel κ v α)) :=
  .sup (.of_separable (Monotone.stronglyMeasurable fun _ _ => Ψ.polys_mono).isSeparable_range fun _ => ⟨_, Ψ.finite, Ψ.on_polys⟩)
    (.of_separable (Antitone.stronglyMeasurable fun _ _ l => inf_le_inf_left _ fun y m => by
      rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢; rw [← Ψ.cut_jet (.adm _) l, m, map_zero]).isSeparable_range fun _ => ⟨_, Ψ.finite, Ψ.on_kernel⟩)

theorem exists_known (Ψ : Frame W (.N τ)) (fin : Y.sites.Finite) : ∃ O, IsPart O ∧ ∀ O' ≥ O, ContainsBasicElements Y Ψ O' := by
  have e := isPart_steps Ψ
  refine ⟨_, (IsPart.of_separable (TopologicalSpace.isSeparable_range (Y.continuous (i := .zero) 0)) fun _ => ⟨_, fin, Y.on _⟩).sup <| .iSup fun α => .iSup fun n : ℕ =>
    ((e Unit 1 α).sup (e (Fin n) n α)).sup <| .iSup fun m : ℕ => .sup
      (.gen (A := fun ε : ℚ => (Ψ.oper (Fin n) (Fin m) fun i p => (Width.N τ).root α ε i * p).graph) fun ε => ⟨_, Ψ.finite, Ψ.on_oper (.mul (.root (.adm α)))⟩)
      (.gen (A := fun ε : ℚ≥0 => (Ψ.rem (Fin n) ((Width.N τ).root α ε)).graph) fun ε => ⟨_, Ψ.finite, Ψ.on_oper (IsMonic.root (.adm α) ε.cast_nonneg).rem⟩), fun O l => ?_⟩
  simp only [ge_iff_le, iSup_le_iff, sup_le_iff, SubField.gen_le] at l
  exact ⟨fun g s w => l.1 (g, s, w), (l.2 0 0).1.1.1, fun α => (l.2 α 0).1.1.2, fun n => (l.2 0 n).1.2.1,
    fun n α => (l.2 α n).1.2.2, fun n m α => ((l.2 α n).2 m).1, fun n α ε z => ((l.2 α n).2 0).2 ⟨ε, z⟩⟩

variable [Sheaves L] [Places L] {Y} (R : S.Realises Y)

theorem exists_function {𝒱 : Ultrafilter RayPrime} (t : Tendsto (fun p : RayPrime => (p.leg, 1)) 𝒱 genericLegs) {l : Filter (Far W)}
    [CountableInterFilter l] (h : ∀ s ∈ 𝒱, ∀ᶠ F in l, ∀ᶠ i in F.𝒰, F.p i ∈ s) {X : Ω.Sub ι} (x : S.const X) :
    ∃ A : RayPrime → L.Sub ι, R.atLegs t X = ulim 𝒱 A ∧ ∀ᶠ F in l, R.atLegs F.isFar_one.generic X = ulim F.𝒰 fun i => A (F.p i) := by
  have (F : Far W) {ι : Type} [Finite ι] (A : RayPrime → L.Sub ι) : HasLim fun i => A (F.p i) :=
    have ⟨_, c, o⟩ := HasLim.out (K := fun _ => L) (X := A); .of_on c fun _ => o _
  apply SubField.adjoin_induction (R.const_eq.le x) (p := fun X => ∃ A : RayPrime → _, R.atLegs t X = ulim 𝒱 A ∧
    ∀ᶠ F in l, R.atLegs F.isFar_one.generic X = ulim F.𝒰 fun i => A (F.p i)) <;> try rw [← R.const_eq]
  · exact fun X x => ⟨fun _ => R.emb X, by simp [R.atLegs_base _ x], by simp [R.atLegs_base _ x]⟩
  · refine fun g x => ⟨fun p => perm g (Y.member (.ofPoint x.1.g p.leg 1 x.1.sheet) x.2), ?_, .of_forall fun F => ?_⟩ <;>
      simp [PartialFieldEmb.map_perm _ g (S.const_value ..), R.atLegs_value]
  · exact fun X Z x z ⟨A, a, a'⟩ ⟨B, b, b'⟩ => ⟨fun p => A p ⊓ B p, by simp [x, z, a, b], (a'.and b').mono fun F e => by simp [x, z, e]⟩
  · exact fun f X x ⟨A, a, a'⟩ => ⟨fun p => (A p).map f, by simp [x, a], a'.mono fun F e => by simp [x, e]⟩
  · exact fun f X x ⟨A, a, a'⟩ => ⟨fun p => (A p).comap f, by simp [x, a], a'.mono fun F e => by simp [x, e]⟩
  intro Z z k lim
  choose B b b' using k
  obtain ⟨A, -, a⟩ := exists_ultralimit_eq (R.atLegs t X)
  have d (n : ℕ) : ∀ᶠ p in 𝒱, dist (B n p) (A p) ≤ dist (Z n) X + 1 / (n + 1) := (tendsto_dist_ultralimit 𝒱 (B n) A).eventually_le_const <| by
    rw [a, ← b, (R.atLegs t).dist_eq (z n) x]; exact lt_add_of_pos_right _ (by positivity)
  refine ⟨A, a.symm, (eventually_countable_forall.2 fun n => (b' n).and (h _ (d n))).mono fun F e => ?_⟩
  have c := tendsto_iff_dist_tendsto_zero.1 lim
  refine dist_le_zero.1 (ge_of_tendsto' (by simpa using c.add (c.add tendsto_one_div_add_atTop_nhds_zero_nat)) fun n => ?_)
  grw [dist_triangle_left _ _ (R.atLegs F.isFar_one.generic (Z n)), (R.atLegs _).dist_eq (z n) x, (e n).1, dist_ultralimit_le (e n).2, one_div]

variable {R} in
theorem exists_values {F : Far W} [F.Principal] {f} (e : F.Embeds R f) (fin : S.sites.Finite) : ∃ E, IsPart E ∧ ∀ g m, E (S.const.toLin (S.value g m)) := by
  have : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..
  have k (g m) : f (S.const.toLin (S.value g m)) = F.value Y.toRules (fun _ => (1, 0)) (m * .translate g) := by
    rw [e.value]; simp only [Far.value, Far.member, Rules.member, far_zero]; congr! 3; ext : 1 <;> simp [mul_assoc]
  refine ⟨.gen fun m => S.const.toLin (S.value 1 m), .of_separable (TopologicalSpace.isSeparable_range (f.isometry.comp_continuous_iff.1 ?_))
    fun x => ⟨_, fin, S.const.toLin.on (S.const_value ..) ((S.act _).on (S.on_fixed _ _))⟩, fun g m => ?_⟩
  · simpa [Function.comp_def, k] using Far.continuous_in_member (F := F) Y.toRules _
  · rw [show S.const.toLin (S.value g m) = S.const.toLin (S.value 1 (m * .translate g)) from f.eq_iff.1 (by rw [k, k, map_one, mul_one])]
    exact SubField.gen_self (fun m => S.const.toLin (S.value 1 m)) _

variable {R} {Θ : Theta L} {Q : Square Θ} [HasCopies L] {Φ : HugePrime Q W} {f₀ : SitedFieldEmbedding S.const.lin Φ.Star}

theorem eventually_const (e : Φ.toFar.Embeds R f₀) {C : S.const.lin.Sub ι} (c : finitary C) :
    ∀ᶠ x in scenes Φ, x.σ.field (f₀ C) ∧ ∀ f, x.F.Embeds R f → x.σ.emb (f₀ C) = f C := by
  obtain ⟨T, fin, o⟩ := c
  obtain ⟨A, -, a⟩ := exists_function R (𝒱 := Φ.toFar.𝒰.map Φ.toFar.p) Φ.toFar.isFar_one.generic (l := 𝓟 {Φ.toFar} ⊔ (scenes Φ).map Scene.F)
    (fun s m => ⟨by rintro _ rfl; exact m, eventually_map.2 (eventually_places (s := Prod.fst ⁻¹' s) (eventually_uiter.1 m).exists.choose_spec)⟩) (S.const.incl_mem C)
  obtain ⟨t, n⟩ := fin.exists_notMem
  obtain ⟨Ξ, -, off, p, m⟩ := exists_merge A fin.countable n
  have k {F : Far W} {f} (e : F.Embeds R f) (a : R.atLegs F.isFar_one.generic (S.const.incl C) = ulim F.𝒰 fun i => A (F.p i)) :
      f C = F.limit.lim fun i => turn Ξ (A (F.p i)) := by
    have : HasLim fun i => A (F.p i) := have ⟨_, c, o⟩ := HasLim.out (K := fun _ => L) (X := A); .of_on c fun _ => o _
    have u : ulim F.𝒰 (fun i => turn Ξ (A (F.p i))) = turn (udiag F.𝒰 L Ξ) (ulim F.𝒰 fun i => A (F.p i)) := by
      rw [← ulim_const_eq_ultrapowerDiagonal]; simp only [turn]; simp [-ulim_const_eq_ultrapowerDiagonal]
    rw [ValuedLimit.lim, u, ← a, ← turnEmb_apply (p.hom (udiag F.𝒰 L).toHom),
      turnEmb_of_indep _ (by sites [(udiag F.𝒰 L).on off, (R.atLegs F.isFar_one.generic).on (S.const.incl_mem C) (S.const.incl.on o)]),
      ← (Far.embeds_iff.1 e).eq_point _ (S.const.incl_mem C), SubField.toLin_incl]
  filter_upwards [eventually_map.1 a.2, eventually_names_of_finite_support (fin.insert t) m] with x b n
  rw [k e (a.1 rfl), Φ.toFar_limit_lim_eq fun p => turn Ξ (A p)]
  exact ⟨n.mem, fun f e => n.eq.trans (k e b).symm⟩

theorem eventually_consts (e : Φ.toFar.Embeds R f₀) {E : SubField S.const.lin} (h : IsPart E) :
    ∀ᶠ x in scenes Φ, ∀ f, x.F.Embeds R f → ∀ C : S.const.lin.Sub ι, E C → x.σ.emb (f₀ C) = f C := by
  obtain ⟨I, _, s, _, A, a, rfl⟩ := h
  refine (eventually_countable_forall.2 fun i => eventually_const e (a i)).mono fun x n f e C c => ?_
  have l : .gen A ≤ x.σ.field.preimage f₀ := SubField.gen_le.2 fun i => (n i).1
  let j : PartialFieldEmb (.gen A) Φ.Star := f₀.toPartialFieldEmb _
  have : .gen A ≤ (compose x.σ.emb j fun _ _ _ h => l h).equalizer (f.toPartialFieldEmb ⊤) :=
    SubField.gen_le.2 fun i => PartialFieldEmb.equalizer_apply.2 ⟨⟨SubField.gen_le.1 le_rfl i, trivial⟩, (n i).2 f e⟩
  exact (PartialFieldEmb.equalizer_apply.1 (this c)).2

namespace HugePrime
variable [Φ.Bounds] (Φ)

theorem hasConstants : HasConstants Φ.bounded Φ.consts := ⟨consts_le, Φ.rich_constants₂, fun _ _ _ x => (Bounds.isBounded x).old, fun _ _ _ _ => Φ.red_sup_consts⟩

theorem baseUltrapowerEmb_eq (X : L.Sub ι) : (Φ.toFar.limit.lim fun _ => X) = (Φ.baseUltrapowerEmb X :) := (Φ.toFar_limit_lim_eq fun _ => X).trans (congrArg (Φ.diag ·) (Φ.baseSubspaceEmb_apply X)).symm

theorem consts_baseUltrapowerEmb {X : L.Sub ι} (n : Neutral X) : Φ.consts (Φ.baseUltrapowerEmb X) := Φ.consts_iff.2 ⟨fun _ => X, fun _ => n, (Φ.pow.diag_apply one_pos _).symm⟩

variable {Φ} in
theorem exists_generators {M : Φ.Star.Mod ι} (m : ModOver Φ.bounded M) (w : M ≲ ball 0) (w' : lat (ValuedField.span M) ≲ M) (t : T.Finite) (o : Lies T M) :
    ∃ φ : Φ.Star.Map ι ι, Φ.finite φ.graph ∧ φ.act (ball 0) = M := by
  obtain ⟨φ, b, e⟩ : ∃ φ : Φ.Star.Map ι ι, Φ.bounded φ.graph ∧ φ.act (ball 0) = M := by
    obtain ⟨C, c, i⟩ := Bounds.isValued.exists_compl (ModOver.span m)
    obtain ⟨a, b, -, e⟩ := Bounds.isValued.exists_act (Class.sup _ m (ModOver.lat c)) (by within) (by rw [← lat_sup_of_codisjoint i.2]; gcongr)
    have j := isCompl_of_red i
    refine ⟨(projAlong j).comp a, (hasMap_projAlong j (ModOver.span m) c).comp b, ?_⟩
    rw [act_comp, e, act_sup, act_congr (b := 1) (M := M) fun x m => by simpa [sub_eq_zero], act_congr (b := 0) (M := lat C) fun x m => by simpa using m]; simp
  obtain ⟨Ξ, k, off, p, f⟩ : ∃ Ξ, Φ.consts Ξ ∧ On Tᶜ Ξ ∧ IsPacking Ξ ∧ finitary (turn Ξ φ.graph) :=
    let ⟨s, n⟩ := t.exists_notMem; let ⟨Ξ, n, o, p, h⟩ := Φ.exists_merge (fun _ : Unit => b) t.countable n
    ⟨Φ.baseUltrapowerEmb Ξ, Φ.consts_baseUltrapowerEmb n, Φ.baseUltrapowerEmb.on o, p.hom Φ.baseUltrapowerEmb.toHom, _, t.insert s, h ()⟩
  obtain ⟨ξ, rfl⟩ := Cells.exists_unit_of_isPacking p
  obtain ⟨ζ, z⟩ := Cells.exists_unit_of_isPacking (Φ.hasConstants.isPacking ⟨_, k, p⟩)
  have u : ξ.1.act (ball 0) = ball 0 := (act_ball_eq_iff z.symm).2 fun y => ⟨ζ⁻¹.1 y, congr($ζ.mul_inv y)⟩
  have u' : ξ⁻¹.1.act (ball 0) = ball 0 := by simpa [← act_mul] using (congrArg ξ⁻¹.1.act u).symm
  obtain ⟨V, d, v, off⟩ := On.exists_countable off
  obtain ⟨V', v', off'⟩ := exists_on ξ⁻¹.1.graph
  have : Φ.finite (turn ξ.1.graph φ.graph) := ⟨Class.turn _ (consts_le k) b, f⟩
  rw [Cells.turn_graph] at this
  refine ⟨_, this, ?_⟩
  rw [act_comp, act_comp, act_each_eq_twist u' v' off' (lies_ball ..), twist_zero, e, act_each_eq_twist u v off (by sites), twist_zero]

variable (Y) in
theorem exists_carrier (fin : Y.sites.Finite) : ∃ Ξ : Φ.Star.Sub (Unit ⊕ Unit), Φ.finite Ξ ∧ ∀ k, Maass.old k Ξ → ∀ m, Carried k Y.sites (Φ.toFar.value Y.toRules · m) := by
  obtain ⟨u, d⟩ := Site.exists_disjoint Y.countable Y.countable
  obtain ⟨A, n, p, e⟩ : ∃ A, Neutral A ∧ IsPacking A ∧ ∀ P : Problem, turn A (Y.val P) = perm u⁻¹ (Y.val P) := by
    obtain ⟨v, d⟩ := TopologicalSpace.exists_dense_seq (Lattices.G × Leg × Leg)
    let X (α : _ × Cls) (x : Lattices.G × Leg × Leg) := Y.val (.on α.2 x.1 x.2.1 x.2.2 α.1)
    obtain ⟨A, n, -, p, h⟩ := Minkowski.exists_swap (fun a : ℕ × _ => X a.2 (v a.1)) u⁻¹ Set.countable_empty (by simp)
    refine ⟨A, n, p, fun P => ?_⟩
    have c : Continuous (X (P.α, P.sheet)) := Y.continuous _
    have := d.equalizer (g := fun x => turn A (X (P.α, P.sheet) x)) (h := fun x => perm u⁻¹ (X (P.α, P.sheet) x)) (by unfold turn pack; fun_prop)
      (by fun_prop) (funext fun n => h (n, P.α, P.sheet))
    exact congrFun this (P.B, P.s, P.w)
  have k (z m) : turn (perm u (Φ.baseUltrapowerEmb A)) (perm u (Φ.toFar.value Y.toRules z m)) = Φ.toFar.value Y.toRules z m := by
    have ov : (Φ.toFar.limit.point.toPPoint ⊤).Over (udiag _ L) Φ.baseUltrapowerEmb := ⟨fun _ => trivial, Φ.baseUltrapowerEmb_eq⟩
    let X (i) := Y.member (Points.far (Φ.toFar.p i) (z i)) m
    have := turn_value ov.extends (SitedFieldEmbedding.range_self _ A) (p.hom (udiag Φ.toFar.𝒰 L).toHom) (X := ulim _ X) trivial
    rw [SitedFieldEmbedding.transfer_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_turn, ultralimit_congr₄ (X := fun i => turn A (X i)) (Y := fun i => perm u⁻¹ (X i)) <|
      .of_forall fun i => e _] at this
    rw [← map_turn, show turn (Φ.baseUltrapowerEmb A) (Φ.toFar.value Y.toRules z m) = Φ.toFar.limit.lim fun i => perm u⁻¹ (X i) from this, ValuedLimit.lim_perm]
    exact perm_perm_inv ..
  obtain ⟨M, c, off, q, f⟩ := (merges_consts Φ).merge (X := perm u (Φ.baseUltrapowerEmb A))
    (Φ.consts.perm_mem u (Φ.consts_baseUltrapowerEmb n)) (fin.union (fin.image u))
  refine ⟨_, ⟨Class.turn _ (consts_le c) (Φ.bounded.perm_mem u (consts_le (Φ.consts_baseUltrapowerEmb n))), f⟩, fun _ o m => ⟨u, _, d, o, fun z => ?_⟩⟩
  have a : On Y.sites (Φ.toFar.value Y.toRules z m) := Φ.toFar.on_member ..
  have b := On.image a u
  have := congrArg (turnEmb q ·) (k z m)
  simp only [map_turn] at this
  rw [turnEmb_of_indep q (X := Φ.toFar.value ..) (by sites), turnEmb_of_indep q (X := perm u (Φ.toFar.value ..)) (by sites), turnEmb_apply] at this
  exact .trans (by ext; simp [mem_turn, Lin.Sub.Rel, Unique.forall_iff]) this

end RankTwoForms.Integers.HugePrime
