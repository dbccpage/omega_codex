import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Derivatives
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Existence
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Constants
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Generators

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter ValuedField Gauss HugePrime
open GaussianFoundations.Nullstellensatz.Constants (le_baseConstantPart)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {Φ : HugePrime Q W} {A : Frame W (.N τ)} {R : Set Site}

variable (A) in
theorem eventually_ground : ∀ᶠ x in scenes Φ, ∀ (P : x.F.Polys) (B), P.frame = A → B ≤ x.σ.emb.range → ground P B 1 ≤ x.σ.emb.range.fibres := by
  refine (eventually_countable_forall.2 fun n : ℕ × ℤ × ℚ => eventually_names_of_finite_support (Φ := Φ)
    (A := fun p => (A.rem (Fin n.1) ((Width.N τ).root (n.2.1 * (intEmb p.gen / (1 : ℤ))) n.2.2)).graph) A.finite fun _ => A.on_oper (isMonic_at (const_mem_integers _) _).rem).mono ?_
  rintro x h P B rfl l
  refine SubField.fibres_mono (sInf_le ⟨l, fun κ _ k => ?_⟩)
  have i : (fun i => k * equation x.F 1 i) ∈ integralFunctions₂ x.F.Integral :=
    mul_mem (intCast_mem _ k) (equation_mem x.F (.of_forall fun i => (Nat.prime_iff_prime_int.1 (x.F.prime_q i)).not_dvd_one))
  refine kernelAt_mem i x.σ.emb.range.closed fun n ε => Class.HasMap.preimage ?_ (Class.bot _)
  rw [Class.HasMap, Acts.rem, P.isLimit_low.oper (isMonic_at i _).rem]
  exact ⟨_, (h (n, k, ε)).mem, (h (n, k, ε)).eq⟩

variable (Φ R) in
structure Wheel (Λ : Gauss.Letter A) where
  (S S₁ S₂ : Set Site)
  countable : S.Countable
  disjoint : Disjoint R S
  β : Φ.Generator (flag (.N τ) Λ.long.toActs) 1 S₁
  ϖ : Φ.Generator (jump 1) 1 S₂
  generators (u : Ratios) : Generators (fun t => Φ.diag (Φ.old (flag (.N τ) Λ.long.toActs t))) Λ.long.sites S (β.map u) (ϖ.map u)
  divisor (u : Ratios) {p : RayPrime} : 7 ≤ Real.log (p : ℕ) → Φ.Divisor (R ∪ S) p (β.map u) ∧ Φ.Divisor (R ∪ S) p (ϖ.map u)

variable [HasCopies L] [Φ.Bounds]

theorem nonempty_wheel [Q.Saturated] [Q.Interpolation] (Λ : Gauss.Letter A) (c : R.Countable) (d : Disjoint R Λ.long.sites) : Nonempty (Wheel Φ R Λ) := by
  have t := Λ.long.finite.countable
  have n := neutral_flag (Q := .N τ) Λ.long
  obtain ⟨S₁, c₁, d₁, ⟨β⟩⟩ := Bounds.generator (Φ := Φ) 1 monotone_flag n (fun _ h => flag_eq_bot h.le) flag_one c t d
  obtain ⟨S₂, c₂, d₂, ⟨ϖ⟩⟩ := Φ.exists_generator_jump zero_le_one 1 (c.union t)
  have s := (c₁.union c₂).union t
  refine ⟨_, S₁, S₂, s, by sites, β, ϖ, fun u => ⟨by simp, On.mono (β.on_map u) (by sites), On.mono (ϖ.on_map u) (by sites), fun t => β.staircase t u.2,
    ϖ.act_jump u.2⟩, fun u p l => ⟨?_, ?_⟩⟩
  · exact β.divisor (c.union s) (by sites) (fun t => On.inr (On.inr (n t).2)) (fun _ h => flag_eq_bot h.le) flag_one u.2 (by norm_num [β.least_eq, l])
  · exact ϖ.divisor (d := 1) (c.union s) (by sites) (fun t => by unfold jump; split <;> simp) (fun _ h => by simp [jump, h.trans one_pos]) (by simp [jump]) u.2
      (by norm_num [ϖ.least_eq, l])

theorem Wheel.valued {x : Scene Φ} {P : x.F.Polys} {Λ : Gauss.Letter P.frame} (y : Wheel Φ R Λ) (r : R.Countable) (fr : P.frame.sites ⊆ R) (N : FrameAndFunctionData Q W)
    (names : ∀ a, x.σ.IsLimitRepresentation (Λ.name a)) {B : SubField x.F.K} (part : IsPart B) (le : B ≤ x.σ.emb.range) (one : ground P B 1 ≤ x.σ.emb.range.fibres)
    (bounded : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : x.F.K.Sub ι⦄, B X → Φ.bounded (x.σ.emb.symm X))
    {O : Type} [Countable O] {o : O → Type} [∀ a, Finite (o a)] {X : ∀ a, L.Sub (o a)} (hX : ∀ a, Bdl (X a) ∧ finitary (X a) ∧ On y.Sᶜ (X a))
    (old : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : L.Sub ι⦄, SubField.gen X Y → (x.σ.IsLimitRepresentation fun _ => Y) ∧ B (value x.F fun _ => Y))
    (hN : N.old ≤ .gen X) {J : Type} [Countable J] (D : J ≃ N.shapes) (hD : ∀ j, (D j).1.In (.gen X)) {R' : J × ℕ+ → Set Site} (sub : ∀ j, R' j ⊆ R) :
    ∀ᶠ c in generic x.F, (∀ j, Smoothed x P c Λ (R' j) (D j.1) j.2) → (ground P B c).Rich → Traceless P B c → Nonempty (Valued N P B c) := by
  have d := y.disjoint.mono_left fr
  filter_upwards [Gauss.Letter.eventually_isCyclic names, generic_unit x.F] with c h unit s rich trace
  choose φ v cyclic using fun u => h y.countable d (y.generators u)
  have off {ι : Type} [Finite ι] {Y : L.Sub ι} {S} (h : On S Y) : On S (value x.F fun _ => Y) := x.F.limit.on_lim (.of_forall fun _ => h)
  obtain ⟨V, w⟩ := exists_valuations names y.countable (r.union y.countable) d y.β y.ϖ y.generators (equation_mem x.F unit) φ v cyclic part le bounded
    (J := (J × ℕ+) × Σ p : {p : RayPrime // 7 ≤ Real.log (p : ℕ)}, {a : Fld // p.1.abv a ≤ 1} × Bool)
    (G := fun j => (s j.1).graph j.2.2.1 j.2.2.2) (Ps := fun j => {j.2.1.1}) (X := X) (X' := fun a => value x.F fun _ => X a)
    (fun ⟨j, p, a, b⟩ => by
      obtain ⟨f, U, k, e⟩ := (s j).exists_lift (le_trans (by norm_num) p.2) a.2 b
      have d := y.disjoint.mono_left (sub j)
      have m : Gauss.off y.S (x.gauss P c) U.graph := ⟨k.mem, On.mono k.on d.subset_compl_right⟩
      refine ⟨by simp, e ▸ Class.fibres_red m, f, fun u => ⟨(φ u).onMap U, ?_, ?_⟩⟩
      · exact e ▸ ((v u).res_red m).trans (congrArg (ValuedField.red ·) ((φ u).graph_onMap m).symm)
      · rintro _ rfl
        exact k.integralOn (r.union y.countable) (Set.union_subset_union_left _ (sub j)) d (y.generators u) (cyclic u) (y.divisor u p.2).1 (y.divisor u p.2).2)
    fun a => have ⟨n, b⟩ := old (SubField.gen_self X a)
      ⟨(hX a).1, (hX a).2.2, ⟨b, off (hX a).2.2⟩, (congrArg (x.σ.emb.symm ·) n.eq.symm).trans (x.σ.emb.symm_apply_apply n.mem)⟩
  choose w test agree using w
  have emb (z h) {ι : Type} [Finite ι] {Y : L.Sub ι} (m : SubField.gen X Y) : (V.point z h).emb (fibre x.F fun _ => Y) = w z h Y := by
    obtain ⟨j, e⟩ := x.exists_fibre fun _ _ _ m => (old m).1
    rw [← e m]
    exact eq_point_of_gen (compose (V.point z h).emb j fun _ _ _ m => e m ▸ SubField.fibres_red (le_adjoin _ _ _ (old m).2)) _
      (fun a => ⟨by simp, (congrArg ((V.point z h).emb ·) (e (by simp))).trans (agree z h a)⟩) m
  refine ⟨(isPart_adjoin _ (P.sites_frame ▸ P.frame.finite) part (equation_mem x.F unit)).fibres, rich, trace, ⌈Real.exp 7⌉₊,
    {z ∈ V.good | 0 < ord (power W z.1 1) z.2}, fun p => (V.ae_good p).and (placeLaw_power W p one_pos).ae_ord_pos,
    fun z h => ⟨_, (V.point z h.1).emb, w z h.1, fun f Y _ => test z h.1 f Y _, fun m => emb z h.1 (hN m), fun l pos E m k n => ?_⟩,
    fun f _ _ m p e => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (V.liouville f m p e) (fun _ => zero_le)
      fun _ => MeasureTheory.measure_mono fun _ h => ⟨h.1.1, h.2⟩⟩
  have big : 7 ≤ Real.log (z.1 : ℕ) := (Real.le_log_iff_exp_le (mod_cast z.1.2.pos)).2 (Nat.ceil_le.1 l)
  obtain ⟨i, rfl⟩ : ∃ i, (D i).1 = E := ⟨D.symm ⟨E, m⟩, by simp⟩
  exact (s (i, ⟨k, n⟩)).derivatives _ _ one (hD i) (fun _ m => ⟨SubField.fibres_red (le_adjoin _ _ _ (old m).2), emb z h.1 m⟩)
    (le_trans (by norm_num) big) ((V.point z h.1).specialises.comp fun j => ⟨((i, ⟨k, n⟩), ⟨⟨z.1, big⟩, j⟩), rfl, pos, h.2⟩) fun _ => (V.point z h.1).integral _

theorem claim [Q.Saturated] [Q.Interpolation] [HasSmoothedDerivatives Φ] : Claim Φ := by
  refine ⟨inferInstance, fun N B₀ p₀ b₀ => ?_⟩
  have := N.countableShapes.to_subtype
  obtain ⟨Λ, d⟩ := exists_letter N.frame (Set.countable_iUnion fun D : N.shapes =>
    ((((D.1.P.finite.union D.1.C.finite).union D.1.Z.finite).union D.1.Y.finite).union D.1.finite).countable)
  obtain ⟨J, ⟨D⟩⟩ : Small.{0} N.shapes := inferInstance
  have := Countable.of_equiv _ D
  replace D := D.symm
  choose R r dR smooth using fun j : J × ℕ+ => HasSmoothedDerivatives.smoothed (Φ := Φ) Λ (D j.1) j.2.pos (N.copy _ (D j.1).2) (Set.disjoint_iUnion_left.1 d (D j.1))
  replace r := N.frame.finite.countable.union (Set.countable_iUnion r)
  obtain ⟨y⟩ := nonempty_wheel (Φ := Φ) Λ r (Λ.disjoint.union_left (Set.disjoint_iUnion_left.2 dR))
  choose O pO hD using fun j => (D j).1.exists_part
  obtain ⟨O', pO', kernels⟩ := exists_adjoin_equation_le_associatedSubfield (Φ := Φ) N.frame
  obtain ⟨I, _, o, _, X, hX, lX⟩ := ((N.part.sup (.iSup pO)).sup pO').exists_bundles y.countable
  simp only [sup_le_iff, iSup_le_iff] at lX
  obtain ⟨B₁, p₁, b₁, trace⟩ := HasSmoothedDerivatives.traceless (Φ := Φ) N.frame
  have pX := IsPart.gen (hX · |>.2.1)
  let j := (Φ.diag.comp Φ.baseSubspaceEmb).toPartialFieldEmb (.gen X)
  have e {ι : Type} [Finite ι] (Y : L.Sub ι) : j Y = Φ.named fun _ => Y := congrArg (Φ.diag ·) (Φ.baseSubspaceEmb_apply Y)
  choose S f on using N.sites
  obtain ⟨B, l, p, b, rich⟩ := exists_le_bounded_fibres_rich ((p₀.sup p₁).sup ((isPart_range pX j).sup (.gen (A := fun g => Φ.named (N.fn g))
    fun g => have := HasLim.comp (N.fn g) Φ.p; ⟨_, f g, Φ.diag.on (Φ.limit.on_lim (.of_forall fun _ => on g _))⟩))) <|
      sup_le (sup_le b₀ b₁) <| sup_le (j.range_le.2 fun _ _ Y _ => e Y ▸ Bounds.far (P := ⊤) 0 (.const trivial le_top)) <| SubField.gen_le.2 fun g => by
        obtain ⟨_, A, u, a, e⟩ := N.isFn g
        exact funext e ▸ Bounds.far u a
  simp only [ge_iff_le, sup_le_iff] at l
  filter_upwards [eventually_part p, eventually_names_const_of_isPart pX, eventually_countable_forall.2 fun g => eventually_names_of_finite_support (f g) (on g), eventually_ground N.frame,
    eventually_countable_forall.2 fun a => eventually_names_of_finite_support Λ.both.finite (Λ.on_name a), eventually_countable_forall.2 smooth, kernels, trace]
    with x m old fn one names smooth kernels trace P frame
  let σ := x.σ.emb.restrict m
  have le : σ.range ≤ x.σ.emb.range := σ.range_le.2 fun _ _ _ h => x.σ.emb.range_self (m h)
  have mem ⦃ι : Type⦄ [Finite ι] ⦃Y : L.Sub ι⦄ (h : SubField.gen X Y) : σ.range (value x.F fun _ => Y) := ⟨_, e Y ▸ l.2.1 (j.range_self h), (old h).eq⟩
  refine ⟨σ.range, ⟨isPart_range p σ, rich x.σ m _ le_rfl le_baseConstantPart, sInf_le ⟨fun _ _ _ h => mem (lX.1.1 h), fun g => ⟨_, SubField.gen_le.1 l.2.2 g, (fn g).eq⟩⟩,
    fun z => ?_⟩, le, fun _ _ _ h => σ.range_self (l.1.1 h)⟩
  obtain ⟨A⟩ := N
  obtain rfl : P.frame = A := frame
  obtain ⟨c, z, u, h⟩ := (((eventually_countable_ball z).2 fun b _ => generic_apart x.F b).and ((generic_unit x.F).and <|
    y.valued r (by simp) _ names (isPart_range p σ) le (one P _ rfl le) (by rintro ι _ _ ⟨Y, h, rfl⟩; exact (x.σ.emb.symm_apply_apply (m h)).symm ▸ b h) hX
      (fun _ _ _ h => ⟨old h, mem h⟩) lX.1.1 D (fun j => hD j _ (lX.1.2 _)) fun j => (Set.subset_iUnion R j).trans Set.subset_union_right)).exists
  exact ⟨c, z, h (fun j => (smooth j P c rfl u).some) (rich x.σ m _ (le_adjoin ..) (kernels P _ c rfl u fun _ _ _ h => mem (lX.2 h)))
    (trace P _ c rfl u fun _ _ _ h => σ.range_self (l.1.2 h))⟩

end RankTwoForms.Integers.Series
