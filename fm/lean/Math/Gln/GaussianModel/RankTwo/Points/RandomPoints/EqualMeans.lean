import Gln.GaussianModel.RankTwo.Points.RandomPoints.Rounding

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Places (order)
open Weight (uniform IsLimit isLimit_ultralimit)
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Rules W} {p : RayPrime} {θ : ℝ}

theorem Far.ae_slope_ne (F : Far W) (y : F.I → ℕ) : ∀ᶠ x in F.slope.ae, ∀ᶠ i in F.𝒰, (y i : ZMod (F.p i)) ≠ x i := by
  refine (Weight.ae_ulim_iff_tendsto_prob_zero (p := fun i (x : ℕ) => (y i : ZMod (F.p i)) ≠ x) _).2 ((F.tendsto_real.const_div_atTop 1).congr fun i => ?_)
  simpa [Weight.uniform_apply, Weight.ite_const (slopes _)] using (slopes_residue fun x : ZMod (F.p i) => if y i = x then 1 else 0).symm

theorem Parts.exists_select (D : Parts W p) : ∃ s : L.Place → D.κ, (∀ f : D.κ → L.Place → ℝ, (∀ k, Measurable (f k)) → Measurable fun v => f (s v) v) ∧
    ∀ θ > 0, ∀ X X' : D.κ → L.Sub Unit, ∫ v, (testAt (power W p 1) v).dist θ (X (s v)) (X' (s v)) ∂places W p = D.mean fun k => distAt (θ • D.V k) (X k) (X' k) := by
  have := D.mean.nonempty
  let s (v) := Classical.epsilon fun k => 0 < ord (D.V k) v
  have pos k := (D.moduli.modulus k (Finset.mem_univ k)).toPosDiv
  refine ⟨s, fun f m => (measurable_from_prod_countable_right (f := fun x : (D.κ → Prop) × _ => f (Classical.epsilon x.1) x.2) fun x => m (Classical.epsilon x)).comp
    (f := fun v => (fun k => 0 < ord (D.V k) v, v)) (by fun_prop), fun θ o X X' => ?_⟩
  have e k : ddeg (D.V k) * distAt (θ • D.V k) (X k) (X' k) = ∫ v, order (D.V k) v * (testAt (D.V k) v).dist θ (X k) (X' k) := by
    rw [← (PlaceLaw.of (pos k)).integral_dist o, (PlaceLaw.of (pos k)).integral_eq, mul_div_cancel₀ _ (pos k).pos.ne']
  simp only [(placeLaw_power W p one_pos).integral_eq, Parts.mean, Weight.ofFinset_apply, div_mul_eq_mul_div, e, ← Finset.sum_div, divisorDegree_power, one_mul]
  rw [← integral_finsetSum (f := fun k v => order (D.V k) v * (testAt (D.V k) v).dist θ (X k) (X' k)) _
    fun k _ => (Places.integrable_order _).mul_bdd (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun _ => (abs_of_nonneg (testAt_dist_nonneg ..)).trans_le (testAt_dist_le ..))]
  congr 1; apply integral_congr_ae
  filter_upwards [ae_all_iff.2 fun k => Motives.ae_hasOrder (pos k).nonneg, ae_all_iff.2 fun k => ae_ord_eq_order (D.V k),
    Motives.ae_hasOrder (power_nonneg (W := W) (p := p) zero_le_one), ae_ord_eq_order (power W p 1)] with v h e h' e'
  have zero k (n : k ≠ s v) : order (D.V k) v = 0 := (Places.order_nonneg ..).antisymm' <| not_lt.1 fun o =>
    (lt_min o ((Classical.epsilon_spec (p := fun k => 0 < ord (D.V k) v) ⟨k, e k ▸ o⟩).trans_eq (e _))).ne'
      ((D.moduli.disjoint (by simp) (by simp) n ▸ (h k).inf (h (s v))).unique (.zero v))
  have sum := Motives.HasOrder.sum (S := .univ) fun k _ => h k
  rw [D.sum] at sum; replace sum := h'.unique sum
  rw [Fintype.sum_eq_single _ zero] at sum
  rw [Fintype.sum_eq_single (s v) fun k n => by simp [zero k n]]
  simp only [Tests.dist, Tests.exc, testAt, e, e', sum]

variable (σ : SmallNumbers W) (H : Scattered Y)
include σ H

theorem RandomBasis.data_eq {μ} (r : RandomBasis μ) : ∀ᶠ F in typicalFar W, ∀ w, IsLimit F.𝒰 (fun i => μ (F.p i)) w → ∀ᶠ B in w.ae, ∀ g,
    F.data Y (F.translate g (F.ofBasis B)) = F.data Y (F.translate g fun i => (B i * (toLine (F.p i))⁻¹, 0)) := by
  refine (r.value_eq σ H (fun p B => (B * (toLine p)⁻¹, 0)) (by fun_prop) (fun _ _ => rfl) fun m Θ h k => (eventually_toLine W m Θ k).mono fun p c => ?_).mono
    fun F h w l => (h w l).mono fun B e g => Prod.ext (F.plane_congr (.of_forall fun i => ?_)) (funext fun m => by simp only [Far.value_translate, e])
  · have (B : G) := c (B * (toLine p)⁻¹)
    simp only [inv_mul_cancel_right] at this; simp [this, k.le]
  exact congrArg (g • ·) ((mk_fromLine (F.p i) (B i) 0).trans (.trans (by rw [inv_mul_cancel_right]) (randomPoints_lemma2 (F.p i) (B i * (toLine (F.p i))⁻¹))))

theorem typical_cross : ∀ᶠ F in typicalFar W, ∃ w, IsLimit F.𝒰 (fun i => crossLaw (F.p i)) w ∧
    ∀ g Φ, Bdd Φ → (w fun B => Φ (F.data Y (F.translate g (F.ofBasis B)))) = F.w fun z => Φ (F.data Y (F.translate g z)) := by
  filter_upwards [randomBasis_cross.data_eq σ H] with F same
  have h := isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  have l := (isLimit_ultralimit F.𝒰 fun _ => .ofMeasure volume).map₂ (h.map₂ h fun _ => Prod.mk) fun i Λ a => crossBasis (F.p i) Λ a.1 a.2
  refine ⟨_, l, fun g Φ b => (Weight.congr_ae _ ((same _ l).mono fun _ e => congrArg Φ (e g)) (b.comp _) (b.comp _)).trans ?_⟩
  refine F.lattice.congr fun Λ => F.slope.congr fun y => F.slope.congr_ae ((F.ae_slope_ne y).mono fun x n => congrArg Φ ?_) (b.comp _) (b.comp _)
  simp only [crossBasis, mul_inv_cancel_right]
  refine Prod.ext (F.plane_congr (.of_forall fun i => ?_)) (funext fun m => ?_)
  · simp only [Far.translate, ← mul_assoc g, crossPoint, Far.point, crossing, rowBasis, mk_mul_ofInt]
  simp only [Far.value_translate]
  refine congrFun (F.value_eq_of_near Y fun m h k => ?_) _
  filter_upwards [n, F.tendsto_cofinite.eventually (eventually_far_le m)] with i n l using (near_crossPoint n l).mono k.le

theorem typical_round {J : RayPrime → ℕ} (t : Tendsto J cofinite atTop) (l : ∀ᶠ p in cofinite, J p ≤ p) :
    ∀ᶠ F in typicalFar W, ∀ u, IsLimit F.𝒰 (fun i => roundLaw (F.p i) (J (F.p i))) u → F.IsRandom Y (u.map F.ofBasis) := by
  obtain ⟨K, h⟩ := randomBasis_cross.exists_reaches
  filter_upwards [h.typical σ H, (reaches_line h.tendsto h.le).typical σ H, (reaches_line t l).typical σ H, typical_cross σ H] with F x y z ⟨w, k, e⟩ u l
  have := l.isMean
  exact ⟨inferInstance, fun Φ m b => (z _ u (isLimit_ultralimit ..) l Φ m b).symm.trans <| (y _ _ (isLimit_ultralimit ..) (isLimit_ultralimit ..) Φ m b).trans <|
    (x w _ k (isLimit_ultralimit ..) Φ m b).symm.trans (by simpa using e 1 Φ b)⟩

theorem RandomBasis.typical {μ} (r : RandomBasis μ) : ∀ᶠ F in typicalFar W, ∀ w, IsLimit F.𝒰 (fun i => μ (F.p i)) w → F.IsRandom Y (w.map F.ofBasis) := by
  obtain ⟨J, h⟩ := r.exists_reaches
  filter_upwards [h.typical σ H, typical_round σ H h.tendsto h.le] with F x y w l
  have := l.isMean
  exact ⟨inferInstance, fun Φ m b => (x w _ l (isLimit_ultralimit ..) Φ m b).trans ((y _ (isLimit_ultralimit ..)).apply Φ m b)⟩

omit [Sheaves L] [Places L] in
theorem eventually_small_distAt {J : ℕ → ℕ} (t : Tendsto J atTop atTop) (D : ℕ → ∀ p, Parts W p) (r : ∀ P p, (D P p).κ → Qbar → Qbar)
    (k : ∀ᶠ P in atTop, ∀ p ∈ dyadic P, ∀ k, ∀ᶠ z in (σ.law P).ae, Agree W ((D P p).V k) p (J P) z (r P p k z)) (m : Member) (o : 0 < θ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ P in atTop, (dyadicLaw P fun p => σ.points P fun z => (D P p).mean fun k =>
      distAt (θ • (D P p).V k) (Y.member ⟨z.1, p.leg, 1, z.2⟩ m) (Y.member ⟨z.1, p.leg, 1, r P p k z.2⟩ m)) ≤ ε := by
  obtain ⟨C, c, small⟩ := dyadic_meanEx σ H
  have := Y.C_pos; have := m.pos 0
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 10 * δ = ε := ⟨ε / 10, by positivity, by field_simp⟩
  obtain ⟨R, tight⟩ := (tendsto_prob_altitude.eventually_le_const (u := δ ^ 2 / (8 * Y.C)) (by positivity)).exists
  obtain ⟨N, n, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (pow_pos d 2))).exists
  obtain ⟨Θ, deep, l⟩ := ((eventually_ge_atTop θ).and ((((tendsto_id.const_div_atTop (N ^ (datum.d + 1) * m.scale 0 * ((size m.g * (3 * R)).log + m.skew))).add_const
    (1 / N : ℝ)).const_mul C).eventually_le_const (u := δ ^ 2) (by simpa [div_eq_mul_inv] using l))).exists
  have O := o.trans_le deep
  obtain ⟨J₀, j, depth, room⟩ := (eventually_depth Θ (m.scale 0) (h := δ ^ 2 / Y.C) (by positivity) (m.pos 1)).exists
  filter_upwards [k, small m (3 * R) N n Θ O, t.eventually_ge_atTop J₀, eventually_dyadic ((tendsto_prime.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1))]
    with P k small big ord
  let E (B p) := meanEx Y (D P p) (σ.law P) Θ (m.g * B) (m.leg 0 * p.leg) (m.leg 1)
  have b B : dyadicLaw P (E B) ∈ Set.Icc 0 (8 * Y.C) := ⟨Weight.IsFinite.nonneg _ fun _ => (meanEx_mem ..).1,
    (dyadicLaw_le_add (g := fun _ => 0) (c := Y.C + Y.C) (by positivity) fun _ _ => (meanEx_mem ..).2.trans (by simp)).trans_eq (by simp; ring)⟩
  have mean : (dyadicLaw P fun p => netLaw P (E · p)) ≤ 2 * δ ^ 2 := by
    grw [Weight.IsFinite.comm, netLaw, Weight.map_apply, Weight.le_add_prob _ (g := fun _ => δ ^ 2) {Λ | R < altitude Λ} _
      (fun _ _ => le_add_of_nonneg_of_le (sq_nonneg δ) (b _).2) (.of_mem fun _ => b _), tight]
    · simp only [Weight.const, Weight.IsMean.mass_eq]; field_simp; norm_num
    intro Λ low
    have s : size (net P Λ) ≤ 3 * R := by grw [size_net, show altitude Λ ≤ R from not_lt.1 low]
    refine (small _ _ s).trans (l.trans' ?_)
    dsimp only [id]; gcongr; exacts [size_pos _, (size_mul_le ..).trans (mul_le_mul_of_nonneg_left s (size_pos _).le)]
  refine (dyadicLaw_le_add (g := fun p => netLaw P (E · p) / δ) (c := 2 * δ) (by positivity) fun p mem => ?_).trans (by grw [Weight.div_const, mean]; field_simp; norm_num)
  refine le_trans (b := netLaw P fun B => σ.law P fun z => (D P p).mean fun k => (Y.ex ⟨m.g * B, m.leg 0 * p.leg, m.leg 1, z⟩ +
    Y.defect (Θ • (D P p).V k) ⟨m.g * B, m.leg 0 * p.leg, m.leg 1, z⟩) / δ + 2 * δ) ?_ (by simp [E, meanEx])
  refine Weight.IsFinite.mono (netLaw P) fun B => Weight.IsFinite.mono_ae (σ.law P) <| (eventually_all.2 (k p mem)).mono fun z k => Weight.IsFinite.mono (D P p).mean fun i => ?_
  have v := ((D P p).moduli.modulus i (Finset.mem_univ i)).nonneg
  have con := (k i (m.g * B) (h := δ ^ 2 / Y.C) (w := m.leg 1) j ((ord p mem).trans (coe_far m p).ge) (by positivity) ((room p _ (coe_far m p).le).trans big)).of_le
    (sub_nonneg.1 (sub_smul _ Θ ((D P p).V i) ▸ Places.smul_div_nonneg (sub_nonneg.2 depth) v))
  simp only [Rules.member, Member.problem_mk, mul_one]
  exact (distAt_smul_mono _ _ v o deep).trans ((le_of_sq_le (Y.distAt_le ((D P p).modulus O i) con) d).trans_eq (by field_simp; ring))

theorem typical_small : ∀ᶠ F in typicalFar W, F.Like (F.value Y) (F.small σ fun i => dyadicBase (F.p i)) := by
  obtain ⟨J, t, k⟩ := exists_slow fun n => (eventually_ge_atTop n).and (σ.parts n _ (Nat.one_div_pos_of_nat (n := n)))
  obtain ⟨P₀, k⟩ := eventually_atTop.1 k
  have best (P) (p : RayPrime) : ∃ (D : Parts W p) (r : D.κ → Qbar → Fin (p.1 ^ J P)), P₀ ≤ P ∧ p ∈ dyadic P → ∀ k,
      (∀ ρ, (σ.law P).prob {z | r k z = ρ} ≤ (1 + 1 / (J P + 1)) / p.1 ^ J P) ∧ ∀ᶠ z in (σ.law P).ae, Agree W (D.V k) p (J P) z (r k z : ℕ) := by
    by_cases h : P₀ ≤ P ∧ p ∈ dyadic P; swap; exact ⟨.one W p, 0, h.elim⟩
    obtain ⟨κ, _, V, mod, sum, k⟩ := (mem_dyadic.1 h.2).elim ((k P h.1 _ le_rfl).2 p)
    choose r k using k
    exact ⟨⟨V, mod, sum⟩, r, fun _ => k⟩
  choose D r spec using best
  choose s meas int using fun P p => (D P p).exists_select
  let ρ (P p v z) : ℕ := r P p (s P p v) z
  have same := typical_value_eq Y (fun p => σ.points (dyadicBase p)) (fun p _ z => fromLine p z.1 z.2) (fun p v z => fromLine p z.1 (ρ (dyadicBase p) p v z.2)) fun m θ o => by
    have j P (p : RayPrime) (z : G × Qbar) : Measurable fun v => gapAt Y m θ p v (fromLine p z.1 z.2) (fromLine p z.1 (ρ P p v z.2)) :=
      meas P p (fun k v => gapAt Y m θ p v _ (fromLine p z.1 (r P p k z.2 : ℕ))) fun _ => measurable_testAt_dist _ _ _ measurable_id measurable_const
    refine typicalFar_tendsto (f := fun P p v => σ.points P fun z => gapAt Y m θ p v (fromLine p z.1 z.2) (fromLine p z.1 (ρ P p v z.2)))
      ⟨fun _ _ => Weight.IsFinite.nonneg _ fun _ => (gapAt_mem Y).1, .of_mem fun _ => Weight.mem_Icc _ fun _ => gapAt_mem Y, fun p => Weight.IsFinite.measurable _ (j _ p)⟩
      fun ε e => ?_
    filter_upwards [eventually_small_distAt σ H t D (fun P p k z => (r P p k z : ℕ)) ((eventually_ge_atTop P₀).mono fun P l p m k => (spec P p ⟨l, m⟩ k).2) m o e,
      eventually_dyadic (eventually_far_le m)] with P l big
    grw [dyadicMean_eq, ← l]
    refine (dyadicLaw_le_add le_rfl fun p mem => ?_).trans_eq (by rw [mul_zero, add_zero])
    simp only [Weight.IsFinite.integral _ fun z => (Bdd.of_mem fun _ => gapAt_mem Y).integrable (j P _ z).aestronglyMeasurable]
    simp only [gapAt, member_fromLine Y (big p mem), ← int P _ θ o, ρ, add_zero, le_rfl]
  filter_upwards [same, typical_round σ H (t.comp tendsto_base) ((tendsto_base.eventually_ge_atTop P₀).mono fun p l => (k _ l _ le_rfl).1.trans (dyadicBase_lt p).le)]
    with F same round
  have l := isLimit_ultralimit F.𝒰 fun i => σ.points (dyadicBase (F.p i))
  refine ⟨inferInstance, fun Φ m b => .trans ?_ (((round _ (isLimit_ultralimit ..)).comp Prod.snd).apply Φ m b)⟩
  refine .trans ?_ ((l.map fun i z => z.1 * upper (ρ (dyadicBase (F.p i)) (F.p i) (F.v i) z.2 : Adele)).apply_eq (isLimit_ultralimit ..) (fun ε e => ?_)
    (f := fun B => Φ (F.value Y (F.ofBasis B))) (m.comp (Loeb.measurable_map F.𝒰 fun i B => fromLine (F.p i) B)) (b.comp _))
  · refine Weight.congr_ae (.ulim ..) ((same _ l).mono fun z e => congrArg Φ (e.trans ?_)) (b.comp _) (b.comp _)
    rw [F.value_fromLine, F.value_fromLine]
    refine funext fun m => dist_le_zero.1 (F.dist_member_le Y le_rfl ?_)
    filter_upwards [(F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)] with i l
    simpa [Member.problem, mul_assoc] using (Near.upper_nat (B := m.g * (z i).1) (α := 0) (w := m.leg 1) (l.trans (coe_far m _).ge) (ρ (dyadicBase (F.p i)) (F.p i) (F.v i) (z i).2)).symm
  filter_upwards [(tendsto_dyadicBase.comp F.tendsto).eventually ((eventually_ge_atTop P₀).and ((tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const e))] with i l A
  have dom := (spec _ (F.p i) ⟨l.1, mem_dyadic.2 ⟨dyadicBase_lt _, le_dyadicBase _⟩⟩ (s _ _ (F.v i))).1
  refine le_trans (b := (1 + ε) * (roundLaw (F.p i) (J (dyadicBase (F.p i)))).prob A) ?_ (by rw [one_add_mul]; gcongr; exacts [le_rfl, mul_le_of_le_one_right e.le (by simp)])
  simp only [Weight.prob, roundLaw, Weight.map_apply, Weight.prod_apply]
  rw [← Weight.const_mul]
  refine Weight.IsFinite.mono _ fun B => ((σ.law _).apply_comp (r _ _ _) fun ρ => A.indicator (fun _ => 1) (B * upper (ρ.1 : Adele))).trans_le ?_
  rw [Weight.uniform_apply, ← mul_div_assoc, mul_div_right_comm, Finset.mul_sum]
  gcongr with ρ
  exacts [Set.indicator_nonneg (by simp) _, (dom ρ).trans (by simp only [Fintype.card_fin, Nat.cast_pow]; exact div_le_div_of_nonneg_right (add_le_add_right l.2 _) (by positivity))]

theorem RandomLaw.typical {μ} [∀ p, IsProbabilityMeasure (μ p)] (r : RandomLaw μ) :
    ∀ᶠ F in typicalFar W, ∀ w, IsLimit F.𝒰 (fun i => .ofMeasure (μ (F.p i))) w → F.IsRandom Y (w.map fun g i => (g i, 0)) := by
  filter_upwards [r.basis.typical σ H, r.basis.data_eq σ H] with F h same w l
  have := l.isMean
  replace l := l.map fun i g => g * toLine (F.p i)
  refine ⟨inferInstance, fun Φ m b => .trans ?_ ((h _ l).apply Φ m b)⟩
  simpa using (Weight.congr_ae _ ((same _ l).mono fun _ e => congrArg Φ (e 1)) (b.comp _) (b.comp _)).symm

theorem sameMeans_of : SameMeans Y := ⟨fun r => (r.typical σ H).mono fun _ h => h _ (isLimit_ultralimit ..), (typical_small · H)⟩

end RankTwoForms.Points
