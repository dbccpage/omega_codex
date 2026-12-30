import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.Ends
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Main

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Filter Topology ValuedField Heights Lift.Near Real

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {𝒢 : Heights.Ground Q R j} {𝓛 : Heights.Legs S j} {α : Type} [Fintype α] [Nonempty α] {c r ε : ℝ} {𝓔 : End L S} {μ : SitedFieldEmbedding E E} [Q.Rationals] [Q.Taylor]
  (con : Concrete 𝒢 𝓛 c)
include con

set_option maxHeartbeats 400000 in
theorem End.Acts.usual_stage (acts : 𝓔.Acts 𝒢 𝓛 μ r) {s z d g a ker rel} {𝒞 : Chart 𝓛 s α} {b : Ω.Sub Unit → α → Posn → L.Sub Unit} {N J : Pad S → Posn → L.Sub Unit}
    (e : 0 < ε) (d0 : 0 < d) (h : 𝒞.IsStage z g a ε (ε * c) (d * c) ker rel) (ha : ∀ A k, Stands 𝒢 (b A k) (μ (a A k)))
    (off : ∀ A, On (zone 1 ∪ zone 3) A → ∀ k σ, On (zone 5)ᶜ (b A k σ)) (hN : ∀ Z, Stands 𝒢 (N Z) (μ (j Z.N))) (hJ : ∀ Z, Stands 𝒢 (J Z) (μ (rel Z))) :
    ∀ᶠ y in usual Θ (↑), letI σ := y.2.1.frob; ∃ P : Lift.Near.Stage L Ω α, (∀ q ∈ s, P.Meets W Q g y.2 q (b (q.A ⊔ q.A') · σ) ε ε) ∧ ∀ Z ∈ z,
      exc (N Z σ) (J Z σ) ≤ Z.rank * Z.v / 2 + 2 * ε ∧ (Weight.uniform α fun k => Q.reductionRankModulo y.2 (r * d) (J Z σ) (P.ker k ⊔ b Z.A k σ)) ≤ P.r * (Z.err + 2 * ε) := by
  classical
  have l := tendsto_natCast_atTop_atTop (R := ℝ)
  choose K hK oK using fun k => ((exists_stands 𝒢 (μ (ker k))).choose_spec.reads l).exists_on (countable_zone 0) (disjoint_zone 6 0) (.of_forall fun _ => μ.on (h.on_ker k))
  choose Γ oΓ hΓ using fun q => con.exists_const (𝒞.Γ q) (zone 1 ∪ zone 2)
  choose Γ' oΓ' hΓ' using fun q => con.exists_const (𝒞.Γ' q) (zone 3 ∪ zone 4)
  choose M oM hM using fun q => con.exists_const (𝒞.M q) (zone 5)
  replace hΓ q u := hΓ q (𝒞.fits q u).neutral_fst (𝒞.fits q u).on_fst
  replace hΓ' q u := hΓ' q (𝒞.fits q u).neutral_snd (𝒞.fits q u).on_snd
  have r0 := 𝒞.pos
  have n0 : (0 : ℝ) < Fintype.card α := by simp [Fintype.card_pos]
  obtain ⟨η, o, small, small'⟩ : ∃ η > 0, (∀ q ∈ s, Fintype.card α * (𝒞.r + η) * (q.rank * q.m / q.Λ - 2 * ε) + η <
      Fintype.card α * 𝒞.r * (q.rank * q.m / q.Λ - ε)) ∧ ∀ Z ∈ z, 𝒞.r * (Z.err + ε) + η < (𝒞.r + η) * (Z.err + 2 * ε) := by
    refine Eventually.exists_gt (.and (s.eventually_all.2 fun _ _ => ?_) (z.eventually_all.2 fun _ _ => ?_)) <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp only [add_zero]; gcongr; linarith)
  have const {θ : ℝ} (p : 0 < θ) (δ) (p' : 0 < δ) : ∀ᶠ n : ℕ in atTop, 0 < θ ∧ |log θ| ≤ δ * n := ((l.const_mul_atTop p').eventually_ge_atTop _).mono fun _ => .intro p
  have source q (u : q ∈ s) : Stands 𝒢 (fun _ => (Γ q ⊓ Γ' q).tens (M q)) (μ ((𝒞.Γ q ⊓ 𝒞.Γ' q).tens (𝒞.M q))) := by
    have e {L : Lin} (X : L.Sub Unit) : X.left α = (X.right α).comap (.pull Prod.swap) := by ext; simp
    rw [acts.neutral (Class.tens _ (Class.inf _ (𝒞.fits q u).neutral_fst (𝒞.fits q u).neutral_snd) (𝒞.neutral q))]
    simp only [tens, e]
    exact ((((hΓ q u).1.inf (hΓ' q u).1).right α).comap _).inf ((hM q (𝒞.neutral q) (𝒞.on_M q)).1.right _)
  have target (q : SubspacePairCondition Ω) := Reads.kernels (𝒢 := 𝒢) (t := (↑)) (A := fun k n σ => if ↑(g k) ∈ q.U then K k n σ ⊔ b (q.A ⊔ q.A') k σ else ⊤)
    (X := fun k _ => μ (if ↑(g k) ∈ q.U then ker k ⊔ a (q.A ⊔ q.A') k else ⊤)) fun k => by
      split_ifs; exacts [by rw [Hom.map_sup]; exact (hK k).sup ((ha _ k).reads l), by rw [Lax.map_top]; exact (hK k).top]
  filter_upwards [tendsto_fst_usual.eventually (eventually_all.2 oK), eventually_all.2 fun k => (hK k).top.eventually_excess_frob_le (hK k) con o,
    s.eventually_all.2 fun q u => ((source q u).reads l).usual_reductionRankModulo (target q) con o (const e),
    z.eventually_all.2 fun Z _ => (((hN Z).reads l).eventually_excess_frob_le ((hJ Z).reads l) con e).and <|
      eventually_all.2 fun k => ((hJ Z).reads l).usual_reductionRankModulo ((hK k).sup ((ha Z.A k).reads l)) con o (const (mul_pos acts.mem.1 d0))] with ⟨n, x⟩ oK rank fills pads
  simp only [← Hom.map_sup μ.toHom, mul_assoc r, acts.excMod _ _ (mul_pos d0 con.pos), μ.excess_hom_eq] at pads
  refine ⟨⟨𝒞.r + η, by positivity, (K · n x.1.frob), fun k => oK .., fun k => ?_, Γ, Γ', oΓ, oΓ'⟩,
    fun q u => ⟨(hΓ q u).2.trans_le (𝒞.fits q u).rk_fst, (hΓ' q u).2.trans_le (𝒞.fits q u).rk_snd, fun {s} pos le => ?_⟩,
    fun Z u => ⟨by linarith [(pads Z u).1, h.excessLeHalfAdd Z u], ?_⟩⟩
  · have := rank k; simp [excess_of_ge₂ le_top] at this; linarith [h.rank k]
  · have q0 := q.pos; have s0 := mul_pos e pos; have c0 := mul_pos e con.pos
    have := disjoint_stage_sites_reserved; have : Disjoint (zone 1 ∪ zone 2 ∪ (zone 3 ∪ zone 4)) (zone 5) := by simp (disch := decide) [disjoint_zone]
    refine le_trans ?_ (excMod_le_hull _ (countable_zone 5) (Galois.Point.on _ (by sites [oΓ q, oΓ' q]))
      (fun k => Galois.Point.on _ (Class.sup _ (by sites [oK k x.1.frob]) (off _ q.on_sup ..))) ((toPlace W x).on (oM q)) (s0.trans_le le) (by positivity) ?_)
    · have low := (h.fills q u).trans <| (acts.excMod _ _ c0).ge.trans (excMod_mono _ _ (mul_le_of_le_one_left c0.le acts.mem.2) (mul_pos acts.mem.1 c0))
      rw [map_kernels μ.toLax] at low
      replace low := low.trans (sub_le_iff_le_add.1 (abs_sub_le_iff.1 (fills q u)).2)
      rw [← excMod_toPlace pos e, map_kernels, Galois.Point.map_tens _ (by sites [oΓ q, oΓ' q, oM q])] at low
      simp only [apply_ite, Lax.map_top] at low
      grw [← excMod_mono _ _ le s0, ← sub_le_iff_le_add'.2 ((small q u).le.trans low)]
      apply le_of_eq; dsimp only; field
    · rw [Spec.rk_eq, (hM q (𝒞.neutral q) (𝒞.on_M q)).2, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [𝒞.rk_M q, mul_pos n0 o]
  · grw [Weight.mono _ (fun k => sub_le_iff_le_add.1 (abs_le.1 ((pads Z u).2 k)).2) (.of_finite _) (.of_finite _), Weight.map_add, Weight.const,
      Weight.IsMean.mass_eq, Weight.uniform_apply, h.share Z u, ← small' Z u]
    apply le_of_eq; field

omit con [HasCopies L] [Q.Crossings] [Q.Rationals] [Q.Taylor] in
theorem hasLim_of_isFn {I : Type} {A : ℕ → Posn → L.Sub Unit} (f : ∀ n, Q.IsFn₂ (A n)) (n : I → ℕ) (t : I → Posn) : HasLim fun i => A (n i) (t i) := by
  choose T c o using fun n => (f n).sites
  exact .of_on (Set.countable_iUnion c) fun i => On.mono (o ..) (Set.subset_iUnion ..)

theorem exists_series [Q.HasMembers Y] {𝒩 : Net} {s 𝒜} (net : 𝒩.Serves S Y s 𝒜) (same : ∀ p, Θ.primes.div p = W.primes.div p) {𝒟 : Set (SubspacePairCondition Ω)}
    {𝒵 : Set (Pad S)} (cD : 𝒟.Countable) (cZ : 𝒵.Countable) (fair : ∀ s : Finset (SubspacePairCondition Ω), ↑s ⊆ 𝒟 → 𝒩.IsGenericEquidistributed 𝓛 s)
    (stages : ∀ (s : Finset (SubspacePairCondition Ω)) (z : Finset (Pad S)), ↑s ⊆ 𝒟 → ↑z ⊆ 𝒵 → HasStages 𝒢 𝓛 s z) :
    ∃ J : Pad S → ℕ → Posn → L.Sub Unit, (∀ X n, Q.IsFn₂ (J X n)) ∧ ∀ {𝓔 : End L S} {μ a s}, 𝓔.Acts 𝒢 𝓛 μ a → s ∈ typicalFar W → (𝓔.net 𝒩).Serves S Y s 𝒜 →
      (𝓔.net 𝒩).IsGenericEquidistributed 𝓛 ∅ → ∀ᶠ r in slow W Θ (↑), r.toFar ∈ s → ∀ u, r.HasUnit Q u → ∀ f (good : r.IsGood R f),
        ∃ (𝒯 : Table r.toFar (r.const R) fun i => 𝒩.w (r.c i)) (Z d : _), Tendsto d r.𝒰 atTop ∧ 𝒯.IsGeneric f ∧
          (∀ U ∈ 𝒜, 𝒯.HasLaw (fun _ k => 𝓔.point (𝒩.point _ k)) good.quadrics U) ∧
          (𝒯.twist 𝓔.toSymmetry).Supplies Q Z (fun _ k => 𝒩.point _ k) (.id Ω) 𝒟 𝒵 d fun X i => 𝓔.op (J X (r.c i)) (r.p i).frob := by
  have l := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨⟨D, sD, eD⟩, z, sZ, eZ⟩ := And.intro (exists_exhaustion cD) (exists_exhaustion cZ)
  choose! a oa val using fun A : Ω.Sub Unit => exists_values (L := L) (j := j) (A := A) net.type ((countable_zone 1).union (countable_zone 3))
  obtain ⟨ε, -, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, large, h⟩ := exists_slow fun k => net.filter ▸ stages _ _ (sD k) (sZ k) _ (pos k) _ (mul_pos (pos k) con.pos) 𝒩 (j <| a · ·) (fair _ (sD k)) fun A o =>
    ⟨by have := val A o (.id L S); rwa [End.id_const] at this,
      fun x => On.mono (j.on (oa A o x)) (Set.subset_sdiff.2 ⟨by grind, by simp (disch := decide) [disjoint_zone]⟩)⟩
  obtain ⟨x, h⟩ := Eventually.choice (r := fun (m : ℕ) (x : ℝ × (Pad S → E.Sub Unit)) => m < x.1 ∧ ∃ (𝒞 : Lift.Near.Chart 𝓛 (D (k m)) _) (ker : _),
      𝒞.IsStage (z (k m)) (𝒩.point m) (fun A i => j (a A ⟨m, i⟩)) (ε (k m)) (ε (k m) * c) (x.1 * c) ker x.2) <| h.mono fun m h => by
    obtain ⟨𝒞, h⟩ := h _ le_rfl
    obtain ⟨ker, rel, -, -, h⟩ := h _ _ l l fun δ p => ((isLittleO_pow_exp_pos_mul_atTop 1 p).bound one_pos).natCast_atTop.mono (by simp)
    obtain ⟨n, h, lt⟩ := (h.and ((l.atTop_div_const con.pos).eventually_gt_atTop m)).exists
    exact ⟨(_, rel n), lt, 𝒞, ker n, by rwa [div_mul_cancel₀ _ con.pos.ne']⟩
  choose J hJ using fun X m => exists_stands 𝒢 ((x m).2 X)
  refine ⟨J, fun _ _ => (hJ ..).1, fun {𝓔 μ ρ s} acts typ net fair => ?_⟩
  have witness (A x) : ∃ b, Stands 𝒢 b (μ (j (a A x))) ∧ (On (zone 1 ∪ zone 3) A → ∀ σ, On (own ∪ zone 5)ᶜ (b σ)) := by
    obtain ⟨b, h⟩ := exists_stands 𝒢 (μ (j (a A x)))
    by_cases o : On (zone 1 ∪ zone 3) A; swap; exact ⟨b, h, (absurd · o)⟩
    obtain ⟨g, h, k⟩ := h.exists_off (countable_auxSet.union (countable_zone 5)) (On.compl (μ.on (j.on (oa A o x))) (by simp (disch := decide) [disjoint_zone]))
    exact ⟨_, h, fun _ => k⟩
  choose b hb ob using witness
  choose N hN using fun X : Pad S => exists_stands 𝒢 (μ (j X.N))
  have rep (A) (o : On (zone 1 ∪ zone 3) A) := con.slow_rep (b := b A) l fair net.filter (val A o 𝓔) fun x => acts.const (a A x) ▸ hb A x
  filter_upwards [net.slow_hasType R typ same l, net.slow_alike R typ same l, (eventually_countable_ball cD).2 fun q _ => rep _ q.on_sup,
    (eventually_countable_ball cZ).2 fun X _ => rep _ (On.inl X.on_A), slow_eventually <| h.mono fun m h => h.2.elim fun _ k' => k'.elim fun _ k' =>
      acts.usual_stage con (b := fun A i => b A ⟨m, i⟩) (pos (k m)) (m.cast_nonneg.trans_lt h.1) k' (fun _ _ => hb ..)
        (fun A o _ _ => On.mono (ob A _ o _) (Set.compl_subset_compl.2 Set.subset_union_right)) hN fun X => acts.stands (hJ X m)]
    with r type law repD repZ stage typ u unit f good
  obtain ⟨𝒯, value⟩ := Run.exists_table _ (type typ f good).1
  obtain ⟨Z, stage⟩ := skolem.1 stage
  refine ⟨𝒯, Z, _, ((tendsto_atTop_mono' _ (h.mono fun _ h => h.1.le) l).const_mul_atTop acts.mem.1).comp r.tendsto_c, ?_, ?_, ?_⟩
  · obtain ⟨⟩ := 𝒯; obtain rfl := value
    exact ⟨fun X => by simpa using ((Far.embeds_iff.1 good.embeds).eq_point r.isFar_one.generic (S.const.incl_mem X)).symm, (type typ f good).1, (type typ f good).2⟩
  · obtain ⟨⟩ := 𝒯; obtain rfl := value; exact law typ f good
  refine Table.supplies _ (b := fun A x => b A ⟨r.c x.1, x.2⟩ (r.p x.1).frob) unit (zero.comp (large.comp r.tendsto_c))
    (fun A o _ => On.mono (ob A _ o _) (Set.compl_subset_compl.2 Set.subset_union_left))
    (fun X => ⟨hasLim_of_isFn (fun m => (acts.stands (hJ X m)).1) .., (hN X).1.hasLim _, con.ultralimit_frobenius_eq_const r (acts.const X.N ▸ hN X)⟩)
    (fun q x => ⟨repD q x 𝒯 value, ?_⟩) fun X x => ⟨repZ X x 𝒯 value, ?_⟩
  · filter_upwards [stage, (large.comp r.tendsto_c).eventually (eD q x)] with i h using h.1 q
  · filter_upwards [stage, (large.comp r.tendsto_c).eventually (eZ X x)] with i h using h.2 X

end RankTwoForms.Same.Near
