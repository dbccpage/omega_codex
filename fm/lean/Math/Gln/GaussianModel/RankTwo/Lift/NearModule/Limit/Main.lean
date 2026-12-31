import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.OneSetModule
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.LargePrimeValues
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.StageDiagonal
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.Main
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Main

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Descent Filter Topology ValuedField MeasureTheory Real

theorem exists_algebra {s : Set (Set Lattices.Lat)} (c : s.Countable) (m : ∀ U ∈ s, MeasurableSet U) :
    ∃ 𝒜 ⊇ s, 𝒜.Countable ∧ IsSetAlgebra 𝒜 ∧ volume.MeasureDense 𝒜 := by
  obtain ⟨t, k, d⟩ := exists_countable_measureDense (volume : Measure Lattices.Lat)
  refine ⟨_, fun _ h => self_subset_generateSetAlgebra (.inl h), countable_generateSetAlgebra (c.union k), isSetAlgebra_generateSetAlgebra, fun U h => ?_,
    fun U m f ε e => (d.approx U m f ε e).imp fun _ => .imp_left fun h => self_subset_generateSetAlgebra (.inr h)⟩
  exact IsSetAlgebra.generateSetAlgebra_subset (ℬ := {U : Set Lattices.Lat | MeasurableSet U}) (Set.union_subset m d.measurable)
    (by constructor <;> simp +contextual) h

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
set_option linter.unusedSectionVars false

namespace Table
variable {F : Far W} {f : SitedFieldEmbedding S.const.lin (FieldUltrapower F.𝒰 L)} {P : F.I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] {𝒯 : Table F f w} {Z : ∀ i, Stage L Ω (P i)}
  {g : ∀ i, P i → Lattices.Lat} {𝒟 : Set (SubspacePairCondition Ω)} {𝒵 : Set (Pad S)} {d : F.I → ℝ} {J : Pad S → F.I → L.Sub Unit} {f₁ : SitedFieldEmbedding S.const.lin F.K}

variable (𝒯) in
def twist (σ : Symmetry S) : Table F (f.comp σ.const) w where
  value i z m := 𝒯.value i z (σ.member m)
  on_value _ _ _ := 𝒯.on_value ..
  rk_value _ _ _ := 𝒯.rk_value ..
  fns := 𝒯.fns.restrict σ.emb
  member m := by simpa [σ.emb_member] using 𝒯.member (σ.member m)
  const C := by simpa using 𝒯.const (σ.const C)

theorem IsGeneric.twist (h : 𝒯.IsGeneric f₁) (σ : Symmetry S) : (𝒯.twist σ).IsGeneric (f₁.comp σ.const) :=
  ⟨fun _ => h.comm _, Sample.type_twist h.deep σ, Sample.type_twist h.shallow σ⟩

theorem Supplies.twist {ρ} (h : 𝒯.Supplies Q Z g ρ 𝒟 𝒵 d J) (σ : Symmetry S) (onto : ∀ B : Ω.Sub Unit, ∃ A, σ.emb A = B) :
    (𝒯.twist σ).Supplies Q Z g (ρ.comp σ.emb) 𝒟 𝒵 d J := by
  refine ⟨h.rank, fun {q A _ _} m k => σ.emb.rk_eq A ▸ h.above m k, fun {X N A _ _} m k => ?_⟩
  obtain ⟨⟨B, b, η, r, o, o', l, s⟩, few⟩ := h.small (N := σ.const N) (A := σ.emb A) m (by simpa using k)
  obtain ⟨B, rfl⟩ := onto B
  exact ⟨⟨B, b, η, r, σ.emb.on_iff.1 o, o', by simpa using l, s⟩, few⟩

theorem Supplies.hasSides {e V U α β ε 𝒜} (h : 𝒯.Supplies Q Z g (turned S e) 𝒟 𝒵 d J) (s : Suffice V 𝒟 𝒵 e) {k : Lin} [Tensor k] [ValuedField k]
    {σ : SitedFieldEmbedding F.K k} {𝒱 : Valued S (σ.comp f₁) F.𝒰 (fields F) w} (gives : 𝒯.Gives 𝒱 F.limit.point σ) {Y : Presented F.K S} {M : Y.Meaning f₁}
    (means : 𝒱.Means (target Z) σ M) (unit : Y.unit = e / 2) (source : Y.source = ⊤) {𝒬 : Quadrics S f₁} (steady : 𝒬.Steady 𝒬.w) (dense : volume.MeasureDense 𝒜)
    (alg : IsSetAlgebra 𝒜) (law : ∀ V ∈ 𝒜, 𝒯.HasLaw g 𝒬 V) (mem : (·.U) '' 𝒟 ⊆ 𝒜) (p : 0 < ε) (page : (U, α, β) ∈ [(V, (1 : ℝ), 2 / (e : ℝ)), (Vᶜ, 2, 1 / e)]) :
    M.fibre.HasSides 𝒬 U (α / (1 + ε)) (β / (1 + ε)) ε := (s.sides page ε p).mono fun a x => x.mono fun p x => by
  obtain ⟨A, A', o, o', sA, s', q, m, rfl, r, r', low⟩ := x
  have : Disjoint (zone 1 ∪ zone 2) (zone 3 ∪ zone 4) := by simp (disch := decide) [disjoint_zone]
  have := disjoint_stage_sites_reserved
  obtain ⟨T, c, d, fills⟩ := gives.fills means steady dense alg law (mem ⟨q, m, rfl⟩) (A := A ⊔ A') (s := blocksOf p a 0 + blocksOf p 0 a) (ε := a ^ 2 * ε)
    (Γ := fun i => (Z i).Γ q ⊓ (Z i).Γ' q) (by sites) (by rw [S.prod_add, ← sA, ← s', sys_mul (Class.top _) o (Class.top _) (by sites), top_inf_eq]) (sq_nonneg a)
    (by convert h.above m low using 1 <;> rw [unit] <;> ring)
  have x i := (Z i).on_fst q; have y i := (Z i).on_snd q
  have := HasLim.of_on ((countable_zone 1).union (countable_zone 2)) x
  have := HasLim.of_on ((countable_zone 3).union (countable_zone 4)) y
  have x' := F.limit.on_lim (.of_forall x); have y' := F.limit.on_lim (.of_forall y)
  have c' : (zone 1 ∪ zone 2 ∪ T \ (zone 3 ∪ zone 4)).Countable := by simp [countable_zone, c.mono Set.sdiff_subset]
  simp only [Presented.Meaning.fibre_sites, Presented.Meaning.fibre_source, means.sites, source, Lax.map_top, top_inf_eq, div_div_eq_mul_div]
  refine ⟨_, zone 3 ∪ zone 4, A, A', _, _, c', by simp [countable_zone], by sites, by sites, by sites, On.inl (red.on x'), by sites, red.on y', sA, s',
    (red.rk_eq _).trans_le (F.limit.rk_lim_le ((h.rank q m).mono fun _ h => h.1.trans r)),
    (red.rk_eq _).trans_le (F.limit.rk_lim_le ((h.rank q m).mono fun _ h => h.2.trans r')), ?_⟩
  have e := F.limit.lim_inf_pow (by assumption) (.of_forall x) (.of_forall y)
  simp only [pow_unit] at e
  rw [← red.map_inf_of_indep (On.indep x' y' ‹_›), ← e]
  exact fills _ ((countable_auxSet.union c').union (by simp [countable_zone])) (by grind) fun i => by sites [x i, y i]

end Table

variable (Q) in
theorem atLegs_turned {Y : Coordinate W} [Q.HasMembers Y] (R : S.Realises Y) (P : Arithmetic.Path W) {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) :
    (R.atLegs P.isFar_one.generic).toSitedFieldEmbedding ((Symmetry.act S (.ofLegs (.exp P.ξ) 1)).const ((Symmetry.mirror S).const C)) = R.atLegs P.generic (S.const.incl C) := by
  have far := P.isFar_mul (.exp P.ξ) 1
  have c := S.const.incl_mem C
  simp only [PartialFieldEmb.toFEmb_apply, Symmetry.incl_const, Symmetry.act_emb, Symmetry.mirror_emb]
  rw [R.atLegs_act _ far.generic _ (.of_forall fun _ => by simp) (S.const_mirror c), R.atLegs_mirror _ far.generic' (.of_forall fun _ => rfl) c]
  refine R.ext_const _ _ (fun _ b => by simp only [R.atLegs_base _ b]) (fun g m k => ?_) c
  simp only [R.atLegs_value]
  refine eq_of_forall_dist_le fun ε e => le_of_tendsto (tendsto_dist_ultralimit ..) ?_
  obtain ⟨δ, o, h⟩ := Metric.uniformContinuous_iff.1 (Square.HasMembers.uniformContinuous (Q := Q) (Y := Y) ⟨g, k⟩ m).1 ε e
  filter_upwards [Metric.tendsto_nhds.1 P.tendsto_position_sub_frob δ o] with i l
  have := @h (posn (.exp P.ξ * (P.p i).leg).log) (posn (Leg.exp (P.σ i)).log) (by rwa [Leg.log_mul, map_add, dist_comm, ← dist_sub_eq_dist_add_left])
  simpa only [Rules.fn_position] using this.le

variable [Q.Smoothing] [Q.Taylor] [Q.Rationals] {Y : Coordinate W} [Q.HasMembers Y] {R : S.Realises Y} {t d : ℕ → ℝ}

theorem HasReference.hasSeries (h : HasReference Q R) (nets : HasNets S Y.toRules) (same : ∀ p, Θ.primes.div p = W.primes.div p)
    (depths : Arithmetic.Depths t d) : HasSeries Q R t d := fun V mV vol => by
  have l : Tendsto t atTop atTop := tendsto_exp_comp_atTop.1 (tendsto_atTop_mono' _ ((depths.moderate 1 one_pos).mono fun _ => by simp) depths.tendsto)
  obtain ⟨s, typ, nets⟩ := nets
  obtain ⟨F, ⟨E, _, _, _, j, 𝒢, ℬ, γ, gen, c, lt, con, h⟩, mem⟩ := (h.and_eventually typ).exists
  obtain ⟨𝒟, 𝒵, cD, cZ, modules, suffice⟩ := h V mV vol
  obtain ⟨𝒜, sub, cA, alg, dense⟩ := exists_algebra (cD.image (·.U)) (Set.forall_mem_image.2 fun q _ => q.measurable)
  obtain ⟨𝒩, net⟩ := Net.exists_serves @nets cA dense.measurable alg.univ_mem
  obtain ⟨a, val⟩ := net.exists_values ℬ mem
  obtain ⟨J, rat, on, slow⟩ := con.exists_series net typ same cD cZ (fun _ h => net.isGenericEquidistributed_legs ℬ mem gen lt fun q m => sub ⟨q, h m, rfl⟩)
    (fun s z a b => (modules s z a b).hasStages con) val l depths.tendsto depths.moderate
  obtain ⟨m, late, -, u, usual, slow⟩ := exists_stages_slow slow fun _ => eventually_true _
  refine ⟨𝒵, cZ.to_subtype, (J ·), fun X => rat X X.2, fun _ => on _, _, inter_mem typ (typical_hasUnit Q same), u, usual, fun ξ => ?_⟩
  replace suffice := suffice (.exp ξ)
  obtain ⟨base, kernel, err, dim, pads, degree⟩ := suffice.pads
  choose oN oA X mX gives using pads
  have off : Disjoint own (zone 1) := by simp (disch := decide) [disjoint_zone]
  refine ⟨⟨own, countable_auxSet, base, kernel, fun n => ⟨On.compl (oN n) off, On.compl (oA n) off⟩, err⟩, fun n => ⟨_, mX n⟩, ?_⟩
  rintro P B n A N e rel ⟨typ, _, unit⟩ rfl big usual eq
  obtain ⟨f, good, rfl⟩ := exists_chosen B
  obtain ⟨_, w, _, 𝒯, Z, g, generic, law, h⟩ := slow ⟨P.toFar, n, _, late.comp big⟩ rfl usual typ _ unit f good
  replace h := (h.twist (.act S (.ofLegs (.exp P.ξ) 1)) fun B => ⟨S.act (.ofLegs (.exp P.ξ) 1)⁻¹ B, by simp⟩).twist (.mirror S) fun B => ⟨_, S.mirror_mirror B⟩
  have lim (k) : HasLim fun i => J (X k) (n i) (P.p i).frob := .of_on (by simp [countable_zone]) fun _ => on ..
  obtain ⟨M₀, M, deeper, spans, _, σ, 𝒱, shallow, means⟩ := ((generic.twist _).twist _).exists_meanings (Z := Z) (f' := A.f) unit (depths.tendsto.comp big)
    A.isReduction A.dense (fun C => by rw [← A.comm, ← atLegs_turned Q R P]; rfl) A.spec_red e.comm
    (Y := presented ⟨own, countable_auxSet, base, kernel, fun n => ⟨On.compl (oN n) off, On.compl (oA n) off⟩, err⟩ P.ξ.1 rel) rfl rfl
    fun k => ⟨_, lim k, eq k, (h.small (mX k) (gives k)).1⟩
  refine ⟨fun z o t ε p => ?_, M₀, M.fibre, fun ε p => (suffice.generates ε p).mono fun z ⟨s, B, box, o, sys, q, m, low⟩ => ?_, deeper, fun ε p => ?_⟩
  · obtain ⟨k, κ, pad, small, few⟩ := degree z o t ε p
    refine ⟨k, κ, pad, small, le_trans ?_ ((h.small (mX k) (gives k)).2.trans few)⟩
    change exc (⊤ ⊓ N.f (base k)) (rel k) ≤ _
    rw [top_inf_eq, ← e.emb.excess_hom_eq, eq, ← SitedFieldEmbedding.comp_apply, e.comm, ← A.comm, ← atLegs_turned Q R P]
    exact A.red.excess_spec_le ..
  · have o : On reserved B := by sites
    have r : 0 < 1 - rk B := by
      have : 0 < (S.prod s).rank := by rw [S.rank_prod]; positivity
      simpa [← sys, excess_of_ge₂ le_top] using this
    exact ⟨s, (1 - rk B)⁻¹, box, reserved, B, ⊤, countable_reserved, disjoint_stage_sites_reserved, o, Class.top _, sys, by simp [r.ne'],
      spans (by convert h.above m low using 1 <;> dsimp only [Leg.coe_exp] <;> ring) (fun i => Weight.restrict_le _ (g i ⁻¹' q.U)) (sq_nonneg z) o⟩
  constructor <;> exact h.hasSides suffice shallow means rfl (by simp [Presented.map]) (𝒬 := (chosen P good).Q)
    (fun _ _ p _ => P.sample_steady (R := R) (f := f) p _) dense alg (fun U u α _ p _ => law U u α p _) sub p (by simp)

end RankTwoForms.Lift.Near
