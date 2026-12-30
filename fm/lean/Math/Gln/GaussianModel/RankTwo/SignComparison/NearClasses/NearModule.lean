import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Main

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Descent Filter Topology ValuedField MeasureTheory Lift.Near

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] (W : AllFields τ L) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

theorem exists_works {V 𝒟 𝒜} {𝒵 : Set (Pad S)} {ξ : LogLeg} (suffice : Suffice V 𝒟 𝒵 (.exp ξ)) (dense : volume.MeasureDense 𝒜)
    (alg : IsSetAlgebra 𝒜) (sub : (·.U) '' 𝒟 ⊆ 𝒜) : ∃ (shape : Shape S) (X : ℕ → Pad S),
    ∀ {F : Far W} {f} {P : F.I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] {𝒯 : Table F f w} {Z g d J f₁ c} (𝒬 : Quadrics S f₁), 𝒯.IsGeneric f₁ → F.HasUnit Q c →
      Tendsto d F.𝒰 atTop → 𝒯.Supplies Q Z g (turned S (.exp ξ)) 𝒟 𝒵 d J → 𝒬.Steady 𝒬.w → (∀ U ∈ 𝒜, 𝒯.HasLaw g 𝒬 U) →
        ∀ (N : Coeff S) (e : N.Hom (Shallow.coeff ⟨F.K, f₁, 𝒬, ξ.1⟩)) (rel : ℕ → _), (∀ k, HasLim (J (X k)) ∧ e.emb (rel k) = F.limit.lim (J (X k))) →
          Works (presented shape ξ.1 rel) e.spec V := by
  obtain ⟨base, kernel, err, dim, pads, degree⟩ := suffice.pads
  choose oN oA X mX gives using pads
  have off : Disjoint own (zone 1) := by simp (disch := decide) [disjoint_zone]
  let shape : Shape S := ⟨own, countable_auxSet, base, kernel, fun n => ⟨On.compl (oN n) off, On.compl (oA n) off⟩, err⟩
  refine ⟨shape, X, fun {F f P w _ 𝒯 Z g d J f₁ c} 𝒬 generic unit big h steady law N e rel eq => ?_⟩
  choose lim eq using eq
  obtain ⟨K, -⟩ := exists_valuedProd F.𝒰 (fields F) (θ := fun _ => 1) (.of_forall fun _ => one_pos)
  obtain ⟨σ, 𝒱, l, p, g, scales⟩ := generic.exists_shallow unit K
  have true (n) : 𝒱.stages.Takes (target Z).reduce (σ (e.emb (rel n))) (kernel n) (err n) := by
    obtain ⟨B, b, η, r, o, o', le, small⟩ := (h.small (mX n) (gives n)).1
    rw [eq, ValuedLimit.lim, ← g.lim]
    refine (𝒱.takes (target Z) (g.values r) o (fun _ _ => Point.on _ (o' _)) (fun _ => le_top) fun ε q => ?_).mono le_rfl (shape.off n).2 le
    rw [l, eventually_depths]
    filter_upwards [eventually_gt_atTop 0] with s s0
    filter_upwards [small ε q, (big.atTop_mul_pos unit.pos unit.tendsto).eventually_ge_atTop (s * 1), big.eventually_gt_atTop 0] with i small deep d0
    have q := mul_pos s0 one_pos; have p := q.trans_le deep
    simp only [← excMod_toPlace (W := W) (x := (F.p i, F.v i)) ((pos_iff_pos_of_mul_pos p).1 d0) d0] at small
    refine le_trans (Weight.mono _ (fun z => excMod_le_excMod q deep le_rfl ((toField F i).map_sup_of_indep (On.indep_compl ((Z i).on_ker z) (o' ⟨i, z⟩))).le) ?_ ?_) small <;>
      exact .of_mem fun _ => ⟨excMod_nonneg _ _ (le_of_lt ‹_›), (excMod_le_rk _ _ ‹_›).trans (rk_le_one _)⟩
  obtain ⟨M₀, t₀, spans⟩ := exists_meaning Z 𝒱 (σ := σ.comp e.emb) (Y := presented shape ξ.1 rel) (f₀ := N.f) (congrArg σ.comp e.comm) rfl rfl true
  obtain ⟨M, t, -⟩ := exists_meaning Z 𝒱 (Y := (presented shape ξ.1 rel).map e.spec.point) rfl rfl (by simp [Presented.map]) true
  have means : 𝒱.Means (target Z) σ M := ⟨Valued.isDeep K 𝒱 l p, scales, rfl, rfl, by simp [Presented.map, target, Valued.lim], (t ..).1⟩
  refine ⟨fun z o t ε p => ?_, M₀, M.fibre, fun ε p => (suffice.generates ε p).mono fun z ⟨s, B, box, o, sys, q, m, low⟩ => ?_,
    fun _ _ _ k => (t ..).2 ((t₀ ..).1 k), fun ε p => ?_⟩
  · obtain ⟨k, κ, pad, small, few⟩ := degree z o t ε p
    refine ⟨k, κ, pad, small, le_trans ?_ ((h.small (mX k) (gives k)).2.trans few)⟩
    change exc (⊤ ⊓ N.f (base k)) (rel k) ≤ _
    rw [top_inf_eq, ← e.emb.excess_hom_eq, eq, ← SitedFieldEmbedding.comp_apply, e.comm, ← generic.comm]
    exact F.limit.point.excess_spec_le ..
  · have o : On reserved B := by sites
    have r : 0 < 1 - rk B := by
      have : 0 < (S.prod s).rank := by rw [S.rank_prod]; positivity
      simpa [← sys, excess_of_ge₂ le_top] using this
    exact ⟨s, (1 - rk B)⁻¹, box, reserved, B, ⊤, countable_reserved, disjoint_stage_sites_reserved, o, Class.top _, sys, by simp [r.ne'],
      spans (g.holds (l ▸ eventually_depths.2 ((eventually_ge_atTop 1).mono (by simp))) (by convert h.above m low using 1 <;> dsimp only [Leg.coe_exp] <;> ring)
        (fun i => Weight.restrict_le _ _) (On.compl o disjoint_stage_sites_reserved) (by positivity)) (sq_nonneg z) o⟩
  constructor <;> exact h.hasSides suffice g means rfl (by simp [Presented.map]) steady dense alg law sub p (by simp)

end RankTwoForms.Same.Near
