import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.FramesAtTubePoints
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.MirrorBlocks
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.Main
import Gln.GaussianModel.RankTwo.Leaf.Columns.Main
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Main
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.Main

namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {Φ : Far W} {old : SitedFieldEmbedding L Φ.K} {j : SitedFieldEmbedding S.const.lin Φ.K} (generic : (Φ.sample R j).IsGeneric Φ.gauss) {𝓕 : Heights.Complete.Frames Φ.surface}

theorem Leaves.HasColumns.hasColumns_of_leaves (h : Leaf.Near.HasColumnBlocks (Φ.sample R j) Φ.w Φ.plane) {E : Lin} [Tensor E] {𝒜 : Leaf.Line τ E} {𝓛 : Leaf 𝒜} {Ψ}
    (𝒯 : Leaves Φ Y.toRules Ψ 𝓛) (n₁) {n₂ : ℝ} (p : 0 < n₂) : 𝒯.HasColumns n₁ n₂ :=
  ⟨fun t _ _ d e => (h.isColumn 𝒯 t n₁ p d e).mono fun _ ⟨C, c, d, r, e⟩ => ⟨C, c, d, by rwa [Multiset.card_map], .of_forall fun i => (e i).symm⟩,
    fun u d e => have ⟨C, s, c, d, r, i, l⟩ := h.exists_cell 𝒯 n₁ p u d e; ⟨C, s, c, ⟨d, r, .of_forall i⟩, l⟩⟩

theorem Visit.hasDim {𝓜 : Integers.Model S Y Φ} {F σ} (𝒱 : Visit 𝓜 F σ) {n₁ n₂ ξ X M κ r s Λ m e}
    (h : (𝒱.leaves.primes n₁ n₂).HasDim (𝒱.tubes.mirrored · ξ) X M κ r s Λ m e) :
    𝒱.tubes.HasDim ξ (M · true) (fun i => (𝒱.T i).V.tube (X i)) κ r s Λ m e := fun U u _ θ p => by
  filter_upwards [h U u θ p, 𝒱.prime] with i h prime
  rwa [Tubes.part, ← prime]

theorem HasPairs.hasTypes {f : Lattices.Form} (h : HasPairs S Y 𝓕 f)
    (fits : ∀ᶠ F in typicalFar W, ∀ f, F.IsGood R f → F.surface.Fits (F.sample R f))
    (eq : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), old X = Φ.limit.lim fun _ => X) : (Huge.of old generic 𝓕).HasTypes R f := by
  obtain ⟨⟨slow, grows, h⟩, C, lip⟩ := And.intro h f.lipschitz
  have C0 := (abs_nonneg _).trans (lip.abs_le (1 : Lattices.G))
  refine ⟨fun ξ l => 1 / (4 + C + |l / (2 * (ξ / 2).cosh)| * C), fun r => min (slow r) √r, fun _ _ => by positivity,
    tendsto_inf_atTop _ grows Real.tendsto_sqrt_atTop, ?_⟩
  filter_upwards [h, BoundedBasesWithSubsystem.Carried.hasType (ℋ := .of old generic 𝓕) (R := R) (C := 11 * 4) (by simp), self_mem_nhdsWithin] with c h type (c0 : 0 < c) 𝒦 𝒴 ⟨n, s⟩ mem
  obtain ⟨y, mem, 𝓜, ⟨𝒵⟩⟩ := h 𝒦 𝒴 ⟨n, s.mono fun _ h => h.trans (min_le_left ..)⟩ mem
  refine ⟨y, mem, 𝒵.frameSubsystems old generic 𝓕, ?_⟩
  filter_upwards [typical_visit 𝓜, typical_isRow R.unitDegree 𝓜.frame (𝓜.sites_frame ▸ 𝓜.sites_member 1 ▸ (𝓜.member 1).disjoint), fits]
  rintro _ visit row fits P B 𝒜 l rfl ta small le
  obtain ⟨_, good, -⟩ := exists_chosen B
  have position : Tendsto (fun i => (P.σ i).1.exp / (P.p i : ℕ)) P.𝒰 (𝓝 P.ξ.1.exp) := by simpa [Real.exp_sub, Real.exp_log (prime_pos _)] using P.position_fst.rexp
  have near : Tendsto (fun i => .real (𝒜.s i) * .exp (0, 𝒜.t) / Leg.exp (P.σ i)) P.𝒰 (𝓝 1) := by
    refine ((Leg.continuous_exp.tendsto' _ 1 (by simp [Prod.mk_zero_zero])).comp ((𝒜.tendsto_s.log one_ne_zero).prodMk_nhds (𝒜.tendsto_t.const_sub 𝒜.t))).congr' ?_
    filter_upwards [𝒜.tendsto_s.eventually_ne one_ne_zero] with i n
    rw [Function.comp, Real.log_div (div_ne_zero_iff.1 n).1 (by simp)]; ext : 2 <;> simp
  obtain ⟨𝒱⟩ := visit (fun i => .real (𝒜.s i) * .exp (0, 𝒜.t) / .exp P.ξ)
    (by simpa [div_right_comm _ (Leg.exp P.ξ)] using (near.mul (P.isFar_exp P.position).fst).div_const' (.exp P.ξ))
  rw [le_div_iff₀ (by positivity), mul_add, mul_add] at small
  have p : 0 ≤ c * C := by positivity
  have q : 0 ≤ c * (|l / (2 * (P.ξ.1 / 2).cosh)| * C) := by positivity
  obtain ⟨ν, ν0, M, comm, lies, typed⟩ := 𝒵.exists_isTyped 𝒱 𝒜.tendsto_k (by simpa [div_mul_div_cancel₀] using 𝒜.tendsto_r.mul position)
    (by simpa [Pi.div_def, div_div_div_cancel_right₀] using 𝒜.tendsto_s.div 𝒜.tendsto_r one_ne_zero) ta ⟨n, s.mono fun _ h => h.trans (min_le_right ..)⟩
    (fun ν ν0 => 𝒱.leaves.hasBlocks P.ξ (.hasColumns_of_leaves (good.hasColumnBlocks_of_fits (fits _ good)) _ _ ν0) (row _ _ _ _ (by positivity))) c0 (by linarith)
    fun x => by simp only [abs_mul, abs_of_pos c0]; grw [lip.abs_le]; constructor <;> linarith
  have ⟨_, _, _, _, _, isFar⟩ := typed.far
  obtain ⟨Λ, Λ0, degrees⟩ := typed.degrees (by positivity)
  rw [mul_assoc] at type
  exact type (𝒵.carried 𝒜 𝒱 eq c0 le comm lies isFar) typed.measurable ⟨1, typed.abs_le⟩
    ⟨Λ, Λ0, degrees.mono fun _ h => h.mono fun _ ⟨a, b, c, d⟩ => ⟨𝒱.hasDim a, 𝒱.hasDim b, 𝒱.hasDim c, 𝒱.hasDim d⟩⟩
    (typed.spread (by positivity))

end RankTwoForms.Congruence
