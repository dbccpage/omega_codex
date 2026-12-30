import Gln.GaussianModel.SteinbergForms.Model.Reduction.CountableTests
import Gln.GaussianModel.SteinbergForms.Model.Reduction.LargeScaleLimits
import Gln.GaussianModel.SteinbergForms.ConstantLabels.GroundFields
import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.ShimuraReciprocity

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology Theta CM Reduction
open SteinbergRankThree (Origin AdicAction RankTest KeepsRanks)

variable {O : Origin} (T : O.Stretch) (𝒱 : Ultrafilter ℕ)

abbrev generalGround [SteinbergRankThree.Datum] : Filter (GroundField T 𝒱) := general fun 𝔊 : GroundField T 𝒱 => 𝔊.point

variable {T 𝒱} in
theorem eventually_generalGround [SteinbergRankThree.Datum] {P : GroundField T 𝒱 → Prop} :
    (∀ᶠ 𝔊 in generalGround T 𝒱, P 𝔊) ↔ ∃ s : Set (RankTest T.L), s.Countable ∧ ∀ 𝔊 : GroundField T 𝒱, KeepsRanks (fun X => 𝔊.point X) s → P 𝔊 := .rfl

variable [Datum] {s : Set Abelian.Col} {g : (Full D)ˣ} {B : GL (Fin n) Motives.Qbar} {k : Lin}

theorem CM.stretched (s g B γ t) : HasLimitCounts T (fun n => family O.W s g B γ (t + Real.log (T.e n))) (family T.W s g B γ t) := by
  convert (stretched_family T ((polarised s g B).scale t) γ).comap (torsion g) using 2 with n
  swap; rfl
  rw [CM.family]; congr 2
  ext : 1 <;> simp [-polarised_pol, -polarised_weight, funext_iff, Real.exp_add, smul_smul, div_div, mul_comm]

abbrev CM.adicAt [SteinbergRankThree.Datum] {σ : Scale} (K : Lin) [Tensor K] [Complete K] [AdicAction σ K] (num : Motives.Qbar →+* SteinbergRankThree.Half.Cl) (s : Set Abelian.Col)
    (g : (Full D)ˣ) (B : GL (Fin n) Motives.Qbar) (t : ℝ) : Family K D :=
  (((polarised s g B).scale t).adic K num).comap (torsion g)

variable [Sheaves O.L] [Places O.L] [Legs.Claims O.W] (C : TrueCover O)

theorem TrueCover.leg_val [C.Large] (p : NeutralPattern O) (h : s = ∅ ∨ s = {column} ∧ B = 1) (f : g ∈ fits s) (γ t) :
    T.leg C.N (p.val (family O.W s g B γ t)) = (p.map ((SteinbergRankThree.Line.Stretch.const T.Λ).comp (constants O.L).incl)).value (family T.W s g B γ t) :=
  let ⟨_, _, r⟩ := exists_regular_point O.W h f
  let ⟨m, a⟩ := C.act_val p h f γ t
  (stretched T s g B γ t).to_value (p := p.map (constants O.L).incl) (fun _ => r ..) (by simpa only [a, C.gal_real, inv_one, one_mul, C.Z.pos_real] using T.stretches C.N m)

variable [C.Usual] (U : Test k CM.Label D) {Y : Fin U.m → O.L.Sub Unit} (y : ∀ a, C.N.field (Y a))

include y in
theorem TrueCover.count_leg (h : s = ∅ ∨ s = {column} ∧ B = 1) (f : ∀ b, g * (U.label b).1 ∈ fits s) :
    ((U.config fun l => family T.W s (g * l.1) B 1 l.2).count fun a => T.leg C.N (Y a)) = (U.config fun l => family O.W s (g * l.1) B 1 l.2).count Y := by
  have lim a := PartialFieldEmb.hasLim (fun n => C.N.act (C.Z.real (Real.log (T.e n)))) (y a)
  refine tendsto_nhds_unique (HasLimitCounts.tendsto_count (fun l : CM.Label => stretched T s (g * l.1) B 1 l.2) U
    (Y := fun n a => C.N.act (C.Z.real (Real.log (T.e n))) (Y a)) fun a => T.stretches C.N (y a)) (tendsto_const_nhds.congr fun n => ?_)
  have := (Legs.isPoint_testConfiguration (C := C) { U with mark _ := ⊥ } h f).count_act y 1 0 (C.Z.real (Real.log (T.e n)))
  simp only [Legs.testConfiguration, C.gal_real, inv_one, one_mul, C.Z.pos_real, zero_add, add_zero] at this
  exact this.symm

variable [SteinbergRankThree.Datum]

variable {T 𝒱} in
include y in
theorem GroundField.count_le (𝔊 : GroundField T 𝒱) (h : s = ∅ ∨ s = {column} ∧ B = 1) (f : ∀ b, g * (U.label b).1 ∈ fits s) :
    (U.config fun l => family O.W s (g * l.1) B 1 l.2).count Y ≤ (U.config fun l => adicAt 𝔊.K 𝔊.deep.num s (g * l.1) B l.2).count fun a => 𝔊.leg C.N (Y a) :=
  (C.count_leg T U y h f).ge.trans (count_le_adic (1 : GalQ) 𝔊.deep U _ (fun l => torsion (g * l.1)) fun l => (polarised s (g * l.1) B).scale l.2)

theorem TrueCover.eventually_count_adic (s) {S : Set (O.L.Sub Unit)} (sep : TopologicalSpace.IsSeparable S) (m : ∀ X ∈ S, C.N.field X) :
    ∀ᶠ 𝔊 in generalGround T 𝒱, ∀ (U : Test k CM.Label D) (Y : Fin U.m → O.L.Sub Unit), (∀ a, Y a ∈ S) → ∀ g B, s = ∅ ∨ s = {column} ∧ B = 1 → (∀ b, g * (U.label b).1 ∈ fits s) →
      ((U.config fun l => adicAt 𝔊.K 𝔊.deep.num s (g * l.1) B l.2).count fun a => 𝔊.leg C.N (Y a)) = (U.config fun l => family O.W s (g * l.1) B 1 l.2).count Y :=
  have := sep.separableSpace
  (eventually_counts (Abelian.point s) (1 : GalQ) (fun 𝔊 : GroundField T 𝒱 => 𝔊.deep) ((T.leg C.N).continuous (fun X : S => m _ X.2) continuous_subtype_val)).mono
    fun _ e U Y y g B h f => (e U (fun a => ⟨_, y a⟩) (fun l => torsion (g * l.1)) fun l => (polarised s (g * l.1) B).scale l.2).trans (C.count_leg T U (fun a => m _ (y a)) h f)

omit [C.Usual] in
theorem TrueCover.eventually_val_adic [C.Large] (p : NeutralPattern O) (s) (γ : GalQ) : ∀ᶠ 𝔊 in generalGround T 𝒱, ∀ g ∈ fits s, ∀ B t, s = ∅ ∨ s = {column} ∧ B = 1 →
    𝔊.leg C.N (p.val (family O.W s g B γ t)) = (p.map 𝔊.const.toSitedFieldEmbedding).value (adicAt 𝔊.K (𝔊.deep.num.comp γ) s g B t) := by
  obtain ⟨c, r⟩ := CM.exists_round
  filter_upwards [eventually_values (Abelian.point s) γ (fun 𝔊 : GroundField T 𝒱 => 𝔊.deep) c p
    (j := (SteinbergRankThree.Line.Stretch.const T.Λ).comp (constants O.L).incl) (j' := (·.const.toSitedFieldEmbedding)) fun _ _ => rfl] with 𝔊 e g f B t h
  rw [𝔊.leg_apply, C.leg_val T p h f]
  exact e _ _ (r (h.imp_right And.right) f t)

end SteinbergForms
