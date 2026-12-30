import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.DualNet
import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.PlaceSequences
import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.Filtration
import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.NearModule
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.GluedTranslates
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.PrimeSequence
import Gln.GaussianModel.RankTwo.Descent.Main
import Gln.GaussianModel.RankTwo.Points.Main

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Filter Lift.Near MeasureTheory Real

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (Q : Square Θ) [Tensor Ω] [Complete Ω]
  {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) (φ : Lattices.Lat → ℝ)

structure View (𝓔 : End L S) (ξ : LogLeg) where
  twist : SitedFieldEmbedding S.const.lin S.const.lin
  Q {F : Far W} {f} : F.IsGood R f → Quadrics S (f.comp twist)
  μ : Member → Member
  steady {F : Far W} {f} (good : F.IsGood R f) : (Q good).Steady (Q good).w
  mean {F : Far W} {f} (good : F.IsGood R f) (U) (Φ : _ → ℝ) :
    ((Q good).above U fun z => Φ ((Q good).value z)) = F.w.restrict (F.plane ⁻¹' U) fun z => Φ fun m => F.value Y.toRules z (μ m)
  const {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : S.const.incl (twist X) = 𝓔.emb (turned S (.exp ξ) (S.const.incl X))
  member (m) : μ m = 𝓔.member (m.mirror * Member.ofLegs (.exp ξ) 1)

variable {R} in
abbrev View.shallow {𝓔 ξ} (v : View R 𝓔 ξ) {F : Far W} {f} (good : F.IsGood R f) : Shallow S := ⟨F.K, _, v.Q good, ξ.1⟩

variable (L S) in
structure Series where
  α : Type
  J : α → ℕ → Posn → L.Sub Unit
  η : LogLeg → ∀ N : Coeff S, (α → N.k.Sub Unit) → N.surf.Prim

def Series.Gives (𝒥 : Series L S) (𝓔 : End L S) (F : Far W) (c : F.I → ℕ) : Prop := (∃ f, F.IsGood R f) ∧
  ∀ {ξ} (v : View R 𝓔 ξ) {f} (good : F.IsGood R f) (N : Coeff S) (e : N.Hom (v.shallow good).coeff) (y : _ → _),
    (∀ a, e.emb (y a) = F.limit.lim fun i => 𝓔.op (𝒥.J a (c i)) (F.p i).frob) → Descent.IsNear (v.shallow good).coeff.id.spec φ (e.prim (𝒥.η ξ N y))

variable [HasCopies L] {Q R φ} [Q.HasMembers Y]

theorem exists_gives (same : ∀ p, Θ.primes.div p = W.primes.div p) (faithful : Y.Faithful) (diagonals : HasDiagonals S) (type : IsType φ)
    {j : SitedFieldEmbedding S.const.lin (Heights.IteratedFunctionField Θ)} (refs : ∃ᶠ F in typicalFar W, ∃ (𝒢 : Heights.Ground Q R j) (ℬ : 𝒢.AtPrime F) (r : ℬ.Ready), HasDemands (r.legs one_pos)) :
    ∃ 𝒥 : Series L S, (∀ a n, Q.IsFn₂ (𝒥.J a n)) ∧ ∀ 𝓔, (𝓔 = .id L S ∨ ∃ a : Leg, (a : ℝ) ≤ 1 ∧ 𝓔 = .turn Θ S a) → ∀ᶠ F in typicalFar W, Thrice F (𝒥.Gives R φ 𝓔) := by
  have m (i) : MeasurableSet (level φ i) := (measurableSet_lt measurable_const type.measurable).iff (.const _)
  choose V mV proper close using fun a : _ × ℕ => exists_proper (m a.1) (Nat.one_div_pos_of_nat (n := a.2))
  obtain ⟨s, typ, nets⟩ := Points.Main.hasNets R Q same
  obtain ⟨F, ⟨𝒢, ℬ, r, h⟩, mem⟩ := (refs.and_eventually typ).exists
  have con := concrete one_pos ℬ r.typical.generic_gauss
  choose 𝒟 𝒵 cD cZ modules suffice using fun a => h _ (mV a) (proper a)
  obtain ⟨𝒜, sub, cA, alg, dense⟩ := exists_algebra ((Set.countable_iUnion cD).image (·.U)) (Set.forall_mem_image.2 fun q _ => q.measurable)
  replace sub a := (Set.image_mono (Set.subset_iUnion 𝒟 a)).trans sub
  obtain ⟨𝒩, net⟩ := Net.exists_serves @nets cA dense.measurable alg.univ_mem
  choose J fn out using fun a => exists_series con net same (cD a) (cZ a) (fun _ h => net.isGenericEquidistributed_legs ℬ mem _ _ fun q m => sub a ⟨q, h m, rfl⟩)
    fun s z x y => (modules a s z x y).hasStages con
  choose shape X works using fun (ξ : LogLeg) a => exists_works W Q (suffice a (.exp ξ)) dense alg (sub a)
  choose η near using fun ξ (N : Coeff S) (y : _ × Pad S → N.k.Sub Unit) =>
    exists_isNear (classes diagonals) type (fun a => presented (shape ξ a) ξ.1 fun k => y (a, X ξ a k)) m mV close ξ.1
  refine ⟨⟨_, fun a => J a.1 a.2, η⟩, fun _ => fn _ _, fun 𝓔 k => ?_⟩
  obtain ⟨⟨μ, ρ, acts⟩, s, typ, net⟩ : (∃ μ ρ, 𝓔.Acts 𝒢 (r.legs one_pos) μ ρ) ∧ ∃ s ∈ typicalFar W, (𝓔.net 𝒩).Serves S Y s 𝒜 := by
    obtain rfl | ⟨a, l, rfl⟩ := k
    · exact ⟨⟨_, _, End.acts_id ..⟩, s, typ, net⟩
    exact ⟨(End.acts_turn con l).imp fun _ h => ⟨_, h⟩, exists_serves_dual net typ (Points.Main.symmetries R Q same) (Points.Main.embeds R Q same) dense.measurable⟩
  obtain ⟨_, ⟨_, ℬ', -⟩, mem'⟩ := (refs.and_eventually typ).exists
  refine typical_thrice same (Eventually.and typ ((typical_hasUnit Q same).and (Points.Main.hasQuadrics R Q same faithful))) <|
    (eventually_countable_forall.2 fun a => out a acts typ net ⟨net.filter.le, net.generic ℬ' mem', by simp⟩).mono
      fun r h ⟨typ, ⟨_, unit⟩, ex⟩ => ⟨ex, fun {ξ} v f good N e y eq => .map e (near ξ N y (v.shallow good) _ rfl fun a => ?_)⟩
  obtain ⟨𝒯, Z, d, big, generic, law, h⟩ := h a typ _ unit f good
  replace h := (h.twist (.act S (.ofLegs (.exp ξ) 1)) fun B => ⟨S.act (.ofLegs (.exp ξ) 1)⁻¹ B, by simp⟩).twist (.mirror S) fun B => ⟨_, S.mirror_mirror B⟩
  have twist : v.twist = (𝓔.const.comp (Symmetry.act S (.ofLegs (.exp ξ) 1)).const).comp (Symmetry.mirror S).const :=
    SitedFieldEmbedding.ext fun _ _ _ => S.const.incl.eq_iff.1 (by simp [v.const])
  refine works ξ a (v.Q good) (by rw [twist]; exact ((generic.twist _).twist _).twist _) unit big h (v.steady _) (fun U u α _ p m θ o => ?_) N e _
    fun k => ⟨hasLim_of_isFn (fun n => (acts.stands ⟨fn a (X ξ a k) n, rfl⟩).1) .., eq _⟩
  have mean := v.mean good U
  simp only [v.member] at mean
  replace law := law U u α p (fun a => 𝓔.member ((m a).mirror * Member.ofLegs (.exp ξ) 1)) θ o
  simp only [𝓔.plane_point] at law
  exact ⟨(mean fun _ => 1).trans law.mass, fun X => (mean fun x => rk (ValuedField.redMod θ (blockOf x p m) ⊓ X)).trans (law.eq X)⟩

end RankTwoForms.Same.Near
