import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.FrobeniusOfPlace
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.DecompositionGroup
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Main

noncomputable section
namespace LanglandsGroupTheory.Motivic
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields Filter Topology GaussianFoundations.Places GaussianFoundations.Integers NumberField MeasureTheory MulAction
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (covers mem_primesAbove eventually_primesAbove)
open Maass.Legs.Square (selecting)
open SteinbergRankThree (primeUnder mem_primeUnder)
open NumberField.RingOfIntegers (mapRingHom)

variable {τ : Maass.Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : Maass.AllFields τ L} (G : RayClassTheory.Ground W) {F : Type} [Field F] [NumberField F]
  {Z : Flow}

theorem pow_pnorm_sub (𝔭 : Place F) (a) : a ^ pnorm 𝔭 - a ∈ 𝔭.asIdeal := by
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  rw [← Ideal.Quotient.eq, map_pow, show pnorm 𝔭 = Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) from Nat.card_eq_fintype_card (α := 𝓞 F ⧸ 𝔭.asIdeal)]
  exact FiniteField.pow_card _

theorem ae_under {n} (f : F →+* layer n) :
    ∀ᵐ v, ∀ 𝔓, 0 < order (W.splitting.part n 𝔓) v → order (RayClassTheory.primeDiv W ((algebraMap _ Qbar).comp f) (primeUnder f 𝔓)) v ≠ 0 :=
  have := Maass.Legs.countable_place (F := layer n)
  ae_all_iff.2 fun 𝔓 => by
    let i := (algebraMap _ Qbar).comp f
    have le : W.splitting.part n 𝔓 ≤ W.part i (some (primeUnder f 𝔓)) := (Finset.single_le_sum (fun v _ => W.part_nonneg _ v)
      ((Maass.Adic.mem_placesAbove₂ _ (v := some 𝔓)).2 rfl)).trans_eq (W.sum_part (algebraMap (layer n) Qbar) f _)
    filter_upwards [order_inf (W.splitting.part_nonneg n 𝔓) (W.part_nonneg i (some (primeUnder f 𝔓))),
      ae_all_iff.2 fun c : ℕ => order_smul ((W.wide i).div_nonneg (some (primeUnder f 𝔓))) c.cast_nonneg] with v l e pos
    rw [inf_of_le_left le, Maass.AllFields.part, e] at l
    exact right_ne_zero_of_mul (pos.trans_le (l.trans_le (min_le_right ..))).ne'

def FixesFields (M : Cover G.Θ (.prod GalQ)) : Prop := ∀ ⦃F : Type⦄ [Field F] [NumberField F] (i : F →+* Qbar) (a), ∀ᶠ x in likely G.Θ.primes,
  ∀ 𝔭, x ∈ selecting G.Θ.primes (RayClassTheory.primeDiv W i) 𝔭 → ∀ u ∈ M.act.periods x.2, (Flow.prod GalQ).pos u = Real.log x.1 →
    Flow.snd GalQ u ∈ stabilizer GalQ (mapRingHom i a)

variable [HasCopies L]

theorem exists_fixesFields : ∃ M, TrueFrobenius M ∧ FixesFields G M := by
  obtain ⟨M, h⟩ := exists_cover G.Θ W.splitting (fun p => (G.same p).symm) G.fieldCode
  refine ⟨M, fun U n => (h 0 U n).mono fun _ => .imp fun _ => And.right, fun F _ _ i a => ?_⟩
  obtain ⟨n, f, rfl⟩ := (Fields.NumberFieldEmbedding.eventually_factors i).exists
  let y := mapRingHom f a
  have large : ∀ᶠ 𝔓 : Place (layer n) in cofinite, ∀ g : Gal(layer n/ℚ), g • y - y ≠ 0 → g • y - y ∉ 𝔓.asIdeal :=
    eventually_all.2 fun _ => eventually_imp_distrib_left.2 SteinbergRankThree.Weil.eventually_notMem
  filter_upwards [h n _ ((isOpen_stabilizer (algebraMap _ _ y)).mem_nhds (one_mem _)), tendsto_fst_likely.eventually (eventually_primesAbove.2 large),
    likely_of_ae (Q := fun x => ∀ 𝔓, 0 < order (W.splitting.part n 𝔓) x.2 → order (RayClassTheory.primeDiv W _ (primeUnder f 𝔓)) x.2 ≠ 0)
      (.of_forall fun p => (placesOver_ac _ p).ae_le (ae_under f))] with x ⟨σ, ⟨𝔓, frob, o⟩, _, near⟩ large under 𝔭 ⟨norm, s⟩ u per pos
  obtain rfl := by_contra fun ne => under 𝔓 o (s.other _ ne)
  refine (mul_mem_cancel_left (inv_mem ?_)).1 (near u per pos)
  change σ • algebraMap _ (𝓞 Qbar) y = algebraMap _ _ y
  rw [← GalQ.res_smul, sub_eq_zero.1 <| not_imp_not.1 (large 𝔓 (mem_primesAbove.2 frob.mem) (GalQ.res _ σ)) ?_]
  have := (mem_primeUnder f).1 (pow_pnorm_sub (primeUnder f 𝔓) a)
  rw [map_sub, map_pow, norm] at this
  exact sub_add_sub_cancel _ (y ^ x.1.1) y ▸ add_mem (frob.sub_mem y) this

variable {G} in
theorem FixesFields.eventually {M} (h : FixesFields G M) : ∀ᶠ N in covers G.Θ, ∀ ⦃q⦄, GaloisCurveConstruction.Restricts N.2 M q →
    ∀ ⦃F : Type⦄ [Field F] [NumberField F] ⦃i : F →+* Qbar⦄ ⦃A : SteinbergRankThree.Artin N.1 F⦄, A.IsTrue N.2 (RayClassTheory.primeDiv W i) →
      ∀ z ∈ A.group, (Flow.snd GalQ (q z) : Qbar →+* Qbar).comp i = i := by
  filter_upwards [eventually_countable_forall.2 fun n => SteinbergRankThree.Weil.eventually_hasCodes (algebraMap (layer n) Qbar) G] with N codes q r F _ _ i A t z mem
  have H : SteinbergRankThree.Weil.HasCodes (RayClassTheory.primeDiv W i) N.2 := let ⟨n, f, e⟩ := (Fields.NumberFieldEmbedding.eventually_factors i).exists; e ▸ (codes n).comp f
  obtain ⟨Y, s, B, C, m, -⟩ := H.exists_lie one_ne_zero
  obtain ⟨c, rel⟩ := A.mem_group.1 mem
  let γ := (Flow.snd GalQ).comp q.hom
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 F)) (RingHom.ext fun a => ?_)
  refine congrArg Subtype.val <| SteinbergRankThree.Weil.group_le C (G.factors i) G.hasNumberFields m (T := (stabilizer GalQ (mapRingHom i a)).comap γ.1)
    ((isOpen_stabilizer _).preimage γ.2) ?_ (x := z) ⟨s.map c, by rw [s.pos_map, A.pos_eq rel], s.surjective.forall.2 fun d => ?_⟩
  · filter_upwards [most_le_likely (h i a)] with x h 𝔭 s u per pos using h 𝔭 s _ (r.period per) ((q.pos_hom u).trans pos)
  · rw [t.theta C.code (fun _ => m _) rel, map_mul]

end LanglandsGroupTheory.Motivic
