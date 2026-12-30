import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers
import Gln.GaussianModel.Foundations.Integers.FaithfulCodes
import Gln.GaussianModel.Foundations.Integers.Curves
import Gln.GaussianModel.Foundations.Integers.Frobenius
import Gln.GaussianModel.Foundations.Integers.BoxFunction.Defs
import Gln.GaussianModel.Foundations.CurveSquare.ThinBoxes.Main

noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology Galois Set

namespace Realisation
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

theorem base_lipschitz : R.base.Lipschitz := R.base.frequently fun D G l cD cG => by
  obtain ⟨b, lip, rich⟩ := R.rich
  obtain ⟨p, s, h⟩ := rich.exists_generic (fun _ _ _ m => R.curve.C.neutral (l m)) cD cG
  exact ⟨_, h, (p.frequently_pure R.base.continuous s).exists, Probe.lipschitzAt (c := R.base) p (rich.rk_eq 1) lip s⟩

theorem fieldOf_eq {A : L.Sub Unit} (a : N.field A) (e : ∀ z, R.curve.A z = R.ext (N.act z A)) : fieldOf (N.act · A) = N.field := by
  have k := constants_le_fieldOf (N.act · A)
  have self := fieldOf_self (N.act · A)
  refine le_antisymm (fieldOf_le.2 ⟨N.act.constants_le, fun _ => N.act.mem _ a⟩) ?_
  generalize fieldOf (N.act · A) = F at *
  refine fun ι _ X m => R.ext.mem_of_above (F := F.toClass) R.keeps R.swaps (R.curve.alg_le (R.ext.closed_above F.closed)
    (fun _ _ _ h => R.ext.neutral_le_above k (R.curve.C.neutral h)) (fun g z => ?_) (R.alg m))
  rw [e, ← R.ext.map_perm]; exact R.ext.above_self (F.perm_mem g (self z))

theorem base_box [RegularDivisors L'] [MovingDivisors R.base] [Graphs R.base] [GraphBoxes R.base] :
    ∃ C : ℝ, ∀ a b, 0 ≤ a → 0 ≤ b → a < 1 → C * b < (1 - a) ^ 2 → GraphBoxes.ℓ R.base 1 a b = 0 :=
  (Rules.box_eq_zero_lipschitz _ R.base_lipschitz).imp fun _ h a b p _ l k => h.2 a b p l k.le

variable [Theory] [PrimeNumbers] [ThetaIsCurve] [CurveTheory] [SameBoxes]

theorem arithmetic (lie : Z.Lie) [RegularDivisors L'] [MovingDivisors R.curve] [PurePlaces R.curve] [Graphs R.curve] [GraphBoxes R.curve] :
    R.curve.Arithmetic := by
  obtain ⟨_, _, _, -, -, -, _⟩ := CurveTheory.out R.base
  exact ⟨R.base_box.imp fun C h a b p q l k => (SameBoxes.out R zero_le_one p q).trans (h a b p q l k), R.eventually_hasLength lie⟩

end Realisation

variable [Theory] [PrimeNumbers] [LowTwists]

instance [ThetaIsCurve] [CurveTheory] [SameBoxes] [CoversAreCurves] : HasFrobenius where
  out N lie := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, _, _, -, _, _, _⟩ := CurveTheory.out R.curve
    obtain ⟨p₀, Fr, pos, -, h⟩ := R.exists_frobenius lie (R.arithmetic lie).zeros
    exact ⟨p₀, Fr, pos, h⟩

variable {L : Lin} [World L] [HasCopies L] (Θ : Theta L)

theorem theorem4 [Rigidity] : Statement.FieldOfIntegersLaws Θ where
  embeddings τ cl const le := exists_translation cl τ const fun t => le ⟨_, Θ.mem t, rfl⟩
  automorphisms {Ω G _ _ _ _ _} E cl := by
    let K := Θ.cover
    obtain ⟨β, ext, h⟩ := (facts E Θ.constants_le).flow (fun t => K.act (Flow.line.real t)) fun ι _ X m =>
      ⟨fun _ => K.act.mem _ m, K.act.one_apply m, fun s t => K.act.mul_apply (Flow.line.real s) (Flow.line.real t) m, K.act.continuous m⟩
    have theta s t : β s (Θ.A t) = Θ.A (t + s) := (ext s (Θ.mem t)).trans (K.act_theta _ t)
    have const {ι : Type} [Finite ι] s {X : L.Sub ι} (n : Neutral X) : β s X = X := (ext s (Θ.constants_le n)).trans (K.act.const _ n)
    refine ⟨β, theta, fun ι _ X m => ⟨(h m).2.1, (h m).2.2.2.1, fun s => ⟨(h m).1 s, const s, (h m).2.2.1 s, (h m).2.2.2.2 s⟩⟩, fun τ fix le => ?_⟩
    obtain ⟨s, e⟩ := exists_translation cl (τ.restrict E.le) fix fun t => le ⟨_, E.le (Θ.mem t), rfl⟩
    obtain ⟨g, k⟩ := E.conjugate (β s) τ fun _ _ _ => fieldOf_ext _ _ E.le E.le (fun n => (fix _ _ n).trans (const s n).symm) fun t => (e t).trans (theta s t).symm
    refine ⟨(s, g), fun _ _ _ => k, fun ⟨s', g'⟩ k' => ?_⟩
    obtain rfl : s = s' := K.injective_theta (by simpa [(E.fixed_iff.1 (Θ.mem 0)).2, theta] using (e 0).symm.trans (k' _ _ (E.le (Θ.mem 0))))
    refine congrArg _ (mul_inv_eq_one.1 (E.faithful _ fun ι _ X m => ?_))
    rw [E.mul_apply _ _ m, ((β s).eq_iff (E.mem g' m) (E.mem g m)).1 ((k' ι X m).symm.trans (k m)), ← E.mul_apply _ _ m, mul_inv_cancel, E.one_apply m]

variable [Sheaves L] [Places L] [CodeSymmetries]

omit [Sheaves L] [Places L] [CodeSymmetries] [LowTwists] in
theorem exists_lie_cover {F : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field F G) (lie : NoSmallSubgroups G) : ∃ (Z : Flow) (N : Cover Θ Z) (e : G ≃ₜ* Z.ker),
      Z.Lie ∧ N.field = F ∧ ∀ (ι : Type) [Finite ι] (g) (X : L.Sub ι), F X → N.act (e g) X = E g X := by
    have ⟨V, n, small⟩ := lie
    obtain ⟨H, _, _, _, _, _, π, -, c, -, k⟩ := Theory.exists_lie G n
    have := (c.isClosedEmbedding (π.ker_eq_bot_iff.1 (small _ k))).metrizableSpace
    obtain ⟨N, e, act⟩ := exists_cover Θ.cover.toAbove E
    let f : G ≃ₜ* (Flow.prod G).ker := ⟨⟨⟨fun g => ⟨Flow.inr G g, rfl⟩, fun g => Flow.snd G g, fun _ => rfl, fun g => Subtype.ext (Flow.prod_ext (Eq.symm g.2) rfl)⟩,
      fun _ _ => Subtype.ext (map_mul ..)⟩, (map_continuous _).subtype_mk _, (map_continuous (Flow.snd G)).comp continuous_subtype_val⟩
    exact ⟨_, N, f, lie_iff.2 (noSmallSubgroups_of_injective (f.symm : _ →ₜ* G) f.symm.injective lie), e, fun _ _ g _ => act g⟩

theorem theorem2 [ThetaIsCurve] [CurveTheory] [SameBoxes] [CoversAreCurves] : Statement.FieldOfIntegersStructure Θ where
  embeds := LowTwists.closure Θ Θ.cover.toAbove
  acts := exists_lie_cover Θ
  cover := by
    obtain ⟨L', _, _, _, φ, all⟩ := CoversAreCurves.fixed Θ
    obtain ⟨R, e⟩ := all Θ.cover
    refine ⟨L', _, ‹_›, ‹_›, φ, φ.weak.primes Θ.primes, e ▸ R.keeps.slopes, R.swaps, fun _ => rfl, fun N lie => ?_⟩
    clear e R
    obtain ⟨R, rfl⟩ := all N
    obtain ⟨_, _, _, -, _, _, _⟩ := CurveTheory.out R.curve
    obtain ⟨A, a, e⟩ := R.code
    have zeros := (R.arithmetic lie).zeros
    obtain ⟨p₀, Fr, pos, unique, conj, euler⟩ := R.exists_frobenius lie zeros
    obtain ⟨θ, given, code⟩ := N.exists_classes a fun u u' h => R.curve.injective (by simp only [e, h])
    have fin : FiniteHeight (N.act · A) := R.curve.ht_le.imp fun C h z =>
      have b := R.ext.bdl_iff.1 (e z ▸ R.curve.bdl z); ⟨b, by rw [← R.ext.ht_eq b, ← e]; exact h z⟩
    refine ⟨(N.act · A), θ, p₀, Fr, R.fieldOf_eq a e, fun u z => N.act.apply_apply z u a, code a fin,
      most_iff.2 (by simp [given]), fin, ⟨R.curve, e, fun _ _ _ => R.const, pos, unique,
        (likely_iff.1 (R.likely_periodic lie zeros) :)⟩, (likely_iff.1 conj :), euler.hasLFunctions₂⟩

theorem theorem3 [ThetaPeriods] [HasFrobenius] [Rigidity] [Interpolation] [RationalDivisors] [FinitenessCriterion] : Statement.FieldOfIntegersProperties Θ where
  between h ne cl := let ⟨_, _, M, e, le, _⟩ := h.exists_above ne cl; ⟨M.le.trans e.le, le⟩
  galois h := h.isGaloisExt
  symmetries h ne full faithful := by
    obtain ⟨Z', i, N, inj, pos, sym, e, act, near⟩ := h.exists_cover ne full faithful
    exact ⟨Z', i, N, inj, pos, sym, e, act, fun ε p => most_iff.2 ((N.exists_period.filter_mono most_le_likely).and (near ε p))⟩
  unique full a na fa b nb fb := (b.le_of_faithful nb full fb a).antisymm (a.le_of_faithful na full fa b)

end GaussianFoundations.Integers
