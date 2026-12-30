import Gln.Results.Clauses.AutomorphicForms.Transfer.FrobeniusReciprocity
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open BaseChangeAndInduction (pE ipI cjI twistOrbitSum ov)

def IsExponent {k : Fld} [NumberField k] (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (a : ℕ) : Prop :=
  ∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), V.par = finiteParameter (ptV k v) A ∧ IsArtinExponent V a

def Formal : Prop := ForAll fun k K _ _ h => ∀ (A X : Isob k) (B Y : Isob K),
  (IsBaseChange h A B → IsBaseChange h (dualI A) (dualI B) ∧
    (IsBaseChange h X Y → IsBaseChange h (A + X) (B + Y) ∧ ∀ Z Z', AutomorphicTensorProduct.IsWeakTensorProduct₂ A X Z → (IsBaseChange h Z Z' ↔ AutomorphicTensorProduct.IsWeakTensorProduct₂ B Y Z')) ∧
    ∀ (L : Fld) [NumberField L] (i : K ≤ L) Z, IsBaseChange i B Z ↔ IsBaseChange (h.trans i) A Z) ∧
  (IsInduction h B A → IsInduction h (dualI B) (dualI A) ∧ (IsInduction h Y X → IsInduction h (B + Y) (A + X)) ∧
    (∀ (F : Fld) [NumberField F] (i : F ≤ k) Z, IsInduction i A Z ↔ IsInduction (i.trans h) B Z) ∧
    ∀ v a (b : AutomorphicTensorProduct.Pl K → ℕ), IsExponent A v a → (∀ w ∈ ov h v, IsExponent B w (b w)) →
      a + AutomorphicTensorProduct.rank A * nPsi (ptV k v) (AutomorphicTensorProduct.ψv v) = ∑ w ∈ ov h v, AutomorphicTensorProduct.fd h w * (b w + AutomorphicTensorProduct.rank B * nPsi (ptV K w) (AutomorphicTensorProduct.ψv w))) ∧
  ∀ v, ∃! a, IsExponent A v a

theorem exponent (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) {k : Fld} [NumberField k] (A : Isob k) (v) : (∃ a, IsExponent A v a) ∧
    ∀ a, IsExponent A v a → Factor.HasExponent (ptV k v).q (localEpsilonFactor A v) (a + AutomorphicTensorProduct.rank A * nPsi (ptV k v) (AutomorphicTensorProduct.ψv v)) := by
  constructor
  · obtain ⟨V, -, p⟩ : ∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptV k v) A := by
      rw [← Grand.dim A v]
      exact WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.surj _ _
    obtain ⟨N, l⟩ := Factor.exists_isLevel (x := ptV k v) V
    exact (Factor.exponent_at _ art l).imp fun a e => ⟨V, p, Factor.isArtinExponent V art e.2⟩
  · rintro a ⟨V, p, ⟨N, l⟩, e⟩
    obtain ⟨b, e', x⟩ := Factor.exponent_at V art l
    obtain rfl : a = b := Nat.cast_injective (R := ℂ) ((e N l).trans e'.symm)
    have : localEpsilonFactor A v = V.eps (ptV k v) (psi (ptV k v)) := funext fun s => (congrArg (fun φ => epsPsi _ _ φ s) p.symm).trans
      ((WeilDeligneTheory.localFacts_localShape_weilDeligne _root_.ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (ptV k v) _ V _ s (LocalCoefficients.wlf.psi.std _).2)
    exact this ▸ x

theorem formal (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) (bc : BaseChange) (ai : Induction) : Formal := fun k K _ _ h A X B Y => by
  refine ⟨fun a => ?_, fun a => ?_, fun v => ?_⟩
  · have w := ((bc k K h A).2 B).1.1 a
    have o := (compatibilityPrerequisites_holds.inn.wops k K h A A B B).2 w
    refine ⟨((bc k K h _).2 _).1.2 o.2.2.1, fun x => ⟨a.add x, fun Z Z' z => ((bc k K h Z).2 Z').1.trans (eventually_congr ?_)⟩, fun L _ i Z => ?_⟩
    · filter_upwards [w, ((bc k K h X).2 Y).1.1 x, BaseChangeAndInduction.eventually_placeUnder (h := h) z] with v e e' e''
      rw [e, e', e'']
      simp only [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, mul_pow]
    · have t (Z) (z : IsBaseChange i B Z) : IsBaseChange (h.trans i) A Z := ((bc k L _ A).2 Z).1.2 (o.2.2.2.2.2 L i Z (((bc K L i B).2 Z).1.1 z))
      obtain ⟨Z₀, z₀, -⟩ := (bc K L i B).1
      exact ⟨t Z, fun z => (bc k L _ A).1.unique (t _ z₀) z ▸ z₀⟩
  · refine ⟨((ai k K h _).2 _).1.2 ((compatibilityPrerequisites_holds.inn.wops k K h A A B B).1 (((ai k K h B).2 A).1.1 a)).2.2.1, a.add, fun F _ i Z => ?_, fun v c b hc hb => ?_⟩
    · have t (Z) (z : IsInduction i A Z) : IsInduction (i.trans h) B Z := ((ai F K _ B).2 Z).1.2 ((s_fin F K _ Z B).2.2.2.1 fun v =>
        (z.fin v).trans ((congrArg (indFin i · v) (funext a.fin)).trans (congrFun (CM.indFin_trans i h _) v)))
      obtain ⟨Z₀, z₀, -⟩ := (ai F k i A).1
      exact ⟨t Z, fun z => (ai F K _ B).1.unique (t _ z₀) z ▸ z₀⟩
    · have x := (exponent art A v).2 c hc
      refine x.unique (weil.phi _).2.2.1 ⟨x.1, ?_⟩
      have q0 := Loc.q_ne (ptV k v)
      have z (S : Finset (AutomorphicTensorProduct.Pl K)) (m : AutomorphicTensorProduct.Pl K → ℤ) : ((ptV k v).q : ℂ) ^ ∑ w ∈ S, m w = ∏ w ∈ S, ((ptV k v).q : ℂ) ^ m w := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert w S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ q0, ih]
      rw [a.eps, a.eps, z, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w m => ?_
      have q : (ptV K w).q = (ptV k v).q ^ AutomorphicTensorProduct.fd h w := by
        rw [(weil.phi (ptV K w)).2.2.2, (weil.phi (ptV k v)).2.2.2, ← BaseChangeAndInduction.mem_placesOver₆.1 m]
        exact BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ h w
      rw [((exponent art B w).2 _ (hb w m)).2, q, _root_.zpow_mul, zpow_natCast, Nat.cast_pow, mul_assoc]
  · obtain ⟨⟨a, e⟩, x⟩ := exponent art A v
    refine ⟨a, e, fun b e' => ?_⟩
    have := (x b e').unique (weil.phi _).2.2.1 (x a e)
    omega

end MainClauses.ArithmeticGeometry.Transfer
