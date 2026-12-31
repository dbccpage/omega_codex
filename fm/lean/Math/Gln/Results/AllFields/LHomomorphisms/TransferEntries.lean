import Gln.Results.AllFields.LHomomorphisms.Criterion
import Gln.Results.AllFields.LGroups.Main
import Gln.Results.Clauses.LFunctions.Growth.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Hom
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI)
open LGroupGaloisRepresentations.LGroupRepresentations LGroupGaloisRepresentations.Hom
open Transfer (Grp IsGlobal IsInduction)

theorem group : LanglandsGroup := transfers_holds.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem complex : ComplexLifts := exactLifts.2.2.2.2.2.2.1
theorem homs : LHomomorphismFunctoriality := lGroupsMore.2.2.1

variable {k K : Fld} [NumberField k] [NumberField K]

theorem eq_ae (le : k ≤ K) {B B' : Isob K} (h : ∀ᶠ v in cofinite, ∀ (t : Gal k) (g : WW k (ptV k v).P × SU2), (t : GQ)⁻¹ * g.1 * t ∈ Gal K →
    characterAt B ((t : GQ)⁻¹ • (ptV k v).P) ((t : GQ)⁻¹ * g.1 * t) g.2 = characterAt B' ((t : GQ)⁻¹ • (ptV k v).P) ((t : GQ)⁻¹ * g.1 * t) g.2) : B = B' := by
  refine eq_of_recF ?_
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := le) h] with w p
  obtain ⟨t, o⟩ : ∃ t : Gal k, WeilDeligneTheory.Ov (ptV k (AutomorphicTensorProduct.und le w)) (ptV K w) (t : GQ)⁻¹ := by
    have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := le) (w := w) (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
    exact ⟨(⟨_, O.mem⟩ : Gal k)⁻¹, by rw [Subgroup.coe_inv, inv_inv]; exact O⟩
  refine characters.1 _ _ _ fun g q d => ?_
  let γ : WW k (ptV k (AutomorphicTensorProduct.und le w)).P × SU2 := (⟨_, (o.memW weil).1 (o.leW weil q)⟩, d)
  have e : (t : GQ)⁻¹ * γ.1 * t = g := by
    show _ * (_ * _ * _) * _ = _
    group
  have a := p t γ (by rw [e]; exact ((weil.le (ptV K w)).2 q).2)
  rw [← o.eq, e] at a
  exact (characterAt_ptV _ w g d).symm.trans (a.trans (characterAt_ptV _ w g d))

theorem twist_at (le : k ≤ K) (B : Isob K) (y : ℝ) {v} (t : Gal k) (g : WW k (ptV k v).P × SU2) (p : (t : GQ)⁻¹ * g.1 * t ∈ Gal K) :
    characterAt (B.map (normTwist y)) ((t : GQ)⁻¹ • (ptV k v).P) ((t : GQ)⁻¹ * g.1 * t) g.2 =
      exp (deg k (ptV k v).P g.1 * Real.log (ptV k v).q * y) * characterAt B ((t : GQ)⁻¹ • (ptV k v).P) ((t : GQ)⁻¹ * g.1 * t) g.2 := by
  have hP := WeilDeligneTheory.max_smul (t : GQ)⁻¹ (ptV k v).max
  have o : WeilDeligneTheory.Ov (ptV k v) (ptP K inferInstance _ hP) (t : GQ)⁻¹ := ⟨le, inv_mem t.2, rfl⟩
  have e := o.nrm weil y (FunctorialityConsequences.conj_mem_weilGroup le (ptV k v).max hP t.2 g.1.2 p)
  rw [show (t : GQ)⁻¹⁻¹ * ((t : GQ)⁻¹ * g.1 * t) * (t : GQ)⁻¹ = g.1 by group] at e
  rw [characterAt_twist]
  exact congrArg₂ (· * ·) ((exp_deg (ptV k v) _ _).trans e.symm).symm rfl

theorem twist_zero (B : Isob K) : B.map (normTwist (0 : ℝ)) = B := by
  rw [ofReal_zero]
  exact (Multiset.map_congr rfl fun π _ => LFunctionPoles.twist_zero π).trans (Multiset.map_id' _)

theorem induced (le : k ≤ K) (B : Isob K) : ∃ X, IsInduction le B X ∧ ∀ v (g : WW k (ptV k v).P × SU2), characterAt X (ptV k v).P g.1 g.2 =
    ∑ t : Emb k K, if (t.out : GQ)⁻¹ * g.1 * t.out ∈ Gal K then characterAt B ((t.out : GQ)⁻¹ • (ptV k v).P) ((t.out : GQ)⁻¹ * g.1 * t.out) g.2 else 0 := by
  obtain ⟨s, f, x, u, rfl⟩ := Std.decompose B
  refine Finset.sum_induction _ (fun B => ∃ X, IsInduction le B X ∧ ∀ v (g : WW k (ptV k v).P × SU2), characterAt X (ptV k v).P g.1 g.2 =
    ∑ t : Emb k K, if (t.out : GQ)⁻¹ * g.1 * t.out ∈ Gal K then characterAt B ((t.out : GQ)⁻¹ • (ptV k v).P) ((t.out : GQ)⁻¹ * g.1 * t.out) g.2 else 0)
    (fun _ _ ⟨X, a, e⟩ ⟨X', a', e'⟩ => ⟨_, a.add a', fun v g => ?_⟩) ⟨0, .zero, fun v g => by simp only [characterAt_zero, ite_self, Finset.sum_const_zero]⟩ fun i _ => ?_
  · rw [characterAt_add, e, e', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    exacts [(characterAt_add ..).symm, add_zero _]
  obtain ⟨X, uX, a, -⟩ := (ofInterface group).2.induction k _ le _ (u i)
  refine ⟨_, (((transfers_holds.2.2.2.1 k _ le _).2 X).1.2 ((Transfer.s_fin k _ le X _).2.2.2.1
    ((Transfer.s_fin k _ le X _).2.1 (tempered group uX).1 (tempered group (u i)).1 a))).twist (x i), fun v g => ?_⟩
  rw [characterAt_twist, characterAt_tempered _ _ _ (tempered group uX).1, a _ g.2 g.1 g.1.2, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with q
  · rw [twist_at le _ _ _ _ q, characterAt_tempered _ _ _ (tempered group (u i)).1]
    exact congrArg₂ (· * ·) (exp_deg (ptV k v) _ _).symm rfl
  · rw [Tr.finiteParameterCharacter_eq_zero_of_notMem _ (fun w => q ((Ind.mackey le (ptV k v).max (WeilDeligneTheory.max_smul _ (ptV k v).max) t.out.2 g.1).1.1 w).2) _, mul_zero]

theorem exists_attached_sum_trace {D : Datum} (B : Base D) {c : ℕ} {d : Fin c → ℕ} {R : ∀ j, D.Z → LocalLanglandsTheory.Mat (d j)} {Y : Fin c → Isob K} (h : ∀ j, IsAttachedParameter (Y j) D (R j)) (S : Finset (Fin c)) :
    ∃ (N : ℕ) (T : D.Z → LocalLanglandsTheory.Mat N), IsAttachedParameter (∑ j ∈ S, Y j) D T ∧ ∀ z, D.H (inc K) z → (T z).trace = ∑ j ∈ S, (R j z).trace := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨T, a⟩ : ∃ T : D.Z → LocalLanglandsTheory.Mat 0, IsAttachedParameter (0 : Isob K) D T := (B.lawsA K).par 0 fun _ p => (Multiset.notMem_zero _ p).elim
    exact ⟨0, T, a, fun _ _ => rfl⟩
  | insert j S no ih =>
    obtain ⟨N, T, a, e⟩ := ih
    obtain ⟨t, ht, et⟩ := (B.reps K).add _ _ (fun z => (R j z).trace) (fun z => (T z).trace) ⟨_, (h j).2.1, fun _ _ => rfl⟩ ⟨T, a.2.1, fun _ _ => rfl⟩
    simp only [Finset.sum_insert no]
    exact ⟨_, t, (B.lawsA K).add _ _ _ _ T t _ _ (h j) a ht et, fun z p => (et z p).trans (congrArg (_ + ·) (e z p))⟩

variable {s s' : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} [∀ i, NumberField (E i)] [∀ i, NumberField (E' i)] {n' : Fin s' → ℕ} {f : ∀ i, Isob (E i)} {x : Fin s → ℝ}
  {u : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E' n'} {A : ∀ j, Isob (E' j)}

theorem params (h : ∀ i, k ≤ E i) (un : ∀ i, AutomorphicTensorProduct.Unit (f i)) : Nonempty (Lift.Parameters k f) := (complex k s E f fun i => ⟨h i, un i⟩).2.2.1

theorem twistF_zero (l : Lift.Parameters k f) (v g) : normTwistFinite 0 l v g = compact (l.fin v g) := by rw [normTwistFinite, central_zero, Std.central_zero, mul_one]

theorem twistF_right (l : Lift.Parameters k f) (v g) : ((normTwistFinite x l v g).right : GQ) = g.1 := (congrArg Subtype.val (mul_one _)).trans (l.isFin v g).1

theorem split {D : Datum} (hD : D.IsLanglands) {φ} (gl : IsGlobal D k f φ) (h : ∀ i, k ≤ E i) (h' : ∀ i, k ≤ E' i) (un : ∀ i, AutomorphicTensorProduct.Unit (f i)) (hu : IsLHomomorphism u) (a : IsTransfer f x u A) (i) :
    ∃ (c : ℕ) (d : Fin c → ℕ) (y : Fin c → ℝ) (R : ∀ j, D.Z → LocalLanglandsTheory.Mat (d j)) (Y : Fin c → Isob (E' i)), (∀ j, IsAttachedParameter (Y j) D (R j)) ∧ (x = 0 → y = 0) ∧
      A i = ∑ j, (Y j).map (normTwist (y j)) ∧ ∀ (t : Gal k) z (g : Grp D k) (a : D.Z), D.gal a = t → (t : GQ)⁻¹ * D.gal g * t ∈ Gal (E' i) →
        ((u (compact (φ g) * central x z)).left i t).val.trace = ∑ j, exp (z * y j) * (R j (a⁻¹ * g * a)).trace := by
  have B := Pairs.base hD
  obtain ⟨l⟩ := params h un
  obtain ⟨m, r, st⟩ := standard (n := n') h' i
  obtain ⟨c, d, y, R, Y, hY, -, y0, key⟩ := sums x B gl hu.1 (h' i) st ((algebraic k s E h _ _ _).1 (hu.2 _ _ (((representations k s' E' h' n' i).2.2 _ _).1 st).2.1))
  have cY := fun j => (localGlobal.2 D hD).1 _ _ _ _ (hY j)
  refine ⟨c, d, y, R, Y, hY, y0, eq_ae (h' i) (.of_forall fun v t g p => ((a l i t).1 v g p).symm.trans ?_), fun t z g b e p => ?_⟩
  · refine (atFin B gl cY (χ := fun a => ((u (compact a * central x _)).left i t).val.trace) (key t _) (h' i) (ptV k v).max (l.isFin v) g p).trans ?_
    rw [characterAt_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [twist_at (h' i) _ _ _ _ p, characterAt_tempered _ _ _ (cY j).temperedFin]
  · rw [← key t z g 1 b rfl e p, one_mul, inv_one, mul_one]

theorem entriesOf : Entries := fun k _ s' E' _ h' n' s E _ h f x u A un hu a j => by
  refine ⟨fun m r Y st => ?_, fun l B => ⟨fun e => .of_forall fun v t g p => e ▸ (a l j t).1 v g p,
    fun p => eq_ae (h' j) (p.mono fun v p t g q => (p t g q).symm.trans ((a l j t).1 v g q))⟩⟩
  obtain ⟨-, alg, -, tr⟩ := ((representations k s' E' h' _ j).2.2 m r).1 st
  obtain ⟨l⟩ := params h un
  obtain ⟨Y₀, y₀, one⟩ := (((complex k s E f fun i => ⟨h i, un i⟩).2.2.2 x).2 m _ ((algebraic k s E h _ m _).1 (hu.2 m r alg))).1
  obtain ⟨X, ind, e⟩ := induced (h' j) (A j)
  obtain rfl : Y₀ = X := eq_of_characterAt fun v g hg c => by
    rw [← (y₀ l).1 v (⟨g, hg⟩, c), MonoidHom.comp_apply, tr, e v (⟨g, hg⟩, c), finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun t _ => ?_
    have fix := FunctorialityConsequences.fix_iff (Δ := Gal (E' j)) (normTwistFinite x l v (⟨g, hg⟩, c)).right t.out t.out
    rw [QuotientGroup.out_eq', inv_smul_eq_iff, twistF_right, eq_comm] at fix
    rw [hu.1]
    refine if_ctx_congr fix (fun q => ?_) fun _ => rfl
    have := (a l j t.out).1 v _ q
    rwa [QuotientGroup.out_eq'] at this
  exact ⟨fun y => one Y y ▸ ind, fun y => (transfers_holds.2.2.2.1 k _ (h' j) _).1.unique ind y ▸ y₀⟩

theorem weightsOf : Weights := fun k _ s' E' _ h' n' s E _ h f x u A un hu a => by
  have GR := grand_riemann_hypothesis_holds.2.2.2.1
  refine ⟨fun j => ⟨?_, (Growth.result.2.2.1 _ _).1⟩, fun x0 => ⟨fun z => ?_, fun j => (GR _ _ ((((homs k s E h f x un).2 s' E' n' u h' hu).2 A a j).2 x0)).1⟩, fun y e => ?_⟩
  · obtain ⟨D, hD⟩ := group
    obtain ⟨φ, gl⟩ := Transfer.Global.exists_global (Pairs.base hD) (localGlobal.2 D hD).1 fun i => ⟨h i, un i⟩
    obtain ⟨c, d, y, R, Y, hY, -, e, key⟩ := split hD gl h h' un hu a j
    refine ⟨c, Y, y, e, fun z => ?_, fun c => ⟨(hY c).1, (GR _ _ (hY c).1).2.2.2 _⟩⟩
    have := key 1 z 1 1 (map_one _) (one_mid (by rw [OneMemClass.coe_one, map_one]; exact one_mem _))
    rw [map_one, map_one, one_mul] at this
    refine this.trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [OneMemClass.coe_one, mul_one, mul_one, inv_one, (hY c).2.1.1, trace_one, Fintype.card_fin, mul_comm, ← ((Pairs.base hD).lawsA _).dim _ _ _ (hY c)]
  · rw [x0, central_zero, central_zero z, Std.central_zero, Std.central_zero, map_one]
  · obtain ⟨⟨g, b, -⟩, c⟩ := (homs k s E h f 0 un).2 s' E' n' u h' hu
    obtain ⟨l⟩ := params h un
    refine ⟨g, b, fun j => ?_⟩
    have q : A j = (g j).map (normTwist (y j)) := eq_ae (h' j) (.of_forall fun v t γ p => by
      rw [← (a l j t).1 v γ p, twist_at (h' j) _ _ _ _ p, ← (b l j t).1 v γ p, twistF_zero, normTwistFinite, map_mul, e, mul_central, trace_smul, smul_eq_mul])
    exact ⟨(c g b j).2 rfl, (c g b j).1, q, q ▸ (GR _ _ ((c g b j).2 rfl)).2.2.2 _⟩

end MainClauses.ArithmeticGeometry.Rest.Hom
