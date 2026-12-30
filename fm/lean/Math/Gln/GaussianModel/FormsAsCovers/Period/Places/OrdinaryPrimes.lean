import Gln.GaussianModel.FormsAsCovers.Period.Places.Main
import Gln.GaussianModel.FormsAsCovers.Period.Places.Stabiliser
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AnomaliesEqualLegs
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.CoverDegree
import Gln.GaussianModel.AllRanks.Limit.DirichletProductFormula
import Gln.GaussianModel.AllRanks.AmbientModel.Existence
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1

noncomputable section
namespace FormsAsCovers.Period.Fast
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand LanglandsGroupTheory Filter NumberField FormsAsCovers.Graph.Base Real
open GaussianFoundations.Ideles (Place)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {Z : GaussianFoundations.Flow} {N : Cover (thetaCode L) Z} {Λ : Labels N (Fld n)}

variable (L n) in
abbrev ordinary : Place (Fld n) → L.Div := RayClassTheory.primeDiv (matrices L) (embeddingInAlgebraicClosure₂ n)

theorem exists_arith_classFields : ∃ (L : Lin) (_ : World L) (_ : Arith L), ∀ n [HasField n], HasClassFields (thetaCode L) (ordinary L n) :=
  have ⟨O⟩ : Nonempty SteinbergRankThree.Origin := inferInstance
  ⟨O.L, _, ⟨O.τ, O.W, O.codes.Θ, O.codes.primes_eq, O.separating, O.dvd⟩, fun _ _ => hasClassFields_ground O.codes _⟩

variable (L) in
theorem exists_number (𝔭) : ∃ a : (Fld n)ˣ, ∃ c > (0 : ℝ), -(matrices L).size (embeddingInAlgebraicClosure₂ n a) ⊔ 0 = c • ordinary L n 𝔭 := by
  obtain ⟨a, z, h⟩ := Limit.exists_mem_iff_eq 𝔭
  replace z := RingOfIntegers.coe_ne_zero_iff.2 z
  have neg : log (Spot.abs (some 𝔭) (a : Fld n)) < 0 :=
    log_neg (RankTwoForms.Planes.Logs.abs_pos _ z) ((𝔭.adicAbv_coe_lt_one_iff _ a).2 ((h 𝔭).2 rfl))
  have e : RankTwoForms.Planes.Logs.logs (a : Fld n) ⊓ 0 = .single (some 𝔭) (log (Spot.abs (some 𝔭) (a : Fld n))) := by
    ext (_ | 𝔮)
    · simpa using log_nonneg (x := Spot.abs none (a : Fld n)) (one_le_pow₀ (one_le_house_of_isIntegral a.2 z))
    obtain rfl | ne := eq_or_ne 𝔮 𝔭
    · simpa using neg.le
    · simp [ne, show Spot.abs (some 𝔮) (a : Fld n) = 1 from (𝔮.adicAbv_coe_eq_one_iff _ a).2 (mt (h 𝔮).1 ne)]
  refine ⟨.mk0 _ z, _, neg_pos.2 neg, ?_⟩
  rw [← neg_zero, ← neg_inf, Maass.AllFields.size_eq, ← map_zero ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).divisor, ← Maass.Wide.divisor_inf]
  erw [e, Finsupp.linearCombination_single]; module

variable [Subsingleton (InfinitePlace (Fld n))]

theorem exists_zeros (𝔭) : ∀ t > (0 : ℝ), ∀ ε > 0, ∃ x, HasZeros ε (t • ordinary L n 𝔭) x ∧ legField L n x.1.graph := fun t p ε e => by
  obtain ⟨a, c, pos, div⟩ := exists_number L 𝔭
  have d : 0 < ddeg (c • ordinary L n 𝔭) := by simpa [pos, Maass.Wide.divisorDegree_div] using ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).unit_pos
  obtain ⟨x, m, h⟩ := exists_imitation (L := L) (isRound a.1) (ε := min (ε / 7) (ε / 7 * ddeg (c • ordinary L n 𝔭))) (by positivity)
  have := (h (log (t / c))).hasZeros (ε := ε / 7) one_pos (fun _ => hasDivisor_numAt (embeddingInAlgebraicClosure₂ n) a.ne_zero (isRound _)) (by rw [div])
  rw [div, smul_smul, mul_one, exp_log (div_pos p pos), div_mul_cancel₀ _ pos.ne', mul_div_cancel₀ _ (by simp)] at this
  exact ⟨_, this, graph_flow (legField_le_closure L n m) _ ▸ legField_frob m _⟩

theorem normal_group (Λ : Labels N (Fld n)) : Λ.group.Normal := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace (Fld n)) := inferInstance
  have e := Λ.index
  rw [← InfinitePlace.sum_mult_eq, Fintype.sum_subsingleton _ w, InfinitePlace.mult] at e
  split_ifs at e
  exacts [Subgroup.normal_of_index_eq_one e, Subgroup.normal_of_index_eq_two e]

variable (abs : IsAbsolute N)
include abs

theorem legField_iff (true : Λ.IsTrue (ordinary L n)) {ι : Type} [Finite ι] {X : L.Sub ι} :
    legField L n X ↔ N.field X ∧ ∀ g ∈ Λ.group, Z.pos g = 0 → N.act g X = X := by
  obtain ⟨M, G, _, _, _, _, E, H, index, iff⟩ := degree_coverField L (embeddingInAlgebraicClosure₂ n)
  have le : M ≤ N.field := IsClosure.le abs ⟨G, _, _, inferInstance, inferInstance, inferInstance, ⟨E⟩⟩
  have sub : legField L n ≤ N.field := fun _ _ _ m => le ((iff _ _).1 m).1
  choose r act using fun z => E.conjugate (E 1) ((N.act (Z.phase z)).restrict le) fun _ _ _ m =>
    ((N.galExt.fixed_iff.1 m).2 ⟨_, Z.pos_phase z⟩).trans (E.one_apply (E.le m)).symm
  replace act z {ι : Type} [Finite ι] {X : L.Sub ι} (m : M X) : N.act (Z.phase z) X = E (r z) X := (act z m).trans (E.one_apply (E.mem _ m))
  let φ : Z →* G := .mk' r fun a b => mul_inv_eq_one.1 (E.faithful _ fun _ _ X m => by
    rw [E.mul_apply _ _ m, ← act _ m, map_mul, N.act.mul_apply _ _ (le m), act a m, act b (E.mem _ m), ← E.mul_apply _ _ m, ← E.mul_apply _ _ m,
      mul_inv_cancel, E.one_apply m])
  have mem g e (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), legField L n X → N.act g X = X) :=
    mem_group (g := g) (Maass.Legs.factors (matrices L) (fun _ => by rw [thetaCode, Arith.primes_eq]) _) true (normal_group Λ) e
      fun 𝔭 t p ε q => (exists_zeros 𝔭 t p ε q).imp fun _ => .imp_right fun m => ⟨sub m, h _ _ m⟩
  have fix z (k : z ∈ H.comap φ) (ι : Type) [Finite ι] (X : L.Sub ι) (m : legField L n X) := (act z ((iff _ _).1 m).1).trans (((iff _ _).1 m).2 _ k)
  have small : H.comap φ ≤ Λ.group := fun z k => (Λ.group.mul_mem_cancel_left (RayClassTheory.real_mem Λ.isOpen _)).1 (mem _ (Z.pos_phase z) (fix z k))
  have : (H.comap φ).FiniteIndex := Subgroup.finiteIndex_of_le (φ.ker_le_comap H)
  have eq := small.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).not_ge <| by
    rw [Λ.index, ← index, Subgroup.index_comap, ← H.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by simpa using H.index_ne_zero_of_finite)
  exact ⟨fun m => ⟨sub m, fun g k e => by simpa [GaussianFoundations.Flow.phase, e] using fix g (eq.ge k) _ _ m⟩, fun h =>
    N.galExt.intermediate (rich (thetaCode L).constants_le) (intField_le_legField L n) sub h.1 fun g k => h.2 g (mem g g.2 k) g.2⟩

theorem isOrdinary (true : Λ.IsTrue (ordinary L n)) : IsOrdinary Λ (ordinary L n) :=
  ⟨Maass.Legs.factors (matrices L) (fun _ => by rw [thetaCode, Arith.primes_eq]) _, true,
    .of_forall fun 𝔭 t p ε q => (exists_zeros 𝔭 t p ε q).imp fun _ => .imp_right (legField_iff abs true).1⟩

theorem exists_isOrdinary (h : HasClassFields (thetaCode L) (ordinary L n)) : ∃ Λ : Labels N (Fld n), IsOrdinary Λ (ordinary L n) :=
  (of_eventually_covers abs h.eventually_labels).imp fun _ => isOrdinary abs

end FormsAsCovers.Period.Fast
