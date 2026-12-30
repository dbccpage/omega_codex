import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.PrimeParts
import Gln.GaussianModel.Foundations.Motives.Crossings.Defs

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory Sheaf Graphs Crossings

class AllCrossings : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : GaussianFoundations.Curve L Z} : c.Arithmetic → LocalCrossings c ∧ PrimeCrossings c

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow}

theorem steady_map (φ : Ext L L') (D : PrimeDivisors L' Nat.Primes) {p J P ε X Y} (s : Steady J P ε X Y) (n : 0 ≤ J) (one : ∫ v, J v = 1)
    (h : ∀ B : L.Sub (Unit ⊕ Unit), Bdl B → ∀ t ≥ (0 : ℝ), lenAt (t • D.div p) (.fst + .snd) (φ B) = lenMod (t • J) ((sheaf B).map (.fst + .snd))) :
    Steady (D.ord p) P ε (fun t => φ (X t)) fun t => φ (Y t) := by
  have e (t : ℝ) {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) : excMod (t • D.ord p) (φ X) (φ Y) = excMod (t • J) X Y := by
    obtain l | l := le_total t 0
    · simp [excMod, excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg l (n _)), excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg l (order_nonneg ..))]
    have d := smul_nonneg l (D.div_nonneg p)
    have x' := φ.bdl_iff.2 x
    have y' := φ.bdl_iff.2 y
    have := h _ (Bdl.prod x y) t l
    rw [Lax.map_prod, lenAt_eq_lenMod _ d (Bdl.prod x' y'), sheaf_prod x y, sheaf_prod x' y', ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at this
    rw [← excMod_congr (J' := t • D.ord p) (order_smul (D.div_nonneg p) l), excMod_eq (integrable_order _) (.of_forall (order_nonneg _)) x' y', this,
      excMod_eq ((integrable_of_integral_eq_one one).smul t) (.of_forall (_root_.smul_nonneg l n)) x y, integral_order d]
    simp [D.divisorDegree_div, integral_const_mul, one]
  refine ⟨by simpa only [Ext.bdl_iff] using s.bdl, by simp only [← Hom.map_sup, s.sup_eq, Lax.map_top], ?_, fun t => (e _ (s.bdl t).1 (s.bdl t).2).trans (s.crosses t),
    fun {t} a => by simpa [s.apart a] using e 1 (s.bdl t).2 (s.bdl 0).2⟩
  simpa only [← Hom.map_inf, φ.ht_eq (s.bdl 0).1, φ.ht_eq (s.bdl 0).2, φ.ht_eq (Bdl.inf (s.bdl 0).1 (s.bdl 0).2), Emb.rk_eq] using s.ht_lt

def Spread (Θ : Integers.Theta L) (D : PrimeDivisors L Nat.Primes) : Prop := ∀ p : Nat.Primes, ∀ ε > 0, ∃ X Y, Θ.field (X 0) ∧ Θ.field (Y 0) ∧
  (∀ u, Θ.cover.act u (X 0) = X (Flow.line.pos u) ∧ Θ.cover.act u (Y 0) = Y (Flow.line.pos u)) ∧ Steady (D.ord p) (Real.log p) ε X Y

theorem Spread.ord_eq [HasCopies L] {Θ : Integers.Theta L} {D} (s : Spread Θ D) {N : Cover Θ Z} (R : Realisation N L') [PrimeCrossings R.curve] (p) :
    (R.ext.weak.primes D).ord p =ᵐ[volume] R.curve.ord p := by
  refine R.curve.ord_eq (order_nonneg _) ((integral_order (PrimeDivisors.div_nonneg _ p)).trans (PrimeDivisors.divisorDegree_div ..)) fun ε e => ?_
  obtain ⟨X, Y, x, y, act, s⟩ := s p ε e
  have tr u {B : L.Sub Unit} (m : Θ.field B) : R.curve.tr u (R.ext B) = R.ext (Θ.cover.act (Z.toLine u) B) := by
    rw [R.tr_ext (N.le m), N.apply_eq Θ.cover.toAbove (u' := Z.toLine u) rfl m]
  exact ⟨fun t => R.ext (X t), fun t => R.ext (Y t), R.alg (N.le x), R.alg (N.le y), by simp [tr, x, y, act],
    steady_map R.ext _ s (order_nonneg _) ((integral_order (D.div_nonneg p)).trans (D.divisorDegree_div p)) fun B b t l => by
      rw [WeakExt.primes_div, Ext.weak_div, ← map_smul, Ext.lenAt_eq, lenAt_eq_lenMod _ (smul_nonneg l (D.div_nonneg p)) b]
      exact lenMod_congr (order_smul (D.div_nonneg p) l) _⟩

theorem exists_spread [AllCrossings] {L₀ : Lin} [World L₀] (Θ : Integers.Theta L₀) (s : (Neutral : Class L₀).HasSwaps) :
    ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (φ : Ext L₀ L) (D : _), Integers.Large L ∧ Saturated L ∧ Spread (Θ.map φ.weak) D := by
  classical
  obtain ⟨L₁, _, φ₁, -, _⟩ := GaussianFoundations.Large.exists_large Θ.primes s
  obtain ⟨L₂, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out (Θ.map φ₁.weak).cover
  have : PrimeCrossings R.base := (AllCrossings.out (arithmetic (toBase R))).2
  let J p v := if ∀ q ≠ p, R.base.ord q v = 0 then R.base.ord p v else 0
  have eq p : R.base.ord p =ᵐ[volume] J p := by
    filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 fun n : q ≠ p => R.base.ord_disjoint n] with v h using by grind
  have pos p : 0 ≤ J p := fun v => ite_nonneg (R.base.ord_nonneg p v) le_rfl
  have j p : Divisible (J p) := .congr (fun _ l => (R.base.regular_ord p l).imp fun _ h => h.2) (eq p)
  obtain ⟨L₃, _, φ₃, u, -, s, dis, h⟩ := exists_divisors L₂
  let D : PrimeDivisors L₃ Nat.Primes := ⟨fun p => u _ (j p), fun p => (h ..).1 (pos p),
    fun p => (h ..).2.1.trans ((integral_congr_ae (eq p)).symm.trans (R.base.integral_ord p)), fun {p q} n => dis _ _ _ _ (funext fun v => by
      have := R.base.ord_nonneg p v; have := R.base.ord_nonneg q v; simp only [Pi.inf_apply, Pi.zero_apply, J]; grind)⟩
  obtain ⟨L, _, φ₄, -, large, c⟩ := exists_large D (s R.swaps)
  let χ := φ₄.comp φ₃
  refine ⟨L, _, inferInstance, inferInstance, χ.comp (R.ext.comp φ₁), φ₄.weak.primes D, large, CopiesDivisors.saturated c large.swaps, fun p ε e => ?_⟩
  set Θ' := Θ.map (χ.comp (R.ext.comp φ₁)).weak
  have const {ι : Type} [Finite ι] {X : L₂.Sub ι} (n : R.base.C X) : Neutral (χ X) := χ.neutral_iff.2 (R.base.C.neutral n)
  let K : SubField L₂ := ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩
  have mem : K ≤ Θ'.field.preimage χ.toFieldEmbedding :=
    R.base.alg_le (SubField.closed _) (fun _ _ _ n => Θ'.constants_le (const n)) fun g z => SubField.perm_mem _ g (Θ'.mem _)
  have act u {X : L₂.Sub Unit} (a : R.base.Alg X) : Θ'.cover.act u (χ X) = χ (R.base.tr u X) :=
    R.base.alg_ext ((Θ'.cover.act u).comp (χ.toFieldEmbedding.toPartialFieldEmb K) mem).1 (χ.toFieldEmbedding.compPartialFieldEmb (F := K) ⟨R.base.tr u, fun _ _ _ => R.base.tr_perm ..⟩).1
      (fun X n => (Θ'.cover.act.const u (const n)).trans (congrArg (χ ·) (R.base.tr_const n).symm)) (fun g z => by
        change Θ'.cover.act u (χ _) = χ (R.base.tr u _)
        rw [R.base.tr_perm, R.base.tr_code, χ.map_perm, χ.map_perm]
        exact ((Θ'.cover.act u).map_perm g (Θ'.mem _)).trans (congrArg (perm g ·) (Θ'.cover.act_theta u _))) a
  obtain ⟨w, ψ, α, o, o', -, -, s⟩ := R.base.exists_steady p e
  have shift {ψ : ℝ → ℝ} (o : Rules.IsOpenProfile (ψ ∘ Flow.line.pos)) u :
      Θ'.cover.act u (χ (R.base.kernel w fun z => ψ (Flow.line.pos z - 0))) = χ (R.base.kernel w fun z => ψ (Flow.line.pos z - Flow.line.pos u)) := by
    simp only [sub_zero]
    exact (act u ((R.base.factor w).alg_K _)).trans (congrArg (χ ·) ((R.base.factor w).tr_K o.profile u))
  refine ⟨fun t => χ (R.base.kernel w fun z => ψ (Flow.line.pos z - t)), fun t => χ (R.base.kernel w fun z => α (Flow.line.pos z - t)),
    mem ((R.base.factor w).alg_K _), mem ((R.base.factor w).alg_K _), fun u => ⟨shift o u, shift o' u⟩,
    steady_map χ _ s (R.base.ord_nonneg p) (R.base.integral_ord p) fun B b t l => ?_⟩
  rw [WeakExt.primes_div, Ext.weak_div, ← map_smul]
  exact (φ₄.lenAt_eq _ _ (φ₃ B)).trans (((h ..).2.2.2 _ b t l).trans (lenMod_congr ((eq p).const_smul t).symm _))

end GaussianFoundations.Motives.GaloisCurveConstruction
