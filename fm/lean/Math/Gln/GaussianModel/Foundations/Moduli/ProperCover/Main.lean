import Gln.GaussianModel.Foundations.Moduli.ProperCover.ForgetFiniteGroup
import Gln.GaussianModel.Foundations.Moduli.Main

namespace GaussianFoundations.Integers.Proper
open Lin.Sub Filter Topology Galois Places MeasureTheory Set Probe Moduli.Proper

theorem finite_cover : ∃ (L : Lin) (_ : World L) (_ : Large L) (Θ : Theta L) (Z : Flow) (_ : Cover Θ Z), Z.Lie ∧ Finite Z.ker ∧ ∃ g, Z.pos g = 0 ∧ g ≠ 1 := by
  let x : Ideles.Idele ℚ := Ideles.archIdele (-1)
  have ne : (x : Ideles.Class ℚ) ≠ 1 := fun h => by
    obtain ⟨a, e⟩ := (QuotientGroup.eq_one_iff _).1 h
    replace e : Ideles.diag a = x := e
    have h1 := congrArg (fun y : Ideles.Idele ℚ => Ideles.ev (GaussianFoundations.Theta.ratPrimes ⟨2, Nat.prime_two⟩).1 y.1) e
    have : a = 1 := Units.ext ((algebraMap ℚ ((GaussianFoundations.Theta.ratPrimes ⟨2, Nat.prime_two⟩).1.adicCompletion ℚ)).injective (by simpa [x] using h1))
    have h2 := congrArg (fun y : Ideles.Idele ℚ => Ideles.arch y.1) e
    have : (1 : ℝ) = -1 := (algebraMap ℝ (NumberField.mixedEmbedding.mixedSpace ℚ)).injective (by
      rw [map_neg, _root_.map_one]; simpa [x, this] using h2)
    norm_num at this
  have zero : Ideles.pos (x : Ideles.Class ℚ) = 0 := by
    have := Ideles.pos_mul (x : Ideles.Class ℚ) x
    rw [← QuotientGroup.mk_mul, ← map_mul, neg_one_mul, neg_neg, _root_.map_one, QuotientGroup.mk_one, Ideles.pos_one] at this
    linarith
  have : T2Space (Ideles.Class ℚ) := Ideles.Facts.t2
  obtain ⟨N, n, sub⟩ := Ideles.Facts.exists_U_subset (compl_singleton_mem_nhds ne.symm)
  obtain ⟨L, _, _, _, large, Θ, Z, Z', q, M, i, ker, fin, lie, bij, ip, -⟩ := Main.cyclotomic n
  obtain ⟨g, e⟩ := bij.2 (q.map x)
  exact ⟨L, _, large, Θ, Z', M, lie, .of_injective (β := Z.ker) (fun g => ⟨i g, (ip g).trans g.2⟩) fun _ _ e => Subtype.ext (bij.1 (congrArg (·.1) e)),
    g, by rw [← ip, e, q.pos_map, zero], fun one => sub (ker x (by rw [← e, one, _root_.map_one])) rfl⟩

theorem exists_symmetric {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'),
      (Moduli.fieldOfConstants R.curve.C).Swaps (Moduli.fieldOfConstants R.curve.C) := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
    (eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  obtain ⟨L₃, _, χ, c, k₃, s, e, const, swaps⟩ := Moduli.SpecZ.exists_curve (F := ⟨L₂, _⟩) (rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2)
    (sym.map rich ψ) (fun u u' e => inj (φ.eq_iff.1 (ψ.eq_iff.1 e))) s
  let j := χ.comp (ψ.comp φ)
  have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c.C (j X) := const (ψ.neutral_iff.2 (φ.neutral_iff.2 n))
  replace isRich_field₂ := isRich_field₂.map χ (Q := c.C.toClass) fun _ => const
  obtain ⟨S, count, o⟩ := exists_on_of_continuous c.continuous
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint c.σ.countable (count.union count')
  refine ⟨L₃, _, inferInstance, inferInstance,
    ⟨j, k₃.comp (k₂.comp k₁.keeps), s, { c with σ := c.σ.copy π, off := fun z => On.compl (On.inl (o z)) d.symm }, const', fun m => ?_,
    ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, swaps⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => c.alg_of_const (const' n), fun z => by have := c.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
    exact ⟨_, g, frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩

theorem _root_.GaussianFoundations.Moduli.properCover : Moduli.ProperCover := by
  obtain ⟨L₀, _, _, Θ, Z, N, lie, _, g, zero, ne⟩ := finite_cover
  obtain ⟨L, _, sh, pl, R, swaps⟩ := exists_symmetric N
  have zeros : R.curve.Zeros := (R.curve.hasZeros (Join.weilBound ℚ).zeta).out (R.arithmetic lie)
  obtain ⟨b⟩ := nonempty_forget R.curve
  let c : Moduli.SmoothCurve L := ⟨b.curve, swaps, b.smooth zeros.binomial⟩
  have all : R.curve.Alg ≤ b.curve.Alg := R.curve.alg_le b.curve.closed_alg (fun _ _ _ => b.curve.alg_of_const) fun π z => by
    have := b.curve.alg_tr (Z.toLine z) (b.alg_ker ⟨_, Z.pos_phase z⟩)
    rw [b.tr_eq _ (b.alg_ker _), Curve.tr_code, up_apply, ← Z.real_comm] at this
    simpa using this
  let K : SubField L := ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩
  have flow {ι : Type} [Finite ι] (ξ) {X : L.Sub ι} (m : R.base.Alg X) : c.flow ξ X = R.base.tr (Flow.line.real ξ) X :=
    (b.tr_eq _ (all (Box.base_le R m))).trans (by rw [← Box.tr_base R m, down_up])
  have moves : c.flow 1 (R.base.A 1) ≠ R.base.A 1 := fun e => by
    rw [flow 1 (R.base.alg_code 1), Curve.tr_code] at e
    simpa using congrArg Flow.line.pos (R.base.injective e)
  have flowing : c.Flowing K := ⟨fun _ _ _ => R.base.alg_of_const, fun _ _ _ m => all (Box.base_le R m),
    fun ξ _ m => by rw [flow ξ m]; exact R.base.alg_tr _ m, _, _, _, 1, R.base.alg_code 1, moves⟩
  obtain ⟨d, le, cov, ⟨q, p, same⟩, -⟩ := Moduli.HasSubcurves.out c flowing (R.base.alg_code 1) (R.base.bdl 1) moves
  have low : c.moduli ≤ K := (same.moduli_eq p cov.consts).ge.trans (d.moduli_le.trans le)
  refine ⟨L, _, sh, pl, c, _, c.isModuli_moduli, c.consts_le_moduli.lt_of_not_ge fun l => ?_, c.moduli_le.lt_of_not_ge fun l => ne ?_⟩
  · obtain ⟨ι, _, X, ξ, m, n⟩ := c.flowing_moduli.moves
    exact n (c.tr_const (l m))
  · have := Box.tr_base R (low (l (all (R.curve.alg_code 1)))) g
    rw [show Z.toLine g = 1 from Flow.line.ext (by simpa)] at this
    exact R.curve.injective (by simpa using this.symm)

end GaussianFoundations.Integers.Proper
