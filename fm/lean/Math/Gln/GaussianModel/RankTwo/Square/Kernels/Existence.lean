import Gln.GaussianModel.RankTwo.Square.NormalClosure.Graphs
import Gln.GaussianModel.RankTwo.BaseField.Extension
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.Foundations.Moduli.Integers.Smooth

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Probe
open GaussianFoundations.Flow (line)
open GaussianFoundations.Moduli (fieldOfConstants)
variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L}

theorem exists_sections_image {I : Type} {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) (φ : Ext L L') (k : φ.KeepsSlopes) :
    ∃ C' : Constants L', fieldOfConstants C' = (fieldOfConstants C).image φ.toFieldEmbedding ∧ Nonempty (Sections C' fun i => φ (A i)) := by
  have S : Rigid.Scales (φ.toPartialRankEmbedding (C.regular A)) 1 := ⟨zero_le_one, Constants.ample_regular.1, fun g Y _ => φ.map_perm g Y, fun _ => φ.bdl_iff.2,
    by simp +contextual [φ.ht_eq], fun _ _ h t => by simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero, one_mul, Emb.toPEmb_apply] using Ext.keepsSlopes_iff.1 k 0 h t⟩
  let C' : Constants L' := ⟨C.image φ.toHom, ⟨⟨C.closed.image φ.toEmb, fun g _ ⟨X, x, e⟩ => ⟨_, C.perm g x, e ▸ φ.map_perm g X⟩⟩,
    fun ι _ _ => (C.ample.packing ι).elim fun Φ k => ⟨_, k.1.hom φ.toHom, Φ, k.2, rfl⟩⟩, fun ⟨_, x, e⟩ => e ▸ φ.neutral_iff.2 (C.neutral x)⟩
  have reg : C'.regular (fun i => φ (A i)) ≤ (C.regular A).image φ.toHom := by
    refine Constants.regular_le (Constants.closed_regular.image φ.toEmb) ?_ (fun _ _ _ ⟨X, x, e⟩ => ⟨X, Constants.regular_const x, e⟩)
      fun g i => ⟨perm g (A i), by simp, φ.map_perm ..⟩
    rintro ι _ _ _ q ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ a
    have q' : IsSubbundlePair Y' Y := ⟨φ.bdl_iff.1 q.1, φ.bdl_iff.1 q.2, φ.le_iff.1 q.3⟩
    exact ⟨_, Constants.regular_step q' y' y a, by simpa using (S.step_eq y' y q' (Class.hasSteps_stepClosure _) one_pos a).symm⟩
  exact ⟨C', rfl, (S.sections (C' := C') σ φ.toEmb (fun _ _ _ => Constants.regular_const) le_rfl (fun _ => rfl) (fun _ => .rfl)
    fun r b => let ⟨X, x, e⟩ := reg r; ⟨X, x, φ.bdl_iff.1 (e ▸ b), e⟩).nonempty⟩

theorem exists_realisation [HasCopies L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} (N : GaussianFoundations.Integers.Cover Θ Z) {U : Set Site} (n : U.Countable) :
    ∃ (L' : Lin) (_ : World L') (_ : Large L') (R : Realisation N L'),
      (fieldOfConstants R.curve.C).Swaps (fieldOfConstants R.curve.C) ∧ Disjoint R.curve.σ.sites U := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
    (Set.eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  replace sym := sym.map rich ψ
  replace rich := rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2
  obtain ⟨L₃, _, χ, c, k₃, s, e, const, swaps⟩ := Moduli.SpecZ.exists_curve (F := ⟨L₂, _⟩) rich sym (fun u u' e => inj (by simpa using e)) s
  replace sym := sym.map rich χ
  replace rich := rich.map χ (Q := c.C.toClass) fun _ => const
  obtain ⟨L₄, _, ω, k₄, large⟩ := GaussianFoundations.Large.exists_large (Θ.map (χ.comp (ψ.comp φ)).weak).primes s
  obtain ⟨C, image, ⟨σ⟩⟩ := exists_sections_image (e ▸ c.σ) ω k₄.slopes
  have up {ι : Type} [Finite ι] {X : L₃.Sub ι} (m : c.C X) : C (ω X) := image.ge ⟨X, m, rfl⟩
  obtain ⟨c', rfl, e, -⟩ := (rich.map ω (Q := C.toClass) fun _ => up).exists_curve (fun u u' e => inj (by simpa using e)) σ
    fun u n g z X k => sym.map rich.neutral ω u n g z X (C.neutral k)
  let j := ω.comp (χ.comp (ψ.comp φ))
  have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c'.C (j X) := up (const (by simpa))
  replace isRich_field₂ := (isRich_field₂.map χ (Q := c.C.toClass) fun _ => const).map ω (Q := c'.C.toClass) fun _ => up
  obtain ⟨S, count, o⟩ := exists_on_of_continuous c'.continuous
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint c'.σ.countable ((count.union count').union n)
  obtain ⟨d, d'⟩ := Set.disjoint_union_right.1 d.symm
  refine ⟨L₄, _, large, ⟨j, k₄.comp (k₃.comp (k₂.comp k₁.keeps)), large.swaps, { c' with σ := c'.σ.copy π, off := fun z => On.compl (On.inl (o z)) d },
    const', fun m => ?_, ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, ?_, d'⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c'.Alg, c'.closed_alg, fun _ _ => c'.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => c'.alg_of_const (const' n), fun z => by have := c'.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c'.C.neutral (l m)) cD cG
    exact ⟨_, g, MeasureTheory.frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩
  · exact image ▸ swaps.image _

class Square.Swaps [Sheaves L] [Places L] (Q : Square Θ) : Prop where
  out : (fieldOfConstants Q.curve.C).Swaps (fieldOfConstants Q.curve.C)
  line : ∃ c : Curve L .line, c.C = Q.curve.C ∧ (∀ z, c.A z = Q.O.old.A (line.pos z)) ∧ c.Lipschitz ∧ c.Arithmetic ∧
    ∀ {v t}, Flow.line.real t ∈ c.stab v → ∃ u ∈ Q.normal.big.stab v, Q.O.Z.pos u = t

theorem Integers.Theta.Over.exists_square [Large L] (O : Θ.Over) : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (k : φ.Keeps) (_ : Large L')
    (Q : Square (Θ.map φ.weak)), Q.Swaps ∧ Q.O = O.map φ k := by
  obtain ⟨U, n, on⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨L', _, large, R, swaps, d⟩ := exists_realisation O.N n
  obtain ⟨A, a, e⟩ := R.code
  let O' := O.map R.ext R.keeps
  have same := O.sameCover R.ext R.keeps
  have code : (O'.N.act · (R.ext A)) = R.curve.A := funext fun z => (same.act z a).trans (e z).symm
  have field : fieldOf R.curve.A = O'.N.field := by
    refine (congrArg fieldOf code.symm).trans (O'.N.fieldOf_eq (same.mem a) ?_ ?_) <;> rw [code]
    · exact R.curve.injective
    exact fieldOf_le.2 ⟨constants_le_fieldOf _, fun t => (fieldOf_le (F := .preimage R.ext.toFieldEmbedding (fieldOf R.curve.A))).2
      ⟨fun _ _ _ n => constants_le_fieldOf _ (R.ext.neutral_iff.2 n), fun z => by have := fieldOf_self R.curve.A z; rwa [e] at this⟩
      ((R.fieldOf_eq a e).ge (O.N.le (O.old.mem t)))⟩
  have mem (z) : O'.N.field (R.curve.A z) := field.le (fieldOf_self _ z)
  have le : R.curve.Alg ≤ O'.N.field.toClass :=
    R.curve.alg_le O'.N.field.closed (fun _ _ _ k => O'.N.act.constants_le (R.curve.C.neutral k)) fun g z => O'.N.field.perm_mem g (mem z)
  have old : Θ.field.toClass ≤ (R.curve.C.algebraic fun z => R.ext (Θ.A (posFlow.out z))).preimage R.ext.toHom :=
    (fieldOf_toClass _).trans_le <| ((Class.closed_closure _).preimage R.ext.toEmb).span_le.2 ⟨fun _ _ _ n => Class.le_span _ _ (R.const n), fun p => by
      change R.curve.C.algebraic _ (R.ext _); rw [R.ext.map_perm]
      exact Class.span_self _ (fun p : Equiv.Perm Site × posFlow => perm p.1 (R.ext (Θ.A (posFlow.out p.2)))) (p.1, posFlow.of p.2)⟩
  let C : Square.Closure O' := {
    big := R.curve
    alg t := R.alg (O.le (Θ.mem t))
    off t := R.ext.on_iff.2 (On.compl (on t) d)
    tr_eq := fun (u : O.Z) => R.curve.alg_ext (R.curve.tr u) ((O'.N.act u).toPartialRankEmbedding.restrict le)
      (fun _ k => (R.curve.tr_const k).trans (O'.N.act.const u (R.curve.C.neutral k)).symm) fun g z => by
        refine .trans ?_ ((O'.N.act u).map_perm g (mem z)).symm
        rw [Curve.tr_perm, e, R.tr_ext (O.N.act.mem z a)]; exact congrArg _ (same.act u (O.N.act.mem z a)).symm
    algebraic_base t := old (O.auxiliary_comparison (O.old.mem t))
    pure_of_base := Box.eventually_agrees R }
  exact ⟨L', _, R.ext, R.keeps, large, C.square (Motives.GaloisCurveConstruction.arithmetic R) field,
    ⟨swaps, R.base, rfl, fun _ => rfl, R.base_lipschitz, Motives.GaloisCurveConstruction.arithmetic (Motives.GaloisCurveConstruction.toBase R), R.exists_mem_stab⟩, rfl⟩

end RankTwoForms
