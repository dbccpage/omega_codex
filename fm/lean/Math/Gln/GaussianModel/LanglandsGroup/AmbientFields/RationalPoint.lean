import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence

namespace LanglandsGroupTheory.HostFields
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter
open SteinbergRankThree (SmallField)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow} {ι : Type} [Finite ι] {B : L.Sub ι}

def domain (c : Copy L' L) : SubField L' := ⟨c.dom, c.closed, fun g _ => c.dom_perm g⟩

def copyEmb (c : Copy L' L) : PartialFieldEmb (domain c) L := ⟨c.emb, fun g _ => c.map_perm g⟩

variable [HasCopies L]

theorem finiteHeight (N : Cover Θ Z) (m : N.field B) (b : Bdl B) : FiniteHeight (N.act · B) := ⟨ht B, fun z => by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have h := R.curve.bundle_translate_and_height (R.alg m) (R.ext.bdl_iff.2 b) z
  rw [R.tr_ext m, R.ext.bdl_iff, R.ext.ht_eq b] at h
  exact ⟨h.1, by rw [← R.ext.ht_eq h.1, h.2, mul_comm]⟩⟩

theorem coverAction_isSmall (N : Cover Θ Z) (m : N.field B) : SubspaceFamilyCondition (N.act · B) := fun ε e => by
  obtain ⟨A, a, ⟨C, fin⟩, -, gen⟩ := N.exists_generator
  have : (N.field.toClass ⊓ Bdl).closure B := SubField.adjoin_le_class (k := constants L) (A := (N.act · A))
    (Class.closed_closure (N.field.toClass ⊓ Bdl)) (fun _ _ _ n => Class.le_closure _ ⟨N.act.constants_le n, n.1⟩)
    (fun g z => Class.le_closure _ ⟨N.field.perm_mem g (N.act.mem z a), Invariant.bdl_perm g (fin z).1⟩) (gen.ge m)
  obtain ⟨Y, ⟨y, b⟩, d⟩ := Metric.mem_closure_iff.1 this ε e
  exact (finiteHeight N y b).imp fun _ h z => ⟨_, (h z).1, by rw [(N.act z).dist_eq y m, dist_comm]; exact d.le, (h z).2⟩

theorem exists_point {N : Cover Θ Z} (𝔽 : SmallField N) :
    ∃ ξ : PartialFieldEmb 𝔽.field L, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral (ξ X) ∧ (Neutral X → ξ X = X) := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨φ, keeps, -, diag⟩ := Λ.toEquivariantLimit.exists_ext
  have := φ.neBot_copies keeps (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨ψ, low⟩ := Interpolation.exists_emb Λ (N.act.comp Z.ofLine)
    (fun _ _ _ m ε e => (coverAction_isSmall N m ε e).imp fun _ h z => by simpa [Flow.exp] using h (Z.ofLine z))
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  obtain ⟨I, _, s, _, A, -, gen⟩ := 𝔽.isPart
  obtain ⟨c, h⟩ := (eventually_countable_forall.2 fun i => (φ.eventually_dom (ψ (A i))).and ((φ.eventually_dom (φ (A i))).and (φ.eventually_fix (A i)))).exists
  have dom : 𝔽.field ≤ into ψ (domain c) := gen.le.trans (SubField.gen_le.2 fun i => ⟨𝔽.le (gen.ge (SubField.gen_self A i)), (h i).1⟩)
  have fix : 𝔽.field ≤ agree ((copyEmb c).comp (φ.toFieldEmbedding.toPartialFieldEmb ((domain c).preimage φ.toFieldEmbedding)) fun _ _ _ => id) (.refl ⊤) :=
    gen.le.trans (SubField.gen_le.2 fun i => ⟨⟨(h i).2.1, trivial⟩, (h i).2.2⟩)
  refine ⟨(copyEmb c).comp (ψ.restrict 𝔽.le) fun _ _ _ x => (dom x).2, fun _ _ X x => ⟨c.neutral (dom x).2 (low (𝔽.le x)).1, fun n => ?_⟩⟩
  have e : ψ X = φ X := Limit.To.unique (by simpa [N.act.const _ n] using (low (𝔽.le x)).2) (diag X)
  exact (congrArg (c ·) e).trans (fix x).2

end LanglandsGroupTheory.HostFields
