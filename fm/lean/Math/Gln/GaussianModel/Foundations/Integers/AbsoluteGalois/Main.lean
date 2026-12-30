import Gln.GaussianModel.Foundations.LargeExtensions.TiltedSlopes
import Gln.GaussianModel.Foundations.Integers.AbsoluteGalois.Roots
import Gln.GaussianModel.Foundations.Integers.AbsoluteGalois.SplitPrimesDetermineCover
import Gln.GaussianModel.Foundations.Integers.PrimitiveElement
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers
import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Places.Main

noncomputable section
namespace GaussianFoundations.Integers.Absolute
open Lin.Sub Filter Topology Galois Places MeasureTheory Set
variable {L L' : Lin} [World L] [World L'] {φ : Ext L L'} {Θ : Theta L} {Y Z : Flow} {ι : Type} [Finite ι] {Ω : SubField L} {X : L.Sub ι}
  {A : L'.Sub ι}

def domain (c : Copy L' L) : SubField L' := ⟨c.dom, c.closed, c.dom_perm⟩
def copyEmb (c : Copy L' L) : PartialFieldEmb (domain c) L := ⟨c.emb, c.map_perm⟩

@[simp] theorem domain_apply (c : Copy L' L) : domain c A ↔ c.dom A := .rfl
@[simp] theorem copyEmb_apply (c : Copy L' L) : copyEmb c A = c A := rfl

theorem theta_mem (h : Θ.field X) : (Θ.map φ.weak).field (φ X) :=
  (fieldOf_le (F := (Θ.map φ.weak).field.preimage φ.toFieldEmbedding)).2 ⟨fun _ _ _ n => Theta.constants_le _ (φ.neutral_iff.2 n), (Θ.map φ.weak).mem⟩ h

variable (φ) in
theorem eventually_mean [Sheaves L] [Places L] [Sheaves L'] [Places L'] (D : PrimeDivisors L Nat.Primes) (p) (A B : L'.Sub ι) :
    ∀ᶠ c : Copy L' L in φ.copies, ∫ v, dist (val v (c A)) (val v (c B)) ∂placesOver D p =
      ∫ v, dist (val v A) (val v B) ∂placesOver (φ.weak.primes D) p := by
  obtain ⟨t, l⟩ := (𝓝[>] (0 : ℝ)).exists_seq_tendsto
  have key (V : L.Div) : ∀ᶠ c : Copy L' L in φ.copies, distAt V (c A) (c B) = distAt (φ.div V) A B := by
    filter_upwards [φ.eventually_dom A, φ.eventually_dom B, φ.eventually_vol (Sum.elim (fun _ : ι ⊕ ι => 0) fun _ : ι => -V)] with c a b h
    simp only [distAt, lenAt, φ.divisorDegree_div, c.emb.rk_eq a, c.emb.rk_eq b]
    rw [← c.emb.map_prod a b, ← c.emb.map_map _ (c.dom.prod a b), h _ (c.dom.map (c.dom.prod a b))]
    congr; ext1 (i | i) <;> simp
  filter_upwards [eventually_countable_forall.2 fun n => key (t n • D.div p)] with c h
  simp only [integral_placesOver]
  refine tendsto_nhds_unique ((tendsto_distAt (D.div_nonneg p) _ _).comp l) (((tendsto_distAt ((φ.weak.primes D).div_nonneg p) A B).comp l).congr ?_)
  simp [h, φ.divisorDegree_div]

theorem equivariant_act [Theory] [HasCopies L] (N : Cover Θ Z) (m : N.field X) (i : Function.Injective (N.act · X)) : Equivariant Θ (N.act · X) := by
  refine ⟨N.act.continuous m, i, fun {Y} M mem w => ?_⟩
  have le : N.field ≤ N.field ⊓ M.field := fun _ _ B b => N.facts.intermediate (le_inf N.le M.le) inf_le_left b fun g h => by
    rw [N.galExt_apply, @i g 1 (by simpa [m] using h _ _ ⟨N.act.mem 1 m, mem 1⟩), N.act.one_apply b]
  obtain ⟨g, e⟩ := N.galExt.conjugate (N.act (Z.real (Y.pos w))) ((M.act w).restrict (le.trans inf_le_right))
    fun _ _ _ => M.apply_eq N.toAbove (by simp)
  exact ⟨g * Z.real (Y.pos w), by simp [Z.mem_ker.1 g.2], fun z => by simpa [m, mul_assoc] using e (N.act.mem z m)⟩

variable [PrimeNumbers]

theorem act_ext (M : Above (Θ.map φ.weak) Y) (w) (h : Θ.field X) : M.act w (φ X) = φ (Θ.cover.act (Y.toLine w) X) :=
  fieldOf_ext (A := Θ.A) ((M.act w).comp (φ.toFieldEmbedding.toPartialFieldEmb Θ.field) fun _ _ _ m => M.le (theta_mem m)) (φ.toFieldEmbedding.compPartialFieldEmb (Θ.cover.act _)) le_rfl le_rfl
    (fun n => (M.act.const w (φ.neutral_iff.2 n)).trans (congrArg (φ ·) (Θ.cover.act.const _ n).symm))
    (fun t => (M.act_theta w t).trans (congrArg (φ ·) (Θ.cover.act_theta (Y.toLine w) t).symm)) h

theorem eventually_act (N : Above (Θ.map φ.weak) Z) (m : (Θ.map φ.weak).field A) :
    ∀ᶠ c : Copy L' L in φ.copies, Θ.field (c A) ∧ ∀ u, c (N.act u A) = Θ.cover.act (Z.toLine u) (c A) := by
  let F (c : Copy L' L) := ⨅ u, agree (andThen (N.act u) (copyEmb c)) (andThen (copyEmb c) (Θ.cover.act (Z.toLine u)))
  refine Eventually.mono ((fieldOf_le (F := eventual φ.copies F)).2 ⟨fun _ _ X n => ?_, fun t => ?_⟩ m)
    fun c h => have h := SubField.iInf_apply.1 h; ⟨(h 1).1.2.2, fun u => (h u).2⟩
  · refine (φ.eventually_dom X).mono fun c d => ?_
    simp [F, N.act.const _ n, d, N.act.constants_le n, c.neutral d n, Θ.constants_le (c.neutral d n)]
  · refine ((φ.eventually_forall_dom (Θ.map φ.weak).uniformContinuous.continuous).and
      (φ.eventually_forall_fix Θ.uniformContinuous.continuous)).mono fun c ⟨d, (e : ∀ t, c ((Θ.map φ.weak).A t) = _)⟩ => ?_
    simp [F, -Theta.map_A, Above.act_theta, d, e, N.le (Theta.mem _ t)]

variable [HasCopies L'] (cl : IsClosure Θ.field Ω) (N : Cover (Θ.map φ.weak) Z) (m : N.field A)
include cl m

theorem eventually_conjugate : ∀ᶠ c : Copy L' L in φ.copies, Ω (c A) ∧ ∀ (Y) (M : Above (Θ.map φ.weak) Y) w, M.field (φ (c A)) →
    ∃ u, Z.pos u = Y.pos w ∧ M.act w (φ (c A)) = φ (c (N.act u A)) := by
  obtain ⟨P, S, p, n, h⟩ := (N.galExt.action.isRoots (N.galExt.rich_action_fixed (rich (Theta.constants_le _))) (N.field.toLin A)).presents
  filter_upwards [eventually_act N.toAbove (N.galExt.fixed_action.le p),
    eventually_presents (Ω := L) (l := φ.copies) h (fun c => ⨅ u, (domain c).preimage (N.act u).toSitedFieldEmbedding) fun _ _ X =>
      (φ.eventually_forall_dom (N.act.continuous (N.field.incl_mem X))).mono (by simp)] with c ⟨k, e⟩ h
  replace h u : Presents (c (N.act u (N.field.incl P))) S (range fun g : Z.ker => c (N.act (g * u) A)) := by
    have : Presents (c (N.act u (N.field.incl P))) S ((fun X : N.field.lin.Sub ι => c (N.act u (N.field.incl X))) '' _) :=
      h ((copyEmb c).comp ((N.act u).toSitedFieldEmbedding.toPartialFieldEmb _) fun _ _ _ x => SubField.iInf_apply.1 x u)
    simpa [← range_comp', m] using this
  have one := h 1
  rw [N.act.one_apply (N.field.incl_mem P)] at one
  have root : c A ∈ range fun g : Z.ker => c (N.act (g * 1) A) := ⟨1, by simp [m]⟩
  refine ⟨root_algebraic cl (hasPackings Θ.constants_le) k one root, fun Y M w b => ?_⟩
  have two := presents_image φ.toFieldEmbedding (h (Z.real (Y.pos w)))
  rw [e, show Z.toLine (Z.real (Y.pos w)) = Y.toLine w by ext; simp, φ.femb_apply_eq_ext_apply, ← act_ext M w k] at two
  obtain ⟨_, ⟨g, rfl⟩, e⟩ := root_mem (hasPackings M.act.constants_le) (M.act w) n (M.le (theta_mem k)) b (presents_image φ.toFieldEmbedding one) two ⟨_, root, rfl⟩
  exact ⟨_, by simp [Z.mem_ker.1 g.2], e.symm⟩

theorem eventually_equivariant (i : Function.Injective (N.act · A)) :
    ∀ᶠ c : Copy L' L in φ.copies, (∀ z, Ω (c (N.act z A))) ∧ Equivariant (Θ.map φ.weak) fun z => φ (c (N.act z A)) := by
  obtain ⟨s, d⟩ := TopologicalSpace.exists_dense_seq Z
  have a z := N.act.mem z m
  filter_upwards [φ.eventually_forall_dom (N.act.continuous m), eventually_conjugate cl N (a 1), eventually_countable_forall.2 fun n =>
    (eventually_conjugate cl N (a (s n))).and (eventually_conjugate cl N (N.field.prod (a 1) (a (s n))))] with c dom one h
  have cont := c.emb.continuous dom (N.act.continuous m)
  have inj : Function.Injective fun z => φ (c (N.act z A)) := fun _ _ e => i ((c.emb.eq_iff (dom _) (dom _)).1 (φ.eq_iff.1 e))
  refine ⟨fun z => d.induction_on z ((Ω.closed ι).preimage cont) fun n => (h n).1.1, φ.continuous.comp cont, inj, fun M b w => ?_⟩
  obtain ⟨u, pos, e⟩ := one.2 _ M w (b 1)
  refine ⟨u, pos, fun z => d.induction_on z (isClosed_eq ((M.act w).continuous b (φ.continuous.comp cont))
    (φ.continuous.comp (cont.comp (continuous_mul_const u)))) fun n => ?_⟩
  obtain ⟨u', -, k⟩ := (h n).2.2 _ M w (by simpa only [PHom.map_prod _ (dom _) (dom _), Lax.map_prod] using M.field.prod (b 1) (b (s n)))
  simp only [PHom.map_prod _ (a _) (a _), N.act.apply_apply _ _ m, one_mul, PHom.map_prod _ (dom _) (dom _), Lax.map_prod, PHom.map_prod _ (b _) (b _)] at k e
  rw [← dist_eq_zero, dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero] at k
  rw [k.2, inj (e.symm.trans k.1)]

variable [Theory] [ThetaPeriods] [HasFrobenius] [LowTwists]

theorem mem_of_lie [HasCopies L] (k : φ.Keeps) (lie : Z.Lie) : ((Θ.map φ.weak).field ⊔ Ω.image φ.toFieldEmbedding) A := by
  obtain ⟨B, b, -, i⟩ := N.exists_primitive
  obtain ⟨Ω₁, cl₁⟩ := LowTwists.closure _ (Θ.map φ.weak).cover.toAbove
  have := φ.neBot_copies k HasCopies.swaps
  obtain ⟨c, ⟨alg, eqv⟩, mean⟩ := ((eventually_equivariant cl N b i).and (eventually_countable_forall.2 fun p : Nat.Primes =>
    eventually_mean φ Θ.primes p (N.act (Z.real (-Real.log p)) B) (N.act 1 B))).exists
  have le := cl₁.le ((cl.1.hasRoots (rich Θ.constants_le) (φ.toFieldEmbedding.toPartialFieldEmb Ω) fun _ _ _ => theta_mem).isGaloisExt (hasPackings (Theta.constants_le _)))
  have h := (equivariant_act N b i).mem_of_splitting eqv lie cl₁.1 (fun z => cl₁.le N.galExt.isGaloisExt (N.act.mem z b))
    (fun z => le (SubField.sup_right ⟨_, alg z, rfl⟩)) (funext fun p => ((integral_dist_ext φ.weak ..).trans (mean p)).symm) 1
  replace h := sup_le (c := (Θ.map φ.weak).field ⊔ Ω.image φ.toFieldEmbedding) le_sup_left
    (fieldOf_le.2 ⟨le_sup_of_le_left (Theta.constants_le _), fun z => SubField.sup_right ⟨_, alg z, rfl⟩⟩) h
  refine (N.facts.intermediate (F := _ ⊓ N.field) (le_inf le_sup_left N.le) inf_le_right m fun g k => ?_).1
  rw [N.galExt_apply, @i g 1 (by simpa [b] using k _ _ ⟨h, N.act.mem 1 b⟩), N.act.one_apply m]

end Absolute

open Galois Absolute in
theorem theorem6 [PrimeNumbers] [Theory] [ThetaPeriods] [HasFrobenius] [LowTwists] {L : Lin} [World L] [HasCopies L] (Θ : Theta L) : Statement.LargestGaloisExtensionBaseChange Θ := by
  intro Ω G _ _ _ _ _ E cl L' _ _ φ keeps K' Ω'
  replace keeps := keeps.keeps Θ.primes
  let Θ' := Θ.map φ.weak
  have eq : Θ'.field ⊔ Ω.image φ.toFieldEmbedding = Ω' :=
    (sup_le (fieldOf_le.2 ⟨le_sup_left, fun t => SubField.sup_right (F' := Ω.image φ.toFieldEmbedding) ⟨_, E.le (Θ.mem t), rfl⟩⟩) le_sup_right).antisymm
      (sup_le_sup_right Θ'.constants_le _)
  have gal : IsGaloisExt Θ'.field Ω' := eq ▸
    (cl.1.hasRoots (rich Θ.constants_le) (φ.toFieldEmbedding.toPartialFieldEmb Ω) fun _ _ _ => theta_mem).isGaloisExt (hasPackings Θ'.constants_le)
  constructor
  · obtain ⟨Ω₁, cl₁⟩ := LowTwists.closure _ Θ'.cover.toAbove
    obtain ⟨H, _, _, _, _, _, ⟨E₁⟩⟩ := cl₁.1
    suffices Ω₁ ≤ Ω' from this.antisymm (cl₁.le gal) ▸ cl₁
    refine fun ι _ X x => (Ω'.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
    obtain ⟨_, N, -, m⟩ := exists_cover_mem Θ'.cover.toAbove E₁ fun _ : Unit => x
    obtain ⟨_, -, M, lie, -, -, A, a, l⟩ := N.exists_lie (m ()) e
    exact ⟨A, eq.le (mem_of_lie cl M a keeps lie), l⟩
  obtain ⟨H, _, _, _, _, _, ⟨E₁⟩⟩ := gal
  obtain ⟨f, c, s, e⟩ := E.exists_onto E₁ (φ.toFieldEmbedding.toPartialFieldEmb Ω) (fun _ _ X _ => ⟨theta_mem, fun m =>
    φ.mem_of_above keeps HasCopies.swaps ((eventually_act Θ'.cover.toAbove m).mono fun _ => And.left)⟩) le_sup_right
  have i : Function.Injective f := (injective_iff_map_eq_one f).2 fun h k => E₁.faithful h fun _ _ X x =>
    (sup_le (c := agree (E₁ h) ((SitedFieldEmbedding.id L').toPartialFieldEmb ⊤)) (by intro _ _ _ m; exact ⟨⟨E₁.le m, trivial⟩, E₁.fixes h m⟩)
      (by rintro _ _ _ ⟨X, m, rfl⟩; exact ⟨⟨SubField.sup_right ⟨X, m, rfl⟩, trivial⟩, (e h m).trans (by rw [k, E.one_apply m]; rfl)⟩) (eq.ge x)).2
  let j := MulEquiv.ofBijective f ⟨i, s⟩
  exact ⟨⟨fun g => E₁ (j.symm g), fun _ => E₁.mem _, fun m => by simp [E₁.one_apply m], fun _ _ _ m => by simp [E₁.mul_apply _ _ m],
    fun m => (E₁.continuous m).comp (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := j.toEquiv) c), fun g h => by simpa using E₁.faithful _ h,
    E₁.fixed_iff.trans (and_congr_right' j.symm.surjective.forall)⟩, fun _ _ g X m => (e _ m).trans (congrArg (fun g => φ (E g X)) (j.apply_symm_apply g))⟩

end GaussianFoundations.Integers
