import Gln.GaussianModel.Foundations.Integers.Covers
import Gln.GaussianModel.Foundations.Integers.Codes
import Gln.GaussianModel.Foundations.Integers.ThetaCode
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Galois.Quotient
import Gln.GaussianModel.Foundations.Galois.Conjugate

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Set
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow} {ι : Type} [Finite ι] {K F M Ω : SubField L} {X : L.Sub ι}

theorem le_closure_of_galois (cl : IsClosure K Ω) (h : IsGaloisExt K F) : F ≤ Ω := fun _ _ X m => by
  simpa using cl.2 L (.id L) _ (h.image (.id L)) ⟨X, m, rfl⟩

theorem Cover.isGaloisExt (N : Cover Θ Z) : IsGaloisExt Θ.field N.field := ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨N.galExt⟩⟩

namespace Acts
variable (ρ : Acts Z F)

def action : Action Z.ker F.lin where
  toFun g := (F.toLin.comp (ρ g) fun _ _ _ => ρ.mem g).toSitedFieldEmbedding
  one_apply := by simp
  mul_apply := by simp
  continuous X := F.toLin.continuous (fun _ => ρ.mem _ (F.incl_mem X)) ((ρ.continuous (F.incl_mem X)).comp continuous_subtype_val)

theorem incl_action (g) (X : F.lin.Sub ι) : F.incl (ρ.action g X) = ρ g (F.incl X) := F.incl_toLin (ρ.mem _ (F.incl_mem X))

theorem fixed_action : ρ.action.fixed = ρ.fixed.preimage F.incl := by
  ext; simp only [Action.fixed_apply, ← F.incl.eq_iff, incl_action]; simp [fixed_apply]

theorem isGaloisExt : IsGaloisExt ρ.fixed F := isGaloisExt_iff.2 ⟨ρ.fixed_le, ρ.fixed_action ▸ ρ.action.isGalois⟩

theorem neutral_of_fixed (h : ρ.fixed ≤ constants L) (m : F X) (cheap : SubspaceFamilyCondition (ρ · X)) : Neutral X := cheap.neutral fun ε e t => by
  obtain ⟨g, k⟩ := ρ.action.conjugate F.incl.toPoint (ρ (Z.real t)).toSitedFieldEmbedding.toPoint fun _ _ _ m => ρ.const _ (h (ρ.fixed_action.le m))
  have := k (F.toLin (ρ g.1⁻¹ X))
  simp [incl_action, m] at this
  exact ⟨g.1⁻¹ * Z.real t, by simp [Z.mem_ker.1 g.2], by simp [this, e.le]⟩

end Acts

variable [Theory] [HasCopies L]

theorem Cover.flow_eq [Finite Z.ker] (N : Cover Θ Z) (F : Above Θ .line) (le : F.field ≤ N.field) (m : F.field X) (t) :
    F.act t X = N.act (Z.ofLine t) X := by
  let σ (t : Flow.line) := (N.act (Z.ofLine t)⁻¹).comp (F.act t) fun _ _ _ m => le (F.act.mem t m)
  let H : Subgroup Z.ker := N.galExt.action.fixing (F.field.preimage N.field.incl)
  have mem {g} : g ∈ H ↔ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F.field X → N.galExt g X = X :=
    ⟨fun h _ _ X m => by obtain ⟨X, rfl⟩ := N.field.exists_incl (le m); rw [← N.galExt.incl_action, h m],
      fun h _ _ X m => N.field.incl.eq_iff.1 ((N.galExt.incl_action ..).trans (h _ _ m))⟩
  have e : fixedBy N.galExt H = F.field := SubField.ext fun _ _ X => (fixedBy_apply ..).trans
    ⟨fun h => N.facts.intermediate F.le le h.1 fun g k => h.2 g (mem.2 k), fun m => ⟨le m, fun _ h => mem.1 h _ _ m⟩⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (N.galExt.action.isClosed_fixing _).isCompact
  have conj t : σ t X ∈ range (N.galExt · X) := by
    obtain ⟨Ω, _, _, j, τ, ext⟩ := (Integers.facts (e ▸ subExt N.galExt H) F.act.constants_le).extend (σ t)
    obtain ⟨g, k⟩ := N.galExt.conjugate (j.toPartialFieldEmb _) τ fun _ _ Y y => by
      rw [ext (F.le y)]; simp [σ, F.apply_eq N.toAbove (Z.pos_real _).symm y, N.le y]
    exact ⟨g, j.eq_iff.1 ((k (le m)).symm.trans (ext m))⟩
  have c : Continuous (σ · X) := continuous_iff_continuousAt.2 fun s =>
    (((N.act.continuous (le (F.act.mem s m))).comp (map_continuous Z.ofLine).inv).tendsto s).congr_dist (by
      simpa [σ, le (F.act.mem _ m)] using (tendsto_const_nhds (x := F.act s X)).dist ((F.act.continuous m).tendsto s))
  have : σ t X = σ 1 X := (isPreconnected_univ (α := ℝ)).constant_of_mapsTo (finite_range _).isDiscrete c.continuousOn (fun t _ => conj t) trivial trivial
  simpa [σ, le (F.act.mem t m), m, le m] using congrArg (N.act (Z.ofLine t) ·) this

variable [PrimeNumbers] (cl : IsClosure Θ.field Ω)
include cl

theorem isClosure_of_le (l : Θ.field ≤ F) (l' : F ≤ Ω) : IsClosure F Ω :=
  ((Theory.out L).isClosure_iff (rich Θ.constants_le) ⟨l, L, _, inferInstance, .id L, _, cl.1.image _, (SubField.gc _).monotone_l l'⟩).2 cl

theorem FiniteOver.exists_cover (h : FiniteOver Θ.field F) : ∃ (Z : Flow) (N : Cover Θ Z), Finite Z.ker ∧ F ≤ N.field := by
  obtain ⟨Ω', _, _, j, N, G, _, _, _, _, ⟨E⟩, le⟩ := h
  have sub := cl.2 _ j N ⟨G, _, _, inferInstance, inferInstance, inferInstance, ⟨E⟩⟩
  obtain ⟨i, e⟩ := j.exists_lift N.incl fun _ _ X => (sub (N.incl_mem X)).imp fun _ => .imp_left fun _ => trivial
  let σ := i.compPartialFieldEmb N.toLin
  have inv {ι : Type} [Finite ι] {X : L.Sub ι} (m : N (j X)) : σ (j X) = X := j.eq_iff.1 ((e _).trans (N.incl_toLin m))
  obtain ⟨E', -⟩ := E.exists_map σ (F' := Θ.field) (SubField.ext fun _ _ X => ⟨by
    rintro ⟨_, ⟨X, m, rfl⟩, rfl⟩; exact (congrArg (Θ.field ·) (inv (E.le ⟨X, m, rfl⟩))).mpr m, fun m => ⟨_, ⟨X, m, rfl⟩, inv (E.le ⟨X, m, rfl⟩)⟩⟩) rfl
  obtain ⟨M, e, -⟩ := Integers.exists_cover Θ.cover.toAbove E'
  exact ⟨_, M, .of_injective (fun g => Flow.snd G g.1) fun a b h => Subtype.ext (Flow.prod_ext (Eq.trans a.2 (Eq.symm b.2)) h),
    e ▸ fun _ _ X m => ⟨_, le ⟨X, m, rfl⟩, inv (le ⟨X, m, rfl⟩)⟩⟩

variable [Rigidity]

theorem exists_translation (τ : PartialFieldEmb Θ.field L) (const : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) (m : ∀ t, Ω (τ (Θ.A t))) :
    ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨Z, N, -, h⟩ := exists_cover_mem Θ.cover.toAbove E fun q : ℚ => m q
  exact Rigidity.out N τ const fun t => Rat.denseRange_cast.induction_on t ((N.field.closed _).preimage (τ.continuous Θ.mem Θ.uniformContinuous.continuous)) h

theorem compact_fixes {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (σ : G → PartialFieldEmb F L) (le : Θ.field ≤ F)
    (const : ∀ g (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → σ g X = X) (m : ∀ g t, Ω (σ g (Θ.A t)))
    (mul : ∀ g h, σ (g * h) (Θ.A 0) = σ h (σ g (Θ.A 0))) (c : Continuous (σ · (Θ.A 0))) (g t) : σ g (Θ.A t) = Θ.A t := by
  choose s e using fun g => exists_translation cl ((σ g).restrict le) (const g) (m g)
  simp only [PartialFieldEmb.restrict_apply] at e
  simp only [e, zero_add] at c mul
  have inj := Θ.cover.injective_theta
  let f : G →* Flow.line := .mk' (fun g => Flow.line.real (s g)) fun g h => inj (mul g h)
  suffices s g = 0 by simp [e, this]
  by_contra ne
  have low (t : ℝ) : ∃ h, s h ≤ t := by
    obtain ⟨n, l⟩ := exists_nat_ge (-t / |s g|)
    rw [div_le_iff₀ (abs_pos.2 ne)] at l
    have pow (k : ℤ) : s (g ^ k) = k * s g := (congrArg Flow.line.pos (map_zpow f g k)).trans (Flow.line.pos_zpow ..)
    obtain h | h := abs_choice (s g) <;> rw [h] at l
    exacts [⟨g ^ (-n : ℤ), by rw [pow]; push_cast; linarith⟩, ⟨g ^ (n : ℤ), by rw [pow]; push_cast; linarith⟩]
  choose h low using low
  obtain ⟨k, -, cluster⟩ := isCompact_univ.exists_mapClusterPt (f := atBot) (u := h) (by simp)
  have n : Neutral (Θ.A (s k)) := (FiniteHeight.auxCondition_of_finiteHeight (A := Θ.code.A) Θ.ht_le).neutral fun ε p t => by
    obtain ⟨u, near, l⟩ := ((cluster.frequently (Metric.tendsto_nhds.1 (c.tendsto k) ε p)).and_eventually (eventually_le_atBot t)).exists
    exact ⟨f (h u), (low u).trans l, near.le⟩
  exact ne (by simpa using inj ((e g _).symm.trans (const g _ _ n)))

theorem Cover.theta_le [RationalDivisors] [FinitenessCriterion] [Finite Z.ker] (N : Cover Θ Z) (lt : constants L < F) (le : F ≤ N.field)
    (flow : ∀ (ι : Type) [Finite ι] (t) (X : L.Sub ι), F X → F (N.act (Z.real t) X)) : Θ.field ≤ F := by
  obtain ⟨a, b⟩ := RationalDivisors.out N lt le flow
  obtain ⟨⟨G, _, _, _, _, _, ⟨E⟩⟩, -⟩ := ((Theory.out L).isClosure_iff (rich lt.le)
    ((FinitenessCriterion.out le (hasPackings lt.le) (rich N.act.constants_le).swaps a b).isAlgebraicExt le)).1
    (isClosure_of_le cl N.le (le_closure_of_galois cl N.isGaloisExt))
  have m t := cl.1.le (Θ.mem t)
  exact fieldOf_le.2 ⟨lt.le, fun t => E.fixed_iff.2 ⟨m t, fun g => compact_fixes cl E.toFun cl.1.le (fun g _ _ _ n => (E.fixed_iff.1 (lt.le n)).2 g)
    (fun g t => E.mem g (m t)) (fun g h => E.mul_apply g h (m 0)) (E.continuous (m 0)) g t⟩⟩

end GaussianFoundations.Integers
