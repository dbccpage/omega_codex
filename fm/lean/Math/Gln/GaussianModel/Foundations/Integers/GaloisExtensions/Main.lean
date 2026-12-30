import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Embedding
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Descent
import Gln.GaussianModel.Foundations.Integers.Defs

noncomputable section
namespace GaussianFoundations.Integers.Twist
open Filter Topology Galois
variable {L Ω : Lin} [World L] [HasCopies L] [Tensor Ω] [Complete Ω] {Θ : Theta L} {Z : Flow} {K N : SubField Ω}

theorem exists_setting {G : Type} [Group G] [TopologicalSpace G] (T : Above Θ Z) (j : SitedFieldEmbedding L Ω) (E : GalExt K N G) (hK : Θ.field.image j = K)
    (lie : NoSmallSubgroups G) (β : ℝ → PartialFieldEmb N Ω)
    (ext : ∀ {ι : Type} [Finite ι] (t) {X : L.Sub ι}, Θ.field X → β t (j X) = j (T.act (Z.real t) X))
    (flow : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X →
      (∀ t, N (β t X)) ∧ β 0 X = X ∧ (∀ s t, β (s + t) X = β t (β s X)) ∧ ∀ t g, β t (E g X) = E g (β t X)) :
    ∃ D : Setting L N.lin G, D.ρ = E.action ∧ (∀ {ι : Type} [Finite ι] (t) (X : N.lin.Sub ι), N.incl (D.β t X) = β t (N.incl X)) ∧
      ∀ {ι : Type} [Finite ι] {X : N.lin.Sub ι}, D.ρ.fixed X → j (D.e X) = N.incl X := by
  subst hK
  obtain ⟨b, hb⟩ : ∃ b : ℝ → SitedFieldEmbedding N.lin N.lin, ∀ {ι : Type} [Finite ι] (t) (X : N.lin.Sub ι), N.incl (b t X) = β t (N.incl X) :=
    ⟨fun t => (N.toLin.comp (β t) fun _ _ _ h => (flow h).1 t).toSitedFieldEmbedding, fun t X => N.incl_toLin ((flow (N.incl_mem X)).1 t)⟩
  have fixed {ι : Type} [Finite ι] {X : N.lin.Sub ι} : E.action.fixed X ↔ ∃ Y, Θ.field Y ∧ j Y = N.incl X := by rw [E.fixed_action]; rfl
  let e := (inverse (j.toPartialFieldEmb Θ.field)).comp (N.incl.toPartialFieldEmb E.action.fixed) fun _ _ _ => fixed.1
  have he {ι : Type} [Finite ι] {X : N.lin.Sub ι} {Y} (y : Θ.field Y) (h : j Y = N.incl X) : e X = Y :=
    (congrArg (inverse (j.toPartialFieldEmb Θ.field) ·) h.symm).trans (inverse_apply _ y)
  have he' {ι : Type} [Finite ι] {X : N.lin.Sub ι} {Y} (y : Θ.field Y) (h : j Y = N.incl X) (t) : e (b t X) = T.act (Z.real t) Y :=
    he (T.apply_mem _ y) (by rw [hb, ← h, ext t y])
  have up {ι : Type} [Finite ι] {Y : L.Sub ι} (y : Θ.field Y) : ∃ X, j Y = N.incl X := (N.exists_incl (E.le ⟨Y, y, rfl⟩)).imp fun _ => .symm
  have f {ι : Type} [Finite ι] (X : N.lin.Sub ι) := flow (N.incl_mem X)
  refine ⟨{
    ρ := E.action, faithful := E.faithful_action, lie, β := b, e, swaps := HasCopies.swaps
    β_zero X := N.incl.eq_iff.1 (by rw [hb, (f X).2.1])
    β_β s t X := N.incl.eq_iff.1 (by simp only [hb, (f X).2.2.1])
    comm t g X := N.incl.eq_iff.1 (by simp only [hb, E.incl_action, (f X).2.2.2])
    const _ _ Y n := (up (Θ.constants_le n)).imp fun X h => ⟨fixed.2 ⟨Y, Θ.constants_le n, h⟩, he (Θ.constants_le n) h⟩
    β_const t X x n := ?_
    generated F h _ _ X x := ?_ }, rfl, hb, fun x => let ⟨_, y, h⟩ := fixed.1 x; (congrArg (j ·) (he y h)).trans h⟩
  all_goals obtain ⟨Y, y, eq⟩ := fixed.1 x
  · exact N.incl.eq_iff.1 (by rw [hb, ← eq, ext t y, T.act.const _ (he y eq ▸ n)])
  have gen {ι : Type} [Finite ι] {Y : L.Sub ι} (y : Θ.field Y) (C)
      (l : ∀ t, Bdl (T.act (Z.real t) Y) ∧ ht (T.act (Z.real t) Y) ≤ C * Real.exp t) : (F.image N.incl).preimage j Y :=
    (up y).imp fun X eq => ⟨h X C ⟨fixed.2 ⟨Y, y, eq⟩, fun t => he' y eq t ▸ l t⟩, eq.symm⟩
  obtain ⟨C, c⟩ := Θ.ht_le
  have : Θ.field ≤ (F.image N.incl).preimage j := fieldOf_le.2
    ⟨fun _ _ _ n => gen (Θ.constants_le n) 0 fun _ => by rw [T.act.const _ n, zero_mul]; exact neutral_iff_le.1 n,
      fun s => gen (Θ.mem s) (C * Real.exp s) fun t => by simpa [T.act_theta, mul_assoc, Real.exp_add] using c (s + t)⟩
  simpa [eq] using this y

variable [Theory] [HasLimits] [HasRoots]

theorem le_range (T : Above Θ Z) (j : SitedFieldEmbedding L Ω) (h : IsGaloisExt (Θ.field.image j) N) : N ≤ j.range := fun _ _ B b =>
  j.range.closed.of_dist fun ε hε => by
    obtain ⟨_, _, _, _, _, _, ⟨E₀⟩⟩ := h
    have r := (rich Θ.constants_le).image j
    obtain ⟨G, _, _, _, _, _, F, E, lie, -, -, -, A, a, d⟩ := exists_lie_near E₀ r b hε
    obtain ⟨α, hα⟩ : ∃ α : ℝ → PartialFieldEmb (Θ.field.image j) Ω,
        ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Θ.field X → ∀ t, α t (j X) = j (T.act (Z.real t) X) :=
      ⟨fun t => j.compPartialFieldEmb ((T.act (Z.real t)).comp (inverse (j.toPartialFieldEmb Θ.field)) fun _ _ _ x => T.le ((j.toPartialFieldEmb Θ.field).symm_mem x)),
        fun x t => congrArg (fun X => j (T.act _ X)) (inverse_apply (j.toPartialFieldEmb Θ.field) x)⟩
    obtain ⟨β, ext, flow⟩ := ((Theory.out Ω).facts E r).flow α <| by
      rintro ι _ _ ⟨X, x : Θ.field X, rfl⟩
      simp only [hα x, hα (T.apply_mem _ x)]
      exact ⟨fun t => ⟨_, T.apply_mem _ x, rfl⟩, by simp [T.le x], by simp [T.le x, Z.real_add],
        j.continuous.comp ((T.act.continuous (T.le x)).comp Z.continuous_real)⟩
    obtain ⟨D, -, -, he⟩ := exists_setting T j E rfl lie β (fun t _ x => (ext t ⟨_, x, rfl⟩).trans (hα x t))
      fun x => let ⟨a, b, c, _, d⟩ := flow x; ⟨a, b, c, d⟩
    obtain ⟨L', _, φ, i, k, s, hi, -⟩ := D.exists_embedding
    obtain ⟨τ, hτ⟩ := descend D.galExt D.rich D.e φ k s i hi
    obtain ⟨g, e⟩ := D.conjugate (j.compPartialFieldEmb τ) (F.incl.toPartialFieldEmb ⊤) fun x => by simp [hτ x, he x]
    obtain ⟨A, rfl⟩ := F.exists_incl a
    exact ⟨_, ⟨_, trivial, (e A).symm⟩, d⟩

omit [HasCopies L] [Theory] [HasLimits] [HasRoots] in
theorem isGaloisExt_preimage {K : SubField L} {j : SitedFieldEmbedding L Ω} (h : IsGaloisExt (K.image j) N) (l : N ≤ j.range) : IsGaloisExt K (N.preimage j) := by
  have inv {ι : Type} [Finite ι] (X : L.Sub ι) : inverse (j.toPartialFieldEmb ⊤) (j X) = X := inverse_apply (j.toPartialFieldEmb ⊤) trivial
  have (F : SubField Ω) (l : F ≤ j.range) : ((inverse (j.toPartialFieldEmb ⊤)).restrict l).range = F.preimage j := SubField.ext fun _ _ X =>
    ⟨by rintro ⟨Y, y, rfl⟩; obtain ⟨X, -, rfl⟩ := l y; exact (congrArg (fun X => F (j X)) (inv X)).mpr y, fun x => ⟨_, x, inv X⟩⟩
  rw [← this N l, ← K.preimage_image j, ← this _ (h.le.trans l)]
  exact h.map ((inverse (j.toPartialFieldEmb ⊤)).restrict l)

theorem exists_closure (T : Above Θ Z) : ∃ N, IsClosure Θ.field N := by
  obtain ⟨Ω, _, _, j, N, g, max⟩ := (Theory.out L).exists_closure (rich Θ.constants_le)
  refine ⟨_, isGaloisExt_preimage g (le_range T j g), fun Ω' _ _ j' N' g' ι _ Y y => ?_⟩
  obtain ⟨X, -, rfl⟩ := le_range T j' g' y
  simpa using max Ω (.id Ω) _ (((isGaloisExt_preimage g' (le_range T j' g')).image j).image _) ⟨_, ⟨X, y, rfl⟩, rfl⟩

theorem exists_finiteHeight (N : Cover Θ Z) {ι : Type} [Finite ι] {B : L.Sub ι} {ε : ℝ} (b : N.field B) (hε : 0 < ε) :
    ∃ A, N.field A ∧ dist B A < ε ∧ FiniteHeight fun u => N.act u A := by
  obtain ⟨G, _, _, _, _, π, F, E, lie, onto, mem, quot, B', b', d⟩ := exists_lie_near N.galExt (rich Θ.constants_le) b (half_pos hε)
  simp only [Cover.galExt_apply] at mem quot
  have le : F ≤ N.field := fun _ _ _ x => (mem.1 x).1
  have comm {ι : Type} [Finite ι] {X : L.Sub ι} (x : F X) (t u) : N.act u (N.act (Z.real t) X) = N.act (Z.real t) (N.act u X) := by
    simp only [N.act.apply_apply _ _ (le x), Z.real_comm]
  have stable {ι : Type} [Finite ι] {X : L.Sub ι} (x : F X) (t) : F (N.act (Z.real t) X) :=
    mem.2 ⟨N.act.mem _ (le x), fun g k => by rw [comm x, (mem.1 x).2 g k]⟩
  obtain ⟨D, hρ, hβ, he⟩ := exists_setting N.toAbove (.id L) E (SubField.ext (by simp)) lie (fun t => (N.act (Z.real t)).restrict le) (fun _ _ _ => rfl)
    fun x => ⟨stable x, by simp [le x], by simp [le x, Z.real_add], fun t => onto.forall.2 fun g => by
      simp only [PartialFieldEmb.restrict_apply, quot g x, quot g (stable x t), comm x]⟩
  obtain ⟨L', _, φ, i, -, -, hi, dense⟩ := D.exists_embedding
  obtain ⟨g, e⟩ := D.conjugate (i.toPartialFieldEmb ⊤) ((φ.toFieldEmbedding.comp F.incl).toPartialFieldEmb ⊤) fun x => ((hi x).trans (congrArg (φ ·) (he x))).symm
  obtain ⟨B', rfl⟩ := F.exists_incl b'
  obtain ⟨A, C, d', h⟩ := dense B' _ (half_pos hε)
  have a := F.incl_mem A
  refine ⟨_, le a, by linarith [dist_triangle B (F.incl B') (F.incl A), F.incl.dist_eq B' A], C, fun u => ?_⟩
  let k := π ⟨Z.phase u, by simp⟩
  have : i (D.β (Z.pos u) (D.ρ (k * g) A)) = φ (N.act u (F.incl A)) := by
    rw [D.ρ.mul_apply, ← D.comm]
    refine (e _).symm.trans (congrArg (φ ·) ?_)
    rw [hβ, hρ, E.incl_action, quot _ a, PartialFieldEmb.restrict_apply, N.act.apply_apply _ _ (le a), ← Z.real_comm, Z.real_mul_phase]
  obtain ⟨b, l⟩ := this ▸ h (Z.pos u) (k * g)
  exact ⟨φ.bdl_iff.1 b, (φ.ht_eq (φ.bdl_iff.1 b)).ge.trans l⟩

instance : LowTwists := ⟨fun _ => exists_closure, fun N _ _ => exists_finiteHeight N⟩

end GaussianFoundations.Integers.Twist
