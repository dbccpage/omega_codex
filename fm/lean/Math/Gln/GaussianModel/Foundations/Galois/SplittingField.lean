import Gln.GaussianModel.Foundations.Galois.Polynomials
import Gln.GaussianModel.Foundations.Galois.AutomorphismGroup
import Gln.GaussianModel.Foundations.Classes.Extension

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set MeasureTheory
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {K N : SubField Ω}

def SubField.ofClass (P : Class L) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) : SubField L :=
  ⟨P.closure, P.closed_closure, fun g _ x => map_mem_closure (perm g).continuous x fun _ => h g⟩

theorem exists_finite_label {T : Type} [Fintype T] [TopologicalSpace T] [MeasurableSpace T] [DiscreteMeasurableSpace T] (Q : T → Ω.Sub Unit)
    (top : Finset.univ.sup Q = ⊤) (sum : ∑ t, rk (Q t) = 1) (n : ∀ t, Q t ≠ ⊥) : ∃ u : Label Ω T, u.law.IsOpenPosMeasure ∧ ∀ t, u {t} = Q t :=
  (Label.exists_of_finite Q top sum).imp fun u e => ⟨⟨fun _ _ ⟨t, m⟩ z =>
    n t ((e t).symm.trans ((u.eq_bot_iff .of_discrete).2 (measure_mono_null (singleton_subset_iff.2 m) z)))⟩, e⟩

variable [Complete Ω]

theorem exists_partialFieldEmbedding (m : Matching L Ω) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι} {Y}, m.Rel X Y → m.Rel (perm g X) (perm g Y)) :
    ∃ (F : SubField L) (σ : PartialFieldEmb F Ω), ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {Y}, m.Rel X Y → F X ∧ σ X = Y := by
  obtain ⟨φ, e⟩ := m.exists_pEmb le_rfl
  have e' {ι : Type} [Finite ι] {X : L.Sub ι} {Y} (r : m.Rel X Y) := (φ.closure_apply ⟨Y, r⟩).trans (e r)
  let F := SubField.ofClass m.dom fun g _ ⟨_, r⟩ => ⟨_, h g r⟩
  refine ⟨F, ⟨φ.closure, fun {ι} _ g X x => ?_⟩, fun r => ⟨m.dom.le_closure ⟨_, r⟩, e' r⟩⟩
  exact EqOn.of_subset_closure (s := {X : L.Sub ι | m.dom X}) (f := fun X => φ.closure (perm g X)) (g := fun X => perm g (φ.closure X))
    (fun X ⟨Y, r⟩ => by simp only [e' r, e' (h g r)]) (φ.closure.continuousOn.comp (perm g).continuous.continuousOn fun _ => F.perm_mem g)
    ((perm g).continuous.comp_continuousOn φ.closure.continuousOn) subset_closure (fun _ => id) x

section
variable {J : Type*} {α : J → Type} [∀ j, Finite (α j)] (R : ∀ j, Set (Ω.Sub (α j))) (a : ∀ j, Ω.Sub (α j))

structure Substitution extends FullSupportLabelSampler Ω where
  x : T → ∀ j, Ω.Sub (α j)
  continuous : Continuous x
  self : a ∈ range x
  mem (t j) : x t j ∈ R j

variable (K) in
def substitutions : Filter (Substitution R a) := ⨅ j, 𝓟 {q | Rational K q.label (q.x · j)}

variable {R a}

theorem substitutions_neBot (h : ∀ j, K.IsRoots (R j)) (m : ∀ j, a j ∈ R j) : (substitutions K R a).NeBot := by
  classical
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {s} f => ?_
  induction s, f using Set.Finite.induction_on with
  | empty =>
    obtain ⟨u, full, -⟩ := exists_finite_label (fun _ : Unit => (⊤ : Ω.Sub Unit)) (by simp) (by simp) fun _ => ne_of_apply_ne rk (by simp)
    exact ⟨⟨⟨u, full⟩, fun _ => a, continuous_const, ⟨(), rfl⟩, fun _ => m⟩, by simp⟩
  | @insert j s n _ ih =>
    obtain ⟨q, old⟩ := ih; obtain ⟨p, A, c, -, r, e⟩ := h j
    obtain ⟨S, cS, o⟩ := q.label.exists_on; obtain ⟨U, cU, o'⟩ := p.label.exists_on
    obtain ⟨g, d⟩ := Site.exists_disjoint cU cS
    obtain ⟨t, ht⟩ := q.self; obtain ⟨t', ht'⟩ := e ▸ m j
    let w := q.label.prod (p.label.image (perm g)) fun V V' => On.indep (o V) (o'.copy g V') d
    refine ⟨⟨⟨w, by rw [Label.law_prod, Label.law_image]; infer_instance⟩, fun t => Function.update (q.x t.1) j (A t.2),
      q.continuous.fst'.update j c.snd', ⟨(t, t'), by simp [ht, ht']⟩, fun t i => ?_⟩, mem_iInter₂.2 fun i k => ?_⟩ <;> obtain rfl | ne := eq_or_ne i j
    · simp [← e]
    · simp [ne, q.mem]
    · simpa using Rational.of_map (w := w) (m := measurable_snd) (by rw [Label.prod_snd]; exact r.copy g)
    · simpa [ne] using Rational.of_map (w := w) (m := measurable_fst) (by rw [Label.prod_fst]; exact mem_iInter₂.1 old i (k.resolve_left ne))

variable (K R a) in
structure IsExpression (E : (∀ j, Ω.Sub (α j)) → Ω.Sub ι) : Prop where
  continuous : Continuous E
  rational : ∀ᶠ q in substitutions K R a, Rational K q.label fun t => E (q.x t)

namespace IsExpression
variable {E E' : (∀ j, Ω.Sub (α j)) → Ω.Sub ι}

omit [Complete Ω] in
theorem coord (j) : IsExpression K R a (· j) := ⟨continuous_apply j, mem_iInf_of_mem j (mem_principal_self _)⟩
theorem const {X : Ω.Sub ι} (x : K X) : IsExpression K R a fun _ => X := ⟨continuous_const, .of_forall fun _ => .const x⟩

variable (h : IsExpression K R a E)
include h

theorem inf (k : IsExpression K R a E') : IsExpression K R a fun x => E x ⊓ E' x := ⟨h.1.inf k.1, (h.2.and k.2).mono fun _ r => r.1.inf r.2⟩
theorem map (f : Mat ι κ) : IsExpression K R a fun x => (E x).map f := ⟨(continuous_map f).comp h.1, h.2.mono fun _ => .map f⟩
theorem comap (f : Mat κ ι) : IsExpression K R a fun x => (E x).comap f := ⟨(continuous_comap f).comp h.1, h.2.mono fun _ => .comap f⟩
theorem copy (g) : IsExpression K R a fun x => perm g (E x) := ⟨(perm g).continuous.comp h.1, h.2.mono fun _ => .perm g⟩

theorem sup (k : IsExpression K R a E') : IsExpression K R a fun x => E x ⊔ E' x := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _

end IsExpression

theorem exists_partialFieldEmbedding_of_le {x : ∀ j, Ω.Sub (α j)} (r : ∀ j, rk (x j) = rk (a j))
    (le : ∀ {ι : Type} [Finite ι] {E : _ → Ω.Sub ι}, IsExpression K R a E → rk (E a) ≤ rk (E x)) :
    ∃ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F ∧ (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) ∧
      ∀ j, σ (a j) = x j := by
  let m : Matching Ω Ω := by
    refine ⟨fun X Y => ∃ E, IsExpression K R a E ∧ E a = X ∧ E x = Y ∧ rk Y ≤ rk X, ⟨_, .const K.top, rfl, rfl, le_rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ _ _ ⟨E, h, rfl, rfl, l⟩ ⟨E', k, rfl, rfl, l'⟩
      exact ⟨_, h.inf k, rfl, rfl, by linarith [le (h.sup k), rk_sup_add_inf (E a) (E' a), rk_sup_add_inf (E x) (E' x)]⟩
    · rintro _ _ _ _ f _ _ ⟨E, h, rfl, rfl, l⟩
      exact ⟨_, h.map f, rfl, rfl, by linarith [le (h.inf (.const (K.comap (f := f) K.bot))), rk_exact f (E a), rk_exact f (E x)]⟩
    · rintro _ _ _ _ f _ _ ⟨E, h, rfl, rfl, l⟩
      exact ⟨_, h.comap f, rfl, rfl, by simp only [rk_comap, exc]; linarith [le (.sup (.const (K.map (f := f) K.top)) h)]⟩
    · rintro _ _ _ _ ⟨E, h, rfl, rfl, l⟩; exact l.antisymm (le h)
  obtain ⟨F, σ, e⟩ := exists_partialFieldEmbedding m (by rintro _ _ g _ _ ⟨E, h, rfl, rfl, l⟩; exact ⟨_, h.copy g, by simpa⟩)
  have k (ι : Type) [Finite ι] (X : Ω.Sub ι) (x : K X) := e ⟨_, .const x, rfl, rfl, le_rfl⟩
  have g j := e ⟨_, .coord j, rfl, rfl, (r j).le⟩
  exact ⟨F, σ, sup_le (fun ι _ X x => (k ι X x).1) (iSup_le fun j => SubField.single_le.2 (g j).1), fun ι _ X x => (k ι X x).2, fun j => (g j).2⟩

variable (R) in
theorem exists_expression {B : Ω.Sub ι} (b : (K ⊔ ⨆ j, .single (a j) : SubField Ω) B) {ε : ℝ} (e0 : 0 < ε) :
    ∃ E, IsExpression K R a E ∧ dist (E a) B < ε ∧ ∀ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F →
      (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) → F (E a) ∧ σ (E a) = E fun j => σ (a j) := by
  let p {ι : Type} [Finite ι] (X : Ω.Sub ι) := ∃ E, IsExpression K R a E ∧ E a = X ∧ ∀ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F →
    (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) → F X ∧ σ X = E fun j => σ (a j)
  have const ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : K X) : p X := ⟨_, .const x, rfl, fun _ _ l f => ⟨l (SubField.sup_left x), f ι X x⟩⟩
  let P : Class Ω := ⟨p, const K.top,
    fun ⟨_, h, e, q⟩ ⟨_, h', e', q'⟩ => ⟨_, h.inf h', by rw [e, e'], fun F σ l f => by simp [q F σ l f, q' F σ l f, F.inf]⟩,
    fun {_ _ _ _ m _} ⟨_, h, e, q⟩ => ⟨_, h.map m, by rw [e], fun F σ l f => by simp [q F σ l f, F.map]⟩,
    fun {_ _ _ _ m _} ⟨_, h, e, q⟩ => ⟨_, h.comap m, by rw [e], fun F σ l f => by simp [q F σ l f, F.comap]⟩⟩
  have : K ⊔ ⨆ j, .single (a j) ≤ .ofClass P fun g _ ⟨_, h, e, q⟩ => ⟨_, h.copy g, by rw [e], fun F σ l f => by simp [q F σ l f, σ.map_perm]⟩ :=
    sup_le (fun _ _ _ x => P.le_closure (const x)) (iSup_le fun j => SubField.single_le.2 (P.le_closure
      ⟨_, .coord j, rfl, fun _ _ l _ => ⟨l (SubField.sup_right (SubField.mem_iSup j (by simp))), rfl⟩⟩))
  obtain ⟨_, ⟨E, h, rfl, q⟩, d⟩ := Class.closure_iff.1 (this b) ε e0
  exact ⟨E, h, by rwa [dist_comm], q⟩

theorem mem_of_invariant (pack : K.HasPackings) (h : ∀ j, K.IsRoots (R j)) (m : ∀ j, a j ∈ R j) {B : Ω.Sub ι}
    (b : (K ⊔ ⨆ j, .single (a j) : SubField Ω) B) (inv : ∀ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F →
      (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) → σ B = B) : K B := by
  refine K.closed.of_dist fun ε e0 => ?_
  obtain ⟨E, ex, near, subst⟩ := exists_expression R b (half_pos e0)
  let 𝒪 := {O // IsOpen O ∧ a ∈ O ∧ ∀ᶠ q in substitutions K R a, K (q.label (q.x ⁻¹' O))}
  have : Nonempty 𝒪 := ⟨univ, by simp⟩
  obtain ⟨⟨O, op, self, ev⟩, miss⟩ := ((isCompact_univ_pi fun j => (h j).isCompact).inter_right
    (isClosed_le (continuous_const (y := ε / 2)) (ex.1.dist (continuous_const (y := B))))).elim_directed_family_closed (fun O : 𝒪 => closure O.1)
    (fun _ => isClosed_closure) (by
      refine disjoint_left.2 fun x ⟨r, far⟩ cl => ?_
      obtain ⟨F, σ, l, f, e⟩ := exists_partialFieldEmbedding_of_le (K := K) (R := R) (a := a) (x := x)
        (fun j => let ⟨_, _, _, c, _, e⟩ := h j; let ⟨t, p⟩ := e.ge (r j trivial); let ⟨t', q⟩ := e.ge (m j); p ▸ q ▸ c t t')
        fun k => le_of_forall_lt_imp_le_of_dense fun s l => closure_lt_subset_le continuous_const (continuous_rk.comp k.1)
          (mem_iInter.1 cl ⟨_, isOpen_lt continuous_const (continuous_rk.comp k.1), l, k.2.mono fun _ r => r.event pack s⟩)
      obtain ⟨y, q⟩ := subst F σ l f
      rw [← σ.dist_eq y (l b), q, inv F σ l f, funext e] at near
      exact near.not_ge far)
    fun ⟨O, o, s, e⟩ ⟨O', o', s', e'⟩ => ⟨⟨O ∩ O', o.inter o', ⟨s, s'⟩, (e.and e').mono fun q k => by
      rw [preimage_inter, q.label.inter (o.preimage q.continuous).measurableSet (o'.preimage q.continuous).measurableSet]; exact K.inf k.1 k.2⟩,
      closure_mono inter_subset_left, closure_mono inter_subset_right⟩
  have := substitutions_neBot h m
  obtain ⟨q, r, k⟩ := (ex.2.and ev).exists
  replace op := op.preimage q.continuous
  exact r.condition op.measurableSet k (op.measure_ne_zero _ (q.self.imp fun _ e => by rwa [mem_preimage, e]))
    (fun t o => le_of_not_ge fun far => disjoint_left.1 miss ⟨fun j _ => q.mem t j, far⟩ (subset_closure o)) (half_lt_self e0)

end

def SubField.Splits (K N : SubField Ω) : Prop :=
  K ≤ N ∧ ∀ F, K ≤ F → (∀ ⦃ι : Type⦄ [Finite ι] ⦃R : Set (Ω.Sub ι)⦄, K.IsRoots R → (∀ X ∈ R, N X) → ∀ X ∈ R, F X) → N ≤ F

theorem SubField.Splits.isGaloisExt (h : K.Splits N) (pack : K.HasPackings) : IsGaloisExt K N := by
  obtain ⟨l, gen⟩ := h
  obtain ⟨G, _, _, _, _, ρ, le, all⟩ := exists_compact_action (K.preimage N.incl) fun F k c ι _ X _ => by
    refine (preimage_image (F := F) N.incl).le (gen (F.image N.incl) (fun _ _ X x => ⟨N.toLin X, k (by simpa [l x]), by simp [l x]⟩)
      (fun ι _ R r n X x => ?_) (N.incl_mem X))
    obtain ⟨X, rfl⟩ := N.exists_incl (n X x)
    refine ⟨X, c ι X _ (N.incl.isometry.isClosedEmbedding.isCompact_preimage r.isCompact) fun σ f => ?_, rfl⟩
    simpa using r.apply_mem pack l ((N.incl.comp σ).compPartialFieldEmb N.toLin)
      (fun _ _ Y y => (congrArg (N.incl ·) (f (X := N.toLin Y) (by simpa [l y]))).trans (N.incl_toLin (l y))) x (N.incl_mem X)
  refine isGaloisExt_iff.2 ⟨l, (le.antisymm fun ι _ B b => ?_) ▸ ρ.isGalois⟩
  let J := {p : Σ e : BundledSubspace Ω, Set (Ω.Sub e.ι) // K.IsRoots p.2 ∧ p.1.val ∈ p.2}
  have big : N ≤ K ⊔ ⨆ j : J, .single j.1.1.val :=
    gen _ le_sup_left fun _ _ R r _ X x => sup_right (mem_iSup (⟨⟨⟨X⟩, R⟩, r, x⟩ : J) (single_self X))
  refine mem_of_invariant (R := fun j : J => j.1.2) pack (·.2.1) (·.2.2) (big (N.incl_mem B)) fun F σ k f => ?_
  replace k := big.trans k
  have into : N ≤ σ.preimage N := gen _ (fun ι _ X x => ⟨k (l x), show N (σ X) from (f ι X x).symm ▸ l x⟩)
    fun _ _ _ r n X x => ⟨k (n X x), n _ (r.apply_mem pack (l.trans k) σ f x (k (n X x)))⟩
  obtain ⟨τ, e⟩ := N.incl.exists_lift (σ.restrict k).toSitedFieldEmbedding fun _ _ X => N.range_incl.ge (into (N.incl_mem X)).2
  obtain ⟨g, rfl⟩ := all τ fun ι _ X x => N.incl.eq_iff.1 ((e X).trans (f ι _ x))
  exact (e B).symm.trans (congrArg _ (ρ.fixed_apply.1 b g))

variable [Complete L]

omit [Complete Ω] in
theorem GalExt.of_stable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (E : GalExt K N G) (j : SitedFieldEmbedding L Ω)
    {F : SubField L} (h : ∀ g, F ≤ ((E g).preimage (F.image j)).preimage j) : IsGaloisExt (K.preimage j ⊓ F) F := by
  have n {ι : Type} [Finite ι] (X : F.lin.Sub ι) : N (j (F.incl X)) := (h 1 (F.incl_mem X)).1
  let i := (N.toLin.comp (j.toPartialFieldEmb F) fun _ _ _ x => (h 1 x).1).toSitedFieldEmbedding
  have q {ι : Type} [Finite ι] (X : F.lin.Sub ι) : N.incl (i X) = j (F.incl X) := N.incl_toLin (n X)
  obtain ⟨ρ, e⟩ := E.action.exists_induced i fun g _ _ X =>
    let ⟨Y, y, e⟩ := (h g (F.incl_mem X)).2; ⟨F.toLin Y, trivial, N.incl.eq_iff.1 (by rw [incl_action, q, q, F.incl_toLin y, e])⟩
  refine isGaloisExt_iff.2 ⟨inf_le_right, ?_⟩
  convert ρ.isGalois; ext ι _ X
  simp only [SubField.preimage_apply, SubField.inf_apply, F.incl_mem, and_true, E.fixed_iff, n, true_and, ρ.fixed_apply]
  simp [← q, ← incl_action, ← e]

theorem isGaloisExt_of_roots (j : SitedFieldEmbedding L Ω) (pack : K.HasPackings) {I : Type*} {T : I → Type*} {α : I → Type} [∀ i, Finite (α i)]
    (A : ∀ i, T i → L.Sub (α i)) (h : ∀ i, K.IsRoots (range fun t => j (A i t))) :
    IsGaloisExt (K.preimage j) (K.preimage j ⊔ ⨆ i, ⨆ t, .single (A i t)) := by
  set F := K.preimage j ⊔ ⨆ i, ⨆ t, .single (A i t)
  have m i t : F (A i t) := SubField.sup_right (SubField.mem_iSup i (SubField.mem_iSup t (by simp)))
  have n i t : (K ⊔ F.image j) (j (A i t)) := SubField.sup_right ⟨_, m i t, rfl⟩
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := SubField.Splits.isGaloisExt (N := K ⊔ F.image j) ⟨le_sup_left, fun _ l k => sup_le l ((SubField.gc j _ _).2
    (sup_le (fun _ _ _ x => l x) (iSup₂_le fun i t => SubField.single_le.2 (k (h i) (forall_mem_range.2 (n i)) _ ⟨t, rfl⟩))))⟩ pack
  rw [← inf_eq_left.2 (le_sup_left : K.preimage j ≤ F)]
  refine E.of_stable j fun g => sup_le (fun _ _ X x => ⟨E.le x, X, SubField.sup_left x, ((E.fixed_iff.1 x).2 g).symm⟩)
    (iSup₂_le fun i t => SubField.single_le.2 ⟨n i t, ?_⟩)
  obtain ⟨t', e⟩ := (h i).apply_mem pack E.le (E g) (fun _ _ _ x => (E.fixed_iff.1 x).2 g) ⟨t, rfl⟩ (n i t)
  exact ⟨_, m i t', e⟩

end GaussianFoundations.Galois
