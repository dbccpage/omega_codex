import Gln.GaussianModel.Foundations.Classes.Main
import Gln.GaussianModel.Foundations.Galois.Closure

noncomputable section

abbrev Maass.allCopies {Ω : GaussianFoundations.Lin} [GaussianFoundations.Sited Ω] {G : Type*} {s : G → Type} [∀ g, Finite (s g)] (A : ∀ g, Ω.Sub (s g))
    (p : Equiv.Perm GaussianFoundations.Site × G) : Ω.Sub (s p.2) := GaussianFoundations.perm p.1 (A p.2)

namespace GaussianFoundations.Galois
open Maass Lin.Sub Filter Topology
variable {K Ω Ω' : Lin} {ι : Type} [Finite ι] {G H T : Type*} {s : G → Type} [∀ g, Finite (s g)] {A : ∀ g, Ω.Sub (s g)} {X : Ω.Sub ι}

namespace SubField
variable [Sited Ω] [Sited Ω'] {k F : SubField Ω}

def gen (A : ∀ g, Ω.Sub (s g)) : SubField Ω := ⨆ g, single (A g)

def adjoin (k : SubField Ω) (A : ∀ g, Ω.Sub (s g)) : SubField Ω := k ⊔ gen A

theorem gen_le : gen A ≤ F ↔ ∀ g, F (A g) := by simp [gen]
@[simp] theorem gen_self (A : ∀ g, Ω.Sub (s g)) (g) : gen A (A g) := gen_le.1 le_rfl g
theorem adjoin_le : k.adjoin A ≤ F ↔ k ≤ F ∧ ∀ g, F (A g) := by rw [adjoin, sup_le_iff, gen_le]
theorem le_adjoin (k : SubField Ω) (A : ∀ g, Ω.Sub (s g)) : k ≤ k.adjoin A := le_sup_left
theorem adjoin_const (h : k X) : k.adjoin A X := k.le_adjoin A h
@[simp] theorem adjoin_self (k : SubField Ω) (A : ∀ g, Ω.Sub (s g)) (g) : k.adjoin A (A g) := (adjoin_le.1 le_rfl).2 g
@[simp] theorem bot_adjoin : (⊥ : SubField Ω).adjoin A = gen A := bot_sup_eq _
@[gcongr] theorem adjoin_mono (l : k ≤ F) : k.adjoin A ≤ F.adjoin A := sup_le_sup_right l _
theorem adjoin_eq_self : k.adjoin A = k ↔ ∀ g, k (A g) := sup_eq_left.trans gen_le
theorem sup_adjoin : F ⊔ k.adjoin A = (F ⊔ k).adjoin A := (sup_assoc ..).symm

section
variable {t : H → Type} [∀ h, Finite (t h)] {B : ∀ h, Ω.Sub (t h)}

theorem adjoin_le_adjoin (h : ∀ g, k.adjoin B (A g)) : k.adjoin A ≤ k.adjoin B := adjoin_le.2 ⟨k.le_adjoin B, h⟩
theorem adjoin_adjoin : (k.adjoin A).adjoin B = k.adjoin A ⊔ k.adjoin B := by rw [sup_adjoin, sup_eq_left.2 (k.le_adjoin A)]
theorem adjoin_comm : (k.adjoin A).adjoin B = (k.adjoin B).adjoin A := sup_right_comm ..

end

theorem adjoin_comp_le (e : H → G) : (k.adjoin fun h => A (e h)) ≤ k.adjoin A := adjoin_le_adjoin fun _ => k.adjoin_self A _
theorem adjoin_comp {e : H → G} (o : e.Surjective) : (k.adjoin fun h => A (e h)) = k.adjoin A :=
  (adjoin_comp_le e).antisymm (adjoin_le_adjoin (o.forall.2 (k.adjoin_self fun h => A (e h))))

theorem adjoin_sum (A : G → Ω.Sub ι) (B : H → Ω.Sub ι) : k.adjoin (Sum.elim A B) = (k.adjoin A).adjoin B :=
  eq_of_forall_ge_iff fun _ => by simp [adjoin_le, and_assoc]

theorem adjoin_dense [TopologicalSpace G] {e : H → G} {A : G → Ω.Sub ι} (d : DenseRange e) (c : Continuous A) :
    (k.adjoin fun h => A (e h)) = k.adjoin A :=
  (adjoin_comp_le (A := A) e).antisymm
    (adjoin_le_adjoin fun g => d.induction_on g (((k.adjoin fun h => A (e h)).closed ι).preimage c) (k.adjoin_self fun h => A (e h)))

theorem adjoin_toClass (k : SubField Ω) (A : ∀ g, Ω.Sub (s g)) : (k.adjoin A).toClass = k.span (allCopies A) := by
  have c := k.closed_span (allCopies A)
  have m p g := k.span_self (allCopies A) (p, g)
  refine le_antisymm ((adjoin_le (F := ⟨_, c, fun p _ h => ?_⟩)).2 ⟨k.le_span _, fun g => by simpa [allCopies] using m 1 g⟩)
    ((k.adjoin A).closed.span_le.2 ⟨k.le_adjoin A, by simp⟩)
  exact (c.preimage (perm p)).span_le.2
    ⟨fun _ _ _ h => k.le_span _ (k.perm_mem p h), fun q => by simpa [allCopies, perm_mul] using m (p * q.1) q.2⟩ h

theorem adjoin_iff_span : k.adjoin A X ↔ k.span (allCopies A) X := by rw [adjoin_toClass]

theorem adjoin_le_class {P : Class Ω} (c : P.Closed) (l : k.toClass ≤ P) (h : ∀ p g, P (perm p (A g))) : (k.adjoin A).toClass ≤ P :=
  k.adjoin_toClass A ▸ c.span_le.2 ⟨l, fun _ => h ..⟩

theorem adjoin_induction {p : ∀ {ι : Type} [Finite ι], Ω.Sub ι → Prop} (h : k.adjoin A X)
    (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → p X) (gen : ∀ q g, p (perm q (A g)))
    (inf : ∀ {ι : Type} [Finite ι] (X Y : Ω.Sub ι), k.adjoin A X → k.adjoin A Y → p X → p Y → p (X ⊓ Y))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : Ω.Sub ι), k.adjoin A X → p X → p (X.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : Ω.Sub κ), k.adjoin A X → p X → p (X.comap f))
    (limit : ∀ (Y : ℕ → Ω.Sub ι), (∀ n, k.adjoin A (Y n)) → (∀ n, p (Y n)) → Tendsto Y atTop (𝓝 X) → p X) : p X := by
  have l : k.toClass.adjoin (allCopies A) ≤ (k.adjoin A).toClass := k.adjoin_toClass A ▸ Class.adjoin_le_span ..
  obtain ⟨Y, m, t⟩ := Class.closure_iff_seq.1 (adjoin_iff_span.1 h)
  exact limit Y (fun n => l (m n)) (fun n => Class.adjoin_induction (p := p) (m n) const (fun _ => gen ..)
    (fun X Y x y => inf X Y (l x) (l y)) (fun f X x => map f X (l x)) fun f X x => comap f X (l x)) t

theorem exists_expr (h : k.adjoin A X) {ε : ℝ} (pos : 0 < ε) :
    ∃ (α : Type) (_ : Finite α) (p : α → Equiv.Perm Site) (g : α → G) (R : Ω.Sub ((Σ a, s (g a)) ⊕ ι)),
      k R ∧ dist X (R.relImage (.sigma fun a => perm (p a) (A (g a)))) < ε := by
  obtain ⟨Y, m, d⟩ := Class.closure_iff.1 (adjoin_iff_span.1 h) ε pos
  obtain ⟨e, rfl⟩ := Class.adjoin_iff_expr.1 m
  exact ⟨e.α, e.finite, fun a => (e.g a).1, fun a => (e.g a).2, e.K, e.const, d⟩

theorem exists_expr_pi {κ : Type} [Finite κ] {A : G → Ω.Sub κ} (h : k.adjoin A X) {ε : ℝ} (pos : 0 < ε) :
    ∃ (n : ℕ) (p : Fin n → Equiv.Perm Site) (g : Fin n → G) (R : Ω.Sub (Fin n × κ ⊕ ι)),
      k R ∧ dist X (R.relImage (.pi fun a => perm (p a) (A (g a)))) < ε := by
  obtain ⟨Y, m, d⟩ := Class.closure_iff.1 (adjoin_iff_span.1 h) ε pos
  obtain ⟨n, g, R, r, rfl⟩ := (Class.adjoin_iff_pi (A := allCopies A)).1 m
  exact ⟨n, fun a => (g a).1, fun a => (g a).2, R, r, d⟩

theorem iSup_directed {I : Sort*} [Nonempty I] {F : I → SubField Ω} (d : Directed (· ≤ ·) F) :
    (⨆ i, F i) X ↔ ∀ ε > 0, ∃ i Y, F i Y ∧ dist X Y < ε := by
  rw [iSup_toClass, Class.closure_iff]
  simp only [Class.iSup_apply (P := fun i => (F i).toClass) d, ← exists_and_right]
  exact forall₂_congr fun _ _ => exists_comm

theorem iSup_countable {F : G → SubField Ω} (h : (⨆ g, F g) X) : ∃ S : Set G, S.Countable ∧ (⨆ g : S, F g) X := by
  rw [iSup_toClass] at h
  exact (Class.exists_countable h).imp fun S h => ⟨h.1, by rw [iSup_toClass, iSup_subtype]; exact h.2⟩

theorem iSup_finset {F : G → SubField Ω} (h : (⨆ g, F g) X) {ε : ℝ} (pos : 0 < ε) : ∃ (S : Finset G) (Y : _), (⨆ g ∈ S, F g) Y ∧ dist X Y < ε :=
  (iSup_directed (F := fun S : Finset G => ⨆ g ∈ S, F g) (Monotone.directed_le fun _ _ l => biSup_mono l)).1 (iSup_eq_iSup_finset F ▸ h) ε pos

theorem adjoin_finset (h : k.adjoin A X) {ε : ℝ} (pos : 0 < ε) : ∃ (S : Finset G) (Y : _), k.adjoin (fun g : S => A g) Y ∧ dist X Y < ε := by
  let F (S : Finset G) := k.adjoin fun g : S => A g
  have m {S g} (h : g ∈ S) : F S (A g) := k.adjoin_self (fun g : S => A g) ⟨g, h⟩
  have d : Monotone F := fun S T l => adjoin_le.2 ⟨k.le_adjoin _, fun g => m (Finset.mem_of_subset l g.2)⟩
  have l : k.adjoin A ≤ ⨆ S, F S := adjoin_le.2 ⟨(k.le_adjoin _).trans (le_iSup F ∅), fun g => mem_iSup _ (m (Finset.mem_singleton_self g))⟩
  exact (iSup_directed d.directed_le).1 (l h) ε pos

theorem adjoin_countable (h : k.adjoin A X) : ∃ S : Set G, S.Countable ∧ k.adjoin (fun g : S => A g) X := by
  obtain ⟨S, c, m⟩ := Class.span_countable (adjoin_iff_span.1 h)
  exact ⟨Prod.snd '' S, c.image _, (SubField.closed _).span_le.2
    ⟨k.le_adjoin _, fun p => perm_mem _ _ (k.adjoin_self (fun g : Prod.snd '' S => A g) ⟨p.1.2, p.1, p.2, rfl⟩)⟩ m⟩

theorem adjoin_countable_const (h : k.adjoin A X) :
    ∃ (I : Type) (_ : Countable I) (n : I → ℕ) (C : ∀ i, Ω.Sub (Fin (n i))), (∀ i, k (C i)) ∧ (gen C).adjoin A X := by
  obtain ⟨D, l, c, m⟩ := Class.span_isCountable (adjoin_iff_span.1 h)
  refine ⟨D.Members, c.members, (·.1), (·.2.1), fun i => l i.2.2, adjoin_iff_span.2 (Class.span_mono ?_ m)⟩
  exact D.gen_members.ge.trans (Class.gen_le.2 (gen_self fun X : D.Members => X.2.1))

theorem gen_members (F : SubField Ω) : (gen fun X : F.Members => X.2.1) = F :=
  le_antisymm (gen_le.2 (·.2.2)) (F.toClass.gen_members.ge.trans (Class.gen_le.2 (gen_self fun X : F.Members => X.2.1)))

variable [Complete Ω] (j : SitedFieldEmbedding Ω Ω')

theorem image_sup : (k ⊔ F).image j = k.image j ⊔ F.image j := (gc j).l_sup
theorem image_iSup {I : Sort*} (F : I → SubField Ω) : (⨆ i, F i).image j = ⨆ i, (F i).image j := (gc j).l_iSup
theorem image_adjoin : (k.adjoin A).image j = (k.image j).adjoin fun g => j (A g) :=
  eq_of_forall_ge_iff fun _ => by simp [adjoin_le, gc j _ _]

theorem adjoin_map_iff : (k.image j).adjoin (fun g => j (A g)) (j X) ↔ k.adjoin A X := by simp [← image_adjoin]

end SubField

namespace PartialFieldEmb
open SubField
variable [Sited Ω] [Sited Ω'] {k F N : SubField Ω} {l : Filter T}

def refl (F : SubField Ω) : PartialFieldEmb F Ω := (SitedFieldEmbedding.id Ω).toPartialFieldEmb F

@[simp] theorem refl_apply : refl F X = X := rfl

def asymptotic (l : Filter T) (σ : T → PartialFieldEmb F Ω') (τ : T → PartialFieldEmb N Ω') : SubField Ω where
  toClass := (F ⊓ N).sep (fun X => Tendsto (fun t => dist (σ t X) (τ t X)) l (𝓝 0)) (by simp [tendsto_const_nhds])
    (fun X Y x y a b => squeeze_zero (g := fun t => dist (σ t X) (τ t X) + dist (σ t Y) (τ t Y)) (fun _ => dist_nonneg)
      (fun t => by rw [(σ t).map_inf x.1 y.1, (τ t).map_inf x.2 y.2]; apply dist_inf_inf) (by simpa using a.add b))
    (fun f X x => squeeze_zero (fun _ => dist_nonneg) fun t => by rw [(σ t).map_map f x.1, (τ t).map_map f x.2]; apply dist_map_le)
    fun f X x => squeeze_zero (fun _ => dist_nonneg) fun t => by rw [(σ t).map_comap f x.1, (τ t).map_comap f x.2]; apply dist_comap_le
  closed ι _ := isClosed_of_closure_subset fun X h => by
    have x : (F ⊓ N) X := closure_minimal (fun _ h => And.left h) ((F ⊓ N).closed ι) h
    refine ⟨x, Metric.tendsto_nhds.2 fun ε pos => ?_⟩
    obtain ⟨Y, ⟨y, a⟩, d⟩ := Metric.mem_closure_iff.1 h (ε / 3) (by positivity)
    filter_upwards [a.eventually_lt_const (u := ε / 3) (by positivity)] with t b
    have := dist_triangle4 (σ t X) (σ t Y) (τ t Y) (τ t X)
    rw [(σ t).dist_eq x.1 y.1, (τ t).dist_eq y.2 x.2, dist_comm Y] at this
    rw [Real.dist_0_eq_abs, abs_dist]; linarith
  perm_mem g X h := ⟨(F ⊓ N).perm_mem g h.1, by simpa [(σ _).map_perm g h.1.1, (τ _).map_perm g h.1.2] using h.2⟩

@[simp] theorem asymptotic_apply {σ : T → PartialFieldEmb F Ω'} {τ : T → PartialFieldEmb N Ω'} :
    asymptotic l σ τ X ↔ (F X ∧ N X) ∧ Tendsto (fun t => dist (σ t X) (τ t X)) l (𝓝 0) := .rfl

def equalizer (σ : PartialFieldEmb F Ω') (τ : PartialFieldEmb N Ω') : SubField Ω := asymptotic (atTop : Filter ℕ) (fun _ => σ) fun _ => τ

@[simp] theorem equalizer_apply {σ : PartialFieldEmb F Ω'} {τ : PartialFieldEmb N Ω'} : σ.equalizer τ X ↔ (F X ∧ N X) ∧ σ X = τ X := by simp [equalizer]

def continuity [TopologicalSpace T] (σ : T → PartialFieldEmb F Ω') : SubField Ω := F ⊓ ⨅ t, asymptotic (𝓝 t) σ fun _ => σ t

@[simp] theorem continuity_apply [TopologicalSpace T] {σ : T → PartialFieldEmb F Ω'} : continuity σ X ↔ F X ∧ Continuous fun t => σ t X := by
  simp +contextual [continuity, continuous_iff_continuousAt, ContinuousAt, ← tendsto_iff_dist_tendsto_zero]

theorem ext_adjoin (σ τ : PartialFieldEmb (k.adjoin A) Ω') (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → σ X = τ X)
    (gen : ∀ g, σ (A g) = τ (A g)) (h : k.adjoin A X) : σ X = τ X :=
  (equalizer_apply.1 (adjoin_le.2 ⟨fun _ _ X x => by simp [adjoin_const x, const X x], by simpa⟩ h)).2

theorem ext_sup (σ τ : PartialFieldEmb (k ⊔ F) Ω') (left : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → σ X = τ X)
    (right : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), F X → σ X = τ X) (h : (k ⊔ F) X) : σ X = τ X :=
  (equalizer_apply.1 (SubField.mono (sup_le (fun _ _ X x => by simp [sup_left x, left X x]) fun _ _ X x => by simp [sup_right x, right X x]) h)).2

theorem tendsto_dist_adjoin (σ τ : T → PartialFieldEmb (k.adjoin A) Ω')
    (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → Tendsto (fun t => dist (σ t X) (τ t X)) l (𝓝 0))
    (gen : ∀ g, Tendsto (fun t => dist (σ t (A g)) (τ t (A g))) l (𝓝 0)) (h : k.adjoin A X) :
    Tendsto (fun t => dist (σ t X) (τ t X)) l (𝓝 0) :=
  (asymptotic_apply.1 (adjoin_le.2 ⟨fun _ _ X x => by simp [adjoin_const x, const X x], by simpa⟩ h)).2

theorem tendsto_adjoin (σ : T → PartialFieldEmb (k.adjoin A) Ω') (τ : PartialFieldEmb (k.adjoin A) Ω')
    (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → Tendsto (fun t => σ t X) l (𝓝 (τ X)))
    (gen : ∀ g, Tendsto (fun t => σ t (A g)) l (𝓝 (τ (A g)))) (h : k.adjoin A X) : Tendsto (fun t => σ t X) l (𝓝 (τ X)) :=
  tendsto_iff_dist_tendsto_zero.2 (tendsto_dist_adjoin σ (fun _ => τ) (fun X x => tendsto_iff_dist_tendsto_zero.1 (const X x))
    (fun g => tendsto_iff_dist_tendsto_zero.1 (gen g)) h)

theorem continuous_adjoin [TopologicalSpace T] (σ : T → PartialFieldEmb (k.adjoin A) Ω')
    (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → Continuous fun t => σ t X) (gen : ∀ g, Continuous fun t => σ t (A g))
    (h : k.adjoin A X) : Continuous fun t => σ t X :=
  (continuity_apply.1 (adjoin_le.2 ⟨fun _ _ X x => by simp [adjoin_const x, const X x], by simpa⟩ h)).2

theorem mem_of_adjoin (σ : PartialFieldEmb (k.adjoin A) Ω') {M : SubField Ω'} (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → M (σ X))
    (gen : ∀ g, M (σ (A g))) (h : k.adjoin A X) : M (σ X) :=
  (σ.preimage_apply.1 (adjoin_le.2 ⟨fun _ _ X x => by simp [adjoin_const x, const X x], by simpa⟩ h)).2

variable [Complete Ω] (σ : PartialFieldEmb F Ω') {Y : Ω'.Sub ι}

theorem range_self (h : F X) : σ.range (σ X) := ⟨X, h, rfl⟩
theorem range_le {M : SubField Ω'} : σ.range ≤ M ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → M (σ X) :=
  ⟨fun h _ _ _ x => h (σ.range_self x), fun h _ _ _ ⟨_, x, e⟩ => e ▸ h x⟩
@[simp] theorem range_refl : (refl F).range = F := by ext; simp [range_apply]

theorem range_adjoin (σ : PartialFieldEmb (k.adjoin A) Ω') : σ.range = (σ.restrict (k.le_adjoin A)).range.adjoin fun g => σ (A g) :=
  le_antisymm (σ.range_le.2 fun _ _ _ => σ.mem_of_adjoin (fun X x => adjoin_const ⟨X, x, rfl⟩) (adjoin_self _ fun g => σ (A g)))
    (adjoin_le.2 ⟨(range_le _).2 fun _ _ _ x => σ.range_self (adjoin_const x), fun _ => σ.range_self (k.adjoin_self A _)⟩)

def symm : PartialFieldEmb σ.range Ω := ⟨σ.toPartialRankEmbedding.symm, by
  rintro _ _ g _ ⟨X, x, rfl⟩
  exact (congrArg _ (σ.map_perm g x).symm).trans ((σ.symm_apply_apply (F.perm_mem g x)).trans (congrArg _ (σ.symm_apply_apply x).symm))⟩

@[simp] theorem symm_apply_apply (h : F X) : σ.symm (σ X) = X := σ.toPartialRankEmbedding.symm_apply_apply h
@[simp] theorem symm_mem (h : σ.range Y) : F (σ.symm Y) := σ.toPartialRankEmbedding.symm_mem h
@[simp] theorem apply_symm_apply (h : σ.range Y) : σ (σ.symm Y) = Y := σ.toPartialRankEmbedding.apply_symm_apply h

end PartialFieldEmb

namespace SitedFieldEmbedding
variable [Sited K] [Sited Ω] [Sited Ω'] {k F : SubField Ω}

theorem ext_adjoin (σ τ : SitedFieldEmbedding Ω Ω') (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → σ X = τ X) (gen : ∀ g, σ (A g) = τ (A g)) :
    k.adjoin A X → σ X = τ X := (σ.toPartialFieldEmb _).ext_adjoin (τ.toPartialFieldEmb _) const gen

theorem continuous_adjoin [TopologicalSpace T] (σ : T → SitedFieldEmbedding Ω Ω') (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → Continuous fun t => σ t X)
    (gen : ∀ g, Continuous fun t => σ t (A g)) : k.adjoin A X → Continuous fun t => σ t X :=
  PartialFieldEmb.continuous_adjoin (fun t => (σ t).toPartialFieldEmb _) const gen

def _root_.GaussianFoundations.Galois.PartialFieldEmb.after (σ : PartialFieldEmb F Ω') (i : SitedFieldEmbedding K Ω) (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), F (i X)) : SitedFieldEmbedding K Ω' :=
  ⟨σ.compEmb i.toEmb m, fun g X => by simp [σ.map_perm g (m X)]⟩

@[simp] theorem _root_.GaussianFoundations.Galois.PartialFieldEmb.after_apply (σ : PartialFieldEmb F Ω') (i : SitedFieldEmbedding K Ω) (m) (X : K.Sub ι) : σ.after i m X = σ (i X) := rfl

variable [Complete Ω] (j : SitedFieldEmbedding Ω Ω')

def invOn : PartialFieldEmb j.range Ω := (j.toPartialFieldEmb ⊤).symm.restrict fun _ _ _ h => h

@[simp] theorem invOn_apply : j.invOn (j X) = X := (j.toPartialFieldEmb ⊤).symm_apply_apply trivial
@[simp] theorem apply_invOn {Y : Ω'.Sub ι} (h : j.range Y) : j (j.invOn Y) = Y := (j.toPartialFieldEmb ⊤).apply_symm_apply h

def inv (o : j.range = ⊤) : SitedFieldEmbedding Ω' Ω := j.invOn.after (.id Ω') fun _ _ _ => o ▸ trivial

@[simp] theorem inv_apply_apply (o) : j.inv o (j X) = X := j.invOn_apply
@[simp] theorem apply_inv_apply (o) (Y : Ω'.Sub ι) : j (j.inv o Y) = Y := j.apply_invOn (o ▸ trivial)

def transfer (i : SitedFieldEmbedding Ω K) : PartialFieldEmb j.range K := i.compPartialFieldEmb j.invOn

@[simp] theorem transfer_apply (i : SitedFieldEmbedding Ω K) : j.transfer i (j X) = i X := by simp [transfer]

end SitedFieldEmbedding

variable [Sited K] [Tensor Ω] {F N : SubField Ω}

def SitedFieldEmbedding.codRestrict (i : SitedFieldEmbedding K Ω) (F : SubField Ω) (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), F (i X)) : SitedFieldEmbedding K F.lin := F.toLin.after i m
def SubField.inclusion (l : F ≤ N) : SitedFieldEmbedding F.lin N.lin := F.incl.codRestrict N fun _ _ X => l (F.incl_mem X)
def PartialFieldEmb.ofLin (σ : SitedFieldEmbedding F.lin K) : PartialFieldEmb F K := σ.compPartialFieldEmb F.toLin

@[simp] theorem SitedFieldEmbedding.incl_codRestrict (i : SitedFieldEmbedding K Ω) (m) (X : K.Sub ι) : F.incl (i.codRestrict F m X) = i X := F.incl_toLin (m X)
@[simp] theorem SubField.incl_inclusion (l : F ≤ N) (X : F.lin.Sub ι) : N.incl (inclusion l X) = F.incl X := SitedFieldEmbedding.incl_codRestrict ..
@[simp] theorem PartialFieldEmb.ofLin_apply (σ : SitedFieldEmbedding F.lin K) : ofLin σ X = σ (F.toLin X) := rfl

end GaussianFoundations.Galois
