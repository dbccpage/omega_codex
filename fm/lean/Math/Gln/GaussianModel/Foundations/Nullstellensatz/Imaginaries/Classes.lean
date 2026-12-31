import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.TransitiveAction
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Filter Topology Set Lin.Sub

theorem continuousOn_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {s : Set X} (c : IsCompact s) {f : X → Y}
    (hf : Continuous f) {δ : Y → ℝ} (h : ContinuousOn (δ ∘ f) s) : ContinuousOn δ (f '' s) := continuousOn_iff_isClosed.2 fun t k =>
  let ⟨u, k, e⟩ := continuousOn_iff_isClosed.1 h t k
  ⟨f '' (u ∩ s), ((c.inter_left k).image hf).isClosed, by rw [← e, preimage_comp, image_preimage_inter]; simp⟩

theorem exists_quotient {Γ T : Type} [Group Γ] [TopologicalSpace Γ] [MulAction Γ T] (δ : T → T → ℝ) (self : ∀ x, δ x x = 0) (symm : ∀ x y, δ x y = δ y x)
    (tri : ∀ x y z, δ x z ≤ δ x y + δ y z) (inv : ∀ (g : Γ) x y, δ (g • x) (g • y) = δ x y) (c : ∀ x y, Continuous fun g : Γ => δ (g • x) y) :
    ∃ (P : Type) (_ : MetricSpace P) (_ : MulAction Γ P) (q : T → P), q.Surjective ∧ (∀ x y, dist (q x) (q y) = δ x y) ∧
      (∀ (g : Γ) x, g • q x = q (g • x)) ∧ IsIsometricSMul Γ P ∧ ContinuousSMul Γ P := by
  let _ : PseudoMetricSpace T := { dist := δ, dist_self := self, dist_comm := symm, dist_triangle := tri }
  have : IsIsometricSMul Γ T := ⟨fun g => .of_dist_eq (inv g)⟩
  have iso (g : Γ) : Isometry fun p : SeparationQuotient T => g • p := .of_dist_eq (SeparationQuotient.surjective_mk.forall₂.2 (inv g))
  exact ⟨SeparationQuotient T, inferInstance, inferInstance, .mk, SeparationQuotient.surjective_mk, fun _ _ => rfl, fun _ _ => rfl, ⟨iso⟩,
    ⟨continuous_prod_of_continuous_lipschitzWith' _ 1 (fun g => (iso g).lipschitzWith) (SeparationQuotient.surjective_mk.forall.2 fun x =>
      continuous_iff_continuousAt.2 fun g => tendsto_iff_dist_tendsto_zero.2 ((c x (g • x)).tendsto' g 0 (self _)))⟩⟩

variable {V : ℕ → Type} {K L Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {τ τ' : TypeOverField K V}
  {D : TypeOverField K (SumIndex V V) → ℝ}

omit [Complete L] [Complete Ω] in
theorem exists_flat_amalgam (rich : Rich K) {j : SitedFieldEmbedding K L} {i : SitedFieldEmbedding K Ω} (h : FlatExt j) (h' : FlatExt i) :
    ∃ (E : Extension K) (σ : SitedFieldEmbedding L E.Ω) (σ' : SitedFieldEmbedding Ω E.Ω), FlatExt E.j ∧ σ.comp j = E.j ∧ σ'.comp i = E.j := by
  obtain ⟨N, _, τ, s, flat, q⟩ : ∃ (N : Lin) (_ : Sited N) (τ : SitedFieldEmbedding L N) (s : SitedFieldEmbedding Ω N), FlatExt s ∧ τ.comp j = s.comp i := by
    obtain ⟨R, c, r⟩ := exists_infinite_sites
    obtain ⟨_, 𝒰, _, K', _, _, Λ, _, ⟨e⟩⟩ := h.exists_imitation c r
    obtain ⟨τ, q, -⟩ := e.exists_fEmb
    obtain ⟨Ω', _, _, Λ', _⟩ := exists_fUltra 𝒰 fun _ => Ω
    exact ⟨_, _, (MatrixExtension.map (Λ.fEmb Λ' fun _ => i)).comp τ, _, (FlatExt.diagonal Λ').flatExt_scalar_comp, SitedFieldEmbedding.ext fun _ _ X => by
      simp [show τ (j X) = _ from fEmb_congr q X, SitedUltraproduct.diagonal_apply, SitedUltraproduct.fEmb_lim]⟩
  have k := isCommutative_membersOf (fun _ : Unit => τ) (by simp)
  obtain ⟨M, _, σ, m⟩ := exists_fEmb_class k.tight fun g _ x _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (k.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  obtain ⟨a, rfl⟩ := exists_fEmb_lift σ τ fun _ _ X => m.1 (tight_of_member k ⟨(), X, rfl⟩)
  obtain ⟨b, rfl⟩ := exists_fEmb_lift σ s fun _ _ X => m.1 fun _ _ _ _ i => by rw [← tens_comm, rk_reindex, flat.free X i.symm, mul_comm]
  obtain ⟨E, φ, g, f, e⟩ := (h'.trans (flat.of_comp σ)).exists_point
  obtain ⟨α, x⟩ := exists_fEmb_of_good g a fun X _ _ Y ⟨S, x, y⟩ => by
    rw [← σ.rk_eq]; simpa [tens] using m.2 ⟨Y, rfl⟩ ⟨(), X, rfl⟩ ⟨S, σ.on x, σ.on y⟩
  obtain ⟨β, y⟩ := exists_fEmb_of_good g b (flat.of_comp σ).free
  exact ⟨E, α, β, f rich, SitedFieldEmbedding.ext fun _ _ X => by simp [x, e, show a (j X) = b (i X) from σ.eq_iff.1 (fEmb_congr q X)], by ext1; simp [y, e]⟩

def FlatType (τ : TypeOverField K V) : Prop := ∃ (E : Extension K) (B : _), FlatExt E.j ∧ typeOver E.j B = τ

theorem flatType {j : SitedFieldEmbedding K L} {B : Family V L} (f : Flat j B) : FlatType (typeOver j B) := by
  let F := j.range ⊔ B.field
  obtain ⟨i, e⟩ := exists_fEmb_lift F.incl j fun _ _ X => F.exists_incl (SubField.sup_left (j.range_self X))
  choose A eA using fun n a => F.exists_incl (SubField.sup_right (B.mem_field n a))
  exact ⟨⟨F.lin, i⟩, A, FlatTheory.generated F.incl (B := B) (by rwa [e]) fun _ X => by rw [e]; exact F.incl_mem X,
    (typeOver_image F.incl ..).symm.trans (congrArg₂ _ e (funext₂ eA))⟩

theorem FlatType.pair (rich : Rich K) (h : FlatType τ) (h' : FlatType τ') :
    ∃ (E : Extension K) (B B' : _), FlatExt E.j ∧ typeOver E.j B = τ ∧ typeOver E.j B' = τ' := by
  obtain ⟨_, B, h, rfl⟩ := h; obtain ⟨_, B', h', rfl⟩ := h'
  obtain ⟨E, σ, σ', f, a, b⟩ := exists_flat_amalgam rich h h'
  exact ⟨E, B.image σ, B'.image σ', f, by simp [← a], by simp [← b]⟩

variable (C : Closure K)

def Above (τ : TypeOverField K V) (θ : TypeOverField C.Ω V) : Prop := ∃ (E : Extension C.Ω) (B : _), typeOver (E.j.comp C.j) B = τ ∧ typeOver E.j B = θ

omit [Complete Ω] in
variable {C} in
theorem Above.down {θ} (a : Above C τ θ) {j : SitedFieldEmbedding C.Ω Ω} {B} (e : typeOver j B = θ) : typeOver (j.comp C.j) B = τ := by
  obtain ⟨E, A, t, rfl⟩ := a; simpa [t] using congrArg (TermValueList.restrict C.j fun _ => id) e

omit [Complete Ω] in
@[simp] theorem twist_comp (j : SitedFieldEmbedding C.Ω Ω) (g) : (j.comp (C.ρ g)).comp C.j = j.comp C.j :=
  SitedFieldEmbedding.ext fun _ _ X => congrArg (j ·) (C.ρ.fixed_apply.1 (C.fixed.ge (C.j.range_self X)) g)

variable (rich : Rich K)
include rich

theorem topHasPackingsAndExchange_of_range_le {F : SubField C.Ω} (l : C.j.range ≤ F) : F.Rich := C.largest.1.top.rich_of_intermediate (rich.image C.j) l le_top

theorem separablyClosed : SeparablyClosed C.Ω := fun E g ι _ X => by
  obtain ⟨L, _, _, i, l, h⟩ := theorem_B rich
  obtain ⟨σ, s, -⟩ := theorem_B_unique C.largest l
  obtain ⟨Y, e⟩ := h _ (E.j.comp σ) (by convert g using 1; ext κ _ Y; simpa using (Function.Surjective.exists (p := (E.j · = Y)) (@s κ _)).symm) X
  exact ⟨_, e⟩

variable {C} (fl : FlatType τ)
include fl

theorem Above.flatType {θ} (a : Above C τ θ) : FlatType θ := by
  obtain ⟨E, B, t, rfl⟩ := a; obtain ⟨F, A, f, rfl⟩ := fl
  obtain ⟨E', σ, e, f⟩ := f.amalgam C.j
  obtain ⟨g, e⟩ := exists_twist C.ρ rich C.fixed (j' := E'.j) (B' := A.image σ) (t.trans (by simp [← e]))
  exact ⟨⟨_, E'.j.comp (C.ρ g)⟩, _, .trans (.of_comp (C.ρ g⁻¹) (by convert FlatExt.refl C.Ω; ext1; simp)) (f (topHasPackingsAndExchange_of_range_le C rich le_top)), e.symm⟩

variable [Spectral] (sep : UltraproductSeparablyClosed) (h : IsCompactInvariant τ D)
include sep h

theorem onPair_eq_zero (E : Extension C.Ω) {B B'} (t : typeOver (E.j.comp C.j) B = τ) (e : typeOver E.j B = typeOver E.j B') :
    onPair D (E.j.comp C.j) B B' = 0 := by
  have down {E' : Extension C.Ω} {A} (e : typeOver E'.j A = typeOver E.j B) : typeOver (E'.j.comp C.j) A = τ := by
    simpa [t] using congrArg (TermValueList.restrict C.j fun _ => id) e
  have q (E : Extension C.Ω) (A A' : Family V E.Ω) : onPair (D ∘ TermValueList.restrict C.j fun _ => id) E.j A A' = onPair D (E.j.comp C.j) A A' := by simp [onPair]
  refine (q ..).symm.trans ?_
  obtain ⟨F, A, f, a⟩ := Above.flatType rich fl ⟨E, B, t, rfl⟩
  refine eq_zero sep (topHasPackingsAndExchange_of_range_le C rich le_top) (separablyClosed C rich) (FlatTheory.congr (FlatTheory.family A f) a) ⟨?_, ?_, ?_, ?_, ?_⟩
    ⟨E, B, B', rfl, e.symm, rfl⟩ <;> try simp only [q]
  · exact h.continuous.comp (by fun_prop) fun _ ⟨E, A, A', a, b, e⟩ => ⟨⟨_, E.j.comp C.j⟩, A, A', down a, down b, by simp [← e]⟩
  · exact fun E _ a => h.self ⟨E.Ω, E.j.comp C.j⟩ (down a)
  · exact fun E _ _ a b => h.symm ⟨E.Ω, E.j.comp C.j⟩ (down a) (down b)
  · exact fun E _ _ _ a b c => h.triangle ⟨E.Ω, E.j.comp C.j⟩ (down a) (down b) (down c)
  · exact fun ε e0 => (h.bounded ε e0).imp fun _ k E n A a => k ⟨E.Ω, E.j.comp C.j⟩ n A fun x => down (a x)

theorem exists_dist : ∃ δ : TypeOverField C.Ω V → TypeOverField C.Ω V → ℝ, ∀ (E : Extension C.Ω) {B B'}, typeOver (E.j.comp C.j) B = τ →
    typeOver (E.j.comp C.j) B' = τ → δ (typeOver E.j B) (typeOver E.j B') = onPair D (E.j.comp C.j) B B' := by
  suffices ∀ θ θ', Above C τ θ → Above C τ θ' → ∃ r, ∀ (E : Extension C.Ω) (B B'), typeOver (E.j.comp C.j) B = τ → typeOver (E.j.comp C.j) B' = τ →
      typeOver E.j B = θ → typeOver E.j B' = θ' → r = onPair D (E.j.comp C.j) B B' by
    choose! δ k using this; exact ⟨δ, fun E _ _ a b => k _ _ ⟨E, _, a, rfl⟩ ⟨E, _, b, rfl⟩ E _ _ a b rfl rfl⟩
  intro θ θ' x y
  obtain ⟨F, A, A', f, rfl, rfl⟩ := (x.flatType rich fl).pair (topHasPackingsAndExchange_of_range_le C rich le_top) (y.flatType rich fl)
  refine ⟨onPair D (F.j.comp C.j) A A', fun E B B' b b' x y => ?_⟩
  obtain ⟨M, σ, e, -⟩ := f.amalgam E.j
  let M' : Extension K := ⟨_, (M.j.comp E.j).comp C.j⟩
  have key {A B} (b : typeOver (E.j.comp C.j) B = τ) (x : typeOver E.j B = typeOver F.j A) :
      typeOver M'.j (B.image M.j) = τ ∧ typeOver M'.j (A.image σ) = τ ∧ onPair D M'.j (B.image M.j) (A.image σ) = 0 := by
    replace b : typeOver M'.j _ = τ := (typeOver_image M.j (E.j.comp C.j) B).trans b
    replace x : typeOver (M.j.comp E.j) (B.image M.j) = typeOver (M.j.comp E.j) (A.image σ) := by rw [typeOver_image, ← e, typeOver_image, x]
    exact ⟨b, .trans (by simpa only [restrict_typeOver] using congrArg (TermValueList.restrict C.j fun _ a => a) x.symm) b, onPair_eq_zero rich fl sep h ⟨_, M.j.comp E.j⟩ b x⟩
  obtain ⟨b, a, z⟩ := key b x; obtain ⟨b', a', z'⟩ := key b' y
  rw [← onPair_image σ, ← onPair_image M.j _ B]
  change onPair D ((σ.comp F.j).comp C.j) _ _ = onPair D M'.j _ _
  rw [e]; change onPair D M'.j _ _ = _
  linarith [h.triangle M' a b a', h.triangle M' b b' a', h.triangle M' b a b', h.triangle M' a a' b', h.symm M' a b, h.symm M' a' b']

theorem exists_classes : ∃ (P : Type) (_ : MetricSpace P) (_ : MulAction C.Γ P) (cls : TypeOverField C.Ω V → P), IsClassSpace C τ D cls ∧
    IsIsometricSMul C.Γ P ∧ ContinuousSMul C.Γ P := by
  classical
  obtain ⟨δ, k⟩ := exists_dist (C := C) rich fl sep h
  let T := {θ // Above C τ θ}
  let _ : MulAction C.Γ T :=
    { smul g θ := ⟨θ.1.restrict (C.ρ g) fun _ a => a, let ⟨E, B, t, e⟩ := θ.2; ⟨⟨_, E.j.comp (C.ρ g)⟩, B, by simpa, by simp [← e]⟩⟩
      one_smul := by rintro ⟨_, E, B, t, rfl⟩; exact Subtype.ext ((restrict_typeOver ..).trans (by congr 1; ext1; simp [Action.one_apply]))
      mul_smul := by
        rintro g g' ⟨_, E, B, t, rfl⟩
        refine Subtype.ext (show (typeOver E.j B).restrict (C.ρ (g * g')) (fun _ a => a) =
          ((typeOver E.j B).restrict (C.ρ g') fun _ a => a).restrict (C.ρ g) (fun _ a => a) from ?_)
        simp only [restrict_typeOver]; congr 1; ext1; simp [Action.mul_apply] }
  have val (g : C.Γ) (θ : T) : (g • θ).1 = θ.1.restrict (C.ρ g) fun _ a => a := rfl
  obtain ⟨P, _, _, q, onto, d, act, iso, c⟩ := exists_quotient (Γ := C.Γ) (fun x y : T => δ x y)
    (by rintro ⟨_, E, B, t, rfl⟩; exact (k E t t).trans (h.self ⟨E.Ω, E.j.comp C.j⟩ t))
    (fun x y => by
      obtain ⟨E, B, B', -, a, b⟩ := (x.2.flatType rich fl).pair (topHasPackingsAndExchange_of_range_le C rich le_top) (y.2.flatType rich fl)
      rw [← a, ← b, k E (x.2.down a) (y.2.down b), k E (y.2.down b) (x.2.down a)]; exact h.symm ⟨E.Ω, E.j.comp C.j⟩ (x.2.down a) (y.2.down b))
    (fun x y z => by
      obtain ⟨E, B, B', -, a, b⟩ := (x.2.flatType rich fl).pair (topHasPackingsAndExchange_of_range_le C rich le_top) (y.2.flatType rich fl)
      obtain ⟨F, A, f, c⟩ := z.2.flatType rich fl
      obtain ⟨M, σ, e, -⟩ := f.amalgam E.j
      rw [← typeOver_image M.j] at a b; rw [← typeOver_image σ, e] at c
      have k := @k ⟨_, M.j.comp E.j⟩
      rw [← a, ← b, ← c, k (x.2.down a) (y.2.down b), k (x.2.down a) (z.2.down c), k (y.2.down b) (z.2.down c)]
      exact h.triangle ⟨M.Ω, _⟩ (x.2.down a) (y.2.down b) (z.2.down c))
    (fun g x y => by
      obtain ⟨E, B, B', -, a, b⟩ := (x.2.flatType rich fl).pair (topHasPackingsAndExchange_of_range_le C rich le_top) (y.2.flatType rich fl)
      simpa [val, ← a, ← b, k E, x.2.down a, y.2.down b] using @k ⟨_, E.j.comp (C.ρ g)⟩ B B')
    fun x y => by
      refine (continuousOn_image (isCompact_lists C.j τ Bool) (f := fun θ => (one (.id _) true θ, one (.id _) false θ)) (δ := fun p => δ p.1 p.2) (by fun_prop)
        ((h.continuous.comp (continuous_two C.j true false).continuousOn ?_).congr ?_)).comp_continuous (f := fun g : C.Γ => ((g • x).1, y.1)) ?_ fun g => ?_
      · rintro _ ⟨E, A, t, rfl⟩; exact ⟨⟨E.Ω, E.j.comp C.j⟩, _, _, t true, t false, by simp⟩
      · rintro _ ⟨E, A, t, rfl⟩; simpa [onPair] using k E (t true) (t false)
      · obtain ⟨E, B, -, e⟩ := x.2; simpa [val, ← e, continuous_const] using continuous_twist C.ρ E.j B
      obtain ⟨E, B, B', -, a, b⟩ := ((g • x).2.flatType rich fl).pair (topHasPackingsAndExchange_of_range_le C rich le_top) (y.2.flatType rich fl)
      exact ⟨_, ⟨E, (cond · B B'), by simp [(g • x).2.down a, y.2.down b], rfl⟩, by simp [a, b]⟩
  obtain ⟨F, A, f, t⟩ := id fl
  obtain ⟨E, σ, e, -⟩ := f.amalgam C.j
  let cls θ := q (if a : Above C τ θ then ⟨θ, a⟩ else ⟨_, E, A.image σ, by simp [← e, t], rfl⟩)
  have cq {E : Extension C.Ω} {B} (t : typeOver (E.j.comp C.j) B = τ) : cls (typeOver E.j B) = q ⟨_, E, B, t, rfl⟩ := congrArg q (dite_eq_left _)
  refine ⟨P, ‹_›, ‹_›, cls, ⟨fun E _ _ a b => by rw [cq a, cq b, d, k E a b], onto.forall.2 ?_, fun g E B t => ?_⟩, iso, c⟩
  · rintro ⟨_, E, B, t, rfl⟩; exact ⟨E, B, t, cq t⟩
  · rw [cq t, act, cq (E := ⟨_, E.j.comp (C.ρ g)⟩) (by simpa)]; exact congrArg q (Subtype.ext (restrict_typeOver ..))

omit h fl rich in
theorem theorem92 : EliminationOfImaginaries := by
  intro K _ _ rich C E V B D τ f h
  obtain ⟨P, _, _, cls, k, iso, c⟩ := exists_classes (C := C) rich (flatType f) sep h
  have twist {E E' : Extension C.Ω} {B B'} (a : typeOver (E.j.comp C.j) B = τ) (b : typeOver (E'.j.comp C.j) B' = τ) :=
    exists_twist C.ρ rich C.fixed (b.trans a.symm)
  refine ⟨fun E _ _ => onPair_eq_zero rich (flatType f) sep h E, P, ‹_›, ‹_›, cls, k, iso, c, ⟨fun p q => ?_⟩, ?_⟩
  · obtain ⟨E, B, a, rfl⟩ := k.onto p; obtain ⟨E', B', b, rfl⟩ := k.onto q
    exact (twist a b).imp fun g e => by rw [k.smul g E a, e]
  intro K₀ E' B' t
  constructor <;> intro e
  · obtain ⟨g, q⟩ := twist rfl t
    rw [q, ← k.smul g E rfl] at e
    replace q := congrArg (TermValueList.restrict K₀.incl fun _ a => a) q
    simp only [restrict_typeOver] at q
    exact q.trans (congrArg₂ _ (SitedFieldEmbedding.ext fun _ _ X => congrArg (E.j ·) (C.ρ.fixedBy_apply.1 (K₀.incl_mem X) g e)) rfl)
  · have : CompactSpace (MulAction.stabilizer C.Γ (cls (typeOver E.j B))) :=
      isCompact_iff_compactSpace.1 (isClosed_eq (continuous_id.smul continuous_const) continuous_const).isCompact
    obtain ⟨g, q⟩ := exists_twist (C.ρ.restrict _) (i := K₀.incl) (.of_image K₀.incl (topHasPackingsAndExchange_of_range_le C rich ((C.fixed.ge.trans fun _ _ _ x =>
      C.ρ.fixedBy_apply.2 fun g _ => C.ρ.fixed_apply.1 x g).trans K₀.range_incl.ge))) ((C.ρ.fixed_restrict _).trans K₀.range_incl.symm) e
    exact q ▸ (k.smul g.1 E rfl).symm.trans g.2

end GaussianFoundations.Nullstellensatz.Imaginaries
