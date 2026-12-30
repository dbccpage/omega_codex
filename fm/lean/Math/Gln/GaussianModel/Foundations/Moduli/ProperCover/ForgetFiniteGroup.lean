import Gln.GaussianModel.Foundations.Moduli.Subcurve.Main
import Gln.GaussianModel.Foundations.Main

noncomputable section
namespace GaussianFoundations.Moduli.Proper
open Lin.Sub Filter Topology Set Sheaf Places Graphs MeasureTheory Galois Moduli.Subcurve Rules
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

variable (Z) in
def up : Flow.line →* Z := Z.realHom
variable (Z) in
def axis : Set Z := {z | Z.phase z = 1}

theorem up_apply (t) : up Z t = Z.real (Flow.line.pos t) := rfl
@[simp] theorem down_up (t) : Z.toLine (up Z t) = t := Flow.line.ext (by simp [up_apply])
@[simp] theorem exp_up (t) : Z.exp (up Z t) = Flow.line.exp t := Z.exp_real _
@[simp] theorem up_mem (t) : up Z t ∈ axis Z := by simp [axis, up_apply, Flow.phase_apply, Flow.real_neg]
theorem up_down {z : Z} (h : z ∈ axis Z) : up Z (Z.toLine z) = z := by
  have := Z.real_mul_phase z
  rw [show Z.phase z = 1 from h, mul_one] at this
  simpa [up_apply] using this

theorem isOpen_axis [Finite Z.ker] : IsOpen (axis Z) := by
  convert (isOpen_discrete ({1} : Set Z.ker)).preimage (Z.continuous_phase.subtype_mk Z.pos_phase) using 1
  ext; exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

structure Forget (c : Curve L Z) where
  B : L.Sub Unit
  alg : c.Alg B
  bdl : Bdl B
  off : On c.σ.sitesᶜ B
  gen {P : Class L} : P.IsCopyClosedClass → P B → ∀ g : Z.ker, P (c.A g)

variable [Finite Z.ker]

theorem nonempty_forget (c : Curve L Z) : Nonempty (Forget c) := by
  classical
  have ne z : c.A z ≠ ⊥ := fun e => by
    have k := congrArg (c.tr (Z.real 1) ·) e
    simp only [Curve.tr_code, c.tr_const (Class.bot _)] at k
    simpa using congrArg Z.pos (c.injective (k.trans e.symm))
  have all (s : Finset Z.ker) : ∃ B : L.Sub Unit, c.Alg B ∧ Bdl B ∧ B ≠ ⊥ ∧ ∀ P : Class L, P.IsCopyClosedClass → P B → ∀ g ∈ s, P (c.A g) := by
    induction s using Finset.induction with
    | empty => exact ⟨_, c.alg_code 1, c.bdl 1, ne 1, by simp⟩
    | insert g s _ ih =>
      obtain ⟨B, a, b, n, h⟩ := ih
      obtain ⟨π, i⟩ := exists_indep B (c.A g)
      have n' : perm π (c.A g) ≠ ⊥ := by rw [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]; exact ne g
      have both {P : Class L} (k : P.IsCopyClosedClass) (m : P (B ⊓ perm π (c.A g))) : P B ∧ P (c.A g) :=
        ⟨k.of_inf_pow i n' (by simpa), by simpa using k.perm π⁻¹ (k.of_inf_pow i.symm n (by simpa [inf_comm]))⟩
      refine ⟨B ⊓ perm π (c.A g), c.Alg.inf a (by simp), Bdl.inf b (Invariant.bdl_perm π (c.bdl _)), ?_, fun P k m =>
        (Finset.forall_mem_insert ..).2 ⟨(both k m).2, h P k (both k m).1⟩⟩
      rw [Ne, ← rk_eq_zero, i.rk_inf]
      exact mul_ne_zero (rk_eq_zero.not.2 n) (rk_eq_zero.not.2 n')
  have := Fintype.ofFinite Z.ker
  obtain ⟨B, a, b, -, h⟩ := all .univ
  obtain ⟨S, n, o⟩ := exists_on_of_continuous (continuous_const (X := ℝ) (y := B))
  obtain ⟨π, d⟩ := Site.exists_disjoint n c.σ.countable
  exact ⟨perm π B, by simpa, Invariant.bdl_perm π b, On.compl (On.image (o 0) π) d, fun k m g => h _ k (by simpa using k.perm π⁻¹ m) g (by simp)⟩

theorem real_pure {c : Curve L Z} {y : c.Point} (n : y.Normal) : volume {v | ∃ s, y.Pure v (up Z s)} ≠ 0 := fun h => by
  refine (isOpen_axis (Z := Z)).measure_ne_zero volume ⟨_, up_mem 1⟩ ?_
  rw [← n.preserving.measure_preimage isOpen_axis.nullMeasurableSet, withDensity_apply_eq_zero y.measurable_unit.ennreal_ofReal]
  refine measure_mono_null ?_ h
  exact fun v ⟨p, m⟩ => ⟨Z.toLine (y.offset v), by rw [up_down m]; exact Curve.Point.pure_of_unit (by simpa using p)⟩

namespace Forget
variable {c : Curve L Z} (b : Forget c) {X Y : L.Sub ι} {φ φ' ψ : Flow.line → ℝ} {J : L.Place → ℝ}

theorem alg_copy (g z) : c.Alg (perm g (c.tr z b.B)) := c.alg_perm.2 (c.alg_tr z b.alg)

def seed : Seed c := ⟨b.B, b.alg, b.bdl, b.off, fun u u' e =>
  let τ (u : Z) : PartialFieldEmb (⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ : SubField L) L := ⟨c.tr u, fun g _ _ => c.tr_perm _ g _⟩
  let F := Integers.agree (τ u) (τ u')
  have : c.tr u (c.A 1) = c.tr u' (c.A 1) := (b.gen (P := F.toClass) ⟨F.closed, F.perm_mem⟩ ⟨⟨b.alg, b.alg⟩, e⟩ 1).2
  c.injective (by simpa using this)⟩

def curve : Curve L .line where
  C := c.C
  A z := c.tr (up Z z) b.B
  bdl z := b.seed.curve.bdl _
  continuous := (c.continuous_tr _).comp (Z.continuous_real.comp Flow.line.continuous_pos)
  ht_le := ⟨ht b.B, fun z => by rw [(c.bundle_translate_and_height b.alg b.bdl _).2, mul_comm, exp_up]⟩
  injective s t e := by simpa using congrArg Z.toLine (b.seed.injective e)
  rk_translate u n g z K k := by simpa only [map_mul] using! b.seed.curve.rk_translate (up Z u) n g (fun i => up Z (z i)) K k
  σ := c.σ.restrict fun z => c.reg_of_alg (c.alg_tr _ b.alg)
  off z := c.on_tr _ b.off
  exists_generic D G l n n' := by
    obtain ⟨y, pure, d, const, copy⟩ := (c.normal.and (b.seed.eventually_dom l n n')).exists
    refine ⟨fun z => y (c.tr (up Z z) b.B), ⟨fun _ => y.const _, fun n g z K m k => ?_⟩,
      fun h => real_pure pure (measure_mono_null (by rintro v ⟨s, p⟩; exact ⟨s, fun z => by simpa only [map_mul] using! p.val_tr (up Z z) d⟩) h)⟩
    have a i : y.Dom (perm (g i) (c.tr (up Z (z i)) b.B)) := copy _ (m i) _
    refine .trans ?_ (y.emb.rk_eq (y.Dom.inf (y.Dom.pi a) (const k)))
    rw [y.emb.map_inf (y.Dom.pi a) (const k), y.emb.map_pi a]; simp [l k]

theorem alg_le : b.curve.Alg ≤ c.Alg := Constants.algebraic_mono fun _ => c.alg_tr _ b.alg

theorem tr_eq (u) (h : b.curve.Alg X) : b.curve.tr u X = c.tr (up Z u) X :=
  b.curve.alg_ext (b.curve.tr u) ((c.tr (up Z u)).restrict b.alg_le) (fun _ h => (b.curve.tr_const h).trans (c.tr_const h).symm)
    (fun g z => by
      rw [b.curve.tr_perm, b.curve.tr_code]
      exact ((c.tr_perm ..).trans (congrArg _ ((c.tr_tr ..).trans (by rw [← map_mul]; rfl)))).symm) h

theorem alg_ker (g : Z.ker) : b.curve.Alg (c.A g) :=
  b.gen ⟨b.curve.closed_alg, fun _ _ => b.curve.alg_perm.2⟩ (by simpa using show b.curve.Alg (c.tr (up Z 1) b.B) from b.curve.alg_code 1) g

theorem regular (h : b.curve.Regular J) : c.Regular J :=
  h.imp fun _ h => ⟨fun n => Constants.sheaves_mono (fun _ => c.reg_of_alg (c.alg_tr _ b.alg)) (h.1 n), h.2⟩

theorem van_eq (h : b.curve.Regular J) (k) : b.curve.σ.van k J = c.σ.van k J := by
  obtain ⟨I, d, t, -⟩ := Vanishing.exists_dom b.curve.σ h countable_empty
  have := tendsto_nhds_unique (b.curve.σ.vanLaws.tendsto d t k)
    (c.σ.vanLaws.tendsto (fun n => ⟨Constants.sheaves_mono (fun _ => c.reg_of_alg (c.alg_tr _ b.alg)) (d n).1, (d n).2⟩) t k)
  ext x; simpa using SetLike.ext_iff.1 this fun p => x p.1

structure Over (y : c.Point) (y' : b.curve.Point) : Prop where
  fine : y.Fine
  fine' : y'.Fine
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L.Sub ι) : y' X = y X
  pure {v s} : y.Pure v (up Z s) ↔ y'.Pure v s

theorem exists_over {p : c.Point → Prop} {p' : b.curve.Point → Prop} (h : ∀ᶠ y in c.generic, p y) (h' : ∀ᶠ y in b.curve.generic, p' y) :
    ∃ y y', b.Over y y' ∧ p y ∧ p' y' := by
  obtain ⟨P, a, n, h'⟩ := b.curve.eventually_iff.1 (Curve.fine.and (h'.and (eventually_all.2 fun g => b.curve.eventually_dom (b.alg_ker g))))
  obtain ⟨D, G, l, n, n', one, le⟩ := b.curve.exists_over a n
  obtain ⟨y, fine, h, d, const, copy⟩ := (Curve.fine.and (h.and (b.seed.eventually_dom l n n'))).exists
  have closed : (b.curve.Over D G).Closed := Class.closed_span _ _
  have dom : b.curve.Over D G ≤ y.Dom := y.closed.span_le.2 ⟨const, fun p => copy _ p.1.2 _⟩
  have alg : b.curve.Over D G ≤ b.curve.Alg := b.curve.closed_alg.span_le.2 ⟨fun _ _ _ h => b.curve.alg_of_const (l h), by simp⟩
  have self {g} (m : g ∈ G) z : b.curve.Over D G (perm g (b.curve.A z)) :=
    Class.span_self D (fun p : G × Flow.line => perm p.1.1 (b.curve.A p.2)) (⟨g, m⟩, z)
  let y' : b.curve.Point :=
    { Dom := b.curve.Over D G
      emb := y.emb.restrict dom
      closed := closed
      dom_code z := by simpa using self one z
      dom_tr u X h := (((b.curve.tr u).closed_preimage b.curve.closed_alg closed).span_le.2
        ⟨fun _ _ _ h => ⟨b.curve.alg_of_const (l h), by simpa [l h] using Class.le_span _ _ h⟩,
          fun p => ⟨alg (self p.1.2 _), by simpa using self p.1.2 _⟩⟩ h).2
      dom_le k const code := k.span_le.2 ⟨fun _ _ _ h => const ⟨Class.le_span _ _ h, l h⟩, fun p => code _ _ (self p.1.2 _)⟩
      const := y.const
      map_const := y.map_const
      map_perm := y.map_perm }
  refine ⟨y, y', ⟨fine, (h' y' le).1, dom, fun _ => rfl, fun {v s} => ⟨fun p z => ?_, fun p z => ?_⟩⟩, h, (h' y' le).2.1⟩
  · have := p.val_tr (up Z z) d
    rwa [← map_mul] at this
  · let g : Z.ker := ⟨_, Z.pos_phase z⟩
    have := p.val_tr (Z.toLine z) ((h' y' le).2.2 g)
    have e : g.1 * up Z (Z.toLine z) = z := by rw [up_apply, ← Z.real_comm]; simp [g]
    rwa [b.tr_eq _ (b.alg_ker g), b.tr_eq _ (b.alg_ker g), c.tr_code, c.tr_code, map_mul, ← mul_assoc, e] at this

variable (Z) in
def lift (ρ : ℝ) (φ : Flow.line → ℝ) : Z → ℝ := (axis Z).indicator ((ρ • φ) ∘ Z.toLine)

theorem isProfile_lift {ρ} (r : 0 ≤ ρ) (p : IsProfile φ) : IsProfile (lift Z ρ φ) :=
  have q := Integers.Box.isProfile_comp Z.toLine (p.smul r)
  ⟨indicator_nonneg fun _ _ => q.nonneg _, q.integrable.indicator isOpen_axis.measurableSet, q.compact.mono (by simp [lift])⟩

theorem exists_ratio : ∃ ρ > 0, ∀ {p : c.Point → Prop} {p' : b.curve.Point → Prop}, (∀ᶠ y in c.generic, p y) → (∀ᶠ y in b.curve.generic, p' y) →
    ∃ y y', b.Over y y' ∧ (∀ φ, y.graph (lift Z ρ φ) =ᵐ[volume] y'.graph φ) ∧ p y ∧ p' y' := by
  let X := b.curve.B
  have a : b.curve.Alg X := b.curve.alg_of_expr b.curve.expr_B
  let R ρ := 0 < ρ ∧ ∀ t, b.curve.drift X X (t / ρ) = c.drift X X t
  have key {p : c.Point → Prop} {p' : b.curve.Point → Prop} (h : ∀ᶠ y in c.generic, p y) (h' : ∀ᶠ y in b.curve.generic, p' y) :
      ∃ y y', b.Over y y' ∧ (∀ᵐ v, 0 < y'.unit v → 0 < y.unit v ∧ R (y'.unit v / y.unit v)) ∧ p y ∧ p' y' := by
    obtain ⟨y, y', o, ⟨e, h⟩, e', h'⟩ := b.exists_over ((c.eventually_drift (b.alg_le a) (b.alg_le a)).and h) ((b.curve.eventually_drift a a).and h')
    refine ⟨y, y', o, o.fine.ae_unit_pos.mono fun v u pos => ?_, h, h'⟩
    have pure := o.pure.2 (Curve.Point.pure_of_unit pos)
    replace u := u ⟨_, trivial, pure⟩
    refine ⟨u, by positivity, fun t => ?_⟩
    replace e := e v u 1 (y.offset v) t
    replace e' := e' v pos 1 (y'.offset v) (t / (y'.unit v / y.unit v))
    simp only [pure.offset_eq, one_mul, mul_inv_cancel, inv_one, Curve.tr_one, Flow.exp_one, o.apply] at e e'
    rw [← e, ← e', b.tr_eq _ a]; congr 1; field_simp
  obtain ⟨y, y', o, h, -⟩ := key (eventually_true _) (eventually_true _)
  obtain ⟨v, u, r⟩ := o.fine'.exists_place h
  replace r := (r u).2
  generalize y'.unit v / y.unit v = ρ at r
  refine ⟨_, r.1, fun h h' => ?_⟩
  obtain ⟨x, x', o, e, h⟩ := key h h'
  refine ⟨x, x', o, fun φ => ?_, h⟩
  filter_upwards [e, o.fine'.ae_unit_pos] with w s pos
  obtain z | u := (x'.unit_nonneg w).eq_or_lt'
  · obtain z' | u := (x.unit_nonneg w).eq_or_lt'
    · simp [Curve.Point.graph, z, z']
    have : x.offset w ∉ axis Z := fun m => (pos ⟨Z.toLine (x.offset w), trivial, o.pure.1 (by rw [up_down m]; exact Curve.Point.pure_of_unit u)⟩).ne' z
    simp [Curve.Point.graph, z, lift, this]
  obtain ⟨q, s⟩ := s u
  have e t := (r.2 t).trans (s.2 t).symm
  have := (div_eq_iff q.ne').1 ((le_of_drift _ r.1 s.1 e).antisymm (le_of_drift _ s.1 r.1 fun t => (e t).symm))
  simp [Curve.Point.graph, (o.pure.2 (Curve.Point.pure_of_unit u)).offset_eq, lift, this]; ring

theorem boxIntegral_le (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ)
    (z : ∀ σ θ, GraphBoxes.ℓ c (ψ σ) ((Flow.line.exp σ)⁻¹ * φ' θ) (φ (σ * θ)) = 0) : boxIntegral (GraphBoxes.ℓ b.curve) ψ φ' φ ≤ 0 := by
  obtain ⟨ρ, r, pair⟩ := b.exists_ratio
  have s {φ} (p : IsProfile φ) := isProfile_lift (Z := Z) r.le p
  have K_eq {φ} (p : IsProfile φ) (k) : c.K k (lift Z ρ φ) = b.curve.K k φ := by
    obtain ⟨y, y', o, e, -⟩ := pair (eventually_true _) (eventually_true _)
    rw [← y.emb.eq_iff (o.fine.dom_K (s p) k) (o.dom (o.fine'.dom_K p k)), o.fine.apply_K (s p), ← o.apply, o.fine'.apply_K p, b.van_eq (o.fine'.regular p)]
    exact Vanishing.van_congr _ (e φ) k
  obtain ⟨y, y', o, e, f, f'⟩ := pair (GraphBoxes.Λ_eq (s h) (s p') (s p)) (GraphBoxes.Λ_eq h p' p)
  have : y.Λ (lift Z ρ ψ) (lift Z ρ φ') (lift Z ρ φ) = y'.Λ ψ φ' φ := by simp only [Curve.Point.Λ, K_eq h, K_eq p, o.apply, excMod_congr (e φ')]
  rw [← f', ← this, f]
  refine integral_nonpos fun (σ, θ) => (mul_eq_zero_of_right _ ?_).le
  by_cases m : θ ∈ axis Z ∧ σ * θ ∈ axis Z
  · have k : σ ∈ axis Z := by simpa [axis, show Z.phase θ = 1 from m.1] using m.2
    have := z (Z.toLine σ) (Z.toLine θ)
    rw [Z.toLine.exp_map] at this
    simp [lift, m, k, mul_left_comm _ ρ, GraphBoxes.smul _ _ _ r, this]
  · refine box_eq_zero c ((s h).1 _) (mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le ((s p').1 _)) ((s p).1 _) ?_
    obtain m | m := not_and_or.1 m <;> simp [lift, m]

theorem smooth (h : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → GraphBoxes.ℓ c (x + y) x y = 0) {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    GraphBoxes.ℓ b.curve (y + x) y x = 0 := by
  refine closure_minimal (s := Ioi (y + x)) (t := {m | GraphBoxes.ℓ b.curve m y x = 0}) (fun m (l : _ < m) => ?_)
    (isClosed_eq (GraphBoxes.continuous.comp (f := fun m => (m, y, x)) (by fun_prop)) continuous_const) (by simp)
  obtain ⟨A, t, one, -⟩ := b.curve.square.energy.exists_peak 1 one_pos
  replace t := t.smul (t := m) (by linarith)
  have k : Continuous fun σ => (Flow.line.exp σ)⁻¹ := .inv₀ (by fun_prop) fun _ => (Flow.line.exp_pos _).ne'
  obtain ⟨δ, pos, near⟩ := Metric.eventually_nhds_iff.1
    (ContinuousAt.eventually_lt (x₀ := 1) (f := fun σ => (Flow.line.exp σ)⁻¹ * y + x) ((k.mul_const y).add_const x).continuousAt
      t.continuous.continuousAt (by simp [one]; linarith))
  obtain ⟨α, u, one', le, small⟩ := b.curve.square.energy.exists_peak 1 (half_pos pos)
  have fin : b.curve.square.Fin (m • A) := t.fin
  have p : IsProfile α := (Square.Fin.isOpen u.fin).profile
  simpa [one, one'] using box_of_integral fin.1.profile (p.smul hy) (p.smul hx) t.continuous
    (u.continuous.const_smul y) (u.continuous.const_smul x) <| b.boxIntegral_le fin.1.profile (p.smul hy) (p.smul hx) fun σ θ => by
    have e := Flow.line.exp_pos σ
    have n₁ := (p.smul hx).1 (σ * θ)
    have n₂ := mul_nonneg (inv_pos.2 e).le ((p.smul hy).1 θ)
    by_cases z : α θ = 0 ∨ α (σ * θ) = 0
    · exact box_eq_zero c (fin.1.1 σ) n₂ n₁ (by rcases z with z | z <;> simp [z])
    refine le_antisymm ((GraphBoxes.mono (le_trans ?_ (near (y := σ) ?_).le) le_rfl le_rfl).trans (h n₂ n₁).le) (GraphBoxes.nonneg ..)
    · gcongr; exacts [mul_le_of_le_one_right hy (le θ), mul_le_of_le_one_right hx (le _)]
    · rw [← dist_mul_right σ 1 θ, one_mul]
      linarith [dist_triangle_right (σ * θ) θ 1, small _ (not_or.1 z).1, small _ (not_or.1 z).2]

end Forget
end GaussianFoundations.Moduli.Proper
