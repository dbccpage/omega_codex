import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.AtlasTranslates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.CoveredBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSymmetry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

section
variable {P E : Type} [Divisors P] [AddCommGroup E] {X X' : Summit.Model P d} {turn : (Unit → Special n) → P → P} (R : Footed 𝓖 X turn)

abbrev smallBase (B : Fibred 𝓖 X Unit) := range (emb B.Ω X.F)
abbrev onFibre (B : Fibred 𝓖 X Unit) := B.T.f ()

theorem comes_polytope {v : P → Val E} (h : ∀ ψ, R.Comes (v · ψ)) {D} (q : IsPolytope D) : R.Comes (D ∘ v) := by
  obtain ⟨s, ne, rfl⟩ := q
  exact mem_of_eq_of_mem (s := {u | R.Comes u}) (y := s.sup' ne fun ψ p => v p ψ) (funext fun _ => by simp) (Finset.sup'_mem {u | R.Comes u} (fun _ a _ => Footed.Comes.sup (R := R) a) s ne _ fun ψ _ => h ψ)

theorem mem_of_comes {K : Kind X'} (same : X.weak = X'.weak) (h : ∀ m φ, (X.val m · (R.map.exp m φ)) ∈ K.cone) {u} (c : R.Comes u) : u ∈ K.cone := Kind.limit_mem c.convex fun ε z => by
  obtain ⟨u, c, rfl⟩ := c
  obtain ⟨Q, q⟩ := R.model.exists_near c
  obtain ⟨m, l⟩ := ((R.map.near_pull q).3 ε z).exists
  exact ⟨_, Kind.polytope_mem (v := fun p => (X.val m p).comp (R.map.exp m)) (h m) (q.2 m), same ▸ l⟩

end

variable {P : Type} [Graph.Meets d P] [MulAction (Special n) P] {W : Counted P} (H : W.Fibres 𝓖 Unit) (χ : P → Chain n) (sym : Special n → W.Hom W.toSource)

structure IsTotal : Prop where
  shtukas (A : W.Atlas) : IsShtukas A.model χ
  dim : 2 * frank n - 2 + 1 = d
  χ_smul (g : Special n) (p) : χ (g • p) = resGL n g.toGL • χ p
  low {A : P → ℝ} : Graph.IsDivisor A → ∃ M > 0, ∀ᶠ m in 𝓝 1, ∀ g : Special n, resGL n g.toGL = m → ∀ c ≥ (0 : ℝ), Low χ (c * M) (c • A ∘ (g⁻¹ • ·))
  move (g) : IsMove (sym g) (g⁻¹ • ·)
  one : (sym 1).change.hom = .id _
  mul (g h) : (sym (g * h)).change.hom = (sym g).change.hom.comp (sym h).change.hom
  isLabel (g) : H.IsLabel (fun _ => resGL n g.toGL) (sym g).emb
  exp (g ψ) : (sym g).exp (H.hom.exp ψ) = H.hom.exp ψ
  exp_inclusion (g) (ψ : Exponent n) : (sym g).exp ((port H ()).exp ψ) = (port H ()).exp (resGL n g.toGL • ψ :)
  val (p) (ψ : Exponent n) : W.val p ((port H ()).exp ψ) = -(χ p).val ψ
  base (ψ) : ψ ∈ range H.hom.exp ↔ ψ (H.index ()) = 0
  legs : ∃ Δ, IsPolytope Δ ∧ ∃ t ≥ (0 : ℝ), t • (fun p => Δ ((W.val p).comp H.hom.exp)) = legs χ
  trivialUnits : ∃ o : ℝ →+ W.E, Function.Injective o ∧ ∀ t, IsTrivial H (o t)
  exceeds (C) : ∀ᶠ A in W.aligned, ∀ (good : IsGood P H C A) (S), ∀ E ∈ (rest A.places (H.index ())).line.cone, ∃ x ≥ (0 : ℝ), A.model.line.Effective (x • (good.fibred A.places S).line.Z - E)

structure IsSlower (C : H.base.Small) {A₀ : W.Atlas} (R : Footed 𝓖 A₀.model fun (g : Unit → Special n) p => (g ())⁻¹ • p) (G : Outline R.ready.B) : Prop where
  inscribes : A₀.model.NearlyContainsPolytopes
  label (g) : R.label g = (sym (g ())).change.hom
  factor (a) : onFibre R.ready.B a = H.f () a
  small : smallBase R.ready.B = range (emb (C.Field H.hom) W.F)
  mem (ψ : C.V) : H.hom.exp ψ ∈ exponents A₀
  mem_iff (φ) : φ ∈ G.E ↔ (port H ()).exp φ ∈ exponents A₀
  x (φ) : G.x () φ = W.x ((port H ()).exp φ.1)
  low : G.low = W.x '' {ψ ∈ exponents A₀ | ∀ i, ψ (H.index i) = 0}
  unit (ψ) : R.Comes (W.val · (H.hom.exp ψ))
  lower (ψ : W.E) : ψ (H.index ()) = 0 → R.Comes (W.val · ψ)
  chart (φ) : R.Comes (A₀.model.val R.ready.B.stage · (R.ready.B.exp φ))
  exceeds : ∀ E ∈ (rest A₀.places (H.index ())).line.cone, ∃ x ≥ (0 : ℝ), A₀.model.line.Effective (x • R.ready.B.line.Z - E)
  exp (m φ) : (R.map.exp m φ).1 (H.index ()) = 0
  base (m) : ∀ᶠ i in late, ∀ b ∈ (R.model.chart m).base i, ∃ φ a, R.map.change.hom b = W.x (R.map.exp m φ).1 * onBase H a

abbrev charts (A₀ A : W.Atlas) : Charts A.model.line := letI X := A₀.model.line; @Charts.mk _ _ _ _ X.E X.group X.module X.chart X.val X.unit X.mono X.dense X.vol_eq

theorem charts_model (A₀ A : W.Atlas) : (charts A₀ A).model = A₀.model.line := rfl

theorem eventually_exponent {A : W.Atlas} {ψ} : ψ ∈ exponents A ↔ ∀ᶠ m in atTop, ψ ∈ (A.piece m).V :=
  (Submodule.mem_iSup_of_directed _ A.mono.directed_le).trans ⟨fun h => eventually_atTop.2 (h.imp fun _ i _ l => A.mono l i), (·.exists)⟩

theorem exists_scalar {A : W.Atlas} {m ψ} (i : ψ ∈ (A.piece m).V) :
    ∃ φ, (∀ a : ℚ, (A.model.line.chart m).x (a • φ) = old A.model (W.x (a • ψ))) ∧ (A.model.line.val m · φ) = (W.val ·.1 ψ) :=
  ⟨A.model.toLine.exp m ⟨ψ, i⟩, fun a => (congrArg _ (map_rat_smul ..).symm).trans (((A.model.toLine.maps m).x _).symm.trans (congrArg (old A.model) ((A.piece m).x _))), A.model.toLine.val m _⟩

variable {H χ sym} (T : IsTotal H χ sym) {C : H.base.Small} {A₀ A : W.Atlas}

set_option maxHeartbeats 800000 in
abbrev IsTotal.moving (inscribes : A₀.model.NearlyContainsPolytopes) (Λ : Subgroup (Special n)) [Countable Λ] (h : ∀ g : Λ, EventuallyMapsCharts A₀ A (sym g)) : Moving A.model.line n :=
  have shift {g} (m : g ∈ Λ) := (h ⟨g, m⟩).exists_shift (T.move g)
  have same := (h 1).same.exists_shift isMove_same
  { P₀ := P, pr := Prod.fst, χ, total := A₀.model, shtukas := T.shtukas A₀, slower := charts A₀ A, toSlow := A₀.model.toLine, inscribes := inscribes.line
    toModel := andLine (π := id) (Atlas.hom (h 1).le ⟨(.inl ⟨·, fun _ => rfl⟩), id⟩ (fun _ => rfl) ⟨1, one_pos, fun _ => (one_mul _).ge⟩)
    turn g := Prod.map (g⁻¹ • ·) id, pr_action _ _ := rfl, turn_one := by ext <;> simp, turn_mul _ _ := by ext <;> simp [mul_smul]
    χ_smul := T.χ_smul, convex_smul g _ c := by simpa using (T.move g⁻¹).convex c
    low := T.low, labels := Λ, countable := ‹_›, label g := onLine (X := A.model) (sym g).change.hom, label_one := (congrArg _ T.one).trans (onLine_id (X := A.model))
    label_mul g h := (congrArg _ (T.mul g h)).trans (onLine_comp (X := A.model) ..), same := same.choose
    same_ring s := funext fun k => (same.choose_spec.1 k ((h 1).le k) s).trans <| by
      obtain ⟨z, e⟩ := UltraPower.mk_surjective late (s k)
      rw [same_hom, onLine_id (X := A.model), ← e]; exact UltraPower.map_mk ..
    shift m := (shift m).choose, shift_ring m := (h ⟨_, m⟩).maps.mono (shift m).choose_spec.1, shift_const m := (shift m).choose_spec.2.1, shift_smul m := (shift m).choose_spec.2.2
    scales m := (h ⟨_, m⟩).scales (T.move _)
    toFast := Summit.Model.Hom.line (π := id) (Atlas.hom (h 1).le ⟨(.inl ⟨·, fun _ => rfl⟩), id⟩ (fun _ => rfl) ⟨1, one_pos, fun _ => (one_mul _).ge⟩ : A₀.model.Hom A.model (· ∘ id)) }

namespace IsSlower
variable {R : Footed 𝓖 A₀.model fun (g : Unit → Special n) p => (g ())⁻¹ • p} {G : Outline R.ready.B} (S : IsSlower H sym C R G)
include S

theorem comes {E : Type} [AddCommGroup E] (f : E →+ H.base.E) {Δ} (q : IsPolytope Δ) : R.line.Comes fun p => Δ (((W.val p.1).comp H.hom.exp).comp f) := by
  simpa using (comes_polytope R (v := fun p => ((W.val p).comp H.hom.exp).comp f) (S.unit <| f ·) q).line 0

theorem mem_cone (le : ∀ m, (A₀.piece m).V ≤ (A.piece m).V) {u} : R.line.Comes u → u ∈ (rest A.places (H.index ())).line.cone :=
  mem_of_comes R.line (X' := A.places.model.line) rfl fun m (φ : _ × ℚ) =>
    Submodule.add_mem _ (Kind.fst_mem (val_mem_rest A.places (le m (R.map.exp m φ.1).2) (S.exp m φ.1))) (Kind.snd_mem φ.2)

theorem low_mem : ∀ b ∈ G.line.low, ∃ u, R.line.Comes u ∧ A₀.model.line.self.embed b ∈ A₀.model.line.self.secs u := by
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨ψ, ⟨i, z⟩, rfl⟩ := S.low.le m
  obtain ⟨k, i⟩ := (eventually_exponent.1 i).exists
  obtain ⟨φ, x, val⟩ := exists_scalar i
  specialize x 1
  rw [one_smul, one_smul] at x
  exact ⟨(W.val ·.1 ψ), by simpa using (S.lower ψ (z ())).line 0, mem_of_eq_of_mem (congrArg _ x.symm) ⟨_, Summit.Products.Lat.unit_mem A₀.model.line.self val.le, rfl⟩⟩

theorem box : A₀.model.line.Negligible R.ready.B.line.Z R.line.size :=
  let ⟨_, _, h⟩ := S.exceeds _ (S.mem_cone (fun _ => le_rfl) R.line.comes_size); .of_le R.ready.B.line.Z_nonneg h

theorem pads (m) : ∀ᶠ i in late, ∀ D, R.line.map.change.hom '' (R.line.model.chart m).variety.pad D i ⊆ field (G.line.low ∪ smallBase R.ready.B.line) := by
  let F := field (G.line.low ∪ smallBase R.ready.B.line)
  have x (φ) : old A₀.model (W.x (R.map.exp m φ).1) ∈ F :=
    subset_field _ (.inl ⟨_, S.low.ge ⟨_, ⟨Submodule.mem_iSup_of_mem m (R.map.exp m φ).2, fun _ => S.exp m φ⟩, rfl⟩, rfl⟩)
  refine (S.base m).mono fun i h D => ?_
  rintro _ ⟨_, ⟨_, ⟨φ : _ × ℚ, -, rfl⟩, _, ⟨b, j, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨ψ, a, e⟩ := h b j
  obtain ⟨y, k⟩ := S.small.ge ⟨_, C.emb_compatibility H.hom a⟩
  refine mem_of_eq_of_mem ((map_mul ..).trans (congrArg₂ (· * ·) (((R.line.map.maps m).x φ).trans (congrArg (new A₀.model φ.2 * old A₀.model ·) ((A₀.piece m).x _)))
    ((Line.Rational.lift_hom_emb _ _ R.map.change b).trans ((congrArg (old A₀.model) e).trans (map_mul ..))))) ?_
  exact F.mul_mem (F.mul_mem (subset_field _ (.inr ⟨_, R.ready.B.line_new _⟩)) (x _)) (F.mul_mem (x _) (subset_field _ (.inr ⟨_, (R.ready.B.emb_lineBase_eq_line_inclusion y).trans (congrArg _ k)⟩)))

theorem lower_le {V} (h : ExponentAvoidance H V) (le : ∀ ψ ∈ exponents A₀, ψ (H.index ()) = 0 → ψ ∈ V) :
    field (G.line.low ∪ smallBase R.ready.B.line) ≤ lined A₀.model (h.covered C) :=
  have x {ψ} (a b) := h.x_mem (C := C) (ψ := ψ) (by rw [h.zero ψ (le ψ a b)]; exact zero_mem _)
  field_le (isSub_field _) (union_subset (image_subset_iff.2 (S.low.le.trans (image_subset_iff.2 fun _ m => mem_lined_of_mem_field (X := A₀.model) (subset_field _ (x m.1 (m.2 ()))))))
    (lineBase_le R.ready.B (S.small.le.trans (C.range_le H.hom (.inl ⟨·, rfl⟩) fun ψ => x (S.mem ψ) (h.base _)))))

end IsSlower

theorem exists_hodge {X : Summit.Model P (d + 1)} (h : IsShtukas X χ) {Θ Θ' : Thetas n} (same : Θ.γ 0 = Θ'.γ 0) {E : Submodule ℚ (Exponent n)}
    (mem : ∀ j, ∀ φ ∈ Θ'.Φ j, ∃ ψ ∈ E, Θ.γ 0 + ψ.val = φ) {a : ℝ} (one : 1 < a) :
    ∃ s : Finset E, (∀ ψ ∈ s, Θ.γ 0 + ψ.1.val ∈ thetas n) ∧ ∃ U, (∀ m, X.AtMost (legs χ) (Θ.Q χ m) (a • U)) ∧ ∀ p, ∃ ψ ∈ s, U p = -(χ p).val ψ := by
  classical
  obtain ⟨_, near, small⟩ := Θ'.exists_small
  obtain ⟨j, small⟩ := (small (1 - a⁻¹) (sub_pos.2 (inv_lt_one_of_one_lt₀ one))).exists
  have := (Θ'.finite j).fintype
  choose ψ i e using fun φ : Θ'.Φ j => mem j φ φ.2
  refine ⟨.image (fun φ => ⟨_, i φ⟩) .univ, Finset.forall_mem_image.2 fun φ _ => (e φ).symm ▸ Θ'.subset j φ.2, Θ'.Q χ j, fun m =>
    h.atMost (Θ.isHull h.units m).convex.isDivisor (IsConvex.isDivisor (Divisors.smul_mem (by positivity) (Θ'.isHull h.units j).convex)) fun p g => ?_, fun p => ?_⟩
  · obtain ⟨φ, k, l⟩ := small 1 (mem_of_mem_nhds near) (one_mem _) 0 (.inl rfl) _ g
    rw [one_smul] at l
    exact (Θ.div_le χ g m 0).trans ((inv_mul_le_iff₀ (by positivity)).1 (by rw [same]; linarith [G_sub g (Θ'.mem 0) (Θ'.subset j k), le_hull (c := χ) (Θ'.finite j) k (Θ'.γ 0) p]))
  obtain ⟨φ, k, l⟩ := exists_vertex (c := χ) (Θ'.finite j) (Θ'.nonempty j) (Θ'.γ 0) p
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨φ, k⟩), l.symm.trans ?_⟩
  have := congrArg (χ p).G (e ⟨φ, k⟩)
  rw [map_add, same] at this
  change _ = -(χ p).G (ψ ⟨φ, k⟩).val; linarith

end FormsAsCovers.Summit.Robustness.Whole
