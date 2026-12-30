import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.SlowerAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.EffectiveDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.OddFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.HeightBoundsTranslates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.BaseMajorant

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField Diagonal.True
open GaussianFoundations (Lin World)
open FormsAsCovers.Cover.Model (Special)
open Robustness.Whole (IsTotal IsSlower)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n o d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

open Counted Far.Halves in
theorem _root_.FormsAsCovers.Summit.Robustness.Whole.exists_isSlower {P : Type} [Meets d P] [MulAction (Special n) P] {W : Counted P} {H : W.Fibres 𝓖 Unit} {χ sym C} (T : IsTotal H χ sym) {A : W.Atlas}
    {R : Footed 𝓖 A.model fun (g : Unit → Special n) p => (g ())⁻¹ • p} {good : IsGood P H C A} {S} (eq : R.ready.B = good.fibred A.places S) (even : Kept.IsEven H A)
    (inscribes : A.model.NearlyContainsPolytopes) (label : R.label = fun g => (sym (g ())).change.hom) (unit : ∀ ψ, R.Comes (W.val · (H.hom.exp ψ)))
    (exceeds : ∀ E ∈ (rest A.places (H.index ())).line.cone, ∃ x ≥ (0 : ℝ), A.model.line.Effective (x • (good.fibred A.places S).line.Z - E))
    (base : ∀ m, (∀ φ, (R.map.exp m φ).1 ∈ Set.range H.hom.exp) ∧ ∀ᶠ i in Variety.late, ∀ b ∈ (R.model.chart m).base i, ∃ φ a, R.map.change.hom b = W.x (R.map.exp m φ).1 * onBase H a) :
    ∃ G, IsSlower H sym C R G := by
  have := even.exists_outline (fun φ _ => (T.base _).1 ⟨φ, rfl⟩) good A.places S
  rw [← eq] at this
  exact this.imp fun G ⟨a, b, c⟩ => ⟨inscribes, congrFun label, fun _ => by rw [eq], by rw [eq], fun ψ => Submodule.mem_iSup_of_mem _ (good.stage.choose_spec.1 ψ),
    fun φ => (a φ).trans Unique.forall_iff, b (), c, unit, fun ψ z => ((T.base ψ).2 z).elim fun _ e => e ▸ unit _, by rw [eq]; exact (unit ·.1), eq ▸ exceeds,
    fun m φ => (T.base _).1 ((base m).1 φ), (base · |>.2)⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S} (full : T.IsFull) {P α : Type} [Divisors P] [Fintype α]

local notation "𝔠" => fun p => Pair.chain (Prod.fst (place T p))

theorem mem_lower (ψ) : ψ ∈ Set.range full.hom.exp ↔ ψ (some true) = 0 := ⟨fun ⟨φ, e⟩ => e ▸ exp_fibre full φ, fun z => ⟨fun j => ψ (Core.lower j), funext <| by
  rintro (_ | _ | _) <;> simp [Core.IsFull.hom, Powers.expMap, z]⟩⟩

open GaussianFoundations.Laurent in
theorem isMove (g : Special n) : Robustness.Whole.IsMove (W := T.counted) (T.symmetry g) (g⁻¹ • ·) :=
  ⟨fun a => (T.source.scalars.adjoins.tower a).subst (motive := fun x => (T.symmetry g).change.hom x = x) <| ((T.symmetry g).change_emb _).trans
    (congrArg _ (Op.graph_inj.1 ((graph_ofFEmb ..).trans (T.acts.const g ((Grand.Volume.const_iff T.source.k).2 ⟨a, rfl⟩))))), T.moves.convex _,
    fun p ψ => by simpa only [smul_inv_smul] using! T.val_symmetry g (g⁻¹ • p) ψ, (T.moves.bound g⁻¹).imp fun _ => .imp_right fun l p => (l p).2⟩

open GaussianFoundations.Laurent in
theorem symmetry_one : (T.symmetry 1).change.hom = .id _ := Generates.ext T.source.scalars.generates fun
  | .inl a => ((T.symmetry 1).change_emb a).trans (congrArg _ (Op.graph_inj.1 ((graph_ofFEmb ..).trans (T.acts.one_apply _))))
  | .inr ψ => ((T.symmetry 1).change_x ψ).trans <| congrArg _ <| funext <| by
    rintro (_ | _ | _); exacts [rfl, rfl, by change resGL n (1 : Special n).toGL • (show Exponent n from ψ (some true)) = _; simp]

open GaussianFoundations.Laurent in
theorem symmetry_mul (g h) : (T.symmetry (g * h)).change.hom = (T.symmetry g).change.hom.comp (T.symmetry h).change.hom := Generates.ext T.source.scalars.generates <| by
  rintro (a | ψ)
  · exact ((T.symmetry _).change_emb a).trans (.trans (congrArg _ (Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact T.acts.mul_apply ..)))
      ((congrArg (T.symmetry g).change.hom ((T.symmetry h).change_emb a)).trans ((T.symmetry g).change_emb _)).symm)
  simp only [Sum.elim_inr, OpHom.comp_apply, Source.Hom.change_x]
  refine congrArg _ (funext ?_)
  rintro (_ | _ | _); exacts [rfl, rfl, show resGL n (g * h).toGL • (show Exponent n from ψ (some true)) = _ by rw [map_mul, map_mul, mul_smul]; rfl]

theorem exists_trivialUnits : ∃ o : ℝ →+ T.counted.E, Function.Injective o ∧ ∀ t, Far.Halves.IsTrivial (W := T.counted) full.fibres (o t) := by
  obtain ⟨o, inj, h⟩ := Robustness.Whole.exists_trivialUnits 𝓗
  refine ⟨(T.source.has (some false)).exp.comp o, (T.source.has (some false)).injective.comp inj, fun t => ⟨(mem_lower full _).2 rfl, ?_, fun p => ?_⟩⟩
  · exact (congrArg (T.source.monos.Mono _) (funext fun _ => map_one (T.source.𝓚.op (some false)))).mp (T.source.𝓚.mono_op T.source.𝓢 (j := some false) (h t).1)
  change Over.val (T.place p) (-((0 + Total.legs n 0, o t), 0)) = _
  rw [map_neg]; simpa [Over.val, Pair.val] using! (h t).2 (T.place p).1.det

theorem eventually_exceeds (C) : ∀ᶠ A in T.counted.aligned, ∀ (good : Counted.IsGood (W := T.counted) T.P full.fibres C A) (S),
    ∀ E ∈ (Far.Halves.rest A.places (full.fibres.index ())).line.cone, ∃ x ≥ (0 : ℝ), A.model.line.Effective (x • (good.fibred A.places S).line.Z - E) :=
  (@Robustness.Whole.eventually_exceeds _ _ _ _ _ (T.toBase full) C.V C.chart.finite).mono fun A h good S _ m =>
    have c := Far.Halves.Kind.convex m
    Robustness.Whole.effective_line (good.fibred A.places S) c <| (h (good.fibred A.places S).isPolytope_cube (Finset.sum_nonneg fun _ _ => le_sup_right) (div_pos (good.box_pos A.places S) (by positivity))
      (Robustness.Whole.convex_zero c) (Robustness.Whole.isLimit_of_mem (B := T.toBase full) (fun ψ => (mem_lower full ψ).2) m)).imp fun _ => .imp_right fun k =>
        k.mono (le_of_eq (congrArg (_ • · - _) (funext fun _ => Finset.sum_apply ..)))

set_option maxHeartbeats 800000 in
theorem isTotal : IsTotal (W := T.counted) full.fibres 𝔠 T.symmetry where
  shtukas := isShtukas T
  dim := by have := T.rank; omega
  χ_smul g p := congrArg (·.1.chain) (T.moves.eq g p)
  low := T.exists_low
  move := isMove
  one := symmetry_one
  mul := symmetry_mul
  isLabel := full.isLabel
  exp := full.symmetry_exp
  exp_inclusion g ψ := funext <| by rintro (_ | _ | _) <;> rfl
  val p ψ := by change Over.val (T.place p) (-((ψ + Total.legs n 0, 0), 0)) = _; rw [map_neg]; simp [Over.val, Pair.val]
  base := mem_lower full
  legs := let ⟨Δ, q, _, e⟩ := exists_legs_polytope full; have log := Real.log_pos one_lt_two; ⟨Δ, q, _, (inv_pos.2 log).le, (inv_smul_eq_iff₀ log.ne').2 e⟩
  trivialUnits := exists_trivialUnits full
  exceeds := eventually_exceeds full

theorem exists_polarisationWithoutLines_over (large : HasGauge full o) {A₀ : (T.innerBase full).counted.Atlas} {X : Summit.Model P d} {π : P → T.P} {Γ : Set (Special n)} {turn : (α → Special n) → P → P} {label}
    (low : ∃ v, Exact.IsBasePolytope (T.place · |>.1.det) 0 ((T.innerBase full).pull v) ∧ A₀.model.Pseudo (v - majorant)) (count : Γ.Countable) (h : Ready 𝓖 X (Γ ∪ Γ⁻¹) turn label)
    {f : A₀.model.Hom X ((T.innerBase full).pull · ∘ π)} (flow_over_base : h.Φ.Footing f) (onto : Function.Surjective π) (moves : ∀ g, ∃ k : Special n, ∀ p, π (turn g p) = k • π p)
    (label_inv : ∀ g m φ, label g (label g⁻¹ ((X.chart m).x φ)) = (X.chart m).x φ) (turn_inv : ∀ g p, turn g (turn g⁻¹ p) = p) (pulls : ∀ g, Exact.Pulls (turn g))
    (glides : IsBoundedNearIdentity (𝓝 1) turn X.weak) (envelops : ∀ {u}, IsConvex u → HasConvexEnvelope (𝓝 1) turn X.weak u)
    (const : ∀ {t}, 0 < t → ∀ a, h.Φ.hom t (Variety.emb X.k _ a) = Variety.emb X.k _ a) :
    ∃ R : Far.ModelWithoutLines o 𝓖 X turn (fun p => (T.place (π p)).1.det), R.ready.B = h.B ∧ (R.ready.Φ.hom = h.Φ.hom ∧ R.Γ = Γ ∪ Γ⁻¹) ∧ R.label = label ∧
      ∀ p : ∀ (Q) [Divisors Q] (e) (X₀ : Summit.Model Q e) (pull), X₀.Hom X pull → Prop, p _ _ _ _ f → p _ _ _ _ R.map := by
  let B := T.innerBase full
  have size : B.pull majorant = B.size := Counted.Base.descends_size.pull_eq
  refine ⟨{ Γ := _, countable := count.union (count.preimage inv_injective), inv_mem m := by simpa [or_comm] using m, label, ready := h, label_inv, turn_inv, pulls, glides, envelops, const, map := f, flow_over_base
            onto q := (onto q.1).imp fun p e u => (congrArg (B.pull u) e).trans (Counted.Base.pull_val q), fixed g u c := funext fun p => ?_, unit φ := ?_
            gauge := large.2.imp fun C => .imp_right fun l f p => (size ▸ l f (π p) : _ ≤ _ * (C * B.pull majorant (π p))), order := large.1, low := ?_ }, rfl, ⟨rfl, rfl⟩, rfl, fun _ => id⟩
  · obtain ⟨k, e⟩ := moves g
    have same : B.val (k • π p) = B.val (π p) := AddMonoidHom.ext fun ψ => (congrArg (T.val _) (full.symmetry_exp k ψ)).symm.trans (T.val_symmetry k _ _)
    refine (congrArg _ (e p)).trans (eq_of_forall_dist_le fun ε z => ?_)
    obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (weak (k • π p) + weak (π p))
    obtain ⟨Δ, -, l⟩ := Counted.Base.Descends.limit c δ pos
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith! [abs_le.1 (same ▸ l (k • π p)), abs_le.1 (l (π p))]
  · obtain ⟨ψ, e⟩ := T.exists_exp full φ
    have k := Counted.Base.descends_unit (B := B) ψ
    exact ⟨_, k.isConvex, funext fun p => (congrFun k.pull_eq _).trans (e _)⟩
  obtain ⟨v, built, k⟩ := low
  exact ⟨_, built.comp π, (congrArg X.Pseudo (congrArg (· ∘ π) (map_sub B.pull ..))).mp (k.pull f)⟩

structure IsInnerBase {A : T.counted.Atlas} {turn : (Unit → Special n) → T.P → T.P} (R : Footed 𝓖 A.model turn) : Prop where
  size_eq : R.size = (T.innerBase full).size
  comes (u) : R.Comes u ↔ (T.innerBase full).Descends u
  size : R.IsInner R.size
  unit (ψ) : R.IsInner (T.val · (full.hom.exp ψ))

theorem isInnerBase {A : T.counted.Atlas} {turn : (Unit → Special n) → T.P → T.P} {R : Footed 𝓖 A.model turn} (size : R.size = (T.innerBase full).size)
    (comes : ∀ u, R.Comes u ↔ (T.innerBase full).Descends u) (dense : ∀ {Δ}, IsPolytope Δ → ∀ ε > 0, ∃ m Q, IsPolytope Q ∧
      ∀ p, |R.pull (Q ∘ R.model.val m) p - Δ ((T.val p).comp full.hom.exp)| ≤ ε * R.size p) : IsInnerBase full R := by
  have key {u} (h : (T.innerBase full).Descends u) (near : ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, u p - Δ ((T.val p).comp full.hom.exp) ∈ Set.Icc 0 (ε * majorant p)) : R.IsInner u := by
    refine ⟨(comes u).2 h, fun ε z => ?_⟩
    obtain ⟨Δ, q, a⟩ := near _ (half_pos z)
    obtain ⟨m, Q, q, b⟩ := dense q _ (half_pos z)
    refine ⟨_, R.isCharted q, fun p => ?_⟩
    have x : ε * R.size p ≤ ε * majorant p := mul_le_mul_of_nonneg_left (size ▸ (T.innerBase full).le p) z.le
    constructor <;> linarith [(a p).1, (a p).2, abs_le.1 (b p), mul_le_mul_of_nonneg_left (A.model.le_weak p) z.le]
  exact ⟨size, comes, size ▸ key Counted.Base.descends_size (T.isTame full).below, fun ψ => key (Counted.Base.descends_unit (B := T.innerBase full) ψ) fun ε z =>
    ⟨_, Toric.isPolytope_lin ψ, fun p => Set.mem_of_eq_of_mem (sub_self _) ⟨le_rfl, (mul_pos z (majorant_pos p)).le⟩⟩⟩

set_option maxHeartbeats 1600000 in
theorem eventually_slow (gen : Powers.HasGenerators S.F.consts) (large : HasGauge full o) (C) : ∃ Γ, Set.Countable Γ ∧ ∀ᶠ A in T.counted.aligned,
    ∃ R : Far.ModelWithoutLines o 𝓖 A.model (fun (g : Unit → Special n) p => (g ())⁻¹ • p) (T.place · |>.1.det),
      R.Γ = Γ ∧ IsInnerBase full R.toFooted ∧ ∃ G, IsSlower (W := T.counted) full.fibres T.symmetry C R.toFooted G := by
  let B := T.innerBase full
  obtain ⟨⟨Γ, count, ready⟩, A₀, ⟨low, dense⟩, flow_over_base⟩ := And.intro (true_total (layered T.rank full.left) gen full)
    (((eventually_legs full).and (B.counted.eventually_dense (inner_dense full))).and (Counted.eventually_flow_over_base (P' := T.P) (W := T.counted) (W₀ := B.counted) full.fibres B.hom rfl C)).exists
  refine ⟨Γ ∪ Γ⁻¹, count.union (count.preimage inv_injective), ?_⟩
  filter_upwards [B.eventually_hom A₀, A₀.eventually_maps (W' := T.counted) B.hom, Counted.aligned_le (ready (Γ ∪ Γ⁻¹) Set.subset_union_left (count.union (count.preimage inv_injective)) C),
    Counted.aligned_le (Far.Halves.Kept.eventually_isEven (W := T.counted) full.fibres), Counted.aligned_le T.eventually_inscribes, eventually_exceeds full C]
  rintro A ⟨f₀, -⟩ maps ⟨h, good, S, a, b⟩ even inscribes exceeds
  have val (ψ) := (Counted.Base.descends_unit (B := B) ψ).pull_eq.symm
  let f := Counted.Atlas.hom (A := A₀) (B := A) (f := B.hom) maps B.isPull val f₀.weak
  obtain ⟨R, eq, ⟨-, group⟩, label, k⟩ := exists_polarisationWithoutLines_over full large (π := id) (f := f) low count h (flow_over_base (Y := A.places) good S h.Φ f a b rfl val) Function.surjective_id
    (fun _ => ⟨_, fun _ => rfl⟩) (fun g m φ => by erw [(A.piece m).x φ, (T.symmetry _).change_x, (T.symmetry _).change_x]; exact congrArg _ (funext fun _ => moves_inv ..))
    (by simp) (fun _ _ => T.moves.convex _) (T.glides ()) (T.envelops ()) (b ▸ flow_const full full.hom fun p _ => full.fibres.flow p _)
  have comes : R.size = B.size ∧ ∀ u, R.Comes u ↔ B.Descends u := k (fun _ _ _ _ pull _ => pull majorant = B.size ∧ ∀ u, (∃ v, IsConvex v ∧ pull v = u) ↔ B.Descends u)
    ⟨Counted.Base.descends_size.pull_eq, fun u => ⟨fun ⟨_, c, e⟩ => e ▸ c, fun c => ⟨_, c.isConvex, c.pull_eq⟩⟩⟩
  have inner := isInnerBase full comes.1 comes.2 <| k (fun _ _ _ X pull _ => ∀ {Δ}, IsPolytope Δ → ∀ ε > 0, ∃ m Q, IsPolytope Q ∧
    ∀ p, |pull (Q ∘ X.val m) p - Δ ((T.val p).comp full.hom.exp)| ≤ ε * pull majorant p) fun q ε z => (dense q ε z).imp fun _ => .imp fun _ => .imp_right fun l p =>
      le_of_eq_of_le (congrArg (|_ - ·|) (congrFun (Counted.Base.pull_toric (B := B) q.toric) p).symm) (B.isPull.abs_sub_le l p)
  refine ⟨R, group, inner, Robustness.Whole.exists_isSlower (isTotal full) (eq.trans a) even inscribes label (fun ψ => (comes.2 _).2 (Counted.Base.descends_unit (B := B) ψ)) (exceeds good S) <|
    k (fun _ _ _ X _ f => ∀ m, (∀ φ, (f.exp m φ).1 ∈ Set.range full.hom.exp) ∧ ∀ᶠ i in Variety.late, ∀ b ∈ (X.chart m).base i,
      ∃ φ a, f.change.hom b = T.counted.x (f.exp m φ).1 * Far.Halves.onBase (W := T.counted) full.fibres a) fun m => ⟨fun φ => ⟨φ.1, rfl⟩,
        ((A₀.piece m).exists_terms.choose_spec 1 one_pos).mono fun i k b m => ?_⟩⟩
  obtain ⟨p, -, rfl⟩ := k.2 b m
  exact ⟨p.1, p.2, (map_mul ..).trans (congrArg₂ _ (B.hom.change_x _) (B.hom.change_emb _))⟩

end FormsAsCovers.Summit.Total
