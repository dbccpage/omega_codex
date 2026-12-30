import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.LengthBounds

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000

variable {H ℒ 𝔎 ι κ : Type} [Group H] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] [IsDirectedOrder ℒ] {𝓒 : Cells n 𝔎 ℒ} [Fintype ι] [Fintype κ] [Nonempty κ]
local notation "Θ'" => HodgeSquare.theta M γ

variable (Q γ) in
def AreMoved {ι κ : Type} (δ : ℝ) (D : ι → ℚ) (q : ι → κ → M.X.Lim) : Prop := ∀ r, ∃ (g : 𝔾) (w : ℚ), 0 ≤ w ∧ w ≤ δ ∧ ∃ σ ∈ Blur.sec M.X.Lim w, IsUnit σ ∧
  ∀ i, ∃ a : M.X.Lim, a ∈ Set.range Q.pair.fam ∧ ‖shift M g (Θ' (D r - w)) * ev a * od σ - q r i‖ ≤ δ

theorem AreMoved.option {ι κ : Type} {δ D} {q : ι → κ → M.X.Lim} (h : AreMoved Q γ δ D q) (p : 0 ≤ δ) (a : ℚ) :
    AreMoved Q γ δ (·.elim a D) fun r : Option ι => r.elim (fun _ => Θ' a) q
  | some r => h r
  | none => ⟨1, 0, le_rfl, by simpa, 1, by simpa using const_mem (one_mem _), isUnit_one, fun _ => ⟨1, ⟨1, map_one _⟩, by rw [shift_id]; simpa⟩⟩

variable (ι κ Q mem) in
omit [Fintype ι] [Fintype κ] [Nonempty κ] in
include mem in
theorem exists_denom' [Finite ι] [Finite κ] {b : ℚ} {𝓣 : Finset ℚ} {ζ : ℝ≥0∞} (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) (pb : 0 < b) (lt : ∀ t ∈ 𝓣, b < t) (p : 0 < ζ) (τ : ℚ) {Z : Set (Label n)} (compact : IsCompact Z)
    {β} (o : IsOpen β) (sub : ∀ x ∈ Z, x.1 ∈ β ∩ closure 𝔾) : ∃ (α : Type) (_ : Fintype α), ∀ ε > 0, ∃ δ > 0, ∀ {D : ι → ℚ} {q : ι → κ → M.X.Lim},
    (∀ r, D r ∈ Set.Icc 0 b) → AreMoved Q γ δ D q → ∃ (e : ι → ℚ) (Y : Denom α 𝕐 𝓣 ζ D e), (∀ r, IsSlim 𝕐 b τ ζ (e r)) ∧ ∃ η > 0, ∃ O ∈ 𝓝 1, ∀ x ∈ Z,
      ∃ U : Set (Label n), (∃ X : Move α M 𝓣 ζ D e, X.g.1 ∈ β ∧ ∀ z, (𝕊).Nearly U η ε (X.eqn Q mem Y q z)) ∧ ∀ a ∈ O, ∀ b ∈ O, x * (a * b) ∈ U := by
  obtain ⟨α, _, u, mu, onto⟩ := exists_fills M pb lt p
  refine ⟨α, ‹_›, fun ε pε => ?_⟩
  obtain ⟨δ, pδ, onto, slim, fine, narrow⟩ := (onto.and ((eventually_nearly_surjective M (isCompact_Icc (a := 0) (b := (τ : ℝ))) p).and
    ((eventually_le_nhds (div_pos pε (show (0 : ℝ) < 8 by simp))).and (eventually_le_nhds (half_pos (Rat.cast_pos (K := ℝ) |>.2 pb)))))).exists_gt
  refine ⟨δ, pδ, fun {D q} mD fixed => ?_⟩
  choose g₀ w pw lw σ mσ uσ fixed using fixed
  choose e s pe low ms N mN uN z moves using fun r => exists_moved Q mem le settles mu (g₀ := g₀ r) (q := q r) (mD r).1 (pw r) pδ (mσ r) (uσ r) (fixed r)
  replace low (r) : e r ≤ δ + δ := by linarith [low r, lw r]
  obtain ⟨c, apart⟩ := exists_apart_copy z z
  obtain ⟨η, pη, moves⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 moves)).exists
  refine ⟨e, ⟨N, _, mN, uN, fun r => onto _ (mD r) _ (low r) _ (ms r)⟩, fun r => ⟨⟨pe r, Rat.cast_le (K := ℝ) |>.1 (by linarith [low r])⟩, fun t mt N m k =>
    slim t ⟨Rat.cast_nonneg.2 mt.1, Rat.cast_le.2 mt.2⟩ _ (low r) N m (by linarith [isUnit_iff_rank.1 k])⟩, η, pη, exists_lebesgue compact fun x m => ?_⟩
  obtain ⟨U, nhds, moves⟩ := (eventually_all.2 (moves · x)).exists_mem_of_smallSets
  obtain ⟨O, near, inside⟩ := (mem_nhds_subtype ..).1 nhds
  obtain ⟨g, ⟨a, b⟩, mg⟩ := mem_closure_iff_nhds.1 (sub x m).2 _ (inter_mem near (o.mem_nhds (sub x m).1))
  lift g to 𝔾 using mg
  obtain ⟨θ, swap⟩ := exists_swap_const c fun x : ι × Option α => shift M g (z x.1 x.2)
  choose θ' near using fun r => moves r g (inside a) c θ ((apart.apply r).symm.apply r).symm fun i => swap (r, i)
  refine ⟨U, nhds, ⟨⟨fun r => shift M g (N r) * θ⁻¹.1.1, fun r l => (θ' r l).1.1 * shift M g (Diagonal.mono M (D r • u l) * s r l) * (θ' r l)⁻¹.1.1,
    fun r => mul_const_mem (shift_mem _ (mN r)) θ⁻¹.1.2, fun r => ((uN r).map _).mul (θ⁻¹.isUnit.map (consts M.X.Lim).subtype), fun r => ?_⟩, g, θ⟩, b,
      fun z => (near z.1 z.2.1 z.2.2).mono le_rfl (by linarith)⟩
  have unit (θ : (consts M.X.Lim)ˣ) : IsUnit θ.1.1 := θ.isUnit.map (consts M.X.Lim).subtype
  have := (onto _ (mD r) _ (low r) (fun l => (θ' r l).1.1 * s r l * (θ' r l)⁻¹.1.1) fun l => ⟨mul_const_mem (const_mul_mem (θ' r l).1.2 (ms r l).1) (θ' r l)⁻¹.1.2,
    by rw [rank_mul_unit (unit _), rank_unit_mul (unit _)]; exact (ms r l).2⟩).shift g
  simpa only [mul_assoc, ((isScalar_mono (M := M) _).commute (θ' r _).1.1).left_comm, map_mul (shift M g), shift_const] using this

namespace LayerParameters
variable (P : LayerParameters Q mem H 𝓒) {β : Set (GL (Fin n) 𝔸)} {𝓓 𝓣 : Finset ℚ} (ι κ)

omit [IsDirectedOrder ℒ] [Nonempty κ] in
theorem exists_layers' (h : P.IsNear β) (inside : ∀ t ∈ 𝓓, t ∈ P.𝓔 ∧ t ≤ P.top) (lt : ∀ t ∈ 𝓣, P.b < t) {ζ : ℝ≥0} (pζ : 0 < ζ) : ∃ (α : Type) (_ : Fintype α), ∃ δ > 0,
    ∀ {D : ι → ℚ} {q : ι → κ → M.X.Lim}, (∀ r, D r ∈ Set.Icc 0 P.b) → (∀ r i, q r i ∈ Blur.sec M.X.Lim (D r)) → AreMoved Q γ δ D q →
    ∃ (e : ι → ℚ) (Y : Denom α 𝕐 𝓣 ζ D e) (X : P.Layers), (∀ r, IsSlim 𝕐 P.b P.top ζ (e r)) ∧ ∀ᶠ p in P.places, ∃ Z : X.J → Move α M 𝓣 ζ D e, (∀ j, (Z j).g.1 ∈ β) ∧
      ∀ t m, p.Thin X (fun j => (Z j).eqs Q mem Y q) (inside t m).2 (6 * .ofReal (P.ν / M.X.tower.v) * ζ + ζ) := by
  obtain ⟨pb, -, u, pu, room, layers⟩ := P.counts
  have pb' : (0 : ℝ) < P.b := by positivity
  have pζ' := ENNReal.coe_pos.2 pζ
  obtain ⟨α, _, moves⟩ := exists_denom' Q mem ι κ h.le h.settles pb lt pζ' P.top (((𝓒.compact ⊥).mul (𝓒.isCompact.inter_right isClosed_univ)).inter_right
    ((isClosed_closure (s := (𝔾 : Set (GL (Fin n) 𝔸)))).preimage continuous_subtype_val)) h.isOpen fun x m => ⟨h.sub ⟨x, m.1, rfl⟩, m.2⟩
  obtain ⟨N, many⟩ := ENNReal.exists_nat_mul_gt pζ'.ne' (ENNReal.ofReal_ne_top (r := P.r₃ * P.u ^ (𝕊).d))
  obtain ⟨ε, pε, layers⟩ := layers (2 ^ N * Fintype.card (ι × α × κ))
  obtain ⟨δ, pδ, moves⟩ := moves ε pε
  refine ⟨α, ‹_›, δ, pδ, fun {D q} mD mq fixed => ?_⟩
  obtain ⟨e, Y, slim, η, pη, O, nhds, moves⟩ := moves mD fixed
  obtain ⟨J, _, _, 𝔪, y, made, chain, few⟩ := layers (fun x => (x.1⁻¹ * ·) ⁻¹' O) (fun x => (continuous_const_mul _).tendsto' _ _ (inv_mul_cancel _) nhds) η pη
  choose _ often fair using fun t : 𝓓 => exists_often_of_sum_excess_mul_le (α := ι × α × κ) P.act P.same P.hom P.pure P.small chain made (P.aim true (inside t t.2).2 (4 * P.b) {5 * P.b}) (w₀ := 3 * P.b)
    (by positivity) (show _ < 4 * P.b by linarith) (lt_add_of_pos_right _ pu) (by simp only [Finset.mem_singleton, forall_eq]; push_cast; constructor <;> linarith) P.pos₁ pζ'
    (E := (3 * P.b, 2 * P.b)) (show (P.b + 2 * P.b : ℝ) ≤ _ by push_cast; linarith) (N := N) pζ (fun l => by
      rw [Finset.image_singleton, Finset.sum_singleton]; exact (P.total l (inside t t.2).2 le_rfl).trans (many.le.trans (mul_le_mul_left le_self_add _)))
    fun l F (f : MultipliersCardLe (fun j => 𝓒.near' 𝕊 (((y j).1⁻¹ * ·) ⁻¹' O) η ε _) _ l F) => by simpa [DirectImageDegrees.D, deg_apply] using few t (inside t t.2).1 l F f
  refine ⟨e, Y, ⟨J, 𝔪, chain, made⟩, slim, eventually_places.2 ((eventually_all.2 (often · |>.eventually)).mono fun g good => ?_)⟩
  filter_upwards [eventually_all.2 fun t => fair t g.I g.g (good t), tendsto_smallSets_iff.1 h.shrink O nhds] with l fair tight c
  choose U moves covers using fun i => moves (𝓒.label (P.act.incl c) * y i) ⟨𝓒.mem_box.2 ⟨_, c.2, _, ⟨(y i).2, trivial⟩, rfl⟩, h.dense c _ (y i).2⟩
  choose Z mZ near using moves
  refine ⟨Z, mZ, fun t mt => ?_⟩
  replace fair := fair ⟨t, mt⟩ c (fun z => deg (D z.1 + e z.1, D z.1 + e z.1)) (fun j z => od ((Z j).eqn Q mem Y q z)) fun i z => by
    have p := Rat.cast_nonneg (K := ℝ) |>.2 (add_nonneg (mD z.1).1 (slim z.1).low.1)
    refine ⟨⟨⟨p, p⟩, show ((D z.1 + e z.1 : ℚ) : ℝ) ≤ 3 * P.b ∧ ((D z.1 + e z.1 : ℚ) : ℝ) ≤ 2 * P.b by norm_cast; constructor <;> linarith [(mD z.1).2, (slim z.1).low.2]⟩,
      move_mem' (S := 𝕊) (D := deg _) odd ((Z i).eqn_mem Q mem Y mq z), ((near i z).subset fun _ m => ?_).move odd⟩
    obtain ⟨a, ma, v, mv, rfl⟩ := 𝓒.mem_box.1 m
    convert covers i _ (tight ⟨_, ma, rfl⟩) _ mv.2 using 1
    rw [mul_assoc, (𝓒.comm _ (y i).2).left_comm]; simp [mul_assoc]
  have relationSites (f : (𝕊).R) : moveHom relationSites f = od (od (od (od f))) := by simp only [od, moveHom_apply, Variety.move_move']; rfl
  simpa only [Place.Thin, Move.eqs, gens, ← Set.range_comp, Function.comp_def, Prod.map, id, relationSites] using fair

theorem exists_bounds' [Countable 𝔾] (near : P.IsNear β) (ne : 𝓓.Nonempty) (inside : ∀ t ∈ 𝓓, Set.Icc (t - P.b) t ⊆ P.𝓔 ∧ t ≤ P.top) (m : ℝ≥0) {ε : ℝ≥0∞} (pε : 0 < ε) : ∃ δ > 0,
    ∀ {D : ι → ℚ} {q : ι → κ → M.X.Lim}, (∀ r, D r ∈ Set.Icc 0 P.b) → (∀ r i, q r i ∈ Blur.sec M.X.Lim (D r)) → AreMoved Q γ δ D q → ∀ {a K : ℚ} {θ}, θ ∈ Blur.sec M.X.Lim a → IsScalar θ → K ∈ Set.Icc 0 P.b →
    ∀ x ∈ (𝕊).graded.all, IsScalar x.2 → (∀ g : 𝔾, g.1 ∈ β → ∃ f ∈ (𝕊).graded.sec ((K, K) - x.1), x.2 * f = (𝕊).fst (shift M g (Θ' K)) * (𝕊).snd (Θ' K)) →
    ∀ {Λ W : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) (const : consts M.X.Lim →+* Module.End Λ W) {U : ι → Submodule Λ (κ → W)}, (∀ r, IsConstantStable const (U r)) →
    .ofReal (P.ν / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m → (∀ r, .ofReal (P.ν / M.X.tower.v) * G (U r) ⊥ ≤ m) → ∀ᶠ p in P.places, ∃ ε₀ > 0, ∀ᶠ s in P.stages,
      let Z₁ := colon const (evens (s.π true)) (a, θ) (rel const (s.π true) D q U)
      P.Bounds β 𝓓 G const s D q U K x (s.null const false a θ D q U ⊔ s.times const false p.rels ⊤) (𝓒.index p.l) ε ε₀
        (2 * (P.R P.r₁ * (tensorSubquotient const (s.π true) ⊤ Z₁).len G P.b + P.R P.r₃ * (tensorSubquotient const (s.π true) ⊤ (Z₁ ⊔ spread const (s.π true) {(K, Θ' K)})).len G (3 * P.b)) + ε) := by
  classical
  have pb := P.counts.pos
  obtain ⟨ζ, pζ, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (Fintype.card ι + 2) * m * (1 + P.R P.r₃) + m * (1 + P.R P.r₂) + 2 * m * (6 * .ofReal (P.ν / M.X.tower.v) + 1) + 1) (by finiteness) pε.ne'
  have pζ' := ENNReal.coe_pos.2 pζ
  have mt (t) (i : t ∈ 𝓓) : t ∈ P.𝓔 ∧ t ≤ P.top := (inside t i).imp_left fun h => h ⟨by linarith, le_rfl⟩
  obtain ⟨α, _, δ, pδ, layers⟩ := P.exists_layers' (Option ι) κ (𝓣 := insert (3 * P.b) (𝓓.image (· - 2 * P.b))) near mt ((Finset.forall_mem_insert ..).2 ⟨by linarith,
    Finset.forall_mem_image.2 fun t i => by obtain ⟨_, -, _, -, h, -⟩ := P.counts.main; linarith [(h t (mt t i).1).1]⟩) pζ
  refine ⟨δ, pδ, fun {D q} mD mq fixed a K θ mθ cθ mK x mx cx dvd Λ W _ _ _ G const U shut size lU => ?_⟩
  have mD' : ∀ r : Option ι, r.elim K D ∈ Set.Icc 0 P.b := Option.rec mK mD
  have mq' : ∀ (r : Option ι) i, r.elim (fun _ => Θ' K) q i ∈ Blur.sec M.X.Lim (r.elim K D : ℚ) := Option.rec (fun _ => theta_mem mem (Rat.cast_nonneg.2 mK.1)) mq
  obtain ⟨e, Y, X, slim, layers⟩ := layers mD' mq' (fixed.option pδ.le K)
  have pD (r) := And.intro (mD' r).1 (slim r).low.1
  obtain ⟨η, pη, fine⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card X.J * m + (2 * Fintype.card X.J + 1) * (1 + Fintype.card X.J * m)) (by finiteness) pζ'.ne'
  obtain ⟨cost, sum, serves⟩ := X.exists_serves (Λ := Λ) (𝓣 := 𝓓 ∪ 𝓓.image (· - K)) le_rfl (Finset.forall_mem_union.2 ⟨(mt · · |>.1),
    Finset.forall_mem_image.2 fun t i => (inside t i).1 ⟨by linarith [mK.2], by linarith [mK.1]⟩⟩) ne.inl (ENNReal.coe_pos.2 pη)
  choose f mf dvd using fun g : {g : 𝔾 // g.1 ∈ β} => dvd g g.2
  have c := scalar_theta (M := M) (γ := γ) K
  have mΘ := theta_mem (M := M) mem (Rat.cast_nonneg.2 mK.1)
  filter_upwards [layers, serves, eventually_all.2 fun t : 𝓓 => X.rows const size Y mq' pD (mt t t.2).2 pζ' (Finset.mem_insert_self ..) some shut lU, eventually_all.2 fun t : 𝓓 =>
    X.edge const size Y mq' pD (mt t t.2).2 pζ' (mt t t.2).1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ t.2)) none (Classical.arbitrary κ) c] with p ⟨Z, mZ, thin⟩ serves rows edge
  refine ⟨min (η : ℝ≥0∞) ζ / 𝓒.index p.l, ENNReal.div_pos (lt_min (ENNReal.coe_pos.2 pη) pζ').ne' (by simp), ?_⟩
  filter_upwards [serves, eventually_all.2 fun t => rows t Z (thin t t.2), eventually_all.2 fun t => edge t Z (thin t t.2),
    eventually_all.2 fun r => eventually_all.2 fun i => Stage.eventually_has (mq r i), Stage.eventually_has mθ,
    eventually_all.2 fun j => Stage.eventually_has (shift_mem (Z j).g mΘ), stages_mem₁ mΘ, Stage.eventually_has (Y.mem none),
    Stage.eventually_has ((sections M.X.Lim).mul_mem mΘ (Y.mem none)), stages_mem mx, eventually_all.2 fun j => stages_mem (mf ⟨_, mZ j⟩),
    eventually_all.2 fun j => eventually_all.2 fun r => (stages_mem₁ ((Z j).mem (some r))).and (eventually_all.2 fun i => Stage.eventually_has ((Z j).row_mem mq' (some r) i))]
    with s serves rows edge has ma mϑ mΘ mN mΘN mx mf mrow Z₁
  have st : (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z₁ :=
    stable_colon (s.model true) s.full ma.1 cθ.commute fun _ _ _ m => (over_rel (s.model true) s.full shut (has · · |>.1)).bot m
  have relates := s.relates shut has ma cθ p.rels
  have narrow := (len_narrow (const := const) (Z := Z₁) (s.model true) s.full size mΘ mN.1 (3 * P.b)).trans
    (add_le_add le_rfl (mul_le_mul_right ((slim none).onto _ ⟨by linarith [mK.2], by linarith [mK.1, P.range.1]⟩ _ (Y.mem none) (Y.unit none)) _))
  replace edge (t) := (edge t Z₁ st).mono (fun _ => le_rfl) (add_le_add_left (add_le_add_left (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right narrow _)) _) _) _)
  have scale {x : ℝ≥0∞} (l : x ≤ min (η : ℝ≥0∞) ζ / 𝓒.index p.l) := le_min_iff.1 ((mul_le_mul_right l (𝓒.index p.l)).trans ENNReal.mul_div_le)
  refine ⟨fun {Z'} close => .mono subset_rfl (fun _ _ => id) ?_ (relates.filtered X (q := fun j r => (Z j).row _ (some r)) shut size sum serves mϑ (fun _ => c.map _) (mrow · · |>.2)
    (fun j => ⟨(Z j).g, (Z j).θ, (e <| some ·), ((Z j).N <| some ·), mZ j, fun r => ⟨⟨(slim _).low, fun t i N a b => ((slim _).onto t i N a b).trans
      ((le_mul_of_one_le_right' le_add_self).trans tiny.le)⟩, (mrow j r).1, (Z j).unit _⟩, rfl, rfl⟩)
    (fun t i => ⟨Finset.mem_union_left _ i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i)⟩) (fun t i => (scale (close t i)).1) fun t i =>
      (rows ⟨t, i⟩ Z₁ st fun t ξ x => (over_rel (s.model true) s.full shut (has · · |>.1)).bot (by rw [add_sub_cancel_left]; exact ma.1) ξ x).add
        ((edge ⟨t, i⟩).mono (fun _ => cokernel_anti (prods_mono subset_rfl le_top)) le_rfl)), fun {t Z'} i close => ?_⟩
  · grw [mul_comm _ (η : ℝ≥0∞), fine, ← tiny]; exact le_of_eq (by ring)
  refine (mul_le_mul_right (G.triangle ..) _).trans ((mul_add ..).trans_le ((add_le_add (relates.mixed X mx cx ((edge ⟨t, i⟩).mono
    (fun ω => cokernel_anti (s.prods_le const (c.map _) c (mϑ ω.2) mΘN mN mx (mf ω.2) (dvd _))) le_rfl)) (scale close).2).trans ?_))
  grw [← tiny]
  exact le_iff_exists_add.2 ⟨Fintype.card ι * (m * ζ + P.R P.r₃ * (m * ζ)) + (m * (6 * .ofReal (P.ν / M.X.tower.v) * ζ + ζ) + P.R P.r₁ * (tensorSubquotient const (s.π true) ⊤ Z₁).len G P.b), by ring⟩

end LayerParameters
end FormsAsCovers.Blur.ModuleRanks.Layer
