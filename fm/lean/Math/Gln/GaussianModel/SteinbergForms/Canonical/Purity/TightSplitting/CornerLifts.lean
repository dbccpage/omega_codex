import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.InverseSection
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.NarrowFactorCorrection
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.Defs

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Twigs SteinbergForms.Sections Filling Lin.Sub Finset
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg corner ample_std)
set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} {U : Set Site}
  {T : SteinbergForms.Frame Ω G P} {ψ : Cell G} {Z : Ω.Sub Unit} {w ε η : ℝ} {k : ℕ}

theorem exists_along {N : Ω.Sub Unit} (a : v.field N) (b : v.field Z) (c : Disjoint N Z) : ∃ π : Fn v, π.1.range ≤ N ∧ Z ≤ π.1.ker ∧ ∀ x : Op Ω, x.range ≤ N → π.1 * x = x := by
  obtain ⟨p, mp, -, rfl⟩ := exists_idem v.rich_field a
  obtain ⟨q, mq, -, rfl⟩ := exists_idem v.rich_field b
  obtain ⟨g, mg, h⟩ := Twigs.exists_section (f := mat (row ![p, q])) v.rich_field (hasMap_mat fun _ => Fin.forall_fin_two.2 ⟨mp, mq⟩)
  obtain ⟨g, rfl, each⟩ := exists_mat mg
  have key (x y) : p (g 0 () (p x + q y)) = p x := by
    have e : p (g 0 () (p x + q y)) + q (g 1 () (p x + q y)) = p x + q y := by
      simpa [-map_add] using congrFun (h (fun _ => p x + q y) (Lin.Map.mem_image.2 ⟨![x, y], mem_top, by simp⟩)) ()
    generalize g 0 () _ = a, g 1 () _ = b at e
    exact sub_eq_zero.1 (congrFun (mem_bot.1 (c.le_bot (x := fun _ => p a - p x) ⟨Op.mem_range.2 ⟨a - x, by simp⟩, Op.mem_range.2 ⟨y - b, by simp only [map_sub]; grind⟩⟩)) ())
  exact ⟨⟨p * g 0 (), op_mul mp (each 0 ())⟩, fun _ m => Op.mem_range.2 ⟨_, (Op.mem_range.1 m).choose_spec⟩, fun _ m => let ⟨y, e⟩ := Op.mem_range.1 m; by simpa [e] using key 0 y,
    fun x l => DFunLike.ext _ _ fun z => let ⟨y, e⟩ := Op.mem_range.1 (@l (fun _ => x z) (Op.mem_range.2 ⟨z, rfl⟩)); by simpa [e] using key y 0⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

theorem corner_nonneg {a : Width} (p : a.Pos) (J : Fin 2 → Fin n) : 0 ≤ corner a J := sum_nonneg fun k _ => Finsupp.single_nonneg.2 (p k).le

theorem StretchedReading₂.ker_op {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (C : StretchedReading₂ v Y) (x y) : (C.op x y).ker = C.point y x.1.ker := by
  rw [show x.1.ker = x.1.graph.comap .inl by ext; simp [← Lin.Sub.Rel.eq_1], PHom.map_comap _ _ x.2, ← C.graph_op]; ext; simp [← Lin.Sub.Rel.eq_1]

variable (ε) in
structure Rough {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (t : ℝ) (B B' : Y.Pt → K.Sub Unit) (a : (Fin 2 → Fin n) × Fin k → Y.Pt → Bop K) : Prop where
  tight : Mostly Y.gauss.mean t ε (fun _ => ball 0) fun y => univ.inf fun p => (Bop.val (a p y)).submodulePreimage (ball 0)
  agree : Mostly Y.gauss.mean t ε (fun _ => ⊤) fun y => sub (univ.inf fun p => (Bop.val (a (0, p.2) y - a p y)).preimage (B y))
  long : Mostly Y.gauss.mean t ε (fun y => univ.inf fun q => (Bop.val (a (0, q) y)).submodulePreimage (ball 0 ⊔ sub (B' y))) fun _ => ball 0

theorem nearly_injective {K : Lin} [Tensor K] [ValuedField K] {f : K.Map Unit Unit} {d d' e e'} (a : Heights.Nearly d e (ball 0) (f.act (ball 0)))
    (b : Heights.Nearly d' e' (ball 0) (f.act (ball 0))) : Heights.Nearly d (e + e') (f.submodulePreimage (ball 0)) (ball 0) := by
  refine ((nearly_preact a f).trans (d' := 0) (e' := e') ⟨le_rfl, f.ker, le_trans (le_of_eq ?_) b.excess_span_le, by simp [preact_act]⟩).mono
  have := Lifting.rk_image_add f ⊤
  simp [excess_of_ge₂] at this ⊢; linarith

theorem eventually_fractionsGlue (D E : Filling.Divisor n) (p : 0 < η) : ∀ᶠ ε in 𝓝 0, ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {k t B B'} {a : _ × Fin k → Y.Pt → _},
    Rough ε t B B' a → 1 ≤ t → (∀ e > 0, ∃ u, ∃ b ∈ Y.forms E, Y.CutsOut B e u b) → Y.gauss.height D = 0 → (∀ p, a p ∈ Y.forms D) → ∀ δ > 0, ∃ u ∈ Y.forms ((η + η) • std n 1),
      (∀ p, Y.gauss.Vanishes (D + (η + η) • std n 1) 0 (a p * u) ∧ (Y.gauss.mean fun y => exc (Bop.val ((a (0, p.2) y - a p y) * u y)).range (B y)) ≤ δ) ∧
        ∀ θ ≥ 4 * t, (θ - 4 * t) * (1 - 5 * η) ≤ ∑ q, Y.gauss.mean fun y => PairedFactors.dep θ ((a (0, q) * u) y).lattice (sub (B' y)) := by
  filter_upwards [eventually_kills (D + η • std n 1) E p, eventually_le_nhds p, ((continuous_const_mul (D + η • std n 1).volume).tendsto' 0 0 (by simp)).eventually_le_const
    (mul_pos ((ample_std (n := n)).smul p).volume_pos p)] with ε kills le small K _ _ Y k t B B' a h one cuts flat m δ pδ
  obtain ⟨u, mu, deep⟩ := h.tight.exists_trim m flat p small
  obtain ⟨c, mc, zero⟩ := kills (a := fun p : _ × _ => (a (0, p.2) - a p) * u) cuts (fun _ => Y.mul_mem (sub_mem (m _) (m _)) mu.integral.mem) (le_trans (Weight.mono _ fun y =>
    (excess_mono₃ le_rfl (d := (Bop.val (u y)).preimage _) fun x => by simp).trans ((FilledFibreForms.excess_preimage₄ ..).trans_le (excess_mono₃ (by simp) (span_sub _).le))) h.agree.excess_span_le_of_mostly) δ pδ
  have unit := mu.mul mc one_pos
  refine ⟨u * c * pw (t + 1), Y.mul_mem' unit.integral.mem (Y.const_mem _) (add_zero _), fun p => ⟨?_, le_trans (Weight.mono _ fun y => excess_mono₃ ?_ le_rfl) (zero p)⟩, fun θ l => Mostly.le_sum ?_ (fun q => ?_) l⟩
  · rw [← mul_assoc, ← power_comm₂, ← mul_assoc (a p)]; exact (((deep p).mul mc.integral.vanishes).vanishes_power_mul _).mono (by linarith) (by module)
  · simp only [Pi.mul_apply, ← mul_assoc]; rw [map_mul, range_mul]; exact Lin.Map.image_mono _ le_top
  · obtain ⟨f, _, lf, hf⟩ := h.long
    obtain ⟨g, _, lg, hg⟩ := unit.mostly one_pos
    refine ⟨fun y => f y + (g y + g y), by fun_prop, by rw [Weight.map_add, Weight.map_add]; linarith, fun y => ?_⟩
    refine ((Heights.Nearly.of_twist (d := t + 1) (by linarith) (act_le_iff.1 (Finset.le_inf fun q m => act_le_iff.1 ?_))).trans ((nearly_preact (hf y) _).trans (nearly_injective (hg y) (hg y)))).mono
    refine le_trans (le_of_eq ?_) (act_le_iff.2 (Finset.inf_le (f := fun q => (Bop.val (a (0, q) y * ((u * c) y * pw (t + 1) y))).submodulePreimage (ball 0 ⊔ sub (B' y))) m))
    simp only [Pi.mul_apply]; generalize Finset.inf (α := K.Mod Unit) (univ (α := Fin k)) _ = W; simp [act_mul, -act_twist]
  rw [← mul_assoc, ← power_comm₂, ← mul_assoc (a _)]
  exact (((deep _).mul mc.integral.vanishes).vanishes_power_mul _).ae.mono fun _ h => h.trans (le_of_eq (congrArg ball (by simp [flat, Y.height_standard])))

variable {I : Type} [Countable I] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {C : ∀ i, StretchedReading₂ v (Y i)} {M : I → ℝ}
  {Φ : Width →L[ℝ] Width}

variable (𝒰 C) in
def still : Fn v →+* Germs (double 𝒰) fun j => Y j.2 := (pull 𝒰 C).comp (Pi.constRingHom ℕ _)

theorem Below.freeze {A B : ModuleFamilies Unit fun j : ℕ × I => Y j.2} (h : Below (double 𝒰) _ M 0 A B) (p : 0 < ε) :
    ∀ᶠ s in hyperfilter ℕ, Below (double 𝒰) (Y ·.2) M ε (fun j => A (s, j.2)) fun j => B (s, j.2) :=
  let ⟨t, h⟩ := h ε p; (eventually_curry_iff.1 h).mono fun s h => .of_mostly (t := fun _ => t s) (eventually_curry_iff.2 (.of_forall fun _ => by simpa using h))

namespace Tame
variable (h : Tame 𝒰 C M Φ)
include h

theorem has_const {x : Fn v} (c : v.const x.1.graph) : (still 𝒰 C x).Has 0 := isForm_of (f := fun j : ℕ × I => (C j.2).op x) fun ε p => .of_forall fun j => by
  obtain ⟨X, e⟩ := (h.pulls j.2).const c
  obtain ⟨y⟩ := (Y j.2).gauss.mean.nonempty
  obtain ⟨a, -, near⟩ := Bop.exists_near_off Set.countable_empty (f := -(C j.2).op x y) (by simp) p
  refine ⟨0, by simpa, 1, (Y j.2).const_mem 1, fun _ => -a, by simpa using (Y j.2).const_mem _, by simp [Frames.List.rank, p.le], ?_⟩
  simpa [add_comm, fun z => Lin.Map.graph_injective (a₁ := (C j.2).op x z) (a₂ := (C j.2).op x y) (by simp only [StretchedReading₂.graph_op, e])] using near

variable (late : Late v.toGround w atTop T ψ fun _ => ⊥)
include late

theorem exists_projector {π : Fn v} (idem : π * π = π) (range : π.1.range = T.K v.pt ψ) (J) :
    ∃ β, Germs.Tight M β ∧ β.Has (corner ((6 * n * (|w| + 1)) • Φ 1) J) ∧ β * still 𝒰 C π = 0 ∧ still 𝒰 C (1 - π) * β = still 𝒰 C (1 - π) := by
  have pos : 0 ≤ corner ((6 * n * (|w| + 1)) • Φ 1) J := corner_nonneg (fun k => mul_pos (by have := NeZero.pos n; positivity) (h.width (w := 1) (fun _ => one_pos) k)) J
  have split {ε} (p : 0 < ε) := (h.steady.exists_splitting h.one h.pulls h.bounded h.pos late J p).exists
  have height (i) := height_corner (Y i) ((6 * n * (|w| + 1)) • Φ 1) J
  generalize corner _ J = D at pos split height ⊢
  obtain ⟨t, a, k⟩ := exists_slow_curry (𝒰 := 𝒰) (p := fun (δ : ℝ) (j : ℕ × I) (t : ℝ) (a : ((Y j.2).Pt → Bop (K j.2)) × (Option Unit → (Y j.2).Pt → Bop (K j.2))) =>
      (0 < t ∧ ∃ ε ≤ δ, Flat (Y j.2) (t * M j.2) ε a.1) ∧ (∀ o, a.2 o ∈ (Y j.2).forms (D + δ • std n 1) ∧ ((Y j.2).gauss.mean fun y => tail (t * M j.2) (Bop.val (a.2 o y))) ≤ δ ∧
        ((Y j.2).gauss.mean fun y => rk ((C j.2).op (1 - π) y * Bop.val (a.2 o y)).range) ≤ δ) ∧
      ((Y j.2).gauss.mean fun y => exc ((Bop.val (a.1 y)).preimage ((C j.2).op π y).range) (Bop.val (a.1 y - ∑ o, a.2 o y)).ker) ≤ δ) fun ε p => by
    obtain ⟨-, t, θ, pθ, k⟩ := split p
    refine ⟨fun _ => θ + |t| + 2, eventually_curry_iff.2 (.of_forall fun _ => k.mono fun i ⟨u, q, s, flat, deep⟩ => ⟨(u, q), fun δ l => ?_⟩)⟩
    have one := h.one i; have pM := h.pos i
    refine ⟨⟨by positivity, ε, l, flat.mono (by positivity) (by nlinarith [abs_nonneg t])⟩, fun o => ⟨narrow_mono (s.mem o) l,
      (Weight.mono_ae _ (g := fun _ => 0) ((deep o).ae.mono fun y k => (gens_of_le (k.trans ?_)).le)).trans (by simp; linarith), le_trans (Weight.mono _ fun y => ?_) ((s.into o).trans l)⟩,
      le_trans (by simpa [Finset.sup_univ_eq_iSup, iSup_option, StretchedReading₂.range_op, range] using s.fixes) l⟩
    · exact ball_le_ball (by simp only [map_add, map_smul, height, (Y i).height_standard, smul_zero]; nlinarith [le_abs_self t])
    rw [range_mul, Lin.Map.rk_image]
    refine excess_mono₃ le_rfl (le_trans (b := ((C i).op π y).range) (by cases o <;> simp [StretchedReading₂.range_op, range]) (Lin.Map.image_le_iff.2 fun x _ => ?_))
    simpa [sub_eq_zero] using congr((C i).op $idem.symm y x)
  let u : BoundedOperatorFamily fun j : ℕ × I => Y j.2 := (a · |>.1)
  let q (o) : BoundedOperatorFamily fun j : ℕ × I => Y j.2 := (a · |>.2 o)
  have mu : Poles (double 𝒰) 0 u := fun δ p => (k δ p).mono fun j ⟨⟨z, _, l, f⟩, _⟩ => narrow_mono (by simpa using f.integral.mem) l
  obtain ⟨tu, full, z, tz, right, left⟩ : (form (double 𝒰) u).IsTightUnit M := .of_fills (f := vals u) h.pos (tight_form (a := u) ((k 1 one_pos).mono fun _ ⟨⟨_, _, _, f⟩, _⟩ => f.deep))
    fun δ p => ⟨t, (k δ p).mono fun j ⟨⟨z, _, l, f⟩, _⟩ => (f.mostly (mul_pos z (h.pos _))).mono le_rfl (by simpa)⟩
  have into (o) : still 𝒰 C (1 - π) * form _ (q o) = 0 := (map_mul (germ _) ..).symm.trans (germ_eq_zero.2 (Twigs.tendsto_zero (size_mem _ · |>.1) fun δ p => (k δ p).mono fun _ k => (k.2.1 o).2.2))
  refine ⟨form _ (u - ∑ o, q o) * z, .mul ?_ tz, Germs.IsForm.times (Poles.isForm fun δ p => ((mu δ p).and (k δ p)).mono fun j k => ?_)
    ⟨u, 1, mu, full, .of_mem (.of_forall fun j => (Y j.2).const_mem 1), by rwa [_root_.map_one]⟩ (add_zero _), ?_, ?_⟩
  · rw [show form (double 𝒰) (u - ∑ o, q o) = form _ u + form _ (-1) * ∑ o, form _ (q o) by simp [sub_eq_add_neg]]
    exact tu.add h.pos ((tight_form (.of_forall fun _ => .of_forall fun _ => by simp [Bop.lattice])).mul (.sum h.pos fun o => ⟨_, rfl, fun δ p => ⟨t, (k δ p).mono fun _ k => (k.2.1 o).2.1⟩⟩))
  · rw [Pi.sub_apply, Finset.sum_apply]; exact sub_mem ((Y j.2).forms_mono (add_le_add pos le_rfl) k.1) (sum_mem fun o _ => (k.2.2.1 o).1)
  · obtain ⟨z, rfl⟩ := germ_surjective z
    let r : Ops fun j : ℕ × I => Y j.2 := fun j => (C j.2).op π
    refine .trans (by simp only [map_mul, mul_assoc]; rfl) (germ_eq_zero (l := double 𝒰) (f := vals (u - ∑ o, q o) * (z * r)) |>.2 (Twigs.tendsto_zero (size_mem _ · |>.1) fun δ p => ?_))
    filter_upwards [k _ (half_pos p), (germ_eq (l := double 𝒰) (f := vals u * (z * r)) (g := r) |>.1 (by
      rw [← mul_assoc, map_mul, map_mul]; exact (congrArg (· * _) right).trans (one_mul _))).eventually_le_const (half_pos p)] with j k e
    refine le_trans ?_ ((add_le_add e k.2.2).trans (add_halves δ).le)
    rw [size, size, ← Weight.map_add]
    refine Weight.mono _ fun y => le_trans (by simp only [Pi.mul_apply]; rw [range_mul, Lin.Map.rk_image]; simp [vals, u, q]) ((excess_triangle₄ (z j y * r j y).range _ _).trans (add_le_add ?_ le_rfl))
    rw [FilledFibreForms.excess_preimage₄, ← range_mul]; exact excess_image_le_rk_image_sub ..
  rw [← mul_assoc, map_sub (form _), map_sum, mul_sub, mul_sum]; simp only [into, sum_const_zero, sub_zero, mul_assoc, right, mul_one]

set_option maxHeartbeats 800000 in
theorem exists_rough (A : Row v U T ψ k) (mZ : v.field Z) (compl : Disjoint T.space Z) {D : _ → _} {b : _ → Fin k → _} {x : (Fin 2 → Fin n) → Ops fun j : ℕ × I => Y j.2}
    (mb : ∀ J l, Poles (double 𝒰) (fun _ => D J) (b J l)) (eq : ∀ J, germ _ (x J) = ∑ l, still 𝒰 C (A.y l) * form _ (b J l))
    (tight : ∀ J, Below (double 𝒰) _ M ε (fun j y => (x J j y).act (ball 0)) fun _ _ => ball 0) (fills : Below (double 𝒰) _ M ε (fun _ _ => ball 0) fun j y => (x 0 j y).act (ball 0))
    (near : ∀ J, Below (double 𝒰) _ M ε (fun j y => ((x 0 - x J) j y).act ⊤) fun _ _ => ⊥) (small : Fintype.card (Fin 2 → Fin n) * ε < η ∧ ε + ε < η) :
    ∃ t ≥ 1, ∀ᶠ i in 𝒰, ∃ a : _ × Fin A.R → _, (∀ p, a p ∈ (Y i).forms (corner ((6 * n * (|w| + 1)) • Φ 1) p.1 + D p.1 + (η - (ε + ε)) • std n 1)) ∧
      Rough η (t * M i) ((C i).point · (T.K v.pt ψ)) ((C i).point · (T.K v.pt ψ ⊔ Z)) a := by
  obtain ⟨π, idem, range⟩ : ∃ π : Fn v, π * π = π ∧ π.1.range = T.K v.pt ψ := let ⟨π, m, e, r⟩ := exists_idem v.rich_field (v.field_K A.mem ψ); ⟨⟨π, m⟩, Subtype.ext e, r⟩
  obtain ⟨p, into, kills, fixes⟩ := exists_along (v.const_le (v.const_space A.mem)) mZ compl
  obtain ⟨s, left⟩ := A.exists_left (1 - π) p.2 into (range ▸ range_le_ker congr($idem.1))
  choose β tβ mβ zero same using h.exists_projector late idem range
  choose ξ mξ sum using A.sum
  have ker (q) : T.K v.pt ψ ⊔ Z ≤ (A.e q * p).1.ker := sup_le (fun z m => by
    obtain ⟨y, e⟩ := Op.mem_range.1 (range.ge m)
    have k : p.1 (z ()) = z () := e ▸ congr($(fixes π.1 (range.trans_le (T.K_le ..))) y)
    have l : Pi.single q (z ()) ∈ (T.K v.pt ψ).pow _ := mem_pow.2 fun r => by rw [Pi.single_apply]; split; exacts [m, zero_mem _]
    simpa [k, Pi.single_apply, apply_ite] using (A.ker _ (pow_mono (T.K_le ..) l)).2 l) fun z m => by simp [show p.1 (z ()) = 0 by simpa using kills m]
  let a (J q) := ∑ l, still 𝒰 C ⟨ξ l q, v.const_le (mξ l q).1⟩ * form _ (b J l)
  have first (J q) : still 𝒰 C (s q) * germ _ (x J) = still 𝒰 C (1 - π) * a J q := by
    simp only [eq, a, mul_sum, ← mul_assoc, ← map_mul]; congr! 3 with l
    have e (r) : (s q).1 * ((A.e r).1 * ξ l r) = if q = r then (1 - π.1) * ξ l r else 0 := by simpa [mul_assoc, fixes _ (mξ l r).2] using congr($(left q r) * ξ l r)
    exact Subtype.ext (by simp [← sum, mul_sum, e])
  have second : ∑ q, still 𝒰 C (A.e q * p) * (β 0 * a 0 q) = germ _ (x 0) := by
    have e (q) : A.e q * p * (1 - π) = A.e q * p := by
      rw [mul_one_sub, sub_eq_self]; exact Subtype.ext (DFunLike.ext _ _ fun z => by simpa using @ker q (fun _ => π.1 z) (le_sup_left (b := Z) (range.le (Op.mem_range.2 ⟨z, rfl⟩))))
    replace e (q) : still 𝒰 C (A.e q * p) * β 0 = still 𝒰 C (A.e q * p) := by rw [← e, map_mul, mul_assoc, same]
    simp only [← mul_assoc, e, eq, a, mul_sum, ← map_mul]
    rw [sum_comm]; simp only [← sum_mul, ← map_sum]; congr! 3 with l
    exact Subtype.ext (by simp [← sum, mul_assoc, fixes _ (mξ l _).2])
  obtain ⟨u, -, firm, c⟩ := exists_firm_common_denominator (fun r : _ × _ => (mβ r.1).times (z := a r.1 r.2) (.sum fun l => (h.has_const (mξ l _).1).times (mb r.1 l).isForm (zero_add _)) rfl)
    (fun _ => .inr rfl) Set.countable_empty h.one
  choose c mc ec using c
  obtain ⟨z, tz, -, inv⟩ := firm.inv
  have h₁ : Below (double 𝒰) (Y ·.2) M (Fintype.card (Fin 2 → Fin n) * ε) (fun _ _ => ball 0) fun j y => univ.inf fun r => (Bop.val (c r j y)).submodulePreimage (ball 0) :=
    (Below.inf (fun J => (Below.pull (f := x J * vals u) ((firm.tight.image h.pos (map_mul ..)).left (tight J))).right (Below.inf (fun q =>
      ((tβ J).mul (h.bounded.tight fun _ => s q)).preimage (f := vals (c (J, q))) (g := x J * vals u) h.pos (show form _ _ = β J * still 𝒰 C (s q) * _ by
        rw [← ec, map_mul, ← mul_assoc, mul_assoc (β J) (still 𝒰 C (s q)), first, ← mul_assoc, map_sub, mul_sub, zero]; simp; rfl)) univ |>.mono (by simp))) univ).between (fun _ _ => le_rfl)
      fun _ _ => Finset.le_inf fun r _ => inf_le_of_le (mem_univ r.1) (inf_le_of_le (mem_univ r.2) le_rfl)
  have h₂ : Below (double 𝒰) (Y ·.2) M (Fintype.card (Fin 2 → Fin n) * ε) (fun _ _ => ⊤) fun j y =>
      sub (univ.inf fun r => (Bop.val (c (0, r.2) j y - c r j y)).preimage ((C j.2).point y (T.K v.pt ψ))) := by
    let o (f : Fn v) : Ops fun j : ℕ × I => Y j.2 := fun j => (C j.2).op f
    have e (J q) : germ (double 𝒰) (o (1 - π) * vals (c (0, q) - c (J, q))) = germ _ (o (s q) * ((x 0 - x J) * vals u)) := by
      simp only [map_mul]; change still 𝒰 C (1 - π) * form _ _ = still 𝒰 C (s q) * (_ * form _ u)
      simp only [map_sub (form _), map_sub (germ _), mul_sub, sub_mul, ← ec, ← mul_assoc, same, first]
    refine (Below.inf (fun J => (Below.pull (f := (x 0 - x J) * vals u) (A := fun _ _ => ⊤) ((near J).between (fun _ _ => (act_mul ..).le.trans (act_mono _ le_top)) fun _ _ => le_rfl)).right
      (Below.inf (fun q => Below.pull (B' := fun _ _ => ⊥) ((Below.of_eq (e J q) _).between (fun _ _ => le_rfl) fun _ _ =>
        (act_mul ..).le.trans ((act_mono _ (act_le_iff.2 le_rfl)).trans (by simp)))) univ |>.mono (by simp))) univ).between (fun _ _ => le_rfl) fun j y => ?_
    rw [GaussianFoundations.Hom.map_finsetInf]
    refine Finset.le_inf fun r _ => inf_le_of_le (mem_univ r.1) (inf_le_of_le (mem_univ r.2) ?_)
    rw [← sub.map_bot, preact_sub, ← range, ← StretchedReading₂.range_op]
    exact sub.mono fun z m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Bop.val (c (0, r.2) j y - c r j y) z, mem_top, .symm (sub_eq_zero.1 (by
      have := mem_bot.1 (Lin.Map.mem_preimage.1 m); simp only [o, Pi.mul_apply, map_sub (C j.2).op, _root_.map_one] at this; exact this))⟩)
  have h₃ : Below (double 𝒰) (Y ·.2) M (ε + ε) (fun j y => univ.inf fun q => (Bop.val (c (0, q) j y)).submodulePreimage (ball 0 ⊔ sub ((C j.2).point y (T.K v.pt ψ ⊔ Z)))) fun _ _ => ball 0 := by
    let o (q) : Ops fun j : ℕ × I => Y j.2 := fun j => (C j.2).op (A.e q * p)
    have e : germ (double 𝒰) (x 0 * vals u) = germ _ (∑ q, o q * vals (c (0, q))) := by
      simp only [map_mul (germ _), map_sum, ← second, sum_mul]; exact sum_congr rfl fun q _ => (mul_assoc ..).trans (congrArg (_ * ·) (ec (0, q)))
    refine .left (.pull (f := vals u) (.pull (f := x 0) (((Below.of_eq e _).between (fun _ _ => (act_mul ..).ge) fun j y => ?_).left
      (.sup (fun q => (tight_iff (f := o q) h.pos).1 (h.bounded.tight fun _ => A.e q * p)) univ)))) (((fills.imp₂ fills fun _ _ _ _ _ _ a b =>
        (nearly_injective a b).mono (le_add_of_nonneg_right b.depth) le_rfl).below_preact (vals u)).right (by simpa using tz.preimage (f := 1) (g := vals u) h.pos (by simpa using! inv.symm)))
    rw [Finset.sum_apply, Finset.sum_apply]
    refine sum_induction _ (fun f : (K j.2).Map _ _ => f.act _ ≤ _) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun q m => le_sup_of_le m ?_
    refine (act_mul ..).le.trans ((act_mono _ (act_le_iff.2 (Finset.inf_le m))).trans (act_le_iff.2 (sup_le (act_le_iff.1 le_rfl) (le_trans ?_ (preact_mono _ (sub.map_bot.trans_le bot_le))))))
    rw [preact_sub]
    exact sub.mono (((C j.2).point y).mono (Class.sup _ (v.field_K A.mem ψ) mZ) (ker_mem (A.e q * p).2) (ker q) |>.trans ((C j.2).ker_op _ y).ge)
  obtain ⟨t₁, h₁⟩ := h₁ _ (sub_pos.2 small.1)
  obtain ⟨t₂, h₂⟩ := h₂ _ (sub_pos.2 small.1)
  obtain ⟨t₃, h₃⟩ := h₃ _ (sub_pos.2 small.2)
  obtain ⟨s, k⟩ := (eventually_curry_iff.1 ((eventually_all.2 (mc · |>.poles _ (sub_pos.2 small.2))).and (h₁.and (h₂.and h₃)))).exists
  refine ⟨1 ⊔ t₁ s ⊔ t₂ s ⊔ t₃ s, by simp, k.mono fun i ⟨m, a, b, d⟩ => ⟨(c · (s, i)), m, a.mono ?_ (by simp), b.mono ?_ (by simp), d.mono ?_ (by simp)⟩⟩ <;>
    exact mul_le_mul_of_nonneg_right (by simp) (h.pos i).le

omit late in
set_option maxHeartbeats 800000 in
theorem exists_corners (X : Setup v) (mT : T ∈ v.frames) (big : 1 ≤ T.width) (off : Disjoint ((⋃ i, (Y i).sites) ∪ X.sites) T.sites) (mZ : v.field Z) (compl : Disjoint T.space Z)
    (pε : ε ∈ Set.Ioo 0 1) : ∀ᶠ ψ in G.thin, ∃ a, ∃ θ > 0, ∀ᶠ i in 𝒰, ∀ δ > 0, ∃ c, Folding.Flats.Corners (Y i) ((C i).point · (T.K v.pt ψ ⊔ Z)) a ((1 - ε) • Φ T.width) δ c ∧
      (1 - ε) * (T.unit * ψ.area) * (θ * M i) ≤ (Y i).gauss.mean fun y => PairedFactors.dep (θ * M i) (c 0 y).lattice (sub ((C i).point y (T.K v.pt ψ ⊔ Z))) := by
  obtain ⟨w, late⟩ := exists_eventually_bundleTermHypotheses v.toGround big
  by_contra bad
  choose α bad late fine using fun s => ((not_eventually.1 bad).and_eventually (late.and ((outer v).eventually_fine s T.width_pos))).exists
  replace late (s) := late s T mT rfl
  obtain ⟨a, pa, k⟩ := h.exists_section X mT off w
  obtain ⟨U, k, A, z, firm, b⟩ := k α fine late
  choose b mb eq using b
  obtain ⟨η, pη, small, narrow⟩ := ((eventually_lt_nhds (show 0 < ε / 6 by linarith [pε.1])).and (eventually_all.2 fun k => eventually_lt_nhds (div_pos (mul_pos pε.1 (h.width T.width_pos k)) four_pos))).exists_gt
  obtain ⟨m, pm, sum⟩ : ∃ m : Width, m.Pos ∧ ∀ J : Fin 2 → Fin n, corner m J = corner ((6 * n * (|w| + 1)) • Φ 1) J + corner a J :=
    ⟨(6 * n * (|w| + 1)) • Φ 1 + a, fun k => add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (h.width (w := 1) (fun _ => one_pos) k).le) (pa k), fun J => by
      simp only [corner, Pi.add_apply, Finsupp.single_add, sum_add_distrib]⟩
  obtain ⟨e, pe, le, mends⟩ := ((eventually_le_nhds pη).and (eventually_fractionsGlue (∑ J, corner m J - std n (Φ T.width) + η • std n 1) (std n ((n + 1) • (w + 4) • Φ 1 + 1)) pη)).exists_gt
  obtain ⟨d, pd, few, tiny⟩ := ((((continuous_const_mul (Fintype.card (Fin 2 → Fin n) : ℝ)).tendsto' 0 0 (by simp)).eventually_lt_const pe).and (eventually_lt_nhds (half_pos pe))).exists_gt
  let x (J) : Ops fun j : ℕ × I => Y j.2 := fun j y => ∑ l, (C j.2).op ((A j.1).y l) y * Bop.val (b J l j y)
  have germs (y : Fin k → ℕ → Fn v) (b : Fin k → BoundedOperatorFamily fun j : ℕ × I => Y j.2) :
      germ (double 𝒰) (fun j p => ∑ l, (C j.2).op (y l j.1) p * Bop.val (b l j p)) = ∑ l, pull 𝒰 C (y l) * form _ (b l) := by
    simp only [pull, form, RingHom.comp_apply, ← map_mul, ← map_sum]; congr; ext1; ext1; simp [vals]
  replace eq (J) : germ (double 𝒰) (x J) = z := (germs (fun l s => (A s).y l) _).trans (eq J)
  obtain ⟨s, fills, k⟩ := (((((eq 0).symm ▸ firm).fills h.pos).freeze pd).and (eventually_all.2 fun J => (eventually_all.2 fun l => eventually_curry_iff.1 (mb J l d pd)).and
    ((((tight_iff h.pos).1 ((eq J).symm ▸ firm.tight)).freeze pd).and (((Below.of_eq (M := M) (l := double 𝒰) (f := x 0 - x J) (g := 0) (by simp [eq]) fun _ _ => ⊤).between (B' := fun _ _ => ⊥)
      (fun _ _ => le_rfl) (by simp)).freeze pd)))).exists
  obtain ⟨t, one, rough⟩ := h.exists_rough (late s) (A s) mZ compl (b := fun J l j => b J l (s, j.2)) (x := fun J j => x J (s, j.2)) (η := e)
    (fun J l => .of_mem (eventually_curry_iff.2 (.of_forall fun _ => (k J).1 l))) (fun J => germs (fun l _ => (A s).y l) _) (k · |>.2.1) fills (k · |>.2.2) ⟨few, by linarith⟩
  refine bad s ⟨m, 4 * t / η, by positivity, rough.mono fun i ⟨c, mc, rough⟩ δ pδ => ?_⟩
  replace mc (p : _ × _) : c p ∈ (Y i).forms (corner m p.1 - std n (Φ T.width) + η • std n 1) := narrow_mono (e := e - d) (by convert mc p using 2; rw [sum]; module) (by linarith)
  have apart : Disjoint (Y i).sites T.sites := off.mono_left fun _ m => .inl (Set.mem_iUnion_of_mem i m)
  obtain ⟨u, mu, k, long⟩ := mends rough (one_le_mul_of_one_le_of_one_le one (h.one i)) (fun e p => by
    obtain ⟨u, b, cut, acts, -⟩ := hasRank_of_split (c := n ^ 3 • (n + 1) • (w + 4) • Φ 1 - 1) ((h.pulls i).split h.three (late s) apart.symm)
      (fun o => (h.pulls i).reads (o.rec (Class.bot _) fun _ => ⟨v.field_K mT _, On.compl (T.on_K ..) apart⟩)) le_rfl (fun _ => sub_one_lt _) p p
    exact ⟨u, b, by simpa only [add_sub_cancel_left] using acts.mem, by simpa [Finset.sup_univ_eq_iSup, iSup_option] using cut⟩) (by simp [height_corner, Fibre.height_standard])
    (fun p => (Y i).forms_mono (by gcongr; exact single_le_sum (fun J _ => corner_nonneg pm J) (mem_univ _)) (mc p)) δ pδ
  have pM := h.pos i; have pos := sub_pos.2 pε.2
  have eq : 4 * (t * M i) = η * (4 * t / η * M i) := by field_simp
  have pθ : 0 < 4 * t / η * M i := by positivity
  generalize 4 * t / η * M i = θ at eq pθ ⊢
  specialize long θ (by nlinarith)
  obtain ⟨q, l⟩ : ∃ q, (1 - ε) * (T.unit * (α s).area) * θ < (Y i).gauss.mean fun y => PairedFactors.dep θ ((c (0, q) * u) y).lattice (sub ((C i).point y (T.K v.pt (α s) ⊔ Z))) := by
    by_contra! k
    replace long := long.trans (sum_le_card_nsmul _ _ _ fun q _ => k q)
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, eq] at long
    nlinarith [mul_le_mul_of_nonneg_left (A s).size (mul_pos pos pθ).le, mul_lt_mul_of_pos_left small pθ, mul_pos pθ (mul_pos pη pη)]
  refine ⟨(c ⟨·, q⟩ * u), ⟨fun J => ((k _).1.change (s := 0) ((Y i).forms_mono ?_ ((Y i).mul_mem (mc (J, q)) mu)) (by simp [height_corner, Fibre.height_standard])).integral,
    fun J => le_trans (Weight.mono _ fun y => excess_mono₃ (by rw [sub_mul]; rfl) (((C i).point y).mono (v.field_K mT _) (Class.sup _ (v.field_K mT _) mZ) le_sup_left)) (k (J, q)).2⟩, l.le⟩
  refine sub_nonneg.1 ((Filling.Divisor.std_nonneg (n := n) (w := ε • Φ T.width - (3 * η) • 1) fun k => by simp; linarith [narrow k]).trans_eq ?_)
  simp only [map_sub, map_smul]; module

end Tame
end SteinbergForms.Canonical.Map
