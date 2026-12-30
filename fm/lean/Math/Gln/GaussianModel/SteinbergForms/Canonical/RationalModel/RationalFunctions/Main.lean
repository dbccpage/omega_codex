import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.LineSections
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MonomialLine
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Descent
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Spans

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover (Frac Mapped Framed)
open Cover.Frac (Tiny IsGauss)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {k k₀ : SubField K} {Γ P J : Type} [Fintype J] [Group Γ] {θ η : ℝ}
  {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} {X : Target Y} {w : Width} {S : Set Site} {σ : PairedFactors.Scales}
  {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {W : ValuedPow 𝒰 1 K} {s : SteinbergRankThree.Limit.Scaled W} {L : (constant Y s).Limit} {𝒮 : Set (Set Y.Pt)}
set_option linter.unusedSectionVars false

@[scoped simp] theorem height_monomial (e) : Y.gauss.height (Cover.monomial e) = 0 := by simp [Cover.monomial_apply]

theorem row_eq (f : J → Bop K) : Bop.toMap (.of fun (_ : Unit) j => f j) = row f := by ext; simp [row, Bop.toMap]

theorem isLine_wider {u} {A : Y.Pt → K.Sub J} (h : X.IsLine u η A) (l : u ≤ w) : X.IsLine w η A :=
  let ⟨_, L, χ, κ, _, f, fit, d, w, r⟩ := h; ⟨_, L, χ, κ, ‹_›, f, fit, d, fun i => ⟨(w i).1.trans (add_le_add_left (l i) _), (w i).2⟩, r⟩

theorem PiecewiseExpression.formula {ι : Type} [Finite ι] {A : Y.Pt → K.Sub ι} (a : PiecewiseExpression φ k ∅ A) : φ.Formula k A := by
  induction a with
  | of a => exact a
  | ite m => exact m.elim
  | inf _ _ a b => exact a.inf b
  | map f _ a => exact a.map f
  | comap f _ a => exact a.comap f

theorem Lines.exists_integral {N : Nearly Y} {a : J → ℕ → Y.Pt → Bop K} {f g : J → _} {D : J → _} (h : Lines X w 𝒰 a) (seq : ∀ j, N.Seq 𝒰 (a j)) (rep : ∀ j, Rep L (a j) (f j))
    (inv : ∀ j, L.Inverse (D j) (f j) (g j)) (c : S.Countable) : ∃ (U : Set Site) (a : J → _) (f g : J → _), U.Countable ∧ Disjoint S U ∧ Lines X w 𝒰 a ∧
      ∀ j, N.Seq 𝒰 (a j) ∧ Rep L (a j) (f j) ∧ L.Inverse (D j) (f j) (g j) ∧ Off S (f j) ∧ Off S (g j) ∧ ∀ i y, Deep 0 (a j i y) ∧ (a j i y).On U := by
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty J
  · exact ⟨∅, a, f, g, by simpa⟩
  choose U e b good near using fun j => (rep j).exists_good (seq j) ((inv j).left.above (Y := L.toFibre))
  have le j i : e j i ≤ min 1 (∑ j, e j i) := le_min ((good j).mem i).2 (Finset.single_le_sum (fun j _ => ((good j).mem i).1.le) (Finset.mem_univ j))
  obtain ⟨z, -, z', unit, r⟩ := Good.exists_scalar (t := 0) (e := fun i => min 1 (∑ j, e j i)) { good o with
    tendsto := by simpa using tendsto_const_nhds (x := (1 : ℝ)).min (tendsto_finsetSum .univ fun j _ => (good j).tendsto)
    mem i := ⟨((good o).mem i).1.trans_le (le o i), inf_le_left⟩, deep i y := ((good o).deep i y).mono (sub_le_sub_left (le o i) 0) }
  replace inv j := zero_add (D j) ▸ unit.comp (inv j)
  obtain ⟨R, cR, on⟩ := L.exists_sites (a := Sum.elim (z * f ·) (g · * z')) (Sum.rec (fun j => ⟨_, (inv j).left.mem⟩) fun j => ⟨_, (inv j).right.mem⟩)
  have count := cR.union (Set.countable_iUnion (good · |>.countable))
  obtain ⟨π, d⟩ := Site.exists_disjoint count c
  have off j : Off S (π • Sum.elim (z * f ·) (g · * z') j) := fun y => (((on j y).mono Set.subset_union_left).perm π).mono d.subset_compl_left
  refine ⟨_, fun j => π • ((fun i => pw (min 1 (∑ j, e j i))) * b j), _, _, count.image π, d, fun η p => (h.of_rank near η p).mono fun i h => ?_, fun j =>
    ⟨fun ε p => (((N.seq fun _ => N.power _).ops (good j).seq).2 ε p).mono fun _ => N.perm π, (r.mul (good j).rep).perm π, (inv j).perm π, off (.inl j), off (.inr j), fun i y =>
      ⟨((Deep.power _).mul ((good j).deep i y) (by linarith [le j i])).perm π,
        (((Bop.on_power ..).mul ((good j).on i y)).mono fun _ m => .inr (Set.mem_iUnion_of_mem j m)).perm π⟩⟩⟩
  convert isLine_perm h π using 2 with y
  have (u : (Bop K)ˣ) (f : J → Bop K) : (row (u.1 * f ·)).ker = (row f).ker := by
    ext x; simpa [row] using map_eq_zero_iff (Bop.val u.1) (Function.LeftInverse.injective (g := Bop.val u⁻¹.1) fun x => congr(Bop.val $u.inv_mul x)) (x := row f x)
  rw [← this (Bop.power K (min 1 (∑ j, e j i))) (b · i y), ker_row, ker_row]; simp [Cover.kerOf, -smul_mul', -map_mul, -Bop.val_power]

variable (c : φ.Contains k k₀) (Φ : Framed Y V φ.pt) (dim : G.m + 1 = n)
  (scale : ∀ w : Width, w.Pos → (σ.div w : Filling.Divisor n).Ample ∧ Φ.width (Divisor.deg (σ.div w : Filling.Divisor n)) = w)

theorem length_row (f : J → Y.Pt → Bop K) (i : ∀ j, Above Y 0 (f j)) :
    (σ.chart Y).length θ (.of fun _ : Unit => f) ≤ ∑ j, Y.gauss.length 0 θ (f j) ∧ ∀ j, Y.gauss.length 0 θ (f j) ≤ (σ.chart Y).length θ (.of fun _ : Unit => f) := by
  have e : (σ.chart Y).length θ (.of fun _ : Unit => f) = Y.gauss.mean fun y => len (values f y ⊓ ball (-1)) (ball θ) :=
    Y.gauss.mean.congr fun y => by rw [values, ← row_ball, ← row_eq]; rfl
  simp only [e, Frames.List.length]; rw [← Weight.map_sum]
  refine ⟨Y.gauss.mean.mono_ae ((eventually_all.2 i).mono fun y i => ?_), fun j => Y.gauss.mean.mono fun y => len_mono_left (inf_le_inf (le_values ..) (ball_le_ball (by simp))) _⟩
  rw [inf_of_le_left ((values_le i).trans (ball_le_ball (by simp)))]
  exact (len_finsetSup_le _ _ _ fun _ _ => Bop.lattice_within_ball ..).trans (Finset.sum_le_sum fun j _ => (FilledFibreForms.lenIn_eq (deep_iff.1 (i j)) θ).ge)

theorem eventually_generates {N δ γ u} {q : Fin N → ℕ → _} {f : Fin N → _} (p : 0 < θ) (le : u ≤ w) (rep : ∀ j, Rep L (q j) (f j)) (δ₀ : 0 < δ) : letI C := σ.chart Y
    (∀ j, ∀ᶠ i in 𝒰, Form Y (C.weight w) (q j i)) → (∀ j, Form L.toFibre (C.weight u) (f j)) →
    (∀ d > δ / 2, lat (L.frame _) ≤ image L.toFibre (C.weight fun _ => d) ((C.weight fun _ => d) + C.weight u) f) →
    (∀ d ∈ Set.Icc δ δ⁻¹, C.vol (w + fun _ => d) - γ * C.vol 1 < C.vol ((fun _ => d) + u)) → ∀ᶠ i in 𝒰, ∀ d ∈ Set.Icc δ δ⁻¹, C.Generates θ γ d w (q · i) := fun hq hf onto big => by
  refine (Eventually.curry (p := fun x : ℕ × ℝ => (σ.chart Y).Generates θ γ x.2 w (q · x.1)) (isCompact_Icc.mem_prod_nhdsSet_of_forall fun d m => ?_)).mono fun _ => Eventually.self_of_nhdsSet
  obtain ⟨b, lo, hi⟩ := exists_between (big d m)
  obtain ⟨e, lt, half, hi⟩ := ((eventually_gt_nhds ((half_lt_self δ₀).trans_le m.1)).and
    ((Continuous.tendsto (f := fun d : ℝ => (σ.chart Y).vol ((fun _ => d) + u)) (by fun_prop) d).eventually_const_lt hi)).exists_lt
  have l := (σ.chart Y).weight_mono le
  have lim := tendsto_image rep hq (hf · |>.mono l) ((σ.chart Y).weight fun _ => e) θ
  rw [len_image_eq hf l, (image_le hf rfl).antisymm (onto e half), len_lat_ball _ p.le, rk_limit] at lim
  rw [Chart.vol_eq, map_add] at hi
  refine (((lim.eventually_const_le (mul_lt_mul_of_pos_left hi p)).and (eventually_all.2 hq)).prod_mk ((eventually_ge_nhds lt).and
    ((Continuous.tendsto (f := fun d : ℝ => (σ.chart Y).vol (w + fun _ => d) - γ * (σ.chart Y).vol 1) (by fun_prop) d).eventually_le_const lo))).mono fun ⟨i, d⟩ ⟨⟨long, form⟩, le, lo⟩ => ?_
  have one := (σ.chart Y).vol_pos (w := 1) (by simp)
  have eq : (σ.chart Y).reach θ (fun _ => d) w (q · i) = len (image Y ((σ.chart Y).weight fun _ => d) ((σ.chart Y).weight ((fun _ => d) + w)) (q · i)) (ball θ) :=
    ((σ.chart Y).reach_eq form _).2
  rw [map_add (σ.chart Y).weight] at eq
  change _ ≤ (σ.chart Y).image θ (fun _ => d) (w + fun _ => d) (.of fun _ : Unit => (q · i))
  rw [(σ.chart Y).image_eq _ (add_comm ..), le_div_iff₀ one, eq, mul_assoc, sub_mul, div_mul_cancel₀ _ one.ne']
  exact (mul_le_mul_of_nonneg_left lo p.le).trans (long.trans (len_image_mono form ((σ.chart Y).weight_mono fun _ => le)))

variable [V.Generating] {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {h : v.IsForms 𝒰 𝒜} (all : v.frames = V.frames) (flat : φ.Flat h (φ.rationalOver 𝒰 k)) (flags : T.Flags)
  {ρ : φ.Hodge h} (onto : ρ.Onto) (inv : ∀ w, Φ.width (ρ.map w) = w)
include flat flags onto

variable (L 𝒮 σ) in
theorem unit {D : Poles n} (z : Poles.deg D = 0) : ∃ a ∈ ring L (nearly 𝒮 c σ), ∃ b, L.Inverse D.div a b := by
  have eq : Cover.monomial (D · ·) = D.div := Cover.monomial_apply _
  have d : Divisor.deg D.div = 0 := funext (by simp [Poles.deg_div, z])
  obtain ⟨_, m, g, t, r, tiny⟩ := flat.exists_unit (φ.isRationals 𝒰 k) onto flags (e := (D · ·)) fun k => by rw [← Cover.deg_monomial (D · ·), eq, d]; rfl
  obtain ⟨a, f, w, s, rep, e⟩ := exists_inverse L (eq ▸ m) (by simp) d g tiny
  exact ⟨f, ⟨0, a, e.left.above (Y := L.toFibre), rep, s.seq r⟩, w, e⟩

include scale all inv

variable (L) in
theorem exists_monomials {e : J → Fin 2 → Fin n → ℝ} (pos : w.Pos) (p : 0 ≤ e) (d : ∀ j k, ∑ i, e j k i = (σ.chart Y).weight w k) : ∃ (a : J → _) (f g : J → _),
    Lines (Framed.target Y V φ.pt dim) w 𝒰 a ∧ ∀ j, (nearly ∅ c σ).Seq 𝒰 (a j) ∧ Rep L (a j) (f j) ∧ L.Inverse (std n ((σ.chart Y).weight w) - Cover.monomial (e j)) (f j) (g j) := by
  obtain ⟨M, line, eq, q, mq, H⟩ := flat.exists_row (φ.isRationals 𝒰 k) onto flags (Ψ := (σ.chart Y).weight w) (fun k => (mul_pos (σ.pos k) (pos _)).le) p d
  replace eq : (φ.data h).width M = w := by rw [← inv ((φ.data h).width M), ← eq, ← Divisor.deg_std (n := n) ((σ.chart Y).weight w)]; exact (scale w pos).2
  choose t hom x mx narrow ux z mz gz tiny using H
  obtain ⟨u, r, mu, gu, H⟩ := exists_lines c Φ all dim h ρ.ergodic hom narrow ux line (eq ▸ pos) mq mx
  choose a f g s rep i using fun j => exists_inverse L (Frac.mul_S (mz j) mu (add_zero _)) (by simp) (funext (by simp [d])) ((gz j).mul gu) ((tiny j).right gu.above)
  exact ⟨a, f, g, eq ▸ H a s, fun j => ⟨(s j).seq (mul_mem (mul_mem mq (mul_mem ((φ.isRationals 𝒰 k).le (φ.hom_rational (hom j))) (mx j))) r), rep j, i j⟩⟩

set_option maxHeartbeats 800000 in
variable (L 𝒮) in include L in
theorem plain : Plain (Twigs.of (carries 𝒮 c σ Φ dim scale)) := fun w pos δ δ₀ => by
  let C := σ.chart Y
  have wide {w : Width} (p : w.Pos) k : 0 < C.weight w k := mul_pos (σ.pos k) (p _)
  obtain ⟨ε, ε₀, thin⟩ := (eventually_all.2 fun k => eventually_le_nhds (div_pos (wide (fun _ => half_pos δ₀) k) three_pos)).exists_gt
  choose r lo hi using fun k => exists_rat_btwn (lt_add_of_pos_right (C.weight w k) ε₀)
  have r₀ k := (wide pos k).trans (lo k)
  obtain ⟨-, J, _, m, hm, net⟩ := hasNet n ε₀ (v := r) fun k => Rat.cast_nonneg.1 (r₀ k).le
  have : Nonempty J := not_isEmpty_iff.1 fun _ => net (fun _ => False) (fun _ _ _ _ _ h => h 0) (std n (r · + ε)) (by simp) isEmptyElim
  obtain ⟨N, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := J))
  have E := (Fintype.equivFinOfCardEq card).symm
  refine ⟨N, fun γ γ₀ θ one η η₀ S cS => ?_⟩
  have θ₀ : 0 < θ := by positivity
  obtain ⟨ζ, ζ₀, u₀, close, big⟩ := ((eventually_all.2 fun k => (eventually_lt_nhds (pos k)).mono fun _ => sub_pos.2).and ((eventually_all.2 fun k =>
    (Continuous.tendsto (f := fun ζ : ℝ => C.weight (w - fun _ => ζ) k) (by fun_prop) 0).eventually_const_le (u := C.weight w k - ε) (by simpa [← Pi.zero_def])).and
    (isCompact_Icc (a := δ) (b := δ⁻¹) |>.eventually_forall_of_forall_eventually (x₀ := 0)
      (P := fun ζ d : ℝ => C.vol (w + fun _ => d) - γ * C.vol 1 < C.vol ((fun _ => d) + (w - fun _ => ζ))) fun d _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simpa [← Pi.zero_def, add_comm] using mul_pos γ₀ (C.vol_pos (w := 1) (by simp)))))).exists_gt
  change Width.Pos (w - fun _ => ζ) at u₀
  have le : (w - fun _ => ζ) ≤ w := sub_le_self _ fun _ => ζ₀.le
  have nn j k i : (0 : ℝ) ≤ m j k i := mod_cast (hm j).2.2 k i
  let e j k i := m (E j) k i * (C.weight (w - fun _ => ζ) k / r k)
  have e₀ : 0 ≤ e := fun j k i => mul_nonneg (nn ..) (div_pos (wide u₀ k) (r₀ k)).le
  have mono : Monotone (Cover.monomial (n := n)) := fun _ _ l => by simp only [Cover.monomial_apply]; gcongr; exact l ..
  have range j : Cover.monomial (e j) ∈ Set.Icc 0 (m (E j)).div := ⟨by simpa using @mono 0 (e j) (e₀ j), (mono fun k i => mul_le_of_le_one_right (nn ..)
    (div_le_one_of_le₀ ((C.weight_mono le k).trans (lo k).le) (r₀ k).le)).trans_eq (Cover.monomial_apply _)⟩
  obtain ⟨_, _, _, lines, H⟩ := exists_monomials L c Φ dim scale all flat flags onto inv u₀ e₀ fun j k => by
    rw [← Finset.sum_mul, ← Cover.deg_monomial (m (E j) · ·), show Cover.monomial _ = (m (E j)).div from Cover.monomial_apply _, Poles.deg_div, (hm _).2.1, mul_div_cancel₀ _ (r₀ k).ne']
  obtain ⟨U, t, f, g, cU, dU, lines, H⟩ := lines.exists_integral (H · |>.1) (H · |>.2.1) (H · |>.2.2) (cS.union L.countable)
  choose seq rep units of og int using H
  have form j : Form L.toFibre (C.weight (w - fun _ => ζ)) (f j) := ⟨widen (units j).left (sub_le_self _ (range j).1) height_limit height_limit, (of j).right⟩
  obtain ⟨x, y, d, unit, off, rd, nd, H⟩ := exists_fraction (L := L) L.countable (fun _ => height_std ..) form
  choose q rq nq using H
  have narrow {w a ζ} (h : Narrow (Y := Y) 𝒰 L.sites (std n (C.weight w)) a) (p : 0 < ζ) : ∀ᶠ i in 𝒰, Form Y (C.weight (w + fun _ => ζ)) (a i) :=
    let ⟨δ, p, l⟩ := (eventually_all.2 fun k => eventually_le_nhds (wide (fun _ => p) k)).exists_gt
    (h δ p).mono fun _ h => ⟨widen h.1 (by simp only [map_add]; exact add_le_add le_rfl (std_le l)) (by simp) (by simp), sites_constant (L := L) ▸ h.2⟩
  replace nq j := sub_add_cancel w _ ▸ narrow (nq j) ζ₀
  obtain ⟨τ, τ₀, small⟩ := exists_pos_mul_lt η₀ (N + 2)
  have τη : τ ≤ η := by nlinarith [N.cast_nonneg (α := ℝ)]
  have zero j : L.gauss.length 0 θ (f j * x - f j * x) = 0 := L.gauss.length_eq_zero (by simp) _
  have full : θ ≤ L.gauss.length 0 θ (f 0) := le_of_eq_of_le (by simp) <| L.gauss.mean.mono_ae (f := fun _ => θ) <|
    (Eventually.and (L.gauss.ae_le (units 0).mul) ((units 0).right.above (Y := L.toFibre))).mono fun y ⟨(e : f 0 y * g 0 y = 1), d⟩ => by
      rw [lenIn, inf_of_le_right (by simpa [e] using d.lattice_mul_le (f 0 y))]; simp [len_ball_ball θ₀.le]
  obtain ⟨i, gen, line, rat, fd, fq, long, near, onto⟩ := ((eventually_generates θ₀ le rq δ₀ nq (fun j => ⟨(form j).1.mul unit.left, (form j).2.mul off.1⟩) (fun d l =>
    (IsNet.onto (Y := L.toFibre) (ε := ε) (v := r) (m := m ∘ E) (fun P s X l h => net P s X l (E.surjective.forall.2 h))
      (fun k => by linarith [hi k, close k, thin k, C.weight_mono (fun _ => l.le : (fun _ : Fin 2 => δ / 2) ≤ fun _ => d) k]) range (fun _ => height_limit) units (of · |>.right) (og · |>.right)).trans
        (image_unit form (fun _ => unit) fun _ => off).ge) big).and ((lines τ τ₀).and ((eventually_all.2 (seq · τ τ₀)).and ((narrow (w := 0) (by simpa using nd) η₀).and
      ((eventually_all.2 nq).and (((rd.tendsto_length (-1) θ).eventually_const_le ((sub_lt_self θ η₀).trans_eq (unit.full (Y := L.toFibre) (by simp) θ₀.le).symm)).and
        (((tendsto_finsetSum .univ fun j _ => zero j ▸ ((rq j).sub ((rep j).mul rd)).tendsto_length 0 θ).eventually_le_const (u := η) (by simpa)).and
          (((rep 0).tendsto_length 0 θ).eventually_const_le ((sub_lt_self θ η₀).trans_le full))))))))).exists
  rw [zero_add] at fd; rw [Set.disjoint_union_left, sites_constant] at dU
  obtain ⟨A, formula, dist⟩ : (common ∅ c σ).Near ((N + 1) * τ) fun _ y => (row (t · i y)).ker :=
    (Common.Near.comap .inl (near_row c rat)).mono (by simp) fun _ _ => by ext; simp [Lin.Map.mem_graph, ← Pi.zero_def]
  obtain ⟨R, cR, on⟩ := PiecewiseExpression.mem c formula
  obtain ⟨π, fix, d⟩ := exists_perm_disjoint cU cR (cS.union Y.countable) (dU.1.union_left dU.2)
  rw [Set.disjoint_union_left] at d
  replace formula := (PiecewiseExpression.formula formula).perm π
  replace dist : (Y.gauss.mean fun y => Dist.dist (row (t · i y)).ker (perm π (A () y))) ≤ (N + 1) * τ := (dist ()).trans_eq' <| Y.gauss.mean.congr fun y => by
    dsimp only; rw [← (perm π).dist_eq, On.fixed (X := (row (t · i y)).ker) (by rw [ker_row]; exact Cover.kerOf_mem (On U) (int · i y |>.2)) fix]
  have low j : Above Y 0 (t j i) := .of_forall (int j i · |>.1)
  exact ⟨_, fun j _ => t j i, fun j _ => q j i, fun _ y => perm π (A () y), cU.union (cR.image π), dU.1.union_right d.1,
    ⟨⟨.of formula, fun _ => ⟨formula.approx.mono φ.ae_le, isLine_near (isLine_wider line le) (by grw [Y.gauss.mean.mono fun _ => excess_le_dist₂ .., dist]; linarith)⟩⟩,
      fun _ y => ⟨On.inr (On.image (on y).2 π), .one, fun j => On.inl (int j i y).2⟩, fun j => let ⟨B, m, l⟩ := rat j; ⟨B, .of (PiecewiseExpression.formula m), (l · |>.trans τη)⟩,
      fun _ => ⟨dU.2.union_right d.2, _, fun y => ⟨Bop.lattice_one.le, fun j => deep_iff.1 (int j i y).1⟩,
        (sub_le_self θ η₀.le).trans (Forms.Inverse.full (Y := Y) (w := 1) ⟨.one, by simpa using .one, by simp⟩ (by simp) θ₀.le).ge, ⟨fd, long⟩, fq,
        (length_row _ fun j => (fq j).1.above.sub ((Above.one.mul (low j) le_rfl).mul fd.1.above)).1.trans (by simpa using near), onto.trans ((length_row _ low).2 0),
        by simp only [row_eq]; exact dist.trans (by linarith)⟩⟩, gen⟩

end SteinbergForms.Canonical.Model.Const
