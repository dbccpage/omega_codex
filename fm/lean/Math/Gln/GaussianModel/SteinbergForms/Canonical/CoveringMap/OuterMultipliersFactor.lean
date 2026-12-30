import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.StretchedReading

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Twigs SteinbergForms.Sections Filling
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg poles)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} (X : Setup v)
  {U W Z : Set Site} {x y : ℕ → Fn v} {L L' : X.forms.Line} {w Ψ : Width} {Φ : Width →L[ℝ] Width}
set_option linter.unusedSectionVars false

structure Terms (U : Set Site) (x : ℕ → Fn v) : Prop where
  on (s) : On U (x s).1.graph

namespace Terms

theorem mono (h : Terms U x) (l : U ⊆ W := by sites) : Terms W x := ⟨fun s => On.mono (h.on s) l⟩
theorem mul (h : Terms U x) (k : Terms U y) : Terms U (x * y) := ⟨fun s => op_mul (h.on s) (k.on s)⟩
theorem lim (h : Terms U x) : On U (limFn x).graph := on_limFn h.on

theorem exists_countable {α : Type} [Countable α] {x : α → ℕ → Fn v} (h : ∀ k, Terms Uᶜ (x k)) : ∃ W, Disjoint U W ∧ W.Countable ∧ ∀ k, Terms W (x k) :=
  let ⟨W, l, c, o⟩ := On.exists_countable_family fun p : α × ℕ => (h p.1).on p.2
  ⟨W, Set.subset_compl_iff_disjoint_left.1 l, c, fun k => ⟨fun s => o (k, s)⟩⟩

end Terms

theorem Setup.exists_move {α β : Type} [Countable α] [Countable β] {x : α → ℕ → Fn v} {f : β → _} {L L' : β → X.forms.Line} (u : U.Countable) (o : ∀ k, Terms Uᶜ (x k))
    (m : ∀ b, f b ∈ X.forms.Hom (L b) (L' b)) (d : ∀ b, Disjoint U (X.forms.sites (L b) ∪ X.forms.sites (L' b))) : ∃ (g : Equiv.Perm Site) (y : β → ℕ → Fn v),
      (∀ k, g • limFn (x k) = limFn (x k)) ∧ ∀ b, limFn (y b) = g • f b ∧ limFn (y b) ∈ X.forms.Hom (L b) (L' b) ∧ Terms Uᶜ (y b) := by
  obtain ⟨g, fix, same, off⟩ := Twigs.exists_move u (Set.countable_iUnion fun b => (X.forms.countable (L b)).union (X.forms.countable (L' b))) (Set.disjoint_iUnion_right.2 d) (o · |>.lim) f
  have mem (b) := X.forms.smul_mem g (m b)
  choose y e on using fun b => exists_limFn (v := v) (X.forms.field (mem b)) u (off b)
  refine ⟨g, y, same, fun b => ⟨e b, ?_, ⟨on b⟩⟩⟩
  simpa only [e, X.forms.smul_eq fun s m => fix s (Set.mem_iUnion_of_mem b (.inl m)), X.forms.smul_eq fun s m => fix s (Set.mem_iUnion_of_mem b (.inr m))] using mem b

@[simp] theorem Setup.sites_one : X.forms.sites 1 = ∅ := disjoint_self.1 ((X.forms.isLine_mul (L := 1) (E := 1)).1 (by simpa using X.forms.isLine_one)).2.2

theorem Setup.exists_unit (l : X.forms.IsLine L) (l' : X.forms.IsLine L') (le : X.forms.width L ≤ X.forms.width L') (u : U.Countable)
    (d : Disjoint U (X.forms.sites L ∪ X.forms.sites L')) : ∃ x : ℕ → Fn v, IsUnit (limFn x) ∧ limFn x ∈ X.forms.Hom L L' ∧ Terms Uᶜ x := by
  obtain ⟨f, m, unit⟩ := X.forms.exists_unit l l' le
  obtain ⟨g, y, -, h⟩ := X.exists_move (x := Empty.elim) (β := Unit) u nofun (fun _ => m) fun _ => d
  exact ⟨y (), (h ()).1 ▸ unit.map (MulSemiringAction.toRingHom _ _ g), (h ()).2⟩

theorem Setup.mul_mem {E f g} (l : X.forms.IsLine (L * E)) (m : f ∈ X.forms.Hom 1 L) (k : g ∈ X.forms.Hom L' E) (o : On (X.forms.sites E)ᶜ f.graph) : f * g ∈ X.forms.Hom L' (L * E) :=
  X.forms.comp_mem (by simpa using (X.forms.twist_mem (by simpa using (X.forms.isLine_mul.1 l).2.1) l o).2 m) k

theorem Setup.exists_gens {E} (l : X.forms.IsLine L) (l' : X.forms.IsLine E) (apart : Disjoint (X.forms.sites L) (X.forms.sites E)) (w : 0 ≤ X.forms.width L)
    (w' : ∀ s, 0 < X.forms.width E s) (u : U.Countable) (d : Disjoint (X.forms.sites L) U) : ∃ (r : ℕ) (y : Fin r → ℕ → Fn v), (∀ l, limFn (y l) ∈ X.forms.Hom 1 L ∧ Terms Uᶜ (y l)) ∧
      ∀ f ∈ X.forms.Hom 1 (L * E), ∃ c : Fin r → _, (∀ l, c l ∈ X.forms.Hom 1 E) ∧ f = ∑ l, limFn (y l) * c l := by
  have : Laurent.Products (outer v).Big := products (Ω := Ω)
  obtain ⟨q, le⟩ := Cover.exists_frame u
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint u (Set.countable_range q) (X.forms.countable L) d
  obtain ⟨r, y, my, off, gen⟩ := Cover.Rows.exists_spans (𝒜 := X.forms.toForms) l l' X.forms.isLine_one (Cover.Rows.apart_lines.2 apart) w (by simpa [width_one] using w')
    (Cover.Rows.apart_line.2 ((q.lies.image g).mono d.subset_compl_left)).symm
  choose x e o using fun l => exists_limFn (v := v) (X.forms.field (my l)) u (Op.lies_iff.1 ((Laurent.Frame.apart_iff.1 (off.apply l).symm).mono
    (Set.compl_subset_compl.2 fun s m => (le m).imp fun _ e => (congrArg g e).trans (fix s m))))
  exact ⟨r, x, fun l => ⟨e l ▸ my l, ⟨o l⟩⟩, by simpa only [e] using! gen⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I : Type} [Countable I] (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)}
  (C : ∀ i, StretchedReading₂ v (Y i))

abbrev double : Filter (ℕ × I) := (hyperfilter ℕ : Filter ℕ).curry 𝒰

theorem tendsto_double : Tendsto Prod.fst (double 𝒰) (hyperfilter ℕ) := tendsto_iff_eventually.2 fun _ h => eventually_curry_iff.2 (h.mono fun _ k => .of_forall fun _ => k)

instance : Unbounded (double 𝒰) := ⟨_, (tendsto_double 𝒰).mono_right Nat.hyperfilter_le_atTop⟩

def pull : (ℕ → Fn v) →+* Germs (double 𝒰) fun j => Y j.2 := (germ _).comp (RingHom.pi fun j => ((C j.2).op).comp (Pi.evalRingHom _ j.1))

theorem rk_op (i) (x : Fn v) (y) : rk ((C i).op x y).range = ‖x.1‖ := by
  have m : v.field x.1.graph := x.2
  rw [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage_top, (C i).graph_op, ← PHom.map_map _ _ m, PartialRankEmbedding.rk_eq _ (v.field.map m)]; rfl

theorem on_op (h : Terms U x) (j : ℕ × I) (y) : On U ((C j.2).op (x j.1) y).graph := (C j.2).graph_op .. ▸ ((C j.2).point y).on (x _).2 (h.on _)

variable {𝒰 C}

theorem pull_eq (h : limFn x = limFn y) : pull 𝒰 C x = pull 𝒰 C y := sub_eq_zero.1 <| (map_sub ..).symm.trans <| germ_eq_zero.2 <|
  ((limOp_eq_iff.1 h).comp (tendsto_double 𝒰)).congr fun j => by simp [-map_sub, size, rk_op]

theorem full_pull (h : IsUnit (limFn x)) : (pull 𝒰 C x).Full := ⟨_, rfl,
  ((tendsto_unit h).comp (tendsto_double 𝒰)).congr fun j => by simp [size, rk_op]⟩

variable (𝒰 C)

theorem Terms.pull (h : Terms U x) : (pull 𝒰 C x).IsGermOnSites U := ⟨_, rfl, on_op C h⟩

theorem exists_sites {a : BoundedOperatorFamily fun j : ℕ × I => Y j.2} (m : ∀ j, a j ∈ (Y j.2).ring) (o : ∀ j, Off U (a j)) : ∃ W, Disjoint U W ∧ W.Countable ∧ ∀ j y, (a j y).On W := by
  choose W c on using fun j => (Y j.2).exists_on (m j).choose_spec
  exact ⟨(⋃ j, W j) ∩ Uᶜ, disjoint_compl_right.inter_right' _, (Set.countable_iUnion c).mono Set.inter_subset_left, fun j y => On.inter ((on j y).mono (Set.subset_iUnion ..)) (o j y)⟩

variable (pulls : ∀ i, (C i).Pulls Φ)
include pulls

theorem Setup.exists_mult {α : Type} [Countable α] [Nonempty α] {t : α → ℕ → Fn v} (line : X.forms.IsLine L) (pw : w.Pos) (width : X.forms.width L = (w ·.2)) (lt : ∀ k, Φ w k < Ψ k)
    (mem : ∀ k, limFn (t k) ∈ X.forms.Hom 1 L) (u : U.Countable) (sub : X.forms.sites L ⊆ U \ X.sites) (on : ∀ k, Terms (U \ X.sites) (t k)) :
    ∃ (γ e : ℕ → Fn v) (a : BoundedOperatorFamily fun j : ℕ × I => Y j.2), IsUnit (limFn γ) ∧ IsUnit (limFn e) ∧ (form (double 𝒰) a).Full ∧ Terms (U \ X.forms.sites L)ᶜ γ ∧ Terms Uᶜ e ∧
      (∀ j, a j ∈ (Y j.2).ring ∧ Off U (a j)) ∧ ∀ k, (pull 𝒰 C (γ * t k * e) * form _ a).IsForm fun _ => poles n Ψ := by
  obtain ⟨Λ, dual, neg, off⟩ := Twigs.exists_line X.forms.toLines (-w ·.2) (u.union X.countable)
  have both := X.forms.isLine_mul.2 ⟨line, dual, by sites⟩
  obtain ⟨γ, uγ, mγ, oγ⟩ := X.exists_unit both X.forms.isLine_one (fun s => by simp [X.forms.width_mul, width_one, width, neg])
    ((u.mono (Set.sdiff_subset (t := X.forms.sites L))).union X.countable) (by rw [X.sites_one, X.forms.sites_mul]; sites)
  obtain ⟨f, uf, mf, of⟩ := X.exists_unit dual X.forms.isLine_one (fun s => by simpa [width_one, neg] using (pw _).le) (u.union X.countable) (by simpa using off)
  obtain ⟨e, inv, oe⟩ := exists_limFn (v := v) (x := uf.unit⁻¹.1) (op_inv (X.forms.field mf)) (u.union X.countable) (op_inv of.lim)
  replace oe : Terms _ e := ⟨oe⟩
  have (j : ℕ × I) : Nonempty {a // a ∈ (Y j.2).ring ∧ Off U a} := ⟨0, zero_mem _, .zero⟩
  obtain ⟨a, h⟩ := exists_diagonal (l := double 𝒰) (p := fun (k : α × ℕ) j (a : {a // a ∈ (Y j.2).ring ∧ Off U a}) =>
      ∃ δ < 1 / (k.2 + 1 : ℝ), (C j.2).Clears (poles n Ψ) U δ ((γ * t k.1 * e) j.1) a) fun s => by
    obtain rfl | ⟨k, m⟩ := s.eq_empty_or_nonempty
    · exact .of_forall fun j => ⟨(this j).some, by simp⟩
    obtain ⟨δ, p, small⟩ := (s.eventually_all.2 fun k _ => eventually_lt_nhds (Nat.one_div_pos_of_nat (α := ℝ) (n := k.2))).exists_gt
    refine eventually_curry_iff.2 <| (X.eventually_clears (n := n) (h := fun k : s => γ * t k.1.1 * e) dual pw neg lt uf mf (fun k => ?_) u off of.on
      (fun k => (((oγ.mono).mul (on _).mono).mul oe.mono).on) p).mono fun _ h => .of_forall fun i => ?_
    · simpa [inv, mul_assoc] using X.forms.comp_mem mγ ((X.forms.twist_mem (by simpa using dual) both (on _).mono.lim).2 (mem k.1.1))
    · obtain ⟨a, h⟩ := h (C i) (pulls i); exact ⟨⟨a, ⟨_, (h ⟨k, m⟩).1⟩, (h ⟨k, m⟩).2.1⟩, fun k m => ⟨δ, small k m, h ⟨k, m⟩⟩⟩
  replace h (k) (ε) (p : 0 < ε) : ∀ᶠ j in double 𝒰, ∃ δ < ε, (C j.2).Clears (poles n Ψ) U δ ((γ * t k * e) j.1) (a j) :=
    let ⟨m, l⟩ := exists_nat_one_div_lt p; (h (k, m)).mono fun _ => .imp fun _ => .imp_left (·.trans l)
  refine ⟨γ, e, fun j => (a j).1, uγ, inv ▸ Units.isUnit _, full_of_rank fun ε p => (h (Classical.arbitrary _) ε p).mono fun _ ⟨_, l, k⟩ => by linarith [k.2.2.1], oγ.mono, oe.mono, (a · |>.2), fun k => ?_⟩
  exact map_mul (germ (double 𝒰)) _ (vals (Y := fun j : ℕ × I => Y j.2) fun j => (a j).1) ▸ isForm_of fun ε p => (h k ε p).mono fun j ⟨δ, l, _, _, _, u, mu, b, mb, near⟩ =>
    ⟨δ • std n 1, by simpa, u, mu.mem, b, mb, by linarith [mu.rank], le_trans (by simpa [vals, mul_assoc] using near) l.le⟩

omit pulls in
variable (w Z) in
structure Setup.Factor (E : ℕ × I → Filling.Divisor n) (F : BoundedOperatorFamily fun j : ℕ × I => Y j.2) where
  L : X.forms.Line
  A : Set Site
  (y γ e : ℕ → Fn v)
  (a c : BoundedOperatorFamily fun j : ℕ × I => Y j.2)
  D : ℕ × I → Filling.Divisor n
  line : X.forms.IsLine L
  width : X.forms.width L = (w ·.2)
  degree : ∃ d d', ∀ j, deg (D j) = d ∧ deg (E j - D j) = d'
  subset : A ⊆ Z ∧ X.forms.sites L ⊆ Z \ A
  mem : limFn y ∈ X.forms.Hom 1 L
  unit : IsUnit (limFn γ) ∧ IsUnit (limFn y)
  terms : Terms (Z \ A) y ∧ Terms (X.forms.sites L ∪ A) γ ∧ Terms A e
  on (j p) : (a j p).On A ∧ (c j p).On Z
  forms (j) : a j ∈ (Y j.2).ring ∧ c j ∈ (Y j.2).forms (E j - D j) ∧ F j ∈ (Y j.2).ring
  mult {t} : limFn t ∈ X.forms.Hom 1 L → Terms Aᶜ t → (pull 𝒰 C (γ * t * e) * form _ a).IsForm D
  eq : pull 𝒰 C (γ * y * e) * form _ (a * c) = form _ F

set_option maxHeartbeats 800000 in
theorem Setup.exists_all (line : X.forms.IsLine L) (pw : w.Pos) (width : X.forms.width L = (w ·.2)) (lt : ∀ k, Φ w k < Ψ k) (z : Z.Countable) (sub : X.forms.sites L ⊆ Z \ X.sites) :
    ∃ (A : Set Site) (γ e : ℕ → Fn v) (a : BoundedOperatorFamily fun j : ℕ × I => Y j.2), A.Countable ∧ Disjoint Z A ∧ IsUnit (limFn γ) ∧ IsUnit (limFn e) ∧ (form (double 𝒰) a).Full ∧
      Terms (X.forms.sites L ∪ A) γ ∧ Terms A e ∧ (∀ j, a j ∈ (Y j.2).ring ∧ ∀ p, (a j p).On A) ∧
        ∀ t, limFn t ∈ X.forms.Hom 1 L → Terms (A ∪ X.sites)ᶜ t → (pull 𝒰 C (γ * t * e) * form _ a).IsForm fun _ => poles n Ψ := by
  choose E lE wE dE using fun m : ℕ => Twigs.exists_line X.forms.toLines (fun _ => 1 / (m + 1 : ℝ)) (z.union X.countable)
  obtain ⟨B, b, dB, sB⟩ : ∃ B : Set Site, B.Countable ∧ Disjoint (Z ∪ X.sites) B ∧ ∀ m, X.forms.sites (E m) ⊆ B :=
    ⟨_, Set.countable_iUnion fun _ => X.forms.countable _, Set.disjoint_iUnion_right.2 dE, Set.subset_iUnion _⟩
  have apart (m) : Disjoint (X.forms.sites L) (X.forms.sites (E m)) := (dE m).mono_left (by sites)
  choose r y my gen using fun m => X.exists_gens line (lE m) (apart m) (width ▸ (pw ·.2 |>.le)) (fun _ => by rw [wE]; positivity) (b.union X.countable) (by sites)
  obtain ⟨V, dV, count, oV⟩ := Terms.exists_countable fun k : Σ m, Fin (r m) => (my k.1 k.2).2
  obtain ⟨γ, e, a, uγ, ue, full, oγ, oe, ma, mult⟩ := X.exists_mult 𝒰 C pulls (t := Option.elim' 0 fun k : Σ m, Fin (r m) => y k.1 k.2) line pw width lt
    (Option.rec (by simp) fun _ => (my ..).1) ((z.union b).union count) (by sites) (Option.rec ⟨fun _ => op_zero⟩ fun k => (oV k).mono)
  obtain ⟨A₁, d₁, c₁, o₁⟩ := Terms.exists_countable fun _ : Unit => oγ
  obtain ⟨A₂, d₂, c₂, o₂⟩ := Terms.exists_countable fun _ : Unit => oe
  obtain ⟨A₃, d₃, c₃, o₃⟩ := exists_sites (ma · |>.1) (ma · |>.2)
  refine ⟨B ∪ A₁ \ Z ∪ (A₂ ∪ A₃), γ, e, a, (b.union (c₁.mono Set.sdiff_subset)).union (c₂.union c₃), by sites, uγ, ue, full, (o₁ ()).mono, (o₂ ()).mono,
    fun j => ⟨(ma j).1, fun p => (o₃ j p).mono (by sites)⟩, fun t mt ot => .closed fun δ p => ?_⟩
  obtain ⟨m, narrow⟩ := (eventually_all.2 fun k => (tendsto_pi_nhds.1 ((Φ.continuous.tendsto' 0 0 (by simp)).comp
    (tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) k).eventually_lt_const p).exists
  have sE := sB m
  obtain ⟨T, dT, cT, oT⟩ := Terms.exists_countable fun _ : Unit => ot
  have avoid := (c₂.union c₃).union X.countable
  obtain ⟨d, ud, md, od⟩ := X.exists_unit X.forms.isLine_one (lE m) (fun _ => by simp [wE, width_one]; positivity) avoid (by rw [X.sites_one]; sites)
  obtain ⟨c, mc, sum⟩ := gen m _ (X.mul_mem (X.forms.isLine_mul.2 ⟨line, lE m, apart m⟩) mt md ot.mono.lim)
  obtain ⟨g, f, same, mf⟩ := X.exists_move (x := Sum.elim ![t, d] (y m)) avoid (Sum.rec (Fin.forall_fin_two.2 ⟨ot.mono, od⟩) fun l => (oV ⟨m, l⟩).mono) mc
    fun _ => by rw [X.sites_one]; sites
  replace sum : pull 𝒰 C (t * d) = pull 𝒰 C (∑ l, y m l * f l) := pull_eq <| by
    simp only [Sum.forall, Fin.forall_fin_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at same
    simpa only [map_mul, map_sum, smul_mul', Finset.smul_sum, same, (mf _).1] using congr(g • $sum)
  obtain ⟨N, dN, cN, oN⟩ := Terms.exists_countable (x := Option.elim' d f) (Option.rec od (mf · |>.2.2))
  obtain ⟨γ', e', a', uγ', ue', full', oγ', oe', -, mult'⟩ := X.exists_mult 𝒰 C pulls (t := Option.elim' d f) (w := fun _ => 1 / (m + 1)) (Ψ := fun _ => δ) (lE m)
    (fun _ => by positivity) (wE m) narrow (Option.rec md (mf · |>.2.1)) ((((b.union cT).union count).union cN).union (c₂.union c₃)) (by sites) fun k => (oN k).mono
  have swap {s W} (o : Terms W s) (l : W ⊆ T ∪ V) (k) : pull 𝒰 C (γ * s * e) * form _ a * (pull 𝒰 C (γ' * Option.elim' d f k * e') * form _ a') =
      pull 𝒰 C (γ * γ') * pull 𝒰 C (s * Option.elim' d f k) * (pull 𝒰 C (e' * e) * form _ (a * a')) := by
    have x := (((oγ'.mono (W := (A₂ ∪ A₃)ᶜ)).mul (oN k).mono).mul oe'.mono).pull 𝒰 C
    rw [map_mul _ _ e, mul_assoc (pull _ _ (γ * s)), mul_assoc (pull _ _ (γ * s)),
      ((((o₂ ()).pull 𝒰 C).commute x (by sites)).mul_left ((on_form o₃).commute x (by sites))).left_comm]
    simp only [map_mul, mul_assoc, ((o.pull 𝒰 C).commute (oγ'.pull 𝒰 C) (by sites)).left_comm]
  refine ⟨_, by simp, _, (full_pull (by simpa using (uγ'.mul ud).mul ue')).mul full', mult' none, ?_⟩
  convert Germs.IsForm.sum fun l => (mult (some ⟨m, l⟩)).mul (fun _ => rfl) (mult' (some l)) using 1
  refine (swap (oT ()) (by simp) none).trans (.trans ?_ (Finset.sum_congr rfl fun l _ => swap (oV ⟨m, l⟩) (by simp) (some l)).symm)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum]; exact congr(_ * $sum * _)

end SteinbergForms.Canonical.Map
