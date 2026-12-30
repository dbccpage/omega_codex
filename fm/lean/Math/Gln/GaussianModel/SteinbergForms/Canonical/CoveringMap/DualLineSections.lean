import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Maass RankTwoForms Filter Topology SteinbergForms.Twigs Stage Stage.Sections SteinbergForms.Sections Cover Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg poles)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type} [Fintype J] [MulAction G P] {S : Variety Ω G P} {v : S.Var} {T N : SteinbergForms.Frame Ω G P}
  {U W Z Z' : Set Site} {ε : ℝ}
set_option linter.unusedSectionVars false

variable (v) in
abbrev Fn := ops v.field.toClass

def limFn : (ℕ → Fn v) →+* Op (FieldUltrapower (hyperfilter ℕ) Ω) := (limOp _).comp ((Fn v).subtype.compLeft ℕ)

theorem exists_limFn {x : Op (FieldUltrapower (hyperfilter ℕ) Ω)} (m : v.field.upow _ x.graph) (u : U.Countable) (o : On Uᶜ x.graph) :
    ∃ y : ℕ → Fn v, limFn y = x ∧ ∀ s, On Uᶜ (y s).1.graph :=
  let ⟨y, e, h⟩ := exists_limOp (fun _ => v.rich_field) m u o; ⟨fun s => ⟨y s, (h s).1⟩, e, (h · |>.2)⟩

theorem on_limFn {x : ℕ → Fn v} (o : ∀ s, On U (x s).1.graph) : On U (limFn x).graph := on_limOp (.of_forall o)

theorem width_one {K : Lin} [Tensor K] {σ : Type} (𝒜 : Lines K σ) : 𝒜.width 1 = 0 := by simpa only [mul_one, left_eq_add] using 𝒜.width_mul 1 1

instance products : Laurent.Products (FieldUltrapower (hyperfilter ℕ) Ω) := by
  have e : Families.supported (fun _ : ℕ => Ω) = ⊤ := by unfold Families.supported; congr; ext; exact iff_true_intro Families.supported_of_countable
  obtain ⟨Λ, _⟩ : ∃ Λ : UltraOn (L := fun _ => Ω) (hyperfilter ℕ) ⊤ (FieldUltrapower (hyperfilter ℕ) Ω), Λ.Termwise := e ▸ ⟨FieldUltraproduct.ultra _ _, inferInstance⟩
  exact Laurent.products_ultra Λ fun _ => IsRich.out

theorem isUnit_iff_norm {x : Op (FieldUltrapower (hyperfilter ℕ) Ω)} : IsUnit x ↔ ‖x‖ = 1 := Laurent.isUnit_iff_rank (R := Op (FieldUltrapower (hyperfilter ℕ) Ω))

theorem tendsto_unit {x : ℕ → Fn v} (u : IsUnit (limFn x)) : Tendsto (fun s => ‖(x s).1‖) (hyperfilter ℕ) (𝓝 1) :=
  (tendsto_norm_limOp _).trans_eq (congrArg _ (isUnit_iff_norm.1 u))

theorem frequently_decides {α : Type*} {l : Filter α} [l.NeBot] (p : α → Prop) : ∃ᶠ x in l, p x → ∀ᶠ y in l, p y := frequently_imp_distrib.2 fun h => .of_forall fun _ => h

theorem lies_mul {R : Type} [Ring R] [MulSemiringAction Laurent.Sym R] {x y : R} (a : Lies U x) (b : Lies U y) : Lies U (x * y) :=
  (lies_prod.2 ⟨a, b⟩).of fun _ e => by simp_all [smul_mul']

variable [S.Smooth]

variable (v) in
abbrev outer := stageOf v Nat.hyperfilter_le_atTop

variable {R : (outer v).Roots} (𝒜 : R.base.Forms) (A : Charts v T Z) (A' : Charts v N Z')

def Absorbed (ε : ℝ) (e : J → Op Ω) (θ : Op Ω) (α γ : Cell G) : Prop := ∃ d ∈ sec v.const (A'.gen γ) N.space, 1 - ε ≤ ‖d‖ ∧
  ∀ l, ∃ p ∈ sec v.const (A.gen α * A'.gen γ) (T.space ⊓ N.space), ‖e l * θ * d - p‖ ≤ ε

def Thins (U : Set Site) (ε : ℝ) (e : J → Op Ω) (α : Cell G) : Prop :=
  ∃ θ : Fn v, On (U ∪ Z')ᶜ θ.1.graph ∧ 1 - ε ≤ ‖θ.1‖ ∧ ∀ᶠ γ in G.thin, Absorbed A A' ε e θ α γ

theorem eventually_thins {k Λ} {e : J → ℕ → Fn v} (root : R k = A'.root _) (line : (Roots.forms 𝒜).IsLine Λ) (width : (Roots.forms 𝒜).width Λ = (-T.width ·.2))
    (mem : ∀ l, limFn (e l) ∈ (Roots.forms 𝒜).Hom Λ 1) (u : U.Countable) (w : W.Countable) (sub : (Roots.forms 𝒜).sites Λ ⊆ W \ U) (on : ∀ l, On W (limFn (e l)).graph)
    (d : Disjoint (U ∪ W ∪ Z') Z) (d' : Disjoint W Z') (pos : 0 < ε) : ∀ᶠ s in hyperfilter ℕ, ∀ᶠ α in G.thin, Thins A A' U ε (e · s) α := by
  have leaf (t : (outer v).Leaf) : (Roots.forms 𝒜).IsLine ((Roots.forms 𝒜).of t.star) := 𝒜.isLine t.star.down_spec.1
  generalize Roots.forms 𝒜 = 𝒜 at *
  choose α decides fine using fun s => ((frequently_decides (Thins A A' U ε (e · s))).and_eventually ((outer v).eventually_fine s T.width_pos)).exists
  obtain ⟨t, g, off⟩ := A.exists_leaf fine ((u.union w).union A'.countable) d
  simp only [Set.disjoint_union_left] at off d
  rw [Set.subset_sdiff] at sub
  have sites : 𝒜.sites (𝒜.of t.star) = t.sites := by rw [𝒜.sites_of, t.pad_star]
  have both := 𝒜.isLine_mul.2 ⟨line, leaf t, sites ▸ off.1.2.mono_left sub.1⟩
  obtain ⟨θ, mθ, unit⟩ := 𝒜.exists_unit 𝒜.isLine_one both fun s => by simp [width_one, 𝒜.width_mul, width, 𝒜.width_of, Star.width, Leaf.star, g.width]
  obtain ⟨π, fix, -, oθ⟩ := Twigs.exists_move (x := Empty.elim) (u.union A'.countable) (𝒜.countable (Λ * 𝒜.of t.star))
    (by simp [𝒜.sites_mul, sites, off, sub.2.symm, (d'.mono_left sub.1).symm]) nofun fun _ : Unit => θ
  replace mθ : π • θ ∈ 𝒜.Hom 1 (Λ * 𝒜.of t.star) := by simpa only [smul_one, 𝒜.smul_eq fix] using 𝒜.smul_mem π mθ
  replace unit : IsUnit (π • θ) := unit.map (MulSemiringAction.toRingHom _ _ π)
  obtain ⟨y, ey, oy⟩ := exists_limFn (v := v) (𝒜.field mθ) (u.union A'.countable) (oθ ())
  obtain ⟨V, le, count, oV⟩ := oθ ()
  obtain ⟨β, -, ⟨q, rfl, gq, dq, last⟩, c, mc, full, mp⟩ := exists_fraction 𝒜 t.star (n := k) (s := fun l => limFn (e l) * π • θ)
    (root ▸ A'.picks (fun s => frequently_decides (Absorbed A A' ε (e · s) (y s) (α s))) t.countable off.2.symm)
    (fun l => 𝒜.comp_mem (by simpa using (𝒜.twist_mem both (by simpa using leaf t) (sites ▸ On.compl (on l) off.1.2.symm)).2 (mem l)) mθ) (w.union count)
    (fun l => op_mul (On.inl (on l)) (On.inr ⟨V, le_rfl, count, oV⟩))
    (by rw [root, t.pad_star]; exact (d'.symm.union_right ((Set.subset_compl_iff_disjoint_left.1 le).mono_left Set.subset_union_right)).union_right off.2)
  rw [q.pad_star] at mc
  rw [q.pad_star, t.pad_star] at mp
  obtain ⟨c, sc, rfl⟩ := mem_forms.1 mc
  choose p mp eq using fun l => mem_forms.1 (mp l)
  have near (l) := (limOp_eq_iff (𝒰 := hyperfilter ℕ) (x := (e l · |>.1) * (y · |>.1) * c) (y := p l)).1 (by rw [map_mul, map_mul, eq, ← ey]; rfl)
  filter_upwards [eventually_all.2 fun l => (near l).eventually_le_const pos, (tendsto_norm_limOp c).eventually_const_le (u := 1 - ε) (by linarith),
    (tendsto_unit (x := y) (ey ▸ unit)).eventually_const_le (sub_lt_self _ pos)] with s a b k
  exact decides s ⟨y s, oy s, k, last s ⟨c s, (gq.sec_eq s).le (sc s), b, fun l => ⟨p l s, (g.sec_mul gq dq d.2.symm s).le (mp l s), a l⟩⟩⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (C : Covering v Y) {Φ : Width →L[ℝ] Width}

def point (y : Y.Pt) : PartialFieldEmb v.field K := (C.φ.emb y).comp (onField C.hom) fun _ _ _ h => (onField_mem _ h).1

omit [SteinbergRankThree.Datum] [ValuedField K] in
theorem exists_op {Q : Class Ω} (σ : PartialRankEmbedding Q K) : ∃ f : ops Q →+* K.Map Unit Unit, ∀ x, (f x).graph = σ x.1.graph := by
  have (x : ops Q) : ∃ f : K.Map Unit Unit, f.graph = σ x.1.graph :=
    ⟨_, (σ.graph_onMap (f := asMap x.1) (hasMap_mat fun _ _ => x.2)).trans (congrArg _ (Lin.Sub.rel_ext (by simp [unit_fun_eq])))⟩
  choose f e using this
  have m (x : ops Q) : Q x.1.graph := x.2
  exact ⟨.mk' ⟨⟨f, Lin.Map.graph_injective (by simpa [e, Op.graph_one] using Lin.Sub.rel_ext (by simp))⟩, fun x y => Lin.Map.graph_injective (.trans (by simp [e, Op.graph_mul, m]) (Lin.Map.graph_comp ..).symm)⟩
    fun x y => Lin.Map.graph_injective (by
      have k := Q.relProd (m x) (m y)
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, Subring.coe_add, Op.graph_add]
      rw [σ.map_relComp (by simp) (Q.relComp k (by simp)), σ.map_relComp k (by simp), σ.map_relProd (m x) (m y), ← e, ← e]
      exact Lin.Sub.rel_ext fun a _ => by simpa using ⟨fun ⟨_, h, e⟩ => by rwa [h.1, h.2], fun h => ⟨Sum.elim (f x a) (f y a), ⟨rfl, rfl⟩, h⟩⟩), e⟩

def op : Fn v →+* Y.Pt → K.Map Unit Unit := RingHom.pi fun y => (exists_op (point C y).toPartialRankEmbedding).choose

theorem graph_op (x y) : (op C x y).graph = point C y x.1.graph := (exists_op _).choose_spec x

theorem range_op (x y) : (op C x y).range = point C y x.1.range := by
  rw [Lin.Map.range, Lin.Map.image, relImage_top, graph_op, ← PHom.map_map _ _ x.2]; rfl

theorem exists_frac : ∃ f : Fn v →+* Op (outer v).K, ∀ x, (outer v).up (f x) = limFn fun _ => x := by
  choose f e using fun x : Fn v => exists_up (X := outer v) (z := limFn fun _ => x) (mem_limOp fun _ => x.2)
  have inj := up_injective (X := outer v)
  exact ⟨.mk' ⟨⟨f, inj (by rw [e, _root_.map_one]; exact limFn.map_one)⟩, fun x y => inj (by simp only [map_mul, e]; exact limFn.map_mul (fun _ => x) fun _ => y)⟩
    fun x y => inj (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add, e]; exact limFn.map_add (fun _ => x) fun _ => y), e⟩

def frac : Fn v →+* Frac Y (hyperfilter ℕ) := (C.ring _).comp exists_frac.choose

theorem tendsto_frac (h a b) : Tendsto (fun m => Y.gauss.mean fun y => rk (op C h y * Bop.val ((a m).1 y) - Bop.val ((b m).1 y)).range) (hyperfilter ℕ)
    (𝓝 ‖frac C h * Frac.of _ a - Frac.of _ b‖) := by
  have g := C.φ.dominant.hasGraph (fun _ => (onField_mem C.hom h.2).1) (onStage_eq C.hom _ (fun _ => h.2) (congr($(exists_frac.choose_spec h).graph).trans (graph_limOp _))).symm
  have e := ((g.mul_add (y := Frac.val (Frac.of _ a)) (Rand.hasGraph_mk.2 .rfl)).1.mul_add (y := Frac.val (Frac.of _ (-b))) (Rand.hasGraph_mk.2 .rfl)).2.norm_eq
  rw [sub_eq_add_neg, ← map_neg, Frac.norm_def, map_add, map_mul, show ‖Frac.val (frac C h) * _ + _‖ = _ from e]
  refine (tendsto_joint _ _ _ ⟨1, fun _ => (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_one _)⟩).congr fun m => congrArg _ (funext fun y => congrArg _ ?_)
  rw [Lin.Map.range, Lin.Map.image, relImage_top, sub_eq_add_neg, Cover.graph_add, ← map_neg]
  exact congrArg (addRel · _ |>.map _) ((Lin.Map.graph_comp ..).trans (congrArg (relComp · _) (graph_op ..))).symm

variable (U W ε) in
structure Section {K : Lin} [Tensor K] (𝒜 : Lines K (Unit × Fin 2)) (w w' : Width) (e : J → Op K) where
  (L E : 𝒜.Line)
  V : Set Site
  (x c : Op K)
  p : J → Op K
  line : 𝒜.IsLine L ∧ 𝒜.IsLine E
  width (k) : 𝒜.width L ((), k) = w k ∧ 𝒜.width E ((), k) = w' k
  countable : V.Countable
  apart : Disjoint (U ∪ W ∪ 𝒜.sites E) (𝒜.sites L) ∧ Disjoint (W ∪ V) (𝒜.sites E) ∧ Disjoint U V
  on : On V x.graph
  mem : c ∈ 𝒜.Hom 1 E ∧ ∀ l, p l ∈ 𝒜.Hom 1 (L * E)
  full : 1 - ε ≤ ‖x‖ ∧ 1 - ε ≤ ‖c‖
  near (l) : ‖e l * x * c - p l‖ ≤ ε

theorem Section.pull {K : Lin} [Tensor K] {𝒜 : Lines K (Unit × Fin 2)} {R : Type} [MeanField R] {H : Host R} {w w' : Width} {e : J → Op K} (X : Section U W ε 𝒜 w w' e)
    (π : Pullback 𝒜 H.toData) (triv : ∀ L, H.IsLine L → (H.width L).Pos → ∃ q, H.Triv L (Φ (H.width L)) q) (pw : w.Pos) (pw' : w'.Pos) (u : U.Countable) (count : W.Countable)
    (oe : ∀ l, On W (e l).graph) : ∃ ι : R, Lies Uᶜ ι ∧ 1 - ε ≤ ‖ι‖ ∧ ∃ c ∈ H.S (Φ w'), 1 - ε ≤ ‖c‖ ∧ ∀ l, ∃ p ∈ H.S (Φ w + Φ w'), ‖π.ring (e l) * ι * c - p‖ ≤ ε := by
  obtain ⟨L, E, V, x, c, p, line, width, cV, ⟨dL, dE, dV⟩, on, mem, full, near⟩ := X
  obtain rfl : H.width (π.line L) = w := funext fun k => (π.width ..).trans (width k).1
  obtain rfl : H.width (π.line E) = w' := funext fun k => (π.width ..).trans (width k).2
  replace triv {L} (l : 𝒜.IsLine L) (p : (H.width (π.line L)).Pos) {U : Set Site} (u : U.Countable) (d : Disjoint U (𝒜.sites L)) : ∃ q, H.Triv (π.line L) (Φ (H.width (π.line L))) q ∧ Lies Uᶜ q := by
    obtain ⟨q, k⟩ := triv _ (π.isLine l) p
    obtain ⟨B, -, b, lq⟩ := Nominal.lies q
    obtain ⟨g, fix, d⟩ := exists_perm_disjoint (𝒜.countable L) b u d
    exact ⟨g • q, by simpa only [(π.lies_line L).fixed fix] using k.smul g, (Lies.image (S := B) ⟨B, le_rfl, b, lq⟩ g).mono d.subset_compl_left⟩
  have apart := (Set.disjoint_union_left.1 dL).2.symm
  obtain ⟨q, tq, lq⟩ := triv line.1 pw ((u.union count).union (𝒜.countable E)) dL
  obtain ⟨B, sub, b, lB⟩ := id lq
  replace lB : Lies B q := ⟨B, le_rfl, b, lB⟩
  obtain ⟨q', tq', lq'⟩ := triv line.2 pw' (((count.union cV).union (𝒜.countable L)).union b)
    ((dE.union_left apart).union_left ((Set.subset_compl_iff_disjoint_right.1 sub).mono_right Set.subset_union_right))
  have hom {L x} (m : x ∈ 𝒜.Hom 1 L) : π.ring x ∈ H.Hom 1 (π.line L) := map_one π.line ▸ π.hom_iff.2 ⟨x, m, rfl⟩
  have norm {a : R} (u : IsUnit a) (b) : ‖a * b‖ = ‖b‖ := MeanField.norm_unit_mul b u
  refine ⟨q * π.ring x, lies_mul (lq.mono fun _ m k => m (.inl (.inl k))) ((π.lies on).mono dV.subset_compl_left), by rw [norm tq.unit, π.norm]; exact full.1,
    _, tq'.mult _ (hom mem.1), by rw [norm tq'.unit, π.norm]; exact full.2, fun l => ⟨q * q' * π.ring (p l),
      tq.mult.mul tq'.mult (π.isLine line.1) (π.isLine line.2) pw pw' ((π.lies_line L).apart (π.lies_line E) apart)
        ((π.lies_line L).apart lq' (Set.disjoint_compl_right_iff_subset.2 fun _ m => .inl (.inr m))) _ (map_mul π.line L E ▸ hom (mem.2 l)), ?_⟩⟩
  have swap {V W} {a b : R} (l : Lies V a) (k : Lies Wᶜ b) (d : V ⊆ W) : Commute a b := MeanField.commute (l.apart k (Set.disjoint_compl_right_iff_subset.2 d))
  rw [((swap (π.lies (oe l)) lq' fun _ m => .inl (.inl (.inl m))).mul_left ((swap lB lq' fun _ => .inr).mul_left (swap (π.lies on) lq' fun _ m => .inl (.inl (.inr m))))).left_comm,
    (swap (π.lies (oe l)) lq fun _ m => .inl (.inr m)).left_comm, (swap lB lq' fun _ => .inr).eq]
  simpa only [mul_assoc, ← mul_sub, norm tq.unit, norm tq'.unit, ← map_mul, ← map_sub, π.norm] using near l

theorem nonempty_section {e : J → Fn v} (thin : ∀ᶠ α in G.thin, Thins A A' U ε (e ·) α) (u : U.Countable) (w : W.Countable) (d : Disjoint (U ∪ W ∪ Z') Z) (d' : Disjoint W Z') :
    Nonempty (Section U W ε 𝒜.toLines T.width N.width fun l => exists_frac.choose (e l)) := by
  choose α thin fine using fun s => (thin.and ((outer v).eventually_fine s T.width_pos)).exists
  choose θ oθ full thin using thin
  choose γ near fine' using fun s => ((thin s).and ((outer v).eventually_fine s N.width_pos)).exists
  choose c mc unit p mp near using near
  obtain ⟨t, g, off⟩ := A.exists_leaf fine ((u.union w).union A'.countable) d
  obtain ⟨V, le, count, oV⟩ := On.exists_countable (on_limFn oθ)
  rw [Set.subset_compl_iff_disjoint_left] at le
  simp only [Set.disjoint_union_left] at off d le
  obtain ⟨r, gr, dr⟩ := A'.exists_leaf fine' ((w.union count).union t.countable) ((d'.union_left le.2.symm).union_left off.2.symm)
  simp only [Set.disjoint_union_left] at dr
  obtain ⟨c', mc', ec : (outer v).up c' = _⟩ := (Roots.forms 𝒜).forms_le r.star (x := limOp _ c) (by rw [r.pad_star]; exact mem_forms.2 ⟨c, fun s => (gr.sec_eq s).ge (mc s), rfl⟩)
  choose p' mp' ep using fun l => forms_mul_le 𝒜 dr.2 (mem_forms.2 ⟨(p · l), fun s => (g.sec_mul gr dr.2 d.2.symm s).ge (mp s l), rfl⟩)
  obtain ⟨x, ex⟩ := exists_up (X := outer v) (z := limFn θ) (mem_limOp (θ · |>.2))
  have sites (t : (outer v).Leaf) : 𝒜.sites (𝒜.line t.star.down t.star.width) = t.sites := ((Roots.forms 𝒜).sites_of t.star).trans (by rw [t.pad_star])
  have norm {x} {y : ℕ → Op Ω} (e : (outer v).up x = limOp _ y) : Tendsto (‖y ·‖) (hyperfilter ℕ) (𝓝 ‖x‖) := by
    rw [← show ‖(outer v).up x‖ = ‖x‖ from norm_push .., e]; exact tendsto_norm_limOp _
  refine ⟨𝒜.line t.star.down t.star.width, 𝒜.line r.star.down r.star.width, V, x, c', p', ⟨𝒜.isLine t.star.down_spec.1, 𝒜.isLine r.star.down_spec.1⟩,
    fun k => by simp [𝒜.width_line, Star.width, Leaf.star, g.width, gr.width], count, ?_, by simpa [← ex] using oV, ⟨mc', mp'⟩, ⟨ge_of_tendsto' (norm ex) full, ge_of_tendsto' (norm ec) unit⟩,
    fun l => le_of_tendsto' (norm (y := (fun _ => (e l).1) * (θ · |>.1) * c - (p · l)) ?_) fun s => by
      simpa only [Pi.sub_apply, Pi.mul_apply] using near s l⟩
  · rw [sites, sites]; exact ⟨(off.1.1.union_left off.1.2).union_left dr.2.symm, dr.1.1.union_left dr.1.2, le.1⟩
  · simp only [map_mul, map_sub, ec, ex, exists_frac.choose_spec (e l), show (outer v).up (p' l) = _ from ep l]; rfl

include 𝒜 in
theorem exists_section (pulls : C.Pulls Φ) {e : J → Fn v} (thin : ∀ᶠ α in G.thin, Thins A A' U ε (e ·) α) (u : U.Countable) (w : W.Countable) (on : ∀ l, On W (e l).1.graph)
    (d : Disjoint (U ∪ W ∪ Z') Z) (d' : Disjoint W Z') : ∃ ι, Lies Uᶜ ι ∧ 1 - ε ≤ ‖ι‖ ∧ ∃ c ∈ Frac.S Y (hyperfilter ℕ) (poles n (Φ N.width)), 1 - ε ≤ ‖c‖ ∧
      ∀ l, ∃ p ∈ Frac.S Y _ (poles n (Φ T.width + Φ N.width)), ‖frac C (e l) * ι * c - p‖ ≤ ε := by
  have eq (x) : frac C x = (C.pullback 𝒜 1).ring (exists_frac.choose x) := by simp [Covering.pullback, frac]
  simp only [eq]
  exact (nonempty_section 𝒜 A A' thin u w d d').some.pull (H := C.φ.host (isForms_push C.hom C.fits _ C.onto C.frames 𝒜) C.ergodic) (C.pullback 𝒜 1) (pulls.pulls _).triv
    T.width_pos N.width_pos u w fun l => by simpa [← exists_frac.choose_spec (e l)] using on_limFn fun _ => on l

variable (v) in
structure Setup where
  R : (outer v).Roots
  base : R.base.Forms
  sites : Set Site
  countable : sites.Countable
  charts (k : ℕ) : ∃ N Z, Z ⊆ sites ∧ N.width = (fun _ => 1 / (k + 1 : ℝ)) ∧ ∃ A : Charts v N Z, R k = A.root _

instance : Nonempty (Setup v) := by
  choose N Z narrow _ A using fun k => exists_charts v (root_pos (ι := Unit) k ()) Set.countable_empty
  exact ⟨⟨fun k => (A k).some.root _, fun k => funext fun _ => narrow k⟩, (Base.nonempty_forms _).some, _, Set.countable_iUnion (A · |>.some.countable),
    fun k => ⟨_, _, Set.subset_iUnion Z k, narrow k, (A k).some, rfl⟩⟩

abbrev Setup.forms (X : Setup v) := Roots.forms X.base

end SteinbergForms.Canonical.Map
