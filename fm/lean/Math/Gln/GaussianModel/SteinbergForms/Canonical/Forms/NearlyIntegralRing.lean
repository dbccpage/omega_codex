import Gln.GaussianModel.SteinbergForms.Canonical.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.NarrowFractionProducts
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.LatticeSumImage
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology Filling Filling.FilledFibreForms Weight
open ValuedField hiding Lies Apart vol
open GaussianFoundations.Laurent (Lies)
open scoped GaussianFoundations.Laurent
open SteinbergRankThree (Bop Divisible)
open SteinbergRankThree.Bop (toMap)

structure ChartWithDepth (m : ℕ) (τ : {θ : ℝ // 1 ≤ θ}) extends Chart (m + 1)

abbrev ChartWithDepth.θ {m τ} (_ : ChartWithDepth m τ) : ℝ := τ

theorem ChartWithDepth.pos {m τ} (C : ChartWithDepth m τ) : 0 < C.θ := one_pos.trans_le τ.2

scoped notation "𝒰" => hyperfilter ℕ

variable {m : ℕ} {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {s t θ : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {f : Matrix a b (Bop K)}

structure Low (t : ℝ) (x : Bop K) : Prop where
  le : Divisible t (Bop.val x)

section
variable {x y : Bop K}

theorem Low.zero : Low t (0 : Bop K) := ⟨by simpa using Divisible.zero⟩
theorem Low.mono (h : Low t x) (l : s ≤ t := by linarith) : Low s x := ⟨h.1.mono l⟩
theorem Low.one (l : t ≤ 0 := by linarith) : Low t (1 : Bop K) := ⟨by simpa using Divisible.one.mono l⟩
theorem Low.neg (h : Low t x) : Low t (-x) := ⟨by simpa using h.1.neg⟩
theorem Low.add (h : Low t x) (k : Low t y) : Low t (x + y) := ⟨by simpa using h.1.add k.1⟩
theorem Low.mul (h : Low s x) (k : Low t y) : Low (s + t) (x * y) := ⟨by simpa using h.1.mul k.1⟩
theorem Low.pow (h : Low t x) (k : ℕ) : Low (k • t) (x ^ k) := by
  induction k with | zero => simpa using Low.one (K := K) le_rfl | succ k i => rw [succ_nsmul, pow_succ]; exact i.mul h
theorem Low.perm (h : Low t x) (g : Laurent.Sym) : Low t (g • x) := ⟨by simpa using h.1.perm g⟩

end

theorem lies_iff_on {S} {x : Bop K} : Lies S x ↔ x.On S := exists_congr fun _ => by
  simp only [Hom.map_graph, Lin.Map.graph_injective.eq_iff, Bop.ext_iff, Bop.val_perm]

theorem commute_of_indep_operators {x y : Bop K} : x ⫫ y → Commute x y := fun ⟨_, h, k⟩ => (lies_iff_on.1 h).commute (lies_iff_on.1 k) disjoint_compl_right

def slab (θ : ℝ) (f : Matrix a b (Bop K)) : ℝ := len ((toMap f).act (ball 0) ⊓ ball (-1)) (ball θ)

@[fun_prop] theorem bounded_chartDepthLength {P : Type} (f : P → Matrix a b (Bop K)) : Bdd fun y => slab θ (f y) := bdd_len_inf_ball ..

theorem slab_sym_smul_eq (g : Laurent.Sym) (f : Matrix a b (Bop K)) : slab θ (g • f) = slab θ f := by
  rw [slab, slab, ← len_move g ((toMap f).act (ball 0) ⊓ ball (-1)) (ball θ)]; simp [move_act, toMap]

variable [SteinbergRankThree.Datum]

theorem toMap_le (h : ∀ i j, Low t (f i j)) (s) : (toMap f).act (ball s) ≤ ball (s + t) := by
  have : image (fun _ => (ball s : K.Mod Unit)) f ≤ (ball (s + t)).right a := fun z k => by
    obtain ⟨x, k, e⟩ := mem_image.1 k
    exact Lin.Sub.mem_right.2 fun i => (e i).symm ▸ sum_mem fun j _ => add_comm t s ▸ diag_le_ball (h i j).1 le_rfl ((mem_act _).2 ⟨_, k j, rfl⟩)
  rw [image_const, ball_right, ball_right, ← ball_left, act_left] at this
  exact fun x k => pull_ball (this (x := (x ·.1)) (by simpa)) (·, ())

theorem chartDepthLength_eq (h : ∀ i j, Low t (f i j)) (l : -1 ≤ t := by linarith) : slab θ f = len ((toMap f).act (ball 0)) (ball θ) := by
  rw [slab, inf_of_le_left (by simpa using toMap_le (h · · |>.mono l) 0)]

theorem slab_eq_len_image_ball (h : ∀ i j, Low (-1) (f i j)) : slab θ f = len (image (fun _ => (ball 0 : K.Mod Unit)) f) (ball θ) := by
  have := toMap_le h 0
  rw [chartDepthLength_eq h, image_const, ball_right, ← ball_left, act_left, ← ball_left, len_left ((toMap f).act (ball 0)) (ball θ)]; simp

theorem slab_mul_le_add_card {g : Matrix b c (Bop K)} (h : ∀ i j, Low (-t) (f i j)) (k : ∀ i j, Low (-t) (g i j)) (p : 0 ≤ t) (l : t ≤ 1 / 2) :
    slab θ (f * g) ≤ slab θ g + t * Fintype.card b ∧ slab θ (f * g) ≤ slab θ f + t * Fintype.card a := by
  have deeper {a : Type} [Fintype a] (M : K.Mod a) (w : M ≤ ball (0 + -t)) : len M (ball (θ + t)) ≤ len M (ball θ) + t * Fintype.card a := by
    grw [len_triangle M (ball θ) (ball (θ + t)), len_ball_ball (by linarith)]; simp
  have i := toMap_le h 0; have j := toMap_le k 0
  have n i j : Low (-t + -t) ((f * g) i j) := Finset.sum_induction _ (Low _) (fun _ _ => .add) .zero fun l _ => (h i l).mul (k l j)
  have r := toMap_le h (θ + t); have u := toMap_le h (0 + -t); have v := act_mono (toMap f) j
  rw [chartDepthLength_eq h, chartDepthLength_eq k, chartDepthLength_eq n, Bop.toMap_mul, act_comp]
  refine ⟨le_trans ?_ (deeper _ j), le_trans ?_ (deeper _ i)⟩
  · have w : (toMap g).act (ball 0) ≲ ball (θ + t) := by within
    exact (len_mono le_rfl (by simpa using r) (w.act _)).trans (len_act_le (toMap f) _ _ w)
  · refine (len_mono v le_rfl (Z := ball θ)).trans ?_
    rw [← len_twist (-t) ((toMap f).act (ball 0)) (ball (θ + t)), act_ball]; simp

end

namespace ChartWithDepth
variable {τ} (C : ChartWithDepth m τ)

instance : C.mean.IsMean := let := C.datum; C.Y.gauss.isMean

def most : Filter (ℕ × C.Pt) := Filter.curry 𝒰 C.mean.ae

def limit (φ : ℕ × C.Pt → ℝ) : ℝ := ultrafilterLimitMean 𝒰 (fun k => C.mean fun y => φ (k, y)) / C.θ

theorem tendsto_limit {φ} (b : Bdd φ) : Tendsto (fun k => C.mean fun y => φ (k, y)) 𝒰 (𝓝 (C.limit φ * C.θ)) := by
  obtain ⟨c, h⟩ := id b
  rw [limit, div_mul_cancel₀ _ C.pos.ne']
  exact tendsto_ultrafilterLimitMean _ _ ⟨c, fun k => (C.mean.abs_le (b.comp _)).trans (by simpa using C.mean.mono fun y => h (k, y))⟩

theorem limit_add (φ ψ) : C.limit φ + C.limit ψ = C.limit fun z => φ z + ψ z := by simp [limit, add_div]

theorem limit_le {φ ψ} (c : ℝ) (h : ∀ t ∈ Set.Ioc 0 (1 / 2), ∀ᶠ z : ℕ × C.Pt in C.most, φ z ≤ ψ z + t * c) (p : Bdd φ := by fun_prop) (q : Bdd ψ := by fun_prop) :
    C.limit φ ≤ C.limit ψ := by
  refine le_of_mul_le_mul_right (ge_of_tendsto (x := 𝓝[>] 0) (f := (C.limit ψ * C.θ + · * c))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_) C.pos
  filter_upwards [Ioc_mem_nhdsGT one_half_pos] with t l
  exact le_of_tendsto_of_tendsto (C.tendsto_limit p) ((C.tendsto_limit q).add_const _) ((eventually_curry_iff.1 (h t l)).mono fun k e => by simpa using C.mean.mono_ae e)

def seq : Subring (ℕ → C.Fun) where
  carrier := {f | Lies .univ f ∧ ∀ t > 0, ∀ᶠ z : ℕ × C.Pt in C.most, Low (-t) (f z.1 z.2)}
  zero_mem' := ⟨.of_fixed smul_zero, fun _ _ => .of_forall fun _ => .zero⟩
  one_mem' := ⟨.of_fixed smul_one, fun _ _ => .of_forall fun _ => .one⟩
  neg_mem' h := ⟨h.1.of fun _ e => by rw [smul_neg, e], fun t p => (h.2 t p).mono fun _ h => (h.neg :)⟩
  add_mem' h k := ⟨(Laurent.lies_prod.2 ⟨h.1, k.1⟩).of fun _ e => by rw [Prod.smul_mk, Prod.mk.injEq] at e; rw [smul_add, e.1, e.2], fun t p => ((h.2 t p).and (k.2 t p)).mono fun _ h => (h.1.add h.2 :)⟩
  mul_mem' h k := ⟨(Laurent.lies_prod.2 ⟨h.1, k.1⟩).of fun _ e => by rw [Prod.smul_mk, Prod.mk.injEq] at e; rw [smul_mul', e.1, e.2], fun t p =>
    ((h.2 _ (half_pos p)).and (k.2 _ (half_pos p))).mono fun _ h => by simpa only [Pi.mul_apply, ← neg_add, add_halves] using h.1.mul h.2⟩

instance : IsInvariantSubring Laurent.Sym C.seq := ⟨fun g _ h => ⟨(h.1.image g).mono (by simp), fun t p => (h.2 t p).mono fun _ h => (h.perm g :)⟩⟩

instance : Sited C.seq := .sub _ (fun _ h => h.1) fun h => funext₂ fun k y => commute_of_indep_operators ((((h.apply k).apply y).symm.apply k).apply y).symm

instance : Filtered C.seq := .top _

theorem low (f : Matrix a b C.seq) (p : 0 < t) : ∀ᶠ z : ℕ × C.Pt in C.most, ∀ i j, Low (-t) (f.map (·.1 z.1 z.2) i j) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (f i j).2.2 t p

theorem map_mul (f : Matrix a b C.seq) (g : Matrix b c C.seq) (k y) : (f * g).map (·.1 k y) = f.map (·.1 k y) * g.map (·.1 k y) := by ext1; simp [Matrix.mul_apply]

def seqLen : Len 0 C.seq := letI := C.datum
  { len _ f := C.limit fun z => slab C.θ (f.map (·.1 z.1 z.2))
    left {_ b _ _ _ _} _ f g := C.limit_le (Fintype.card b) fun t p => ((C.low f p.1).and (C.low g p.1)).mono fun _ h => by rw [C.map_mul]; exact (slab_mul_le_add_card h.1 h.2 p.1.le p.2).1
    right {a _ _ _ _ _ _ _} f g _ := C.limit_le (Fintype.card a) fun t p => ((C.low f p.1).and (C.low g p.1)).mono fun _ h => by rw [C.map_mul]; exact (slab_mul_le_add_card h.1 h.2 p.1.le p.2).2
    blocks _ _ f g h := by
      rw [limit_add]; constructor <;> refine C.limit_le 0 fun t _ => ?_ <;>
        filter_upwards [C.low f one_pos, C.low g one_pos, C.low (.fromBlocks f 0 0 g) one_pos, C.low (.fromBlocks f h 0 g) one_pos] with z i j k l
      all_goals
        have := image_blocks (θ := C.θ) (μ := Unit) (fun _ => le_rfl) (fun _ => le_rfl) (f.map (·.1 z.1 z.2)) (g.map (·.1 z.1 z.2)) (h.map (·.1 z.1 z.2))
        simp only [slab_eq_len_image_ball i, slab_eq_len_image_ball j, slab_eq_len_image_ball k, slab_eq_len_image_ball l]; simp [Matrix.fromBlocks_map] at this ⊢; simp [this]
    unit _ := by
      have : slab C.θ (1 : Matrix Unit Unit (Bop C.K)) = C.θ := by rw [chartDepthLength_eq (t := 0) (f := 1) fun _ _ => .one]; simp [len_ball_ball C.pos.le]
      simp [limit, this, vol, C.pos.ne'] }

theorem seqLen_eq (v) (f : Matrix a b C.seq) : C.seqLen.len v f = C.limit fun z => slab C.θ (f.map (·.1 z.1 z.2)) := rfl

def null : TwoSidedIdeal C.seq := .mk' {f | (C.seqLen.row 0 fun _ : Unit => f) ≤ 0} C.seqLen.zero.le (fun h k => (C.seqLen.add _ _).trans (add_nonpos h k))
  (le_trans (C.seqLen.row_le (s := 0) (-1) 1 (by tauto) (by simp))) (fun {x _} => le_trans (C.seqLen.row_le (s := 0) x 1 (by tauto) (by simp)))
  fun {_ y} => le_trans (C.seqLen.row_le (s := 0) 1 (fun _ _ => y) (by tauto) (by simp))

def Fn : Type := C.null.ringCon.Quotient
deriving Ring

def cls : C.seq →+* C.Fn := C.null.ringCon.mk'

theorem cls_surjective : Function.Surjective C.cls := Quotient.mk''_surjective

theorem cls_eq {f g} : C.cls f = C.cls g ↔ (C.seqLen.row 0 fun _ : Unit => f - g) ≤ 0 := (RingCon.eq _).trans ((C.null.rel_iff ..).trans (TwoSidedIdeal.mem_mk' ..))

theorem seqLen_row (v) (f : C.seq) : (C.seqLen.row v fun _ : Unit => f) = C.limit fun z => lenIn (-1) C.θ (f.1 z.1 z.2) := by
  let := C.datum; rw [Len.row, seqLen_eq]; congr 1; ext; rw [slab, Bop.toMap_unit]; rfl

instance : SMul Laurent.Sym C.Fn := ⟨fun g => Quotient.lift (C.cls <| g • ·) fun _ _ h => C.cls_eq.2 <| by
  simpa only [← smul_sub, seqLen_row, val_smul, Pi.smul_apply, lenIn_smul] using C.cls_eq.1 (Quotient.sound h)⟩

theorem smul_cls (g : Laurent.Sym) (f) : g • C.cls f = C.cls (g • f) := rfl

instance : MulSemiringAction Laurent.Sym C.Fn :=
  { C.cls_surjective.distribMulAction C.cls.toAddMonoidHom fun _ _ => rfl, C.cls_surjective.mulDistribMulAction C.cls.toMonoidHom fun _ _ => rfl with }

theorem lies_cls {S} {f : C.seq} (h : Lies S f.1) : Lies S (C.cls f) := h.of fun _ e => congrArg C.cls (Subtype.ext e)

theorem exists_off {S} {x : C.Fn} (h : Lies Sᶜ x) (c : S.Countable) : ∃ f, C.cls f = x ∧ Lies Sᶜ f := by
  obtain ⟨f, rfl⟩ := C.cls_surjective x
  obtain ⟨g, k⟩ := h.exists_copy c (Laurent.Nominal.lies f); exact ⟨g • f, k⟩

instance : Sited C.Fn where
  lies := C.cls_surjective.forall.2 fun f => C.lies_cls f.2.1
  commute h := by
    obtain ⟨T, c, p, q⟩ := h.exists_countable
    obtain ⟨f, rfl, l⟩ := C.exists_off p c
    obtain ⟨U, s, d, l⟩ := l.exists_countable
    obtain ⟨g, rfl, k⟩ := C.exists_off (q.mono (by grind)) d
    exact (Sited.commute ⟨U, l, k⟩).map _

instance : Filtered C.Fn := .top _

theorem exists_gauss : ∃ G : Len 0 C.Fn, ∀ {a b : Type} [Fintype a] [Fintype b] (v) (f : Matrix a b C.seq), G.len v (f.map C.cls) = C.seqLen.len v f :=
  (C.seqLen.exists_extend C.cls {1} id (fun x h _ => by simpa [seqLen_row] using C.cls_eq.1 (h.trans C.cls.map_zero.symm))
    (by rintro _ rfl; exact ⟨trivial, fun v => (C.seqLen.unit v).ge, 1, trivial, by simp⟩)
    fun x _ _ => ⟨1, rfl, fun i => (C.cls_surjective (x i)).imp fun _ h => ⟨trivial, by simp [h]⟩⟩).imp fun _ h _ _ _ _ v _ => h v 1 rfl (by simp)

def gauss : Len 0 C.Fn := C.exists_gauss.choose

theorem gauss_cls (v) (f : Matrix a b C.seq) : C.gauss.len v (f.map C.cls) = C.seqLen.len v f := C.exists_gauss.choose_spec v f

abbrev norm (x : C.Fn) : ℝ := C.gauss.row 0 fun _ : Unit => x

theorem norm_cls (f) : C.norm (C.cls f) = C.seqLen.row 0 fun _ : Unit => f := C.gauss_cls _ (.of fun _ _ => f)

theorem tendsto_gauss (f : Matrix a b C.seq) : Tendsto (fun k => C.length C.θ (f.map (·.1 k))) 𝒰 (𝓝 (C.gauss.len (fun _ => 0) (f.map C.cls) * C.θ)) :=
  C.gauss_cls _ f ▸ C.tendsto_limit (φ := fun z => slab C.θ (f.map (·.1 z.1 z.2))) (by fun_prop)

theorem tendsto_norm (f : C.seq) : Tendsto (fun k => C.size C.θ (f.1 k)) 𝒰 (𝓝 (C.norm (C.cls f) * C.θ)) := by
  rw [norm_cls, seqLen_row]; exact C.tendsto_limit (φ := fun z => lenIn (-1) C.θ (f.1 z.1 z.2)) (by fun_prop)

theorem eq_zero {x : C.Fn} (h : C.norm x ≤ 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := C.cls_surjective x
  rwa [← C.cls.map_zero, cls_eq, sub_zero, ← norm_cls]

theorem norm_mul (x y z : C.Fn) : C.norm (x * y * z) ≤ C.norm y := C.gauss.row_le (s := 0) x (fun _ _ => z) (by tauto) (by simp [mul_assoc])

theorem norm_le (x : C.Fn) : C.norm x ≤ 1 := (C.gauss.le_source ..).trans (by simp [vol])
@[simp] theorem norm_one : C.norm 1 = 1 := C.gauss.unit 0
@[simp] theorem norm_zero : C.norm 0 = 0 := C.gauss.zero

theorem le_norm_mul (x y : C.Fn) : C.norm y + C.norm x ≤ 1 + C.norm (x * y) := by
  convert C.gauss.sylvester (u := fun _ => 0) (v := fun _ => 0) (.of fun _ _ : Unit => x) (C := .of fun _ _ : Unit => y) (by tauto)
  · simp [vol]
  · ext; simp [Matrix.mul_apply]

end ChartWithDepth
end SteinbergForms.Canonical.Forms
