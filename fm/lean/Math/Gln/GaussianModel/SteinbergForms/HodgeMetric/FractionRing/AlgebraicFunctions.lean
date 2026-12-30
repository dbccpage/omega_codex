import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Fractions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.FilledFibre
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices

noncomputable section
namespace SteinbergForms.HodgeMetricFramesVote.Approx
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝓕 𝓖 : Set (Weight Y.Pt)} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A B : Y.Pt → K.Sub ι} {ε : ℝ}

theorem of_near (h : ∀ ε > 0, ∃ B, Approx Y 𝓖 B ∧ ∀ w ∈ 𝓕, (w fun y => dist (B y) (A y)) ≤ ε) (l : 𝓕 ⊆ 𝓖) : Approx Y 𝓕 A := fun i ε e =>
  have ⟨B, b, h⟩ := h _ (half_pos e)
  have ⟨C, c, k⟩ := b i _ (half_pos e)
  ⟨C, c, fun w m => (w.mono fun y => dist_triangle (C y) (B y) (A y)).trans (by rw [Weight.map_add]; linarith [h w m, k w (l m)])⟩

protected theorem comap (a : Approx Y 𝓕 A) (f : Mat κ ι) : Approx Y 𝓕 fun y => (A y).comap f := by
  simpa only [ev_mat, Lin.Map.preimage_ofMat] using a.preimage (D := 0) (g := .of fun k j _ => (f.row k j : Bop K)) fun _ _ => Y.const_mem _

protected theorem map (a : Approx Y 𝓕 A) (f : Mat ι κ) : Approx Y 𝓕 fun y => (A y).map f := fun _ ε e => by
  obtain ⟨B, ⟨Φ, h⟩, d⟩ := a ‹_› ε e
  exact ⟨_, ⟨Φ.push .bot (g := .of fun k j _ => (f.row k j : Bop K)) fun _ _ => mem_all (Y.const_mem _), fun _ => rfl⟩,
    fun w m => le_trans (w.mono fun y => by simpa [ev_mat, h] using dist_map_le f (B y) (A y)) (d w m)⟩

theorem const' (X : K.Sub ι) : Approx Y 𝓕 fun _ => X := by
  obtain ⟨f, e⟩ := FilledFibreForms.exists_act_ball (lat_within_ball X 0)
  obtain ⟨a, m, h⟩ := Forms.IsMatrix.const (Y := Y.toForms) (f := f) (e ▸ lat_within_ball X 0)
  simpa only [← toMap_eq, h, show f.range = X by simpa using congr(span $e)] using range (𝓕 := 𝓕) m

protected theorem pi {A : Y.Pt → κ → K.Sub ι} (h : ∀ k, Approx Y 𝓕 (A · k)) : Approx Y 𝓕 fun y => .pi (A y) := by
  simp only [Lin.Sub.pi, Lin.Sub.inter]
  induction @Finset.univ κ (.ofFinite κ) using Finset.cons_induction with
  | empty => exact of_definable .top
  | cons i s _ ih => simp only [Finset.inf_cons]; exact ((h i).comap _).inf ih

protected theorem relImage (a : Approx Y 𝓕 A) (R : K.Sub (ι ⊕ κ)) : Approx Y 𝓕 fun y => R.relImage (A y) := by
  unfold relImage; with_reducible first | exact ((a.comap _).inf (const' R)).map _ | exact ((const' R).inf (a.comap _)).map _

theorem spanned (a : Approx Y {Y.gauss.mean} A) (e : 0 < ε) : ∃ D, Y.gauss.Spanned D ε A := by
  obtain ⟨B, ⟨Φ, h⟩, d⟩ := a ‹_› _ (half_pos e)
  obtain ⟨D, f, g⟩ := Φ.exists_weight
  obtain ⟨t, l, p⟩ := ((Frames.List.Spanned.cost_eventually_mul_one_add_inv_pow_sub_one_le n (Nat.card Φ.μ) (half_pos e)).and (eventually_gt_atTop 0)).exists
  refine ⟨_, (((Frames.List.Spanned.range (.mono ⟨_, g, toMap_eq _⟩ le_sup_left)).preimage (D := D ⊔ .std n 1) (.mono ⟨_, f, toMap_eq _⟩ le_sup_left)
    (fun k => (Divisor.ample_std k).trans_le (Divisor.deg_le le_sup_right k)) p).near (δ := ε / 2) ?_).mono le_rfl (by linarith)⟩
  simpa [← h, Formula.sub] using d _ rfl

theorem exists_col (a : Approx Y {Y.gauss.mean} A) (e : 0 < ε) :
    ∃ x : ι → Y.ring, (Y.gauss.mean fun y => dist (col (fun i => (x i).1) y).range (A y)) ≤ (Y.gauss.mean fun y => |rk (A y) - 1|) + 3 * ε := by
  obtain ⟨x, C, l, d, h⟩ : ∃ (x : ι → Y.ring) (C : Y.Pt → K.Sub ι), (∀ y, (col (fun i => (x i).1) y).range ≤ C y) ∧ (Y.gauss.mean fun y => dist (C y) (A y)) ≤ ε ∧
      (Y.gauss.mean fun y => min 1 (rk (C y))) - ε ≤ Y.gauss.mean fun y => rk (col (fun i => (x i).1) y).range := by
    obtain ⟨D, κ, _, f, m, d⟩ := a.spanned e
    obtain ⟨c, h⟩ := Y.gauss.exists_column (a := f) (b := (0 : Matrix ι Unit _)) (fun i k => ⟨_, m i k⟩) (fun _ _ => zero_mem _) e
    have z (y) : (Bop.toMap ((0 : Matrix ι Unit (Y.Pt → Bop K)).map (· y))).range = ⊥ := by ext; simp [Bop.toMap_apply, funext_iff, eq_comm]
    let x (i) : Y.ring := ∑ k, ⟨f i k, _, m i k⟩ * ⟨fun _ => c k (), _, Y.const_mem _⟩
    have q (y) : col (fun i => (x i).1) y = Bop.toMap (f.map (· y) * c) := by
      rw [col, ← toMap_eq]; exact congrArg _ (Matrix.ext fun _ _ => by simp [Matrix.mul_apply, x])
    refine ⟨x, _, fun y => ?_, d, by simpa only [z, excess_bot₂, q] using h⟩
    rw [q, Bop.toMap_mul, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
  have key (B C A : K.Sub ι) (l : B ≤ C) : dist B A ≤ |rk A - 1| + 2 * dist C A + min 1 (rk C) - rk B := by
    have := dist_triangle B C A
    rw [dist_of_le l] at this
    cases min_cases 1 (rk C) <;> linarith [le_of_abs_le (abs_rk_sub_le C A), le_abs_self (rk A - 1), abs_nonneg (rk A - 1), dist_nonneg (x := C) (y := A)]
  exact ⟨x, (Y.gauss.mean.mono fun y => key _ _ (A y) (l y)).trans (by simp only [Weight.map_add, Weight.map_sub, Weight.const_mul]; linarith)⟩

end SteinbergForms.HodgeMetricFramesVote.Approx

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open HodgeMetricFramesVote (Approx)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] {P ι κ : Type} [Finite ι] [Finite κ]

structure Near (𝒰 : Ultrafilter ℕ) (w : ℕ → Weight P) [∀ i, (w i).IsMean] (A B : ℕ → P → K.Sub ι) : Prop where
  le : (joint 𝒰 w fun p => dist (A p.1 p.2) (B p.1 p.2)) ≤ 0

namespace Near
variable {𝒰 : Ultrafilter ℕ} {w : ℕ → Weight P} [∀ i, (w i).IsMean] {A B C D : ℕ → P → K.Sub ι} {E F : ℕ → P → K.Sub κ}

theorem of_le (h : Near 𝒰 w A B) (l : ∀ i y, dist (E i y) (F i y) ≤ dist (A i y) (B i y)) : Near 𝒰 w E F := ⟨(Weight.mono _ fun _ => l ..).trans h.le⟩

theorem of_le₂ (h : Near 𝒰 w A B) (k : Near 𝒰 w C D) (l : ∀ i y, dist (E i y) (F i y) ≤ dist (A i y) (B i y) + dist (C i y) (D i y)) : Near 𝒰 w E F :=
  ⟨((joint 𝒰 w).mono fun p => l p.1 p.2).trans (by rw [Weight.map_add]; exact add_nonpos h.le k.le)⟩

protected theorem rfl : Near 𝒰 w A A := ⟨by simp⟩
protected theorem symm (h : Near 𝒰 w A B) : Near 𝒰 w B A := h.of_le fun _ _ => (dist_comm ..).le
protected theorem trans (h : Near 𝒰 w A B) (k : Near 𝒰 w B C) : Near 𝒰 w A C := h.of_le₂ k fun _ _ => dist_triangle ..
theorem inf (h : Near 𝒰 w A B) (k : Near 𝒰 w C D) : Near 𝒰 w (fun i y => A i y ⊓ C i y) fun i y => B i y ⊓ D i y := h.of_le₂ k fun _ _ => dist_inf_inf ..
protected theorem map (f : Mat ι κ) (h : Near 𝒰 w A B) : Near 𝒰 w (fun i y => (A i y).map f) fun i y => (B i y).map f := h.of_le fun _ _ => dist_map_le ..
protected theorem comap (f : Mat κ ι) (h : Near 𝒰 w A B) : Near 𝒰 w (fun i y => (A i y).comap f) fun i y => (B i y).comap f := h.of_le fun _ _ => dist_comap_le ..

theorem rk_eq (h : Near 𝒰 w A B) : (joint 𝒰 w fun p => rk (A p.1 p.2)) = joint 𝒰 w fun p => rk (B p.1 p.2) :=
  eq_of_abs_sub_nonpos ((Weight.abs_sub_le _).trans ((Weight.mono _ fun _ => abs_rk_sub_le ..).trans h.le))

end Near

variable [SteinbergRankThree.Datum] [ValuedField K]

def ratio (c f : Bop K) : K.Sub (Unit ⊕ Unit) := ((Bop.val c).pair (Bop.val f)).range

theorem ratio_fst (c f : Bop K) : rk ((ratio c f).map .fst) = c.rank := congrArg rk (by ext; simp [ratio])

theorem ratio_smul (g : Laurent.Sym) (c f : Bop K) : ratio (g • c) (g • f) = perm g (ratio c f) := by simp [ratio]

theorem dist_ratio (x c f : Bop K) : dist (Bop.val x).graph (ratio c f) ≤ 2 * (x * c - f).rank + (1 - c.rank) := by
  have : exc (ratio c f) (Bop.val x).graph = (x * c - f).rank := by
    rw [show (Bop.val x).graph = ((Bop.val x).copair (-1)).ker by ext; simp [Lin.Map.mem_graph, add_neg_eq_zero], ← Lin.Map.rk_image]
    exact congrArg rk (by ext; simp [ratio, sub_eq_add_neg])
  have r := ratio_fst c f ▸ rk_map_le .fst (ratio c f)
  rw [dist_comm, dist_eq_two_mul_excess, this]; simp; linarith

def addRel (A B : K.Sub (Unit ⊕ Unit)) : K.Sub (Unit ⊕ Unit) := (relOfMat (.fst + .snd)).relComp ((A.relProd B).relComp (relOfMat (.pair 1 1)))

theorem graph_add (a b : K.Map Unit Unit) : (a + b).graph = addRel a.graph b.graph :=
  rel_ext fun x y => by simpa [addRel] using ⟨fun h => ⟨Sum.elim (a x) (b x), ⟨rfl, rfl⟩, h⟩, fun ⟨_, h, e⟩ => by rwa [h.1, h.2]⟩

namespace Rand
variable {𝒰 : Ultrafilter ℕ} {w : ℕ → Weight P} [∀ i, (w i).IsMean] {x y : Rand 𝒰 w K} {A B : ℕ → P → K.Sub (Unit ⊕ Unit)} {a : ℕ → P → Bop K}

def HasGraph (x : Rand 𝒰 w K) (A : ℕ → P → K.Sub (Unit ⊕ Unit)) : Prop := Near 𝒰 w (fun i y => (Bop.val (x.out i y)).graph) A

theorem near_iff {b : ℕ → P → Bop K} : Near 𝒰 w (fun i y => (Bop.val (a i y)).graph) (fun i y => (Bop.val (b i y)).graph) ↔ mk 𝒰 w a = mk 𝒰 w b := by
  have : (joint 𝒰 w fun p => dist (Bop.val (a p.1 p.2)).graph (Bop.val (b p.1 p.2)).graph) = 2 * meanRank 𝒰 w (a - b) := by simp [Bop.dist_graph, meanRank]
  exact ⟨fun h => mk_eq.2 (by linarith [h.le]), fun h => ⟨by linarith [mk_eq.1 h]⟩⟩

theorem hasGraph_mk : (mk 𝒰 w a).HasGraph A ↔ Near 𝒰 w (fun i y => (Bop.val (a i y)).graph) A :=
  ⟨(near_iff.2 (mk_out _).symm).trans, (near_iff.2 (mk_out _)).trans⟩

theorem HasGraph.unique (h : x.HasGraph A) (k : y.HasGraph A) : x = y := by simpa using near_iff.1 (h.trans k.symm)

theorem HasGraph.mul_add (h : x.HasGraph A) (k : y.HasGraph B) : (x * y).HasGraph (fun i y => (A i y).relComp (B i y)) ∧
    (x + y).HasGraph fun i y => addRel (A i y) (B i y) := by
  induction x; induction y
  rw [← map_mul, ← map_add]
  simp only [hasGraph_mk, Pi.mul_apply, Pi.add_apply] at h k ⊢
  simp only [map_mul, map_add, graph_add, addRel, show ∀ a b : K.Map Unit Unit, (a * b).graph = _ from fun a b => Lin.Map.graph_comp .., relComp, relSymm, reindex, relProd]
  constructor <;> repeat' with_reducible first | assumption | exact .rfl | apply Near.map | apply Near.comap | apply Near.inf

theorem HasGraph.norm_eq (h : x.HasGraph A) : ‖x‖ = joint 𝒰 w fun p => rk ((A p.1 p.2).map .snd) :=
  .trans (Weight.congr _ fun _ => congrArg rk (by ext; rw [mem_map_snd]; simp)) (Near.map .snd h).rk_eq

end Rand

variable {n : ℕ} {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {N : SubField Ω}

open Frac

theorem Frac.hasGraph_iff {x : Frac Y 𝒰} {c f A} (u : IsUnit (of 𝒰 c)) (e : x * of 𝒰 c = of 𝒰 f) :
    (val x).HasGraph A ↔ Near 𝒰 (fun _ => Y.gauss.mean) (fun i y => ratio ((c i).1 y) ((f i).1 y)) A := by
  suffices (val x).HasGraph fun i y => ratio ((c i).1 y) ((f i).1 y) from ⟨this.symm.trans, this.trans⟩
  have p : 1 ≤ joint 𝒰 (fun _ => Y.gauss.mean) fun p => ((c p.1).1 p.2).rank := (isUnit_iff_norm.1 u).trans_eq (norm_of c)
  have q := (Rand.mk_eq (𝒰 := 𝒰) (w := fun _ => Y.gauss.mean) (a := (val x).out * fun i => (c i).1) (b := fun i => (f i).1)).1 (by
    rw [map_mul, Rand.mk_out]; exact congrArg val e)
  exact ⟨(Weight.mono _ fun _ => dist_ratio ..).trans (by simp [meanRank] at q ⊢; linarith)⟩

variable [n.AtLeastTwo]

variable (Y N) in
structure Dominant where
  emb : Y.Pt → PartialFieldEmb N K
  approx {X : Ω.Sub (Unit ⊕ Unit)} : N X → Approx Y {Y.gauss.mean} (emb · X)

variable (𝒰 N) in
abbrev opsIn : Subring (Op (FieldUltrapower 𝒰 Ω)) := Twigs.ops (N.upow 𝒰).toClass

namespace Dominant
variable (σ : Dominant Y N) {f g : Op (FieldUltrapower 𝒰 Ω)} {X Z : ℕ → Ω.Sub (Unit ⊕ Unit)}

def pull (f : Op (FieldUltrapower 𝒰 Ω)) : Frac Y 𝒰 :=
  Classical.epsilon fun x => ∀ X, (∀ i, N (X i)) → ulim 𝒰 X = f.graph → (val x).HasGraph fun i y => σ.emb y (X i)

theorem hasGraph (h : ∀ i, N (X i)) (e : ulim 𝒰 X = f.graph) : (val (σ.pull f)).HasGraph fun i y => σ.emb y (X i) := by
  refine Classical.epsilon_spec (p := fun x : Frac Y 𝒰 => ∀ X, (∀ i, N (X i)) → ulim 𝒰 X = f.graph → (val x).HasGraph fun i y => σ.emb y (X i)) ?_ X h e
  obtain ⟨ε, p, bd, z⟩ := exists_null 𝒰
  choose x d using fun i => (σ.approx (h i)).exists_col (p i)
  have near : Near 𝒰 (fun _ => Y.gauss.mean) (fun i y => ratio ((x i (.inl ())).1 y) ((x i (.inr ())).1 y)) fun i y => σ.emb y (X i) := by
    have q (i y) : (HodgeMetricFramesVote.col (x i · |>.1) y).range = ratio ((x i (.inl ())).1 y) ((x i (.inr ())).1 y) := congrArg Lin.Map.range (by ext _ (_ | _) <;> simp)
    simp only [q, (σ.emb _).rk_eq (h _), Weight.const, Weight.IsMean.mass_eq, one_mul] at d
    refine ⟨(joint_le 𝒰 _ (by exact .of_forall d) (g := fun i => |rk (X i) - 1| + 3 * ε i)).trans ?_⟩
    simp [z, ultrafilterLimitMean_eq ((tendsto_rk_ultralimit 𝒰 X).sub_const 1).abs, e]
  have u : IsUnit (of 𝒰 (x · (.inl ()))) := by
    have := (near.map .fst).rk_eq
    simp only [ratio_fst, ← (σ.emb _).map_map _ (h _), (σ.emb _).rk_eq (N.map (h _))] at this
    rw [joint_fst 𝒰 _ fun i => rk ((X i).map .fst), ultrafilterLimitMean_eq (tendsto_rk_ultralimit ..)] at this
    rw [isUnit_iff_norm, norm_def, val_of, Rand.of_apply, Rand.norm_mk, this]; simp [e]
  refine ⟨of 𝒰 (x · (.inr ())) * (of 𝒰 (x · (.inl ())))⁻¹, fun Z k q => (hasGraph_iff u (by rw [mul_assoc, inv_mul u, mul_one])).2 (near.trans ⟨?_⟩)⟩
  simp only [(σ.emb _).dist_eq (h _) (k _)]
  rw [joint_fst 𝒰 _ fun i => dist (X i) (Z i), ultrafilterLimitMean_eq (ultralimit_eq_iff.1 (e.trans q.symm))]

theorem pull_mul (h : f ∈ opsIn 𝒰 N) (k : g ∈ opsIn 𝒰 N) : σ.pull (f * g) = σ.pull f * σ.pull g := by
  obtain ⟨⟨X, -, h, e⟩, Z, -, k, q⟩ := And.intro h k
  refine val_injective <| (σ.hasGraph (fun i => N.relComp (h i) (k i)) (by simp [e, q, Op.graph_mul])).unique ?_
  simpa [h, k] using ((σ.hasGraph h e).mul_add (σ.hasGraph k q)).1

theorem pull_add (h : f ∈ opsIn 𝒰 N) (k : g ∈ opsIn 𝒰 N) : σ.pull (f + g) = σ.pull f + σ.pull g := by
  obtain ⟨⟨X, -, h, e⟩, Z, -, k, q⟩ := And.intro h k
  have a (i) := N.relProd (h i) (k i)
  have b (i) := N.relComp (a i) (N.relOfMat (f := .pair (1 : Mat Unit Unit) 1))
  have m (i) : N (addRel (X i) (Z i)) := N.relComp N.relOfMat (b i)
  have r (y i) : σ.emb y (addRel (X i) (Z i)) = addRel (σ.emb y (X i)) (σ.emb y (Z i)) := by
    rw [addRel, PHom.map_relComp _ N.relOfMat (b i), PHom.map_relComp _ (a i) N.relOfMat, PHom.map_relProd _ (h i) (k i), PHom.map_relOfMat, PHom.map_relOfMat, addRel]
  have l : ulim 𝒰 (fun i => addRel (X i) (Z i)) = (f + g).graph := by
    rw [(ultralimit_natural₂ (K := fun _ => Ω) 𝒰 X Z @addRel (by simp [addRel])).2, e, q, Op.graph_add, addRel]
  refine val_injective <| (σ.hasGraph m l).unique ?_
  simpa only [r, map_add] using ((σ.hasGraph h e).mul_add (σ.hasGraph k q)).2

theorem norm_pull (h : f ∈ opsIn 𝒰 N) : ‖σ.pull f‖ = ‖f‖ := by
  obtain ⟨X, -, h, e⟩ := h
  simp only [norm_def, (σ.hasGraph h e).norm_eq, ← (σ.emb _).map_map _ (h _), (σ.emb _).rk_eq (N.map (h _))]
  rw [joint_fst 𝒰 _ fun i => rk ((X i).map .snd), ultrafilterLimitMean_eq (tendsto_rk_ultralimit ..), ultralimit_map₂, e]; rfl

theorem isUnit_pull (h : f ∈ opsIn 𝒰 N) (u : IsUnit f) : IsUnit (σ.pull f) := by
  rw [isUnit_iff_norm, σ.norm_pull h, ← Op.rk_range, Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 u).2]; simp

@[simp] theorem pull_one : σ.pull (1 : Op (FieldUltrapower 𝒰 Ω)) = 1 :=
  (σ.isUnit_pull (one_mem _) isUnit_one).mul_left_cancel (by simp [← σ.pull_mul (𝒰 := 𝒰) (one_mem _) (one_mem _)])

variable (𝒰) in
@[simps!] def hom : opsIn 𝒰 N →+* Frac Y 𝒰 := .mk' ⟨⟨(σ.pull ·.1), σ.pull_one⟩, fun f g => σ.pull_mul f.2 g.2⟩ fun f g => σ.pull_add f.2 g.2

theorem pull_sum {J : Type*} {s : Finset J} {f : J → Op (FieldUltrapower 𝒰 Ω)} (h : ∀ j, f j ∈ opsIn 𝒰 N) : σ.pull (∑ j ∈ s, f j) = ∑ j ∈ s, σ.pull (f j) := by
  simpa [-map_sum] using map_sum (σ.hom 𝒰) (fun j => ⟨_, h j⟩) s

theorem pull_inj (h : f ∈ opsIn 𝒰 N) (k : g ∈ opsIn 𝒰 N) (e : σ.pull f = σ.pull g) : f = g := by
  have : σ.pull (f - g) = σ.pull f - σ.pull g := map_sub (σ.hom 𝒰) ⟨f, h⟩ ⟨g, k⟩
  rw [← Op.graph_inj, ← dist_eq_zero, Op.dist_graph, ← σ.norm_pull (sub_mem h k), this, e]; simp

theorem pull_smul (s : Laurent.Sym) (h : f ∈ opsIn 𝒰 N) : σ.pull (s • f) = s • σ.pull f := by
  obtain ⟨X, -, h, e⟩ := h
  obtain ⟨c, a, u, q⟩ := (σ.pull f).exists_denom
  refine val_injective <| (σ.hasGraph (fun i => N.perm_mem s (h i)) (by simp [e])).unique ((hasGraph_iff (c := s • c) (f := s • a) (by simpa [← smul_of])
    (by simp [← smul_of, ← q])).2 (((hasGraph_iff u q).1 (σ.hasGraph h e)).of_le fun i y => ?_))
  simp [ratio_smul, (σ.emb y).map_perm s (h i)]

theorem pull_const {c : ℕ → Bop K} (h : ∀ i, N (X i)) (e : ulim 𝒰 X = f.graph) {Z : ℕ → K.Sub _} (k : ∀ i y, σ.emb y (X i) = Z i)
    (q : ulim 𝒰 (fun i => (Bop.val (c i)).graph) = ulim 𝒰 Z) : σ.pull f = const Y 𝒰 c := by
  refine val_injective ((σ.hasGraph h e).unique (Rand.hasGraph_mk.2 ⟨?_⟩))
  simp only [k]
  exact ((joint_fst 𝒰 _ fun i => dist (Bop.val (c i)).graph (Z i)).trans (ultrafilterLimitMean_eq (ultralimit_eq_iff.1 q))).le

theorem move_pull {Γ : Type} [Group Γ] (T : Y.Toric Γ) {u : ℕ → _} {𝓕 : Set _} (le : Y.gauss.mean ∈ 𝓕) (t : ∀ i, Y.gauss.mean.map (T.move (u i)) ∈ 𝓕)
    (h : ∀ i, N (X i)) (k : ∀ i, N (Z i)) (e : ulim 𝒰 X = f.graph) (e' : ulim 𝒰 Z = g.graph) (near : ∀ i, Approx Y 𝓕 (σ.emb · (X i)))
    (eq : ∀ i, ∀ᶠ y in Y.gauss.mean.ae, σ.emb (T.move (u i) y) (X i) = σ.emb y (Z i)) : move T u (σ.pull f) = σ.pull g := by
  obtain ⟨c, a, w, q⟩ := (σ.pull f).exists_denom
  refine val_injective (((hasGraph_iff (c := fun i => moveRing T (u i) (c i)) (f := fun i => moveRing T (u i) (a i))
    (by rw [← move_of]; exact w.map _) (by rw [← move_of, ← map_mul, q, move_of])).2
    ⟨le_of_eq_of_le ?_ ((hasGraph_iff w q).1 (σ.hasGraph h e)).le⟩).unique (σ.hasGraph k e'))
  rw [joint_apply, joint_apply]
  refine (ultrafilterLimitMean 𝒰).congr fun i => ?_
  have : Approx Y 𝓕 fun y => ratio ((c i).1 y) ((a i).1 y) := by
    obtain ⟨D, -, m⟩ := Y.exists_divisor fun j : Unit ⊕ Unit => (j.elim (fun _ => c i) fun _ => a i).2
    convert Approx.range (𝓕 := 𝓕) (g := .of fun (j : Unit ⊕ Unit) (_ : Unit) => (j.elim (fun _ => c i) fun _ => a i).1) fun j _ => m j using 2
    exact congrArg Lin.Map.range (by ext _ (_ | _) <;> simp)
  refine (Y.gauss.mean.congr_ae (g := fun y => dist (ratio ((c i).1 (T.move (u i) y)) ((a i).1 (T.move (u i) y))) (σ.emb (T.move (u i) y) (X i)))
    ((eq i).mono fun y e => by rw [e]; rfl)).trans ?_
  change _ = Y.gauss.mean fun y => dist (ratio ((c i).1 y) ((a i).1 y)) (σ.emb y (X i))
  simp only [dist_eq_excess_add_excess, Weight.map_add, this.mean_excess_move T le (near i) (t i), (near i).mean_excess_move T le this (t i)]

end Dominant
end SteinbergForms.Cover
