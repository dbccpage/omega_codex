import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.ApproximateBases
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.DiagonalLimits
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Functions

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap Deep deep_iff)
open Filling.Divisor (std)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
open Model.Const (Rep Above Nearly constant)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {S : Set Site} {θ Θ η τ : ℝ} {𝒰 : Ultrafilter ℕ} {V : ValuedPow 𝒰 1 K}

theorem exists_integral_lift (sc : SteinbergRankThree.Limit.Scaled V) {b : V.K.Map ι κ} (l : b.act (ball 0) ≤ ball τ) (p : 0 < τ) (s : S.Countable) (o : On Sᶜ b.graph) :
    ∃ a, Filling.Tends V a b ∧ ∀ i, On Sᶜ (a i).graph ∧ (a i).act (ball 0) ≤ ball 0 := by
  obtain ⟨a, w, t⟩ := Canonical.Limit.exists_lift sc b (torsion l le_rfl)
  have trim i : ∃ c : K.Map ι κ, c.act (ball 0) ≤ ball 0 ∧ rk (a i - c).range ≤ len ((a i).act (ball 0)) (ball τ) / τ := by
    obtain ⟨t, deep⟩ : (a i).act (ball 0) ≲ ball τ := (w i).trans (by within)
    replace deep : ball t ≤ (a i).submodulePreimage (ball τ) := act_le_iff.1 (by simpa [← act_twist] using deep)
    obtain ⟨X, le, r⟩ := exists_summand (θ := t) ((a i).submodulePreimage (ball τ)) p.le
    obtain ⟨π, idem, rfl, e⟩ := exists_projector X
    rw [dep_eq le_rfl, sup_eq_right.2 deep, ← len_image _ _ _ ((w i).trans (by within))] at r
    rw [sup_eq_right.2 deep, ← act_le_iff] at le
    refine ⟨(a i).comp π, by simpa [e, act_twist] using (twist (-τ)).mono le, (le_div_iff₀' p).2 (r.trans' ?_)⟩
    rw [Lin.Map.rk_image]; gcongr
    exact Lin.Map.image_le_iff.2 fun x _ => by simp [show π (π x) = π x from congr($idem x)]
  choose c i r using trim
  have k := Canonical.Limit.tends_of_rank t (Canonical.Limit.tame (t := 0) (.of_forall (by simpa using i)))
    (squeeze_zero (fun _ => rk_nonneg _) r (by simpa [len_of_le l] using (t.tendsto_len sc τ).div_const τ))
  choose T cT oT using fun i => exists_on (c i).graph
  obtain ⟨R, lR, cR, o⟩ := On.exists_countable o
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint cR (Set.countable_iUnion cT) s (Set.subset_compl_iff_disjoint_left.1 lR)
  have e : (perm g).onMap b = b := Lin.Map.graph_injective (by rw [← Hom.map_graph, On.fixed o fix])
  exact ⟨_, e ▸ k.perm g, fun j => ⟨by rw [← Hom.map_graph]; exact On.compl (On.image (On.mono (oT j) (Set.subset_iUnion T j)) g) d,
    by simpa [move_act] using (move g).mono (i j)⟩⟩

theorem tendsto_dep (sc : SteinbergRankThree.Limit.Scaled V) {a c} {b : V.K.Map ι κ} {d : V.K.Map α κ} (h : Filling.Tends V a b) (k : Filling.Tends V c d)
    (i : ∀ i, (a i).act (ball 0) ≤ ball 0) (θ) :
    Tendsto (fun i => dep θ ((a i).act (ball 0)) ((c i).act (ball 0))) 𝒰 (𝓝 (len (b.act (ball 0)) (d.act (ball 0) ⊔ ball θ))) := by
  simpa [dep_eq (i _), sup_comm (ball θ)] using h.tendsto_len_sup sc k θ

theorem tendsto_dep_zero (sc : SteinbergRankThree.Limit.Scaled V) {a c} {b : V.K.Map ι κ} (h : Filling.Tends V a b) (k : Filling.Tends V c b) (θ) :
    Tendsto (fun i => dep θ ((a i - c i).act (ball 0)) ⊥) 𝒰 (𝓝 0) := by
  obtain ⟨t, l⟩ := (h.sub k).le
  exact squeeze_zero' (.of_forall fun _ => dep_nonneg ..) (l.mono fun i l => len_mono inf_le_left le_sup_left (torsion l le_rfl))
    (by simpa using (h.sub k).tendsto_len sc θ)

theorem tends_right {a} {b : V.K.Map ι κ} (h : Filling.Tends V a b) : Filling.Tends V (fun i => (a i).right α) (b.right α) := by
  classical
  have e {L : Lin} (f : L.Map ι κ) : f.right α =
      ∑ j, (Lin.Map.ofMat (.of fun x p => if p.1 = j then x p.2 else 0)).comp (f.comp (.ofMat (.pull (j, ·)))) := by ext; simp
  simp only [e]; exact .sum _ fun _ _ => (Tends.ofMat _).comp (h.comp (.ofMat _))

theorem tends_left {a} {b : V.K.Map ι κ} (h : Filling.Tends V a b) : Filling.Tends V (fun i => (a i).left α) (b.left α) :=
  (Tends.ofMat _).comp ((tends_right h).comp (.ofMat _))

theorem tends_copair {a c} {b : V.K.Map ι κ} {d : V.K.Map α κ} (h : Filling.Tends V a b) (k : Filling.Tends V c d) :
    Filling.Tends V (fun i => (a i).copair (c i)) (b.copair d) := by
  have e {L : Lin} (f : L.Map ι κ) (g : L.Map α κ) : f.copair g = f.comp (.ofMat .fst) + g.comp (.ofMat .snd) := by ext; simp
  simp only [e]; exact (h.comp (.ofMat _)).add (k.comp (.ofMat _))

variable [SteinbergRankThree.Datum]

def rowOf (a : α → Bop K) : K.Map α Unit := ∑ j, (Bop.val (a j)).comp (.ofMat (.pull fun _ => j))

theorem toMap_row (a : Matrix Unit α (Bop K)) : toMap a = rowOf (a ()) := by ext; simp [rowOf, Bop.toMap_apply]

theorem toMap_diagonal [DecidableEq α] {R} [Zero R] {φ : R → Bop K} (z : φ 0 = 0) (c) : toMap ((Matrix.diagonal fun _ : α => c).map φ) = diag α (Bop.val (φ c)) := by
  ext x i; rw [Bop.toMap_apply, Finset.sum_eq_single i] <;> simp +contextual [eq_comm (a := i), z, diag_apply]

theorem rowOf_le {a : α → Bop K} (h : ∀ j, Deep τ (a j)) : (rowOf a).act (ball 0) ≤ ball τ :=
  Finset.sum_induction _ (fun f : K.Map α Unit => f.act (ball 0) ≤ ball τ) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun j _ => by
    grw [act_comp, mat_le]; exact deep_iff.1 (h j)

theorem on_rowOf {a : α → Bop K} (h : ∀ j, (a j).On S) : On S (rowOf a).graph := toMap_row (.of fun _ => a) ▸ FilledFibreForms.on_toMap fun _ => h

theorem dep_rowOf {a : α → Bop K} (h : ∀ j, Deep 0 (a j)) : dep θ ((rowOf a).act (ball 0)) ⊥ ≤ ∑ j, dep θ (a j).lattice ⊥ := by
  unfold rowOf
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp [dep_zero]
  | cons j s _ l => grw [Finset.sum_cons, Finset.sum_cons, dep_add_le (comp_le (deep_iff.1 (h j)) (mat_le _)), l, act_comp, mat_le]; rfl

theorem rowOf_sub (a r : α → Bop K) (c) : rowOf a - (rowOf r).comp (diag α (Bop.val c)) = rowOf fun j => a j - r j * c := by ext; simp [rowOf, diag_apply]

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} [Unbounded (𝒰 : Filter ℕ)] {sc : SteinbergRankThree.Limit.Scaled V} {L : (constant Y sc).Limit} {σ : Scales} {v w z : Width}

theorem value_deep {a D} (m : a ∈ Y.forms D) (o : Off Y.sites a) (h : Above Y τ a) : Deep τ (Y.gauss.value a) :=
  deep_iff.2 <| by simpa using (Y.gauss.vanishes_iff_value (t := τ + Y.gauss.height D) m o).1 ((Y.gauss.vanishes_iff_ae m).2 (by simpa [← deep_iff, Above] using h))

theorem value_congr {a b D} (m : a ∈ Y.forms D) (k : b ∈ Y.forms D) (o : Off Y.sites a) (p : Off Y.sites b) (e : a =ᶠ[Y.gauss.mean.ae] b) :
    Y.gauss.value a = Y.gauss.value b := by
  rw [← sub_eq_zero, ← Y.gauss.value_sub m k o p, ← Bop.rank_eq_zero, Y.gauss.rank_value (sub_mem m k) (o.sub p)]
  exact (Y.gauss.mean.congr_ae (e.mono fun _ e => by simp [e])).trans (mean_const _ 0)

theorem value_unit {a b} (e : Y.Inverse 0 a b) (o : Off Y.sites a) (p : Off Y.sites b) : ball 0 ≤ (Bop.val (Y.gauss.value a)).act (ball 0) := by
  have := value_congr (e.left.mul e.right (F := 0) (by simp)).mem Forms.Integral.one.mem (o.mul p) .one (Y.gauss.ae_le e.mul)
  rw [Y.gauss.value_mul e.left.mem e.right.mem o p, Y.gauss.value_one] at this
  refine le_trans ?_ (act_mono _ (deep_iff.1 (value_deep e.right.mem p e.right.above)))
  simpa [Lin.Map.mul_eq_comp, Bop.lattice] using congr((Bop.val $this).act (ball 0)).ge

open Model.Const in
theorem goes_value {a f D} (r : Rep L a f) (h : Model.Const.Narrow 𝒰 S D a) (z : Y.gauss.height D = 0) (l : Y.sites ⊆ S) (m : f ∈ L.forms D) (o : Off S f) :
    ∃ c, Goes V c (L.gauss.value f) ∧ ∀ᶠ i in 𝒰, c i = Y.gauss.value (a i) := by
  classical
  obtain ⟨e, t, p, k⟩ := exists_slow (of_pos h)
  obtain ⟨b, h, eq⟩ : ∃ b : ℕ → _, (∀ i, Y.Integral (D + std n fun _ => e i) (b i) ∧ Off S (b i)) ∧ ∀ᶠ i in 𝒰, b i = a i :=
    ⟨fun i => if Y.Integral (D + std n fun _ => e i) (a i) ∧ Off S (a i) then a i else 0, fun _ => by dsimp only; split; exacts [‹_›, ⟨.zero, .zero⟩], k.mono (by simp +contextual)⟩
  have reg : (constant Y sc).Regular D 0 b := ⟨⟨_, fun i => ⟨le_add_of_nonneg_right (Divisor.std_nonneg fun _ => (p i).1.le), (h i).1.mem⟩,
    by simpa [← Pi.zero_def] using (tendsto_pi_nhds.2 fun _ : Fin 2 => t).const_add (Divisor.deg D)⟩, fun i => by rw [zero_mul]; exact (h i).1.above (by simpa)⟩
  obtain ⟨g, mem, og, s⟩ := L.exists_form reg (h · |>.2)
  replace l := (sites_constant (L := L)).trans_subset l
  have same : f =ᶠ[L.gauss.mean.ae] g := (r.and (L.gauss.ae_le s)).mono fun _ h => Goes.unique h.1 h.2 (eq.mono fun _ e => by rw [e])
  refine ⟨_, ?_, eq.mono fun _ => congrArg _⟩
  rw [value_congr m mem (o.mono l) (og.mono l) same]; exact L.goes_value reg (h · |>.2.mono l) mem (og.mono l) s

theorem eventually_kernel [DecidableEq α] {p} {q r : α → _} {F : α → _} {u u'} (e : L.Inverse 0 u u') (rp : Rep L p u) (np : Model.Const.Narrow 𝒰 S 0 p)
    (rq : ∀ j, Rep L (q j) (F j * u)) (nq : ∀ j, Model.Const.Narrow 𝒰 S (std n w) (q j)) (rr : ∀ j, Rep L (r j) (F j)) (deep : ∀ᶠ i in 𝒰, ∀ j y, Deep 0 (r j i y))
    (l : Y.sites ⊆ S) (θ₀ : 0 < θ) (η₀ : 0 < η) (z) : ∀ᶠ i in 𝒰, ∀ U : Set Site, U.Countable → Disjoint Y.sites U →
      (∀ y, (p i y).On U ∧ ∀ j, (q j i y).On U ∧ (r j i y).On U) → ∃ H, Kernel σ U θ η z (σ.width w) (fun y => rowOf (r · i y)) H
        ((diag α (Bop.val (Y.gauss.value (p i)))).act (ball 0 ⊓ (rowOf fun j => Y.gauss.value (q j i)).submodulePreimage (ball θ))) := by
  have c : Continuous fun t : ℝ => rk (Y.frame (σ.div (z - σ.width fun _ => t))) := by
    simp only [show ∀ D, rk (Y.frame D) = Y.unit * Divisor.volume D from Y.rk_frame]
    simp only [ Divisor.volume, Scales.div, Divisor.deg_std, Scales.width, Pi.sub_apply]; fun_prop
  obtain ⟨t, t₀, narrow⟩ := ((((c.tendsto 0).const_sub (rk (Y.frame (σ.div z)))).const_mul (θ * Nat.card α)).eventually_lt_const (u := η)
    (by rw [show (σ.width fun _ => 0) = 0 by ext; simp [Scales.width], sub_zero]; simpa)).exists_gt
  have t₁ := tendsto_finsetSum .univ fun j _ => ((rq j).sub ((rr j).mul rp)).tendsto_length 0 θ
  have t₂ := ((rp.tendsto_length 0 θ).const_sub θ).const_mul (Nat.card α : ℝ)
  simp only [sub_self, Model.Const.Above.zero.length_eq, e.full le_rfl θ₀.le, mul_zero] at t₁ t₂
  filter_upwards [deep, np t t₀, eventually_all.2 (nq · t t₀), ((t₁.const_mul 2).add t₂).eventually_le_const (u := η) (by simpa [dep_zero]),
    ((t₂.const_mul (rk (Y.frame (σ.div (z - σ.width fun _ => t))))).const_add _).eventually_le_const (by rw [mul_zero, add_zero]; exact narrow)]
    with i deep fp fq near far U cU dU o
  have fc : (σ.chart Y).IsForm (σ.width fun _ => t) (p i) := ⟨by simpa [Scales.chart_div, div_width] using fp.1, fp.2.mono l⟩
  have fa j : (σ.chart Y).IsForm ((σ.width fun _ => t) + σ.width w) (q j i) := ⟨by
    rw [show (σ.width fun _ => t) + σ.width w = σ.width (w + fun _ => t) by ext; simp [Scales.width]; ring]
    simpa [Scales.chart_div, div_width] using (fq j).1, (fq j).2.mono l⟩
  have ip := fc.1.above (Y := Y) (height_std ..)
  have id j : Above Y 0 (q j i - r j i * p i) := ((fa j).1.above (Y := Y) (height_std ..)).sub (.mul (.of_forall (deep j)) ip)
  have x : (Y.gauss.mean fun y => dep θ (ball 0) ((diag α (Bop.val (p i y))).act (ball 0))) = Nat.card α * (θ - Y.gauss.length 0 θ (p i)) := by
    rw [ip.length_eq]; nth_rw 2 [← mean_const Y.gauss.mean θ]; rw [← Weight.map_sub, ← Weight.const_mul]
    refine Y.gauss.mean.congr_ae (Eventually.mono ip fun y h => ?_)
    have := dep_split (θ := θ) (deep_iff.1 h) (deep_iff.1 h) (sub ⊥)
    rw [dep_ball θ₀.le] at this; rw [← ball_pow, act_diag_pow, dep_pow_pow]; simp [Bop.lattice] at this ⊢; left; linarith
  have y := Y.gauss.mean.mono_ae ((eventually_all.2 id).mono fun y => dep_rowOf (θ := θ))
  rw [Weight.map_sum] at y; simp only [← (id _).length_eq] at y
  have k := kernel (σ := σ) (a := .of fun _ j => q j i) (c := .diagonal fun _ => p i) (r := fun y => rowOf (r · i y)) (z := z) (η := η) (fun _ => fa)
    (fun k j => by rw [Matrix.diagonal_apply]; split; exacts [fc, ⟨.zero, .zero⟩]) cU dU (fun _ j y => ((o y).2 j).1)
    (fun k j y => by rw [Matrix.diagonal_apply]; split; exacts [(o y).1, .zero]) (fun y => on_rowOf ((o y).2 · |>.2)) (fun y => rowOf_le (deep · y)) θ₀
  have d y := toMap_diagonal (α := α) (φ := fun f : Y.Pt → Bop K => f y) rfl (p i)
  simp only [d, toMap_diagonal Y.gauss.value_zero, x] at k; simp only [toMap_row, rowOf_sub] at k
  exact ⟨_, k (near.trans' (by gcongr; exact y)) far⟩

theorem eventually_value {Q : Common fun _ : Unit => σ.chart Y} {N : Nearly Y} (near : ∀ {ε f}, N.Near ε f → Q.NearMap ε fun _ y => Bop.val (f y)) {F : α → _} {ρ}
    (h : ∀ j, F j ∈ Model.Const.ring L N ∧ Above L.toFibre τ (F j) ∧ L.Integral (std n w) (F j) ∧ Off (Y.sites ∪ S) (F j)) (τ₀ : 0 < τ) (s : S.Countable)
    (t : Filling.Tends V ρ (rowOf fun j => L.gauss.value (F j))) (iρ : ∀ i, (ρ i).act (ball 0) ≤ ball 0) (θ₀ : 0 < θ) (Θ₀ : 0 < Θ) (η₀ : 0 < η) (v z) :
    ∀ᶠ i in 𝒰, IsValue Q S θ Θ η v z w (ρ i) := by
  classical
  replace s := Y.countable.union s
  obtain ⟨u, u', p, e, ou, rp, np, k⟩ := Model.Const.exists_fraction (L := L) s (fun _ => height_std ..) (h · |>.2.2)
  choose q rq nq using k
  choose U ε r good dU using fun j => Model.Const.exists_off (h j).2.1 (h j).1 s (.of_forall (h j).2.2.2)
  have deep : ∀ᶠ i in 𝒰, ∀ j y, Deep 0 (r j i y) :=
    eventually_all.2 fun j => ((good j).tendsto.eventually_le_const τ₀).mono fun i l y => ((good j).deep i y).mono (sub_nonneg.2 l)
  have ker {θ} := eventually_kernel (σ := σ) (θ := θ) (η := η) e rp np rq nq (good · |>.rep) deep le_sup_left
  obtain ⟨c, gc, ec⟩ := goes_value rp np (map_zero _) le_sup_left e.left.mem ou.1
  choose a ga ea using fun j => goes_value (rq j) (nq j) (height_std ..) le_sup_left ((h j).2.2.1.mul e.left (add_zero _)).mem ((h j).2.2.2.mul ou.1)
  have l : L.sites ⊆ Y.sites ∪ S := Model.Const.sites_constant.trans_subset le_sup_left
  have tc := Canonical.Limit.tends_diag (ι := α) gc
  have ta : Filling.Tends V (fun i => rowOf (a · i)) ((rowOf fun j => L.gauss.value (F j)).comp (diag α (Bop.val (L.gauss.value u)))) := by
    convert (Tends.sum .univ fun j _ => Tends.comp (ga j) (.ofMat (.pull fun _ => j)) : Filling.Tends V (fun i => rowOf (a · i)) _) using 1
    all_goals try rfl
    ext; simp [rowOf, diag_apply, L.gauss.value_mul (h _).2.2.1.mem e.left.mem ((h _).2.2.2.mono l) (ou.1.mono l)]
  have t₁ := tendsto_dep_zero sc ta (t.comp tc) θ
  have t₂ := tendsto_dep sc .one tc (by simp) θ
  rw [len_of_le (le_sup_of_le_left (by rw [act_one, ← ball_pow, act_diag_pow]; exact pow_mono (value_unit e (ou.1.mono l) (ou.2.mono l))))] at t₂
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt η₀ (Fintype.card α)
  filter_upwards [ker θ₀ η₀ v, ker Θ₀ η₀ z, np 1 one_pos, eventually_all.2 (nq · 1 one_pos), ec, eventually_all.2 ea, eventually_all.2 fun j => (good j).seq δ δ₀,
    ((t₁.const_mul 2).add t₂).eventually_le_const (u := η) (by simpa)] with i k k' fp fq ec ea rat close
  obtain ⟨T, cT, oT⟩ := Y.exists_sites (a := Option.elim' (p i) (q · i)) (Option.rec ⟨_, fp.1.mem⟩ fun j => ⟨_, (fq j).1.mem⟩)
  have cW := (cT.mono (Set.sdiff_subset (t := Y.sites ∪ S))).union (Set.countable_iUnion (good · |>.countable))
  have dW := (Set.disjoint_sdiff_right (t := T)).union_right (Set.disjoint_iUnion_right.2 dU)
  have o y := And.intro (On.inl (T := ⋃ j, U j) ((oT none y).inter (fp.2 y))) fun j => And.intro (On.inl (T := ⋃ j, U j) ((oT (some j) y).inter ((fq j).2 y)))
    (On.inr (S := T \ (Y.sites ∪ S)) (((good j).on i y).mono (Set.subset_iUnion U j)))
  obtain ⟨H, k⟩ := k _ cW (dW.mono_left le_sup_left) o
  obtain ⟨H', k'⟩ := k' _ cW (dW.mono_left le_sup_left) o
  refine ⟨_, _, dW.mono_left le_sup_right, ⟨_, _, _, _, k, k', (Common.NearMap.sum fun j => (near (rat j)).comp (.ofMat _)).mono (by linarith)⟩, ?_⟩
  refine (gap_kernel θ₀.le (rowOf_le fun j => value_deep (fq j).1.mem ((fq j).2.mono le_sup_left) ((fq j).1.above (by simp [height_std]))) (iρ i) ?_).trans
    (by simpa [ec, ea] using close)
  rw [← ball_pow, act_diag_pow]; exact pow_mono (deep_iff.1 (value_deep fp.1.mem (fp.2.mono le_sup_left) (fp.1.above (by simp [height_std]))))

end SteinbergForms.Canonical.PairedFactors
