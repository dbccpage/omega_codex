import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.ProportionalOrders
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.Defs

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Seq
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Maass Maass.Remote Filter Topology
open GaussianFoundations.Motives (RegularPlace)
open Maass.Reduction.ValuationRanks.Valuations

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def divide (τ : Aut L) (f : Mat ι κ) (X : L.Sub ι) : L.Sub (ι ⊕ κ) := X.comap .fst ⊓ ((diag κ τ⁻¹.1).comp (.ofMat f)).graph

variable [World L] [Sheaves L] [Places L] [HasCopies L] {v : L.Place} {a b s t : ℝ} {F : SubField L}

variable (v) in
abbrev low (a : ℝ) (τ : Aut L) : ℝ := rkAt v a .snd τ.1.graph

theorem low_le (τ : Aut L) : low v a τ ≤ 1 := (rkAt_le_card ..).trans (by simp)

theorem rk_poles_le (R : L.Sub (ι ⊕ κ)) : rk (poles (val v) R) ≤ rk ((val v R).map .snd) := rk_mono fun _ m => mem_map_snd.2 ⟨0, mem_poles.1 m⟩

theorem exists_bounded_on_dist_lt {S} {X : L.Sub ι} (o : On S X) {ε : ℝ} (e : 0 < ε) : ∃ B, Bdl B ∧ On S B ∧ dist X B < ε := by
  obtain ⟨B, b, d⟩ := Degrees.dense.exists_dist_lt X e
  obtain ⟨w, p, l⟩ := exists_pos_lt_mul (sub_pos.2 d) (ht B)
  refine ⟨_, Rules.subbundle_smoothing (2 * w) X w, Rules.on_smoothing o .., lt_of_mul_lt_mul_left ?_ p.le⟩
  have := Rules.le_hp (b := 2 * w) (A := X) (w := w) b
  rw [Rules.hp_eq, abs_of_pos (by positivity)] at this
  rw [dist_comm, dist_eq_two_mul_excess] at l ⊢; linarith [ht_nonneg (Rules.subbundle_smoothing (2 * w) X w)]

theorem rkAt_tens (p : 0 ≤ a) (q : 0 ≤ b) (f : Mat ι Unit) (g : Mat κ Unit) {X Y} (i : Indep X Y) :
    rkAt v (a + b) ((Mat.pull (Equiv.punitProd Unit).symm).comp (f.tens g)) (X.tens Y) - (rkAt v a f X + rkAt v b g Y) ∈ Set.Icc (-1) 0 := by
  obtain ⟨S, x, y⟩ := i
  have d {ι : Type} [Finite ι] {S} {X : L.Sub ι} (o : On S X) : X ∈ closure {B | Bdl B ∧ On S B} :=
    Metric.mem_closure_iff.2 fun _ e => (exists_bounded_on_dist_lt o e).imp fun _ => and_assoc.2
  refine isClosed_Icc.closure_subset (map_mem_closure₂ (f := fun X Y => rkAt v (a + b) _ (X.tens Y) - (rkAt v a f X + rkAt v b g Y))
    (by unfold Function.uncurry Lin.Sub.tens; fun_prop) (d x) (d y) fun X x Y y => ?_)
  have i : Indep X Y := ⟨S, x.2, y.2⟩
  have k := Sheaf.apart_sheaf i
  have h := tail_mul_mem (I := (Sheaf.sheaf X).map f) (H := (Sheaf.sheaf Y).map g) (by apart) v p q
  rw [show ∀ I H : L.Sheaf Unit, I * H = _ from fun _ _ => reindex_eq_map .., Sheaf.map_product_map f g k, Sheaf.sheaf_product_sheaf i x.1 y.1,
    Lin.Sub.map_map] at h
  rw [rkAt_eq _ _ _ x.1, rkAt_eq _ _ _ y.1, rkAt_eq _ _ _ (Bdl.tens x.1 y.1), Nat.card_unique, Nat.cast_one]
  constructor <;> linarith [h.1, h.2]

section
variable (r : RegularPlace v) (p : 0 ≤ a) (τ σ : Aut L)
include r p

theorem low_le_pol : low v a σ ≤ pol (val v) (τ⁻¹ * σ).1 + low v a τ := by
  refine (rkAt_le_poles r p τ .snd σ.1.graph).trans (add_le_add (rk_mono fun w m => ?_) (by simp))
  simpa using rel_mat (mem_poles.1 m) (τ⁻¹ * σ).1.graph (Mat.fst.comp .fst) .snd (by simp +contextual [Lin.Sub.Rel, Lin.Map.mem_graph])

theorem pol_le_low : pol (val v) (τ⁻¹ * σ).1 ≤ 2 * low v a σ + (1 - low v a τ) := by
  have h := le_rkAt_add r p τ .snd σ.1.graph
  set T := σ.1.graph.comap .fst ⊓ ((diag Unit τ⁻¹.1).comp (.ofMat .snd)).graph
  have one : rk T = 1 := by
    rw [← rk_map_eq (f := .fst) (X := T), show T.map .fst = σ.1.graph by
      ext; rw [mem_map_fst]; simpa [T, Lin.Sub.Rel, Lin.Map.mem_graph] using fun _ => ⟨_, rfl⟩]
    · simp
    rintro u ⟨-, m⟩ z
    have e := Lin.Map.mem_graph.1 m
    replace z : (fun i => u (.inl i)) = 0 := by simpa using z
    rw [z, map_zero] at e
    ext (i | i); exacts [congrFun z i, congrFun e.symm i]
  have l : (val v T).map .fst ≤ ((val v (τ⁻¹ * σ).1.graph).map .fst).prod ((val v σ.1.graph).map .snd) := fun u m => by
    obtain ⟨w, m⟩ := mem_map_fst.1 m
    refine mem_prod.2 ⟨mem_map_fst.2 ⟨w, ?_⟩, mem_map_snd.2 ⟨fun i => u (.inl i), ?_⟩⟩
    · simpa using rel_mat m (τ⁻¹ * σ).1.graph (Mat.fst.comp .fst) .snd (by simp +contextual [T, Lin.Sub.Rel, Lin.Map.mem_graph])
    · simpa using rel_mat m σ.1.graph (Mat.fst.comp .fst) (Mat.snd.comp .fst) (by simp +contextual [T, Lin.Sub.Rel, Lin.Map.mem_graph])
  have k : val v T ≤ ((val v T).map .fst).prod ((val v T).map .snd) := fun u m => mem_prod.2 ⟨⟨u, m, by simp⟩, ⟨u, m, by simp⟩⟩
  replace l := rk_mono l; replace k := rk_mono k
  simp only [rk_prod, Spec.rk_eq, pol_eq, Nat.card_unique, Nat.cast_one] at l k h ⊢
  linarith [rk_val_le_rkAt v a .snd σ.1.graph]

theorem low_mul (q : 0 ≤ b) (i : Indep τ.1.graph σ.1.graph) :
    low v (a + b) (τ * σ) ∈ Set.Icc (low v a τ + low v b σ - 1) (2 * (low v a τ + low v b σ)) := by
  have h := rkAt_tens (v := v) p q .snd .snd i
  set T := τ.1.graph.tens σ.1.graph
  let π (j : (Unit ⊕ Unit) × (Unit ⊕ Unit)) : Mat _ (Unit ⊕ Unit) := .pull (Sum.elim (fun _ => (.inl (), .inl ())) fun _ => j)
  have first : T.map (π (.inr (), .inl ())) ≤ τ.1.graph := map_le_iff.2 fun u m => by simpa [π, Lin.Map.mem_graph] using (mem_tens.1 m).1 (.inl ())
  have second : T.map (π (.inl (), .inr ())) ≤ σ.1.graph := map_le_iff.2 fun u m => by simpa [π, Lin.Map.mem_graph] using (mem_tens.1 m).2 (.inl ())
  have both : T.map (π (.inr (), .inr ())) ≤ (τ * σ).1.graph := map_le_iff.2 fun u m => by
    simp only [T, mem_tens, Lin.Map.mem_graph] at m
    simpa [π, Lin.Map.mem_graph] using (congrArg τ.1 (m.2 (.inl ()))).trans (m.1 (.inr ()))
  rw [show (Mat.pull _).comp _ = Mat.snd.comp (π (.inr (), .inr ())) by ext; simp [π]] at h
  have small {j} {τ : Aut L} (a) (l : T.map (π j) ≤ τ.1.graph) : rk (((val v T).map (π j)).map .snd) ≤ low v a τ := by
    grw [(val v).map_le, (val v).mono l]; exact rk_val_le_rkAt ..
  have : (val v T).map ((π (.inr (), .inr ())).pair ((Mat.snd.comp (π (.inr (), .inl ()))).pair (Mat.snd.comp (π (.inl (), .inr ()))))) ≤
      ((val v T).map (π (.inr (), .inr ()))).prod ((((val v T).map (π (.inr (), .inl ()))).map .snd).prod (((val v T).map (π (.inl (), .inr ()))).map .snd)) :=
    map_le_iff.2 fun u m => mem_prod.2 ⟨⟨u, m, by simp⟩, mem_prod.2 ⟨⟨_, ⟨u, m, rfl⟩, by simp⟩, _, ⟨u, m, rfl⟩, by simp⟩⟩
  replace := rk_mono this
  rw [rk_map_eq (by simp +contextual [π, funext_iff, Unique.forall_iff]), Spec.rk_eq, rk_prod, rk_prod, show rk T = 1 by
    obtain ⟨_, x, y⟩ := i; simp [T, Tensor.rk_tens x y]] at this
  have k := rkAt_le_comp r (add_nonneg p q) .snd both
  have l := rkAt_comp_le (v := v) (a := a + b) .snd both
  rw [Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one] at k
  constructor <;> linarith [h.1, h.2, small a first, small b second]

theorem le_divide (f : Mat ι κ) (X b) : rkAt v a f X ≤ rkAt v b .snd (divide τ f X) + Nat.card κ * low v a τ := by
  grw [rkAt_le_poles r p τ f X, rk_poles_le, rk_val_le_rkAt v b]; rfl

theorem divide_le (f : Mat ι κ) (X) (q : 0 ≤ b) :
    rkAt v b .snd (divide τ f X) ≤ rkAt v a f X + Nat.card κ * (1 - low v a (τ * σ)) + Nat.card κ * low v b σ := by
  refine (rkAt_le_poles r q σ _ _).trans (add_le_add_left ((rk_poles_le _).trans (le_trans (rk_mono fun w m => ?_) (le_rkAt_add r p (τ * σ) f X))) _)
  obtain ⟨u, m⟩ := mem_map_snd.1 m
  refine mem_map_snd.2 ⟨fun i => u (.inl i), ?_⟩
  simpa [divide] using rel_mat m (divide (τ * σ) f X) (Mat.fst.comp .fst) .snd (by simp +contextual [divide, Lin.Sub.Rel, Lin.Map.mem_graph])

end

variable {τ σ α β : ℕ → Aut L}

variable (v) in
def Divides (τ σ : ℕ → Aut L) : Prop := Tendsto (fun n => pol (val v) ((τ⁻¹ * σ) n).1) atTop (𝓝 0)

variable (v) in
structure Pos (s : ℝ) (τ : ℕ → Aut L) : Prop where
  pos : 0 < s
  lo {a : ℝ} : 0 ≤ a → a < s → Tendsto (fun n => low v a (τ n)) atTop (𝓝 0)
  hi {a : ℝ} : s < a → Tendsto (fun n => low v a (τ n)) atTop (𝓝 1)

theorem Divides.trans (h : Divides v τ σ) (k : Divides v σ α) : Divides v τ α :=
  squeeze_zero (fun _ => pol_nonneg ..) (fun n => by rw [show τ⁻¹ * α = τ⁻¹ * σ * (σ⁻¹ * α) by group]; exact pol_comp ..) (add_zero (0 : ℝ) ▸ Tendsto.add h k)

theorem Divides.congr (h : Divides v τ σ) (e : α⁻¹ * β = τ⁻¹ * σ := by group) : Divides v α β := by rwa [Divides, e]

theorem Pos.divides (r : RegularPlace v) (h : Pos v s τ) (k : Pos v t σ) (l : s < t) : Divides v τ σ :=
  let ⟨a, p, q⟩ := exists_between l; have z := (h.pos.trans p).le
  squeeze_zero (by simp) (fun n => pol_le_low r z (τ n) (σ n)) (by simpa using ((k.lo z q).const_mul 2).add ((h.hi p).const_sub 1))

theorem Pos.copy (h : Pos v s τ) (g : ℕ → Equiv.Perm Site) : Pos v s fun n => copy (g n) (τ n) :=
  ⟨h.pos, fun p q => by simpa only [low, val_copy, ← Hom.map_graph, rkAt_perm] using h.lo p q,
    fun p => by simpa only [low, val_copy, ← Hom.map_graph, rkAt_perm] using h.hi p⟩

theorem Pos.mul (r : RegularPlace v) (h : Pos v s τ) (k : Pos v t σ) (i : ∀ n, Indep (τ n).1.graph (σ n).1.graph) : Pos v (s + t) (τ * σ) := by
  have p := h.pos; have q := k.pos; have z := add_pos p q
  have b {a} (_ : 0 ≤ a) (n) := low_mul (a := a / (s + t) * s) (b := a / (s + t) * t) r (by positivity) _ _ (by positivity) (i n)
  simp only [← mul_add, div_mul_cancel₀ _ z.ne'] at b
  refine ⟨z, fun n l => squeeze_zero (by simp) (fun i => (b n i).2) ?_, fun l => .squeeze ?_ tendsto_const_nhds (fun i => (b (z.trans l).le i).1) fun _ => low_le _⟩
  · rw [← div_lt_one z] at l
    simpa using ((h.lo (by positivity) (mul_lt_of_lt_one_left p l)).add (k.lo (by positivity) (mul_lt_of_lt_one_left q l))).const_mul 2
  · rw [← one_lt_div z] at l
    simpa using ((h.hi (lt_mul_of_one_lt_left p l)).add (k.hi (lt_mul_of_one_lt_left q l))).sub_const 1

theorem exists_pos (c : HasScale F v) (p : 0 < s) : ∃ τ, Pos v s τ ∧ ∀ n, F.HasMap (τ n).1 := by
  choose τ m lo hi using fun n : ℕ => c p.le (lt_add_of_pos_right s (n.one_div_pos_of_nat (α := ℝ))) (n.one_div_pos_of_nat (α := ℝ))
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨τ, ⟨p, fun _ l => squeeze_zero (by simp) (fun n => (monotone_rkAt _ _ _ l.le).trans (lo n)) t, fun l => ?_⟩, m⟩
  exact (sub_zero (1 : ℝ) ▸ t.const_sub 1).squeeze' tendsto_const_nhds (((t.const_add s).eventually_le_const (by simpa)).mono
    fun n l => (hi n).trans (monotone_rkAt _ _ _ l)) (.of_forall fun _ => low_le _)

variable (v) in
def AtLeast (s : ℝ) (τ : ℕ → Aut L) : Prop := ∀ᶠ a in atTop, ∀ ⦃b α β⦄, Pos v a α → Pos v b β → a < s + b → Divides v α (τ * β)

variable (v) in
def IsPure (s : ℝ) (τ : ℕ → Aut L) : Prop := AtLeast v s τ ∧ AtLeast v (-s) τ⁻¹

theorem IsPure.inv (h : IsPure v s τ) : IsPure v (-s) τ⁻¹ := ⟨h.2, by simpa using h.1⟩

variable (r : RegularPlace v) (c : HasScale F v)
include c

theorem AtLeast.mul (h : AtLeast v s τ) (k : AtLeast v t σ) : AtLeast v (s + t) (τ * σ) := by
  obtain ⟨M, k⟩ := eventually_atTop.1 (Eventually.and k (eventually_gt_atTop 0))
  filter_upwards [h, eventually_ge_atTop (M + s)] with a h m b α β x y l
  obtain ⟨d, p, q⟩ := exists_between (show a - s < t + b by linarith)
  obtain ⟨k, z⟩ := k d (by linarith)
  obtain ⟨γ, g, -⟩ := exists_pos c z
  exact (h x g (by linarith)).trans (k g y q).congr

theorem IsPure.mul (h : IsPure v s τ) (k : IsPure v t σ) : IsPure v (s + t) (τ * σ) := ⟨h.1.mul c k.1, by simpa using k.2.mul c h.2⟩

include r

theorem exists_pair (p : 0 < s) (q : 0 < t) (τ) : ∃ α β, Pos v s α ∧ Pos v t β ∧ Pos v (s + t) (α * β) ∧
    (α * β)⁻¹ * (τ * β) = α⁻¹ * τ ∧ β⁻¹ * (τ⁻¹ * (α * β)) = τ⁻¹ * α := by
  obtain ⟨α, a, -⟩ := exists_pos c p; obtain ⟨β, b, -⟩ := exists_pos c q
  have (n : ℕ) : ∃ g, Indep (α n).1.graph (copy g (β n)).1.graph ∧ Indep ((α⁻¹ * τ) n).1.graph (copy g (β n)).1.graph := by
    obtain ⟨S, s, x⟩ := exists_on (α n).1.graph; obtain ⟨T, t, y⟩ := exists_on ((α⁻¹ * τ) n).1.graph
    obtain ⟨g, z⟩ := exists_on_compl (s.union t) (β n).1.graph
    rw [Hom.map_graph] at z
    exact ⟨g, ⟨_, On.mono x Set.subset_union_left, z⟩, _, On.mono y Set.subset_union_right, z⟩
  choose g i j using this
  have e : Commute (α⁻¹ * τ) fun n => copy (g n) (β n) := funext fun n => commute_of_indep (j n)
  exact ⟨α, _, a, b.copy g, a.mul r (b.copy g) i, .trans (by group) e.symm.inv_mul_cancel, .trans (by group) (e.inv_left.symm.inv_mul_cancel.trans (by group))⟩

theorem Pos.isPure (h : Pos v s τ) : IsPure v s τ := by
  refine ⟨.of_forall fun a b α β x y l => ?_, .of_forall fun a b α β x y l => ?_⟩
  · obtain ⟨d, p, q⟩ := exists_between (max_lt h.pos (show a - b < s by linarith))
    rw [max_lt_iff] at p
    obtain ⟨e, p', q'⟩ := exists_between (max_lt y.pos (show a - d < b by linarith))
    rw [max_lt_iff] at p'
    obtain ⟨γ, δ, g, k, m, e, -⟩ := exists_pair r c p.1 p'.1 τ
    exact ((x.divides r m (by linarith)).trans ((g.divides r h q).congr e)).trans (k.divides r y q').congr
  · obtain ⟨d, p, q⟩ := exists_between (show s < b - a by linarith)
    obtain ⟨e, p', q'⟩ := exists_between (show a < b - d by linarith)
    obtain ⟨γ, δ, g, k, m, -, e⟩ := exists_pair r c (h.pos.trans p) (x.pos.trans p') τ
    exact ((x.divides r k p').trans ((h.divides r g p).congr e)).trans (m.divides r y (by linarith)).congr

theorem IsPure.hi (h : IsPure v s τ) (z : 0 ≤ s) (l : s < a) : Tendsto (fun n => low v a (τ n)) atTop (𝓝 1) := by
  obtain ⟨t, k, o⟩ := (Eventually.and h.2 (eventually_gt_atTop 0)).exists
  obtain ⟨d, p, q⟩ := exists_between l
  obtain ⟨γ, δ, g, x, m, -, e⟩ := exists_pair r c (z.trans_lt p) o τ
  exact (sub_zero (1 : ℝ) ▸ (g.hi q).sub ((k x m (by linarith)).congr e.symm)).squeeze tendsto_const_nhds
    (fun n => sub_le_iff_le_add'.2 (low_le_pol r (z.trans l.le) (τ n) (γ n))) fun _ => low_le _

theorem IsPure.pos (h : IsPure v s τ) (z : 0 < s) : Pos v s τ := by
  refine ⟨z, fun {a} n l => ?_, h.hi r c z.le⟩
  obtain ⟨d, p, q⟩ := exists_between l
  obtain ⟨t, k, o⟩ := (Eventually.and h.1 (eventually_gt_atTop d)).exists
  obtain ⟨γ, δ, g, x, m, e, -⟩ := exists_pair r c (n.trans_lt p) (sub_pos.2 o) τ
  rw [add_sub_cancel] at m
  exact squeeze_zero (by simp) (fun i => low_le_pol r n (γ i) (τ i)) (add_zero (0 : ℝ) ▸ Tendsto.add ((k m x (by linarith)).congr e.symm) (g.lo n p))

end SteinbergRankThree.Gauss.Primes.Seq
