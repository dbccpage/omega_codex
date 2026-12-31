import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.Subproducts

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q R : ℕ → Set Site} {h J : ℕ} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω}
  {B : Fin J → LeafSequence 𝓕 𝓛} {X : Graded v.variety h} {c : Fin J} {s : Setting v.variety} {u : Finset (Fin J)}

theorem apply_comm {a b : Ω.Map Unit Unit} (h : Indep a.graph b.graph) (x) : a (b x) = b (a x) := by
  obtain ⟨y, k, e⟩ := Lin.Sub.mem_map.1 ((map_tens h .fst).le
    (show (fun p => Sum.elim x (b x) p.2) ∈ _ from mem_tens.2 ⟨by simp, fun _ => Lin.Map.mem_graph.2 rfl⟩))
  have e i : (fun u => y (.inl u, i)) = fun _ => Sum.elim x (b x) i := funext fun u => by simpa using congrFun e (u, i)
  have f i := Lin.Map.mem_graph.1 ((mem_tens.1 k).1 i)
  simp only [e] at f
  exact (f (.inr ())).trans ((Lin.Map.mem_graph.1 ((mem_tens.1 k).2 (.inr ()))).symm.trans (congrArg b (f (.inl ())).symm))

def Fresh.ops (f : Fresh B X.sites) (n : ℕ) : Ops Ω h 𝓛.h J :=
  ⟨X.op n, fun c => ((B c).leaf n).op, fun _ _ c _ _ => apply_comm (On.indep (X.on_op ..) (Leaf.on_op ..) (f.off n c).symm),
    fun _ _ _ _ x d => apply_comm (On.indep (Leaf.on_op ..) (Leaf.on_op ..) (f.pairwise n d)) x⟩

variable (φ X B u) in
abbrev corner (e : Deg J) : Sheaf v.variety := (X.term e.1).mul (partialTwigProduct φ B u e.2)

variable (φ X B s) in
def pieces (n : ℕ) : Pieces Ω J := ⟨fun e => s.top n (corner φ B X univ e), fun e => s.bot n (corner φ B X univ e)⟩

variable (φ κ X B s) in
structure Serves : Prop where
  off : s.copy.Off X.sites
  apart (n j) : Disjoint ((B j).sites n) (s.copy.sites n)
  suits (u : Finset _) {e : Deg J} : e.1 ≤ h → s.Suits 𝓕 (κ * ∏ j ∈ u, ((B j).copy φ 0).rank) (corner φ B X u e)

variable (φ κ X B Y) in
structure Ready : Prop where
  own (k) : X.spot.Acyclic 𝓕 κ ((partialTwigProduct φ B univ k).sys * Y)
  leaf {a} (c : Fin J) (d b k) : a ≤ h → ((B c).graded φ (X.term a) d b).spot.Acyclic 𝓕 (κ * ((B c).copy φ 0).rank) ((partialTwigProduct φ B (univ.erase c) k).sys * Y)

theorem _root_.SteinbergRankThree.Hodge.Setting.Suits.eventually_excess_top_bot_le {X : Sheaf v.variety} {c} (r : s.Suits 𝓕 κ X)
    (l : 𝓕.dimOf (κ * s.copy.rank) (X.mul s.copy).source (X.mul s.copy).kernel < c) : ∀ᶠ n in 𝓕.𝒰, exc (s.top n X) (s.bot n X) ≤ c * s.unit κ n := by
  filter_upwards [r.relations.corank _ (sub_pos.2 l)] with n e
  grw [Setting.top, Setting.bot, excess_mono₃ (Sheaf.le _ n) le_sup_right, Setting.unit]
  simp only [Pi.mul_apply] at e ⊢; linarith

theorem Serves.apart_partialTwigProduct (r : Serves φ κ B X s) (u k n) : Disjoint ((partialTwigProduct φ B u k).sites n) (s.copy.sites n) := by simp [partialTwigProduct_sites, r.apart]

theorem exists_width (B : Fin J → LeafSequence 𝓕 𝓛) (t : IsThin S φ) : ∃ A ≥ 0, ∀ k : Fin J → ℕ, ∀ᶠ n in 𝓕.𝒰,
    v.variety.Width ((∏ j, ((B j).copy φ (k j)).sys) n) (A * (1 + ∑ j, (k j : ℝ)) * 𝓕.unit n) := by
  refine ⟨∑ j, (|(B j).start| + |(B j).step| + 1), by positivity, fun k => ?_⟩
  filter_upwards [eventually_all.2 fun j => ((B j).hasWidth (k j)).width (c := (|(B j).start| + |(B j).step| + 1) * (1 + ∑ j, (k j : ℝ))) t <| by
    have : 0 ≤ (|(B j).start| + 1) * ∑ j, (k j : ℝ) + |(B j).step| := by positivity
    have : k j * (B j).step ≤ (∑ j, (k j : ℝ)) * |(B j).step| := by
      grw [← single_le_sum (f := fun j => (k j : ℝ)) (by simp) (mem_univ j), ← le_abs_self]
    linarith [le_abs_self (B j).start]] with n w
  rw [Finset.prod_apply, sum_mul, sum_mul]
  generalize 1 + ∑ j, (k j : ℝ) = K at *
  induction (univ : Finset (Fin J)) using cons_induction with
  | empty => exact v.variety.width_one
  | cons j _ _ i => rw [prod_cons, sum_cons]; exact v.variety.width_mul (w j) i

namespace Fresh

variable (f : Fresh B X.sites)
include f

theorem off_term (a c n) : Disjoint ((B c).sites n) ((X.term a).sites n) := X.sites_eq a ▸ f.off n c

theorem off_corner (u e c n) : Disjoint ((B c).sites n) ((corner φ B X (.erase u c) e).sites n) := by simpa [X.sites_eq] using f.off_erase u e.2 c n

theorem ready (x : Stays 𝓕 𝓛 φ κ X Y) (y : ∀ a ≤ h, HasExactLeafNets 𝓕 𝓛 φ κ (X.term a) Y) : Ready φ κ Y B X :=
  ⟨x.acyclic f fun n j _ => f.off n j,
    fun _ d b k l => (y _ l _ d b).acyclic f (fun n j m => (f.off_term _ j n).union_right (f.pairwise n (ne_of_mem_erase m))) k⟩

theorem op_mem_corner_homs {a} (l : a < h) (u k i n) : X.op n a i ∈ (corner φ B X u (a, k)).homs (corner φ B X u (a + 1, k)) n :=
  Sheaf.mem_homs_mul ((X.maps i l).mem n) (X.on_op ..) (by simpa [partialTwigProduct_sites] using fun j _ => (f.off n j).symm)

theorem leaf_mem (m : c ∈ u) (e : Deg J) (i n) : ((B c).leaf n).op (e.2 c) i ∈ (corner φ B X u e).homs (corner φ B X u (e.up c)) n := by
  rw [corner, mul_partialTwigProduct_erase _ m, corner, mul_partialTwigProduct _ m]
  exact (((B c).graded φ _ (f.off_corner u e c) (e.2 c)).maps (a := 0) i i.pos).mem n

theorem acts (r : Serves φ κ B X s) (n D) : (f.ops n).Acts (pieces φ B X s n) D where
  own i l _ := s.image_le (f.op_mem_corner_homs l _ _ i n) (X.on_op ..) (r.off.disjoint n)
  leaf {a k c} i _ _ _ := s.image_le (f.leaf_mem (mem_univ c) (a, k) i n) (Leaf.on_op ..) (r.apart n c)
  netAction_comm i j m := (X.acts n).comm i j m.1.1
  leaf_comm {_ k _} c i j m := ((B c).leaf n).acts.comm i j (((leafProduct_source (B := B) k n).trans_le (inf_le (mem_univ c))) m.1.2)

variable (t : IsThin S φ)
include t

theorem exists_serves (x : X.Tempered 𝓕 κ) (y : 𝓕.Mild Y) : ∃ s, Serves φ κ B X s ∧ 𝓕.Equivalent s.copy.sys Y := by
  obtain ⟨s, o, e, r⟩ := y.exists_setting (fun e : Set.Iic h × Finset (Fin J) × (Fin J → ℕ) => f.tempered t (x _ e.1.2) (X.sites_eq _) e.2.1 e.2.2)
    fun n => (X.countable n).union (Set.countable_iUnion fun j => ((B j).leaf n).countable)
  exact ⟨s, ⟨o.mono fun _ => Set.subset_union_left, fun n j => (o.disjoint n).mono_left fun _ m => .inr (Set.mem_iUnion_of_mem j m),
    fun u e l => r (⟨_, l⟩, u, e.2)⟩, e⟩

variable (r : Serves φ κ B X s)
include r

theorem graded_pieces_condition_iff (k) : X.spot.Acyclic 𝓕 κ ((partialTwigProduct φ B univ k).sys * s.copy.sys) ↔ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Exact (X.op n)
    (fun a => (pieces φ B X s n).top (a, k)) (fun a => (pieces φ B X s n).bot (a, k)) (ε * s.unit (κ * ∏ j, ((B j).copy φ 0).rank) n) := by
  rw [← X.acyclic_mul (f.off_partialTwigProduct t univ k), f.rank_partialTwigProduct t]
  exact s.exact_iff (r.off.union (r.apart_partialTwigProduct _ _)) fun a l => r.suits univ (e := (a, k)) l

theorem size (x : X.Tempered 𝓕 κ) (y : 𝓕.Mild s.copy.sys) {a} (l : a ≤ h) : ∃ C : ℝ, ∀ k, ∀ᶠ n in 𝓕.𝒰,
    exc ((pieces φ B X s n).top (a, k)) ((pieces φ B X s n).bot (a, k)) ≤ C * (1 + ∑ c, (k c : ℝ)) ^ 2 * s.unit (κ * ∏ j, ((B j).copy φ 0).rank) n := by
  obtain ⟨c, b⟩ := ((x a l).mul (X.sites_eq a ▸ r.off) y).le
  obtain ⟨A, z, w⟩ := exists_width B t
  refine ⟨|c| * (1 + A) ^ 2 + 1, fun k => ?_⟩
  have q := r.suits univ (e := (a, k)) l
  have o : (partialTwigProduct φ B univ k).Off ((X.term a).mul s.copy).sites :=
    Copy.Off.union (X.sites_eq a ▸ f.off_partialTwigProduct t univ k) fun n => (r.apart_partialTwigProduct _ _ n).symm
  have d := (Family.dimOf_mul (𝓕 := 𝓕) (κ := κ * s.copy.rank) (Y := 1) o (Copy.on_source _) (Copy.on_kernel _)).trans_le <|
    ciSup_le fun Λ => b _ _ (by rw [mul_one, partialTwigProduct, ← leafSequenceProduct, f.sys_leafProduct]; exact w k) _ Λ.cast_nonneg
  simp only [pow_unit, ← Copy.mul_source, ← Copy.mul_kernel, ← Sheaf.mul_toCopy] at d
  rw [Sheaf.mul_right_comm, mul_right_comm κ, f.rank_partialTwigProduct t] at d
  have one : 1 ≤ 1 + ∑ c, (k c : ℝ) := le_add_of_nonneg_right (by positivity)
  generalize 1 + ∑ c, (k c : ℝ) = K at d one ⊢
  have : c * (1 + A * K) ^ 2 + 1 ^ 2 ≤ |c| * (K + A * K) ^ 2 + K ^ 2 := by gcongr; exact le_abs_self c
  dsimp only [pieces]
  exact q.eventually_excess_top_bot_le (d.trans_lt (by linarith))

theorem standard (e : 𝓕.𝒰 = hyperfilter ℕ) (x : X.Tempered 𝓕 κ) (y : 𝓕.Mild Y) (q : 𝓕.Equivalent s.copy.sys Y) (z : Ready φ κ Y B X) :
    Standard f.ops (pieces φ B X s) (s.unit (κ * ∏ j, ((B j).copy φ 0).rank)) where
  pos := .of_forall (r.suits univ (e := 0) h.zero_le).unit_pos
  acts D := .of_forall (f.acts r · D)
  size l := e ▸ f.size t r x (q.symm.mild y) l
  own k := by rw [Almost, ← e]; exact (f.graded_pieces_condition_iff t r k).1 ((x.acyclic_congr (q.mul_left (f.mild_partialTwigProduct t _ k))).2 (z.own k))
  leaf {a} k c l := by
    have i := (((B c).tempered t (x a l) (f.off_term a c) (k c)).acyclic_congr (q.mul_left (f.mild_partialTwigProduct t _ k))).2 (z.leaf c _ _ k l)
    rw [← (B c).acyclic_mul (X.sites_eq a ▸ f.off_partialTwigProduct t _ k) (f.off_corner univ (a, k) c), f.rank_partialTwigProduct t, mul_assoc,
      mul_prod_erase _ (fun j => ((B j).copy φ 0).rank) (mem_univ c)] at i
    have m (d) : ((B c).graded φ _ (f.off_corner univ (a, k) c) (k c)).term d = corner φ B X univ (a, k + Pi.single c d) :=
      (mul_partialTwigProduct (X.term a) (mem_univ c) k d).symm
    rw [s.exact_iff ((Copy.Off.union (X.sites_eq a ▸ r.off) (r.apart_partialTwigProduct _ _)).union (r.apart · c)) fun d _ => m d ▸ r.suits _ l] at i
    simp only [m, e] at i; dsimp only [pieces]; exact i

end Fresh

end

end SteinbergRankThree.Picard.Modules
