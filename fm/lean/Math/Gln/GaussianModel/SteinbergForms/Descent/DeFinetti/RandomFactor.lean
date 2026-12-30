import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.CommutingDiagrams

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Twigs Equiv Finset
open GaussianFoundations.Nullstellensatz (FlatExt FlatTheory)
open Function (update update_apply update_self update_injective update_eq_iff comp comp_def Injective not_injective_iff)
open GaussianFoundations.Laurent (Op)

variable {K N Ω : Lin} {J ι γ α β R : Type} [Ring R] [Fintype ι] [Finite β] {q m k : ℕ} {δ ε : ℝ} {S V Z : Set Site}

theorem prod_sum_expand {Q a : Fin k → ι → R} (c : Pairwise fun s t => ∀ i l, Commute (a s i) (Q t l)) :
    (List.ofFn fun t => ∑ i, Q t i * a t i).prod = ∑ π : Fin k → ι, (List.ofFn fun t => Q t (π t)).prod * (List.ofFn fun t => a t (π t)).prod := by
  induction k with | zero => simp | succ k ih
  simp only [List.ofFn_succ, List.prod_cons, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rw [ih fun _ _ n => c (by simpa), sum_mul_sum]; congr! 2 with i _ π
  exact (Commute.list_prod_right _ _ (List.forall_mem_ofFn_iff.2 fun t => c (Fin.succ_ne_zero t).symm ..)).mul_mul_mul_comm ..

theorem sum_collisions_le [Fintype γ] [DecidableEq γ] [DecidableEq ι] {p : γ → ι → ℝ} (z : ∀ y i, 0 ≤ p y i) (o : ∀ y, ∑ i, p y i ≤ 1) (d : 0 ≤ δ) (l : ∀ y i, p y i ≤ δ) :
    ∑ π with ¬Injective π, ∏ y, p y (π y) ≤ Fintype.card γ ^ 2 * δ := by
  have key (a b : γ) : ∑ π : γ → ι, (if π a = π b ∧ a ≠ b then ∏ y, p y (π y) else 0) ≤ δ := by
    by_cases n : a = b; simpa [n]
    calc _ = ∑ i, ∏ y, ∑ l, if y = a ∨ y = b → l = i then p y l else 0 := by
          simp only [Fintype.prod_sum, Fintype.prod_ite_zero]; rw [sum_comm]; simp only [forall_eq_or_imp, forall_eq]; simp [n, ite_and, eq_comm]
      _ ≤ ∑ i, ∏ y, (if y = a then δ else 1) * if y = b then p b i else 1 := by
          gcongr with i _ y; exact fun _ _ => sum_nonneg fun _ _ => ite_nonneg (z ..) le_rfl
          by_cases e : y = a; simp [e, n, l]; by_cases f : y = b <;> simp [e, f, o, Ne.symm n]
      _ ≤ δ := by simpa only [prod_mul_distrib, Fintype.prod_ite_eq', ← mul_sum] using mul_le_of_le_one_right d (o b)
  refine le_trans ?_ ((sum_le_sum fun (x : γ × γ) (_ : x ∈ univ) => key x.1 x.2).trans (by simp [sq]))
  rw [sum_comm, sum_filter]; gcongr with π
  have nn (x : γ × γ) (_ : x ∈ univ) : 0 ≤ if π x.1 = π x.2 ∧ x.1 ≠ x.2 then ∏ y, p y (π y) else 0 := ite_nonneg (prod_nonneg fun _ _ => z ..) le_rfl
  split; swap; exact sum_nonneg nn
  obtain ⟨a, b, h⟩ := not_injective_iff.1 ‹_›
  exact (ite_eq_left h).ge.trans (single_le_sum nn (mem_univ (a, b)))

variable [Sited N]

omit [Sited N] in
theorem op_prod {P : Class N} {a : Fin k → Op N} (h : ∀ i, P (a i).graph) : P (List.ofFn a).prod.graph := (ops P).list_prod_mem (List.forall_mem_ofFn_iff.2 h)

theorem Depth.near {s t : Set (Op N)} {X : N.Sub β} (h : Depth s m X) (z : 0 ≤ δ) (g : ∀ a ∈ s, ∃ b ∈ t, ‖a - b‖ ≤ δ) : ∃ Y, Depth t m Y ∧ dist X Y ≤ 2 * δ * m := by
  induction h with
  | graph m => obtain ⟨b, m, l⟩ := g _ m; exact ⟨_, .graph m, by simpa [Op.dist_graph]⟩
  | top => exact ⟨_, .top, by rw [dist_self]; positivity⟩
  | inf _ _ x y => obtain ⟨_, x, a⟩ := x; obtain ⟨_, y, b⟩ := y; exact ⟨_, x.inf y, by grw [dist_inf_inf, a, b, ← mul_add]; gcongr; simp⟩
  | map f _ x => obtain ⟨_, x, a⟩ := x; exact ⟨_, x.map f, (dist_map_le ..).trans a⟩
  | comap f _ x => obtain ⟨_, x, a⟩ := x; exact ⟨_, x.comap f, by grw [dist_comap_le, a]; gcongr; omega⟩

section
variable [Tensor Ω] {j : SitedFieldEmbedding Ω N} {c : Op Ω} {a : Op N}

theorem Swapped.closure {s} (h : Swapped j s) : Swapped j (Subring.closure s) := fun g H t c f l fin => by
  have ex a (m : a ∈ t) : ∃ u ⊆ s, u.Finite ∧ ∀ θ : Op N, (∀ b ∈ u, SemiconjBy θ b (g • b)) → SemiconjBy θ a (g • a) := by
    refine Subring.closure_induction (fun a m => ⟨{a}, by simpa⟩) ⟨∅, by simp⟩ ⟨∅, by simp⟩ ?_ (by simp) ?_ (l m) <;> rintro _ _ - - ⟨u, a, b, x⟩ ⟨v, c, d, y⟩ <;>
      refine ⟨_, Set.union_subset a c, b.union d, fun θ h => ?_⟩
    exacts [smul_add g _ _ (A := Op N) ▸ (x θ (h · <| .inl ·)).add_right (y θ (h · <| .inr ·)), smul_mul' g _ _ (N := Op N) ▸ (x θ (h · <| .inl ·)).mul_right (y θ (h · <| .inr ·))]
  choose! u a b x using ex
  obtain ⟨θ, p, o, k⟩ := h g c f (Set.iUnion₂_subset a) (fin.biUnion b)
  exact ⟨θ, p, o, fun a m => x a m _ fun b n => k b (Set.mem_biUnion m n)⟩

theorem on_gens {A s} (h : ∀ a ∈ s, On A a.graph) : a ∈ gens j A s V → On V a.graph := by
  rintro (⟨c, o, rfl⟩ | ⟨g, l, a, m, rfl⟩); exacts [by simpa, On.mono (on_smul (h a m) g) l]

variable (flat : FlatExt j)
include flat

theorem kept_of_flat {X : N.Sub β} (o : On Sᶜ c.graph) (x : On S X) : kept (c.map j.toHom) X := by
  have f := FlatTheory.free c.graph flat (Indep.symm ⟨S, x, j.on o⟩)
  rw [← Op.graph_map, Op.rk_graph, one_mul] at f
  have e : ((c.map j.toHom).graph.tens X).map (.pull (.inl (), ·)) = X := eq_of_le_of_rk_le (Lin.Sub.map_le_iff.2 fun v h => by simpa using (Lin.Sub.mem_tens.1 h).2 _)
    (f.ge.trans (rk_map_eq fun v h z => by simp [-Op.graph_map, mem_graph, funext_iff, Unique.forall_iff] at h z ⊢; simp [← h.1, z]).ge)
  intro v m; obtain ⟨v, h, rfl⟩ := e.ge m
  obtain ⟨g, h⟩ := Lin.Sub.mem_tens.1 h
  simpa only [Mat.pull_app, mem_graph.1 (g _)] using h _

theorem commute_of_flat (o : On Sᶜ c.graph) (x : On S a.graph) : Commute (c.map j.toHom) a :=
  Op.ext fun v => (mem_graph.1 (kept_of_flat flat o x (Sum.elim (fun _ => v) fun _ => a v) (mem_graph.2 rfl))).symm

theorem rk_inf_of_flat {X : N.Sub β} (o : On Sᶜ c.graph) (x : On S X) : rk (X ⊓ (c.map j.toHom).range.pow β) = ‖c‖ * rk X := by
  have f := FlatTheory.free c.range flat (Indep.symm ⟨S, x, j.on (range_mem o)⟩)
  rw [Emb.rk_eq, ← rk_reindex (.punitProd β)] at f
  refine .trans (congrArg _ ?_) f; ext; simp [and_comm]

theorem norm_mul_of_flat (o : On Sᶜ c.graph) (x : On S a.graph) : ‖c.map j.toHom * a‖ ≤ ‖c‖ * ‖a‖ :=
  (rk_inf_of_flat flat o (range_mem x)).le.trans' (rk_mono (le_inf ((commute_of_flat flat o x).eq ▸ Op.range_mul_le)
    (Op.range_mul_le.trans fun v m => (Lin.Sub.mem_pow (x := v)).2 fun _ => m)))

theorem exc_turn_sum_graph {Q : ι → Op Ω} {a : ι → Op N} {X Y : N.Sub β} (h : OrthogonalIdempotents Q) (o : ∀ i, On Sᶜ (Q i).graph) (k : ∀ i, On S (a i).graph) (x : On S X)
    (y : On S Y) : exc (turn (∑ i, (Q i).map j.toHom * a i).graph X) Y = ∑ i, ‖Q i‖ * exc (turn (a i).graph X) Y := by
  classical
  have H := h.map (Op.mapHom j.toHom)
  suffices ∀ s : Finset ι, exc X ((diag β (∑ i ∈ s, (Q i).map j.toHom * a i)).preimage Y) = ∑ i ∈ s, ‖Q i‖ * exc X ((diag β (a i)).preimage Y) by
    simpa only [turn_eq_image, excess_image₅] using this univ
  intro s
  induction s using Finset.induction with | empty => simp [SetLike.le_def] | insert i s n ih
  rw [sum_insert n, sum_insert n, ← ih]
  have idem := H.idem i
  have ca l := commute_of_flat flat (o i) (k l)
  have eb : (Q i).map j.toHom * ∑ i ∈ s, (Q i).map j.toHom * a i = 0 := by
    rw [mul_sum]; exact sum_eq_zero fun l m => (mul_assoc ..).symm.trans (mul_eq_zero_of_left (H.ortho (by grind)) _)
  have be : (∑ i ∈ s, (Q i).map j.toHom * a i) * (Q i).map j.toHom = 0 := by
    rw [sum_mul]; exact sum_eq_zero fun l m => ((ca l).symm.right_comm _).trans (mul_eq_zero_of_left (H.ortho (by grind)) _)
  have kx := kept_of_flat flat (o i) x; have ky := kept_of_flat flat (o i) y
  have r := rk_inf_of_flat flat (o i) x
  have r' := rk_inf_of_flat flat (o i) ((On S).inf x ((hasMap_diag (k i)).preimage y))
  simp only [comp, Op.mapHom_apply] at idem
  generalize (Q i).map j.toHom = e, ∑ i ∈ s, (Q i).map j.toHom * a i = b at idem ca eb be kx ky r r'
  replace ca v : a i (e v) = e (a i v) := DFunLike.congr_fun (ca i).eq.symm v
  replace eb v : e (b v) = 0 := DFunLike.congr_fun eb v
  replace be v : b (e v) = 0 := DFunLike.congr_fun be v
  let B := X ⊓ (diag β b).preimage Y
  have split : X ⊓ (diag β (e * a i + b)).preimage Y = B ⊓ (diag β e).preimage ((diag β (a i)).preimage Y) := by
    ext v; simp only [B, Lin.Sub.mem_inf, Lin.Map.mem_preimage, diag_apply, ca, and_assoc]
    refine and_congr_right' ⟨fun m => ?_, fun m => add_mem m.2 m.1⟩
    have : (fun k => e (a i (v k))) ∈ Y := by simpa [eb, Op.idem_apply idem] using ky _ m
    exact ⟨by simpa [Pi.sub_def] using sub_mem m this, this⟩
  have im : (diag β e).image B = X ⊓ e.range.pow β := le_antisymm (Lin.Map.image_le_iff.2 fun v m => by simpa using kx v m.1) fun v m =>
    have f k := (Op.mem_range_idem idem).1 (Lin.Sub.mem_pow.1 m.2 k)
    Lin.Map.mem_image.2 ⟨v, ⟨m.1, by simp [fun k => f k ▸ be (v k)]⟩, funext f⟩
  have := excess_image₅ (diag β e) B ((diag β (a i)).preimage Y)
  rw [im, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, r, r', ← split] at this
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith

end

variable [Tensor K] [Complete K] [IsRich K] [Preorder J] [Fintype J] [DecidableEq J] {L : Layout K J}

structure Stage (L : Layout K J) (Z : Set Site) (α : Type) (m : ℕ) (ε : ℝ) where
  N : Lin
  [sited : Sited N]
  j : SitedFieldEmbedding (Star K) N
  flat : FlatExt j
  f : α → Rep N J
  E : α → Op (Star K)
  sum (a) : ∑ v, (f a).f v v = (E a).map j.toHom
  on_E (a) : On Z (E a).graph
  liesOn (a) : (f a).LiesOn (Z ∪ L.U · ∩ L.shared)
  comm {g h : Perm Site} : Disjoint (g '' (Z ∪ L.shared)) (h '' (Z ∪ L.shared)) → ∀ x ∈ entries f .univ, ∀ y ∈ entries f .univ, ‖g • x * h • y - h • y * g • x‖ ≤ ε
  swaps {V : Set Site} : V.Countable → Swapped j (gens j (Z ∪ L.shared) (entries f .univ) V)
  good (a) {V : Set Site} {β : Type} [Finite β] {X Y : N.Sub β} {x y} : V.Countable → Disjoint (Z ∪ L.shared) V →
    Depth (gens j (Z ∪ L.shared) (entries f .univ) V) x X → Depth (gens j (Z ∪ L.shared) (entries f .univ) V) y Y → x + y + Nat.card β ≤ m →
      ∑ t, L.c t * exc (turn (value (f a).f ((L.C t).map fun c => (star c).map j.toHom)).graph X) Y ≤ ε

attribute [instance] Stage.sited

omit [Complete K] [IsRich K] in
theorem Pair.on_eval (φ : Pair L Z) (j : SitedFieldEmbedding K N) {f f' : J → J → Op N} {T} (l : T ⊆ Z ∪ (L.rest ∪ L.shared)) (o : ∀ v' v, On T (f v' v).graph)
    (o' : ∀ v' v, On T (f' v' v).graph) : On (φ.S \ ⋃ b, φ.g b '' (Z \ T)) (φ.eval j f f').graph := by
  have s b : φ.g b '' T ⊆ φ.S \ ⋃ b, φ.g b '' (Z \ T) := Set.subset_sdiff.2 ⟨(Set.image_mono l).trans (φ.subset b), Set.disjoint_iUnion_right.2 fun c => by
    obtain rfl | n := eq_or_ne b c
    exacts [(Set.disjoint_image_iff (Equiv.injective _)).2 Set.disjoint_sdiff_right, (φ.apart n).mono (Set.image_mono l) (Set.image_mono fun _ m => .inl m.1)]⟩
  refine value_mem (fun _ _ => op_mul (On.mono (on_smul (o ..) _) (s _)) (On.mono (on_smul (o' ..) _) (s _))) fun w' w => ?_
  rw [Matrix.map_apply, Op.graph_map]
  exact j.on (On.mono (φ.on_C w' w) (Set.sdiff_subset_sdiff_right (Set.iUnion_subset (Bool.forall_bool.2
    ⟨fun _ ⟨x, m, e⟩ => .inl ⟨x, .inl m.1, e⟩, fun _ ⟨x, m, e⟩ => .inr ⟨x, .inl m.1, e⟩⟩))))

theorem MatrixModel.exists_stage (M : MatrixModel q m ε L) (z : Z.Infinite) (d : Disjoint L.shared Z) {p : α → Fin q → ℝ} (p0 : ∀ a i, 0 ≤ p a i) (p1 : ∀ a, ∑ i, p a i ≤ 1)
    (e0 : 0 ≤ ε) (d0 : 0 ≤ δ) (small : ∀ a i, p a i ≤ δ) (fine : δ * (1 + 2 * m * ∑ t, |L.c t|) ≤ ε) :
    ∃ T : Stage L Z α m (2 * ε), (∀ a, ‖T.E a‖ = ∑ i, p a i) ∧ ∀ (φ : Pair L Z) (k) (a : Bool → α) (r : Fin q → Fin q → ℝ), (∀ i l, 0 ≤ r i l) →
      (∀ π : Fin k × Bool ↪ Fin q, ‖(List.ofFn fun t : Fin k => φ.G t • φ.eval (M.j.comp (udiag _ K)) (M.f (π (t, false))).f (M.f (π (t, true))).f).prod‖ ≤
        ∏ t, r (π (t, false)) (π (t, true)) + ε) →
      ‖(List.ofFn fun t : Fin k => φ.G t • φ.eval (T.j.comp (udiag _ K)) (T.f (a false)).f (T.f (a true)).f).prod‖ ≤
        (∑ i, ∑ l, p (a false) i * p (a true) l * r i l) ^ k + ε + (k * 2) ^ 2 * ε := by
  classical
  choose Q idem hQ using fun a => exists_idempotents (Ω := Star K) z (p0 a) (p1 a)
  have le : δ ≤ ε := le_trans (le_mul_of_one_le_right d0 (le_add_of_nonneg_right (by positivity))) fine
  let j := Op.mapHom M.j.toHom
  have onf i v' v : On L.shared ((M.f i).f v' v).graph := On.mono (M.liesOn i v' v) Set.inter_subset_right
  have off a i : On L.sharedᶜ (Q a i).graph := On.compl (hQ a i).1 d
  have cm {S T} {c : Op (Star K)} {x : Op M.N} (o : On S c.graph) (k : On T x.graph) (d : Disjoint T S) : Commute x (j c) := (commute_of_flat M.flat (On.compl o d) k).symm
  have sm (g : Perm Site) c : g • j c = j (g • c) := (op_map_smul ..).symm
  have mul a w v v' u : (∑ i, j (Q a i) * (M.f i).f w v) * ∑ i, j (Q a i) * (M.f i).f v' u = ∑ i, j (Q a i) * ((M.f i).f w v * (M.f i).f v' u) := by
    simp [sum_mul_sum, (cm (hQ a _).1 (onf ..) d).mul_mul_mul_comm, ← map_mul, (idem a).mul_eq, apply_ite j]
  let f a : Rep M.N J := ⟨fun v' v => ∑ i, j (Q a i) * (M.f i).f v' v, fun n => by simp [Rep.zero _ n], fun x y => by simp only [mul, Rep.mul _ x y],
    fun _ _ n => by simp [mul, Rep.orth _ _ _ n]⟩
  have lies a : (f a).LiesOn (Z ∪ L.U · ∩ L.shared) := fun v' v => op_sum fun i => op_mul (On.inl (by simpa [j] using (hQ a i).1)) (On.inr (M.liesOn i v' v))
  have term {g : Perm Site} {V s i} (l : g '' (Z ∪ L.shared) ⊆ V) (m : i ∈ s) (a v' v) :
      g • (j (Q a i) * (M.f i).f v' v) ∈ Subring.closure (gens M.j L.shared (entries M.f s) V) := by
    rw [Set.image_union, Set.union_subset_iff] at l; rw [smul_mul', sm]
    exact mul_mem (Subring.subset_closure (.inl ⟨_, On.mono (on_smul (hQ a i).1 g) l.1, rfl⟩)) (Subring.subset_closure (.inr ⟨g, l.2, _, ⟨i, m, v', v, rfl⟩, rfl⟩))
  refine ⟨⟨M.N, M.j, M.flat, f, fun a => ∑ i, Q a i, fun a => by dsimp only [f]; rw [sum_comm]; simp only [← mul_sum, M.sum, mul_one, ← map_sum]; rfl,
    fun a => op_sum fun i => (hQ a i).1, lies, ?_, fun v g H s c fix l => (M.swaps v).closure g c fix (l.trans ?_), fun a V β _ X Y x y v k dx dy l => ?_⟩,
    fun a => by simp [norm_sum_idem (idem a), hQ], fun φ k a r r0 h => ?_⟩
  · rintro g h k _ ⟨a, -, v', v, rfl⟩ _ ⟨b, -, u', u, rfl⟩
    simp only [Set.image_union, Set.disjoint_union_left, Set.disjoint_union_right] at k
    have t i l := Op.tensor (Op.apart_iff.2 (On.indep (on_smul (hQ a i).1 g) (on_smul (hQ b l).1 h) k.1.1))
    calc _ = ‖∑ i, ∑ l, j (g • Q a i * h • Q b l) * (g • (M.f i).f v' v * h • (M.f l).f u' u - h • (M.f l).f u' u * g • (M.f i).f v' v)‖ := by
          simp only [f, smul_sum, smul_mul', sm, sum_mul_sum, mul_sub, sum_sub_distrib, (cm (on_smul (hQ b _).1 h) (on_smul (onf ..) g) k.1.2).mul_mul_mul_comm,
            (cm (on_smul (hQ a _).1 g) (on_smul (onf ..) h) k.2.1.symm).mul_mul_mul_comm, ← map_mul, (t ..).1]
          congr 2; exact sum_comm
      _ ≤ ∑ i, δ * p b i := (op_norm_sum_le ..).trans (sum_le_sum fun i _ => by
          rw [Fintype.sum_eq_single i fun l n => by rw [(M.comm n.symm k.2.2 ..).eq, sub_self, mul_zero]]
          refine (Op.rank_le_left ..).trans ((op_norm_map ..).trans_le ?_)
          simpa [(t i i).2, hQ] using mul_le_mul_of_nonneg_right (small a i) (p0 b i))
      _ ≤ _ := by grw [← mul_sum, p1]; linarith
  · rintro _ (m | ⟨g, l, _, ⟨a, -, v', v, rfl⟩, rfl⟩)
    exacts [Subring.subset_closure (.inl m), (smul_sum (r := g)).symm.subst (sum_mem fun i _ => term l (Set.mem_univ i) a v' v)]
  · rw [Set.disjoint_union_left] at k
    have on {x} {X : M.N.Sub β} (h : Depth (gens M.j (Z ∪ L.shared) (entries f .univ) V) x X) : On Zᶜ X :=
      On.compl (h.mem fun _ => on_gens fun _ ⟨a, _, v', v, e⟩ => e ▸ On.mono (lies a v' v) (Set.union_subset_union_right _ Set.inter_subset_right)) k.1
    have e t : exc (turn (value (f a).f ((L.C t).map fun c => j (star c))).graph X) Y =
        ∑ i, p a i * exc (turn (value (M.f i).f ((L.C t).map fun c => j (star c))).graph X) Y := by
      simp only [← (hQ a _).2]
      rw [← exc_turn_sum_graph M.flat (idem a) (fun i => by simpa using (hQ a i).1) (fun i => On.compl (value_mem (onf i) fun v' v => by
        simpa [j] using L.on_shared t v' v) d.symm) (on dx) (on dy)]
      congr 3; simp only [value, f, sum_mul, mul_sum, mul_assoc]; exact sum_comm_cycle
    refine (sum_congr rfl fun t _ => congrArg _ (e t)).trans_le ?_
    simp only [mul_sum, mul_left_comm (L.c _)]; rw [sum_comm]
    refine (sum_le_sum (g := fun i => p a i * (2 * ε)) fun i _ => ?_).trans (by grw [← sum_mul, p1, one_mul])
    rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (p0 a i)
    have near : ∀ a ∈ gens M.j (Z ∪ L.shared) (entries f .univ) V, ∃ b ∈ Subring.closure (gens M.j L.shared (entries M.f {i}ᶜ) V), ‖a - b‖ ≤ δ := by
      rintro _ (m | ⟨g, l, _, ⟨a, -, v', v, rfl⟩, rfl⟩); exact ⟨_, Subring.subset_closure (.inl m), by simpa⟩
      refine ⟨_, sum_mem (t := univ.erase i) fun i m => term l (ne_of_mem_erase m) a v' v, ?_⟩
      rw [smul_sum, sum_erase_eq_sub (mem_univ _), sub_sub_cancel, op_norm_smul]
      exact (Op.rank_le_left ..).trans (by simp [j, hQ, small])
    obtain ⟨X', x', a⟩ := dx.near d0 near; obtain ⟨Y', y', b⟩ := dy.near d0 near
    have lip t (u : Op M.N) : L.c t * exc (turn u.graph X) Y ≤ L.c t * exc (turn u.graph X') Y' + |L.c t| * (2 * δ * m) := by
      rw [← sub_le_iff_le_add', ← mul_sub]; grw [le_abs_self (_ * _), abs_mul]; gcongr
      have := (diag β u).dist_image_le X X'
      have : (x + y : ℝ) ≤ m := mod_cast by omega
      simp only [← turn_eq_image] at *; generalize turn u.graph X = A, turn u.graph X' = B at *
      rw [abs_sub_le_iff]; constructor <;> nlinarith [excess_triangle₄ A B Y, excess_triangle₄ B Y' Y, excess_triangle₄ B A Y', excess_triangle₄ A Y Y', excess_le_dist₂ A B,
        excess_le_dist₂ B A, excess_le_dist₂ Y Y', excess_le_dist₂ Y' Y, dist_comm A B, dist_comm Y Y']
    grw [sum_le_sum fun t _ => lip t _, sum_add_distrib, ← sum_mul]; linarith! [M.good i v k.2 x' y' l]
  let R (x : Bool → Fin q) := φ.g false • Q (a false) (x false) * φ.g true • Q (a true) (x true)
  let E (x : Bool → Fin q) := φ.eval (M.j.comp (udiag _ K)) (M.f (x false)).f (M.f (x true)).f
  have ap := φ.apart Bool.false_ne_true
  simp only [Set.image_union, Set.disjoint_union_left, Set.disjoint_union_right] at ap
  have expand : φ.eval (M.j.comp (udiag _ K)) (f (a false)).f (f (a true)).f = ∑ x, j (R x) * E x := by
    simp only [E, Pair.eval, value, mul_sum, ← mul_assoc]; rw [← sum_comm_cycle]; simp only [← sum_mul]; congr! 3
    rw [← (boolArrowEquivProd _).symm.sum_comp, Fintype.sum_prod_type]
    simp only [both, f, smul_sum, smul_mul', sm, sum_mul_sum, (cm (on_smul (hQ _ _).1 _) (on_smul (onf ..) _) ap.1.2.2).mul_mul_mul_comm, ← map_mul]; rfl
  have onR x : On (⋃ b, φ.g b '' Z) (R x).graph := by apply op_mul <;> exact On.mono (on_smul (hQ _ _).1 _) (Set.subset_iUnion (φ.g · '' Z) _)
  have onE x : On (φ.S \ ⋃ b, φ.g b '' Z) (E x).graph := by simpa only [d.sdiff_eq_right] using φ.on_eval _ (fun _ m => .inr (.inr m)) (onf _) (onf _)
  have sub : ⋃ b, φ.g b '' Z ⊆ φ.S := Set.iUnion_subset fun b => (Set.image_mono Set.subset_union_left).trans (φ.subset b)
  have far (s t) : Disjoint (φ.G s '' (φ.S \ ⋃ b, φ.g b '' Z)) (φ.G t '' ⋃ b, φ.g b '' Z) := by
    obtain rfl | n := eq_or_ne s t
    exacts [(Set.disjoint_image_iff (Equiv.injective _)).2 Set.disjoint_sdiff_left, (φ.copies n).mono (Set.image_mono Set.sdiff_subset) (Set.image_mono sub)]
  have bound (π : Fin k × Bool → Fin q) : ‖(List.ofFn fun t : Fin k => j (φ.G t • R (π.curry t))).prod * (List.ofFn fun t : Fin k => φ.G t • E (π.curry t)).prod‖ ≤
      (∏ y, p (a y.2) (π y)) * (∏ t, r (π (t, false)) (π (t, true)) + ε + if ¬Injective π then 1 else 0) := by
    rw [← comp_def j, ← List.map_ofFn, ← map_list_prod]
    refine (norm_mul_of_flat M.flat (S := ⋃ s, φ.G s '' (φ.S \ ⋃ b, φ.g b '' Z))
      (op_prod fun t : Fin k => On.compl (on_smul (onR (π.curry t)) _) (Set.disjoint_iUnion_left.2 (far · t)))
      (op_prod fun t : Fin k => On.mono (on_smul (onE (π.curry t)) _) (Set.subset_iUnion_of_subset t.1 le_rfl))).trans ?_
    refine mul_le_mul (le_of_eq ?_) ?_ (op_nonneg _) (prod_nonneg fun _ _ => p0 ..)
    · rw [norm_prod_of_disjoint (fun s t n => φ.copies (Fin.val_injective.ne n)) fun t => on_smul (On.mono (onR _) sub) _, Fintype.prod_prod_type]
      simp only [op_norm_smul, R, (Op.tensor (Op.apart_iff.2 (On.indep (on_smul (hQ _ _).1 _) (on_smul (hQ _ _).1 _) ap.1.1))).2]; simp [hQ, mul_comm]
    by_cases i : Injective π; exacts [(h ⟨π, i⟩).trans (by simp [i]), (op_le_one _).trans (by simpa [i] using add_nonneg (prod_nonneg fun _ _ => r0 ..) e0)]
  simp only [expand, smul_sum, smul_mul', sm]
  rw [prod_sum_expand fun s t _ _ _ => cm (on_smul (onR _) _) (on_smul (onE _) _) (far ..), ← (Equiv.curry ..).sum_comp]
  refine ((op_norm_sum_le ..).trans (sum_le_sum fun π _ => bound π)).trans ?_
  simp only [mul_add, sum_add_distrib, mul_boole, ← sum_filter]; gcongr ?_ + ?_ + ?_
  · rw [← Fintype.sum_prod_type', ← (boolArrowEquivProd _).sum_comp, Fintype.sum_pow, ← (Equiv.curry ..).sum_comp]
    simp [Fintype.prod_prod_type, prod_mul_distrib, mul_comm]
  · rw [← sum_mul, ← Fintype.prod_sum fun (y : Fin k × Bool) => p (a y.2)]
    exact mul_le_of_le_one_left e0 (prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => p0 ..) fun _ _ => p1 _)
  grw [sum_collisions_le (fun _ => p0 _) (fun _ => p1 _) d0 fun _ => small _, le]; simp

end SteinbergForms.Descent
