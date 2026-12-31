import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Denominator
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Poles
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.KernelSections

namespace SteinbergForms.Canonical.Folding.Cores
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K}
open Map (Poles germ_eq)
open HodgeMetricFramesVote (ev)
variable {J L : Type} [Fintype L] {X : Target Y} {𝒱 : Ultrafilter J} {v w : Fin 2 → ℝ} {B e s t δ : ℝ} {O : Set X.G} {m : ℕ}
set_option linter.unusedSectionVars false

theorem core_of_copies {c : L → Bop K} {f g : L → _} {d F x} {z : _ → L → _} {A} (expr : Expr X O A) (card : Fintype.card L = m)
    (mem : ∀ l, f l ∈ Y.forms (std n w) ∧ g l ∈ Y.forms (std n w) ∧ ∀ I, z I l ∈ Y.forms (B • walls I + std n (e • 1 - w))) (eq : ∑ l, (fun _ => c l) * f l = F)
    (int : Y.gauss.Integral (std n w) F) (unit : (1 - e) * e ≤ Y.gauss.length 0 e F) (inside : ∀ l, Inside A (f l)) (thin : m * (Y.gauss.mean fun y => rk (A y)) ≤ 1 + e)
    (narrow : Y.Narrow e d) (divide : ∀ l, Y.gauss.rank (d * g l - f l) ≤ e) (rows : ∀ I, ∑ l, z I l * g l = x I)
    (agree : ∀ I J, Y.gauss.rank ((x : (Fin 2 → Fin n) → Y.Pt → Bop K) I - x J) ≤ e) (full : ∀ I, 1 - e ≤ Y.gauss.rank (x I)) : Nonempty (Core X m w B e O) := by
  obtain ⟨κ, _, T, ψ, R, fits, same⟩ := expr
  let i := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨S, cS, oS⟩ := Y.exists_sites (a := Sum.elim (fun l _ => c l) f) (Sum.rec (fun l => ⟨_, Y.const_mem (c l)⟩) fun l => ⟨_, (mem l).1⟩)
  obtain ⟨V, cV, oV⟩ := exists_on R
  have cU := (cS.union cV).union (Set.countable_iUnion fun k => (T k).countable)
  obtain ⟨σ, -, far⟩ := exists_perm_disjoint Set.countable_empty cU Y.countable (by simp)
  have moved (y) : (perm σ R).relImage (Stalk.block (T · |>.move σ) ψ (X.pt y)) = perm σ (A y) := by rw [← same]; simp [Stalk.block]
  have sum : ∑ l, (fun _ => σ • c (i l)) * σ • f (i l) = σ • F := by rw [← eq, ← i.sum_comp, Finset.smul_sum]; simp only [smul_mul']; rfl
  have row (I) : ∑ l, σ • z I (i l) * σ • g (i l) = σ • x I := by rw [← rows, ← i.sum_comp, Finset.smul_sum]; simp only [smul_mul']
  have on (j y) := ((oS j y).mono (show S ⊆ S ∪ V ∪ ⋃ k, (T k).sites from le_sup_of_le_left le_sup_left)).perm σ
  exact ⟨{
    U := _, c l := σ • c (i l), f l := σ • f (i l), g l := σ • g (i l), d := σ • d, z I l := σ • z I (i l), κ, T k := (T k).move σ, ψ, R := perm σ R, countable := cU.image σ, off := far
    on := ⟨On.image (On.inl (On.inr oV)) σ, fun l => ⟨on (.inl (i l)) Y.gauss.mean.nonempty.some, on (.inr (i l))⟩⟩
    fits k := ⟨X.move (fits k).1 σ, (fits k).2, Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem k m)⟩
    mem l := ⟨Y.perm_mem σ (mem _).1, Y.perm_mem σ (mem _).2.1, fun I => Y.perm_mem σ ((mem _).2.2 I)⟩
    integral := sum ▸ int.perm σ, unit := by rwa [sum, Frames.List.length_perm], inside l := by simpa only [moved] using! (inside _).perm σ
    thin := by simpa only [moved, Emb.rk_eq] using thin, narrow := ⟨(narrow.perm σ).1, (narrow.perm σ).2⟩
    divide l := by simpa only [← smul_mul', ← smul_sub, Frames.List.rank_perm] using divide _
    agree I J := by simpa only [row, ← smul_sub, Frames.List.rank_perm] using agree I J
    full I := by simpa only [row, Frames.List.rank_perm] using full I }⟩

theorem rank_sum_le (a : L → Y.Pt → Bop K) : Y.gauss.rank (∑ l, a l) ≤ ∑ l, Y.gauss.rank (a l) := by
  simp only [Frames.List.rank]; rw [← Weight.map_sum]
  exact Weight.mono _ fun y => by grw [Bop.rank, Finset.sum_apply, map_sum, Generate.range_sum_le, ← excess_bot₂, exc_sup_le_sum₂]; simp [Bop.rank]

theorem core_of_column {f g : L → _} {d c k} {z : _ → L → _} {A} (expr : Expr X O A) (card : Fintype.card L = m)
    (mem : ∀ l, f l ∈ Y.forms (std n w) ∧ g l ∈ Y.forms (std n w) ∧ ∀ I, z I l ∈ Y.forms (B • walls I + std n (e • 1 - w)))
    (int : Y.gauss.Integral (std n w) ((fun _ => c) * f k)) (unit : (1 - e) * e ≤ Y.gauss.length 0 e ((fun _ => c) * f k))
    (inside : (Y.gauss.mean fun y => exc (ev (col f) y).range (A y)) ≤ 0) (thin : (Y.gauss.mean fun y => rk (A y)) ≤ 1 + e) (narrow : Y.Narrow e d)
    (divide : ∑ l, Y.gauss.rank (d * g l - f l) ≤ e) (agree : ∀ I J, Y.gauss.rank (∑ l, z I l * g l - ∑ l, z J l * g l) ≤ e)
    (full : ∀ I, 1 - e ≤ Y.gauss.rank (∑ l, z I l * g l)) : Nonempty (Core X m w B e O) := by
  have : Nonempty L := ⟨k⟩
  obtain ⟨S, cS, oS⟩ := Y.exists_sites (a := fun j : Option _ => j.elim d (Sum.elim f g)) (Option.rec ⟨_, narrow.1⟩ (Sum.rec (fun l => ⟨_, (mem l).1⟩) fun l => ⟨_, (mem l).2.1⟩))
  obtain ⟨V, cV, oV⟩ : ∃ V : Set Site, V.Countable ∧ ∀ y, On V (A y) := by
    obtain ⟨κ, _, T, ψ, R, -, same⟩ := expr
    obtain ⟨V, c, o⟩ := exists_on R
    exact ⟨_, c.union (Set.countable_iUnion fun k => (T k).countable), fun y => same y ▸ Class.relImage _ (On.inl o)
      (On.inr (Class.pi _ fun k => On.mono ((T k).on_K ..) (Set.subset_iUnion (T · |>.sites) k)))⟩
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := L) (cS.union cV)
  have comm {a b : Bop K} (p : a.On S) (q : b.On (S ∪ V)ᶜ) : a * b = b * a :=
    congr($((Off.commute (P := Unit) (S := S) (fun _ => q.mono (by simp)) fun _ => p).symm.eq) ())
  let pack (f : L → Y.Pt → Bop K) (l) : Y.Pt → Bop K := ∑ i, (fun _ => P.u i) * f i * fun _ => P.w l
  have form {f D} (h : ∀ i, (f : L → _) i ∈ Y.forms D) (l) : pack f l ∈ Y.forms D := sum_mem fun i _ => Y.mul_mem' (Y.mul_mem (Y.const_mem _) (h i)) (Y.const_mem _)
  have back {f : L → Y.Pt → Bop K} (o : ∀ i y, (f i y).On S) (i) : ∑ l, (fun _ => P.u l * P.w i) * pack f l = f i := funext fun y => by
    simp only [pack, Finset.sum_apply, Pi.mul_apply]
    rw [← mul_one (f i y), ← P.sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.mul_sum, ← mul_assoc]; simp only [mul_assoc (P.u l) (P.w i)]
    rw [Fintype.sum_eq_single i fun j h => by simp [P.w_u_ne h.symm], P.w_u, P.u_q, comm (o i y) (P.on_u l)]
  let Φ := Bop.toMap (.of fun _ : Unit => P.u)
  refine core_of_copies (c := fun l => c * (P.u l * P.w k)) (f := pack f) (g := pack g) (z := fun I l => ∑ i, z I i * fun _ => P.u l * P.w i) (A := fun y => Φ.image (A y))
    (expr.relImage Φ.graph) card (fun l => ⟨form (mem · |>.1) l, form (mem · |>.2.1) l, fun I => sum_mem fun i _ => Y.mul_mem' ((mem i).2.2 I) (Y.const_mem _)⟩)
    ?_ int unit (fun l => le_trans (Weight.mono _ fun y => ?_) inside) ?_ narrow (fun l => le_trans ?_ divide) (fun I => ?_) agree full
  · rw [← back (f := f) (oS <| some <| .inl ·) k, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => mul_assoc (fun _ => c) (fun _ => P.u l * P.w k) _
  · rw [rg, show Bop.val (pack f l y) = (Φ.comp (ev (col f) y)).comp (Bop.val (P.w l)) by ext; simp [pack, Φ, Bop.toMap_apply, HodgeMetricFramesVote.ev_apply], Lin.Map.range, image_comp, image_comp]
    exact (Generate.excess_image_le₂ _ _ le_rfl).trans (excess_mono₃ (image_mono _ le_top) le_rfl)
  · refine le_trans (Weight.const_mul ..).ge (le_trans (Weight.mono _ fun y => ?_) thin)
    rw [← P.rk_preimage (On.inr (oV y)), ← card, Nat.card_eq_fintype_card]; gcongr
    rw [← image_le_iff, ← image_comp, show P.map.comp Φ = Maass.Reduction.ValuationRanks.Valuations.diag L (Bop.val P.q) by
      ext x i
      have this (j) : Bop.val (P.w i) (Bop.val (P.u j) fun _ => x j) = Bop.val (P.w i * P.u j) fun _ => x j := rfl
      simp only [Lin.Map.comp_apply, P.map_apply, show Φ x = ∑ j, Bop.val (P.u j) fun _ => x j by ext; simp [Φ, Bop.toMap_apply], map_sum, this]
      rw [Fintype.sum_eq_single i fun j h => by rw [P.w_u_ne h.symm]; simp, P.w_u]; simp [Maass.Reduction.ValuationRanks.Valuations.diag_apply]]
    simpa using span.mono (FilledFibreForms.diag_le_self P.on_q P.norm_q (lies_sub.2 (On.inr (oV y))))
  · rw [show d * pack g l - pack f l = pack (fun i => d * g i - f i) l by
      ext1 y; simp only [pack, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, Finset.mul_sum, mul_sub, sub_mul, ← mul_assoc, Finset.sum_sub_distrib, comm (a := d y) (oS none y) (P.on_u _)]]
    exact (rank_sum_le _).trans (Finset.sum_le_sum fun i _ => Weight.mono _ fun y => (Bop.rank_mul_le_left ..).trans (Bop.rank_mul_le_right ..))
  simp only [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum, back (f := g) (oS <| some <| .inr ·)]

theorem rk_kernel {ι : Type} [Finite ι] (f : K.Map ι Unit) : rk (f.preimage ⊥) = Nat.card ι - rk f.range := by
  have := FilledFibreForms.excess_preimage₄ f ⊤ ⊥
  simp [exc] at this; linarith

theorem excess_finsetInf_le₆ {ι α : Type} [Finite ι] (Z : K.Sub ι) (A : α → K.Sub ι) (s : Finset α) : exc Z (s.inf A) ≤ ∑ a ∈ s, exc Z (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2]
  | cons a s _ ih => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, ih]

noncomputable def ratios {ι : Type} [Fintype ι] (s : L → ι → Bop K) (k : L) (A : K.Sub Unit) : K.Sub L := univ.inf fun p : L × ι =>
  ((Bop.val (s k p.2)).comp (.ofMat (.pull fun _ => p.1)) - (Bop.val (s p.1 p.2)).comp (.ofMat (.pull fun _ => k))).preimage A

theorem excess_range_ratios_le_sum {ι : Type} [Fintype ι] (s : L → ι → Bop K) (k A) (g : L → Y.Pt → Bop K) (y) :
    exc (ev (col g) y).range (ratios s k A) ≤ ∑ p : L × ι, exc (rg (s k p.2 * g p.1 y - s p.1 p.2 * g k y)) A :=
  (excess_finsetInf_le₆ ..).trans_eq (Finset.sum_congr rfl fun p _ => by rw [FilledFibreForms.excess_preimage₄, ← image_comp]; congr 2; ext; simp [HodgeMetricFramesVote.ev_apply])

theorem rk_ratios {ι : Type} [Fintype ι] (s : L → ι → Bop K) (k) {A} {ρ : ι → K.Map Unit Unit} (h : ∀ i, A ≤ (ρ i).ker) :
    rk (ratios s k A) ≤ 1 + Fintype.card L * (1 - rk (∑ i, ρ i * Bop.val (s k i)).range) := by
  rw [← excess_bot₂]; refine (Generate.excess_le_add_inf _ ((Lin.Map.ofMat (.pull fun _ : Unit => k)).preimage ⊥) _).trans (add_le_add ?_ ?_)
  · grw [FilledFibreForms.excess_preimage₄, excess_bot₂, rk_le_card]; simp
  rw [excess_bot₂]; refine (rk_mono (b := (∑ i, ρ i * Bop.val (s k i)).ker.pow L) fun x ⟨a, b⟩ => mem_pow.2 fun l => ?_).trans_eq (by simp [rk_kernel])
  replace b : (fun _ : Unit => x k) = 0 := by simpa using b
  rw [mem_preimage, Lin.Map.sum_apply]; exact sum_mem fun i _ => (mem_preimage (f := ρ i)).1 (h i (by simpa [b] using Finset.inf_le (α := K.Sub L) (mem_univ (l, i)) a))

theorem head_mul (f g : K.Map Unit Unit) : head (s + t) (f * g) ≤ head s f + head t g := by
  have near (t) (f : K.Map Unit Unit) : RankTwoForms.Heights.Nearly 0 (head t f) (ball t) (f.act (ball 0)) := (RankTwoForms.Heights.Nearly.of_gens (ball t) (f.act (ball 0))).trans_le (by simp)
  have a := Generate.nearly_act (near t g) f
  rw [act_ball f t, ← act_comp] at a
  have b := (((near s f).twist t).trans a).gens_le
  rwa [add_zero, twist_zero, twist_ball, add_comm t] at b

variable [Unbounded (𝒱 : Filter J)]

theorem Basis.exists_inside (b : Basis Y 𝒱 w) {z} (p : 0 ≤ v) (mem : ∀ᶠ j in 𝒱, ∀ i, z j i ∈ Y.forms (std n v)) (h : b.read z = 0) :
    ∃ d, Poles (Y := fun _ => Y) 𝒱 0 d ∧ (val 𝒱 d).Full ∧ ∀ᶠ j in 𝒱, ∀ i, Inside (b.A j) (z j i * d j) := by
  obtain ⟨d, k⟩ := Map.exists_slow (l := 𝒱) (p := fun ε j d => Y.Narrow ε d ∧ ∀ i, Inside (b.A j) (z j i * d)) fun ε pε => by
    obtain ⟨δ, pδ, H⟩ := eventually_inside Y w p pε
    have q : 0 < δ / 3 := by positivity
    filter_upwards [b.eventually H, mem, b.corank _ q, (Map.germ_eq_zero.1 h).eventually_le_const q, (full_iff.2 b.unit).tendsto.eventually_const_le (sub_lt_self _ q)]
      with j ⟨η, H, firm⟩ mem corank zero full
    refine (H firm mem ?_).imp fun d k _ l => ⟨k.1.mono l, k.2⟩
    refine (Y.gauss.mean.mono (g := fun y => rk (∑ i, b.ρ j i y * Bop.val (z j i y)).range + (1 + δ / 3 - rk (∑ i, b.ρ j i y * Bop.val (b.P j i y)).range)) fun y => ?_).trans
      (by rw [Weight.map_add, Weight.map_sub, Map.mean_const]; unfold Map.size at zero full; linarith)
    let ρ : K.Map (b.ι j) Unit := ∑ i, (b.ρ j i y).comp (.ofMat (.pull fun _ => i))
    have read (z : _ → Y.Pt → Bop K) : (∑ i, b.ρ j i y * Bop.val (z i y)).range = ρ.image (ev (col z) y).range := by rw [← image_comp]; congr 1; ext; simp [ρ, HodgeMetricFramesVote.ev_apply]
    have le : (b.B j y).pow _ ≤ ρ.preimage ⊥ := fun x m => by
      rw [mem_preimage, Lin.Map.sum_apply]; exact sum_mem fun i _ => by simpa using b.kills j i y (mem_pow.1 m i)
    grw [excess_triangle₄ _ (ρ.preimage ⊥), FilledFibreForms.excess_preimage₄, excess_bot₂, read, read, ← corank y, image_mono ρ (le_top : (ev (col (b.P j)) y).range ≤ ⊤), SteinbergForms.Pure.excess_eq_sub le, rk_kernel]
    simp [exc]; linarith
  exact ⟨d, fun ε p => (k ε p).mono fun _ h => by simpa using h.1.mem, Map.full_of_rank fun ε p => (k ε p).mono fun _ h => h.1.rank, (k 1 one_pos).mono fun _ => And.right⟩

theorem Seed.exists_column (S : Seed X 𝒱 O v B δ) (p : 0 ≤ v) {H : L → Germ Y 𝒱} (form : ∀ l, (H l).IsForm fun _ => std n v) :
    ∃ u, Poles (Y := fun _ => Y) 𝒱 0 u ∧ (val 𝒱 u).Full ∧ ∃ g : S.α ⊕ L → _, (∀ a, Poles (Y := fun _ => Y) 𝒱 (fun _ => std n v) (g a) ∧ Sum.elim S.G H a * val 𝒱 u = val 𝒱 (g a)) ∧
      ∀ a ∈ univ, ∀ᶠ j in 𝒱, ∀ i, Inside (S.line.A j) ((fun _ => S.s S.first j i) * g (.inl a) j - (fun _ => S.s a j i) * g (.inl S.first) j) := by
  induction (univ : Finset S.α) using Finset.cons_induction with
  | empty =>
    obtain ⟨u, a, b, k⟩ := Map.Germs.IsForm.exists_common (x := Sum.elim S.G H) (D := fun _ => std n v) (Sum.rec S.form form) univ
    choose g k using fun a => k a (mem_univ a)
    exact ⟨u, a, b, g, k, nofun⟩
  | cons a s _ ih =>
    obtain ⟨u, mu, fu, g, k, inside⟩ := ih
    obtain ⟨d, md, fd, new⟩ := S.line.exists_inside (z := fun j i => (fun _ => S.s S.first j i) * g (.inl a) j - (fun _ => S.s a j i) * g (.inl S.first) j) (add_nonneg p zero_le_one)
      ((eventually_all.2 fun a => (k a).1 1 one_pos).mono fun j m i => sub_mem (Y.mul_mem' (Y.const_mem _) (m _) (by simp)) (Y.mul_mem' (Y.const_mem _) (m _) (by simp)))
      (by rw [Basis.read_sub, Basis.read_mul, Basis.read_mul, ← (k _).2, ← (k _).2, Sum.elim_inl, Sum.elim_inl, ← mul_assoc, S.comm, mul_assoc, sub_self])
    refine ⟨u * d, by simpa using mu.mul md, by simpa using fu.mul fd, (g · * d), fun a => ⟨by simpa using (k a).1.mul md, by simp [← (k a).2, mul_assoc]⟩, ?_⟩
    simp only [Pi.mul_apply, ← mul_assoc, ← sub_mul]
    exact (Finset.forall_mem_cons ..).2 ⟨new, fun a m => (inside a m).mono fun j h i => (h i).mul _⟩

variable (X) in
structure Term (O : Set X.G) (v : Fin 2 → ℝ) (B δ ε : ℝ) where
  (f g : Option (Fin 2 → Fin n) → Y.Pt → Bop K)
  (u d : Y.Pt → Bop K)
  z : (Fin 2 → Fin n) → Option (Fin 2 → Fin n) → Y.Pt → Bop K
  x : Y.Pt → K.Map Unit Unit
  A : Y.Pt → K.Sub (Option (Fin 2 → Fin n))
  expr : Expr X O A
  narrow : Y.Narrow ε u ∧ Y.Narrow ε d
  mem (l) : f l ∈ Y.forms (std n v + ε • std n 1) ∧ g l ∈ Y.forms (std n v + ε • std n 1) ∧ ∀ I, z I l ∈ Y.forms (B • walls I + std n (δ • 1 - v) + ε • std n 1)
  near : (Y.gauss.mean fun y => rk (x y * Bop.val (u y) - Bop.val (f none y)).range) ≤ ε
  tails : (Y.gauss.mean fun y => Map.tail δ (x y)) ≤ δ + ε ∧ (Y.gauss.mean fun y => head δ (x y)) ≤ δ + ε
  inside : (Y.gauss.mean fun y => exc (ev (col f) y).range (A y)) ≤ 0
  thin : (Y.gauss.mean fun y => rk (A y)) ≤ 1 + ε
  divide (l) : Y.gauss.rank (d * g l - f l) ≤ ε
  agree (I J) : Y.gauss.rank (∑ l, z I l * g l - ∑ l, z J l * g l) ≤ ε
  full (I) : 1 - δ - ε ≤ Y.gauss.rank (∑ l, z I l * g l)

set_option maxHeartbeats 400000 in
theorem Seed.term (S : Seed X 𝒱 O v B δ) (p : 0 ≤ v) (pδ : 0 ≤ δ) (pe : 0 < e) : Nonempty (Term X O v B δ e) := by
  obtain ⟨d, md, fd, k⟩ := exists_denominator (fun i : _ × _ => S.poles i.1 i.2) univ
  choose z mz ez using fun I l => k (I, l) (mem_univ _)
  obtain ⟨D, eD⟩ := full_iff.1 fd
  have const (l a) : Poles (Y := fun _ => Y) 𝒱 0 fun j _ => S.γ l a j := .of_mem (.of_forall fun _ => Y.const_mem _)
  obtain ⟨u, mu, fu, g, k, inside⟩ := S.exists_column p (H := fun l => D⁻¹.1 * ∑ a, Cores.const (S.γ l a) * S.G a) fun l => by
    simpa [← Pi.zero_def] using (isForm_inv (eD ▸ md.isForm)).mul (E := fun _ => std n v) (fun _ => rfl) (.sum fun a => by simpa using! (const l a).isForm.mul (fun _ => rfl) (S.form a))
  let f (l) : J → Y.Pt → Bop K := ∑ a, (fun j _ => S.γ l a j) * g (.inl a)
  have ef (l) : (∑ a, Cores.const (S.γ l a) * S.G a) * val 𝒱 u = val 𝒱 (f l) := by simp [f, ← (k _).2, Finset.sum_mul, mul_assoc, Cores.const]
  have divide (l) : val 𝒱 (d * g (.inr l)) = val 𝒱 (f l) := by simp [← ef, ← (k _).2, ← eD, mul_assoc]
  obtain ⟨y, large, agree⟩ := S.agree
  have row (I) : val 𝒱 (∑ l, z I l * g (.inr l)) = y * val 𝒱 u := by simp only [map_sum, map_mul, ← ez, ← (k _).2, ← eD, ← agree I, Finset.sum_mul _ (S.z I · * _), Sum.elim_inr, mul_assoc, Units.mul_inv_cancel_left]
  obtain ⟨x, ex⟩ := mk_surjective S.u.1
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pe (Fintype.card S.α)
  have narrow {u} (m : Poles (Y := fun _ => Y) 𝒱 0 u) (f : (val 𝒱 u).Full) : ∀ᶠ j in 𝒱, Y.Narrow e (u j) :=
    ((m e pe).and (f.tendsto.eventually_const_le (sub_lt_self _ pe))).mono fun _ h => ⟨by simpa using h.1, h.2⟩
  have close {a b} (h : val 𝒱 a = val 𝒱 b) : ∀ᶠ j in 𝒱, Y.gauss.rank (a j - b j) ≤ e := (germ_eq.1 h).eventually_le_const pe
  refine (eventually_const (f := (𝒱 : Filter J))).1 ?_
  filter_upwards [S.line.firm 1 one_pos, S.expr, narrow mu fu, narrow md fd, eventually_all.2 fun a => (k a).1 e pe, eventually_all.2 fun I => eventually_all.2 (mz I · e pe),
    ((germ_eq (g := Map.vals (f none))).1 ((map_mul (Cores.mk 𝒱) x (Map.vals u)).trans (by rw [ex, S.eq]; exact ef none))).eventually_le_const pe,
    (tendsto_germTail 𝒱 δ x).eventually_le_const (ex ▸ lt_add_of_le_of_pos S.tails.1 pe), (tendsto_head ex.symm pδ).eventually_le_const (lt_add_of_le_of_pos S.tails.2 pe),
    (eventually_all_finset _).2 inside, (full_iff.2 S.unit).tendsto.eventually_const_le (sub_lt_self _ pη), eventually_all.2 (close <| divide ·),
    eventually_all.2 fun I => eventually_all.2 fun J => close ((row I).trans (row J).symm), eventually_all.2 fun I => (tendsto_rank 𝒱 (Map.vals (∑ l, z I l * g (.inr l)))).eventually_const_le
      ((sub_lt_self _ pe).trans_le (large.trans_eq ((rank_unit (full_iff.1 fu) y).2.symm.trans (congrArg rank (row I).symm))))]
    with j ⟨σ, _, solid⟩ expr nu nd mg mz near tail head inside unit divide agree full
  refine ⟨(f · j), fun l => g (.inr l) j, u j, d j, (z · · j), x j, fun y => (Bop.toMap (.of (S.γ · · j))).image (ratios (S.s · j) S.first (S.line.A j y)),
    (Expr.finsetInf (fun _ => expr.preimage _) _).relImage _, ⟨nu, nd⟩, fun l => ⟨?_, mg _, (mz · l)⟩, near, ⟨tail, head⟩, ?_, ?_, divide,
    by simpa only [Finset.sum_apply, Pi.mul_apply] using agree, fun I => by simpa only [Finset.sum_apply, Pi.mul_apply] using show _ ≤ Y.gauss.rank ((∑ l, z I l * g (.inr l)) j) from full I⟩
  · simp only [f, Finset.sum_apply]; exact sum_mem fun a _ => Y.mul_mem' (Y.const_mem _) (mg _)
  · refine (Y.gauss.mean.mono fun y => le_trans ?_ (excess_range_ratios_le_sum (S.s · j) S.first (S.line.A j y) (fun a => g (.inl a) j) y)).trans
      (by rw [Weight.map_sum]; exact Finset.sum_nonpos fun p _ => inside p.1 (mem_univ _) p.2)
    refine le_of_eq_of_le ?_ (Generate.excess_image_le₂ (Bop.toMap (.of (S.γ · · j))) _ le_rfl)
    rw [← image_comp]; congr 2; ext; simp [f, HodgeMetricFramesVote.ev_apply, Bop.toMap_apply]
  refine le_trans (Y.gauss.mean.mono (g := fun y => 1 + Fintype.card S.α * (1 - rk (∑ i, S.line.ρ j i y * Bop.val (S.s S.first j i)).range)) fun y =>
    (Lin.Map.rk_image_le ..).trans (rk_ratios (S.s · j) S.first fun i => le_trans (by simpa using solid.le y) (S.line.kills j i y))) ?_
  rw [Weight.map_add, Weight.const_mul, Weight.map_sub, Map.mean_const]; unfold Map.size at unit; grw [← unit]; linarith

variable (X) in
theorem eventually_core (pw : ∀ k, 0 < w k) (B) (p : 0 < e) : ∃ v ≤ w, (∀ k, 0 < v k) ∧ ∃ δ > 0, ∀ {J : Type} {𝒱 : Ultrafilter J} [Unbounded (𝒱 : Filter J)] {O},
    Seed X 𝒱 O v B δ → Nonempty (Core X (n ^ 2 + 1) w B e O) := by
  obtain ⟨η, pη, thin, small, few, short⟩ : ∃ η > 0, (∀ k, η < w k) ∧ 3 * η < e ∧ (n ^ 2 + 1) * η < e ∧ 4 * η + e * (4 * η) < e * e := Eventually.exists_gt <|
    (eventually_all.2 (gt_mem_nhds <| pw ·)).and <| (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and <|
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [p]))
  obtain ⟨δ₀, p₀, trim⟩ := exists_trimmed Y (w · - η) pη
  obtain ⟨δ, pδ, l₀, lη⟩ : ∃ δ > 0, δ < δ₀ / 2 ∧ δ < η := ((gt_mem_nhds (half_pos p₀)).and (gt_mem_nhds pη)).exists_gt
  refine ⟨(w · - η), fun _ => sub_le_self _ pη.le, fun k => sub_pos.2 (thin k), δ, pδ, fun S => ?_⟩
  obtain ⟨C, pC, mild⟩ := mild_head (K := K) (δ + η)
  obtain ⟨ε, pε, lδ, lC⟩ : ∃ ε > 0, ε < δ ∧ C * ε < η := ((gt_mem_nhds pδ).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨T⟩ := S.term (fun k => sub_nonneg.2 (thin k).le) pδ.le pε
  have up {a} (m : a ∈ Y.forms (std n (w · - η) + ε • std n 1)) := Y.forms_mono (add_le_add le_rfl (Filling.Divisor.smul_std_le (show ε ≤ δ₀ by linarith))) m
  obtain ⟨r, mr, flat, zero⟩ := trim (d := δ) (T.narrow.1.mono (by linarith)) (up (T.mem none).1) (T.near.trans (by linarith)) (T.tails.1.trans (by linarith))
  have total : std n (w · - η) + η • std n 1 = std n w := by rw [smul_std, ← map_add]; congr 1; ext; simp
  have mem {a} (m) := Y.mul_mem' (F := std n w) (up (a := a) m) mr (by rw [← total]; module)
  have rank (a) : Y.gauss.rank (a * r) ≤ Y.gauss.rank a := Weight.mono _ fun _ => Bop.rank_mul_le_left ..
  have int : Y.gauss.Integral (std n w) (Filling.pw (δ + η) * (T.f none * r)) := ((zero.vanishes_power_mul _).mono (by linarith) total).integral
  refine core_of_column (f := (T.f · * r)) (g := (T.g · * r)) (z := T.z) (k := none) T.expr (by simp) (fun l => ⟨mem (T.mem l).1, mem (T.mem l).2.1, fun I =>
    Y.forms_mono ?_ ((T.mem l).2.2 I)⟩) int ?_ (le_trans (Weight.mono _ fun y => excess_mono₃ ?_ le_rfl) T.inside) (T.thin.trans (by linarith)) (T.narrow.2.mono (by linarith)) ?_ ?_ ?_
  · rw [add_assoc, smul_std, ← map_add]; exact add_le_add le_rfl (Generate.std_mono fun k => by simp; linarith)
  · have long := Y.gauss.mean.mono_ae (f := fun y => η * head η (Bop.val ((T.u * r) y)) + lenIn 0 η ((T.u * r) y)) (g := fun _ => η)
      (flat.deep.mono fun y i => by simpa [dep, lenIn, head, Bop.lattice] using! Generate.gens_le_dep pη.le i ⊥)
    rw [Weight.map_add, Weight.const_mul, Map.mean_const, ← Map.depth_eq flat.integral] at long
    replace long : (Y.gauss.mean fun y => head η (Bop.val ((T.u * r) y))) ≤ η := le_of_mul_le_mul_left (by linarith [flat.long]) pη
    refine le_trans ?_ (Y.gauss.mean.mono_ae (f := fun y => e - (δ + η + (δ + η)) - e * (head δ (T.x y) + head η (Bop.val ((T.u * r) y)) +
      C * rk (T.x y * Bop.val (T.u y) - Bop.val (T.f none y)).range)) ((Map.deep_of_integral int (Generate.height_std _)).mono fun y i => ?_))
    · rw [Weight.map_sub, Map.mean_const, Weight.const_mul, Weight.map_add, Weight.map_add, Weight.const_mul]
      grw [T.tails.2, long, T.near, lC, lδ, lη]; linarith
    have k := Generate.le_dep (d := δ + η + (δ + η)) (by positivity) p.le i ⊥
    rw [show gens _ _ = head (δ + η) (Bop.val ((T.f none * r) y)) by
      rw [Lax.map_bot, sup_bot_eq, Pi.mul_apply, FilledFibreForms.lattice_power_mul, ← twist_ball, gens_twist]; rfl] at k
    grw [mild _ (T.x y * Bop.val ((T.u * r) y)), head_mul, show Bop.val ((T.f none * r) y) - T.x y * Bop.val ((T.u * r) y) = (T.x y * Bop.val (T.u y) - Bop.val (T.f none y)) * -Bop.val (r y) by
      simp only [Pi.mul_apply, map_mul]; noncomm_ring, (Map.rk_mul_le ..).1] at k
    simpa only [dep, lenIn, Lax.map_bot, sup_bot_eq, show exc (⊤ : K.Sub Unit) ⊥ = 1 by simp, mul_one] using! k
  · rw [show ev (col (T.f · * r)) y = (ev (col T.f) y).comp (Bop.val (r y)) by ext; simp [HodgeMetricFramesVote.ev_apply]]; exact (image_comp ..).trans_le (image_mono _ le_top)
  all_goals simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul]
  · exact (Finset.sum_le_sum fun l _ => (rank _).trans ((T.divide l).trans (lδ.trans lη).le)).trans (by simpa using few.le)
  · exact fun I J => (rank _).trans ((T.agree I J).trans (by linarith))
  intro I
  have a : Y.gauss.rank (T.u * r) ≤ Y.gauss.rank r := Weight.mono _ fun _ => Bop.rank_mul_le_right ..
  have b := Y.gauss.mean.mono fun y => Map.le_rk_mul (Bop.val ((∑ l, T.z I l * T.g l) y)) (Bop.val (r y))
  rw [Weight.map_add, Weight.map_add, Map.mean_const] at b
  change Y.gauss.rank _ + Y.gauss.rank r ≤ Y.gauss.rank ((∑ l, T.z I l * T.g l) * r) + 1 at b
  linarith [(flat.narrow pη).rank, T.full I]

end SteinbergForms.Canonical.Folding.Cores
