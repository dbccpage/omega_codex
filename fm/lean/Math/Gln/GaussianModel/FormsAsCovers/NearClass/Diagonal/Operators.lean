import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Jets
import Gln.GaussianModel.MaassForms.Factor.Basic

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology Grand Grand.Variety Grand.Volume Lin.Sub
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {J : Jets Ω I} {σ : SiteDoubling} {ε c : I → ℝ}
  {X : Ω.Sub Unit} {N Y : Ω.Sub (Unit ⊕ Unit)} {a b s t : Op Ω}

local notation "ι" => emb (Op k.lin) (Op Ω)

theorem mul_eq_iff (i : s * s = s) : s * a = a ↔ a.range ≤ s.range :=
  ⟨fun e => e ▸ Op.range_mul_le, fun l => Op.ext fun x => (Op.mem_range_idem (v := fun _ => a x) i).1 (l (by simp))⟩

theorem exists_onto {A S : Set Site} (m : k X) (o : On A X) (c : A.Countable) (l : A ⊆ S) (i : (S \ A).Infinite) : ∃ a, a * a = a ∧ Lies S a ∧ (ι a).range = X := by
  obtain ⟨a, rfl⟩ := exists_range k m
  obtain ⟨b, e⟩ := OpField.regular a
  obtain ⟨U, u, lies⟩ := exists_lies (a * b)
  obtain ⟨g, f, s⟩ := exists_into c u l i
  refine ⟨g • (a * b), by rw [← smul_mul', ← mul_assoc, e], (lies.image g).mono s, ?_⟩
  rw [map_smul, Op.range_smul, ← On.fixed o f]
  exact congrArg _ (le_antisymm (map_mul ι a b ▸ Op.range_mul_le) (by nth_rw 1 [← e, map_mul]; exact Op.range_mul_le))

def Pair (N : Ω.Sub (Unit ⊕ Unit)) (a b : Op Ω) : Prop := ∀ x, N.Rel (fun _ => a x) fun _ => b x

theorem Pair.rank_le (h : Pair N a b) (k : ∀ x, Y.Rel (fun _ => a x) (fun _ => b x) → s x = 0) : ‖s‖ ≤ exc N Y := by
  let f (Y : Ω.Sub (Unit ⊕ Unit)) := (Y.relComp a.graph ⊓ b.graph).map .fst
  have mem {Y v} : v ∈ f Y ↔ Y.Rel (fun _ => a (v ())) fun _ => b (v ()) := by simp only [f, mem_map_fst]; simp [exists_unit_fun]
  have d : dist (f (N ⊔ Y)) (f Y) ≤ exc N Y := by grw [dist_map_le, dist_inf_inf, dist_relComp, dist_comm, dist_of_le le_sup_right]; simp [exc]
  have top : f (N ⊔ Y) = ⊤ := top_unique fun v _ => mem.2 (le_sup_left (a := N) (h _))
  have le : rk (f Y) ≤ rk s.ker := rk_mono fun v m => Op.mem_ker.2 (k _ (mem.1 m))
  have := (le_abs_self _).trans ((abs_rk_sub_le ..).trans d)
  simp [top] at this le; linarith

omit [Complete Ω] [Products Ω] in
theorem rel_pow {x y} : (X.pow (Unit ⊕ Unit)).Rel x y ↔ x ∈ X ∧ y ∈ X := by simp [Lin.Sub.Rel, Unique.forall_iff]

theorem exists_pair (m : k N) : ∃ a b, Pair N (ι a) (ι b) ∧ ‖a‖ = rk (N.map .fst) := by
  obtain ⟨a, e⟩ := exists_range k (Class.map (f := .fst) _ m)
  obtain ⟨z, e'⟩ := exists_range k (Class.comap (f := .inr) _ m)
  obtain ⟨y, q⟩ := OpField.regular z
  have zero {w} : N.Rel 0 w ↔ ∃ x, ι z x = w () := by rw [← Op.mem_range, e', ← relImage_bot]; simp
  replace q (x) : ι z (ι y (ι z x)) = ι z x := by simpa using congr(ι $q x)
  obtain ⟨b, h⟩ := (Op.exists_graph (Γ := N.relComp (ι a).graph ⊓ (ι (z * y)).ker.comap .snd)).2 ⟨top_unique fun v _ => by
    obtain ⟨w, r⟩ := mem_map_fst.1 (e.le (Op.mem_range.2 ⟨v (), rfl⟩ : (fun _ => ι a (v ())) ∈ _))
    refine mem_map_fst.2 ⟨w - fun _ => ι z (ι y (w ())), rel_inf.2 ⟨rel_relComp.2 ⟨_, ?_, r.sub (zero.2 ⟨_, rfl⟩)⟩, ?_⟩⟩
    · simp
    · simp [Lin.Sub.Rel, q], bot_unique fun w m => by
    obtain ⟨r, n⟩ : N.Rel 0 w ∧ ι z (ι y (w ())) = 0 := by
      rw [← relImage_bot] at m
      have := rel_inf.1 (show Lin.Sub.Rel _ 0 w by simpa [-rel_inf] using m)
      exact ⟨by simpa [exists_unit_fun] using! this.1, by simpa [Lin.Sub.Rel] using this.2⟩
    obtain ⟨x, e⟩ := zero.1 r
    rw [← e, q, e] at n
    exact mem_bot.2 (funext fun _ => n)⟩
  obtain ⟨b, rfl⟩ := (const_iff (k := k) (x := b)).1 (h ▸ Class.inf _ (Class.relComp _ m ((const_iff k).2 ⟨_, rfl⟩)) (Class.comap _ (Class.comap _ ((const_iff k).2 ⟨_, rfl⟩))))
  refine ⟨a, b, fun x => ?_, by simp [← e]⟩
  have := (Op.rel_graph (v := fun _ => x) (w := fun _ => ι b x)).2 rfl
  rw [h, rel_inf] at this
  simpa [exists_unit_fun] using this.1

variable (k J σ) in
structure Ops where
  V : ℝ → Op k.lin
  e : ℕ → Op Ω
  idem_V (v) : V v * V v = V v
  lies_V (v) : Lies σ.S (V v)
  range_V (v) : (ι (V v)).range = J.V v
  idem_e (i) : e i * e i = e i
  lies_e (i) : Lies σ.S (e i)
  range_e (i) : (e i).range = J.V (J.μ i)
  ker_e (i) : (e i).ker = J.K i 0

theorem Jets.Valid.rk_μ (h : J.Valid σ ε c) (i) : rk (J.V (J.μ i)) = J.μ i := by
  rw [h.rk_V, min_eq_left (sub_le_self _ (rk_nonneg _)), max_eq_left (h.pos i).le]

theorem Jets.Valid.nonempty (h : J.Valid σ ε c) (m : ∀ v, k (J.V v)) : Nonempty (Ops k J σ) := by
  choose V a b c using fun v => exists_onto (m v) (h.on_V v) (σ.countable.mono σ.subset) σ.subset σ.spare
  have compl (i) : IsCompl (J.V (J.μ i)) (J.K i 0) := by
    have e : J.V (J.μ i) ⊓ J.K i 0 = ⊥ := by simpa using h.fills i (n := 1) (t := J.μ i) (by simp [h.rk_μ])
    have := rk_sup_add_inf (J.V (J.μ i)) (J.K i 0)
    rw [e, h.rk_μ] at this
    exact .of_eq e (eq_of_le_of_rk_le le_top (by simpa using this.ge))
  choose e i r n using fun i => Op.exists_proj (compl i)
  refine ⟨V, e, a, b, c, i, fun j => (lies_iff σ.countable).2 fun g f => Op.idem_ext (by rw [← smul_mul', i]) (i j) ?_ ?_, r, n⟩
  · rw [Op.range_smul, r, On.fixed (h.on_V _) fun s m => f s (σ.subset m)]
  · rw [Op.ker_smul, n, On.fixed (h.on_K _) fun s m => f s (σ.subset m)]

namespace Ops
variable (O : Ops k J σ)

abbrev cells : Cells (Op k.lin) (Op Ω) ℝ :=
  ⟨ℕ, atTop, σ.S, σ.countable, σ.g, σ.mul_self, σ.disjoint, σ.fix, 1 / 2, O.V, fun i => O.V (J.μ i), O.e, O.lies_V, fun _ => O.lies_V _, O.lies_e, O.idem_V, fun _ => O.idem_V _⟩

theorem V_mul {v} {a : Op k.lin} : O.V v * a = a ↔ (ι a).range ≤ J.V v := by
  rw [← O.range_V, ← mul_eq_iff (by rw [← map_mul, O.idem_V]), ← map_mul, (ι).injective.eq_iff]

theorem V_mul' {v} {a : Op k.lin} : O.V v * a = a ↔ ∀ x, (fun _ => ι a x) ∈ J.V v :=
  O.V_mul.trans ⟨fun l x => l (by simp), fun h w m => let ⟨x, e⟩ := Op.mem_range.1 m; by simpa only [e] using h x⟩

theorem fixed (τ : SitedFieldEmbedding Ω Ω) {i} (a : τ (J.K i 0) = J.K i 0) (b : ∀ v, τ (J.V v) = J.V v) : OpHom.ofFEmb τ (O.e i) = O.e i :=
  Op.idem_ext (by rw [← map_mul, O.idem_e]) (O.idem_e i) (by simp [O.range_e, b]) ((Op.ker_map _).trans_le (by rw [O.ker_e]; exact a.le))

variable (h : J.Valid σ ε c)
include h

theorem rank_p (i) : ‖O.V (J.μ i)‖ = J.μ i := by rw [← (ι).rank_map, ← Op.rk_range, O.range_V, h.rk_μ]

theorem shareGeRelativeRankOn_of_translates {τ : ℕ → SitedFieldEmbedding Ω Ω} (e : ∀ i j, J.K i j = τ j (J.K i 0)) {A : Set (Op Ω)} (f : ∀ z ∈ A, ∀ j, OpHom.ofFEmb (τ j) z = z)
    (const : ∀ j a, OpHom.ofFEmb (τ j) (ι a) = ι a) : ShareGeRelativeRankOn O.cells A := fun t η p => by
  filter_upwards [h.thin.eventually_le_const p] with i small z m
  have μ := h.pos i
  have r : rk (J.V t) = ‖O.V t‖ := by simp [← O.range_V]
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, ‖O.V t‖ ≤ n * J.μ i ∧ n * J.μ i ≤ ‖O.V t‖ + J.μ i := ⟨⌈‖O.V t‖ / J.μ i⌉₊, (div_le_iff₀ μ).1 (Nat.le_ceil _), by
    grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; rfl⟩
  have le : (ι (O.V t) * z).range ≤ J.V t := O.range_V t ▸ Op.range_mul_le
  have same (j) : exc (ι (O.V t) * z).range (J.K i j) = ‖O.e i * (ι (O.V t) * z)‖ := by
    rw [← exc_range_ker_eq_norm_mul, O.ker_e, ← (τ j).excess_hom_eq _ (J.K i 0), ← range_ofFEmb, map_mul, const, f z m, e i j]
  have := Maass.Factor.excess_finset_inf_le (ι (O.V t) * z).range (.range n) (J.K i)
  rw [excess_eq_rank_sub_rank_inf₂, bot_unique ((inf_le_inf_right _ le).trans (h.fills i (r ▸ lo)).le)] at this
  simp only [same, Op.rk_range, rk_bot, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  grw [O.rank_p h, this, ← small, ← hi]; linarith

theorem lowers {r y} (m : ∀ v, k (J.V v)) (n : k (J.N r)) (e : J.R r = Op.graph y) (o : Lies σ.Sᶜ y) (even : Even O.cells) : Lowers O.cells (2 * ε r) (c r) y := by
  have p : 0 ≤ ε r := (exc_nonneg ..).trans (h.layer r le_rfl)
  have low {a b} (n : Pair (J.N r) (ι a) (ι b)) : Low O.cells (ε r) (fn _ y * (O.cells.e * cs _ a) - O.cells.e * cs _ b) := by
    refine .of_share p ((h.values r).mono fun i l => le_trans (n.rank_le fun x m => ?_) (l.trans_eq (by rw [O.rank_p h])))
    obtain ⟨u, mu, w, mw, sum⟩ := mem_sup.1 m
    simp only [mem_pow, ← O.ker_e, Op.mem_ker] at mu
    replace mw : y (w (.inl ())) = w (.inr ()) := Op.rel_graph (v := w ∘ .inl) (w := w ∘ .inr) |>.1 (by simpa [Lin.Sub.Rel, e] using mw)
    have a : _ = ι a x := congrFun sum (.inl ()); have b : _ = ι b x := congrFun sum (.inr ())
    change y (O.e i (ι _ x)) - O.e i (ι _ x) = 0
    simpa [← a, ← b, mu, ← mw, sub_eq_zero] using congr($((comm' (O.lies_e i) o).eq.symm) (w (.inl ())))
  refine ⟨fun a b => Pair (J.N r) (ι a) (ι b), fun a b x n z => by simpa using n (ι x z), fun _ _ n => (low n).mono (by linarith), fun v l => ?_, fun v l a b n ea eb => ?_⟩
  · have const := Class.inf _ n (Class.pow _ (m v))
    obtain ⟨a, b, pair, rank⟩ := exists_pair const
    obtain ⟨z, e⟩ := exists_range k (Class.comap (f := .inr) _ const)
    have small := even.le_of_low (a := z) ((low (a := 0) (b := z) fun x => by
      have := e.le (Op.mem_range.2 ⟨x, rfl⟩ : (fun _ => ι z x) ∈ _)
      rw [← relImage_bot] at this
      simp at this; simpa using! this.1).neg.of (by simp) le_rfl)
    simp only [Pair, rel_inf, rel_pow, forall_and] at pair
    refine ⟨a, b, pair.1, O.V_mul'.2 pair.2.1, O.V_mul'.2 pair.2.2, ?_⟩
    have := h.big r l
    rw [← rk_map_fst_add, ← e, ← rank, Op.rk_range, OpHom.rank_map] at this; linarith
  · have pair : Pair (J.N r ⊓ (J.V v).pow _) (ι a) (ι b) := fun x => rel_inf.2 ⟨n x, rel_pow.2 ⟨O.V_mul'.1 ea x, O.V_mul'.1 eb x⟩⟩
    rw [← (ι).rank_map]
    refine (pair.rank_le fun x m => ?_).trans ((h.layer r l).trans (by linarith))
    have := (Op.mem_range_idem (e := ι (O.V (v - c r))) (v := fun _ => ι b x) (by rw [← map_mul, O.idem_V])).1 (by simpa [Lin.Sub.Rel, O.range_V] using m)
    simp [this]

theorem even (f : ShareGeRelativeRankOn O.cells (.range ι)) : Even O.cells where
  target i := (mul_eq_iff (by rw [← map_mul, O.idem_V])).2 (by rw [O.range_e, O.range_V])
  retract i := (mul_eq_iff (O.idem_e i)).2 (by rw [O.range_e, O.range_V])
  pos i := by rw [O.rank_p h]; exact h.pos i
  tiny p := by simpa only [O.rank_p h] using h.thin.eventually_le_const p
  full := ⟨1, (mul_one _).symm.trans (O.V_mul.2 (le_top.trans (eq_of_le_of_rk_le le_top (by simp [h.rk_V])).ge))⟩
  fair := f

theorem leg (even : Even O.cells) (m : ∀ i, k (J.D i)) (u : ∀ {c : ℚ} {ε}, 0 < c → (c : ℝ) ≤ 1 → 0 < ε → ∃ y : (Op Ω)ˣ, Lies σ.Sᶜ y.1 ∧ Lowers O.cells ε c y.1) : Leg O.cells where
  toEven := even
  top := rfl
  rank v := by rw [← h.rk_V, ← O.range_V]; simp
  nested l := O.V_mul.2 ((O.range_V _).trans_le (h.mono l))
  base p := (h.thin.eventually_le_const p).mono fun _ l => O.V_mul.2 ((O.range_V _).trans_le (h.mono l))
  units := u
  count {v w η} a a' b b' p := (h.count a a' b b' p).mono fun i l => by
    have c := σ.countable.mono σ.subset
    obtain ⟨d, idem, o, range⟩ := exists_onto (S := σ.S ∪ σ.g '' σ.S) (m i) (h.on_D i) (c.union (c.image _)) (by have := σ.subset; gcongr)
      (σ.spare.mono fun s m => ⟨.inl m.1, fun n => n.elim m.2 fun n => Set.disjoint_left.1 σ.disjoint m.1 (Set.image_mono σ.subset n)⟩)
    have idem' : ι d * ι d = ι d := by rw [← map_mul, idem]
    have sym : σ.g • d * d = d := (ι).injective (by rw [map_mul, map_smul, mul_eq_iff (by rw [← smul_mul', idem']), Op.range_smul, range, h.symm])
    refine ⟨1 - d, ⟨by sited, σ.g • (1 - d), by simp [smul_sub, mul_sub, sub_mul, sym]⟩, fun δ p => .of_share p.le ((h.null i p).mono fun j l => ?_), ?_⟩
    · rw [← range, ← O.ker_e, ← O.ker_e i, ← Op.ker_smul, sup_comm, ← ker_mul (((O.lies_e i).image _).apart (O.lies_e j) σ.disjoint.symm), exc_range_ker_eq_norm_mul] at l
      change ‖σ.g • O.e i * O.e j - σ.g • O.e i * O.e j * ι (1 - d)‖ ≤ _
      simpa [mul_sub (_ * O.e j), O.rank_p h] using l
    · rw [← O.range_V, ← O.range_V, ← Op.range_smul, ← range_mul (((lies_emb (O.lies_V v)).image _).apart (lies_emb (O.lies_V w)) σ.disjoint.symm), ← range,
        ← sub_sub_cancel 1 (ι d), Op.range_one_sub (IsIdempotentElem.one_sub idem'), exc_range_ker_eq_norm_mul] at l
      rw [← (ι).rank_map, O.rank_p h]; simpa only [Cells.pairs, map_mul, map_sub, _root_.map_one, map_smul] using l

end Ops
end FormsAsCovers.Near.Diagonal
