import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.AlmostRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.RelationInLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.TermwiseAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix Values Summit.Near
open Summit.Model
open Summit.Model.Over hiding spread
open Weak (ample spread_mem)
open Weak.Conversion (toFlat)
open Products.Rough (ex dm Finite' ex_mono ex_triangle ex_map_le)

variable {P K α β γ : Type} [Divisors P] [OpField K] [Fintype α] [Fintype β] [Fintype γ] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y}
  {a b c : Deg H} {θ δ : ℝ}

def excessOn (σ : Matrix α γ K) (q : Matrix β γ K) : ℝ := ex (Mx.ker σ) (Mx.ker q)

theorem excessOn_eq (σ : Matrix α γ K) (q : Matrix β γ K) : excessOn σ q = Mx.rk (fromRows σ q) - Mx.rk σ := by
  rw [← dim_img_eq_rank, ← dim_img_eq_rank, Mx.img, Mx.img, ← Submodule.map_top, ← Submodule.map_top, Products.Rough.dim_map_eq_sub_dim_inf_ker, Products.Rough.dim_map_eq_sub_dim_inf_ker, excessOn, Products.Rough.ex_eq, sub_sub_sub_cancel_left,
    top_inf_eq, top_inf_eq]
  congr 2; ext v; simp [funext_iff]

theorem excessOn_map {L : Type} [OpField L] (φ : K →+* L) (σ : Matrix α γ K) (q : Matrix β γ K) : excessOn (σ.map φ) (q.map φ) = excessOn σ q := by
  simp only [excessOn_eq, ← fromRows_map, Weak.Action.rk_map]

theorem excessOn_mul {ε : Type} [Fintype ε] (σ : Matrix α γ K) (q : Matrix β γ K) (p : Matrix γ γ K) (ρ : Matrix γ ε K) :
    excessOn (σ * p) (q * p) ≤ ex (Mx.img p) (Mx.img ρ) + excessOn (σ * ρ) (q * ρ) := by
  have this {ε : Type} [Fintype ε] (ρ : Matrix γ ε K) : excessOn (σ * ρ) (q * ρ) = ex (Mx.img ρ ⊓ Mx.ker σ) (Mx.ker q) :=
    congrArg ENNReal.toReal (.trans (by congr 1 <;> ext <;> simp) (Rk.comap_comap (Mx.lin ρ) ..))
  rw [this, this]
  exact (ex_triangle ..).trans (add_le_add (ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.inf_inf ..).trans (by rw [Rk.self, add_zero]))) le_rfl)

theorem tendsto_excessOn (σ : _ → Matrix α γ K) (q : _ → Matrix β γ K) : Tendsto (fun i => excessOn (σ i) (q i)) tripleUltrafilter.1 (𝓝 (excessOn (limitMatrix σ) (limitMatrix q))) := by
  simp only [excessOn_eq, show fromRows (limitMatrix σ) (limitMatrix q) = limitMatrix fun i => fromRows (σ i) (q i) by ext (_ | _) <;> rfl]
  exact (tendsto_limitMatrix _).sub (tendsto_limitMatrix _)

open TestsBoundedBy in
theorem exists_fresh (x : α → K) {S} (c : Set.Countable S) {y : β → K} (l : ∀ i, Lies (.range odd ∪ even '' S) (y i)) :
    ∃ γ π : 𝔖, (∀ i, π • x i = od (x i)) ∧ ∀ i, π • spare γ • y i = lifted (y i) := by
  classical
  obtain ⟨T, -, few, on⟩ := (Nominal.lies x).exists_countable
  choose U sub count lies using fun i => (l i).exists_countable
  obtain ⟨γ, dis⟩ := Site.exists_disjoint c (few.preimage even.injective)
  have key (s t) (e : odd s = Values.lift (spare γ⁻¹ t)) : s = t := by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := even_or_odd t
    exacts [by simpa [-map_inv] using e.symm, by simpa [-map_inv] using e]
  obtain ⟨π, e⟩ := Site.exists_extend (few.union ((Set.countable_iUnion count).image (spare γ))) (f := fun t => if t ∈ T then odd t else Values.lift (spare γ⁻¹ t)) fun s _ t _ e => by
    dsimp only at e; split_ifs at e
    exacts [odd.injective e, key _ _ e, (key _ _ e.symm).symm, (spare γ⁻¹).injective (Values.lift.injective e)]
  refine ⟨γ, π, fun i => (move_eq odd (on.apply i) fun t m => (e t (.inl m)).trans (ite_eq_left m)).symm, fun i => (smul_smul ..).trans (move_eq _ (lies i) fun t m => ?_).symm⟩
  refine (e _ (.inr ⟨t, Set.mem_iUnion.2 ⟨i, m⟩, rfl⟩)).trans ?_
  obtain ⟨t, rfl⟩ | ⟨t, o, rfl⟩ := sub i m; · simp [-map_inv]
  simp [-map_inv, show even (γ t) ∉ T from Set.disjoint_right.1 dis ⟨t, o, rfl⟩]

variable (𝕋) in
def extend : Change Y.K Y.F 𝕋.base.flat.K 𝕋.base.flat.F := (((Change.ultra Y.K Y.F late).trans (.ultra _ _ late)).trans 𝕋.change).trans (.ultra _ _ late)

theorem extend_eq (s) : (extend 𝕋).hom (Y.change.hom s) = 𝕋.base.flat.change.hom s := congrArg (UltraPower.diag late) (𝕋.embed s)

theorem norm_spread {Z : X.Over} (c : Change Y.K Y.F Z.K Z.F) (f σ q) : ‖Z.embed (c.hom f) * Z.fn (Weak.spread c σ) - Z.fn (Weak.spread c q)‖ = ‖Y.embed f * Y.fn σ - Y.fn q‖ := by
  have e (s) : Z.fn (Weak.spread c s) = UltraPower.map late (UltraPower.map late c.hom) (Y.fn s) := (UltraPower.map_mk ..).symm
  rw [← norm_hom (UltraPower.map late (UltraPower.map late c.hom)).toRingHom]
  change _ = ‖UltraPower.map late (UltraPower.map late c.hom) _‖
  rw [map_sub, _root_.map_mul, e, e]
  congr 3; exact .trans (congrArg Z.fn (funext fun _ => (UltraPower.map_mk ..).symm)) (e fun _ => .diag late f)

variable [big : Fact (X.IsBig H)] (A : Space H 𝕋)

omit big in
theorem ev_wide {D s} (m : s ∈ Y.wideSec D) : ev s ∈ Y.wideSec D := Weak.ev_mem_wide m

theorem wide_seq {β : _ → Y.Ring} (m : ∀ q, β q ∈ Y.all.sec ↑(b - a)) : A.wide.act a b (Y.seq β) = (limitMatrix fun q => (A.R.act a b (β q)).map lifted).map regroupRingHom :=
  congrArg (Matrix.map · _) (A.ready.wideMat_seq big.out (.of_forall m))

def seen : Weak.Rows 𝕋.base.flat.C (ample H) A.n Y.wide.sec :=
  ⟨fun a b s => A.wide.act a b (ev s), fun m k => (congrArg _ (map_add ev ..)).trans (Weak.Rows.add _ (ev_wide m) (ev_wide k)),
    fun g m k => (Weak.Rows.mul _ g (ev_wide m) (ev_wide k)).trans (congrArg _ (_root_.map_mul ev ..).symm), fun _ => Weak.Rows.off _ _, Y.wide.one_mem_sub⟩

theorem seen_one : A.rows.act a a 1 = (seen A).act a a 1 := by
  change _ = A.wide.act a a (ev 1)
  rw [map_one, ← map_one Y.seq, wide_seq A (β := 1) fun _ => A.R.one a]
  exact congrArg (Matrix.map · _) (A.ready.action_one big.out le_rfl)

theorem act_spread {s} (m : s ∈ Y.all.sec ↑(b - a)) : A.rows.act a b (Weak.spread (extend 𝕋) s) = (seen A).act a b (Y.flat.fn (Weak.spread (toFlat Y) s)) := by
  have new {D s} := spread_mem (D := D) (s := s) (extend 𝕋) extend_eq
  have old {D s} m : _ ∈ Y.wide.sec D := fn_mem_wideSec (spread_mem (D := D) (s := s) (toFlat Y) (fun _ => rfl) m)
  have mem {D Q} {s : Y.Ring} (q : X.Near D Q) (m : ∀ n, s n ∈ (Y.variety n).𝒜 (Q n)) : s ∈ Y.all.sec D := (Tests.Tower.mem_sec (T := Y.tower) q).2 (.of_mem m)
  have key {D Q} {s : Y.Ring} {a b : Deg H} (q : X.Near D Q) (m : ∀ n, s n ∈ (Y.variety n).𝒜 (Q n)) (l : a.1 + D ≤ b.1) :
      A.rows.act a b (Weak.spread (extend 𝕋) s) = (seen A).act a b (Y.flat.fn (Weak.spread (toFlat Y) s)) := by
    have k := mem q m
    obtain ⟨t, rfl, lim⟩ : ∃ t : ℕ → ℕ → Y.F, (fun n => UltraPower.mk late (t n)) = s ∧ ∀ n, Tendsto (fun k => {t n k}) late ((Y.variety n).sections (Q n)) := by
      obtain ⟨t, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
      exact ⟨t, rfl, fun n => (Y.variety n).axioms.mk_mem_iff.1 (m n)⟩
    have e : Y.flat.fn (Weak.spread (toFlat Y) fun n => UltraPower.mk late (t n)) = Y.seq fun q _ => UltraPower.diag late (t q.1 q.2.1) :=
      congrArg Y.flat.fn (funext fun n => UltraPower.map_mk ..)
    exact (congrArg (Matrix.map · regroupRingHom) <| A.ready.action_eq_wide big.out (x := fun q => 𝕋.change.hom (Y.embed (t q.1 q.2.1))) (fun n => ⟨_, lim n, fun _ => Submodule.subset_span ⟨_, ⟨_, rfl, rfl⟩, rfl⟩⟩) q (new k)
      (congrArg 𝕋.base.flat.fn (funext fun n => UltraPower.map_mk ..)) (.of_forall fun _ => rfl) (e ▸ old k) l).trans (congrArg ((seen A).act a b) e.symm)
  obtain rfl | ⟨D, Q, q, l, k⟩ := id m
  · have x := A.rows.add (a := a) (b := b) (zero_mem _) (zero_mem _); have y := (seen A).add (a := a) (b := b) (zero_mem _) (zero_mem _)
    rw [add_zero, left_eq_add] at x y
    simp only [_root_.map_zero, x, y]
  obtain ⟨N, τ, n, x, y, u⟩ := exists_narrow_terms q ((Tests.Tower.mem_sec q).2 k)
  have o : τ ∈ Y.all.sec ↑(a - a) := by rw [sub_self]; exact mem n x
  obtain ⟨W, inv⟩ : ∃ W, (seen A).act a a (Y.flat.fn (Weak.spread (toFlat Y) τ)) * (seen A).act a a W = (seen A).act a a 1 := by
    obtain ⟨σ, den, β, fat, e⟩ := exists_den big.out (old (mem n x))
    replace u : IsUnit (Y.flat.fn (Weak.spread (toFlat Y) τ)) := (congrArg IsUnit (UltraPower.map_mk ..)).mp (u.map (UltraPower.map late (UltraPower.map late (toFlat Y).hom)))
    obtain ⟨w, k, inv⟩ := IsDen.exists_inv big.out ⟨fat, e ▸ u.mul den.2⟩
    exact ⟨Y.seq σ * w, by rw [(seen A).mul' (fun h _ => h) (s := Y.seq σ * w) (by simpa using! mul_mem_wideSec (den.1.mem big.out (zero_mem (convex P).Convex)) k) (old o), ← mul_assoc, e, inv]⟩
  rw [← A.rows.mul_one (new m), seen_one, ← (seen A).mul_one (old m),
    ← inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (seen A).mul' (fun h _ => h) (old o) (old m), ← key n x (add_zero _).le, A.rows.mul' (fun h _ => h) (new o) (new m),
    ← _root_.map_mul, ← _root_.map_mul, ← _root_.map_mul, key (add_zero D ▸ q.add n) y (le_sub_iff_add_le'.1 l)]

theorem rows_const (z) : A.rows.act a a (𝕋.base.flat.const z) = ev (UltraPower.mk late z) • A.rows.act a a 1 := by
  rw [Space.rows, Weak.Rows.map_act, Weak.Rows.map_act, Weak.Ready.action_const, Weak.Ready.action_one _ big.out le_rfl]
  exact Matrix.ext fun _ _ => (smul_mul' ..).trans (congrArg (· * _) (regroup_smul _).1)

omit big [Fintype α] [Fintype β] in
theorem map_values (u : Matrix α β 𝕋.base.C) : u.map (values 𝕋) = (limitMatrix fun _ => u.map od).map regroupRingHom := rfl

omit big in
theorem excessOn_lifted {f : Y.Fn} {u : Matrix α _ 𝕋.base.C} {w : Matrix β _ 𝕋.base.C}
    (h : ∀ (γ : 𝔖) ⦃σ q⦄, σ ∈ Y.all.sec ↑(a - c) → q ∈ Y.all.sec ↑(b - c) → ‖γ • f * Y.fn σ - Y.fn q‖ ≤ θ → excessOn (u * A.R.act c a σ) (w * A.R.act c b q) ≤ δ)
    {σ q} (x : σ ∈ Y.all.sec ↑(a - c)) (y : q ∈ Y.all.sec ↑(b - c)) (l : ‖ev f * Y.fn σ - Y.fn q‖ ≤ θ) :
    excessOn (u.map od * (A.R.act c a σ).map lifted) (w.map od * (A.R.act c b q).map lifted) ≤ δ := by
  obtain ⟨S, -, count, lies⟩ := (Nominal.lies ![σ, q]).exists_countable
  obtain ⟨γ, π, first, second⟩ := exists_fresh (Sum.elim (Function.uncurry u) (Function.uncurry w)) count (y := Sum.elim (Function.uncurry (A.R.act c a σ)) (Function.uncurry (A.R.act c b q)))
    (Sum.rec (fun p => A.lies x (lies.apply 0) p.1 p.2) fun p => A.lies y (lies.apply 1) p.1 p.2)
  obtain ⟨ν, (eq : ev _ = _)⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.even f
  rw [← norm_hom (MulSemiringAction.toRingHom 𝔖 _ γ), map_sub, _root_.map_mul, eq] at l
  have := h (γ * ν) (Y.hasSwaps.copy γ x) (Y.hasSwaps.copy γ y) (by
    have e (s) : Y.fn (γ • s) = γ • Y.fn s := (UltraPower.smul_mk ..).symm
    rw [mul_smul, e, e]; exact l)
  rw [← excessOn_map (MulSemiringAction.toRingHom 𝔖 _ π), A.smul γ x, A.smul γ y, Matrix.map_mul, Matrix.map_mul] at this
  refine this.trans_eq' (congrArg₂ _ (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)) <;> ext j k
  exacts [first (.inl (j, k)), second (.inl (j, k)), first (.inr (j, k)), second (.inr (j, k))]

set_option maxHeartbeats 600000 in
theorem excessOn_spread {f : Y.F} {u : Matrix α _ 𝕋.base.C} {w : Matrix β _ 𝕋.base.C}
    (h : ∀ (γ : 𝔖) ⦃c σ q⦄, σ ∈ Y.all.sec ↑(a - c) → q ∈ Y.all.sec ↑(b - c) → ‖γ • Y.embed f * Y.fn σ - Y.fn q‖ ≤ θ → excessOn (u * A.R.act c a σ) (w * A.R.act c b q) ≤ δ)
    {σ q} (g : ample H c) (x : σ ∈ Y.all.sec ↑(a - c)) (y : q ∈ Y.all.sec ↑(b - c)) (near : ‖Y.embed f * Y.fn σ - Y.fn q‖ < θ) :
    excessOn (u.map (values 𝕋) * A.rows.act c a (Weak.spread (extend 𝕋) σ)) (w.map (values 𝕋) * A.rows.act c b (Weak.spread (extend 𝕋) q)) ≤ δ := by
  have old {D s} m := ev_wide (fn_mem_wideSec (spread_mem (D := D) (s := s) (toFlat Y) (fun _ => rfl) m))
  rw [act_spread A x, act_spread A y]
  rw [← norm_spread (toFlat Y), ← norm_hom ev, map_sub, _root_.map_mul, show ev (Y.flat.embed ((toFlat Y).hom f)) = mk₃ fun _ => ev (Y.embed f) from move_mk₃ _ fun _ => Y.embed f] at near
  replace x := old x; replace y := old y
  dsimp only [seen]
  generalize ev (Y.flat.fn (Weak.spread (toFlat Y) σ)) = σ, ev (Y.flat.fn (Weak.spread (toFlat Y) q)) = q at *
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨t, p, onto⟩ := (A.ready.isThick big.out).down g pos
  obtain ⟨τ, den, all⟩ := exists_dens big.out (s := ![σ, q]) (D := ![_, _]) (Fin.forall_fin_two.2 ⟨x, y⟩)
  have exact {b : Deg H} {β} (k : Y.NearSection₂ H ↑(b - c) β) : ∃ γ, Y.seq γ = Y.seq β ∧ ∀ q, γ q ∈ Y.all.sec ↑(b - lower c t) := by
    rw [Summit.Model.Over.lower, ← sub_add]; exact Covers.exists_seq_eq_mem_sec big.out p k
  obtain ⟨ρ, e, m⟩ := exact (b := c) (β := τ) (by rw [sub_self]; exact den.fat)
  obtain ⟨⟨_, k₁, e₁⟩, _, k₂, e₂⟩ := Fin.forall_fin_two.1 all
  obtain ⟨⟨β₁, f₁, m₁⟩, β₂, f₂, m₂⟩ := And.intro (exact k₁) (exact k₂)
  replace e₁ : σ * Y.seq ρ = Y.seq β₁ := by rwa [e, f₁]
  replace e₂ : q * Y.seq ρ = Y.seq β₂ := by rwa [e, f₂]
  have narrow : c - lower c t = t • Tests.Space.polar H := sub_sub_cancel ..
  have mem : Y.seq ρ ∈ Y.wideSec ↑(c - lower c t) := NearSection₂.mem (big := big.out) (.of_forall fun δ q => Y.sec_le (le_add_of_nonneg_right (smul_nonneg (δ.2.1 q).le big.out.nonneg)) (m q))
    (narrow ▸ Divisors.smul_mem p.le H.2)
  rw [← A.wide.mul_one x, ← A.wide.mul_one y, ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_comm]
  refine (excessOn_mul _ _ _ (A.wide.act (lower c t) c (Y.seq ρ))).trans (add_le_add ?_ ?_)
  · rw [Products.Rough.ex_of_le (by rw [← A.wide.one_mul mem]; exact Mx.img_mul_le ..), dim_img_eq_rank, dim_img_eq_rank, ← map_one Y.seq, wide_seq A (β := 1) fun _ => A.R.one c, wide_seq A m]
    rw [Weak.Action.rk_map, Weak.Action.rk_map, sub_le_iff_le_add']; exact onto ρ (narrow ▸ m) (e ▸ den.unit)
  simp only [Matrix.mul_assoc, A.wide.mul g mem x, A.wide.mul g mem y, e₁, e₂, wide_seq A m₁, wide_seq A m₂]
  rw [map_values u, map_values w, ← Matrix.map_mul, ← Matrix.map_mul, excessOn_map, ← limitMatrix_mul₂, ← limitMatrix_mul₂]
  have small : ‖mk₃ ((fun _ => ev (Y.embed f)) * (Y.fn <| β₁ ·) - (Y.fn <| β₂ ·))‖ < θ := by
    rw [map_sub, _root_.map_mul]; change ‖_ * Y.seq β₁ - Y.seq β₂‖ < θ
    grw [← e₁, ← e₂, ← mul_assoc, ← sub_mul, OpField.rank_mul_le_left]; exact near
  refine le_of_tendsto (tendsto_excessOn ..) (((tendsto_mk₃ _).eventually_le_const small).mono fun i l => ?_)
  exact excessOn_lifted A (h · (c := lower c t)) (m₁ i) (m₂ i) l

end FormsAsCovers.Summit.Robustness.Compare
