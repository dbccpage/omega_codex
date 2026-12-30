import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedModule

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open Summit.Model (Tiny)
open Summit.Model.Over hiding IsOver loss thin

local notation "I" => ℕ × ℕ × ℕ

variable {P γ : Type} [Divisors P] [Fintype γ] {d : ℕ} {X : Summit.Model P d} {n₀ n : ℕ} {Y : X.Over} {R Q D : Val (X.E n₀) → ℝ} {r : ℝ}

theorem exists_tiny {α : Type} [Nonempty α] {p : I → ℝ → α → Prop} (h : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ x, p q ε x) : ∃ δ : Tiny, ∃ x : I → α, ∀ᶠ q in tripleUltrafilter, p q (δ.1 q) (x q) :=
  (Tiny.exists (p := fun q ε => ε < 1 → ∃ x, p q ε x) (by simp) fun ε z => (h ε z).mono fun _ h _ => h).imp fun δ h =>
    ((δ.2.2.eventually_lt_const one_pos).mono h).choice

theorem mul_mem_combs {B : Set Y.Ring} {s} (m : s ∈ combs B) (c) : s * Y.const c ∈ combs B :=
  (AddSubgroup.closure_le ((combs B).comap (.mulRight (Y.const c)))).2 (by
    rintro _ ⟨b, m, a, rfl⟩; exact AddSubgroup.subset_closure ⟨b, m, a * c, by rw [map_mul, ← mul_assoc]; rfl⟩) m

theorem subset_combs {B : Set Y.Ring} {s} (m : s ∈ B) : s ∈ combs B := AddSubgroup.subset_closure ⟨s, m, 1, by rw [map_one, mul_one]⟩

theorem combs_mono : Monotone (combs (Y := Y)) := fun _ _ l => AddSubgroup.closure_mono fun _ ⟨b, m, e⟩ => ⟨b, l m, e⟩

def around (B : Set Y.Ring) (y : Y.Fn) : Submodule Y.Cᵐᵒᵖ Y.Fn := Submodule.span _ (Y.fn '' B) ⊔ ideal Y.C y

theorem exists_of_around {B : Set Y.Ring} {y a} (m : a ∈ around B y) : ∃ t ∈ combs B, ‖a - Y.fn t‖ ≤ ‖y‖ := by
  obtain ⟨b, k, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
  suffices ∃ t ∈ combs B, Y.fn t = b from this.imp fun _ h => ⟨h.1, by rw [h.2, add_sub_cancel_left]; exact rank_mul_le_left ..⟩
  refine Submodule.span_induction (fun _ ⟨t, m, e⟩ => ⟨t, subset_combs m, e⟩) ⟨0, zero_mem _, map_zero _⟩
    (fun _ _ _ _ ⟨s, m, e⟩ ⟨t, n, f⟩ => ⟨s + t, add_mem m n, by rw [map_add, e, f]⟩) (fun c _ _ ⟨s, m, e⟩ => ?_) k
  obtain ⟨a, f⟩ := UltraPower.mk_surjective late c.unop
  exact ⟨_, mul_mem_combs m a, by rw [map_mul, fn_const, e, f]; rfl⟩

variable (X n₀ n) in
def onward : X.E n₀ →+ X.E n := if l : n₀ ≤ n then (X.mono l).choose else 0

theorem onward_spec (l : n₀ ≤ n) : (X.chart n₀).Maps (X.chart n) id (onward X n₀ n) ∧ ∀ p, (X.val n p).comp (onward X n₀ n) = X.val n₀ p := by
  simpa only [onward, l, dite_true] using (X.mono l).choose_spec

theorem eventually_le_chartIndex (n₀ : ℕ) : ∀ᶠ n in late, n₀ ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop n₀)

theorem near_onward (q : IsPolytope Q) : X.Near (Q ∘ X.val n₀) fun n G => Q (G.comp (onward X n₀ n)) :=
  .of_eq (fun _ => q.comp _) ((eventually_le_chartIndex n₀).mono fun _ l => funext fun p => congrArg Q ((onward_spec l).2 p))

def widen (Q : Val (X.E n₀) → ℝ) (n : ℕ) (t : ℝ) : Val (X.E n) → ℝ := (fun G => Q (G.comp (onward X n₀ n))) + t • (X.chart n).H

variable (X n₀) in
theorem vol_margin {t : ℚ} (p : 0 < t) : 0 < X.vol (((t : ℝ) • (X.chart n₀).H) ∘ X.val n₀) := (mul_pos (by positivity) (X.chart n₀).variety.vol_pos).trans_eq
  (((X.chart n₀).variety.vol_smul (X.chart n₀).polytope p.le).symm.trans (X.vol_eq ((X.chart n₀).polytope.ratCast_smul p.le)))

theorem exists_margin {W : P → ℝ} (c : IsConvex W) {ε : ℝ} (p : 0 < ε) (z : 0 < r) (Y : X.Over) :
    ∃ t : ℚ, 0 < t ∧ t ≤ r ∧ {a | Y.IsNearly ε 0 a} ∈ Y.nearby ((t : ℝ) • W) :=
  let ⟨k, h, a, b⟩ := (tendsto_inv_nat.eventually ((eventually_mem_nearby convex_zero c ((hasBasis_nearby (Y := Y) 0).mem_of_mem p)).and (Ioc_mem_nhdsGT z))).exists
  ⟨(k : ℚ)⁻¹, by simpa using a, by simpa using b, by simpa using h⟩

namespace Twist
variable (T : Twist Y) (ok : ℕ → Y.Fn → Set Y.Ring → Prop)

def Absorbs (ε : ℝ) (A : Set X.F) : Prop := ∃ (κ : Type) (x : κ → ℕ → Y.Fn), (∀ f ∈ A, ∃ k, T.ψ (T.change.hom f) = .mk late (x k)) ∧
  ∀ᶠ j in late, ∃ σ θ y B, IsSlight Y ε σ ∧ IsSlight Y ε θ ∧ ‖y‖ ≤ ε ∧ (ok j θ B ∧ ∀ c, Commute (emb Y.C Y.Fn (move T.J c)) θ) ∧ ∀ k, σ * x k j * θ ∈ around B y

def AbsorbsPads (Q : Val (X.E n₀) → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in late, ∃ t > 0, ∀ᶠ i in late, T.Absorbs ok ε ((X.chart n).variety.pad (widen Q n t) i)

variable {T ok} (h : T.AbsorbsPads ok Q) (poly : IsPolytope R) (pos : 0 < r) (le : R + r • (X.chart n₀).H ≤ Q)
include h poly pos le

theorem AbsorbsPads.eventually {s : γ → ℕ → ℕ → T.F} {a : γ → I → Y.Fn} (m : ∀ k, (fun n => UltraPower.mk late (s k n)) ∈ T.base.all.sec (R ∘ X.val n₀))
    (e : ∀ α n k, T.ψ (s α n k) = .mk late fun j => a α (n, k, j)) {ε} (p : 0 < ε) : ∀ᶠ q : I in tripleUltrafilter, ∃ x : Y.Fn × Y.Fn × Set Y.Ring × (γ → Y.Ring),
    IsSlight Y ε x.1 ∧ IsSlight Y ε x.2.1 ∧ (ok q.2.2 x.2.1 x.2.2.1 ∧ ∀ c, Commute (emb Y.C Y.Fn (move T.J c)) x.2.1) ∧
      ∀ k, x.2.2.2 k ∈ combs x.2.2.1 ∧ ‖x.1 * a k q * x.2.1 - Y.fn (x.2.2.2 k)‖ ≤ ε := by
  obtain ⟨δ, z, small, mul⟩ := exists_slight_mul Y p
  obtain ⟨u, u0, lt, near⟩ := exists_margin (X.isConvex (X.chart n₀).polytope) z pos Y
  have nonneg := (X.chart n₀).variety.H_nonneg
  refine eventually_threefoldUltrafilter.2 ?_
  filter_upwards [h δ z, T.eventually_fraction (near_onward poly) (near_onward ((X.chart n₀).polytope.ratCast_smul u0.le))
    (fun _ _ => mul_nonneg (by positivity) (nonneg _)) (vol_margin X n₀ u0) near m z] with n ⟨t, t0, h⟩ f
  refine eventually_pair_iff_eventually_eventually.2 ((f t t0).mono fun k f => ?_)
  obtain ⟨i, ⟨κ, x, rep, h⟩, τ, near, unit, f⟩ := (h.and f).exists
  have (α : γ) : ∃ b : ℕ → Y.Fn, (∀ᶠ j in late, ‖τ j * a α (n, k, j) - b j‖ ≤ δ) ∧
      ∀ j σ θ y B, (∀ c, Commute (emb Y.C Y.Fn (move T.J c)) θ) → (∀ k, σ * x k j * θ ∈ around B y) → σ * b j * θ ∈ around B y := by
    obtain ⟨β, m, l⟩ := f α
    refine (T.exists_mem (fun j => ⟨⟨{b | ∀ σ θ y B, (∀ c, Commute (emb Y.C Y.Fn (move T.J c)) θ) → (∀ k, σ * x k j * θ ∈ around B y) → σ * b * θ ∈ around B y},
        fun a b _ _ _ _ c m => by rw [mul_add, add_mul]; exact add_mem (a _ _ _ _ c m) (b _ _ _ _ c m)⟩, by simp⟩)
      (fun j b m c σ θ y B k l => by
        rw [← mul_assoc, (k c).right_comm]; exact (around B y).smul_mem (.op (move T.J c)) (m σ θ y B k l)) (fun _ m => ?_) m).imp fun b h =>
      ⟨(UltraPower.tendsto_rank late (τ * (fun j => a α (n, k, j)) - b)).eventually_le_const (by rwa [map_sub, map_mul, ← e, ← h.1]), h.2⟩
    obtain ⟨f, mem, rfl⟩ := ((X.chart n).pad_map (K := X.k) _ _ i).le m
    obtain ⟨k, e⟩ := rep f ((X.chart n).variety.pad_mono (fun G => add_le_add (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right lt (nonneg _))) (le _)) le_rfl) mem)
    exact ⟨x k, e, fun _ _ _ _ _ _ m => m k⟩
  choose b close mem using this
  filter_upwards [h, eventually_all.2 close, (UltraPower.tendsto_rank late τ).eventually_const_le (u := 1 - δ) (by simpa [isUnit_iff_rank.1 unit])]
    with j ⟨σ, θ, y, B, u, v, l, ok, m⟩ close big
  choose t m e using fun α => exists_of_around (mem α j σ θ y B ok.2 m)
  refine ⟨(σ * τ j, θ, B, t), mul u ⟨near j, big⟩, v.mono (by linarith), ok, fun α => ⟨m α, (norm_sub_le_norm_sub_add_norm_sub _ (σ * b α j * θ) _).trans ?_⟩⟩
  have : ‖σ * τ j * a α (n, k, j) * θ - σ * b α j * θ‖ ≤ δ := by
    rw [← sub_mul, mul_assoc σ, ← mul_sub]; exact (rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans (close α))
  linarith [e α]

theorem AbsorbsPads.exists_units {S : Set T.base.Ring} (f : S.Finite) (sub : S ⊆ T.base.all.sec (R ∘ X.val n₀)) :
    ∃ (τ θ : wideUnits Y) (z : I → Y.Fn) (B : I → Set Y.Ring), θ.1.1 = mk₃ z ∧ (∀ᶠ q in tripleUltrafilter, ok q.2.2 (z q) (B q)) ∧
      ∀ C : I → Set Y.Ring, (∀ᶠ q in tripleUltrafilter, B q ⊆ C q) → ∀ s ∈ combs S, ∃ t : I → Y.Ring, (∀ q, t q ∈ combs (C q)) ∧ τ.1.1 * T.ring s * θ.1.1 = Y.seq t := by
  classical
  have := f.fintype
  choose s a eq e using fun s : S => T.exists_terms s
  obtain ⟨δ, x, k⟩ := exists_tiny fun _ => h.eventually poly pos le (fun k => (eq k).symm ▸ sub k.2) e
  have slight {z : I → Y.Fn} (h : ∀ᶠ q in tripleUltrafilter, IsSlight Y (δ.1 q) (z q)) := exists_wideUnit (a := z) <|
    hasBasis_slight.tendsto_right_iff.2 fun _ p => (h.and (δ.2.2.eventually_le_const p)).mono fun _ h => h.1.mono h.2
  obtain ⟨⟨τ, u⟩, θ, v⟩ := And.intro (slight (k.mono fun _ h => h.1)) (slight (k.mono fun _ h => h.2.1))
  refine ⟨τ, θ, _, fun q => (x q).2.2.1, v, k.mono fun _ h => h.2.2.1.1, fun C l s m => ?_⟩
  induction m using AddSubgroup.closure_induction with
  | zero => exact ⟨0, fun _ => zero_mem _, by rw [map_zero, map_zero, mul_zero, zero_mul]⟩
  | neg _ _ h => obtain ⟨t, m, e⟩ := h; exact ⟨-t, fun q => neg_mem (m q), by rw [map_neg, map_neg, mul_neg, neg_mul, e]⟩
  | add _ _ _ _ h k => obtain ⟨⟨s, m, e⟩, t, n, f⟩ := And.intro h k; exact ⟨s + t, fun q => add_mem (m q) (n q), by rw [map_add, map_add, mul_add, add_mul, e, f]⟩
  | mem _ m =>
    obtain ⟨b, m, c, rfl⟩ := m
    obtain ⟨c', f⟩ := mk₃_surjective.comp (UltraPower.mk_surjective late).comp_left (UltraPower.mk late c)
    have const : T.ring (T.base.const c) = mk₃ fun q => emb Y.C Y.Fn (move T.J (.mk late (c' q))) := by rw [ring_const, ← f, Function.comp_apply, move_mk₃, emb_mk₃]; rfl
    refine ⟨fun q => (if (x q).2.2.2 ⟨b, m⟩ ∈ combs (C q) then (x q).2.2.2 ⟨b, m⟩ else 0) * Y.const (move T.J <| c' q ·),
      fun q => mul_mem_combs (by split; exacts [‹_›, zero_mem _]) _, ?_⟩
    rw [map_mul, const, show T.ring b = _ from (congrArg _ (eq ⟨b, m⟩).symm).trans (T.ring_eq (e _)), u, v, ← map_mul, ← map_mul, ← map_mul]
    refine mk₃_eq_iff.2 (squeeze_zero' (by simp) ((k.and l).mono fun q ⟨⟨_, _, ⟨_, c⟩, h⟩, l⟩ => ?_) δ.2.2)
    change ‖_ * (_ * emb Y.C Y.Fn _) * _ - Y.fn (ite _ _ _ * _)‖ ≤ _
    rw [ite_eq_left (combs_mono l (h _).1), map_mul, fn_const, ← move_mk, ← mul_assoc, (c _).right_comm, ← sub_mul]
    exact (rank_mul_le_left ..).trans (h _).2

end Twist

theorem exists_absorbing (Y : X.Over) (q : IsPolytope Q) {u : ℚ} (z : 0 < u) (le : Q + (u : ℝ) • (X.chart n₀).H ≤ D) :
    ∃ B : ℕ → Set Y.Ring, (∀ j, (B j).Finite ∧ B j ⊆ Y.all.sec (D ∘ X.val n₀)) ∧ (Twist.plain Y).AbsorbsPads (fun j θ C => θ = 1 ∧ C ⊆ B j) Q := by
  have c := X.isConvex (X.chart n₀).polytope
  have (m : ℕ) : ∀ᶠ n in late, ∃ C : ℕ → Set Y.Ring, ∃ t > 0, ∀ᶠ i in late, ((C i).Finite ∧ C i ⊆ Y.all.sec (D ∘ X.val n₀)) ∧
      ∃ σ y, IsSlight Y (1 / (m + 1)) σ ∧ ‖y‖ ≤ 1 / (m + 1) ∧ ∀ f ∈ (X.chart n).variety.pad (widen Q n t) i, σ * ground Y f ∈ around (C i) y := by
    have p : (0 : ℝ) < 1 / (m + 1) := Nat.one_div_pos_of_nat
    obtain ⟨v, v0, lt, near⟩ := exists_margin c p (Rat.cast_pos.2 z) Y
    obtain ⟨δ, δ0, h⟩ := Y.terms_cleared (X.isConvex q) (X.isConvex ((X.chart n₀).polytope.ratCast_smul v0.le)) (vol_margin X n₀ v0) p
    filter_upwards [eventually_le_chartIndex n₀] with n l
    obtain ⟨A, A0, weak⟩ := X.exists_le_weak (X.isConvex (X.chart n).polytope)
    obtain ⟨t, t0, small⟩ := exists_rat_btwn (div_pos δ0 A0)
    refine (Eventually.choice (l := late.1) (r := fun i (C : Set Y.Ring) => (C.Finite ∧ C ⊆ Y.all.sec (D ∘ X.val n₀)) ∧ ∃ σ y, IsSlight Y (1 / (m + 1)) σ ∧
      ‖y‖ ≤ 1 / (m + 1) ∧ ∀ f ∈ (X.chart n).variety.pad (widen Q n t) i, σ * ground Y f ∈ around C y) ?_).imp fun C h => ⟨t, t0, h⟩
    filter_upwards [((Y.variety n).tendsto_pad _).eventually (h n (widen Q n t) ((q.comp _).add ((X.chart n).polytope.ratCast_smul (Rat.cast_pos.1 t0).le)) fun p =>
      add_le_add (congrArg Q ((onward_spec l).2 p)).le (show t * ((X.chart n).H ∘ X.val n) p ≤ _ by
        have := X.weak_pos p; grw [le_of_abs_le (weak p), ← mul_assoc, (lt_div_iff₀ A0).1 small]))] with i h
    obtain ⟨_, ⟨σ, m, rfl⟩, -, y, big, l, h⟩ := h.fresh (((Y.variety n).finite_pad _ i).image _).countable Set.countable_empty
    have (f : (X.chart n).variety.pad (widen Q n t) i) : ∃ b ∈ Y.all.sec (D ∘ X.val n₀), ∃ w ∈ ideal Y.C y, Y.fn b + w = Y.fn σ * ground Y f := by
      obtain ⟨_, ⟨b, m, rfl⟩, e⟩ := Submodule.mem_sup.1 (h _ ⟨_, ((X.chart n).pad_map (K := X.k) _ _ i).ge ⟨f, f.2, rfl⟩, rfl⟩)
      exact ⟨b, Y.sec_le (fun _ => le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right lt ((X.chart n₀).variety.H_nonneg _))) (le _)) m, e⟩
    choose b mem e using this
    have := ((X.chart n).variety.finite_pad (widen Q n t) i).to_subtype
    exact ⟨.range b, ⟨Set.finite_range b, Set.range_subset_iff.2 mem⟩, _, y, ⟨nearby_sec (l := pure σ) (s := id) m near, big⟩, l,
      fun f m => Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨_, ⟨⟨f, m⟩, rfl⟩, rfl⟩, e ⟨f, m⟩⟩⟩
  choose C h using fun m => (this m).choice
  refine ⟨fun j => ⋃ k ∈ Set.Iic (j, j, j), ⋃ _ : (C k.1 k.2.1 k.2.2).Finite ∧ C k.1 k.2.1 k.2.2 ⊆ Y.all.sec (D ∘ X.val n₀), C k.1 k.2.1 k.2.2,
    fun j => ⟨(Set.finite_Iic _).biUnion fun _ _ => Set.finite_iUnion And.left, Set.iUnion₂_subset fun _ _ => Set.iUnion_subset And.right⟩, fun ε p => ?_⟩
  obtain ⟨m, l⟩ := exists_nat_one_div_lt p
  refine (h m).mono fun n ⟨t, t0, h⟩ => ⟨t, t0, h.mono fun i ⟨good, σ, y, a, b, h⟩ =>
    ⟨(X.chart n).variety.pad (widen Q n t) i, fun f _ => ground Y f, fun f m => ⟨⟨f, m⟩, rfl⟩, ?_⟩⟩
  filter_upwards [eventually_le_chartIndex m, eventually_le_chartIndex n, eventually_le_chartIndex i] with j u v w
  exact ⟨σ, 1, y, C m n i, a.mono l.le, ⟨Y.fn.map_one ▸ nearby_sec (l := pure 1) (s := id) (Y.all.one le_rfl) ((hasBasis_nearby 0).mem_of_mem p), by simp [p.le]⟩, b.trans l.le,
    ⟨⟨rfl, Set.subset_iUnion₂_of_subset (m, n, i) ⟨u, v, w⟩ (Set.subset_iUnion_of_subset good le_rfl)⟩, fun _ => .one_right _⟩, fun f => by rw [mul_one]; exact h f f.2⟩

theorem plain_spans {H} {M : Y.Mod H} (L : Flat fun _ => M) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M) (poly : IsPolytope R) (q : IsPolytope D)
    (pos : 0 < r) (le : R + r • (X.chart n₀).H ≤ D) : ∃ B : I → Set Y.Ring, (∀ q, (B q).Finite) ∧
      ((Twist.plain Y).ultra (n₀ := n₀) L big thick 1 fun _ => rfl).Spans (D ∘ X.val n₀) (Y.flat.all.sec (R ∘ X.val n₀)) B := by
  obtain ⟨u, z, l⟩ := exists_rat_btwn (half_pos pos)
  have nonneg G : 0 ≤ (X.chart n₀).H G := (X.chart n₀).variety.H_nonneg G
  obtain ⟨B, f, h⟩ := exists_absorbing Y (D := D) (poly.add ((X.chart n₀).polytope.ratCast_smul (Rat.cast_pos.1 z).le)) (Rat.cast_pos.1 z)
    (le.trans' fun G => by dsimp; nlinarith [nonneg G])
  refine ⟨fun q => B q.2.2, fun _ => (f _).1, (Twist.plain Y).spans L big thick 1 (X.isConvex q)
    (Y.flat.sec_le fun _ => (le_add_of_nonneg_right (mul_nonneg pos.le (nonneg _))).trans (le _)) (fun _ => (f _).2) fun {_ _ s} m => ?_⟩
  obtain ⟨τ, θ, z, C, e, ok, h⟩ := h.exists_units poly z le_rfl (Set.finite_range s) (Set.range_subset_iff.2 m)
  obtain rfl : θ = 1 := Subtype.ext (Units.ext (e.trans ((mk₃_eq_iff.2 (tendsto_const_nhds.congr' (ok.mono fun _ h => by simp [h.1]))).trans mk₃.map_one)))
  exact ⟨τ, fun k => h _ (ok.mono fun _ => And.right) _ (subset_combs ⟨k, rfl⟩)⟩

end FormsAsCovers.Summit.Transport
