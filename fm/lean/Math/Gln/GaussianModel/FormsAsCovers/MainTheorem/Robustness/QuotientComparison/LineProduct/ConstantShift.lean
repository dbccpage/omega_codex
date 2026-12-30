import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.ArcsAndSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Fractions.LimitsOfLeftFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.UltrapowerShifts

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests Set
open Transport (IsComb)
open Transport.Toeplitz (norm_synonym)
open scoped Pointwise

noncomputable section

section

variable {F : Type} [OpField F] {τ s β e e₀ e₁ x y : F}

theorem rank_add_orthogonal (i : x * x = x) (a : x * y = 0) (b : y * x = 0) : ‖x + y‖ = ‖x‖ + ‖y‖ := by
  rw [← rank_add_of_blocks (e := x) (f := x)] <;> assumption

theorem leak_norm_one_sub_mul_mul_le (u : IsUnit τ) (i : e₀ * e₀ = e₀) (a : e₁ * τ * e₀ = τ * e₀) (b : e₁ * β * e = β * e) : ‖(1 - e₀) * s * e‖ ≤ ‖τ * s - β‖ + (‖e₁‖ - ‖e₀‖) := by
  obtain ⟨τ, rfl⟩ := u
  have := rank_frobenius ((1 - e₀) * ↑τ⁻¹) e₁ (τ * e₀)
  rw [mul_assoc] at a b
  rw [mul_assoc _ e₁, a, show (1 - e₀) * ↑τ⁻¹ * (τ * e₀) = 0 by rw [mul_assoc]; simp [sub_mul, i], norm_zero] at this
  have l := rank_mul_le_right (↑τ⁻¹) (τ * e₀)
  rw [τ.inv_mul_cancel_left] at l
  rw [show (1 - e₀) * s * e = (1 - e₀) * ↑τ⁻¹ * (τ * s - β) * e + (1 - e₀) * ↑τ⁻¹ * e₁ * (β * e) by generalize 1 - e₀ = x; simp [mul_assoc, b, mul_sub, sub_mul]]
  exact norm_add_le_of_le ((rank_mul_le_left ..).trans (rank_mul_le_right ..)) ((rank_mul_le_left ..).trans (by linarith))

theorem mk₂_surjective : Function.Surjective (mk₂ (R := F)) := (UltraPower.mk_surjective late).forall.2 <| (UltraPower.mk_surjective late).comp_left.forall.2 fun a =>
  ⟨fun q => a q.1 q.2, rfl⟩

end

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} (Y : X.Over)

local notation "𝐑" => Line.rational Y.K Y.F ℚ

structure ShiftRepresentation where
  op : AddChar ℚ Y.K
  diag : (ℚ → ℚ) →+* Y.K
  shift (t f) : op t * diag f = diag (fun q => f (q - t)) * op t
  ψ : (𝐑).G →+* Y.F
  norm (z) : ‖ψ z‖ = ‖z‖
  old (s) : ψ (emb Y.F _ s) = ev s
  new (t) : ψ ((𝐑).x t) = od (emb Y.K Y.F (op t))

theorem exists_of_shifts (S : Transport.Shifts Y.K ℚ) : ∃ T : ShiftRepresentation Y.power, T.op = S.char :=
  let ⟨ψ, a, b, c⟩ := S.exists_hom (Line.rational Y.power.K Y.power.F ℚ)
  ⟨⟨S.char, (UltraPower.mk late).comp (RingHom.pi fun j => (S.κ j).comp ((Matrix.diagonalRingHom ..).comp (RingHom.pi fun q => Pi.evalRingHom _ q.1))), fun t f =>
    (map_mul (UltraPower.mk late) ..).symm.trans (.trans (congrArg _ (funext fun j => (map_mul (S.κ j) ..).symm.trans (.trans (congrArg _ (by
      ext x y; by_cases e : t + y = x <;> simp [Transport.Toeplitz.slide, e]; simp [← e])) (map_mul (S.κ j) ..)))) (map_mul (UltraPower.mk late) ..)), ψ, a, b, c⟩, rfl⟩

instance nonempty_exists_shift_rep : Nonempty (ShiftRepresentation Y.power) := (exists_of_shifts Y (Classical.arbitrary _)).nonempty

instance : Nonempty (ShiftRepresentation Y.flat) := nonempty_exists_shift_rep Y.full

namespace ShiftRepresentation

variable {Y} (T : ShiftRepresentation Y) (L : ℕ+) {A B : Set ℚ} {v w : ℝ × ℝ} {D : P × ℝ → ℝ} {ε : ℝ}

def cut (A : Set ℚ) : Y.K := T.diag (A.indicator 1)

theorem cut_mul : T.cut A * T.cut B = T.cut (A ∩ B) := by simp only [cut, inter_indicator_one, map_mul]

theorem op_cut (t) : T.op t * T.cut A = T.cut ((· - t) ⁻¹' A) * T.op t := T.shift ..

theorem norm_cut : ‖T.cut (arc L w)‖ = width L w := .trans (IsMean.arc_eq (μ := (‖T.cut ·‖)) ⟨fun _ => norm_nonneg _, fun {A B} k => by
  rw [← rank_add_orthogonal (by simp [cut_mul]) (by rw [cut_mul, k.inter_eq, cut, indicator_empty', map_zero]) (by rw [cut_mul, k.symm.inter_eq, cut, indicator_empty', map_zero]),
    cut, indicator_union_of_disjoint k]
  exact congrArg _ (map_add T.diag ..), fun t A => by rw [← rank_mul_unit (T.op.val_isUnit t), ← op_cut, rank_unit_mul (T.op.val_isUnit t)]⟩) (by simp [cut])

def proj (w : ℝ × ℝ) : Y.F := od (emb Y.K Y.F (T.cut (arc L w)))

@[simp] theorem norm_proj : ‖T.proj L w‖ = width L w := by simp [proj, norm_cut]

theorem proj_mul (l : v ≤ w) : T.proj L w * T.proj L v = T.proj L v := by simp only [proj, ← map_mul, cut_mul, inter_eq_right.2 (arc_mono l)]

variable (Y) in
def levels (v : ℝ × ℝ) (N : Set Y.F) : Set (𝐑).G := {a | ∃ t : ℚ, (-(t : ℝ), (t : ℝ)) ≤ v ∧ ∃ b ∈ N, (𝐑).x t * emb Y.F _ b = a}

theorem moves {N a} (h : IsComb Y.K (levels Y v N) a) (w) : T.proj L (w + v) * T.ψ a * T.proj L w = T.ψ a * T.proj L w := by
  have comm (s w) : ev s * T.proj L w = T.proj L w * ev s := commute_evenEmbedding_oddEmbedding ..
  obtain ⟨c, a, m, rfl⟩ := h
  suffices T.proj L (w + v) * T.ψ a * T.proj L w = T.ψ a * T.proj L w by
    rw [map_mul, ← (𝐑).const, T.old, ← mul_assoc, ← comm]; simp only [mul_assoc] at this ⊢; rw [this]
  have right {a} s (h : T.proj L (w + v) * T.ψ a * T.proj L w = T.ψ a * T.proj L w) :
      T.proj L (w + v) * T.ψ (a * emb Y.F _ s) * T.proj L w = T.ψ (a * emb Y.F _ s) * T.proj L w := by
    simpa only [map_mul, T.old, mul_assoc, comm] using congrArg (· * ev s) h
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨t, l, b, -, rfl⟩ := h
    have e : T.ψ ((𝐑).x t) * T.proj L w = T.proj L (w + (-(t : ℝ), (t : ℝ))) * T.ψ ((𝐑).x t) := by simp only [T.new, proj, ← map_mul, op_cut, arc_shift]
    exact right b (by rw [mul_assoc, e, ← mul_assoc, T.proj_mul L (add_le_add le_rfl l)])
  | zero => simp
  | add _ _ _ _ h k => simp only [map_add, mul_add, add_mul, h, k]
  | smul c _ _ h => have := right (emb Y.K Y.F c.unop) h; rwa [(𝐑).const] at this

theorem isComb {N a} (f : N.Finite) (h : IsComb Y.K (levels Y v N) a) : IsComb Y.K N (T.ψ a) := by
  obtain ⟨c, a, m, rfl⟩ := h
  obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.even f.countable
  obtain ⟨θ, h⟩ := Transport.exists_swap_span (K := Y.K) g f
  have const (c) : T.ψ (emb Y.K (𝐑).G c) = emb Y.K Y.F (ev c) := by rw [← (𝐑).const, T.old, map_ev]
  refine ⟨ev c * ↑θ⁻¹, _, h (T.ψ a) ?_, by rw [← mul_assoc, ← map_mul, θ.inv_mul_cancel_right, map_mul, const]⟩
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨t, -, b, m, rfl⟩ := h
    rw [((𝐑).commute t _).eq, map_mul, T.old, T.new, ← map_oddEmbedding]
    exact Submodule.smul_mem _ (MulOpposite.op (od (T.op t))) (Submodule.subset_span ⟨b, m, (e b m).symm⟩)
  | zero => simp
  | add _ _ _ _ h k => simpa using add_mem h k
  | smul c a _ h => exact mem_of_eq_of_mem ((map_mul T.ψ a _).trans (congrArg _ (const c.unop))) (Submodule.smul_mem _ (MulOpposite.op (ev c.unop)) h)

theorem pad_subset {Q : Val (X.line.E n) → ℝ} (s : HasSlopes D w) (l : ∀ x, Q (X.line.val n x) - D x ≤ ε * X.line.weak x) (i) :
    (Y.line.variety n).pad Q i ⊆ levels Y (w + ε • 1) ((Y.variety n).pad (fun G => Q (G.comp (.fst _ ℚ))) i) := by
  rintro _ ⟨_, ⟨φ, ⟨g, m⟩, rfl⟩, _, ⟨_, ⟨b, k, rfl⟩, rfl⟩, rfl⟩
  refine ⟨φ.2, HasSlopes.le (u := (X.lineVal n · φ)) (.of_eq (X.val n · φ.1) (by simp [mul_comm])) (s.add (.smul (u := X.line.weak) (.of_eq X.weak fun p υ z => by simp [abs_of_pos z]) ε))
    fun x => (m _).trans (sub_le_iff_le_add'.1 (l x)), _, ⟨_, ⟨φ.1, ⟨g.1, fun G => m (G.comp (.fst _ ℚ))⟩, rfl⟩, _, ⟨b, k, rfl⟩, rfl⟩, ?_⟩
  let c := (Line.rational X.k X.F ℚ).lift 𝐑 Y.change
  change (𝐑).x φ.2 * emb Y.F _ (Y.change.hom ((X.chart n).x φ.1) * Y.change.hom b) = c.hom (Line.Rational.x _ φ.2 * emb X.F _ ((X.chart n).x φ.1)) * c.hom (emb X.F _ b)
  simp [c, mul_assoc]

theorem eventually_terms (c : IsConvex D) (k : HasSlopes D w) {s : ℕ → ℕ → (𝐑).G} (m : (fun n => UltraPower.mk late (s n)) ∈ Y.line.all.sec D) (p : 0 < ε) :
    ∀ᶠ n in late, ∃ N Q, AreNear X (D ⟨·, 0⟩) ε n N Q ∧ ∀ᶠ k in late, ∀ᶠ i in late, ∃ τ β, IsLeft ((X.chart n).map Y.change) N Q i ε (T.ψ (s n k)) τ β ∧ ∀ v,
      T.proj L (v + ε • 1) * τ * T.proj L v = τ * T.proj L v ∧ T.proj L (v + (w + ε • 1)) * β * T.proj L v = β * T.proj L v := by
  filter_upwards [eventually_isLeft (Y := Y.line) c m p] with n ⟨N, Q, a, h⟩
  have e p : X.line.val n (p, 0) = (X.val n p).comp (.fst _ ℚ) := AddMonoidHom.ext fun φ => show X.lineVal n (p, 0) φ = X.val n p φ.1 by simp
  refine ⟨fun G => N (G.comp (.fst _ ℚ)), fun G => Q (G.comp (.fst _ ℚ)), ⟨⟨a.1.1.comp _, a.1.2.comp _⟩, fun _ => a.2 _, fun p => by simpa [e] using a.den (p, 0),
    fun p => by simpa [e] using a.num (p, 0)⟩, h.mono fun _ h => h.mono fun i ⟨τ, β, f⟩ => ?_⟩
  have mono {S S' : Set (𝐑).G} {a} (h : IsComb Y.K S a) (l : S ⊆ S') : IsComb Y.K S' a := h.imp fun _ => .imp fun _ => .imp_left (Submodule.span_mono l ·)
  have x : IsComb Y.K (levels Y (ε • 1) ((Y.variety n).pad (fun G => N (G.comp (.fst _ ℚ))) i ∪ 1)) τ := mono f.den <| union_subset
    ((pad_subset (D := 0) (w := 0) (.of_eq 0 (by simp)) (fun x => by simpa using le_of_abs_le (a.den x)) i).trans fun _ => .imp fun _ => .imp (·.trans (zero_add _).le) (.imp fun _ => .imp_left .inl))
    (singleton_subset_iff.2 ⟨0, by simp [Prod.le_def, p.le], 1, .inr rfl, by simp⟩)
  have y := mono f.num (pad_subset k (le_of_abs_le <| a.num ·) i)
  exact ⟨_, _, ⟨T.isComb ((Pads.finite_pad ..).union finite_one) x, T.isComb (Pads.finite_pad ..) y, f.unit.map T.ψ, by rw [← map_mul, ← map_sub, T.norm]; exact f.near⟩,
    fun v => ⟨T.moves L x v, T.moves L y v⟩⟩

theorem exists_fn : ∃ Ψ : Y.line.Fn →+* Y.Fn, ∀ a, Ψ (mk₂ a) = mk₂ (T.ψ <| a ·) :=
  ⟨_, RingHom.liftOfRightInverse_comp_apply (mk₂ (R := Y.line.F)) _ (Function.rightInverse_surjInv mk₂_surjective) ⟨mk₂.comp (T.ψ.compLeft _), fun a (z : _ = _) =>
    norm_eq_zero.1 (tendsto_nhds_unique (tendsto_mk₂ _) (by simpa [z, T.norm] using tendsto_mk₂ a))⟩⟩

def fn : Y.line.Fn →+* Y.Fn := T.exists_fn.choose

theorem fn_mk₂ (a) : T.fn (mk₂ a) = mk₂ (T.ψ <| a ·) := T.exists_fn.choose_spec a

@[simp] theorem norm_fn : ∀ f, ‖T.fn f‖ = ‖f‖ := mk₂_surjective.forall.2 fun a => T.fn_mk₂ a ▸ tendsto_nhds_unique (tendsto_mk₂ _) (by simpa [T.norm] using tendsto_mk₂ a)

theorem fn_embed (f) : T.fn (Y.line.embed f) = Y.embed (T.ψ f) := T.fn_mk₂ fun _ => f

theorem fn_ultraPower_map_emb (s : Y.Ring) : T.fn (Y.line.fn fun n => UltraPower.map late (emb Y.F (𝐑).G) (s n)) = ev (Y.fn s) := by
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  simpa only [mk₂_apply, T.old, ev_mk, Function.comp_def, UltraPower.map_mk] using T.fn_mk₂ fun q => emb Y.F _ (s q.1 q.2)

theorem fn_const (c) : T.fn (Y.line.fn (Y.line.const c)) = ev (Y.fn (Y.const c)) := .trans (congrArg (T.fn <| Y.line.fn ·) (funext fun n => by
  obtain ⟨a, e⟩ := UltraPower.mk_surjective late (c n)
  change emb _ (UltraPower Y.line.F late) (c n) = UltraPower.map late _ (emb (UltraPower Y.K late) (UltraPower Y.F late) (c n))
  simp only [← e, emb_mk, UltraPower.map_mk, Function.comp_def, (𝐑).const])) (T.fn_ultraPower_map_emb _)

variable {s : Y.line.Ring} (m : s ∈ Y.line.all.sec D)
include m

theorem fn_mem : T.fn (Y.line.fn s) ∈ Y.secs (D ⟨·, 0⟩) := by
  obtain rfl | ⟨U, Q, q, l, m⟩ := m; simp
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  obtain ⟨t, k, e⟩ := fn_mem_sections_of_isLeft (Line.isConvex_middle q.1) fun ε p => (T.eventually_terms 1 q.1 (hasSlopes_of_convex q.1) ((Tower.mem_sec q).2 m) p).mono fun _ =>
    .imp fun _ => .imp fun _ => .imp_right (·.mono fun _ h => h.mono fun _ ⟨τ, β, h, _⟩ => ⟨τ, β, h⟩)
  exact ⟨t, Y.sec_le (fun _ => l _) k, e.trans (T.fn_mk₂ fun q => s q.1 q.2).symm⟩

theorem fn_moves (k : HasSlopes D w) (v) : Y.embed (T.proj L (v + w)) * T.fn (Y.line.fn s) * Y.embed (T.proj L v) = T.fn (Y.line.fn s) * Y.embed (T.proj L v) := by
  obtain rfl | ⟨U, Q, q, l, m⟩ := m; simp
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  have h := hasSlopes_of_convex q.1
  generalize (-Line.lo U, Line.hi U) = u at h
  suffices mk₂ ((1 - fun _ => T.proj L (v + u)) * (fun q => T.ψ (s q.1 q.2)) * fun _ => T.proj L v) = 0 by
    rw [map_mul, map_mul, map_sub, map_one, ← T.fn_mk₂ fun q => s q.1 q.2, mul_assoc, sub_mul, one_mul, sub_eq_zero] at this
    rw [mul_assoc]
    refine (congrArg _ this).trans (.trans ?_ this.symm)
    rw [← mul_assoc]; exact congrArg (· * _) ((map_mul Y.embed ..).symm.trans (congrArg _ (T.proj_mul L (add_le_add le_rfl (h.le k l)))))
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ p => ?_)
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt p (1 + 2 / L)
  refine le_of_tendsto (tendsto_mk₂ _) (eventually_pair_iff_eventually_eventually.2 ((T.eventually_terms L q.1 h ((Tower.mem_sec q).2 m) p).mono fun n ⟨_, _, _, h⟩ => h.mono fun j h => ?_))
  obtain ⟨_, τ, β, f, e⟩ := h.exists
  refine (leak_norm_one_sub_mul_mul_le f.unit (T.proj_mul L le_rfl) (e (v + u)).1 (add_assoc v u _ ▸ (e v).2)).trans ?_
  have := width_le (L := L) (v := v + u + ε • 1) (w := v + u)
  rw [show (v + u + ε • 1).1 + (v + u + ε • 1).2 - ((v + u).1 + (v + u).2) = 2 * ε by simp; ring, abs_of_pos (by positivity)] at this
  rw [norm_proj, norm_proj]; linear_combination this + f.near + lt

end ShiftRepresentation

end

end FormsAsCovers.Summit.Robustness.Link
