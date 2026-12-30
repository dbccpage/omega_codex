import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Denominators

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix

local notation "I" => ℕ × ℕ × ℕ

variable {P K α γ : Type} [Divisors P] [OpField K] [Fintype α] [Fintype γ] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {n : Deg H → ℕ} {a b c : Deg H}
  {D : P → ℝ} {β ρ : I → Y.Ring} {s t : Y.flat.Fn} {θ : ℝ}

local notation "𝐡" => Tests.Space.polar H

variable (Y) in
def terms (D : P → ℝ) : AddSubgroup (I → Y.Ring) := ⟨⟨⟨{s | ∀ q, s q ∈ Y.all.sec D}, fun a b q => add_mem (a q) (b q)⟩, fun _ => zero_mem _⟩, fun a q => neg_mem (a q)⟩

theorem exact_mul (m : β ∈ terms Y ↑(b - a)) (k : ρ ∈ terms Y ↑(c - b)) : ρ * β ∈ terms Y ↑(c - a) := fun q => Y.all.mul_mem_sub (m q) (k q)

theorem exists_exact (m : ∀ᶠ q in tripleUltrafilter, β q ∈ Y.all.sec D) : ∃ ρ ∈ terms Y D, (∀ᶠ q in tripleUltrafilter, ρ q = β q) ∧ Y.seq ρ = Y.seq β :=
  let ⟨γ, k⟩ := (m.mono fun q m => show ∃ s : Y.all.sec D, s = β q from ⟨⟨_, m⟩, rfl⟩).choice
  ⟨(γ ·), (γ · |>.2), k, mk₃_eq_iff.2 (tendsto_const_nhds.congr' (k.mono fun _ e => by simp [e]))⟩

theorem exists_limit {x : ℕ → Matrix α γ K} (h : ∀ k l, Mx.rk (x k - x l) ≤ 1 / (k + 1) + 1 / (l + 1)) : ∃ y, Tendsto (fun k => Mx.rk (y - x k)) atTop (𝓝 0) := by
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose y lim using fun i j => cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := (x · i j)) _ (fun k l o =>
    (dist_eq_norm ..).trans_le ((Mx.rkOf_le_rk (x k - x l) i j).trans ((h k l).trans (by gcongr)))) (add_zero (0 : ℝ) ▸ t.add t)
  exact ⟨.of y, squeeze_zero (fun _ => Mx.rk_nonneg _) (fun _ => Mx.rk_le_sum _) (by
    simpa using tendsto_finsetSum .univ fun i _ => tendsto_finsetSum .univ fun j _ => ((lim i j).const_sub (y i j)).norm)⟩

namespace Rows
variable (Z : Rows K G n (terms Y))

structure IsThick : Prop where
  null {a b : Deg H} {β : I → Y.Ring} : β ∈ terms Y ↑(b - a) → Y.seq β = 0 → Z.act a b β = 0
  up {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∃ θ > (0 : ℝ), ∀ τ ∈ terms Y ↑(θ • 𝐡), IsUnit (Y.seq τ) → Z.dim a ≤ Mx.rk (Z.act a (a + θ • 𝐡) τ) + ε
  down {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∃ θ > (0 : ℝ), ∀ τ ∈ terms Y ↑(θ • 𝐡), IsUnit (Y.seq τ) → Z.dim a ≤ Mx.rk (Z.act (Over.lower a θ) a τ) + ε

structure Solves (ε : ℝ) (a b : Deg H) (s : Y.flat.Fn) (x : Matrix (Fin (n b)) (Fin (n a)) K) : Prop where
  one : Z.act b b 1 * x = x
  le {c : Deg H} {ρ β : I → Y.Ring} : ρ ∈ terms Y ↑(c - b) → β ∈ terms Y ↑(c - a) → Y.seq ρ * s = Y.seq β → Mx.rk (Z.act b c ρ * x - Z.act a c β) ≤ ε

variable {Z} {x : Matrix (Fin (n b)) (Fin (n a)) K}

theorem Solves.eq (h : Z.Solves 0 a b s x) (m : ρ ∈ terms Y ↑(c - b)) (k : β ∈ terms Y ↑(c - a)) (e : Y.seq ρ * s = Y.seq β) : Z.act b c ρ * x = Z.act a c β :=
  sub_eq_zero.1 (Mx.rk_eq_zero.1 ((h.le m k e).antisymm (Mx.rk_nonneg _)))

variable (big : X.IsBig H)
include big

theorem exists_left (m : s ∈ Y.wideSec ↑(b - a)) (p : 0 < θ) (e : c = b + θ • 𝐡) : ∃ ρ ∈ terms Y ↑(c - b), ∃ β ∈ terms Y ↑(c - a), IsUnit (Y.seq ρ) ∧ Y.seq ρ * s = Y.seq β :=
  let ⟨ρ, β, x, y, h⟩ := Free.exists_left (big.smul p).convex (big.smul p).pos m
  ⟨ρ, by rwa [e, add_sub_cancel_left], β, by rwa [e, add_sub_right_comm], h⟩

namespace IsThick
variable (h : Z.IsThick)
include h

omit big in
theorem rk_le (g : G b) {y : Matrix (Fin (n b)) α K} {r : ℝ} (fix : Z.act b b 1 * y = y)
    (k : ∀ θ > (0 : ℝ), ∃ ρ ∈ terms Y ↑(b + θ • 𝐡 - b), IsUnit (Y.seq ρ) ∧ Mx.rk (Z.act b (b + θ • 𝐡) ρ * y) ≤ r) : Mx.rk y ≤ r := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨θ, p, l⟩ := h.up g p
  obtain ⟨ρ, m, u, k⟩ := k θ p
  have := rk_frobenius (Z.act b (b + θ • 𝐡) ρ) (Z.act b b 1) y
  rw [fix, Z.mul_one m, ← dim] at this
  linarith [l ρ (by rwa [add_sub_cancel_left] at m) u]

omit big in
theorem eq (g : G b) {y z : Matrix (Fin (n b)) α K} (p : Z.act b b 1 * y = y) (q : Z.act b b 1 * z = z)
    (k : ∀ θ > (0 : ℝ), ∃ ρ ∈ terms Y ↑(b + θ • 𝐡 - b), IsUnit (Y.seq ρ) ∧ Z.act b (b + θ • 𝐡) ρ * y = Z.act b _ ρ * z) : y = z :=
  sub_eq_zero.1 <| Mx.rk_eq_zero.1 <| le_antisymm (h.rk_le g (by rw [Matrix.mul_sub, p, q]) fun θ z =>
    (k θ z).imp fun _ => .imp_right (.imp_right fun e => by rw [Matrix.mul_sub, e, sub_self, Mx.rk_zero])) (Mx.rk_nonneg _)

theorem exists_near (g : G a) (gb : G b) (m : s ∈ Y.wideSec ↑(b - a)) {ε : ℝ} (p : 0 < ε) : ∃ x, Z.Solves ε a b s x := by
  obtain ⟨θ, p, l⟩ := h.down g p
  obtain ⟨τ₀, den, γ₀, fat, e⟩ := exists_den big m
  have cut {D β} (f : Y.NearSection₂ H D β) : ∃ ρ ∈ terms Y (D + θ • H.1), (∀ᶠ q in tripleUltrafilter, ρ q = β q) ∧ Y.seq ρ = Y.seq β := let ⟨δ, m⟩ := Eventually.exists f
    exists_exact ((δ.2.2.eventually_le_const p).mono fun q l => Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)) (m q))
  obtain ⟨⟨τ, mτ, -, eτ⟩, γ, mγ, -, eγ⟩ := And.intro (cut den.1) (cut fat)
  rw [zero_add] at mτ; rw [← sub_lower] at mγ
  specialize l τ mτ (eτ ▸ den.2)
  replace mτ : τ ∈ terms Y ↑(a - Over.lower a θ) := by rwa [sub_sub_cancel]
  obtain ⟨W, reg, -⟩ := Mx.regular (Z.act (Over.lower a θ) a τ)
  refine ⟨Z.act (Over.lower a θ) b γ * (W * Z.act a a 1), by rw [← Matrix.mul_assoc, Z.one_mul mγ], fun {c ρ β} x y k => ?_⟩
  have same := h.null (sub_mem (exact_mul mγ x) (exact_mul mτ y)) (by rw [map_sub, _root_.map_mul, _root_.map_mul, eτ, eγ, ← e, ← k, mul_assoc, sub_self])
  rw [Z.sub (exact_mul mγ x) (exact_mul mτ y), sub_eq_zero, ← Z.mul g mτ y, ← Z.mul' (fun _ _ => gb) mγ x] at same
  have := rk_frobenius (Z.act (Over.lower a θ) a τ * W - 1) (Z.act a a 1) (Z.act (Over.lower a θ) a τ)
  rw [Matrix.mul_assoc, Z.one_mul mτ, Matrix.sub_mul _ _ (Z.act _ a τ), reg, Matrix.one_mul, sub_self, Mx.rk_zero, ← dim] at this
  refine le_trans (le_of_eq (congrArg _ ?_)) ((Mx.rk_mul_le_right (Z.act a c β) ((Z.act (Over.lower a θ) a τ * W - 1) * Z.act a a 1)).trans (by linarith))
  simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, same, Matrix.one_mul, Z.mul_one y]

theorem exists_solves (g : G a) (g' : G b) (m : s ∈ Y.wideSec ↑(b - a)) : ∃ x, Z.Solves 0 a b s x := by
  choose x k using fun l : ℕ => h.exists_near big g g' m l.one_div_pos_of_nat
  obtain ⟨y, t⟩ := exists_limit (x := x) fun i j => h.rk_le g' (by rw [Matrix.mul_sub, (k i).1, (k j).1]) fun θ p => by
    obtain ⟨ρ, u, β, v, unit, e⟩ := exists_left big m p rfl
    refine ⟨ρ, u, unit, le_trans ?_ (add_le_add ((k i).2 u v e) (Mx.rk_neg.trans_le ((k j).2 u v e)))⟩
    grw [← Mx.rk_add_le, ← sub_eq_add_neg, sub_sub_sub_cancel_right, Matrix.mul_sub]
  refine ⟨Z.act b b 1 * y, by rw [← Matrix.mul_assoc, Z.one_mul (Z.one b)], fun {c ρ β} u v e =>
    ge_of_tendsto' (add_zero (0 : ℝ) ▸ t.add tendsto_one_div_add_atTop_nhds_zero_nat) fun i => ?_⟩
  grw [← (k i).2 u v e, ← Mx.rk_mul_le_right (Z.act b c ρ) (y - x i), ← Mx.rk_add_le, Matrix.mul_sub, sub_add_sub_cancel, ← Matrix.mul_assoc, Z.mul_one u]

theorem exists_solving : ∃ W : Rows K G n Y.wideSec, ∀ {a b : Deg H} {s}, G a → G b → s ∈ Y.wideSec ↑(b - a) → Z.Solves 0 a b s (W.act a b s) := by
  have half (b : Deg H) (θ : ℝ) : b + θ • 𝐡 = b + (θ / 2) • 𝐡 + (θ / 2) • 𝐡 := by module
  refine exists_of Y.wide.one_mem_sub (Z.Solves 0) (h.exists_solves big) (fun {a b s t x y z} g g' m o p q r => h.eq g' r.1 (by rw [Matrix.mul_add, p.1, q.1]) fun θ pos => ?_)
    fun {a b c s t x y} _ _ g m o p q => ⟨Y.wide.mul_mem_sub m o, fun z r => h.eq g (by rw [← Matrix.mul_assoc, q.1]) r.1 fun θ pos => ?_⟩
  all_goals obtain ⟨ρ, u, β, v, unit, e⟩ := exists_left big o (half_pos pos) rfl
  all_goals have wide := Free.seq_mem u (by rw [add_sub_cancel_left]; exact (big.smul (half_pos pos)).convex)
  · obtain ⟨σ, u', γ, v', unit', f⟩ := exists_left big (Y.wide.mul_mem_sub m wide) (half_pos pos) (half b θ)
    replace e : Y.seq (σ * ρ) * t = Y.seq (σ * β) := by rw [_root_.map_mul, _root_.map_mul, mul_assoc, e]
    rw [← mul_assoc, ← _root_.map_mul] at f
    have w := exact_mul u u'; replace v := exact_mul v u'
    exact ⟨_, w, _root_.map_mul Y.seq .. ▸ unit'.mul unit, by rw [Matrix.mul_add, p.eq w v' f, q.eq w v e, r.eq w (add_mem v' v) (by rw [mul_add, e, f, map_add]), Z.add v' v]⟩
  obtain ⟨σ, u', γ, v', unit', f⟩ := exists_left big (Y.wide.mul_mem_sub (Y.wide.mul_mem_sub m o) wide) (half_pos pos) (half c θ)
  replace e : Y.seq (σ * ρ) * t = Y.seq (σ * β) := by rw [_root_.map_mul, _root_.map_mul, mul_assoc, e]
  rw [← mul_assoc, ← _root_.map_mul] at f
  have w := exact_mul u u'; replace v := exact_mul v u'
  exact ⟨_, w, _root_.map_mul Y.seq .. ▸ unit'.mul unit, by rw [← Matrix.mul_assoc, q.eq w v e, r.eq w v' f, p.eq v v' (by rw [← e, mul_assoc, f])]⟩

theorem exists_wide : ∃ W : Rows K G n Y.wideSec, ∀ {a b : Deg H} {β}, β ∈ terms Y ↑(b - a) → W.act a b (Y.seq β) = Z.act a b β := by
  obtain ⟨W, k⟩ := h.exists_solving big
  have this (a b : Deg H) (s : Y.flat.Fn) : ∃ x, (s ∈ Y.wideSec ↑(b - a) → x = W.act a b s) ∧ (¬(G a ∧ G b) → x = 0) ∧ ∀ β ∈ terms Y ↑(b - a), s = Y.seq β → x = Z.act a b β := by
    by_cases g : G a ∧ G b; swap; exact ⟨0, fun _ => (W.off _ g).symm, fun _ => rfl, fun _ _ _ => (Z.off _ g).symm⟩
    by_cases w : s ∈ Y.wideSec ↑(b - a)
    · exact ⟨_, fun _ => rfl, (absurd g ·), fun β m e => (k g.1 g.2 w).1.symm.trans ((k g.1 g.2 w).eq (Z.one b) m (by rw [map_one, _root_.one_mul, e]))⟩
    obtain ⟨γ, o, rfl⟩ | no := em (∃ β ∈ terms Y ↑(b - a), s = Y.seq β)
    exacts [⟨Z.act a b γ, (absurd · w), (absurd g ·), fun β m e => sub_eq_zero.1 ((Z.sub o m).symm.trans (h.null (sub_mem o m) (by rw [map_sub, e, sub_self])))⟩,
      ⟨0, (absurd · w), fun _ => rfl, fun β m e => (no ⟨β, m, e⟩).elim⟩]
  choose x e off val using this
  exact ⟨⟨x, fun m o => by rw [e _ _ _ m, e _ _ _ o, e _ _ _ (add_mem m o), W.add m o], fun g m o => by rw [e _ _ _ m, e _ _ _ o, e _ _ _ (Y.wide.mul_mem_sub m o), W.mul g m o],
    off _ _, W.one⟩, fun m => val _ _ _ _ m rfl⟩

end IsThick

end Rows

end FormsAsCovers.Summit.Weak
