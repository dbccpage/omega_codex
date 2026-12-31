import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.CommonRegularSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit
open GaussianFoundations Grand Grand.Limit Filter Topology Set
open FormsAsCovers.Cover.Model (Special)

variable {L : Lin} [World L] [Arith L] {n d d₀ o : ℕ} [HasField n] [NeZero n] {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Fintype α] [Fintype ι] {𝓖 : Grand.Setting L n}
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Special n) → P → P} {u v : P → ℝ}

namespace Diagonal.True.Footed
variable (R : Footed 𝓖 X turn)

def IsCharted (u : P → ℝ) : Prop := ∀ᶠ m in atTop, ∃ Q, IsPolytope Q ∧ ∀ p, Q ((X.val m p).comp (R.map.exp m)) = u p

structure IsInner (u : P → ℝ) : Prop where
  comes : R.Comes u
  near : ∀ ε > 0, ∃ v, R.IsCharted v ∧ ∀ p, v p - ε * R.size p ≤ u p ∧ u p ≤ v p + ε * X.weak p

theorem isCharted {m Q} (q : IsPolytope Q) : R.IsCharted (R.pull (Q ∘ R.model.val m)) := (eventually_ge_atTop m).mono fun _ l =>
  let ⟨f, _, e⟩ := R.model.mono l
  ⟨_, q.comp f, fun p => (R.map.polytope_val (q.comp f) p).trans (congrArg (R.pull · p) (funext fun x => congrArg Q (e x)))⟩

namespace IsInner
variable {R}

theorem of_limit (h : ∀ ε > 0, ∃ v, R.IsInner v ∧ ∀ p, |u p - v p| ≤ ε * R.size p) : R.IsInner u := ⟨.of_limit fun ε z => (h ε z).imp fun _ => .imp_left comes, fun ε z => by
  obtain ⟨C, C0, weak⟩ := R.map.weak
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (C + 2)
  obtain ⟨v, k, l⟩ := h δ pos
  refine (k.near δ pos).imp fun w => .imp_right fun i p => ?_
  have a : R.size p ≤ C * X.weak p := (R.map.isPull.monotone R.model.le_weak p).trans (weak p)
  have b : 0 ≤ R.size p := R.size_nonneg p
  constructor <;> linarith [i p, abs_le.1 (l p), mul_le_mul_of_nonneg_left a pos.le, mul_le_mul_of_nonneg_right small.le b, mul_le_mul_of_nonneg_right small.le (X.weak_pos p).le,
    mul_nonneg (mul_pos C0 pos).le b, mul_pos pos (X.weak_pos p)]⟩

theorem add (a : R.IsInner u) (b : R.IsInner v) : R.IsInner (u + v) := ⟨a.1.add b.1, fun _ z =>
  let ⟨⟨x, i, l⟩, y, j, k⟩ := And.intro (a.2 _ (half_pos z)) (b.2 _ (half_pos z))
  ⟨x + y, (i.and j).mono fun _ ⟨⟨_, a, e⟩, _, b, f⟩ => ⟨_, a.add b, fun p => congrArg₂ (· + ·) (e p) (f p)⟩, fun p => by dsimp; constructor <;> linarith [l p, k p]⟩⟩

theorem sup (a : R.IsInner u) (b : R.IsInner v) : R.IsInner (u ⊔ v) := ⟨a.1.sup b.1, fun _ z =>
  let ⟨⟨x, i, l⟩, y, j, k⟩ := And.intro (a.2 _ z) (b.2 _ z)
  ⟨x ⊔ y, (i.and j).mono fun _ ⟨⟨_, a, e⟩, _, b, f⟩ => ⟨_, a.sup b, fun p => congrArg₂ max (e p) (f p)⟩, fun p =>
    ⟨(max_sub_sub_right ..).ge.trans (max_le_max (l p).1 (k p).1), (max_le_max (l p).2 (k p).2).trans (max_add_add_right ..).le⟩⟩⟩

theorem of_rat {M t : ℝ} (le : ∀ p, |u p| ≤ M * R.size p) (h : ∀ q : ℚ, t < q → R.IsInner ((q : ℝ) • u)) : R.IsInner (t • u) := .of_limit fun ε z => by
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z M
  obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_add_of_pos_right t pos)
  refine ⟨_, h q a, fun p => ?_⟩
  have : 0 ≤ R.size p := R.size_nonneg p
  dsimp; grw [← sub_mul, abs_mul, show |t - q| ≤ δ by grind, le, ← small]; linarith

theorem smul (a : R.IsInner u) {t : ℝ} (z : 0 ≤ t) : R.IsInner (t • u) := by
  obtain ⟨w, c, e⟩ := a.1
  obtain ⟨M, l⟩ := Divisors.exists_le c
  refine .of_rat (M := M) (fun p => by obtain ⟨_, k⟩ | k := R.map.isPull.apply p <;> simp [← e, size, k, l]) fun q lt => ?_
  have pos := z.trans_lt lt
  refine ⟨a.1.smul pos.le, fun ε z => ?_⟩
  obtain ⟨v, i, l⟩ := a.2 _ (div_pos z pos)
  refine ⟨(q : ℝ) • v, i.mono fun _ ⟨_, a, e⟩ => ⟨_, a.ratCast_smul (Rat.cast_pos.1 pos).le, fun p => congrArg ((q : ℝ) * ·) (e p)⟩, fun p => ?_⟩
  have := l p
  dsimp; field_simp at this; constructor <;> linarith

theorem line (a : R.IsInner u) : R.line.IsInner (u ·.1) := ⟨by simpa using a.1.line 0, fun ε z => let ⟨v, i, l⟩ := a.2 ε z
  ⟨(v ·.1), i.mono fun m ⟨Q, a, e⟩ => ⟨_, a.comp (.inl (R.model.E m) ℚ), fun p => .trans (congrArg Q (AddMonoidHom.ext fun _ => congrFun (X.toLine.val m _) p)) (e p.1)⟩, fun p => by
    rw [size_line, Model.line_weak]; constructor <;> linarith [l p.1, mul_nonneg z.le (abs_nonneg p.2)]⟩⟩

theorem snd (t : ℝ) : R.line.IsInner (t • Prod.snd) := .of_rat (M := 1) (fun p => by simpa [size_line] using R.size_nonneg p.1) fun q _ =>
  ⟨by simpa using! (R.comes_size.smul le_rfl).line q, fun ε z => ⟨(q : ℝ) • Prod.snd, .of_forall fun m => ⟨_, Toric.isPolytope_lin ((0, q) : R.model.E m × ℚ), fun p =>
    show X.lineVal m p (R.map.exp m 0, q) = _ by simp⟩, fun p => ⟨sub_le_self _ (mul_nonneg z.le (R.line.size_nonneg p)), le_add_of_nonneg_right (mul_pos z (X.line.weak_pos p)).le⟩⟩⟩

theorem size (h : R.IsInner R.size) : R.line.IsInner R.line.size :=
  (congrArg _ (R.size_line.trans (funext fun _ => by simp [abs_eq_max_neg]))).mpr (h.line.add ((snd 1).sup (snd (-1))))

end IsInner
end Diagonal.True.Footed

namespace Far.Seeded
open Exact (IsBasePolytope IsOwn)
variable {c : P → Chain (Graph.base n)} (R : Seeded o ι 𝓖 X X₀ turn c) (units : ∀ f, R.IsInner fun p => (c p).G f) (lines : ∀ (i) (t : ℝ), R.IsInner (t • R.along.υ i))
include units lines

theorem isInner_comp_of_isOwn {Y : Type} [Limit.Divisors Y] {c' : Y → _} {υ' u} (h : IsOwn o c' υ' u) (ρ : P → Y) (g : GL (Fin (Graph.base n)) 𝔸) (chain : ∀ p, c' (ρ p) = g • c p)
    (line : υ' ∘ ρ = 0 ∨ ∃ (t : ℝ) (i : _), υ' ∘ ρ = t • R.along.υ i) : R.IsInner (u ∘ ρ) := .of_limit fun ε z => by
  generalize eq : υ' ∘ ρ = υ at line
  obtain ⟨all, t, le⟩ : (∀ t : ℝ, R.IsInner (t • υ)) ∧ ∃ t, ∀ p, |υ p| ≤ t * R.size p := by
    obtain rfl | ⟨t, i, rfl⟩ := line
    · exact ⟨fun _ => by simpa using! units 0, 0, by simp⟩
    exact ⟨fun s => smul_smul s t (R.along.υ i) ▸ lines i _, |t|, fun p => (abs_mul ..).trans_le (by grw [(R.lines i).2])⟩
  obtain ⟨C, C0, gauge⟩ := R.gauge_smul g
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (C + t)
  obtain ⟨v, built, near⟩ := h.near δ pos
  replace built : IsBasePolytope (g • c ·) υ (v ∘ ρ) := eq ▸ funext chain ▸ built.comp ρ
  have unit (f) : R.IsInner fun p => (g • c p).G f := by
    simpa only [Chain.smul_G, map_sub, map_smul, smul_eq_mul] using
      units (g⁻¹ • f - f 0 • g⁻¹ • Chain.origin (Graph.base n) - (∫ x, f x) • g⁻¹ • Test.mirror (Chain.origin (Graph.base n)))
  refine ⟨v ∘ ρ, built.rec unit all (fun _ _ a b => a.add b) (fun z _ a => a.smul z) fun _ _ a b => a.sup b, fun p => ?_⟩
  have : 0 ≤ R.size p := R.size_nonneg p
  exact (near (ρ p) (C * R.size p) (by positivity) (chain p ▸ (gauge · p))).trans (by grw [show υ' (ρ p) = _ from congrFun eq p, le, ← small]; linarith)

end Far.Seeded
end FormsAsCovers.Summit
