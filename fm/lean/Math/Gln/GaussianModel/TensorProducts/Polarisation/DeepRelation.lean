import Gln.GaussianModel.TensorProducts.Polarisation.FormulaErrors

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit MaxClosedConvexSet

variable {P : Type} [Divisors P]

theorem MaxClosedConvexSet.Reach.unit {𝒦 : MaxClosedConvexSet P} [𝒦.Convex] {Q a : ℝ} {C} (h : 𝒦.Reach Q C) (z : 0 < a) (l : Q ≤ a) : 𝒦.Reach 1 fun H => C fun p => a * H p := by
  simpa [z.ne'] using (h.le l).scale (inv_pos.2 z)

structure Piece (P : Type) [Divisors P] where
  (G G' T S : Set P)
  (B b K K' E D ν : P → ℝ)
  (Q Q' δ : ℝ)
  (F F' : Set ((P → ℝ) × (P → ℝ)))
  X : (P → ℝ) → Cls P

namespace Piece
variable (c : Piece P) (𝒦 : MaxClosedConvexSet P) (Λ Λ' : ℝ)

structure Works : Prop where
  zero : c.X (fun _ => 0) = 0
  lives : Certified (c.G \ c.T) c.B c.K c.B c.Q c.δ c.F 0 fun W _ => c.X W
  lives' : Certified (c.G \ c.T) c.B c.K c.B c.Q c.δ c.F 1 fun W _ => c.X W
  symm : Certified c.G c.B c.K c.B c.Q c.δ c.F 0 fun W W' => cl W' * c.X W - cl W * c.X W'
  band : Certified c.G c.B c.K c.B c.Q c.δ c.F 0 fun W _ => c.X W * cl c.B
  vanishes : Certified c.G' c.B c.K' c.b c.Q' c.δ c.F' 0 fun W _ => c.X W
  good : c.G' ⊆ c.G
  flat : c.F ⊆ c.F'
  host : AdmitsDominatedInputs 𝒦 c.S c.B Λ c.K
  admitsDominatedInputs_second_lattice : AdmitsDominatedInputs 𝒦 c.S c.B Λ' c.K'
  pos : 0 < Λ
  le : Λ ≤ Λ'
  one : 1 ≤ c.Q
  le' : c.Q ≤ c.Q'
  nonneg : 0 ≤ c.δ
  E : IsVar 𝒦 c.S c.B Λ (c.E ·.1)
  D : IsVar 𝒦 c.S c.B Λ (c.D ·.1)
  beside : 𝒦.Reach (2 * Λ) fun H _ => Beside H c.S c.ν
  diff : 𝒦.Diff c.S Λ c.ν
  diff' : 𝒦.Diff c.S Λ' c.b
  ν (p) : 0 ≤ c.ν p
  b (p) : 0 ≤ c.b p
  horocycles : ∀ p ∈ c.G, p ∈ c.T → c.ν p ≤ c.b p + c.δ * majorant p

def values (H : P → ℝ) : Set (Cls P) := {y | ∃ w, (∀ p, w p ∈ Set.Icc 0 (c.B p)) ∧ Dominates H w ∧ Sums (products H c.B) c.Q y ∧ y = c.X w}

def Solved (a b : ℝ) (H U : P → ℝ) (k : ℝ) (y : Cls P) : Prop := ∃ y₁ y₂ y₃, Sums (errors (fun p => a * H p) U c.G c.δ c.F) (k * c.Q) y₁ ∧
  Sums (errors (fun p => b * H p) (c.S.indicator c.ν) c.G' c.δ c.F') (k * c.Q') y₂ ∧ Sums (c.values fun p => a * H p) k y₃ ∧
  y = y₁ + y₂ + (cl c.B - cl c.D - cl c.ν) * y₃

variable {c 𝒦 Λ Λ'} [𝒦.Convex] {a b k l : ℝ} {H U V : P → ℝ} {x y : Cls P} {u w : P × ℝ → ℝ}

theorem Solved.add : c.Solved a b H U k x → c.Solved a b H U l y → c.Solved a b H U (k + l) (x + y)
  | ⟨_, _, _, p, q, r, e⟩, ⟨_, _, _, p', q', r', e'⟩ => ⟨_, _, _, add_mul k .. ▸ p.add p', add_mul k .. ▸ q.add q', r.add r', by rw [e, e']; ring⟩

theorem Solved.mono (l : ∀ p, U p ≤ V p) : c.Solved a b H U k x → c.Solved a b H V k x
  | ⟨_, _, _, p, q⟩ => ⟨_, _, _, p.mono (errors_mono l (fun _ => .inl) le_rfl le_rfl), q⟩

theorem Solved.smul (one : 1 ≤ l) : c.Solved a b H U k x → c.Solved a b H U (l * k) ((l : ℂ) • x)
  | ⟨_, _, _, p, q, r, e⟩ => have n := (Complex.norm_of_nonneg (zero_le_one.trans one)).le
    ⟨_, _, _, mul_assoc l .. ▸ p.smul one n, mul_assoc l .. ▸ q.smul one n, r.smul one n, by simp only [e, smul_add, mul_smul_comm]⟩

theorem Solved.neg : c.Solved a b H U k x → c.Solved a b H U k (-x) | ⟨_, _, _, p, q, r, e⟩ => ⟨_, _, _, p.neg, q.neg, r.neg, by rw [e]; ring⟩

theorem _root_.GaussianTensorProducts.Polar.AdmitsDominatedInputs.le {S B K} (h : AdmitsDominatedInputs 𝒦 S B Λ K) (l : Λ ≤ Λ') : AdmitsDominatedInputs 𝒦 S B Λ' K := ⟨fun d => (h.1 d).le (by gcongr), fun d b => (h.2 d b).le l⟩

omit [𝒦.Convex] in
theorem _root_.GaussianTensorProducts.Polar.IsHead.indicator {S B} (v : IsHead 𝒦 S B Λ w) (x) : |w x| ≤ S.indicator B x.1 := by
  by_cases m : x.1 ∈ S <;> simp [m, v.le, v.zero]

namespace Works
variable (h : c.Works 𝒦 Λ Λ') (ha : c.Q * (50 * Λ) ≤ a) (hb : c.Q' * (50 * Λ') ≤ b)
include h ha hb

theorem vertical (v : IsVar 𝒦 c.S c.B (3 * Λ) w) : 𝒦.Reach 9 fun H θ => c.Solved a b H (fun p => |w (p, θ p)|) 4 (cl (fun p => w (p, θ p)) * c.X c.D) := by
  have o := h.pos; have le := h.le; have one := h.one; have le' := h.le'
  have pa : 0 < a := ha.trans_lt' (by positivity)
  have lb : 50 * Λ' ≤ b := hb.trans' (le_mul_of_one_le_left (by linarith) (by linarith))
  have pb : 0 < b := by linarith
  have host := h.host.le (Λ' := 50 * Λ) (by linarith)
  have μ := v.of_le (v.diff.on.min h.diff.const) (fun x => le_min (v.2 x) (h.ν _)) (by simp)
  have μ₁ := (μ.of_le (μ.diff.on.min h.diff'.const) (fun x => le_min (μ.2 x) (h.b _)) fun _ => min_le_left ..).mono (Q := 50 * Λ') (by linarith)
  have all {Q V V' W W'} {G : Set P} (p : IsVar 𝒦 c.S c.B Q V) (q : IsVar 𝒦 c.S c.B Q V') (r : IsVar 𝒦 c.S c.B Q W) (s : IsVar 𝒦 c.S c.B Q W') :
      ∀ T ∈ [V, V', W, W'], IsVar 𝒦 c.S c.B Q T ∧ ∀ x, x.1 ∈ G → T x ≤ c.B x.1 := fun T m =>
    have v : IsVar 𝒦 c.S c.B Q T := by revert T; simp [p, q, r, s]
    ⟨v, fun x _ => le_of_abs_le (v.le x)⟩
  have v' := v.mono (Q := 50 * Λ) (by linarith)
  have μ' := μ.mono (Q := 50 * Λ) (by linarith)
  have rest : IsFactor 𝒦 c.S c.B (50 * Λ) fun x => c.ν x.1 - min (w x) (c.ν x.1) :=
    ⟨(h.beside.add (IsFactor.of_diff (B := c.B) μ.diff.neg).1).le (by linarith), _, (h.diff.const.sub μ.diff.on).le (by linarith), fun _ => rfl⟩
  have r₀ := (h.lives.2 (l := []) host (all v' v'.null v'.null v'.null) rfl nofun).unit pa ha
  have r₁ := (h.symm.2 (l := []) host (all (h.D.mono (by linarith)) v' (h.D.mono (by linarith)) v'.null) rfl nofun).unit pa ha
  have r₂ := (h.band.2 (l := []) host (all v' v'.null v'.null v'.null) rfl nofun).unit pa ha
  have r₃ := (h.lives'.2 host (all v' v'.null μ' v'.null) rfl (List.forall_mem_singleton.2 rest)).unit pa ha
  have r₄ := (h.symm.2 (l := []) host (all v' μ' v'.null v'.null) rfl nofun).unit pa ha
  have r₅ := (h.lives.2 (l := []) (h.host.le (by linarith)) (all (μ.mono (by linarith)) μ₁.null μ₁ μ₁.null) rfl nofun).unit pb (hb.trans' (by gcongr; linarith))
  have r₆ := (h.vanishes.2 (l := []) (V := fun x => min (min (w x) (c.ν x.1)) (c.b x.1)) (V' := fun _ => 0) (W := fun _ => 0) (W' := fun _ => 0)
    (h.admitsDominatedInputs_second_lattice.le (Λ' := 50 * Λ') (by linarith)) (by simp [μ₁, μ₁.null, h.b]) rfl nofun).unit pb hb
  have r₇ := (h.beside.add (IsFactor.of_diff (B := c.B) (v.diff.sub μ.diff)).1).unit pb (by linarith)
  refine ((r₀.and <| r₁.and <| r₂.and <| r₃.and <| r₄.and <| r₅.and <| r₆.and <| r₇.and <| v.diff.reach.unit pa (by nlinarith)).le (by norm_num)).mono fun H θ _ r => ?_
  simp only [List.foldr, sub_zero, abs_zero, abs_nonneg, max_eq_left, product_nil, product_cons, mul_one, h.zero, mul_zero, zero_mul, cl_zero] at r
  obtain ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇, dom⟩ := r
  have tol (p : P) := mul_nonneg h.nonneg (majorant_pos p).le
  have mild {B y} (s : Sums (errors (fun p => a * H p) B c.G c.δ c.F) c.Q y) (l : ∀ p, B p ≤ |w (p, θ p)|) := s.mono (errors_mono l (fun _ => .inl) le_rfl le_rfl)
  have thin (p) : min (w (p, θ p)) (c.ν p) ≤ c.S.indicator c.ν p := by by_cases m : p ∈ c.S <;> simp [m, v.zero]
  have z (p) := And.intro (μ.2 (p, θ p)) (h.b p)
  have s₃ := r₃.mono (errors_mono (B' := fun p => |w (p, θ p)|) (G' := c.G) (fun p => by have := z p; clear * - this; grind)
    (fun p _ => .inr (le_trans (by clear * -; grind) (tol p))) le_rfl le_rfl)
  have s₅ := r₅.mono (errors_mono (G' := c.G') (fun p => le_trans (by have := z p; clear * - this; grind) (thin p)) (fun p m => (em (p ∈ c.T)).symm.imp (⟨h.good m, ·⟩)
    fun t => by have a := h.horocycles p (h.good m) t; have b := tol p; clear * - a b; grind) le_rfl h.flat)
  have s₆ := r₆.mono (errors_mono (fun p => le_trans (by have := z p; clear * - this; grind) (thin p)) (fun _ => .inl) le_rfl le_rfl)
  refine ⟨_, _, _, ((((mild r₁ (by simp)).add r₂).sub s₃).sub
    (mild r₄ fun p => max_le le_rfl (abs_le_abs_of_nonneg (z p).1 (min_le_left ..)))).le (by linarith),
    ((s₅.add s₆).mul_right fun _ => mul_mem_errors r₇ fun p m => by simp [m]).neg.le (by linarith),
    (Sums.single (x := c.X fun p => w (p, θ p)) ?_).neg.le (by simp), by simp only [cl_add, cl_sub]; ring⟩
  exact ⟨_, fun p => ⟨v.2 _, le_of_abs_le (v.le (p, θ p))⟩, dom, r₀.mono fun _ ⟨V, x, s, l, e⟩ =>
    have l (p) := (l p).trans (v.le (p, θ p))
    e.elim (⟨V, x, s, l, ·.2⟩) fun ⟨_, _, b, _, e⟩ => ⟨V, _, s.mul b.mem, l, by rw [e]; ring⟩, rfl⟩

theorem factor (f : IsFactor 𝒦 c.S (fun p => 2 * c.B p) Λ u)
    (small : ∀ θ, 𝒦.Mem θ → ∀ p ∈ c.G, p ∈ c.T → c.D p ≤ c.δ * majorant p ∨ |u (p, θ p)| ≤ c.E p + c.δ * majorant p) :
    𝒦.Reach 19 fun H θ => c.Solved a b H (fun p => min |u (p, θ p)| (c.S.indicator c.B p)) 9 (cl (fun p => u (p, θ p)) * c.X c.D) := by
  have o := h.pos; have one := h.one
  obtain ⟨ψ, d, e⟩ := f.2
  have z (x : P × ℝ) := And.intro (h.E.2 x) (le_of_abs_le (h.E.le x))
  have same (x) : min (c.E x.1) (max (ψ x) 0) = min (c.E x.1) (max (u x) 0) ∧ min (c.E x.1) (max (-ψ x) 0) = min (c.E x.1) (max (-u x) 0) := by
    have a := e x; have b := z x; clear * - a b; unfold Grand.Limit.clip at a; grind (splits := 30)
  have p := h.E.of_le ((h.E.diff.on.min d.pos).congr fun x _ => (same x).1) (fun x => by simp [(z x).1]) (by simp)
  have q := h.E.of_le ((h.E.diff.on.min d.neg.pos).congr fun x _ => (same x).2) (fun x => by simp [(z x).1]) (by simp)
  have rest : IsFactor 𝒦 c.S c.B (50 * Λ) fun x => u x + (min (c.E x.1) (max (-u x) 0) - min (c.E x.1) (max (u x) 0)) :=
    ⟨(f.1.add (IsFactor.of_diff (B := c.B) (q.diff.sub p.diff)).1).le (by linarith), _, (d.add (q.diff.sub p.diff).on).le (by linarith), fun x => by
      have b := z x
      obtain a | a : ψ x = u x ∨ c.B x.1 = 0 ∨ 2 * c.B x.1 ≤ min (ψ x) (u x) ∨ max (ψ x) (u x) ≤ -(2 * c.B x.1) := by
        have a := e x; clear * - a b; unfold Grand.Limit.clip at a; grind
      · rw [a]
      clear * - a b; unfold Grand.Limit.clip; grind (splits := 30)⟩
  have D := h.D.mono (Q := 50 * Λ) (by linarith)
  have r := (h.lives'.2 (V := (c.D ·.1)) (V' := fun _ => 0) (W := fun _ => 0) (W' := fun _ => 0) (h.host.le (by linarith))
    (by simpa [D, D.null] using ⟨fun p _ _ => le_of_abs_le (D.le (p, 0)), fun p _ _ => (z (p, 0)).1.trans (z (p, 0)).2⟩) rfl
    (List.forall_mem_singleton.2 rest)).unit (ha.trans_lt' (by positivity)) ha
  refine ((r.and ((h.vertical ha hb (p.mono (by linarith))).and (h.vertical ha hb (q.mono (by linarith))))).le (by norm_num)).mono fun H θ m ⟨r, x, y⟩ => ?_
  simp only [List.foldr, sub_zero, abs_zero, abs_nonneg, max_eq_left, product_nil, product_cons, mul_one, h.zero] at r
  obtain ⟨_, _, _, p, q, s, e⟩ := (x.mono (V := fun p => min |u (p, θ p)| (c.S.indicator c.B p)) fun v =>
    le_min (by have := (z (v, 0)).1; clear * - this; grind) (p.indicator (v, θ v))).add
      (y.mono fun v => le_min (by have := (z (v, 0)).1; clear * - this; grind) (q.indicator (v, θ v))).neg
  refine ⟨_, _, _, (p.add (r.mono (errors_mono (fun p => min_le_min (by have := (z (p, 0)).1; clear * - this; grind (splits := 30)) (D.indicator (p, 0)))
    (fun p g => (em (p ∈ c.T)).symm.imp (⟨g, ·⟩) fun t => ?_) le_rfl le_rfl))).le
    (by linarith), q.le (by linarith [h.le']), s.le (by norm_num), by simp only [cl_add, cl_sub]; linear_combination e⟩
  have x := small θ m p g t; have y := mul_nonneg h.nonneg (majorant_pos p).le; have v := (z (p, 0)).1; have w := D.2 (p, 0)
  clear * - x y v w; grind

end Works
end Piece
end GaussianTensorProducts.Polar
