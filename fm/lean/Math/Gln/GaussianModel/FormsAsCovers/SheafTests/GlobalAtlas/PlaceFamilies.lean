import Gln.GaussianModel.FormsAsCovers.SheafTests.Main
import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors

noncomputable section
namespace FormsAsCovers.Tests
variable {P Q Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {Z : Space Q} {s : P → Q} {u H : Q → ℝ}

structure Space.Summand (Y : Space P) (Z : Space Q) (s : P → Q) : Prop where
  comp {u : Q → ℝ} : u ∈ Z.Convex → u ∘ s ∈ Y.Convex
  extend {v : P → ℝ} : v ∈ Y.Convex → ∃ u ∈ Z.Convex, u ∘ s = v ∧ ∀ q ∉ Set.range s, u q = 0

namespace Space.Summand
variable (h : Y.Summand Z s)
include h

theorem dominates (d : Z.Dominates H u) : Y.Dominates (H ∘ s) (u ∘ s) := ⟨h.comp d.1, h.comp d.2⟩
theorem div (d : u ∈ Z.Div) : u ∘ s ∈ Y.Div := (h.dominates (exists_dominates d).choose_spec).div
theorem weighs {g : Q → Λ} (d : Z.Weighs g H u) : Y.Weighs (g ∘ s) (H ∘ s) (u ∘ s) := fun w b => h.dominates (d w b)

theorem isFrame {a : Fin k → Q → ℝ} (f : Z.IsFrame u a) : Y.IsFrame (u ∘ s) (a · ∘ s) :=
  ⟨fun i => h.div (f.div i), fun i _ => f.nonneg i _, fun i _ => f.le i _, fun _ => f.zero _,
    fun i j => let ⟨_, c, e⟩ := f.flat i j; ⟨_, h.comp c, fun _ m => e m⟩⟩

theorem isLabel {g : Q → Λ} (l : Z.IsLabel u g) : Y.IsLabel (u ∘ s) (g ∘ s) := by
  refine ⟨h.div l.div, fun _ => l.nonneg _, l.compact.imp fun _ k => ⟨k.1, fun _ => k.2 _⟩, fun {v} d ⟨c, p, b⟩ => ?_⟩
  obtain ⟨w, x, y⟩ := mem_span_cone.1 d
  obtain ⟨⟨a, ca, ea, za⟩, a', ca', ea', za'⟩ := And.intro (h.extend x) (h.extend y)
  obtain rfl : (a' - a) ∘ s = v := by simp [Pi.sub_comp, ea, ea']
  obtain ⟨H, d⟩ := l.weighs (sub_mem (mem_div ca') (mem_div ca)) ⟨c, p, fun q => by
    by_cases m : q ∈ Set.range s
    · obtain ⟨q, rfl⟩ := m; exact b q
    · simpa [za q m, za' q m] using mul_nonneg p (l.nonneg q)⟩
  exact ⟨_, h.weighs d⟩

def patch (π : Patch Z k Λ) : Patch Y k Λ :=
  ⟨π.e ∘ s, π.label ∘ s, (π.a · ∘ s), (π.b · ∘ s), π.main ∘ s, π.two_le, h.isLabel π.isLabel, h.isFrame π.left, h.isFrame π.right, fun _ => π.twice _⟩

theorem bounded {π : Patch Z k Λ} (b : π.Bounded H) {K} (l : K - H ∘ s ∈ Y.Convex) : (h.patch π).Bounded K :=
  ⟨fun i w x => (h.weighs (b.left i) w x).mono l, fun i w x => (h.weighs (b.right i) w x).mono l⟩

end Space.Summand

namespace Global
open Grand.Limit
variable {G : Type} [Nonempty G] [Divisors P] (ρ : G → ℝ)

variable (P) in
def sized : Submodule ℝ (G × P → ℝ) where
  carrier := {u | ∃ M, ∀ x, |u x| ≤ M * (ρ x.1 * majorant x.2)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨M, a⟩ ⟨N, b⟩; exact ⟨M + N, fun x => by grw [Pi.add_apply, abs_add_le, a, b, add_mul]⟩
  smul_mem' := by rintro c _ ⟨M, a⟩; exact ⟨|c| * M, fun x => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, a, mul_assoc]⟩

variable (P) in
abbrev copies (pos : ∀ g, 0 < ρ g) : Divisors (G × P) where
  majorant x := ρ x.1 * majorant x.2
  units := sized P ρ ⊓ ⨅ g, (units P).comap (.funLeft ℝ ℝ (Prod.mk g))
  cone := {u | u ∈ sized P ρ ∧ ∀ g, IsConvex fun p => u (g, p)}
  nonempty := have := Divisors.nonempty P; inferInstance
  majorant_pos x := mul_pos (pos _) (majorant_pos _)
  majorant_mem := ⟨⟨1, fun x => by rw [one_mul, abs_of_pos (mul_pos (pos _) (majorant_pos _))]⟩, fun g => Divisors.smul_mem (pos g).le Divisors.majorant_mem⟩
  unit_mem h := ⟨h.1, fun g => Divisors.unit_mem ((Submodule.mem_iInf _).1 h.2 g)⟩
  exists_le h := h.1
  add_mem a b := ⟨add_mem a.1 b.1, fun g => Divisors.add_mem (a.2 g) (b.2 g)⟩
  smul_mem p a := ⟨Submodule.smul_mem _ _ a.1, fun g => Divisors.smul_mem p (a.2 g)⟩
  sup_mem := by
    rintro _ _ ⟨⟨M, a⟩, c⟩ ⟨⟨N, b⟩, d⟩
    exact ⟨⟨M + N, fun x => by grw [add_mul, ← a, ← b]; exact abs_max_le_max_abs_abs.trans (by simp)⟩, fun g => Divisors.sup_mem (c g) (d g)⟩
  limit_mem {u} h := by
    obtain ⟨v, ⟨⟨M, a⟩, -⟩, b⟩ := h 1 one_pos
    refine ⟨⟨M + 1, fun x => by linarith [a x, b x, abs_sub_abs_le_abs_sub (u x) (v x)]⟩, fun g => Divisors.limit_mem fun ε p => ?_⟩
    obtain ⟨v, a, b⟩ := h _ (div_pos p (pos g))
    exact ⟨_, a.2 g, fun p => by simpa [← mul_assoc, (pos g).ne'] using b (g, p)⟩

end Global
end FormsAsCovers.Tests
