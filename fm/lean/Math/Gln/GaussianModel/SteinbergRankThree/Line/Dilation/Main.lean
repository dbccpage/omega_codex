import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.ExactLines
import Gln.GaussianModel.SteinbergRankThree.Line.Box.Main
import Gln.GaussianModel.SteinbergRankThree.Line.Legs.Periods
import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs

noncomputable section
namespace SteinbergRankThree.Line.Stretch
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Legs Filter Topology Finset MeasureTheory NumberField.mixedEmbedding
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (W : AllFields τ L) (j : F →+* Qbar) (u : Dial L) {s : ℝ} {d : ℕ}

local notation "𝓜" => Wide.toMatrices (AllFields.wide W j)
local notation "𝓜'" => Wide.toMatrices (AllFields.wide (AllFields.stretch Λ fun _ => W) j)

theorem count_marked (X : Marked F L) (p : 0 < s) (D) : count 𝓜' (marked Λ X) s D = count 𝓜 X s D := by
  obtain ⟨D, rfl⟩ : s ∣ D := p.ne'.isUnit.dvd
  refine tendsto_nhds_unique (tendsto_count Λ W j X s _) (tendsto_const_nhds.congr fun t => ?_)
  have q : (0 : ℝ) < e t := mod_cast (e t).2
  rw [← mul_assoc, Line.Scales.out _ X D p, Line.Scales.out _ X D (mul_pos q p)]; field_simp

@[simps] def pattern {E : Type} [NormedAddCommGroup E] [MeasureSpace E] (P : Pattern L E) : Pattern L' E :=
  ⟨fun z => const Λ (P z), (P.finite.image (const Λ ·)).subset (Set.range_comp ..).le, fun _ => neutral_const Λ (P.neutral _), by simpa using P.bounded,
    P.steady.mono fun _ h => h.mono fun _ => congrArg _, by simpa only [ne_eq, const_eq_top] using P.pos⟩

theorem pattern_comap (P : Pattern L (Fin d → ℝ)) (g : mixedSpace F ≃L[ℝ] Fin d → ℝ) : (pattern Λ P).comap g = pattern Λ (P.comap g) := rfl

theorem _root_.SteinbergRankThree.Line.Balanced.stretch {P : Pattern L (Fin d → ℝ)} {δ ρ} (b : Balanced P δ ρ) : Balanced (pattern Λ P) δ ρ :=
  ⟨fun u h => (const_eq_top Λ).2 (b.eq_top u h), fun u h => ((const Λ).rk_eq _).trans (b.rk_eq u h),
    fun {_ _ C} i => b.le_of_mem (i.comp ((const Λ).toPartialRankEmbedding (C.preimage (const Λ).toHom)) fun _ _ _ => id)⟩

variable (P : Pattern L (mixedSpace F))

@[simp] theorem mark_pattern (z) : (pattern Λ P).mark z = const Λ (P.mark z) := by unfold Pattern.mark; split <;> simp
theorem line_pattern (x z) : (pattern Λ P).line x z = marked Λ (P.line x z) := Marked.ext (funext fun _ => mark_pattern ..)

theorem unstable {c : ℝ} (h : ∀ᶠ x in Ideles.fine F, ∀ z, ∀ s > 0, let X := P.line x z; c * (s * #X.support) ≤ count 𝓜 X s (s * #X.support / 2)) :
    ∀ᶠ x in Ideles.fine F, ∀ z, ∀ s > 0, let X := (pattern Λ P).line x z; c * (s * #X.support) ≤ count 𝓜' X s (s * #X.support / 2) :=
  h.mono fun _ h z s p => by simpa only [line_pattern, support_marked, count_marked Λ W j _ p] using h z s p

variable {z : Ideles.Adele F} (o : ∀ y, On u.sitesᶜ (P y)) (top : P.mark z = ⊤)
include o top

theorem to_box (c) (p : 0 < s) : Λ.To (fun t => P.box 𝓜 u z c (e t * s)) ((pattern Λ P).box 𝓜' (dial Λ u) z c s) := by
  simp only [Pattern.box, line_pattern]
  exact to_value Λ W j u _ p (by simpa [Ideles.site]) fun b => by rw [Pattern.line_toFun, Pattern.mark]; split; exacts [o _, Class.top _]

variable {Λ} in
theorem _root_.SteinbergRankThree.Stretches.box {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L} {N : Cover Θ Z} {ψ} (h : Stretches N Λ ψ) {A : Artin Z F}
    (f : Line.Flows N A.group (P.box 𝓜 u z)) (c) (p : 0 < s) : ψ (P.box 𝓜 u z c s) = (pattern Λ P).box 𝓜' (dial Λ u) z c s :=
  (h (f.mem c s p)).unique <| (to_box Λ W j u P o top c p).congr <| .of_forall fun t => by
    simp [f.act _ (Frozen.real_mem A.isOpen_group _) c s p, Flow.exp, Real.exp_log]

end SteinbergRankThree.Line.Stretch
