import Gln.GaussianModel.MaassForms.TwoLegs.Theta.PointsToDivisors
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L k : Lin} [World L] [Tensor k] {𝓜 : Matrices τ F Adic.Admissible L} {𝒱 : Ultrafilter ℕ}
  (hat : Point (FieldUltrapower 𝒱 L) k) {A B : ℕ → L.Sub Unit} {R W : Set Site}

def red (A : ℕ → L.Sub Unit) : k.Sub Unit := hat (ulim 𝒱 A)

theorem tendsto_rk_red (A) : Tendsto (fun m => rk (A m)) 𝒱 (𝓝 (rk (red hat A))) := by simpa [red] using tendsto_rk_ultralimit 𝒱 A

variable {hat}

theorem on_red (h : ∀ᶠ m in 𝒱, On R (A m)) : On R (red hat A) := hat.on (on_ultralimit h)

theorem red_mono (h : ∀ᶠ m in 𝒱, A m ≤ B m) : red hat A ≤ red hat B := hat.mono (ultralimit_mono₄ h)

theorem excess_reduction_le_of_tendsto {b : ℕ → ℝ} {c} (t : Tendsto b 𝒱 (𝓝 c)) (h : ∀ᶠ m in 𝒱, exc (A m) (B m) ≤ b m) : exc (red hat A) (red hat B) ≤ c :=
  (hat.excess_spec_le ..).trans (le_of_tendsto_of_tendsto (tendsto_exc_ultralimit 𝒱 A B) t h)

theorem red_sup (a : ∀ᶠ m in 𝒱, On R (A m)) (b : ∀ᶠ m in 𝒱, On Rᶜ (B m)) : red hat A ⊔ red hat B = red hat fun m => A m ⊔ B m := by
  unfold red; rw [ultralimit_sup, hat.map_sup_of_indep (by sites [on_ultralimit a, on_ultralimit b])]

variable (hat) (E : ExactLine 𝓜) {P : ℕ → Polys 𝓜} {X : ℕ → Marked F L} {s w M c : ℝ} (sub : ∀ m, (P m).sites ⊆ W)
include E sub

theorem red_sols_le {d : ℕ → F →₀ ℝ} {Y} (p : ∀ m, 0 ≤ d m) (y : On Wᶜ Y) (h : ∀ m a, d m a ≠ 0 → d m a ≤ s ∧ X m a = Y) :
    (red hat fun m => (P m).sols (X m) s) ≤ (red hat fun m => (P m).K (d m)) ⊔ red hat fun _ => Y := by
  rw [red_sup (.of_forall fun m => On.mono (E.on_K ..) (sub m)) (.of_forall fun _ => y)]
  exact red_mono (.of_forall fun m => sols_le E _ (p m) (by sites [sub m]) (h m))

theorem exists_sections (u : Dial L) (s0 : 0 < s) (c0 : 0 ≤ c) (o : ∀ m a, On R (X m a)) (ru : Disjoint R u.sites) (rw : Disjoint (R ∪ u.sites) W)
    (tw : Tendsto (fun m => (P m).unit * (P m).width) 𝒱 (𝓝 w)) (tM : Tendsto (fun m => (P m).unit * (s * #(X m).support)) 𝒱 (𝓝 M)) (lt : M < w)
    (big : ∀ᶠ m in 𝒱, (X m).mean = 1 / 2 ∧ c * (s * #(X m).support) ≤ count 𝓜 (X m) s (s * #(X m).support / 2)) :
    ∃ S ≤ red hat fun m => (P m).sols (X m) s, On (R ∪ u.sites ∪ W) S ∧ w / 2 - M * (1 / 4 - c ^ 2) ≤ rk S ∧
      ∀ {d : ℕ → F →₀ ℝ} {Y : ℕ → L.Sub Unit} {μ η ε : ℝ}, (∀ m, 0 ≤ d m) → Tendsto (fun m => (P m).unit * (d m).sum fun _ t => t) 𝒱 (𝓝 μ) →
        (∀ m, On Wᶜ (Y m)) → (∀ᶠ m in 𝒱, ∀ a, d m a ≠ 0 → d m a ≤ η * s ∧ X m a = ⊤ ∧ exc (value 𝓜 u (X m) s a) (Y m) ≤ ε) →
          exc S ((red hat fun m => (P m).K (d m)) ⊔ red hat Y) ≤ (8 * η + ε) * μ := by
  obtain ⟨S, h⟩ := ((tM.eventually_lt tw lt).mono fun m l =>
    E.sections u (P m) s0 (le_of_mul_le_mul_left l.le (E.unit_pos _)) (o m) ru (rw.mono_right (sub m))).choice
  refine ⟨red hat S, red_mono (h.mono fun _ h => h.2.1), on_red (h.mono fun m h => On.mono h.1 (by gcongr; exact sub m)), ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto ((tw.div_const 2).sub (tM.mul_const _)) (tendsto_rk_red hat S) ?_
    filter_upwards [h, big] with m ⟨_, _, r, _⟩ ⟨e, l⟩
    have := mul_le_mul_of_nonneg_left (le_integral_count E s0 c0 e l) (E.unit_pos (P m)).le
    rw [e] at r; linarith
  intro d Y μ η ε p t y near
  rw [red_sup (.of_forall fun m => On.mono (E.on_K ..) (sub m)) (.of_forall y)]
  refine excess_reduction_le_of_tendsto (t.const_mul _) ?_
  filter_upwards [h, near] with m ⟨_, l, _, f⟩ near
  replace l : S m ≤ (P m).K 0 := l.trans inf_le_left
  have y' : On (P m).sitesᶜ (Y m) := by sites [sub m, y m]
  grw [excess_le_sum_support E _ (p m) l y', Finsupp.sum, mul_sum, mul_sum]
  refine sum_le_sum fun a n => ?_
  obtain ⟨b, t, e⟩ := near a (by simpa using n)
  have v := E.on_value u s0 t (fun b => On.compl (o m b) ru.symm) (o m)
  have q : 0 ≤ (P m).unit * d m a := mul_nonneg (E.unit_pos _).le (p m a)
  grw [excess_mark_single_le E _ (Y := value 𝓜 u (X m) s a) a (p m a) l (On.compl v (rw.mono_right (sub m)).symm) y', f a t _ (p m a), e, mul_div_assoc,
    (div_le_iff₀ s0).2 b]
  linarith

end Maass.Legs.Theta
