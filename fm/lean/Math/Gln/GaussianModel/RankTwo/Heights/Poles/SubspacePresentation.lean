import Gln.GaussianModel.RankTwo.Heights.Poles.Defs
import Gln.GaussianModel.RankTwo.Heights.Poles.PartialFractionDimension
import Gln.GaussianModel.RankTwo.Heights.Poles.SubsystemTarget
import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Maass Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

structure Good (B X : Sys (Fun E)) (κ μ c η ε : ℝ) : Prop where
  pos : 0 < κ
  one : 1 ≤ μ
  small : 12 * ε * μ ≤ η
  hull_le : X.hull (surface S j).const (2 * μ * κ) ≤ (μ + η) * κ
  existsHull : ∃ R ≥ 2 * μ, ∃ c' ≤ c * κ, ∃ d ≤ (μ + η / 2) * κ, (cost 𝓛.toSizes).Hull B (R * κ) c' d
  balanced : 𝓛.Likely ε fun u => ∃ Y, 𝓛.Reduces u B Y ∧ Y.BalancedAt 𝓛.Q.w η (3 * ε) (μ * κ)

theorem exists_product : ∃ C > 0, ∀ {i H η ε} {N B N' : E.Sub Unit} {A A' T κ μ c}, 0 < ε → η ≤ 1 → C * H ≤ ε ^ 3 → 𝓛.HasSize i H (sys (Fun.const E N) A) →
    𝓛.neutral B → B ≤ N → exc (Fun.const E B) A = exc (Fun.const E N) A → (sys (Fun.const E N') A').Over (surface S j).const (surface S j).field →
    On T N → On T B → On T A → On Tᶜ N' → On Tᶜ A' →
    Good 𝓛 (sys (Fun.const E B) A * sys (Fun.const E N') A') (sys (Fun.const E N) A * sys (Fun.const E N') A') κ μ c η ε →
    𝓛.Presents (N ⊓ N') (B ⊓ N') (A ⊔ A') (exc (Fun.const E (N ⊓ N')) (A ⊔ A')) κ μ c η := by
  obtain ⟨C, C0, target⟩ := exists_target 𝓛
  refine ⟨C, C0, fun {i H η ε N B N' A A' T κ μ c} e0 e1 small size b l e m oN oB oA oN' oA' g => ?_⟩
  have mul {N : E.Sub Unit} (o : On T N) : sys (Fun.const E N) A * sys (Fun.const E N') A' = sys (Fun.const E (N ⊓ N')) (A ⊔ A') := by
    rw [sys_mul (by simpa) oA (by simpa) oA', Hom.map_inf]
  have r := (size.isOver.mul m).pos
  have eq : (sys (Fun.const E B) A * sys (Fun.const E N') A').rank = (sys (Fun.const E N) A * sys (Fun.const E N') A').rank := by
    simp only [Sys.rank_mul, Sys.rank_sys, e]
  simp only [mul oN, mul oB, Sys.rank_sys] at g r eq
  obtain ⟨k, one, le, hi, ⟨R, big, c', cc, d, dd, cheap⟩, bal⟩ := g
  have ee : 12 * ε ≤ η := (le_mul_of_one_le_right (by positivity) one).trans le
  have η0 : 0 < η := by linarith
  replace target := target size b l (Sys.over_sys.1 m).2.1 oN oB oA oN' oA' η0 e0 (small.trans (by linear_combination ε ^ 2 * (ee + 11 * e0)))
  rw [Sys.hull_sys, div_le_iff₀ r] at hi
  obtain ⟨_, sub, ⟨J, cost, rfl⟩, rel⟩ := Cost.hull_sys.1 cheap
  have low : (μ - η / 4) * κ * exc (Fun.const E (N ⊓ N')) (A ⊔ A') ≤ rawHull (surface S j).const (μ * κ) (Fun.const E (B ⊓ N')) (A ⊔ A') := by
    obtain ⟨u, -, Y, red, h⟩ := bal.exists (by linarith)
    replace h := (le_trans h (Y.hullAt_le_hull _ _ _)).trans (red.isLattice.hull_le Huge.w_mem (by rwa [Sys.rank_sys, eq]))
    rw [red.isLattice.mean_rank Huge.w_mem, Sys.hull_sys, Sys.rank_sys, eq, div_mul_cancel₀ _ r.ne'] at h
    linear_combination h + κ * exc (Fun.const E (N ⊓ N')) (A ⊔ A') / 4 * le
  rw [eq] at cost rel
  generalize exc (Fun.const E (N ⊓ N')) (A ⊔ A') = ρ at *
  have z := exc_nonneg (Fun.const E J) (A ⊔ A')
  have R0 : 0 ≤ R := by linarith
  refine ⟨le_trans (by gcongr; linarith) low, hi, ⟨J, (Fun.const E).le_iff.1 sub, cost.mono (by gcongr), ?_, le_of_mul_le_mul_left ?_ k⟩,
    ((bal.and target).of_le (by linarith)).mono fun u ⟨⟨Y, red, h⟩, t⟩ V v => ?_⟩
  · rw [Emb.excess_hom_eq] at rel
    linear_combination rel + ρ * dd + R * κ * z + κ * ρ / 2 * η0
  · linear_combination rel + ρ * dd + low + rawHull_le (Λ := μ * κ) (N := Fun.const E (B ⊓ N')) (A := A ⊔ A') (by positivity) (const_mem S j J) +
      κ * exc (Fun.const E J) (A ⊔ A') * (big + one) + κ * ρ / 4 * η0
  replace h := le_trans h (t Y red V v _ (by positivity))
  rw [red.isLattice.mean_rank Huge.w_mem, Sys.rank_sys, eq] at h
  linear_combination h + κ * ρ / 3 * le + 2 / 3 * κ * ρ * η0

theorem exists_presents : ∃ C > 0, ∀ {i H η ε} {B X : Sys (Fun E)} (s), Fractions.Gen (𝓛.neutral.image (Fun.const E)) B X → 𝓛.HasSize i H X →
    0 < ε → η ≤ 1 → C * H ≤ ε ^ 3 → ∃ (N B' : E.Sub Unit) (A : _), sys (Fun.const E N) A = X * prod S j s ∧ 𝓛.neutral B' ∧ B' ≤ N ∧
      exc (Fun.const E B') A = exc (Fun.const E N) A ∧ ∀ {M κ μ c}, M.Over (surface S j).const (surface S j).field →
        Good 𝓛 (B * (prod S j s * M)) (X * (prod S j s * M)) κ μ c η ε → ∀ T N' A', On T N → On T B' → On T A → On Tᶜ N' → On Tᶜ A' →
          sys (Fun.const E N') A' = M → 𝓛.Presents (N ⊓ N') (B' ⊓ N') (A ⊔ A') (exc (Fun.const E (N ⊓ N')) (A ⊔ A')) κ μ c η := by
  obtain ⟨C, C0, key⟩ := exists_product 𝓛
  refine ⟨C, C0, fun {i H η ε B X} s gen size e0 e1 small => ?_⟩
  obtain ⟨_, _, A, ⟨⟨B, b, rfl⟩, ⟨N, -, rfl⟩, l, e, -⟩, rfl, rfl⟩ := gen
  obtain ⟨U, u, oN, oB, oA⟩ := Site.exists_large ((eventually_on (Fun.const E N)).and ((eventually_on (Fun.const E B)).and (eventually_on A)))
  obtain ⟨N₁, A₁, V, -, d, -, o₁, e₁⟩ := (prod S j s).exists_off u
  obtain rfl : N₁ = ⊤ := rk_eq_card.1 (by simpa using congrArg Sys.size e₁)
  replace o₁ := On.compl o₁ d
  refine ⟨N, B, A ⊔ A₁, by rw [← e₁, sys_mul oN oA (Class.top _) o₁, inf_top_eq], b, by simpa using l, ?_, ?_⟩
  · rw [← inf_top_eq (Fun.const E B), ← inf_top_eq (Fun.const E N), excess_inf_sup_of_on_compl₂ oB oA (Class.top _) o₁, excess_inf_sup_of_on_compl₂ oN oA (Class.top _) o₁, e]
  rintro _ κ μ c m good T N' A' tN tB tA tN' tA' rfl
  obtain ⟨W, w, wN, wA⟩ := Site.exists_large ((eventually_on N').and (eventually_on A'))
  obtain ⟨g, fix, off⟩ := exists_perm_off_family (A := W ∩ Tᶜ) (w.mono inter_subset_left) (X := ![Fun.const E N, Fun.const E B, A ⊔ A₁])
    (fun a => On.mono (S := T) (by fin_cases a <;> simpa) fun _ m h => h.2 m) ![A, A₁]
  have gN : perm g (Fun.const E N) = Fun.const E N := fix 0
  have gB : perm g (Fun.const E B) = Fun.const E B := fix 1
  have a : On (W ∩ Tᶜ)ᶜ (perm g A) := off 0
  have a₁ : On (W ∩ Tᶜ)ᶜ (perm g A₁) := off 1
  have move {N A : (Fun E).Sub Unit} (h : perm g N = N) : sys N (perm g A) = sys N A := by rw [← sys_perm g N A, h]
  have mul : sys (Fun.const E N') (perm g A₁ ⊔ A') = prod S j s * sys (Fun.const E N') A' := by
    rw [← e₁, ← move (N := ⊤) (by simp), sys_mul (Class.top _) a₁ (by simpa using On.inter wN tN') (by simpa using On.inter wA tA'), top_inf_eq]
  have on {N : E.Sub Unit} (o : On U (Fun.const E N)) (t : On T N) (h : perm g (Fun.const E N) = Fun.const E N) : On (g '' U ∩ (W ∩ Tᶜ)ᶜ) N :=
    On.inter (by have := On.image o g; rw [h] at this; simpa using this) (On.mono t fun _ m h => h.2 m)
  rw [← show perm g (A ⊔ A₁) = A ⊔ A₁ from fix 2, Hom.map_sup, sup_assoc]
  exact key e0 e1 small (by rwa [move gN]) b (by simpa using l) (by rw [← Sys.rank_sys, ← Sys.rank_sys, move gN, move gB]; simpa only [Sys.rank_sys])
    (mul ▸ (over_prod S j s).mul m) (on oN tN gN) (on oB tB gB) (On.inter (On.image oA g) a) (On.mono (On.inter wN tN') fun _ m h => h.2 m)
    (Class.sup _ (On.mono (On.image o₁ g) (by rw [g.image_compl]; exact fun _ m h => m h.1)) (On.mono (On.inter wA tA') fun _ m h => h.2 m)) (by rwa [move gN, move gB, mul])

end RankTwoForms.Heights.Poles
