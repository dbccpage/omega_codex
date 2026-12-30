import Gln.GaussianModel.RankTwo.Square.ModerateSize.FarImageRates
import Gln.GaussianModel.Foundations.RiemannRoch.Lemmas

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Moderate Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} (F : Q.Factor)
  {θ ε ℓ h : ℝ} {s : Posn} {x : PrimePlace L} {U N X : L.Sub ι} {φ ψ : Posn → ℝ} {n : ℕ}

theorem Moderate.le_sum_of_subadditive {α : Type} [Fintype α] {c : α → Posn} {ℓ'} {g : L.Sub Unit → ℝ} (T : Tiling ℓ ℓ' c) (p : 0 ≤ h) (z : g ⊤ = 0)
    (k : ∀ φ ψ, OpenProfile φ → OpenProfile ψ → φ ⊓ ψ = 0 → φ + ψ ≤ strip s ℓ h → g (F.K (φ + ψ)) ≤ g (F.K φ) + g (F.K ψ)) :
    g (F.K (strip s ℓ h)) ≤ ∑ i, g (F.K (strip (s + c i) ℓ' h)) := by
  have key (S : Finset α) : ∑ i ∈ S, strip (s + c i) ℓ' h ≤ strip s ℓ h ∧ g (F.K (∑ i ∈ S, strip (s + c i) ℓ' h)) ≤ ∑ i ∈ S, g (F.K (strip (s + c i) ℓ' h)) := by
    induction S using Finset.cons_induction with
    | empty => exact ⟨(profile_strip p).nonneg, by simp [z]⟩
    | cons i S n j =>
      have d := (inf_comm ..).trans (sum_inf_eq_zero (s := S) (profile_strip p).nonneg fun _ m => strip_inf_strip p p (T.disjoint s (ne_of_mem_of_not_mem m n)))
      have l := sup_eq_add d ▸ sup_le (strip_le_strip p le_rfl (T.subset s i)) j.1
      simp only [Finset.sum_cons]
      exact ⟨l, (k _ _ (openProfile_strip p) (.sum fun _ _ => openProfile_strip p) d l).trans (add_le_add le_rfl j.2)⟩
  rw [F.K_congr (φ := strip s ℓ h) (ψ := ∑ i, strip (s + c i) ℓ' h) (by profile) (by profile) (T.indicator_ae ..)]; exact (key _).2

theorem Moderate.le_avg_of_subadditive {g : L.Sub Unit → ℝ} (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : 0 < h) (z : 0 < n) (t : g ⊤ = 0)
    (k : ∀ φ ψ, OpenProfile φ → OpenProfile ψ → φ ⊓ ψ = 0 → φ + ψ ≤ strip s ℓ h → g (F.K (φ + ψ)) ≤ g (F.K φ) + g (F.K ψ)) :
    F.width / (ℓ * h) * g (F.K (strip s ℓ h)) ≤ avg n s ℓ fun σ => F.width / (piece ℓ n * h) * g (F.K (strip σ (piece ℓ n) h)) := by
  have := l.1; have := F.width_pos
  rw [avg_mul, avg]; grw [← le_sum_of_subadditive F (tiling_node l z) p.le t k]; exact le_of_eq (by unfold piece; field_simp)

theorem Moderate.mark_append (p : Profile φ) (q : Profile ψ) (d : φ ⊓ ψ = 0) (o : On F.sitesᶜ N) :
    N ⊔ (F.K (φ + ψ)).pow ι = (N ⊔ (F.K φ).pow ι) ⊓ (N ⊔ (F.K ψ).pow ι) := by
  rw [F.K_add p q d]; exact RiemannRochFamily.sup_pow_inf (F.indep_K o _) (F.indep_K o _)

theorem Factor.jets_le_avg (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : 0 < h) (z : 0 < n) (o : On F.sitesᶜ N) :
    F.jets (strip s ℓ h) U N ≤ avg n s ℓ fun σ => F.jets (strip σ (piece ℓ n) h) U N := by
  have := l.1
  simp (disch := positivity) only [jets, mass_strip, ← div_mul_eq_mul_div]
  exact le_avg_of_subadditive F (g := fun K => exc U (N ⊔ K.pow ι)) l p z (by simp) fun _ _ a b d _ => mark_append F a.profile b.profile d o ▸ excess_inf_le₂ ..

theorem Factor.jets_le_tiles {α : Type} [Fintype α] {c : α → Posn} (T : Tiling 1 ℓ c) (p : 0 < h) (o : On F.sitesᶜ N) :
    F.jets (strip s 1 h) U N ≤ ℓ * ∑ i, F.jets (strip (s + c i) ℓ h) U N := by
  have := T.pos; have := F.width_pos
  simp (disch := positivity) only [jets, mass_strip, ← Finset.sum_div, ← Finset.mul_sum]
  grw [← le_sum_of_subadditive F (g := fun K => exc U (N ⊔ K.pow ι)) T p.le (by simp) fun _ _ a b d _ => mark_append F a.profile b.profile d o ▸ excess_inf_le₂ ..]
  exact le_of_eq (by field)

variable [Q.Crossings]

namespace Regular
variable (r : Q.Regular x) (t : 0 < θ)
include r t

theorem sup_adjacent (p : Profile φ) (q : OpenProfile ψ) (z : φ ⊓ ψ = 0) (le : φ + ψ ≤ strip s ℓ h) (l : sideOf ℓ ≤ 2⁻¹) (m : mass (φ + ψ) ≤ F.width) :
    Q.red x θ (F.K φ) ⊔ Q.red x θ (F.K ψ) = ⊤ := by
  have d := mul_pos t r.pos
  have k := Crossings.length F (χ := 0) r.pos .zero p q.profile (openProfile_iff.1 q).2.2.1 z (by rwa [zero_add]) le_rfl d.le
  rw [← sup_eq_add z, sup_le_iff] at le
  have c (n : ℤ) : cross (n • x.1.frob) φ ψ = 0 := integral_eq_zero_of_ae <| .of_forall fun σ => by
    have : 2⁻¹ < log x.1 := by grw [← x.1.2.two_le]; push_cast; linarith [log_two_gt_d9]
    by_contra e; simp only [Pi.zero_apply, mul_eq_zero, not_or] at e
    have a := (p.nonneg _).lt_of_ne' e.1.2; have b := (q.profile.nonneg _).lt_of_ne' e.2
    have u := mem_of_strip (a.trans_le (le.1 _)).ne'; have v := mem_of_strip (b.trans_le (le.2 _)).ne'
    rw [Prod.fst_add, Prod.smul_fst, RayPrime.frob_fst, zsmul_eq_mul] at v
    obtain i | i | rfl : (n : ℝ) ≤ -1 ∨ 1 ≤ (n : ℝ) ∨ n = 0 := by norm_cast; omega
    · nlinarith
    · nlinarith
    · rw [zero_smul, add_zero] at b; exact (lt_min a b).ne' (congrFun z σ)
  simp only [c, tsum_zero, zero_add, Factor.T_width, inf_top_eq, excTo_eq_reductionRankModulo, r.reductionRankModulo_eq t, exc] at k
  have e := F.rk_K q.profile (by linarith [mass_add p q.profile, p.mass_nonneg])
  refine eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ (mul_pos d F.width_pos))
  simp only [rk_top, Nat.card_unique, Nat.cast_one, Spec.rk_eq] at k ⊢
  nlinarith

theorem red_append (p : Profile φ) (q : OpenProfile ψ) (z : φ ⊓ ψ = 0) (le : φ + ψ ≤ strip s ℓ h) (l : sideOf ℓ ≤ 2⁻¹) (m : mass (φ + ψ) ≤ F.width)
    (o : On F.sitesᶜ N) : Q.red x θ (N ⊔ (F.K (φ + ψ)).pow ι) = Q.red x θ (N ⊔ (F.K φ).pow ι) ⊓ Q.red x θ (N ⊔ (F.K ψ).pow ι) := by
  rw [mark_append F p q.profile z o, ← Motives.redAt_sup_iff]
  refine le_antisymm ?_ (Lax.sup_le ..)
  rw [F.red_sup_K o, F.red_sup_K o, sup_sup_sup_comm (Q.red x θ N), ← Lin.Sub.pow_sup, r.sup_adjacent F t p q z le l m]; simp

theorem far_off (p : Profile φ) (z : 0 < mass φ) (m : mass φ ≤ F.width) (a : On F.sitesᶜ X) (o : On F.sitesᶜ N) : F.far x θ φ X N = Q.reductionRankModulo x θ X N := by
  have := Q.reductionRankModulo_sup_pow x θ a o (F.on_K φ)
  rw [r.reductionRankModulo_eq t, F.red_sup_K a, F.red_sup_K o, exc, sup_assoc, sup_eq_right.2 (le_sup_right (a := Q.red x θ N)), ← exc, F.corank_kernel_eq_mass_div_width p m] at this
  rw [r.far_eq F t o, this]; field_simp [F.width_ne_zero]

theorem far_le (p : Profile φ) (z : 0 < mass φ) (m : mass φ ≤ F.width) (a : On F.sitesᶜ X) (o : On F.sitesᶜ N) :
    F.far x θ φ U N ≤ F.jets φ U X + Q.reductionRankModulo x θ X N := by
  have := F.width_pos
  grw [← F.far_le_jets (x := x) (θ := θ) p, ← r.far_off F t p z m a o]
  simp only [r.far_eq F t, a, o, ← mul_add]; gcongr
  grw [excess_triangle₄ _ (Q.red x θ X ⊔ (Q.red x θ (F.K φ)).pow ι), excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero]

theorem kernel_le (p : Profile φ) (z : 0 < mass φ) (m : mass φ ≤ F.width) (a : On F.sitesᶜ X) (o : On F.sitesᶜ N) :
    F.far x θ φ U ⊥ - F.far x θ φ U N ≤ F.jets φ U X + (rk X - Q.reductionRankModulo x θ X N) := by
  have := F.width_pos
  have bot : On F.sitesᶜ (⊥ : L.Sub ι) := Class.bot _
  have e : rk X = F.far x θ φ X ⊥ := by simp [r.far_off F t p z m a bot, r.reductionRankModulo_eq t]
  grw [← F.far_le_jets (x := x) (θ := θ) p, ← r.far_off F t p z m a o, e]
  simp only [r.far_eq F t, a, o, bot, ← mul_sub, ← mul_add, Lax.map_bot, bot_sup_eq, ← excess_inf_of_le₄ le_sup_right]; gcongr
  set K := (Q.red x θ (F.K φ)).pow ι
  grw [excess_triangle₄ _ ((Q.red x θ X ⊔ K) ⊓ (Q.red x θ N ⊔ K)), excess_inf_right_le]
  simp only [excess_inf_of_le₄ le_sup_right]; simp [exc, sup_assoc]

end Regular

variable {F}

theorem Factor.Sharp.le_avg (k : F.Sharp θ ε ψ (strip s ℓ h) U N x) (t : 0 < θ) (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : 0 < h) (m : ℓ * h ≤ F.width) (z : 0 < n)
    (o : On F.sitesᶜ N) {X : Posn → L.Sub ι} (a : ∀ σ, On F.sitesᶜ (X σ)) :
    F.jets ψ U N - ε ≤ avg n s ℓ (fun σ => F.jets (strip σ (piece ℓ n) h) U (X σ) + Q.reductionRankModulo x θ (X σ) N) ∧
    F.jets ψ U ⊥ - F.jets ψ U N - ε ≤ avg n s ℓ fun σ => F.jets (strip σ (piece ℓ n) h) U (X σ) + (rk (X σ) - Q.reductionRankModulo x θ (X σ) N) := by
  have r := k.regular; have ⟨l, short⟩ := l; have w := F.width_pos
  have one := And.intro l short
  have bot : On F.sitesᶜ (⊥ : L.Sub ι) := Class.bot _
  have pos (σ) : 0 < mass (strip σ (piece ℓ n) h) := by rw [mass_strip] <;> positivity
  have fits (σ) : mass (strip σ (piece ℓ n) h) ≤ F.width := by grw [mass_strip (by positivity), piece_le l.le z, div_le_self l.le (Nat.one_le_cast.2 z), m]
  have split (Z) {N : L.Sub ι} (o : On F.sitesᶜ N) := le_avg_of_subadditive F (s := s) (g := fun K => exc Z (Q.red x θ (N ⊔ K.pow ι))) one p z (by simp)
    fun _ _ u v d e => r.red_append F t u.profile v d e short
      ((mass_mono (u.add v).profile (profile_strip p.le) e).trans ((mass_strip l.le).trans_le m)) o ▸ excess_inf_le₂ ..
  constructor
  · refine k.image.trans (le_trans ?_ (avg_mono fun σ _ => r.far_le F t (by profile) (pos σ) (fits σ) (a σ) o))
    simpa (disch := positivity) only [Factor.far, r.reductionRankModulo_eq t, mass_strip, ← div_mul_eq_mul_div] using split (Q.red x θ U) o
  · refine k.kernel.trans (le_trans ?_ (avg_mono fun σ _ => r.kernel_le F t (by profile) (pos σ) (fits σ) (a σ) o))
    simp only [r.far_eq F t, o, bot, ← mul_sub, Lax.map_bot, bot_sup_eq, ← excess_inf_of_le₄ le_sup_right]
    simp (disch := positivity) only [mass_strip]
    have := fun Z => split Z bot; simp only [bot_sup_eq, Lax.map_pow] at this
    refine (this _).trans ?_
    unfold avg; gcongr with j; dsimp only; gcongr
    exact F.K_anti (by profile) (by profile) (strip_le_strip p.le le_rfl ((tiling_node one z).subset ..))

end RankTwoForms.Square
