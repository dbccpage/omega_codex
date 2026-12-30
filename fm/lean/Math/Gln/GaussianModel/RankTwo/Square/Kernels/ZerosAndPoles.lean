import Gln.GaussianModel.RankTwo.Square.Kernels.SharpLiouville
import Gln.GaussianModel.RankTwo.Square.Kernels.TriangleRule
import Gln.GaussianModel.RankTwo.Square.Kernels.Jets

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set Real

theorem le_ht_of_pow {L : Lin} [World L] {K' K : L.Sub Unit} {c d : ℝ} (h : ∀ X, Bdl X → K' ≤ X → X ≤ K → c * rk X + d ≤ ht X) (ι : Type) [i : Finite ι] :
    ∀ X : L.Sub ι, Bdl X → K'.pow ι ≤ X → X ≤ K.pow ι → c * rk X + Nat.card ι * d ≤ ht X := by
  refine Finite.induction_empty_option (P := fun ι => ∀ [Finite ι] (X : L.Sub ι), Bdl X → K'.pow ι ≤ X → X ≤ K.pow ι → c * rk X + Nat.card ι * d ≤ ht X)
    (fun {α β} e ih _ X b l u => ?_) (fun X b _ _ => ?_) (fun {α} _ ih _ X b l u => ?_) ι
  · have := Finite.of_equiv _ e.symm
    simpa [ht_reindex _ b, Nat.card_congr e] using ih (X.reindex e.symm) (Bdl.reindex b) (fun x m => l (by simp_all))
      fun x m => mem_pow.2 fun a => by simpa using mem_pow.1 (u m) (e a)
  · simp [show X = ⊥ by ext x; simp [Subsingleton.elim x 0]]
  let f : Mat (Option α) α := .pull some; let g : Mat (Option α) Unit := .pull fun _ => none
  have k : Bdl (X ⊓ ker f) := by in_class
  have h₁ := ih (X.map f) (Bdl.map b) (fun x m => ⟨(·.elim 0 x), l (by simpa [Option.forall] using m), by simp [f]⟩) (map_le_iff.2 (u.trans (pow_le_comap _ f)))
  have h₂ := h ((X ⊓ ker f).map g) (Bdl.map k) (fun x m => mem_map.2 ⟨(·.elim (x ()) 0), ⟨l (by simpa [Option.forall] using m), by simp [f]⟩, by simp [g]⟩)
    (map_le_iff.2 (inf_le_left.trans (u.trans (by simpa using pow_le_comap K g))))
  rw [rk_map_eq fun x m z => by simp_all [f, g, funext_iff, Option.forall]] at h₂
  rw [← rk_exact f X, Finite.card_option]; push_cast
  linarith [ht_exact f b, ht_map_le g k]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {η w : ℝ} {φ : Posn → ℝ} {U : L.Sub ι}

theorem Factor.colength_le [Q.Kernels] (F : Q.Factor) (f : Q.Tame φ) (u : Bdl U) (l : w ≤ F.width) :
    ∫ v, colength U ((F.K φ ⊓ F.T w).pow ι) v ≤ ht U + comass φ * exc ((F.K φ ⊓ F.T w).pow ι) U + Nat.card ι * (Q.E φ / F.width) := by
  have k : Bdl ((F.K φ ⊓ F.T w).pow ι) := Bdl.pow (F.bundle_kernel_inf_truncation f w)
  have h : ht (F.K φ ⊓ F.T w) - comass φ * rk (F.K φ ⊓ F.T w) ≤ Q.E φ / F.width :=
    (le_div_iff₀ F.width_pos).2 (by have := F.ht_K_T_le f l; rw [← F.rk_K_T_max f.profile l] at this; linarith)
  have := integral_colength_le u k
  rw [ht_pow (F.bundle_kernel_inf_truncation f w)] at this
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm _ U, rk_pow]
  linarith [Kernels.comass_le_ht F f.profile (Bdl.inf u k) (inf_le_right.trans (pow_mono inf_le_left)), ht_nonneg (Bdl.sup u k),
    mul_le_mul_of_nonneg_left h (Nat.card ι).cast_nonneg]

theorem Factor.stepanov [Q.Kernels] (F : Q.Factor) (f : Q.Tame φ) (u : Bdl U) (l : w ≤ F.width) {J : L.Place → ℝ} (i : Integrable J) (p : 0 ≤ᵐ[volume] J) :
    (∫ v, J v) * exc U ((F.K φ ⊓ F.T w).pow ι) - excMod J U ((F.K φ ⊓ F.T w).pow ι) ≤
      ht U + comass φ * exc ((F.K φ ⊓ F.T w).pow ι) U + Nat.card ι * (Q.E φ / F.width) := by
  rw [← integral_mul_const, excMod, ← integral_sub (i.mul_const _) (integrable_excessUpToDepth _ _ i)]
  refine (integral_mono_ae ((i.mul_const _).sub (integrable_excessUpToDepth _ _ i)) (integrable_colength ..) ?_).trans (F.colength_le f u l)
  filter_upwards [ae_le_excTo u (Bdl.pow (F.bundle_kernel_inf_truncation f w)), p] with v h p using sub_le_comm.1 (h _ p)

variable (Q) in
theorem poles (e : 0 < η) : ∃ δ > 0, ∀ (ι : Type) [Finite ι] (F : Q.Factor) (t : Posn) (ℓ h : ℝ) (U B : L.Sub ι), 0 < ℓ → ℓ ≤ δ → 0 < h → h ≤ δ * ℓ * F.width →
    Bdl U → Bdl B → On F.sitesᶜ B → F.width * (ht (B ⊔ (F.K (strip t ℓ h)).pow ι) - ht (U ⊔ (B ⊔ (F.K (strip t ℓ h)).pow ι))) ≤
      ℓ * h * (ht B + F.width * exp t.1 * (F.jets (strip t ℓ h) U B + η * Nat.card ι)) := by
  obtain ⟨δ', p', slopes⟩ := Q.exists_slopesGe (half_pos e)
  obtain ⟨C, c, energy⟩ := Q.exists_E_strip
  obtain ⟨δ, p, δ₁, δ₂, δ₃⟩ := ((eventually_lt_nhds one_pos).and ((eventually_le_nhds p').and
    ((show Continuous fun δ => exp (sideOf δ) + C * δ by fun_prop).continuousAt (x := 0).eventually_lt_const (u := 1 + η / 2) (by simpa)))).exists_gt
  refine ⟨δ, p, fun ι _ F t ℓ h U B ℓ₀ ℓ₁ h₀ h₁ u b o => ?_⟩
  have w := F.width_pos; have f : Q.Tame (strip t ℓ h) := Q.tame_strip h₀.le; have k := F.bundle_K f
  have m : mass (strip t ℓ h) = ℓ * h := mass_strip ℓ₀.le
  have cork := F.corank_kernel_eq_mass_div_width f.profile (by grw [m, h₁, ℓ₁.trans δ₁.le, δ₁, ℓ₁.trans δ₁.le]; simp)
  have low := le_ht_of_pow (K' := F.K (strip t ℓ h)) (K := ⊤) (c := -((1 - η / 2) * F.width * exp t.1)) (d := (1 - η / 2) * F.width * exp t.1)
    (fun X x l _ => by
      have := slopes F _ t ℓ h w le_rfl ℓ₀ (ℓ₁.trans δ₂) h₀ (by grw [h₁, δ₂, ℓ₁, δ₁]; simp) X x (by simpa) (by simp)
      simp at this; linarith) ι (U ⊔ (B ⊔ (F.K (strip t ℓ h)).pow ι)) (by in_class) (by order) (by simp)
  have high : ht (F.K (strip t ℓ h)) ≤ (1 + η / 2) * (ℓ * h * exp t.1) := by
    grw [F.ht_K_le f, comass_strip_le ℓ₀.le h₀.le, energy t ℓ h ℓ₀.le (by linarith) h₀.le, ← δ₃]
    calc _ ≤ exp (t.1 + sideOf δ) * (ℓ * h) + C * exp t.1 * (h * (δ * ℓ * F.width)) / F.width := by rw [sq]; gcongr
      _ = _ := by rw [exp_add]; field_simp
  have r : rk (U ⊔ (B ⊔ (F.K (strip t ℓ h)).pow ι)) = Nat.card ι - ℓ * h / F.width * (Nat.card ι - rk B - F.jets (strip t ℓ h) U B) := by
    rw [Factor.jets, exc, rk_sup_pow (F.indep_K o _), ← sub_sub_cancel 1 (rk (F.K _)), cork, m]; field_simp; ring
  have n := sub_nonneg.2 (rk_le_card B)
  grw [ht_sup_pow b k (F.indep_K o _), high, ← low, r, cork, m]
  have := F.jets_nonneg f.profile U B; have := rk_nonneg B
  refine le_of_sub_nonneg (le_of_le_of_eq (show 0 ≤ ℓ * h * F.width * exp t.1 * η * (rk B + F.jets (strip t ℓ h) U B / 2) by positivity) ?_)
  field_simp; ring

end RankTwoForms.Square
