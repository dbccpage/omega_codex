import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.FixedLengthStrips
import Gln.GaussianModel.RankTwo.Square.Margins.SmoothProfiles

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square HugePrime

structure IsPlateau (ψ : Posn → ℝ) (ℓ θ γ : ℝ) : Prop where
  profile : Square.Profile ψ
  le : ∀ u ∈ closure (boxAt 0 ℓ), θ ≤ ψ u
  mass_le : Square.mass ψ ≤ (1 + γ) * (ℓ * θ)
  thick : 0 < θ
  long : 0 < ℓ
  short : sideOf ℓ ≤ γ
  small : γ ≤ 1 / 2

variable {ψ : Posn → ℝ} {ℓ θ γ h k : ℝ}

theorem exists_plateau (t : 0 < θ) (l : 0 < ℓ) (s : sideOf ℓ ≤ γ) (g : γ ≤ 1 / 2) : ∃ ψ M, Gentle 1 M ψ ∧ IsPlateau ψ ℓ θ γ := by
  obtain ⟨ψ, e, one, -, -, m⟩ := exists_plateau_box.choose_spec.2 0 l (by linarith [le_sideOf ℓ]) ((sideOf_pos l).trans_le s) (by linarith)
  replace e := (e.widen (R' := 1) (by simp; linarith)).smul t.le
  exact ⟨_, _, e, e.profile, fun u m => by simp [one u m], by rw [Square.mass_smul]; nlinarith, t, l, s, g⟩

theorem mem_of_closure {u : Posn} (m : u ∈ closure (boxAt 0 ℓ)) : u.1 ∈ Set.Icc 0 (sideOf ℓ) :=
  closure_minimal (t := Prod.fst ⁻¹' _) (fun _ m => by simpa using Set.Ioo_subset_Icc_self m.1) (isClosed_Icc.preimage continuous_fst) m

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {Φ : HugePrime Q W} {F : Q.Factor} {ι : Type} [Finite ι] {R : Posn → Φ.K.Mod ι} {Z : L.Sub ι}

namespace IsPlateau
variable (p : IsPlateau ψ ℓ θ γ)
include p

theorem strip_le : strip 0 ℓ θ ≤ ψ := fun u => by
  rw [strip_apply]; split_ifs with n; exacts [p.le u (subset_closure (mem_boxAt.2 n)), p.profile.nonneg u]

theorem le_mass : ℓ * θ ≤ Square.mass ψ := (mass_strip p.long.le).ge.trans (Square.mass_mono (profile_strip p.thick.le) p.profile p.strip_le)

theorem far (e : Φ.unit * θ = k) (pos : 0 < h) (thin : h ≤ γ * θ) (wide : 2 * Square.mass ψ ≤ F.width) (X : L.Sub ι) :
    k * (F.width * exc X ((F.K ψ).pow ι)) ≤
      Square.mass ψ * (F.width / (ℓ * h) * len (lat (Φ.old X)) (ball k ⊔ sub ((Φ.probe F (strip 0 ℓ h) 0).pow ι)) + 5 * Nat.card ι * γ * k) := by
  have ⟨_, _, m, t, l, s, g⟩ := p
  have := (sideOf_pos l).trans_le s; have w := F.width_pos; have k0 : 0 < k := e ▸ mul_pos Φ.unit_pos t
  have a := Φ.far_image F X 0 g l s pos thin (by nlinarith [p.le_mass, mul_pos l t])
  have b := F.width_mul_exc_kernel_le (profile_strip (ξ := 0) (ℓ := ℓ) t.le) p.profile
  have c := excess_triangle₄ X ((F.K (strip 0 ℓ θ)).pow ι) ((F.K ψ).pow ι)
  rw [Prod.fst_zero, exp_zero, mul_one, e, Factor.jets, bot_sup_eq, mass_strip l.le, div_le_iff₀ (by positivity), excMod, sup_comm] at a
  rw [sup_of_le_right p.strip_le, mass_strip l.le] at b
  rw [excess_pow] at c
  have := len_nonneg (lat (Φ.old X)) (ball k ⊔ sub ((Φ.probe F (strip 0 ℓ h) 0).pow ι))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.le_mass (by positivity))
  linear_combination (norm := (field_simp; ring_nf; rfl)) k * (a + F.width * c + (Nat.card ι : ℝ) * (b + m))

theorem full (e : Φ.unit * θ = k) (z : Φ.IsTaylor F ψ (γ * (ℓ * θ)) R Z) (r : Φ.Family F.sitesᶜ R) (n : ∀ u ∈ closure (boxAt 0 ℓ), len (R 0) (R u ⊔ ball k) ≤ γ * k) :
    k * (Nat.card ι * Square.mass ψ - F.width * exc Z ((F.K ψ).pow ι)) ≤ Square.mass ψ * (len (ball 0) (R 0 ⊔ ball k) + (2 * Nat.card ι + 2) * γ * k) := by
  have ⟨_, _, m, t, l, s, g⟩ := p
  have := (sideOf_pos l).trans_le s; have u0 := Φ.unit_pos; have k0 : 0 < k := e ▸ mul_pos u0 t
  have le := r.le
  have a : ℓ * ((len (R 0) (ball k) - (Nat.card ι + 1) * γ * k) / Φ.unit) ≤ Φ.total ψ R := by
    refine le_trans ?_ (setIntegral_le_integral (s := boxAt 0 ℓ) (r.integrable p.profile) (.of_forall fun u => div_nonneg (len_nonneg ..) (by positivity)))
    refine le_trans (by simp [l.le]; rfl) (setIntegral_ge_of_const_le measurableSet_boxAt (by simp) (fun u i => ?_) (r.integrable p.profile).integrableOn)
    replace i := subset_closure i
    have a := len_triangle (R 0) (R u ⊔ ball k) (ball k)
    have b := (len_mono_left (le u) (ball k)).trans_eq (len_ball_ball k0.le)
    have c : len (R u) (ball k) ≤ len (R u) (ball (Φ.depth ψ u)) := by
      gcongr; rw [← e, HugePrime.depth]; exact mul_le_mul (le_mul_of_one_le_right u0.le (one_le_exp (mem_of_closure i).1)) (p.le u i) t.le (by positivity)
    rw [len_sup] at a
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ (exp u.1), ← exp_neg]
    gcongr
    have d := len_nonneg (R u) (ball k)
    linear_combination a + n u i + γ * b + exp (-u.1) * c + len (R u) (ball k) * (add_one_le_exp (-u.1) + (mem_of_closure i).2 + s)
  have b := len_eq_of_le_left (le 0) (ball k)
  rw [len_ball_ball k0.le] at b
  have := len_nonneg (ball 0) (R 0 ⊔ ball k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.le_mass (by positivity))
  subst e
  linear_combination (norm := (field_simp; ring_nf; rfl)) Φ.unit * θ * (a + z.full + (Nat.card ι : ℝ) * m) + ℓ * θ * b

theorem into (e : Φ.unit * θ = k) (z : Φ.IsTaylor F ψ (γ * (ℓ * θ)) R Z) (r : Φ.Family F.sitesᶜ R)
    (n : ∀ u ∈ closure (boxAt 0 ℓ), len (R u) (R 0 ⊔ ball k) ≤ γ * k) : ∀ᶠ h in 𝓝[>] 0,
      F.width / (ℓ * h) * len (lat (Φ.old Z)) (R 0 ⊔ ball k ⊔ sub ((Φ.probe F (strip 0 ℓ h) 0).pow ι)) ≤ 2 * γ * k := by
  have ⟨_, _, _, t, l, s, g⟩ := p
  have := (sideOf_pos l).trans_le s; have u0 := Φ.unit_pos; have le := r.le
  filter_upwards [z.toInto.long r l (by linarith)] with h a
  replace a := a (fun _ => θ) (γ * θ) _ (r.lies 0) fun u i => by
    have : k ≤ Φ.depth ψ u := e ▸ mul_le_mul (le_mul_of_one_le_right u0.le (one_le_exp (mem_of_closure i).1)) (p.le u i) t.le (by positivity)
    rw [show Φ.depth (fun _ => θ) 0 = k by simpa [HugePrime.depth], len_sup_of_le (le_sup_of_le_right (ball_le_ball this))]
    linear_combination n u i - γ * e
  rw [outside_eq, HugePrime.depth, Prod.fst_zero, exp_zero, mul_one, e, mass_strip l.le, div_mul_eq_mul_div, div_le_iff₀ u0] at a
  have b : exp (sideOf ℓ) * ℓ ≤ 1 := by rw [← le_div_iff₀' (exp_pos _), one_div, ← exp_neg]; linarith [add_one_le_exp (-sideOf ℓ), le_sideOf ℓ]
  linear_combination a + γ * θ * Φ.unit * b + 2 * γ * e

end IsPlateau
end RankTwoForms.Integers.Frames
