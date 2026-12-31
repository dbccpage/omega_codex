import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.CountLowerBounds
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.ChangeOfBasis
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines.Thin
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Finset Polynomial Points.Grid Component.JetRanks
open Integers.Orbits (Ordinary)

variable {τ : Scale} {Q : Width τ} {R : (τ → Motives.Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M k : ℕ}
  {E : Plane B 𝒜 M} {κ γ : Type} [Finite κ] [Fintype γ] {ε a σ : ℝ} [PolyClosed R] [Q.Linear] (G : Disc E γ ε) [g : G.Good]

theorem le_count (h : ∀ c, rk (G.A c) = 1 - σ) (s : 0 ≤ σ) (p : 0 < a) (l : a ≤ Fintype.card γ * ε) (fit : a ≤ Nat.card κ) :
    σ * (a - ε) ≤ 𝒜.res.count (red (G.rel κ)) a := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos p g.pos))
  have lt : k * ε < a := (lt_div_iff₀ g.pos).1 (Nat.lt_ceil.1 (by omega))
  grw [← G.count_ball p.le, ← G.le_count h (Nat.cast_le.1 (le_of_mul_le_mul_right (lt.le.trans l) g.pos)) lt (lt.le.trans fit),
    (div_le_iff₀ g.pos).1 (Nat.ceil_le.1 e.le)]
  simp [add_mul]

theorem act_rel_le (c) : (G.val κ c).act (lat (G.rel κ)) ≤ (lat (G.A c)).pow κ ⊓ sub (𝒜.polys κ ε) := by
  rw [← lat_pow]; refine le_inf (le_inf ?_ ((act_mono _ (lat_le_ball _)).trans (E.act_ball _ 0))) ?_
  · rw [act_le_iff, Lax.map_pow, ← G.cond_eq]; exact (lat_le_sub _).trans (sub_le_sub_iff_le.2 (inf_le (mem_univ c)))
  have : (𝒜.cut κ ε).comp (G.val κ c) = G.val κ c := by
    rw [E.cut_eq, E.op_comp]; refine E.op_congr (.of_forall fun j F => funext fun l => ?_)
    rw [LinearMap.comp_apply, cut_apply, ite_eq_left_iff]; intro h; ext k
    rw [ofOper_apply, valAt_apply, (degree_lt_iff_coeff_zero ..).1 (Component.JetRanks.degree_mod_lt ..) _ (not_lt.1 h)]; rfl
  rw [← this, act_comp, Acts.polys, ← act_sub]; exact act_mono _ (by simp)

theorem rankModulo_rel_le_sum_excMod {A : K.Sub Unit} (o : On E.allᶜ A) (h : rk A = 1 - σ) (f : Fin k ↪ γ) (p : 0 < a) (l : a ≤ k * ε) (l' : k * ε ≤ 2 * a) (thin : ε ≤ a)
    (fit : 2 * a ≤ Nat.card κ) : exc (red (G.rel κ)) ((red A).pow κ ⊔ 𝒜.res.deep κ a) ≤ 3 * ε * ∑ c, excMod (3 * a * E.unit) (G.A (f c)) A + σ * ε := by
  let H : Disc E (Fin k) ε := ⟨G.π, (G.ζ <| f ·), fun _ => A⟩
  have : H.Good := ⟨g.pos, g.prime, fun _ _ n => g.apart (f.injective.ne n), fun _ => o⟩
  have u := E.unit_pos; have o' {A : K.Sub Unit} (o : On E.allᶜ A) : On 𝒜.sitesᶜ A := On.mono o (by simp [Plane.all])
  refine (excess_triangle₄ _ (red (H.rel κ)) _).trans (add_le_add ?_ ?_)
  · have le := H.level_le (κ := κ) (Θ := a * E.unit) (ball 0) (by simpa using l') fit
    rw [twist_ball, ball_pow, add_zero, sup_comm, show a * E.unit + 2 * a * E.unit = 3 * a * E.unit by ring] at le
    have one (c) : len (lat (G.rel κ)) ((H.val κ c).submodulePreimage ((twist (3 * a * E.unit) (ball 0) ⊔ sub A).pow κ)) ≤
        ε * (3 * a * E.unit * excMod (3 * a * E.unit) (G.A (f c)) A) := by
      have : Avoids 𝒜.sites (sub A) := ⟨lies_sub.2 (o' o)⟩; have : Avoids 𝒜.sites (lat (G.A (f c))) := ⟨lies_lat.2 (o' (g.off _))⟩
      rw [len_preact]; refine (len_mono_left (act_rel_le G (f c)) _).trans_eq ?_
      rw [len_pow_inf 𝒜.on_polys _ _ within_of_full, 𝒜.rk_polys g.pos.le (by linarith), mul_excMod _ _, twist_ball, add_zero, sup_comm]
    refine (red_le_excMod _ _ (mul_pos p u)).trans (le_of_mul_le_mul_left ?_ (mul_pos p u))
    rw [mul_excMod _ _]; refine ((len_mono_right _ le).trans ((len_finsetInf_le _ _ _ fun _ _ => within_of_full).trans (sum_le_sum fun c _ => one c))).trans_eq ?_
    simp only [← mul_sum]; ring
  have le : (red A).pow κ ≤ red (H.rel κ) := by
    rw [← Lax.map_pow]; refine Lax.mono _ (Finset.le_inf fun c _ => sub_le_sub_iff_le.1 ?_)
    rw [H.cond_eq, ← act_le_iff, Lax.map_pow]; exact E.act_le (sub A) (o := ⟨lies_sub.2 o⟩) _
  have c := le_count (κ := κ) H (fun _ => h) (by simpa [h] using rk_mono (le_top (a := A))) p (by simpa) (by linarith)
  have r := rk_sup_pow (X := 𝒜.res.deep κ a) ⟨_, (𝒜.on_res_oper (.jet .zero (Q.len a))).preimage (Class.bot _), red.on (o' o)⟩
  rw [Acts.rk_deep _ p.le, min_eq_left (by linarith), Spec.rk_eq, h, sup_comm] at r; rw [Acts.count_eq] at c
  rw [exc, ← sup_assoc, sup_of_le_left le]; linarith

end RankTwoForms.Congruence.Fibre.Lines.Thin
