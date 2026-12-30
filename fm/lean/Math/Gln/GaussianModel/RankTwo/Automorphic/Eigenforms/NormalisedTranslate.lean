import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.NormalisedForms
import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.WhittakerModel

noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms.Statement GaussianFoundations.Ideles MeasureTheory Whittaker
open Matrix.GeneralLinearGroup (map upperRightHom)
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F)

theorem exists_translate (h : GA F) {𝔞 : Ideal (𝓞 F)} (n : 𝔞 ≠ ⊥) :
    ∃ g : Eigenform F, (∀ x, g.φ x = f.φ (x * h)) ∧ 𝔞 ∣ g.level ∧ g.α + g.β = f.α + f.β := by
  obtain ⟨d, z, w⟩ := exists_denom h
  have s : Ideal.span {(d : 𝓞 F)} ≠ ⊥ := by simpa
  obtain ⟨𝔪, ne, a, b, l⟩ : ∃ 𝔪 ≠ ⊥, 𝔞 ∣ 𝔪 ∧ f.level ∣ 𝔪 ∧
      ∀ v : Place F, ‖(d : v.adicCompletion F)‖⁻¹ * absAt v 𝔪 * ‖(d : v.adicCompletion F)‖⁻¹ ≤ absAt v f.level := by
    refine ⟨𝔞 * f.level * (.span {(d : 𝓞 F)} * .span {(d : 𝓞 F)}), mul_ne_zero (mul_ne_zero n f.level_ne_bot) (mul_ne_zero s s),
      (dvd_mul_right ..).mul_right _, (dvd_mul_left ..).mul_right _, fun v => ?_⟩
    have : ‖(d : v.adicCompletion F)‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 z)
    rw [absAt_mul (mul_ne_zero n f.level_ne_bot) (mul_ne_zero s s), absAt_mul n f.level_ne_bot, absAt_mul s s, absAt_span (by simpa)]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_natCast]
    exact le_of_eq_of_le (by field_simp) (mul_le_of_le_one_left (absAt_pos v f.level).le (absAt_le_one v 𝔞))
  refine ⟨{ f with
    φ x := f.φ (x * h), level := 𝔪, level_ne_bot := ne
    ne_zero e := f.ne_zero (funext fun x => by simpa using congrFun e (x * h⁻¹))
    continuous := f.continuous.comp (continuous_mul_const h)
    bounded := f.bounded.imp fun _ b _ => b _
    left γ g := by rw [mul_assoc, f.left]
    central z g := by rw [mul_assoc, f.central]
    cuspidal μ _ g := by simpa only [mul_assoc] using f.cuspidal μ (g * h)
    det v ϖ n := f.det v ϖ (mt (·.trans b) n)
    right g k m := ?_, hecke v ϖ n u g := ?_ }, fun _ => rfl, a, rfl⟩
  · replace m := mem_congruence.1 ((mem_congruence_iff ne).2 m)
    refine Eq.trans (by simp [mul_assoc]) (f.invariant (g * h) (k := h⁻¹ * k * h) (mem_congruence.2 ⟨by simp [m.1], fun v => ?_⟩))
    have := Near.conj (m.2 v) (w v).1 (w v).2
    rw [map_mul, map_mul, map_inv]; exact ⟨fun i j => (this.1 i j).trans (l v), fun i j => (this.2 i j).trans (l v)⟩
  · have l : ‖(d : v.adicCompletion F)‖⁻¹ ≤ 1 := by have := l v; rw [absAt_eq_one n] at this; nlinarith [absAt_le_one v f.level]
    replace n := mt (Dvd.dvd.trans · b) n
    have i : map (ev v) h ∈ localLevel v f.level :=
      localLevel_eq_top (absAt_eq_one n) ▸ mem_localLevel_top.2 ⟨fun i j => ((w v).1 i j).trans l, fun i j => ((w v).2 i j).trans l⟩
    obtain ⟨k, t, q⟩ : ∃ k, map (ev v) k = 1 ∧ ∀ g, f.φ (g * h) = f.φ (g * k) :=
      ⟨h * localGL v (map (ev v) h)⁻¹, by simp, fun g => by rw [← mul_assoc, f.invariant _ (localGL_mem (inv_mem i))]⟩
    simp only [q, ← f.hecke v ϖ n u, ← localGL_upper, ← (atFin v).map_one, ← localGL_diagonal]
    simp only [mul_assoc, ← map_mul, localGL_comm t]

theorem exists_normalised : ∃ g : Eigenform F, Normalised g ∧ g.α + g.β = f.α + f.β := by
  let := borel (Solenoid F)
  have : BorelSpace (Solenoid F) := ⟨rfl⟩
  obtain ⟨C, b⟩ := f.bounded
  obtain ⟨h, n⟩ := Function.ne_iff.1 f.ne_zero
  obtain ⟨ψ, c, n⟩ := exists_coefficient .addHaar ((continuous_along f).uncurry_left h) (fun _ => b _) (x := (0 : Adele F))
    (by rwa [along_mk, AddChar.map_zero_eq_one, one_mul])
  have ne : ∃ x, ψ x ≠ 1 := by by_contra! e; exact n (by simpa only [e, Circle.coe_one, mul_one] using! f.cuspidal .addHaar h)
  have u := Filter.eventually_cofinite.1 <| eventually_unramified (ψ := ψ.compAddMonoidHom (QuotientAddGroup.mk' _)) (c.comp QuotientAddGroup.continuous_mk)
    (fun a => (congrArg ψ ((QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩)).trans ψ.map_zero_eq_one) (QuotientAddGroup.exists_mk.1 ne)
  obtain ⟨g, e, d, same⟩ := exists_translate f h (𝔞 := ∏ v ∈ u.toFinset, v.asIdeal) (Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot)
  refine ⟨g, ⟨_, this, .addHaar, inferInstance, ψ, c, by simpa only [e] using! n, fun v o => ?_⟩, same⟩
  by_contra! t
  exact o ((Finset.dvd_prod_of_mem _ (u.mem_toFinset.2 fun k => k.2 t)).trans d)

end Automorphic.Forms
