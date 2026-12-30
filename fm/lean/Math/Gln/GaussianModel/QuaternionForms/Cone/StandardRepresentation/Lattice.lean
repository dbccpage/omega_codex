import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Lemmas
import Gln.GaussianModel.QuaternionForms.Spectral.Main
import Gln.GaussianModel.QuaternionForms.Disc.Theorems

noncomputable section
namespace QuaternionForms.Half
open GaussianFoundations.Laurent Set Function Filter MeasureTheory
open Periods (far_apart agrees_iff)
open scoped PowerSeries
variable {A E E' R R' : Type} [VField A] [VField E] [VField E'] [NRing R] [NRing R'] {t : ℝ} {j : E →ₒ E'} {e : Const A →ᵣ 𝒪 E} {ρ : Act (𝒪 A) (𝒪 E)}

def IsParameter (a : E) : Prop := ∃ s > 0, ∃ s', Within s s' a

theorem IsParameter.smul {a : E} (g : 𝔖) : IsParameter a → IsParameter (g • a) := fun ⟨s, p, _, w⟩ => ⟨s, p, _, w.smul g⟩

theorem IsParameter.map {a : E} (h : Scales t j) : IsParameter a → IsParameter (j a) := fun ⟨_, p, _, w⟩ => ⟨_, mul_pos h.pos p, _, h.within w⟩

def Good {d : Const A →ᵣ R} (x : Point d) (p : Pt R) : Prop := x.depthAt p ≠ 0 ∧ x.depthAt p ≠ ⊤

structure IsLattice (e : Const A →ᵣ 𝒪 E) (ρ : Act (𝒪 A) (𝒪 E)) : Prop where
  const : ∀ᶠ q in Periods.far _, ρ (𝒪.ofConst A q) = e q
  parameter : ∃ a : 𝒪 A, a ⫫ ρ ∧ IsParameter (a : A) ∧ IsParameter (ρ a : E)

theorem far_smul {P : R → Prop} (g : 𝔖) (h : ∀ᶠ a in Periods.far R, P a) : ∀ᶠ a in Periods.far R, P (g⁻¹ • a) :=
  let ⟨z, h⟩ := h; ⟨g • z, fun _ p => h _ (by simpa using p.smul g⁻¹)⟩

theorem far_map {P : R' → Prop} (φ : R →ᵣ R') (h : ∀ᶠ a in Periods.far R', P a) : ∀ᶠ a in Periods.far R, P (φ a) := h.imp fun _ h _ p => h _ (φ.apart p)

namespace IsLattice

variable (A) in
protected theorem id : IsLattice (𝒪.ofConst A) (NHom.id _).toAct :=
  let ⟨a, w⟩ := exists_within (E := A) one_lt_two
  ⟨by simp, .mk a (w.le.trans' (by simp)), .symm NHom.toAct_apart, ⟨1, one_pos, _, w⟩, 1, one_pos, _, w⟩

variable (h : IsLattice e ρ)
include h

theorem smul (g : 𝔖) : IsLattice e (g • ρ) :=
  let ⟨a, p, x, y⟩ := h.parameter
  ⟨(far_smul g h.const).mono fun q e => by simpa [Act.smul_apply] using congrArg (g • ·) e, g • a, by simpa, x.smul g, by simpa using y.smul g⟩

theorem map (s : Scales t j) : IsLattice (s.int.comp e) (s.int.toAct.comp ρ) :=
  let ⟨a, p, x, y⟩ := h.parameter
  ⟨h.const.mono fun _ => congrArg s.int, a, (Act.comp_apart NHom.toAct_apart p.symm).symm, x, y.map s⟩

theorem ae_good [HasConst R] {d : Const A →ᵣ R} {x : Point d} {τ : Act R (𝒪 E)} [τ.Unital] (k : ∀ᶠ a in Periods.far _, τ (x a) = ρ a) :
    ∀ᵐ p ∂τ.measure, Good x p := by
  obtain ⟨z, k⟩ := k.and (far_apart τ)
  obtain ⟨a, p, ⟨r, r₀, r', u⟩, s, s₀, s', w⟩ : ∃ a : 𝒪 A, x a ⫫ τ ∧ IsParameter (a : A) ∧ IsParameter (τ (x a) : E) := by
    obtain ⟨a, p, u, w⟩ := h.parameter
    obtain ⟨g, f, q⟩ := p.exists_away z
    exact ⟨g • a, x.hom.apart (k _ q).2, u.smul g, by rw [(k _ q).1, Act.smul_eq_iff.1 f]; exact w.smul g⟩
  have nonneg (q : Pt R) : 0 ≤ s - q.lenTo s (x a) := sub_nonneg.2 (q.lenTo_le s₀.le _)
  have zero := (integral_eq_zero_iff_of_nonneg nonneg (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))).1
    (le_antisymm ((Act.integral_sub_lenTo_le p s₀.le).trans (by rw [lenTo_eq_self s₀.le w.le, sub_self])) (integral_nonneg nonneg))
  filter_upwards [zero, ae_lt_top (Pt.measurable_len (x a)) ((Act.len_pad p).symm.trans_ne (by simpa using ne_top_of_le_ne_top (by simp) w.len_le))] with q z f
  have eq : q.len (x a) = x.depthAt q * len (a : A) := by
    rw [← q.len_hom, ← q.pt_hom, x.depthAt_pt, q.pt_hom]; exact (x.map q.hom).hom.len_depth (.inr u.unit)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa [eq, e, ← sub_eq_zero.1 z, s₀.not_ge] using q.lenTo_le_len s (x a)
  · simp [eq, e, len_eq_zero_iff, u.rks_eq_zero r₀, -𝒪.len_eq_zero] at f

end IsLattice

open PowerSeries in
theorem exists_eval [VComplete E] {ϖ : 𝒪 E} (l : (1 : ℝ) ≤ v (ϖ : E)) : ∃ τ : Act (𝒪 E)⟦X⟧ (𝒪 E), τ.Unital ∧ τ X = ϖ ∧ ∀ᶠ a in Periods.far _, τ (C a) = a := by
  have le (a : 𝒪 E) (n : ℕ) : (n : ℝ) ≤ v (a * ϖ ^ n : 𝒪 E).val := le_v_mul_of_le (s := 0) a.v_nonneg (le_v_pow l n) (by simp)
  have big (s : ℝ) : ∀ᶠ n : ℕ in cofinite, s ≤ n := Nat.cofinite_eq_atTop ▸ tendsto_natCast_atTop_atTop.eventually_ge_atTop s
  have sum (f : (𝒪 E)⟦X⟧) : Summable fun n => coeff n f * ϖ ^ n := 𝒪.summable_of_v fun s => (big s).mono fun n k => le_v_of_le (le _ n) k
  obtain ⟨τ, -, one, e, -⟩ := Act.exists_of_partial (fun f : (𝒪 E)⟦X⟧ => ∑' n, coeff n f * ϖ ^ n) (w := ϖ) (z := ()) apart_unit
    (fun g k f _ => by simp [← (sum f).tsum_const_smul g, k]) (fun f g _ _ => by simp [add_mul, (sum f).tsum_add (sum g)]) fun f g _ p => by
      have c (m n) : coeff m f * ϖ ^ m * (coeff n g * ϖ ^ n) = coeff m f * coeff n g * ϖ ^ (m + n) := by
        rw [pow_add]; exact ((show ϖ ⫫ coeff n g by apart!).comm.pow_left m).mul_mul_mul_comm ..
      rw [(sum f).tsum_mul_tsum_eq_tsum_sum_antidiagonal (sum g) (𝒪.summable_of_v fun s => (Finite.prod (big s) (big s)).subset fun x => by
        contrapose!; exact fun k => not_not.2 (show _ ≤ v (𝒪.val _) from c .. ▸ le_v_of_le (le _ _) (by simp at k; push_cast; grind)))]
      exact tsum_congr fun n => by rw [coeff_mul, Finset.sum_mul]; exact Finset.sum_congr rfl (by simp +contextual [c])
  refine ⟨τ, ⟨by simpa [coeff_one] using one⟩, by simpa [coeff_X] using e X (by apart) (by apart), ((far_apart ϖ).and (far_apart τ)).mono fun a ⟨p, q⟩ => ?_⟩
  simpa [coeff_C] using e (C a) (by apart) (by apart)

theorem exists_lattice [VComplete E] (T : SeriesSpace A) (e : Const A →ᵣ 𝒪 E) : ∃ ρ, IsLattice e ρ := by
  obtain ⟨ϖ, w⟩ := exists_within (E := E) one_lt_two
  lift ϖ to 𝒪 E using w.le.trans' (by simp)
  obtain ⟨τ, _, x, c⟩ := exists_eval w.le
  have := T.unital
  let σ := τ.comp (e.series (σ := Unit)).toAct
  replace x : σ.toRingHom PowerSeries.X = ϖ := (congrArg τ (PowerSeries.map_X _)).trans x
  obtain ⟨ξ, s, s', n, p, z, u, a, b⟩ := T.cofinal
  obtain ⟨g, f, q⟩ := (T.lies.of_frame p).exists_away (σ.comp T.act)
  let φ := σ.toRingHom.comp (MulSemiringAction.toRingHom 𝔖 _ g)
  have y : φ (T.act ξ) = σ.comp T.act (g • ξ) := congrArg σ (Act.smul_eq_iff.1 f ξ).symm
  replace x : φ PowerSeries.X = ϖ := by simpa [φ] using x
  obtain ⟨a', a⟩ := map_dvd φ (a.mul_right (T.act ξ))
  obtain ⟨b', b⟩ := map_dvd φ b
  simp only [← pow_succ, map_pow, x, y] at a b
  refine ⟨σ.comp T.act, ((far_map e c).and (far_apart T.frame)).mono fun q ⟨c, p⟩ => .trans (congrArg τ (by simp [T.const p])) c,
    (g • ξ) ^ (n + 1), by apart, ⟨_, by positivity, _, (u.smul g).pow (n + 1)⟩, 1, one_pos, ?_⟩
  obtain ⟨i, l, -, k⟩ := Valued.Basic.exists_inv (w.pow n)
  rw [show σ.comp T.act (_ ^ _) = _ from (σ.comp T.act).toRingHom.map_pow ..]
  have w' := (within_of_mul_eq_one (s := 0) (b := b' * i) (by rw [← mul_assoc]; exact (congrArg (𝒪.val · * i) b.symm).trans l)
    (σ.comp T.act (g • ξ)).v_nonneg (le_v_mul_of_le (s := 0) b'.v_nonneg k (zero_add _).ge)).pow (n + 1)
  exact ⟨_, w'.unit, by erw [a]; exact le_v_mul_of_le (s' := 0) w.le a'.v_nonneg (by simp), w'.inv⟩

end QuaternionForms.Half
