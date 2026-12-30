import Gln.GaussianModel.FormsAsCovers.Period.Local.Saturation
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.ShtukaSatakeRecurrence

namespace FormsAsCovers.Period.Local
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests FormsAsCovers.Tests.Hecke NumberField IsDedekindDomain Real

variable {n N : ℕ} [HasField n] [Subsingleton (InfinitePlace (Fld n))]

theorem one_lt_place (G : Good n N) (w : InfinitePlace (Fld n)) : 1 < w G.b.1 := by
  by_contra! l
  have k := NumberField.HeightOneSpectrum.one_lt_absNorm G.v
  have := pow_le_one₀ (n := w.mult) (apply_nonneg ..) l
  rw [← Fintype.prod_subsingleton (fun w : InfinitePlace (Fld n) => w G.b.1 ^ w.mult) w, InfinitePlace.prod_eq_abs_norm, G.eq, ← Algebra.coe_norm_int] at this
  rw [G.gen, Ideal.absNorm_span_singleton] at k
  norm_cast at this
  grind

theorem zeros_fieldAnomaly (G : Good n N) {c : Chain (Graph.base n)} (f : c.IsFixed) :
    c.zFin G.v * step G.v = max (c.fieldAnomaly G.b) 0 ∧ (c.z = 0 ↔ 0 ≤ c.fieldAnomaly G.b) := by
  obtain z | z := c.z_nonneg.eq_or_lt
  · have p : 0 ≤ c.zFin G.v * step G.v := mul_nonneg (c.zFin_nonneg _) (by linarith [G.le_step])
    suffices c.zFin G.v * step G.v = c.fieldAnomaly G.b from this ▸ ⟨(max_eq_left p).symm, iff_of_true z.symm p⟩
    rw [f.fieldAnomaly_of_sharp z.symm]
    obtain e | e := eq_or_ne G.v c.prime
    · rw [← e]; erw [G.log_mk]; ring
    have : FinitePlace.mk c.prime G.b.1 = 1 := G.eq ▸ (FinitePlace.norm_eq_one_iff_notMem _ c.prime G.ϖ).2 fun m =>
      e (HeightOneSpectrum.ext (G.v.isMaximal.eq_of_le c.prime.isPrime.ne_top (G.gen.trans_le ((Ideal.span_singleton_le_iff_mem _).2 m))))
    erw [c.zFin_of_ne e, this]; simp
  have : c.fieldAnomaly G.b < 0 := by rw [f.fieldAnomaly_eq, c.zFin_of_z_pos z]; simpa using mul_pos z (log_pos (one_lt_place G c.place))
  exact ⟨by rw [c.zFin_of_z_pos z, zero_mul, max_eq_right this.le], iff_of_false z.ne' this.not_ge⟩

theorem areFibres_legs [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [Divisors P] {x : P → Pair n} (h : Tests.Flat.IsUnits fun p => (x p).chain) :
    AreFibres {p | (x p).chain.z = 0} fun (𝔭 : HeightOneSpectrum (𝓞 (Fld n))) p => (x p).det.zFin 𝔭 * step 𝔭 where
  unit 𝔭 := by
    have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
    have pp := CharP.prime_ringChar (𝓞 (Fld n) ⧸ 𝔭.asIdeal)
    obtain ⟨G, rfl⟩ := Good.exists_good (N := 1) (v := 𝔭) pp (Ideal.Quotient.eq_zero_iff_mem.1 (by simp)) pp.not_dvd_one
    refine ⟨fun p => (x p).det.fieldAnomaly G.b, Set.mem_of_eq_of_mem (funext fun p => (x p).first _) (h.unit _),
      funext fun p => (zeros_fieldAnomaly G (x p).det_fixed).1, fun p => .trans ?_ (zeros_fieldAnomaly G (x p).det_fixed).2⟩
    rw [Graph.z_eq_of_fieldAnomaly (x p).first]; rfl
  apart 𝔭 𝔮 ne p _ := by
    have k (v : HeightOneSpectrum (𝓞 (Fld n))) : 0 ≤ (x p).det.zFin v * step v := mul_nonneg ((x p).det.zFin_nonneg _) (log_natCast_nonneg _)
    obtain e | e := ne.ne_or_ne (x p).det.prime
    · rw [(x p).det.zFin_of_ne e, zero_mul, min_eq_left (k _)]
    · rw [(x p).det.zFin_of_ne e, zero_mul, min_eq_right (k _)]

end FormsAsCovers.Period.Local
