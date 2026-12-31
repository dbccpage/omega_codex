import Gln.Results.AllFields.ClassicalForms.Steps

set_option autoImplicit false

open NumberField Filter Matrix Complex
open NumberField.mixedEmbedding (normAtPlace mixedSpaceOfRealSpace)
open scoped Classical ComplexConjugate

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie uni blockScalarDiagonal Blk emb)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)

namespace Geo
variable {F : Type} [Field F] [NumberField F]

def ev (w : InfinitePlace F) : InfiniteAdeleSpace F →+* ℂ :=
  if hw : w.IsReal then ofRealHom.comp ((Pi.evalRingHom (fun _ : RealPlace F => ℝ) ⟨w, hw⟩).comp (RingHom.fst _ _))
  else (Pi.evalRingHom (fun _ : ComplexPlace F => ℂ) ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 hw⟩).comp (RingHom.snd _ _)

section
omit [NumberField F]
theorem ev_re (w : RealPlace F) (x : InfiniteAdeleSpace F) : ev w.1 x = (x.1 w : ℝ) := by
  rw [ev, dite_eq_left w.2]; rfl
theorem ev_co (w : ComplexPlace F) (x : InfiniteAdeleSpace F) : ev w.1 x = x.2 w := by
  rw [ev, dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.2 w.2)]; rfl
theorem places {P : InfinitePlace F → Prop} (a : ∀ w : RealPlace F, P w.1) (b : ∀ w : ComplexPlace F, P w.1) (w : InfinitePlace F) : P w :=
  w.isReal_or_isComplex.elim (fun h => a ⟨w, h⟩) fun h => b ⟨w, h⟩
theorem ev_norm (w : InfinitePlace F) (x : InfiniteAdeleSpace F) : normAtPlace w x = ‖ev w x‖ := by
  induction w using places with
  | a w => rw [ev_re, mixedEmbedding.normAtPlace_apply_of_isReal w.2, Complex.norm_real]
  | b w => rw [ev_co, mixedEmbedding.normAtPlace_apply_of_isComplex w.2]
theorem ev_star (w : InfinitePlace F) (x : InfiniteAdeleSpace F) : ev w (star x) = conj (ev w x) := by
  induction w using places with
  | a w => rw [ev_re, ev_re, conj_ofReal]; rfl
  | b w => rw [ev_co, ev_co]; rfl
theorem ev_real (w : InfinitePlace F) (y : InfinitePlace F → ℝ) : ev w (mixedSpaceOfRealSpace y) = y w := by
  induction w using places with
  | a w => rw [ev_re]; rfl
  | b w => rw [ev_co]; rfl
theorem ev_ext {x y : InfiniteAdeleSpace F} (h : ∀ w, ev w x = ev w y) : x = y :=
  Prod.ext (funext fun w => ofReal_injective (by rw [← ev_re, ← ev_re, h])) (funext fun w => by rw [← ev_co, ← ev_co, h])
theorem ev_det_ne (w : InfinitePlace F) (g : GL (Fin 2) (InfiniteAdeleSpace F)) : ev w g.val.det ≠ 0 :=
  (((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map (ev w)).ne_zero
theorem det_ne (w : RealPlace F) (g : GL (Fin 2) (InfiniteAdeleSpace F)) : g.val.det.1 w ≠ 0 := fun h =>
  ev_det_ne w.1 g (by rw [ev_re, h, ofReal_zero])
theorem det_mul_re (w : RealPlace F) (g h : GL (Fin 2) (InfiniteAdeleSpace F)) : (g * h).val.det.1 w = g.val.det.1 w * h.val.det.1 w := by
  rw [Units.val_mul, det_mul]; rfl
theorem pos_left {g : GL (Fin 2) (InfiniteAdeleSpace F)} (hg : Positive g) (h : GL (Fin 2) (InfiniteAdeleSpace F)) : Positive (g * h) ↔ Positive h :=
  forall_congr' fun w => by rw [det_mul_re, mul_pos_iff_of_pos_left (hg w)]
theorem pos_right {h : GL (Fin 2) (InfiniteAdeleSpace F)} (hh : Positive h) (g : GL (Fin 2) (InfiniteAdeleSpace F)) : Positive (g * h) ↔ Positive g :=
  forall_congr' fun w => by rw [det_mul_re, mul_pos_iff_of_pos_right (hh w)]
theorem pos_of_det {g : GL (Fin 2) (InfiniteAdeleSpace F)} (h : g.val.det = 1) : Positive g := fun w => by
  rw [h]; exact one_pos
theorem pos_sq (g : GL (Fin 2) (InfiniteAdeleSpace F)) : Positive (g * g) := fun w => by
  rw [det_mul_re]; exact mul_self_pos.2 (det_ne w g)

theorem den_eq (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) (w : InfinitePlace F) : (den g p w : ℂ) =
    (ev w (g 1 0) * ev w p.1 + ev w (g 1 1)) * conj (ev w (g 1 0) * ev w p.1 + ev w (g 1 1)) + ev w (g 1 0) * conj (ev w (g 1 0)) * (p.2 w : ℂ) ^ 2 := by
  rw [den, ev_norm, ev_norm, mul_conj', mul_conj', map_add, map_mul]
  push_cast
  ring
theorem den_nonneg (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) (w : InfinitePlace F) : 0 ≤ den g p w := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem den_pos (g : GL (Fin 2) (InfiniteAdeleSpace F)) {p : Pt F} {w : InfinitePlace F} (hp : 0 < p.2 w) : 0 < den g p w := by
  rw [den, ev_norm, ev_norm, map_add, map_mul]
  by_cases c : ev w (g 1 0) = 0
  · have d : ev w (g 1 1) ≠ 0 := fun d => ev_det_ne w g (by rw [det_fin_two, map_sub, map_mul, map_mul, c, d, mul_zero, mul_zero, sub_zero])
    rw [c, zero_mul, zero_add]
    exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 d) 2) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (mul_pos (norm_pos_iff.2 c) hp) 2)
theorem act_fst (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) (w : InfinitePlace F) : ev w (act g p).1 =
    ((ev w (g 0 0) * ev w p.1 + ev w (g 0 1)) * conj (ev w (g 1 0) * ev w p.1 + ev w (g 1 1)) + ev w (g 0 0) * conj (ev w (g 1 0)) * (p.2 w : ℂ) ^ 2) / den g p w := by
  simp only [act, map_mul, map_add, ev_star, ev_real, Pi.pow_apply, Pi.inv_apply, ofReal_pow, ofReal_inv, div_eq_mul_inv]
theorem act_snd (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) (w : InfinitePlace F) : (act g p).2 w = ‖ev w g.val.det‖ * p.2 w / den g p w := by
  rw [← ev_norm]; rfl
theorem act_upper (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) : act g p ∈ upper ↔ p ∈ upper := by
  refine forall_congr' fun w => ?_
  rw [act_snd]
  have d := norm_pos_iff.2 (ev_det_ne w g)
  refine ⟨fun h => not_le.1 fun q => not_le.2 h ?_, fun h => div_pos (mul_pos d h) (den_pos g h)⟩
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos d.le q) (den_nonneg g p w)

theorem law (α β c d A A' C C' a a' e e' y D : ℂ) (hD : D = C * C' + e * e' * y ^ 2) (ne : D ≠ 0) :
    ((α * ((A * C' + a * e' * y ^ 2) / D) + β) * (c * ((A' * C + a' * e * y ^ 2) / D) + d) + α * c * ((a * C - e * A) * (a' * C' - e' * A') * y ^ 2 / D ^ 2)) * D =
      (α * A + β * C) * (c * A' + d * C') + (α * a + β * e) * (c * a' + d * e') * y ^ 2 := by
  field_simp
  subst hD
  ring
theorem mul_entry (g h : GL (Fin 2) (InfiniteAdeleSpace F)) (i j : Fin 2) : (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  show (g.val * h.val) i j = _
  rw [mul_apply, Fin.sum_univ_two]
theorem form_mul (g h : GL (Fin 2) (InfiniteAdeleSpace F)) {p : Pt F} {w : InfinitePlace F} (hp : 0 < p.2 w) (i : Fin 2) :
    ((ev w (g i 0) * ev w (act h p).1 + ev w (g i 1)) * conj (ev w (g 1 0) * ev w (act h p).1 + ev w (g 1 1)) +
      ev w (g i 0) * conj (ev w (g 1 0)) * ((act h p).2 w : ℂ) ^ 2) * den h p w =
    (ev w ((g * h) i 0) * ev w p.1 + ev w ((g * h) i 1)) * conj (ev w ((g * h) 1 0) * ev w p.1 + ev w ((g * h) 1 1)) +
      ev w ((g * h) i 0) * conj (ev w ((g * h) 1 0)) * (p.2 w : ℂ) ^ 2 := by
  have L := law (ev w (g i 0)) (ev w (g i 1)) (conj (ev w (g 1 0))) (conj (ev w (g 1 1))) (ev w (h 0 0) * ev w p.1 + ev w (h 0 1))
    (conj (ev w (h 0 0) * ev w p.1 + ev w (h 0 1))) _ _ (ev w (h 0 0)) (conj (ev w (h 0 0))) _ _ _ _ (den_eq h p w) (ofReal_ne_zero.2 (den_pos h hp).ne')
  have Y : ((act h p).2 w : ℂ) ^ 2 = ev w h.val.det * conj (ev w h.val.det) * (p.2 w : ℂ) ^ 2 / (den h p w : ℂ) ^ 2 := by
    rw [act_snd, mul_conj']
    push_cast
    ring
  rw [Y, act_fst, det_fin_two]
  simp only [mul_entry, map_add, map_mul, map_sub, map_div₀, map_pow, conj_conj, conj_ofReal] at L ⊢
  linear_combination L
theorem den_mul (g h : GL (Fin 2) (InfiniteAdeleSpace F)) {p : Pt F} {w : InfinitePlace F} (hp : 0 < p.2 w) : den (g * h) p w = den g (act h p) w * den h p w := by
  refine ofReal_injective ?_
  rw [ofReal_mul, den_eq g, den_eq (g * h), form_mul g h hp 1]
theorem act_mul (g h : GL (Fin 2) (InfiniteAdeleSpace F)) {p : Pt F} (hp : p ∈ upper) : act (g * h) p = act g (act h p) := by
  refine Prod.ext (ev_ext fun w => ?_) (funext fun w => ?_)
  · rw [act_fst g, act_fst (g * h), ← form_mul g h (hp w) 0, den_mul g h (hp w), ofReal_mul, mul_div_mul_right _ _ (ofReal_ne_zero.2 (den_pos h (hp w)).ne')]
  · rw [act_snd g, act_snd h, act_snd (g * h), den_mul g h (hp w), Units.val_mul, det_mul, map_mul, norm_mul]
    ring

def ph (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) (w : RealPlace F) : ℂ := (((g 1 0 * p.1 + g 1 1).1 w : ℝ) + ((g 1 0).1 w * p.2 w.1 : ℝ) * I) / √(den g p w.1)
theorem unitaryCocycle_eq (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) (w : RealPlace F) :
    ph g p w = (ev w.1 (g 1 0) * ev w.1 p.1 + ev w.1 (g 1 1) + ev w.1 (g 1 0) * p.2 w.1 * I) / √(den g p w.1) := by
  rw [ph, ofReal_mul, ← ev_re, ← ev_re, map_add, map_mul]
theorem conj_re (w : RealPlace F) (x : InfiniteAdeleSpace F) : conj (ev w.1 x) = ev w.1 x := by rw [ev_re, conj_ofReal]
theorem unitaryCocycle_mul (g : GL (Fin 2) (InfiniteAdeleSpace F)) {h : GL (Fin 2) (InfiniteAdeleSpace F)} (hh : Positive h) {p : Pt F} (hp : p ∈ upper) (w : RealPlace F) :
    ph (g * h) p w = ph g (act h p) w * ph h p w := by
  have Y : ((act h p).2 w.1 : ℂ) = ev w.1 h.val.det * p.2 w.1 / den h p w.1 := by
    rw [act_snd, ev_re, Complex.norm_of_nonneg (hh w).le]
    push_cast
    rfl
  have D := den_eq h p w.1
  have ne := ofReal_ne_zero.2 (den_pos h (hp w.1)).ne'
  rw [unitaryCocycle_eq, unitaryCocycle_eq, unitaryCocycle_eq, den_mul g h (hp w.1), Real.sqrt_mul (den_nonneg _ _ _), ofReal_mul, div_mul_div_comm, Y, act_fst, det_fin_two]
  congr 1
  simp only [mul_entry, map_add, map_mul, map_sub, conj_re] at D ⊢
  generalize (den h p w.1 : ℂ) = δ at D ne
  field_simp
  subst D
  linear_combination (-(ev w.1 (g 1 0) * ev w.1 (h 1 0) * (ev w.1 (h 0 0) * ev w.1 (h 1 1) - ev w.1 (h 0 1) * ev w.1 (h 1 0)) * (p.2 w.1 : ℂ) ^ 2)) * I_mul_I
theorem norm_unitaryCocycle (g : GL (Fin 2) (InfiniteAdeleSpace F)) {p : Pt F} (hp : p ∈ upper) (w : RealPlace F) : ‖ph g p w‖ = 1 := by
  have e : ((g 1 0 * p.1 + g 1 1).1 w) ^ 2 + ((g 1 0).1 w * p.2 w.1) ^ 2 = den g p w.1 := by
    rw [den, ev_norm, ev_norm, ev_re, ev_re, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  rw [ph, norm_div, norm_add_mul_I, e, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_self (Real.sqrt_pos.2 (den_pos g (hp w.1))).ne']

theorem den_tri {g : GL (Fin 2) (InfiniteAdeleSpace F)} (c : g 1 0 = 0) (d : g 1 1 = 1) (p : Pt F) (w : InfinitePlace F) : den g p w = 1 := by
  simp [den, c, d]
theorem unitaryCocycle_upperTriangular {g : GL (Fin 2) (InfiniteAdeleSpace F)} (c : g 1 0 = 0) (d : g 1 1 = 1) (p : Pt F) (w : RealPlace F) : ph g p w = 1 := by
  simp [unitaryCocycle_eq, den_tri c d, c, d]
theorem act_tri {g : GL (Fin 2) (InfiniteAdeleSpace F)} (c : g 1 0 = 0) (d : g 1 1 = 1) (p : Pt F) : act g p = (g 0 0 * p.1 + g 0 1, fun w => ‖ev w (g 0 0)‖ * p.2 w) := by
  refine Prod.ext (ev_ext fun w => ?_) (funext fun w => ?_)
  · simp [act_fst, den_tri c d, c, d]
  · simp [act_snd, den_tri c d, det_fin_two, c, d]
theorem act_one (p : Pt F) : act 1 p = p := by
  rw [act_tri (by simp) (by simp)]
  simp
theorem base_upper : ((0, 1) : Pt F) ∈ upper := fun _ => one_pos
end

variable (k : RealPlace F → ℤ) (f : Pt F → ℂ)
theorem slash_eq (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F) : slash k f g p = (∏ w, ph g p w ^ (-k w)) * f (act g p) := rfl
theorem slash_tri {g : GL (Fin 2) (InfiniteAdeleSpace F)} (c : g 1 0 = 0) (d : g 1 1 = 1) (p : Pt F) : slash k f g p = f (act g p) := by
  simp [slash_eq, unitaryCocycle_upperTriangular c d]
theorem slash_one (p : Pt F) : slash k f 1 p = f p := by
  rw [slash_tri k f (by simp) (by simp), act_one]
theorem slash_mul (g : GL (Fin 2) (InfiniteAdeleSpace F)) {h : GL (Fin 2) (InfiniteAdeleSpace F)} (hh : Positive h) {p : Pt F} (hp : p ∈ upper) :
    slash k (slash k f g) h p = slash k f (g * h) p := by
  simp only [slash_eq, unitaryCocycle_mul g hh hp, act_mul g h hp, mul_zpow, Finset.prod_mul_distrib]
  ring
theorem norm_slash (g : GL (Fin 2) (InfiniteAdeleSpace F)) {p : Pt F} (hp : p ∈ upper) : ‖slash k f g p‖ = ‖f (act g p)‖ := by
  simp [slash_eq, norm_prod, norm_unitaryCocycle g hp]
theorem lift_left {g : GL (Fin 2) (InfiniteAdeleSpace F)} (hg : Positive g) (h : GL (Fin 2) (InfiniteAdeleSpace F)) : lift k (slash k f g) h = lift k f (g * h) := by
  by_cases hh : Positive h
  · rw [lift, lift, ite_eq_left hh, ite_eq_left ((pos_left hg h).2 hh), slash_mul k f g hh base_upper]
  · rw [lift, lift, ite_eq_right hh, ite_eq_right (mt (pos_left hg h).1 hh)]

end Geo
end MainClauses.ArithmeticGeometry.Congruence
