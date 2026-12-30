import Gln.GaussianModel.Foundations.Motives.Reductions.Basic
import Gln.GaussianModel.Foundations.Ultralimits.Product

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] (D : PrimeDivisors L Nat.Primes)
  (p : Nat.Primes) {Δ a : ℝ} {v : L.Place} {F : L.Sheaf ι}

theorem RegularPlace.imAt_sheaf_product (r : RegularPlace v) (q : 0 < a) {Y : L.Sub κ} (y : Bdl Y) (h : Sheaf.Apart (sheaf Y) F) :
    imAt v a (sheaf Y ⊠ F) = (redAt v a Y).tens (imAt v a F) := by
  obtain ⟨S, f, o⟩ := h.symm
  refine eq_of_le_of_rk_le (((imAt v a).mono (product_le_tens ..)).trans ((Lax.inf_le ..).trans_eq (by simp [tens, y]))) (le_of_mul_le_mul_left ?_ q)
  rw [r.rk_imAt q, lenTo_sheaf_product y h, ← r.rk_imAt q, ← tens_comm, rk_reindex, rk_tens_redAt (on_imAt f) (sat_sheaf y ▸ Lies.on_sat o)]; linarith

theorem RegularPlace.imAt_inf_sheaf (r : RegularPlace v) (q : 0 < a) {Q : L.Sub Unit} (y : Bdl Q) (h : Sheaf.Apart (sheaf Q) F) :
    imAt v a (F ⊓ (sheaf Q).pow ι) = imAt v a F ⊓ (redAt v a Q).pow ι := by
  rw [← sheaf_smul h, Sheaf.smul_def, Lax.map_reindex, r.imAt_sheaf_product q y h]; ext; simp [and_comm]

variable (q : 0 < Δ) (F)
include q

theorem ae_rk_imAt : ∀ᵐ v ∂placesOver D p, rk (imAt v (Δ * D.ord p v) F) = lenTo F v (Δ * D.ord p v) / (Δ * D.ord p v) :=
  (ae_liesOver D p).mono fun _ o => by rw [← o.regular.rk_imAt (mul_pos q o.pos), mul_div_cancel_left₀ _ (mul_pos q o.pos).ne']

theorem integrable_rk_imAt : Integrable (fun v => rk (imAt v (Δ * D.ord p v) F)) (placesOver D p) :=
  have m := (measurable_order (D.div p)).const_mul Δ
  .of_mem_Icc 0 (Nat.card ι) ⟨_, (Measurable.lenTo measurable_id m).div m, ae_rk_imAt D p F q⟩ (.of_forall fun _ => ⟨rk_nonneg _, rk_le_card _⟩)

theorem integral_rk_imAt : Δ * ∫ v, rk (imAt v (Δ * D.ord p v) F) ∂placesOver D p = len F ((ideal (Δ • D.div p)).pow ι) := by
  rw [integral_congr_ae (ae_rk_imAt D p F q), Integers.integral_placesOver, ← integral_const_mul, ← lenMod_order (smul_div_nonneg q.le (D.div_nonneg p))]
  refine integral_congr_ae ((order_smul (D.div_nonneg p) q.le).mono fun v e => ?_)
  simp only [e, PrimeDivisors.ord]
  by_cases z : order (D.div p) v = 0
  · simp [z]
  · field_simp

def Global : Families fun v : L.Place => Loc v (Δ * D.ord p v) where
  Mem {ι} _ Z := ∃ F, (ideal (Δ • D.div p)).pow ι ≤ F ∧ ∀ᵐ v ∂placesOver D p, Z v = imAt v _ F
  top := ⟨⊤, by simp⟩
  inf := fun ⟨F, l, e⟩ ⟨G, l', e'⟩ => ⟨F ⊓ G, le_inf l l', by
    filter_upwards [e, e', ae_liesOver D p] with v e e' o
    rw [e, e', o.regular.imAt_inf (mul_pos q o.pos) (o.smul q.le) le_rfl F l']⟩
  map {_ _ _ _ f _} := fun ⟨F, _, e⟩ => ⟨F.map f ⊔ _, le_sup_right, by
    filter_upwards [e, ae_liesOver D p] with v e o
    have k := mul_pos q o.pos
    simp [e, o.regular.imAt_ideal k (o.smul q.le), twistAt_eq_bot k]⟩
  comap {_ _ _ _ f _} := fun ⟨F, l, e⟩ => ⟨F.comap f, (pow_le_comap _ f).trans (comap_mono f l), by
    filter_upwards [e, ae_liesOver D p] with v e o
    rw [e, o.regular.imAt_comap (mul_pos q o.pos) (o.smul q.le) le_rfl f l]⟩

theorem global_imAt : Global D p q fun v => imAt v _ F := ⟨F ⊔ _, le_sup_right, (ae_liesOver D p).mono fun v o => by
  have k := mul_pos q o.pos
  simp [o.regular.imAt_ideal k (o.smul q.le), twistAt_eq_bot k]⟩

theorem global_twistAt {t : ℝ} (h : 0 ≤ t) : Global D p q fun v => twistAt v _ (t * D.ord p v) :=
  (global_imAt D p (ideal (t • D.div p)) q).imp fun _ e => ⟨e.1, by
    filter_upwards [e.2, ae_liesOver D p] with v e o using o.regular.imAt_ideal (mul_pos q o.pos) (o.smul h) ▸ e⟩

variable {D p q} in
theorem Global.integrable_rk {Z : ∀ v : L.Place, (Loc v (Δ * D.ord p v)).Sub ι} : Global D p q Z → Integrable (fun v => rk (Z v)) (placesOver D p) :=
  fun ⟨F, _, e⟩ => (integrable_rk_imAt D p F q).congr (e.mono fun _ e => congrArg rk e.symm)

end GaussianFoundations.Motives
