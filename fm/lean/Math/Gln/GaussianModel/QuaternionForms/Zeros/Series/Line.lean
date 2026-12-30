import Gln.GaussianModel.QuaternionForms.Zeros.Series.Defs
import Gln.GaussianModel.QuaternionForms.Zeros.Product.Maps
import Gln.GaussianModel.QuaternionForms.Length.Rank.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms.Products
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal NNReal Polynomial PowerSeries

variable {E k B R D σ : Type} [VField E] [OpField k] [NRing B] [NRing R] [NRing D]

theorem scalar_cases {a : E} (h : ∀ g : 𝔖, g • a = a) : a = 0 ∨ ∃ s : ℝ, Within s s a ∧ v a = s ∧ len a = .ofReal s :=
  or_iff_not_imp_left.2 fun n => (exists_within_of_divides n fun g => by rw [h]).imp fun _ w =>
    ⟨w, w.v_le.antisymm w.le, w.len_le.antisymm (le_len w.le)⟩

theorem len_scalar {a : E} (h : ∀ g : 𝔖, g • a = a) : len a = (v a).toENNReal := by
  obtain rfl | ⟨s, -, e, l⟩ := scalar_cases h <;> simp [*]

theorem within_scalar {a : E} {s : ℝ} (h : ∀ g : 𝔖, g • a = a) (e : v a = s) : Within s s a := by
  obtain rfl | ⟨r, w, k, -⟩ := scalar_cases h <;> simp_all

theorem fixed_at {a : R} (h : ∀ g : 𝔖, g • a = a) (x : Pt R) (g : 𝔖) : g • x a = x a := by simp only [← 𝒪.coe_smul, ← map_smul, h]

theorem continuous_len_scalar {a : R} (h : ∀ g : 𝔖, g • a = a) : Continuous fun x : Pt R => x.len a := by
  refine continuous_iff_lower_upperSemicontinuous.2 ⟨Pt.lowerSemicontinuous_len a, ?_⟩
  simp only [← Pt.len_hom, len_scalar (fixed_at h _)]
  exact EReal.continuous_toENNReal.comp_upperSemicontinuous (Pt.upperSemicontinuous_v a) fun _ _ => EReal.toENNReal_le_toENNReal

theorem isUnit_intCast [h : HasConst B] {n : ℤ} (o : (n : B) ≠ 0) : IsUnit (n : B) := by
  obtain ⟨k, _, c, -⟩ := h.out
  let φ := c.toRingHom.comp (algebraMap (Scalar k) k)
  rw [← map_intCast φ] at o ⊢
  exact (Ne.isUnit fun e => o (by rw [e, map_zero])).map φ

theorem intCast_eq_zero [HasConst B] [Nontrivial R] (φ : B →ᵣ R) {n : ℤ} : (n : R) = 0 ↔ (n : B) = 0 := by
  rw [← map_intCast φ]
  exact ⟨not_imp_not.1 fun o => ((isUnit_intCast o).map φ).ne_zero, fun e => by rw [e, map_zero]⟩

def Free : Type := ℤ[X]

namespace Free

instance : NRing Free where
  toRing := inferInstanceAs (Ring ℤ[X])
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl
  lies _ := ⟨∅, by simp, by simp, fun _ _ => rfl⟩
  commute {a b} _ := Commute.all (S := ℤ[X]) a b

def of : ℤ[X] ≃+* Free := .refl _
def gen : Free := of .X

@[simp] theorem copy_eq (g : 𝔖) (a : Free) : g • a = a := rfl
theorem ringHom_ext {φ ψ : Free →+* R} (h : φ gen = ψ gen) : φ = ψ := Polynomial.ringHom_ext' (R := ℤ) (RingHom.ext_int _ _) h
theorem hom_ext {φ ψ : Free →ᵣ R} (h : φ gen = ψ gen) : φ = ψ := NHom.ext (RingHom.congr_fun (ringHom_ext (φ := φ.toRingHom) (ψ := ψ.toRingHom) h))

def lift (t : R) (h : ∀ g : 𝔖, g • t = t) : Free →ᵣ R := ⟨(Polynomial.aeval (R := ℤ) t).toRingHom, fun g p =>
  (congrArg (Polynomial.aeval (R := ℤ) · (of.symm p)) (h g).symm).trans
    (Polynomial.aeval_algHom_apply (MulSemiringAction.toRingHom 𝔖 R g).toIntAlgHom t (of.symm p))⟩

variable {t : R} {h : ∀ g : 𝔖, g • t = t}

theorem lift_of (p) : lift t h (of p) = p.aeval t := rfl
@[simp] theorem lift_gen : lift t h gen = t := Polynomial.aeval_X (R := ℤ) t

theorem germ_ext {ρ τ : Act Free D} [ρ.Unital] [τ.Unital] (h : ρ gen = τ gen) : germ ρ = germ τ :=
  germ_congr () fun a _ => RingHom.congr_fun (ringHom_ext (φ := ρ.toRingHom) (ψ := τ.toRingHom) h) a

variable (k) in
def series : Free →ᵣ k⟦X⟧ := lift PowerSeries.X (by simp)

theorem coeff_series (p : ℤ[X]) (n) : PowerSeries.coeff n (series k (of p)) = p.coeff n := by
  have := RingHom.congr_fun (ringHom_ext (φ := (series k).toRingHom)
    (ψ := ((PowerSeries.map (Int.castRingHom k)).comp Polynomial.coeToPowerSeries.ringHom).comp of.symm.toRingHom)
    (lift_gen.trans (by simp [gen]))) (of p)
  simpa using congrArg (PowerSeries.coeff n) this

end Free

theorem map_aeval (φ : R →ᵣ D) (t : R) (p : ℤ[X]) : φ (p.aeval t) = p.aeval (φ t) := (p.aeval_algHom_apply φ.toRingHom.toIntAlgHom t).symm

theorem germ_scalars {β : B →ᵣ R} (t : σ → R) (s : ∀ i (g : 𝔖), g • t i = t i) (gen : ∀ Q : Subring R, (∀ c, β c ∈ Q) → (∀ i, t i ∈ Q) → ∀ a, a ∈ Q)
    {ρ τ : Act R D} [ρ.Unital] [τ.Unital] (b : (germ ρ).comap β = (germ τ).comap β) (e : ∀ i, ρ (t i) = τ (t i)) : germ ρ = germ τ :=
  Spans.ext (f := fun i => Free.lift (t i) (s i)) (fun Q p q => gen Q.toSubring p fun i => by simpa using q i .gen) b fun i =>
    Free.germ_ext (by simpa using e i)

open PowerSeries

theorem corank_pow (m : ℕ) : Rk.along (C (R := k)) ⊤ (img (X ^ m : k⟦X⟧)) = m := by
  let f : (Fin m → k) →ₛₗ[(C (R := k)).op] k⟦X⟧ := ⟨⟨fun r => mk fun j => if h : j < m then r ⟨j, h⟩ else 0, fun _ _ => by
    ext j; by_cases h : j < m <;> simp [h]⟩, fun _ _ => by ext; simp⟩
  rw [Gauge.along, Rk.comap_apply f (X := ⊤) (by simp) fun y _ => ⟨fun j => coeff j y, trivial, by simp +contextual [mem_img, X_pow_dvd_iff, f]⟩]
  convert Rk_top_pi (A := k) (ι := Fin m)
  · exact eq_bot_iff.2 fun r h => funext fun j => by simpa [f] using X_pow_dvd_iff.1 (mem_img.1 h) j j.2
  · simp

theorem isVariable_of_order {f : k⟦X⟧} {m : ℕ} {n} (low : ∀ j < m, coeff j f = 0) (lead : IsUnit (coeff m f)) : IsVariable n f ↔ n = m ∧ 0 < m := by
  obtain ⟨u, rfl⟩ := X_pow_dvd_iff.2 low
  have h : IsUnit u := isUnit_iff_constantCoeff.2 (by simpa [coeff_X_pow_mul'] using lead)
  have r : Rk.along (C (R := k)) ⊤ (img (X ^ m * u)) = m := by rw [img_mul_unit h, corank_pow]
  refine ⟨fun ⟨_, ⟨j, d⟩, e⟩ => ⟨mod_cast e.symm.trans r, Nat.pos_of_ne_zero ?_⟩,
    fun ⟨e, p⟩ => ⟨⟨m, h.mul_right_dvd.2 dvd_rfl⟩, ⟨1, by simpa using (dvd_pow_self X p.ne').mul_right u⟩, by simp [r, e]⟩⟩
  rintro rfl
  exact ((h.pow j).map constantCoeff).ne_zero (by simpa using X_dvd_iff.1 d)

theorem isVariable_poly {p : ℤ[X]} {n} :
    IsVariable n (Free.series k (.of p)) ↔ ∃ m : ℕ, n = m ∧ 0 < m ∧ (∀ j < m, (p.coeff j : k) = 0) ∧ (p.coeff m : k) ≠ 0 := by
  classical
  have key {m} (l : ∀ j < m, (p.coeff j : k) = 0) (o : (p.coeff m : k) ≠ 0) := isVariable_of_order (f := Free.series k (.of p)) (n := n) (m := m)
    (by simpa only [Free.coeff_series]) (by rw [Free.coeff_series]; exact isUnit_intCast o)
  refine ⟨fun h => ?_, fun ⟨m, e, q, l, o⟩ => (key l o).2 ⟨e, q⟩⟩
  have ex : ∃ m, (p.coeff m : k) ≠ 0 := by
    simp only [← Free.coeff_series, exists_coeff_ne_zero_iff_ne_zero]
    exact h.dvd.elim fun m => ne_zero_of_dvd_ne_zero fun e => by simpa using congrArg (coeff m) e
  have l j (h : j < Nat.find ex) := not_not.1 (Nat.find_min ex h)
  obtain ⟨e, q⟩ := (key l (Nat.find_spec ex)).1 h
  exact ⟨_, e, q, l, Nat.find_spec ex⟩

variable (k) in
def seriesLine : Line k Free where
  act := (Free.series k).toAct
  depth x := x.len .gen
  exists_divisor := ⟨fun _ => .gen, fun _ => 1, tendsto_const_nhds, fun _ =>
    ⟨⟨⟨1, by apart, (isVariable_poly (p := .X)).2 ⟨1, by simp⟩⟩, by simp⟩, by apart, .of_fixed (by simp), dvd_rfl, fun x s => by
      obtain e | ⟨r, w, -⟩ := scalar_cases (fixed_at (a := Free.gen) (by simp) x)
      exacts [.inr (by rw [e, rks_zero]), (le_or_gt r s).imp w.rks_eq_one w.rks_eq_zero]⟩⟩

theorem isParam_poly [Nontrivial B] (c : k →ᵣ B) {p n} :
    IsParam (seriesLine k).act (seriesLine k).depth n (.of p) ↔ ∃ m : ℕ, n = m ∧ SeriesFamily.IsMonomial B m p := by
  constructor
  · rintro ⟨⟨g, -, h⟩, l⟩
    obtain ⟨m, rfl, q, low, o⟩ := (isVariable_poly (p := p)).1 h
    exact ⟨m, rfl, q, by simpa only [intCast_eq_zero c], mt (intCast_eq_zero c).1 o, fun E _ t s => by
      simpa [seriesLine, Free.lift_of] using l (Free.lift t s).pt⟩
  · rintro ⟨m, rfl, q, low, o, l⟩
    refine ⟨⟨1, NHom.toAct_apart.symm, (isVariable_poly (p := p)).2 ⟨m, rfl, q, by simpa only [intCast_eq_zero c] using low, mt (intCast_eq_zero c).2 o⟩⟩,
      fun x => ?_⟩
    have s (g : 𝔖) : g • x.hom .gen = x.hom .gen := (map_smul ..).symm
    have := l _ _ s
    rw [← Free.lift_of (h := s), Free.hom_ext (φ := Free.lift _ s) (ψ := x.hom) Free.lift_gen] at this
    simpa [seriesLine] using this

end QuaternionForms.Products
