import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory
open MeasureTheory
open scoped ENNReal

def haarOn (H : Subgroup GalQ) : Measure GalQ := (H.index : ℝ≥0∞) • haar.restrict H

section
variable {H : Subgroup GalQ} {g : GalQ} (o : IsOpen (H : Set GalQ))
include o

theorem haarOn_apply (A : Set GalQ) : haarOn H A = H.index * haar (A ∩ H) := by
  rw [haarOn, Measure.smul_apply, Measure.restrict_apply' o.measurableSet]; rfl

theorem isProbability_haarOn : IsProbabilityMeasure (haarOn H) :=
  have := finiteIndex_of_isOpen o
  ⟨by rw [haarOn_apply o, Set.univ_inter, Subgroup.index_mul_measure H o.measurableSet, measure_univ]⟩

theorem ae_haarOn : ∀ᵐ g ∂haarOn H, g ∈ H := Measure.ae_smul_measure (ae_restrict_mem o.measurableSet) _

theorem haarOn_mul_left (hg : g ∈ H) (A : Set GalQ) : haarOn H {σ | g * σ ∈ A} = haarOn H A := by
  rw [haarOn_apply o, haarOn_apply o, ← measure_preimage_mul haar g (A ∩ H)]
  congr 2; ext; simp [H.mul_mem_cancel_left hg]

theorem haarOn_mul_right (hg : g ∈ H) (A : Set GalQ) : haarOn H {σ | σ * g ∈ A} = haarOn H A := by
  rw [haarOn_apply o, haarOn_apply o, ← measure_preimage_mul_right haar g (A ∩ H)]
  congr 2; ext; simp [H.mul_mem_cancel_right hg]

theorem haarOn_subgroup {K : Subgroup GalQ} (o' : IsOpen (K : Set GalQ)) : (haarOn H).real K = (K.relIndex H : ℝ)⁻¹ := by
  have := (finiteIndex_of_isOpen o).index_ne_zero
  have e := haar_subgroup (H := K ⊓ H) (o'.inter o)
  rw [← Subgroup.relIndex_mul_index (inf_le_right : K ⊓ H ≤ H), Subgroup.inf_relIndex_right] at e
  rw [Measure.real, haarOn_apply o, ENNReal.toReal_mul]
  erw [← Measure.real, e]
  simp [this]

end

namespace AlgebraicPrime
variable {α β γ : Type*} {f : AlgebraicPrime → α} {f' : AlgebraicPrime → β}

instance instInhabited : Inhabited AlgebraicPrime := ⟨base 0⟩

theorem LocConst.comp_smul (h : LocConst f) (σ : GalQ) : LocConst fun v => f (σ • v) := by
  obtain ⟨H, h⟩ := h
  refine ⟨H.comap (MulAut.conj σ).toMonoidHom (IsTopologicalGroup.continuous_conj σ), fun g hg v => ?_⟩
  simpa [mul_smul] using h (σ * g * σ⁻¹) hg (σ • v)

theorem LocConst.pi {ι : Type*} [Finite ι] {α : ι → Type*} {f : AlgebraicPrime → ∀ k, α k} (h : ∀ k, LocConst fun v => f v k) :
    LocConst f := by
  have := Fintype.ofFinite ι
  choose H h using h
  exact ⟨Finset.univ.inf H, fun g hg v => funext fun k => h k g (Finset.inf_le (f := H) (Finset.mem_univ k) hg) v⟩

theorem LocConst.exists_normal (h : LocConst f) : ∃ H : OpenNormalSubgroup GalQ, ∀ g ∈ H, ∀ v, f (g • v) = f v := by
  obtain ⟨H, h⟩ := h
  obtain ⟨N, le⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one H.isClopen H.one_mem
  exact ⟨N, fun g hg => h g (le hg)⟩

namespace Simple
variable [Zero α] [Zero γ]

theorem zero : Simple fun _ => (0 : α) := ⟨locConst_const 0, ∅, fun _ _ => rfl⟩

theorem map_loc (h : Simple f) (h' : LocConst f') (φ : α → β → γ) (z : ∀ b, φ 0 b = 0) : Simple fun v => φ (f v) (f' v) :=
  ⟨h.loc.map₂ h' φ, h.supp.imp fun _ s v hv => by rw [s v hv, z]⟩

theorem map (h : Simple f) (φ : α → γ) (z : φ 0 = 0) : Simple fun v => φ (f v) :=
  h.map_loc h.loc (fun a _ => φ a) fun _ => z

theorem map₂ [Zero β] (h : Simple f) (h' : Simple f') (φ : α → β → γ) (z : φ 0 0 = 0) : Simple fun v => φ (f v) (f' v) := by
  obtain ⟨S, s⟩ := h.supp
  obtain ⟨S', s'⟩ := h'.supp
  refine ⟨h.loc.map₂ h'.loc φ, S ∪ S', fun v hv => ?_⟩
  rw [Finset.notMem_union] at hv
  rw [s v hv.1, s' v hv.2, z]

theorem comp_smul (h : Simple f) (σ : GalQ) : Simple fun v => f (σ • v) :=
  ⟨h.loc.comp_smul σ, h.supp.imp fun _ s _ hv => s _ hv⟩

theorem finite_range (h : Simple f) : (Set.range f).Finite := by
  obtain ⟨S, s⟩ := h.supp
  refine ((h.loc.finite_image S).insert 0).subset ?_
  rintro _ ⟨v, rfl⟩
  exact (em (v.p ∈ S)).symm.imp (s v) fun m => ⟨v, m, rfl⟩

theorem ite (h : Simple f) {P : AlgebraicPrime → Prop} [DecidablePred P] (hP : LocConst P) : Simple fun v => if P v then f v else 0 := by
  classical
  convert h.map_loc hP (fun a b => if b then a else 0) (by simp)

variable {a b : AlgebraicPrime → ℝ}

theorem mul (h : Simple a) (h' : LocConst b) : Simple fun v => a v * b v := h.map_loc h' (· * ·) zero_mul
theorem const_mul (h : Simple a) (c : ℝ) : Simple fun v => c * a v := h.map (c * ·) (mul_zero c)
theorem div_const (h : Simple a) (c : ℝ) : Simple fun v => a v / c := h.map (· / c) (zero_div c)
theorem neg (h : Simple a) : Simple fun v => -a v := h.map (-·) neg_zero
theorem abs (h : Simple a) : Simple fun v => |a v| := h.map (|·|) abs_zero
theorem add (h : Simple a) (h' : Simple b) : Simple fun v => a v + b v := h.map₂ h' (· + ·) (add_zero 0)
theorem sub (h : Simple a) (h' : Simple b) : Simple fun v => a v - b v := h.map₂ h' (· - ·) (sub_zero 0)

end Simple

theorem LocConst.simple_ite [Zero α] (h : LocConst f) (S : Finset ℕ) : Simple fun v => if v.p ∈ S then f v else 0 :=
  ⟨(locConst_p id).map₂ h fun p a => if p ∈ S then a else 0, S, by simp +contextual⟩

theorem integral_p {S : Finset ℕ} (hS : ∀ p ∈ S, p = 0 ∨ p.Prime) (c : ℕ → ℝ) :
    ∫ v : AlgebraicPrime, (if v.p ∈ S then c v.p else 0) = ∑ p ∈ S, c p := by
  rw [((locConst_p c).simple_ite S).loc.integral_eq_sum hS (by simp +contextual)]
  exact Finset.sum_congr rfl fun p hp => by simp [base_p (hS p hp), hp]

end AlgebraicPrime

namespace Weight
variable (w : Weight)

@[ext] theorem ext {w w' : Weight} (h : ∀ v, w.d v = w'.d v) : w = w' := by
  cases w; cases w'; congr; exact funext h

theorem measurable : Measurable w.d := w.simple.loc.measurable

theorem exists_ne_zero : ∃ v, w.d v ≠ 0 := by
  by_contra! h
  simpa [h] using w.total

theorem law_apply (A : Set AlgebraicPrime) : w.law A = ∫⁻ v in A, .ofReal (w.d v) := withDensity_apply' _ A

theorem law_real (A : Set AlgebraicPrime) : w.law.real A = ∫ v in A, w.d v := by
  rw [Measure.real, law_apply, integral_eq_lintegral_of_nonneg_ae (.of_forall w.nonneg) w.measurable.aestronglyMeasurable]

theorem ae_ne_zero : ∀ᵐ v ∂w.law, w.d v ≠ 0 :=
  (ae_withDensity_iff w.measurable.ennreal_ofReal).2 (.of_forall fun v h e => h (by simp [e]))

theorem lintegral_law (f : AlgebraicPrime → ℝ≥0∞) : ∫⁻ v, f v ∂w.law = ∫⁻ v, .ofReal (w.d v) * f v :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ w.measurable.ennreal_ofReal (by simp) f

theorem integral_law (f : AlgebraicPrime → ℝ) : ∫ v, f v ∂w.law = ∫ v, w.d v * f v := by
  rw [law, integral_withDensity_eq_integral_toReal_smul w.measurable.ennreal_ofReal (by simp)]
  simp [w.nonneg]

theorem integrable_law {f : AlgebraicPrime → ℝ} (h : AlgebraicPrime.LocConst f) : Integrable f w.law := by
  rw [law, integrable_withDensity_iff_integrable_smul' w.measurable.ennreal_ofReal (by simp)]
  simpa [w.nonneg] using (w.simple.mul h).integrable

@[simps] def translate (σ : GalQ) : Weight where
  d v := w.d (σ⁻¹ • v)
  nonneg _ := w.nonneg _
  simple := w.simple.comp_smul σ⁻¹
  total := (integral_smul_eq_self w.d).trans w.total

theorem law_translate (σ : GalQ) : MeasurePreserving (σ • ·) w.law (w.translate σ).law := by
  refine ⟨measurable_const_smul σ, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_const_smul σ) hs, law_apply, law_apply,
    ← (measurePreserving_smul σ volume).setLIntegral_comp_preimage hs (w.translate σ).measurable.ennreal_ofReal]
  simp

@[simps] def single (p : ℕ) (h : p = 0 ∨ p.Prime) : Weight where
  d v := if v.p = p then 1 else 0
  nonneg _ := by positivity
  simple := by simpa using (AlgebraicPrime.locConst_const (1 : ℝ)).simple_ite {p}
  total := by simpa using AlgebraicPrime.integral_p (S := {p}) (by simpa using h) fun _ => 1

instance instInhabited : Inhabited Weight := ⟨single 0 (.inl rfl)⟩

open Classical in
def normalize (f : AlgebraicPrime → ℝ) : Weight :=
  if h : (∀ v, 0 ≤ f v) ∧ AlgebraicPrime.Simple f ∧ 0 < ∫ v, f v then
    ⟨fun v => f v / ∫ v, f v, fun v => div_nonneg (h.1 v) h.2.2.le, h.2.1.div_const _, by rw [integral_div, div_self h.2.2.ne']⟩
  else default

theorem normalize_d {f : AlgebraicPrime → ℝ} (n : ∀ v, 0 ≤ f v) (s : AlgebraicPrime.Simple f) (p : 0 < ∫ v, f v) (v : AlgebraicPrime) :
    (normalize f).d v = f v / ∫ v, f v := by simp [normalize, n, s, p]

def cond (A : Set AlgebraicPrime) : Weight := normalize (A.indicator w.d)

variable {w} {A : Set AlgebraicPrime}

theorem cond_d (h : AlgebraicPrime.LocConst (· ∈ A)) (p : 0 < w.law.real A) (v : AlgebraicPrime) :
    (w.cond A).d v = A.indicator w.d v / w.law.real A := by
  classical
  have e : ∫ v, A.indicator w.d v = w.law.real A := by rw [law_real, integral_indicator (s := A) h.measurableSet]
  rw [cond, normalize_d (Set.indicator_nonneg fun v _ => w.nonneg v) (w.simple.ite h) (e ▸ p), e]

theorem cond_d_le (h : AlgebraicPrime.LocConst (· ∈ A)) (p : 0 < w.law.real A) (v : AlgebraicPrime) :
    (w.cond A).d v ≤ (w.law.real A)⁻¹ * w.d v := by
  rw [cond_d h p, div_eq_inv_mul]
  gcongr
  exact Set.indicator_le_self' (fun v _ => w.nonneg v) v

theorem cond_d_ne_zero (h : AlgebraicPrime.LocConst (· ∈ A)) (p : 0 < w.law.real A) {v : AlgebraicPrime} :
    (w.cond A).d v ≠ 0 ↔ v ∈ A ∧ w.d v ≠ 0 := by simp [cond_d h p, p.ne']

end Weight
end ShtukaTheory
