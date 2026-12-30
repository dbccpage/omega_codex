import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Defs
import Gln.GaussianModel.Foundations.Motives.Averages.Marks
import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]

section
variable {Z : Flow} {φ ψ : Z → ℝ} {U : Set Z} {h a b : ℝ}

theorem mem_of_constIndicatorProfile_pos {z} (p : 0 < constIndicatorProfile h U z) : z ∈ U := mem_of_indicator_ne_zero p.ne'
theorem slab_apply_of_mem {z} (p : z ∈ U) : constIndicatorProfile h U z = h := indicator_of_mem p _
theorem constIndicatorProfile_le (p : 0 ≤ h) (z) : constIndicatorProfile h U z ≤ h := indicator_le_self' (fun _ _ => p) z

theorem isOpenProfile_constIndicatorProfile_Ioo (p : 0 ≤ h) (o : IsOpen U) (l : U ⊆ Z.pos ⁻¹' Ioo a b) : IsOpenProfile (constIndicatorProfile h U) :=
  ⟨indicator_nonneg fun _ _ => p, o.lowerSemicontinuous_indicator p, ⟨h, forall_mem_range.2 (constIndicatorProfile_le p)⟩,
    .intro (Z.isCompact_setOf_pos_mem_Icc a b) fun _ n => indicator_of_notMem (fun m => n (Ioo_subset_Icc_self (l m))) _⟩

theorem mass_constIndicatorProfile (o : IsOpen U) : mass (constIndicatorProfile h U) = volume.real U * h := integral_indicator_const _ o.measurableSet

theorem inf_eq_zero (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (d : ∀ z, 0 < φ z → 0 < ψ z → False) : φ ⊓ ψ = 0 :=
  le_antisymm (fun z => not_lt.1 fun h => (lt_inf_iff.1 h).elim (d z)) (le_inf o.nonneg o'.nonneg)

theorem mass_sup (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (d : ∀ z, 0 < φ z → 0 < ψ z → False) : mass (φ ⊔ ψ) = mass φ + mass ψ := by
  simpa [inf_eq_zero o o' d] using Rules.mass_sup_add_inf o.profile o'.profile

section
variable {I : Type*} {s : Finset I} {α : I → Z → ℝ} (C : Curve D Z) {w : ℕ} (o : ∀ i, IsOpenProfile (α i))

theorem exists_of_sum_pos {z} (p : 0 < (∑ i ∈ s, α i) z) : ∃ i ∈ s, 0 < α i z := Finset.exists_lt_of_sum_lt (by simpa using p)

include o

theorem isOpenProfile_sum (s : Finset I) : IsOpenProfile (∑ i ∈ s, α i) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => o i

theorem mass_sum (s : Finset I) : mass (∑ i ∈ s, α i) = ∑ i ∈ s, mass (α i) := by
  induction s using Finset.cons_induction <;> simp [Rules.mass_add (o _).profile (isOpenProfile_sum o _).profile, *]

theorem map_sum_eq_inf {β : Type*} [SemilatticeInf β] [OrderTop β] (f : (Z → ℝ) → β) (d : ∀ {i j z}, 0 < α i z → 0 < α j z → i = j)
    (m : ∑ i ∈ s, mass (α i) < w) (u : ∀ i ∈ s, ∀ z, 0 < α i z → z ∈ U) (zero : (0 : ℝ) < w → f 0 = ⊤)
    (two : ∀ φ ψ, IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → φ ⊓ ψ = 0 → (∀ z, 0 < (φ ⊔ ψ) z → z ∈ U) → f (φ ⊔ ψ) = f φ ⊓ f ψ) :
    f (∑ i ∈ s, α i) = s.inf fun i => f (α i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero m
  | cons i s n ih =>
    have z := inf_eq_zero (o i) (isOpenProfile_sum o s) fun z a b => let ⟨j, k, b⟩ := exists_of_sum_pos b; n (d a b ▸ k)
    have e : ∑ j ∈ s.cons i n, α j = α i ⊔ ∑ j ∈ s, α j := by rw [Finset.sum_cons, ← inf_add_sup, z, zero_add]
    rw [e, two _ _ (o i) (isOpenProfile_sum o s) (by rwa [← e, mass_sum o]) z
      (e ▸ fun z p => let ⟨j, k, b⟩ := exists_of_sum_pos p; u j k z b), ih _ fun j k => u j (by simp [k]), Finset.inf_cons]
    rw [Finset.sum_cons] at m; linarith [Rules.mass_nonneg (o i).profile]

theorem K_sum (d : ∀ {i j z}, 0 < α i z → 0 < α j z → i = j) (m : ∑ i ∈ s, mass (α i) < w) : C.K w (∑ i ∈ s, α i) = s.inf fun i => C.K w (α i) :=
  map_sum_eq_inf (U := univ) o (C.K w) d m (by simp) (fun p => eq_of_le_of_rk_le le_top (by simp [C.rk_K .zero (Rules.mass_zero.trans_lt p)]))
    fun _ _ a b c _ _ => C.K_sup a b c

end

theorem K_anti (C : Curve D Z) {w : ℕ} (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (l : φ ≤ ψ) (m : mass ψ < w) : C.K w ψ ≤ C.K w φ := by
  rw [← sup_eq_right.2 l] at m ⊢; exact (C.K_sup o o' m).trans_le inf_le_left

end

theorem exp_le_two {x : ℝ} (h : x ≤ 1 / 2) : exp x ≤ 2 := (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])

variable (D G) in
structure Strips where
  Z : Flow
  C : Curve D Z
  col : Z →* G
  locallyConstant : IsLocallyConstant col
  surjective : Function.Surjective col
  equiv : Z.ker ≃ G
  col_eq (z) : col z = equiv ⟨Z.phase z, Z.pos_phase z⟩
  F : PrimePlace L → G
  marks : IsMarks D F
  col_frob {p} : p ∈ C.good → ∀ᵐ v ∂placesOver D p, col (C.frob (p, v)) = F (p, v)
  t : ℝ
  Γ : ℝ
  Γ_nonneg : 0 ≤ Γ
  energy_le (ξ g) {ℓ h : ℝ} : ℓ ∈ Ioc 0 (1 / 2) → 0 < h →
    let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ col z = g}
    C.energy ψ ≤ .ofReal (Γ * h / ℓ * comass ψ)

structure Fits (w : ℕ) (ℓ h : ℝ) : Prop where
  pos : 0 < ℓ
  le : ℓ ≤ 1 / 2
  thick : 0 < h
  thin : h ≤ w

theorem Fits.width {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : (0 : ℝ) < w := f.thick.trans_le f.thin
theorem Fits.lt {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : h * ℓ < w := by nlinarith [f.le, f.thick, f.thin]

variable (G) in
def co (w : ℕ) (ℓ h : ℝ) : ℝ := h * ℓ / Fintype.card G / w

theorem Fits.co_pos {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : 0 < co G w ℓ h := by have := f.width; obtain ⟨⟩ := f; unfold co; positivity

namespace Strips
variable (A : Strips D G) {w : ℕ} {ξ ξ' ℓ ℓ' h h' : ℝ} {g : G}

def strip (ξ ℓ h : ℝ) (g : G) : A.Z → ℝ := constIndicatorProfile h {z | A.Z.pos z ∈ Ioo (ξ - A.t) (ξ - A.t + ℓ) ∧ A.col z = g}

omit [Fintype G] in
theorem stripOf_eq (ξ ℓ h g) : stripOf h (ξ - A.t) ℓ g = A.strip ξ ℓ h (A.equiv g) := by
  simp only [stripOf, strip, A.col_eq, A.equiv.apply_eq_iff_eq, Subtype.ext_iff]

def K (w : ℕ) (ξ ℓ h : ℝ) (g : G) : L.Sub Unit := A.C.K w (A.strip ξ ℓ h g)

omit [Fintype G] in
@[simp] theorem col_real (x) : A.col (A.Z.real x) = 1 := by
  simpa using (A.locallyConstant.comp_continuous A.Z.continuous_real).apply_eq_of_preconnectedSpace x 0

omit [Fintype G] in
theorem isOpen (a b g) : IsOpen {z | A.Z.pos z ∈ Ioo a b ∧ A.col z = g} := (isOpen_Ioo.preimage A.Z.continuous_pos).inter (A.locallyConstant {g})

theorem volume_eq (ξ g) (p : 0 ≤ ℓ) : volume.real {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = ℓ / Fintype.card G := by
  have e (g) : volume {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = volume {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = 1} := by
    obtain ⟨u, rfl⟩ := A.surjective g
    rw [← measure_preimage_mul volume (A.Z.real (-A.Z.pos u) * u)]; simp
  have := measure_iUnion (μ := volume) (f := fun g => {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g})
    (fun a b n => disjoint_left.2 fun z h k => n (h.2 ▸ k.2)) fun g => (A.isOpen ..).measurableSet
  rw [show ⋃ g, {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = A.Z.pos ⁻¹' Ioo ξ (ξ + ℓ) by ext; simp,
    A.Z.volume_preimage_pos measurableSet_Ioo] at this
  simp only [Measure.real, e] at this ⊢
  rw [eq_div_iff (by simp)]; simpa [p, mul_comm] using congr($(this).toReal).symm

omit [Fintype G] in
theorem isOpenProfile (ξ ℓ g) (p : 0 ≤ h) : IsOpenProfile (A.strip ξ ℓ h g) := isOpenProfile_constIndicatorProfile_Ioo p (A.isOpen ..) fun _ h => h.1

theorem mass_eq (ξ h g) (p : 0 ≤ ℓ) : mass (A.strip ξ ℓ h g) = h * ℓ / Fintype.card G := by
  rw [strip, mass_constIndicatorProfile (A.isOpen ..), A.volume_eq _ _ p]; ring

theorem sum_mass (ξ h) (p : 0 ≤ ℓ) : ∑ g, mass (A.strip ξ ℓ h g) = h * ℓ := by simp [A.mass_eq _ _ _ p]; field_simp

theorem comass_le (ξ g) (f : Fits w ℓ h) : comass (A.strip ξ ℓ h g) ∈ Icc 0 (2 * exp (ξ - A.t) * (h * ℓ / Fintype.card G)) := by
  have o := A.isOpenProfile ξ ℓ g f.thick.le
  have n z := mul_nonneg (A.Z.exp_pos z).le (o.nonneg z)
  rw [← A.mass_eq ξ h g f.pos.le, mass, ← integral_const_mul]
  refine ⟨integral_nonneg n, integral_mono_of_nonneg (.of_forall n) (o.profile.integrable.const_mul _) (.of_forall fun z => ?_)⟩
  obtain e | e := (o.nonneg z).eq_or_lt
  · simp [← e]
  · refine mul_le_mul_of_nonneg_right ((exp_le_exp.2 (mem_of_constIndicatorProfile_pos e).1.2.le).trans ?_) e.le
    grw [exp_add, exp_le_two f.le, mul_comm]

theorem mass_lt (ξ g) (f : Fits w ℓ h) : mass (A.strip ξ ℓ h g) < w :=
  A.mass_eq ξ h g f.pos.le ▸ (div_le_self (mul_pos f.thick f.pos).le (by simp [Nat.one_le_iff_ne_zero])).trans_lt f.lt

omit [Fintype G] in
theorem energy_ne_top (ξ g) (f : Fits w ℓ h) : A.C.energy (A.strip ξ ℓ h g) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (A.energy_le _ g ⟨f.pos, f.le⟩ f.thick)

theorem toReal_energy_le (ξ g) (f : Fits w ℓ h) :
    (A.C.energy (A.strip ξ ℓ h g)).toReal ≤ A.Γ * h / ℓ * (2 * exp (ξ - A.t) * (h * ℓ / Fintype.card G)) := by
  have := f.pos; have := f.thick; have := A.Γ_nonneg
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((A.energy_le _ g ⟨f.pos, f.le⟩ f.thick).trans ?_)
  gcongr; exact (A.comass_le ξ g f).2

theorem rk_K (ξ g) (f : Fits w ℓ h) : rk (A.K w ξ ℓ h g) = 1 - co G w ℓ h := by
  rw [K, A.C.rk_K (A.isOpenProfile _ _ _ f.thick.le) (A.mass_lt _ _ f), A.mass_eq _ _ _ f.pos.le, co]

theorem bundle_strip_kernel (ξ g) (f : Fits w ℓ h) : Bdl (A.K w ξ ℓ h g) :=
  (A.C.bdl_K (A.isOpenProfile _ _ _ f.thick.le) (A.mass_lt _ _ f)).2 (A.energy_ne_top _ _ f)

omit [Fintype G] in
theorem on_K (w ξ ℓ h g) : On A.C.sites (A.K w ξ ℓ h g) := A.C.on_K ..

theorem ht_K (ξ g) (f : Fits w ℓ h) : ht (A.K w ξ ℓ h g) ≤ 2 * (w + A.Γ * h / ℓ) * exp (ξ - A.t) * co G w ℓ h := by
  have o := A.isOpenProfile ξ ℓ g f.thick.le
  have := f.width; have := f.pos
  obtain ⟨a, b⟩ := A.comass_le ξ g f
  refine le_of_mul_le_mul_left ?_ f.width
  grw [K, A.C.ht_K o (A.mass_lt _ _ f) (A.energy_ne_top _ _ f), A.toReal_energy_le ξ g f, ← show 0 ≤ mass _ from integral_nonneg o.nonneg, sub_zero, b]
  unfold co; apply le_of_eq; field_simp

theorem K_le (ξ g) (f : Fits w ℓ h) (p : 0 ≤ h') (l : h' ≤ h) (a : ξ ≤ ξ') (b : ξ' + ℓ' ≤ ξ + ℓ) : A.K w ξ ℓ h g ≤ A.K w ξ' ℓ' h' g := by
  have o := A.isOpenProfile ξ ℓ g f.thick.le
  refine K_anti _ (A.isOpenProfile _ _ _ p) o (indicator_le' (fun z hz => ?_) fun z _ => o.nonneg z) (A.mass_lt _ _ f)
  exact l.trans (slab_apply_of_mem (by exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)).ge

def Crosses (ω : PrimePlace L) : Prop := ∀ ⦃w ξ ℓ h ξ' ℓ' h' d⦄ (g), Fits w ℓ h → 0 ≤ h' → 0 < d → h' + d ≤ h → ξ + log ω.1 ≤ ξ' →
  ξ' + ℓ' ≤ ξ + log ω.1 + ℓ → ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ ℓ h g) (A.K w ξ' ℓ' h' (g * A.F ω))

theorem crosses {p} (hp : p ∈ A.C.good) : ∀ᵐ v ∂placesOver D p, A.Crosses (p, v) := by
  filter_upwards [A.C.crossing p hp, A.col_frob hp] with v hv e w ξ ℓ h ξ' ℓ' h' d g f n hd l a b
  have := prime_pos p
  rw [show D.thick d (ξ - A.t) (p, v) = d * exp (ξ - A.t + log p) * log p / p * D.ord p v by
    rw [PrimeDivisors.thick, exp_add, exp_log this]; field_simp]
  refine hv w _ _ (A.isOpenProfile ξ ℓ g f.thick.le) (A.isOpenProfile _ _ _ n) ⟨ξ' - A.t, fun z hz => ?_⟩ (A.mass_lt _ _ f) _ (by positivity) fun z hz => ?_
  · exact ⟨(mem_of_constIndicatorProfile_pos hz).1.1.le, by linarith [(mem_of_constIndicatorProfile_pos hz).1.2, f.le]⟩
  · obtain ⟨⟨x, y⟩, c⟩ := mem_of_constIndicatorProfile_pos hz
    refine le_trans (add_le_add (constIndicatorProfile_le n z) ?_) (l.trans (slab_apply_of_mem ?_).ge)
    · rw [div_le_iff₀ (A.Z.exp_pos z), Flow.exp]; gcongr; linarith
    · simp [c, e, A.C.pos_frob]; constructor <;> linarith

structure IsOrbit (p : Nat.Primes) (w : ℕ) (T : ℝ → L.Sub Unit) : Prop where
  anti : Antitone T
  neutral (a) : Neutral (T a)
  on (a) : On A.C.sites (T a)
  rk_eq : ∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w
  vanishes : ∀ᵐ v ∂placesOver D p, ∀ {a ℓ h : ℝ} (ξ g), Fits w ℓ h → h * log p < a → a ≤ w →
    ReductionLE v ((a - h * log p) * exp (ξ - A.t) * D.ord p v) (T a) (A.K w ξ ℓ h g)

theorem exists_orbit {p} (hp : p ∈ A.C.good) (n : 0 < w) : ∃ T, A.IsOrbit p w T := by
  have := Finite.of_equiv _ A.equiv.symm
  obtain ⟨T, a, b, c, d⟩ := A.C.chain p hp w n
  refine ⟨T, a, fun a => (b a).1, fun a => (b a).2, c, d.mono fun v k a ℓ h ξ g f x y => ?_⟩
  simpa [stripOf_eq, K] using k a h (ξ - A.t) ℓ (A.equiv.symm g) f.thick ⟨f.pos, f.le⟩ ⟨x, y⟩

theorem apart {p} (hp : p ∈ A.C.good) (f : Fits w ℓ h) {n : ℕ} (l : n * ℓ ≤ log p) (m : h * log p < w) (ξ) : ∀ᵐ v ∂placesOver D p,
    rk ((Finset.range n ×ˢ .univ).inf fun i => Places.val v (A.K w (ξ + i.1 * ℓ) ℓ h i.2)) ≤ 1 - n * (h * ℓ) / w := by
  have := Finite.of_equiv _ A.equiv.symm
  refine (A.C.apart p hp).mono fun v k => (rk_mono fun x m => Lin.Sub.mem_inter.2 fun i => ?_).trans_eq (k w n h (ξ - A.t) ℓ f.thick ⟨f.pos, f.le⟩ l m)
  rw [sub_add_eq_add_sub, stripOf_eq]
  exact Finset.inf_le (f := fun i : ℕ × G => Places.val v (A.K w (ξ + i.1 * ℓ) ℓ h i.2)) (b := (i.1.1, A.equiv i.2)) (by simp) m

end Strips
end GaussianFoundations.Motives.Marks
