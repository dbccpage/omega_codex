import Gln.GaussianModel.Foundations.Motives.GaloisMarks.MarkingAverages
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.GridRounding
import Gln.GaussianModel.Foundations.Motives.Reductions.Curve
import Gln.GaussianModel.Foundations.Statement.ExistenceOfCurves
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology Marks
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos Acts)
variable {L : Lin} [World L] {M N ι t ξ : ℝ}

theorem _root_.GaussianFoundations.Flag.MomentLE.mono {y : L.SubspaceFlag} (h : y.MomentLE M) (l : M ≤ N) : y.MomentLE N := le_trans h (by gcongr)

theorem _root_.GaussianFoundations.Flag.MomentLE.norm_le {y : L.SubspaceFlag} (h : y.MomentLE M) (l : 1 ≤ M) : ‖y‖ ≤ M := by
  have n : 0 ≤ᵐ[y.law] fun x => x ^ 4 := .of_forall fun x => by dsimp; positivity
  have i := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) n).1 (ne_top_of_le_ne_top (by simp) h)
  rw [MomentLE, ← ofReal_integral_eq_lintegral_ofReal i n, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
  refine sqrt_le_iff.2 ⟨by linarith, (integral_mono (g := fun x => (1 + x ^ 4) / 2) y.integrable_sq (by fun_prop) fun x => ?_).trans ?_⟩
  · linarith [sq_nonneg (x ^ 2 - 1)]
  · rw [integral_div, integral_add (by fun_prop) i]; simp; nlinarith

def Curve.shrink [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z) (s : Set Nat.Primes) (l : s ⊆ C.good) (h : ∀ᶠ p in cofinite, p ∈ s) :
    Curve D Z :=
  { C with good := s, eventually_good := h, crossing p m := C.crossing p (l m), conj_frob p m := C.conj_frob p (l m), chain p m := C.chain p (l m),
           apart p m := C.apart p (l m) }

namespace Marking
variable (m : Marking L)

variable {m} in
theorem Bounded.mono (h : m.Bounded M) (l : M ≤ N) : m.Bounded N := ⟨h.genus.trans l, h.moment.mono l, fun p k => h.good p (l.trans_lt k)⟩

instance : m.field.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 m.isGalois

abbrev G := GalQ ⧸ m.field.fixingSubgroup

instance : DiscreteTopology m.G := QuotientGroup.discreteTopology m.field.fixingSubgroup_isOpen
instance : Fintype m.G := @Fintype.ofFinite _ finite_of_compact_of_discrete

theorem isLocallyConstant_mk : IsLocallyConstant fun σ : GalQ => (σ : m.G) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

def γ : m.G →* Aut L := QuotientGroup.lift _ m.act m.act_eq_one

theorem isLocallyConstant_act : IsLocallyConstant m.act := m.isLocallyConstant_mk.comp m.γ

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D)

theorem isMarks : IsMarks D fun ω => m.act (F ω) := .of_frobenius F fun _ => m.isLocallyConstant_act

theorem isAvg (ι t ξ) : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => (m.act (F ω))⁻¹ • m.flag := avg_windowLoads ((m.isMarks F).map (·⁻¹ • m.flag)) ..

variable [Averages L]

@[simp] theorem mean_avg : (m.avg F ι t ξ).mean = 0 := by simp [avg, mean_average (m.isAvg F ι t ξ), m.mean_eq]

theorem norm_avg_le : ‖m.avg F ι t ξ‖ ≤ ‖m.flag‖ := by
  have := m.flag.norm_nonneg
  grw [avg, (m.isAvg F ι t ξ).norm_le, (m.isAvg F ι t ξ).integral_le (C := ‖m.flag‖) (fun _ => Flag.norm_nonneg _) (by simp), degree_windowLoads_le, one_mul]

theorem norm_upper_le {ω k} : ‖m.upper F ι t ξ ω k‖ ≤ ‖m.flag‖ := (Aut.norm_smul ..).trans_le (m.norm_avg_le F)

omit [Averages L] in
theorem isMarks_upper (ι t ξ k) : IsMarks D (m.upper F ι t ξ · k) :=
  (m.isMarks F).map₂ (.of_prime id) fun g (p : Nat.Primes) => g ^ k • m.avg F ι t (ξ + k * log p)

end Marking

namespace Marks
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) (ok : ℕ → Prop) {m : Marking L}

structure Models (A : Setup D m.G) (M : ℝ) : Prop where
  le : A.BoundsData (M ^ 8)
  bounded : m.Bounded M
  big : 10000 ≤ M
  γ (σ : GalQ) : A.γ σ = m.act σ
  frob (ω) : A.F ω = F ω
  good (p) : m.Good p ∧ ok p → p ∈ A.C.good
  near : d2 A.m m.flag ≤ M⁻¹

def HasModels (ι M : ℝ) : Prop := ∀ m : Marking L, m.Bounded M → ∀ (t x y) (z : L.SubspaceFlag), 0 < x → x ≤ y → y < ι → y - x ≤ ι / 2 →
  ∃ A : Setup D m.G, Models F ok A M ∧ A.ι = ι ∧ A.t = t ∧ A.x = x ∧ A.y = y ∧ z.In (On A.S ·)

variable {F ok}

theorem hasModels [PrimeWeights] {bad 𝒞} (T : F.HasCurves bad 𝒞) (avoids : ∀ p ∈ bad, ¬ok p) (i : ι ∈ Ioc 0 (1 / 2)) :
    ∀ᶠ M in atTop, HasModels F ok ι M := by
  obtain ⟨C, T⟩ := T
  obtain ⟨W, -, weighs⟩ := exists_weighs
  filter_upwards [eventually_ge_atTop 10000, eventually_ge_atTop C, eventually_ge_atTop W, eventually_ge_atTop ι⁻¹,
    bad.eventually_all.2 fun p _ => eventually_ge_atTop (p : ℝ)] with M big hC hW hι small m b t x y z c₁ c₂ c₃ c₄
  obtain ⟨Z, c, -, e, k⟩ := T m.field
  let r : m.G ≃* Gal(m.field/ℚ) := QuotientGroup.liftEquiv _ (GalQ.res_surjective m.field) (by ext; exact (GalQ.res_eq_one _).symm)
  let j := e.trans r.symm
  let col : Z →* m.G := j.toMonoidHom.comp (Z.phase.codRestrict _ Z.pos_phase)
  have := Finite.of_equiv _ j.symm.toEquiv
  obtain ⟨φ, hφ, -, bound, mean, near⟩ := exists_truncation (by simp) (by linarith) m.mean_eq b.moment
  have sites (y : L.SubspaceFlag) : ∀ᶠ S in Site.large, y.In (On S ·) :=
    let ⟨_, c, o⟩ := exists_sites y; (Site.eventually_subset c).mono fun _ l τ => On.mono (o τ) l
  obtain ⟨S, cS, on, onz⟩ := Site.exists_large ((eventually_all.2 fun g => sites (m.γ g • m.flag.comp φ hφ)).and (sites z))
  obtain ⟨ϖ, d⟩ := c.exists_copy cS
  have one : 1 ≤ M := by linarith
  have le : M ≤ M ^ 8 := le_self_pow₀ one (by norm_num)
  have lc : IsLocallyConstant col := .comp ((IsLocallyConstant.iff_continuous _).2 (Z.continuous_phase.subtype_mk _)) j
  have un {p} (g : m.Good p) := (inertia_le_iff_not_dvd m.field p.2).1 g
  let c' := (c.copy ϖ).shrink {p | p ∉ bad ∧ m.Good p} (fun p g => k.good p g.1 (un g.2))
    (bad.eventually_cofinite_notMem.and ((eventually_primes_iff (Q := fun p => inertia p ≤ _)).2 (eventually_inertia_le m.field)))
  have pM : 0 < M := by linarith
  replace hι := inv_le_of_inv_le₀ i.1 hι
  refine ⟨⟨⟨Z, c', col, lc, fun g => ?_, j, fun _ => rfl, fun ω => F ω, .of_frobenius F fun _ => m.isLocallyConstant_mk,
    fun {p} g => (k.frob p g.1 (un g.2)).mono fun v h => ?_, t, 2 * M ^ 2, by positivity, fun ξ g ℓ h l p => ?_⟩, m.γ, m.flag.comp φ hφ, M ^ 3, one_le_pow₀ one,
    m.neutral.comp (isLat_class _) hφ, lawSupportedIn_comp _ hφ measurableSet_Icc bound, mean, S, cS, d.symm, on, ι, x, y, c₁, c₂, c₃, i.2, c₄⟩,
    ⟨⟨big.trans le, ?_, ?_, weighs.mono (hW.trans le), fun p k => ⟨fun m => by linarith [small p m], b.good p (le.trans_lt k)⟩⟩, b, big,
      fun _ => rfl, fun _ => rfl, fun p g => ⟨(avoids p · g.2), g.1⟩, near⟩,
    rfl, rfl, rfl, rfl, onz⟩
  · obtain ⟨z, rfl⟩ := j.surjective g
    exact ⟨z, congrArg j (Subtype.ext (show Z.phase z = z by simp [Z.phase_apply, show Z.pos z = 0 from z.2]))⟩
  · exact r.symm_apply_eq.2 (AlgEquiv.ext fun x => Subtype.ext ((h x).trans (AlgEquiv.restrictNormalHom_apply m.field _ x).symm))
  · intro ψ
    have o : Rules.IsOpenProfile ψ := isOpenProfile_constIndicatorProfile_Ioo p.le ((isOpen_Ioo.preimage Z.continuous_pos).inter (lc {g})) fun _ h => h.1
    have e : stripOf h ξ ℓ (j.symm g) = ψ := congrArg (constIndicatorProfile h) (Set.ext fun z => and_congr_right' (.trans (.symm Subtype.ext_iff)
      (j.eq_symm_apply (y := ⟨Z.phase z, Z.pos_phase z⟩))))
    have := Rules.comass_nonneg o.profile; have := l.1
    have two : 1 ≤ ℓ⁻¹ := (one_le_inv₀ l.1).2 (by linarith [l.2])
    have pos : 0 ≤ genus m.field + log ℓ⁻¹ := add_nonneg (add_nonneg zero_le_one (log_nonneg (by
      rw [NumberField.rootDiscr_def]; exact one_le_rpow (mod_cast Int.one_le_abs (NumberField.discr_ne_zero _)) (by positivity)))) (log_nonneg two)
    refine le_trans (e ▸ k.energy ξ (j.symm g) h p ℓ l) (ENNReal.ofReal_le_ofReal ?_)
    grw [hC, b.genus, log_le_self (by positivity), mul_right_comm]; gcongr ?_ * _; field_simp; nlinarith [l.2]
  · dsimp only; grw [← hι]; field_simp; linarith [le_self_pow₀ one four_ne_zero]
  · dsimp only; grw [← hι]; field_simp; linarith

namespace Models
variable {A : Setup D m.G} (h : Models F ok A M)
include h

theorem smul_Y (ω k ξ) : m.act (F ω) ^ k • A.Y ξ 1 = A.Y ξ (A.F ω ^ k) := by rw [← h.γ, ← h.frob, ← map_pow, A.smul_Y, mul_one]

variable [Averages L] (f : Beyond (M ^ 8) ξ)
include f

theorem d2_le : d2 (A.Y ξ 1) (m.avg F A.ι A.t ξ) ≤ 3 / M + (A.y - A.x) / A.ι * ‖m.flag‖ := by
  have i := A.ι_pos; have big := h.big; have := m.flag.norm_nonneg
  have pM : 0 < M := by linarith
  obtain ⟨u, a, hu⟩ := h.le.weighs.near i (le_refl ξ)
  obtain ⟨c₁, c₂, c₃, -⟩ := A.cut
  have k := m.isAvg F A.ι A.t ξ
  have x := (A.avg ξ).d2_le_of_le k.marks (C := M⁻¹) (.of_forall fun ω => by simpa [Setup.mark, h.frob, h.γ] using h.near)
  have y := ((A.avg ξ).of_marks k.marks).d2_loads k this (by simp) (u := u + A.ι⁻¹ • weights (A.y - A.x) (ξ + A.x)) fun p => by
    have e : A.load ξ p = A.ι⁻¹ * weights A.ι ξ p - A.ι⁻¹ * weights (A.y - A.x) (ξ + A.x) p := by
      rw [← mul_sub]; refine congrArg (A.ι⁻¹ * ·) ?_
      simp only [Finsupp.add_apply, weights_apply]; clear * - c₁ c₂ c₃; grind
    have := abs_le.1 (hu p); have := mul_nonneg (inv_pos.2 i).le (weights_nonneg (A.y - A.x) (ξ + A.x) p)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, abs_le]; constructor <;> linarith
  simp only [sub_self, abs_zero, zero_div, mul_zero, zero_mul, add_zero, map_add, degree_smul] at y
  rw [Setup.Y, map_one, one_smul]; refine (d2_triangle ..).trans ((add_le_add x y).trans ?_)
  grw [h.le.degree_le f, a, f.error h.le.pos, (h.le.weight f (by linarith) (by linarith)).2]
  have : 2 * ((M ^ 8) ^ 2)⁻¹ * A.ι⁻¹ * ‖m.flag‖ ≤ M⁻¹ := by
    grw [h.bounded.moment.norm_le (by linarith), show A.ι⁻¹ ≤ M ^ 8 from (inv_le_iff_one_le_mul₀ i).2 (by linarith [h.le.b, A.one_le])]
    field_simp; linarith [le_self_pow₀ (a := M) (n := 6) (by linarith) (by norm_num)]
  linear_combination this

theorem d2_upper (e : A.x = A.y) (ω : PrimePlace L) (k : ℕ) : d2 (A.Y (ξ + k * log ω.1) (A.F ω ^ k)) (m.upper F A.ι A.t ξ ω k) ≤ 3 / M := by
  have := log_prime_pos ω.1
  simpa [← h.smul_Y, Marking.upper, e] using h.d2_le (f.mono (ξ' := ξ + k * log ω.1) (le_add_of_nonneg_right (by positivity)))

theorem d2_avg (e : A.x = A.y) : d2 (A.Y ξ 1) (m.avg F A.ι A.t ξ) ≤ 3 / M := by simpa [e] using h.d2_le f

end Models
end GaussianFoundations.Motives.Marks
