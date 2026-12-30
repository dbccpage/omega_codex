import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Sections
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.ScalarSections

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Set Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {j j' : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0} {v w : ℝ}

namespace Line

variable (μ ν : Line P Γ H)

@[simps] def cocycle (w : ℝ) : Cocycle σ P Γ where
  toFun γ i z := μ.factor γ z ^ expo w i
  isFn γ _ := (μ.unit γ).1.pow _
  isMult γ := (μ.unit γ).1.isMult_pow (.expo w)
  one := by simp
  mul := by simp [μ.mul, mul_pow]

def weight (w : ℝ) (i : σ) (g : H) (z : P) : ℝ≥0 := μ.ω g z ^ expo w i

@[simp] theorem zero_cocycle (w) : (0 : Line P Γ H).cocycle (σ := σ) w = 1 := by ext; simp
@[simp] theorem zero_weight (w) : (0 : Line P Γ H).weight (σ := σ) w = 1 := by ext; simp [weight]
@[simp] theorem cocycle_zero : μ.cocycle (σ := σ) 0 = 1 := by ext; simp
@[simp] theorem weight_zero : μ.weight (σ := σ) 0 = 1 := by ext; simp [weight]
@[simp] theorem vert_cocycle (δ : H → P → ℝ) (w) : (vert Γ δ).cocycle (σ := σ) w = 1 := by ext; simp

theorem add_cocycle (w) : (μ + ν).cocycle (σ := σ) w = μ.cocycle w * ν.cocycle w := by ext; simp [mul_pow]

theorem add_weight (w) : (μ + ν).weight (σ := σ) w = μ.weight w * ν.weight w := by ext; simp [weight, mul_pow]

theorem cocycle_add (a : 0 ≤ v) (b : 0 ≤ w) : (μ.cocycle (σ := σ) (v + w)).Same (μ.cocycle v * μ.cocycle w) :=
  fun _ => (scaledExponent_add a b).mono fun i e => by ext; simp [e, pow_add]

theorem weight_add (a : 0 ≤ v) (b : 0 ≤ w) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, μ.weight (v + w) i g z = μ.weight v i g z * μ.weight w i g z :=
  (scaledExponent_add a b).mono fun i e => by simp [weight, e, pow_add]

theorem keeps_weight (w) : (μ.cocycle (σ := σ) w).Keeps (μ.weight w) := fun _ => .of_forall (by simp [weight, ← mul_pow, μ.keeps_ω])

theorem isMetric_ω : IsMetric fun _ : σ => μ.ω := by
  choose C l using fun R g => (μ.trop g).exists_le R
  exact IsWeight.isMetric ⟨fun R => (μ.step R).map fun f _ z => (ℓ : ℝ≥0) ^ f z, fun R g => ⟨1, (const_le_size ((ℓ : ℝ≥0) ^ C R g) one_pos).mono fun _ h z m =>
    (ell_rpow_strictMono.monotone (le_of_abs_le (l R g z m))).trans h⟩⟩ fun R g =>
      ⟨_, NNReal.rpow_pos ell_pos, fun _ z m => ell_rpow_strictMono.monotone (neg_le_of_abs_le (l R g z m))⟩

theorem isMetric (w) : IsMetric (μ.weight (σ := σ) w) := μ.isMetric_ω.power (.expo w)

end Line

section
variable [LeafAction P Γ] (p : Polarisation P Γ)

@[simp] theorem ω_line (g z) : (p.line H).ω g z = p.ω z := rpow_logb (p.pos z)
@[simp] theorem cocycle_line : (p.line H).cocycle (σ := σ) = p.cocycle := rfl
@[simp] theorem weight_line : (p.line H).weight (σ := σ) = p.weight := by ext; simp [Line.weight, Polarisation.weight]

end

namespace Sect

variable (s t : Sect P Γ H)

theorem nnnorm_le {a g} (m : g ∈ s.Z a) (z) : ‖s.θ a z‖₊ ≤ s.line.ω g z := rpow_logNorm ((s.unit a).3 z) ▸ ell_rpow_strictMono.monotone (s.le m z)

theorem mem_supp {g z} : (g, z) ∈ s.supp ↔ ∃ a, g ∈ s.Z a ∧ ‖s.θ a z‖₊ = s.line.ω g z :=
  exists_congr fun a => and_congr_right' (rpow_logNorm ((s.unit a).3 z) ▸ ell_rpow_strictMono.injective.eq_iff.symm)

theorem eq_of_lt {a b g z} (m : g ∈ s.Z a) (n : g ∈ s.Z b) (h : (ℓ : ℝ≥0)⁻¹ * s.line.ω g z < ‖s.θ a z‖₊) (k : (ℓ : ℝ≥0)⁻¹ * s.line.ω g z < ‖s.θ b z‖₊) :
    a = b := by
  rw [← rpow_logNorm ((s.unit _).3 z), inv_mul_eq_div, Line.ω, ← NNReal.rpow_sub_one ell_pos.ne'] at h k
  exact s.apart m n (ell_rpow_strictMono.lt_iff_lt.1 h) (ell_rpow_strictMono.lt_iff_lt.1 k)

theorem eventually_le (R) {C ε} (c : IsCompact C) (p : 0 < ε) : ∀ᶠ a in cofinite, (s.Z a ∩ C).Nonempty → ∀ z ∈ region P R, ‖s.θ a z‖₊ ≤ ε :=
  (s.small R (Real.logb ℓ (ε : ℝ≥0)) c).eventually_cofinite_notMem.mono fun _ h n z m => not_lt.1 fun l => h ⟨n, z, m, (logb_le_iff p (p.trans l)).2 l.le⟩

def scalar (L : Cuts K P H) (w : ℝ) : L.End := L.scalar s.Z fun a i z => s.θ a z ^ expo w i

theorem isScalar (h : 0 < w) : IsScalar s.Z fun a (i : σ) z => s.θ a z ^ expo w i where
  measurable := s.measurable
  isMult a := (s.unit a).1.isMult_pow (.expo w)
  coef := ⟨⊥, fun a => .of_forall fun _ => (s.unit a).1.pow _⟩
  small R t k := by
    obtain ⟨η, p, e⟩ := exists_pos_pow_exponent_le_size (σ := σ) h t
    exact (s.eventually_le R k p).mono fun a s n => e.mono fun i e z m => by grw [nnnorm_pow, s n z m, e]

theorem permutes_cocycle (w) : (s.line.cocycle w).Permutes s.Z fun a (i : σ) z => s.θ a z ^ expo w i := fun γ =>
  (s.permutes γ).imp fun _ h a => ⟨(h a).1, .of_forall (by simp [(h a).2, mul_pow])⟩

end Sect

namespace BasePointFreeSections

variable (W : BasePointFreeSections P Γ H)

theorem nef_line : W.line.Nef := ⟨W, rfl⟩

theorem nef (g) : Half.Nef ⊥ (W.line.ω g) := fun R => by
  classical
  obtain ⟨T, l⟩ := (W.line.trop g).exists_le R
  refine ⟨Finset.univ.biUnion fun c => ((W.sect c).small R (-T) (isCompact_singleton (x := g))).toFinset.image (W.sect c).θ, ?_, fun z m => le_antisymm ?_ ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image]; rintro _ ⟨c, -, a, -, rfl⟩; exact ((W.sect c).unit a).1
  · simp only [maxNorm, Finset.sup_le_iff, Finset.mem_biUnion, Finset.mem_image, Finite.mem_toFinset]
    rintro _ ⟨c, -, a, ⟨⟨_, k, rfl⟩, -⟩, rfl⟩; exact W.line_sect c ▸ (W.sect c).nnnorm_le k z
  · obtain ⟨c, a, k, e⟩ := W.cover (g, z)
    rw [W.line_sect] at e
    rw [Line.ω, ← e, rpow_logNorm (((W.sect c).unit a).3 z)]
    exact Finset.le_sup (f := fun θ : P → Cl => ‖θ z‖₊) (Finset.mem_biUnion.2 ⟨c, by simp, Finset.mem_image_of_mem _
      ((Finite.mem_toFinset _).2 ⟨⟨g, k, rfl⟩, z, m, e ▸ neg_le_of_abs_le (l z m)⟩)⟩)

end BasePointFreeSections

theorem Line.Nef.isNef_ω {μ : Line P Γ H} : μ.Nef → IsNef fun _ : σ => μ.ω := fun ⟨W, e⟩ => μ.isMetric_ω.1.isNef (e ▸ W.nef)

theorem Line.Nef.isNef {μ : Line P Γ H} (h : μ.Nef) (w) : IsNef (μ.weight (σ := σ) w) := h.isNef_ω.power (.expo w)

namespace Sect

variable (s t : Sect P Γ H) [IsFoliation P Γ H] {L : Cuts K P H} {x : L.Fun}

theorem commute (a : 0 < v) (b : 0 < w) : Commute (s.scalar L v) (t.scalar L w) := by
  lamination_instances P Γ H; exact (s.isScalar a).commute (t.isScalar b)

theorem le_scalar (l : L.Le x ρ) (k : IsWeight ρ) (h : 0 < w) : L.Le (s.scalar L w x) (ρ * s.line.weight w) := by
  lamination_instances P Γ H
  refine (s.isScalar h).le k (k.mul (s.line.isMetric w).1) (fun a R => .of_forall fun i g m z _ => ?_) l
  grw [nnnorm_pow, s.nnnorm_le m.1, mul_comm]; rfl

theorem scalar_mem (L : Label K P Γ H) {x} (m : x ∈ L.sections j) (h : 0 < w) : s.scalar L.toCuts w x ∈ L.sections (j * s.line.cocycle w) :=
  L.scalar_mem (s.isScalar h) (s.permutes_cocycle w) (fun _ => .of_forall fun _ _ => mul_comm ..) m

theorem scalar_mul (h : 0 < w) : (s.mul t).scalar L w = s.scalar L w * t.scalar L w := LinearMap.ext fun x => by
  lamination_instances P Γ H
  have a := s.isScalar (σ := σ) h; have b := t.isScalar (σ := σ) h
  refine (HasSum.prod_fiberwise (((s.mul t).isScalar h).hasSum x) fun i => ?_).unique (a.hasSum (t.scalar L w x))
  refine ((b.hasSum x).map (L.only (s.Z i) * L.mul _) ((Cuts.continuous_only _).comp (Jets.continuous_mul (a.isMult i)))).congr_fun fun k => ?_
  have e := Jets.mul_mul (J := L.toJets) (a.isMult i) (b.isMult k)
  simp only [Pi.mul_def] at e
  simp only [mul, mul_pow, e, Cuts.only_inter (s.measurable i) (t.measurable k), Function.comp, Module.End.mul_apply,
    Cuts.only_mul (t.Z k) (a.isMult i)]

omit [IsFoliation P Γ H] in
theorem _root_.SteinbergRankThree.Lam.IsScalar.scalar_unit [OpensMeasurableSpace H] {Z : Unit → Set H} {f} (h : IsScalar Z f) : L.scalar Z f = L.only (Z ()) * L.mul (f ()) :=
  LinearMap.ext fun x => (h.hasSum x).unique (hasSum_unique _)

theorem scalar_one {δ : H → P → ℝ} (k : IsVertical Γ δ) (p) (h : 0 < w) : (one k p).scalar L w = L.only univ := by
  lamination_instances P Γ H; exact ((one k p).isScalar h).scalar_unit.trans (by simp only [one, one_pow]; erw [Jets.mul_one', mul_one])

theorem scalar_const (n) (h : 0 < w) : (const P Γ H n).scalar L w = L.only univ * L.mul fun i _ => (ℓ ^ (-n)) ^ expo w i := by
  lamination_instances P Γ H; exact ((const P Γ H n).isScalar h).scalar_unit

end Sect

end SteinbergRankThree.Bundles
