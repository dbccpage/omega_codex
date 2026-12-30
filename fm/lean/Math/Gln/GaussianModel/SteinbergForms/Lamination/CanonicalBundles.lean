import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main
import Gln.GaussianModel.SteinbergForms.HalfSpace.CanonicalWeight
import Gln.GaussianModel.SteinbergForms.Lamination.Groups
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations
noncomputable section
namespace SteinbergForms
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory
open SteinbergRankThree (LeafAction Transversal)
open scoped NNReal

variable [Datum] {σ : Scale}

abbrev Hs₂ := Fin 2 → Hs m

namespace Lam

instance : MulAction Γ LeafGroup := .compHom _ Γ.toGc
instance (priority := high) actionHs : MulAction Γ Hs₂ := .compHom _ (unitMat.comp Γ.subtype)
instance (priority := high) : SMul Γ Hs₂ := actionHs.toSMul

theorem smul_G (γ : Γ) (g : LeafGroup) : γ • g = Γ.toGc γ * g := rfl
theorem smul_eq_unitMat (γ : Γ) (z : Hs₂) : γ • z = unitMat γ.1 • z := rfl

@[fun_prop] theorem isFn_pair_smul {P : Type} [Leaf P] {𝕜} {f : P → Hs₂} (h : IsFn 𝕜 f) (γ : LocalGL₂) : IsFn 𝕜 fun z => γ • f z :=
  isFn_pi fun j => Hs.isFn_smul ((isFn_apply j).comp h) (γ j)

@[fun_prop] theorem isFn_gamma_smul {P : Type} [Leaf P] {𝕜} {f : P → Hs₂} (h : IsFn 𝕜 f) (γ : Γ) : IsFn 𝕜 fun z => γ • f z := isFn_pair_smul h (unitMat γ.1)

theorem denseRange_toGc : DenseRange Γ.toGc := G.toGc_surjective.denseRange.comp Γ.denseRange_toG G.continuous_toGc

theorem finite_toGc {C : Set LeafGroup} {S : Set LocalSL} (c : IsCompact C) (s : IsCompact S) : {γ : Γ | Γ.toGc γ ∈ C ∧ Γ.toSL γ ∈ S}.Finite :=
  Γ.finite (G.isProperMap_toGc.isCompact_preimage c) s

theorem exists_compact_toGc {U : Set LeafGroup} (h : U ∈ 𝓝 1) : ∃ C : Set LocalSL, IsCompact C ∧ ∀ g s, ∃ γ : Γ, Γ.toGc γ * g ∈ U ∧ Γ.toSL γ * s ∈ C :=
  (Γ.exists_compact_SL (G.continuous_toGc.tendsto' 1 1 (map_one _) h)).imp fun _ k => ⟨k.1, G.toGc_surjective.forall.2 k.2⟩

instance : LeafAction Hs₂ Γ := ⟨isFn_gamma_smul isFn_id⟩
instance : ContinuousConstSMul Γ LeafGroup := ⟨fun γ => continuous_const_mul (Γ.toGc γ)⟩
instance : SMulInvariantMeasure Γ LeafGroup volume := ⟨fun γ _ _ => measure_preimage_mul _ (Γ.toGc γ) _⟩
instance : Transversal Γ LeafGroup := ⟨1, by simpa [MulAction.orbit, smul_G, DenseRange] using denseRange_toGc⟩

instance : IsLamination Hs₂ Γ LeafGroup where
  transversal := inferInstance
  leafAction := inferInstance
  openPos := inferInstance
  free {γ g} e := Γ.toGc_injective ((mul_eq_right.1 e : Γ.toGc γ = 1).trans (map_one _).symm)
  proper R c := by
    obtain ⟨S, s, h⟩ := exists_isCompact (m := m) R
    refine (finite_toGc (c.mul c.inv) (isCompact_univ_pi fun _ => s)).subset fun γ ⟨⟨g, a, b⟩, z, x, y⟩ =>
      ⟨⟨_, b, g⁻¹, by simpa, mul_inv_cancel_right (Γ.toGc γ) g⟩, fun j _ => h _ (z j) (mem_region_pi.1 x j) ?_⟩
    rw [Hs.sl_smul, Γ.toGL_toSL]; exact mem_region_pi.1 y j
  cocompact {Z} o := fun ⟨x, hx⟩ => by
    obtain ⟨C, c, h⟩ := exists_compact_toGc ((o.preimage (continuous_mul_const x)).mem_nhds (x := 1) (by simpa))
    obtain ⟨K, k⟩ := exists_spread_le (m := m) ((isCompact_iUnion fun j => c.image (continuous_apply j)).image Matrix.SpecialLinearGroup.continuous_toGL) 1
    obtain ⟨R, l⟩ := pow_unbounded_of_one_lt (K * ℓ ^ 1) one_lt_ell
    refine ⟨R, fun g z => ?_⟩
    choose s hs using fun j => exists_smul_mem_chamber (z j)
    obtain ⟨γ, a, b⟩ := h (g * x⁻¹) s⁻¹
    refine ⟨γ, by simpa [mul_assoc, smul_G] using a, mem_region_pi.2 fun j => mem_region_iff_height.2 ?_⟩
    have k := k _ ⟨_, Set.mem_iUnion.2 ⟨j, _, b, rfl⟩, rfl⟩ _ (chamber_subset (hs j))
    simp only [Pi.mul_apply, Pi.inv_apply] at k
    rw [← Hs.sl_smul, mul_smul, inv_smul_smul, Hs.sl_smul (Γ.toSL γ j), Γ.toGL_toSL] at k
    exact (height_le_spread (s j • z j) _).trans ((mul_le_mul' k (mem_region_iff_height.1 (chamber_subset (hs j)))).trans l.le)

def jacobian (j : Fin 2) (γ : Γ) (z : Hs₂) : Cl := ((z j).factor (unitMat γ.1 j)⁻¹)⁻¹ ^ (m + 1)

@[fun_prop] theorem isFn_jacobian {𝕜} (j γ) : IsFn 𝕜 (jacobian j γ) := (Hs.isFn_factor_inv (isFn_apply j) _).pow _
@[simp] theorem jacobian_one (j z) : jacobian j 1 z = 1 := by simp [jacobian]
@[simp] theorem jacobian_ne_zero (j γ z) : jacobian j γ z ≠ 0 := by simp [jacobian]

theorem jacobian_mul (j) (γ δ : Γ) (z) : jacobian j (γ * δ) z = jacobian j γ z * jacobian j δ (γ⁻¹ • z) := by
  simp [jacobian, Hs.factor_mul, smul_eq_unitMat, mul_pow]

theorem canon_inv_smul (j) (γ : Γ) (z : Hs₂) : ‖jacobian j γ z‖₊ * canon ((γ⁻¹ • z) j) = canon (z j) := by
  rw [smul_eq_unitMat, Pi.smul_apply', canon_smul, show (unitMat γ⁻¹.1 j).1.det = 1 from (Γ.toSL γ⁻¹ j).2]; simp [jacobian]

@[simps] def canonical (w : Width) : Cocycle σ Hs₂ Γ where
  toFun γ i z := ∏ j, jacobian j γ z ^ expo (w j) i
  isFn _ _ := by is_fn
  isMult γ := .prod fun j _ => (isFn_jacobian (𝕜 := ⊥) j γ).isMult_pow (.expo _)
  one := by simp
  mul _ _ _ _ := by simp only [jacobian_mul, mul_pow, Finset.prod_mul_distrib]

def metric (w : Width) (i : σ) (_ : LeafGroup) (z : Hs₂) : ℝ≥0 := ∏ j, canon (z j) ^ expo (w j) i

@[simps] def polarisation : Polarisation Hs₂ Γ where
  ω z := ∏ j, canon (z j) ^ peakDeg m
  ample := .pi fun _ => ample_canon
  factor γ z := ∏ j, jacobian j γ z ^ peakDeg m
  isFn _ := by is_fn
  one := by simp
  mul _ _ _ := by simp only [jacobian_mul, mul_pow, Finset.prod_mul_distrib]
  keeps γ z := by simp only [nnnorm_prod, nnnorm_pow, ← Finset.prod_mul_distrib, ← mul_pow, canon_inv_smul]

variable {v w : Width} {H : Type} [TopologicalSpace H] [MeasurableSpace H]

@[simp] theorem metric_pos (w) (i : σ) (g z) : 0 < metric w i g z := Finset.prod_pos fun _ _ => pow_pos (canon_pos _) _
@[simp] theorem canonical_zero : canonical (σ := σ) 0 = 1 := by ext; simp
@[simp] theorem metric_zero : metric (σ := σ) 0 = 1 := by ext; simp [metric]

theorem canonical_add (a : 0 ≤ v) (b : 0 ≤ w) : (canonical (σ := σ) (v + w)).Same (canonical v * canonical w) := fun _ =>
  (eventually_all.2 fun j => scaledExponent_add (s := v j) (t := w j) (a j) (b j)).mono fun _ e => by
    ext; simp only [Cocycle.mul_apply, canonical_toFun, Pi.add_apply, e, pow_add, Finset.prod_mul_distrib]

theorem metric_add (a : 0 ≤ v) (b : 0 ≤ w) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, metric (v + w) i g z = metric v i g z * metric w i g z :=
  (eventually_all.2 fun j => scaledExponent_add (s := v j) (t := w j) (a j) (b j)).mono fun _ e _ _ => by
    simp only [metric, Pi.add_apply, e, pow_add, Finset.prod_mul_distrib]

theorem cocycle_polarisation (w : ℝ) : (polarisation.cocycle (σ := σ) w).Same (canonical fun _ => peakDeg m * w) := fun _ =>
  (eventually_exponent_nat_mul (peakDeg m) w).mono fun i e => by ext; simp [e, pow_mul, mul_pow]

theorem weight_polarisation (w : ℝ) : ∀ᶠ i : σ in σ.𝒰, polarisation.weight w i = metric (fun _ => peakDeg m * w) i :=
  (eventually_exponent_nat_mul (peakDeg m) w).mono fun i e => by ext; simp [metric, Polarisation.weight, e, pow_mul, mul_pow]

theorem nef_canon_apply (𝕜) (j) : Nef 𝕜 fun z : Hs₂ => canon (z j) := (nef_canon 𝕜).comp (isFn_apply j)
theorem isMetric_canon (j) : IsMetric fun (_ : σ) (_ : H) (z : Hs₂) => canon (z j) := (nef_canon_apply ⊥ j).isMetric fun _ => canon_pos _
theorem isNef_canon (j) : IsNef fun (_ : σ) (_ : H) (z : Hs₂) => canon (z j) := (nef_canon_apply ⊥ j).isNef
theorem isMetric_metric (w) : IsMetric (metric (σ := σ) w) := .prod fun j _ => (isMetric_canon j).power (.expo _)
theorem isNef_metric (w) : IsNef (metric (σ := σ) w) := .prod fun j _ => (isNef_canon j).power (.expo _)

theorem isWide_metric (h : w.Pos) : IsWide polarisation.ω (metric (σ := σ) w) := by
  have p : 0 < w.least := lt_min (h 0) (h 1)
  have q : (0 : ℝ) < peakDeg m := by unfold peakDeg; positivity
  refine ((polarisation.isWide (div_pos p q)).mul_right (isNef_metric (w - fun _ => w.least))).congr polarisation.ample (isMetric_metric w).1 fun g _ => ?_
  filter_upwards [weight_polarisation (w.least / peakDeg m), metric_add (v := fun _ => w.least) (w := w - fun _ => w.least) (fun _ => p.le)
    (sub_nonneg.2 (Fin.forall_fin_two.2 ⟨min_le_left .., min_le_right ..⟩))] with i a b z _
  simp only [a, mul_div_cancel₀ _ q.ne', ← b, add_sub_cancel]

theorem keeps_metric (w) : (canonical (σ := σ) w).Keeps (metric w) := fun γ => .of_forall fun i _ z => by
  simp only [canonical_toFun, metric, nnnorm_prod, nnnorm_pow, ← Finset.prod_mul_distrib, ← mul_pow, canon_inv_smul]

macro_rules | `(tactic| ordinary) => `(tactic| first
  | ordinary_by isMetric_canon, isNef_canon, isMetric_metric, isNef_metric, keeps_metric
  | (with_reducible exact isWide_metric (by apply_assumption)))

def Point.setoid : Setoid (Gd × Hs₂) where
  r p q := ∃ δ : D'ˣ, p.1 = q.1 * toTranslationGroup δ ∧ unitMat δ • p.2 = q.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨δ, a, b⟩ => ⟨δ⁻¹, by simp [a, ← b]⟩, fun ⟨δ, a, b⟩ ⟨ε, c, d⟩ => ⟨ε * δ, by simp [a, b, c, d, mul_smul, mul_assoc]⟩⟩

def Point : Type := Quotient Point.setoid

instance : MulAction Gd Point where
  smul u := Quotient.map (fun p => (u * p.1, p.2)) fun _ _ ⟨δ, a, b⟩ => ⟨δ, by simp [a, mul_assoc], b⟩
  one_smul := Quotient.ind fun p => congrArg (Quotient.mk _) (by simp)
  mul_smul u v := Quotient.ind fun p => congrArg (Quotient.mk _) (by simp [mul_assoc])

def point (z : Hs₂) : Point := Quotient.mk _ (1, z)

theorem exists_smul_point (x : Point) : ∃ (u : Gd) (z : Hs₂), u • point z = x :=
  Quotient.inductionOn x fun p => ⟨p.1, p.2, congrArg (Quotient.mk _) (by simp)⟩

theorem smul_point_eq_iff {u v : Gd} {y z : Hs₂} : u • point y = v • point z ↔ ∃ δ : D'ˣ, u = v * toTranslationGroup δ ∧ unitMat δ • y = z :=
  Quotient.eq.trans (exists_congr fun _ => by simp)

theorem point_smul (δ : D'ˣ) (z : Hs₂) : point (unitMat δ • z) = toTranslationGroup δ • point z := by
  rw [← one_smul Gd (point _), eq_comm, smul_point_eq_iff]; exact ⟨δ, by simp⟩

def place (g : LeafGroup) (z : Hs₂) : Point := (LeafGroup.toTranslationGroup g)⁻¹ • point z

theorem place_smul (γ : Γ) (g z) : place (γ • g) (γ • z) = place g z := (smul_point_eq_iff.2 ⟨γ, by simp [smul_G], rfl⟩).symm

theorem exists_place (x : Point) : ∃ g z, place g z = x := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  obtain ⟨δ, g, e⟩ := exists_mul_groupInclusion_eq u⁻¹
  exact ⟨g, unitMat δ⁻¹ • z, by rw [place, point_smul, smul_smul, map_inv, ← mul_inv_rev, e, inv_inv]⟩

def shift (g g' : LeafGroup) (δ : D'ˣ) : Gd := (LeafGroup.toTranslationGroup g')⁻¹ * toTranslationGroup δ * LeafGroup.toTranslationGroup g

@[fun_prop] theorem continuous_shift {X : Type*} [TopologicalSpace X] {f k : X → LeafGroup} (a : Continuous f) (b : Continuous k) (δ) :
    Continuous fun x => shift (f x) (k x) δ := by unfold shift; fun_prop

theorem smul_place_eq_iff {u : Gd} {g g' z z'} : u • place g z = place g' z' ↔ ∃ δ : D'ˣ, u = shift g g' δ ∧ unitMat δ • z = z' := by
  simp only [place, smul_smul, smul_point_eq_iff, shift, mul_inv_eq_iff_eq_mul]

def onLeaf (u : Gd) (g : LeafGroup) : Gd := (LeafGroup.toTranslationGroup g)⁻¹ * u

def Sparse (B : ℝ≥0) (S : Set Gd) : Prop :=
  ∀ a b : Gd, {δ | a * toTranslationGroup δ * b ∈ S}.Pairwise fun δ ε => ∀ z : Hs₂, ∃ j, B ≤ spread (unitMat δ j • z j) (unitMat ε j • z j)

end Lam
end SteinbergForms
