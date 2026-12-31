import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Karamata
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.PeterWeyl
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.Poles

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset MeasureTheory Matrix Automorphic
open scoped ComplexOrder
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {d : ℕ}

variable (G) in
def allReps : G →* ∀ ρ : Σ d, G →ₜ* unitaryGroup (Fin d) ℂ, unitaryGroup (Fin ρ.1) ℂ := .mk' (fun g ρ => ρ.2 g) fun _ _ => funext fun _ => map_mul ..

variable (G) in
def Bohr : Type := (allReps G).range.topologicalClosure deriving Group, TopologicalSpace, IsTopologicalGroup, T2Space

instance : CompactSpace (Bohr G) :=
  have (n : ℕ) : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j
  have := @Pi.compactSpace (Σ n, G →ₜ* unitaryGroup (Fin n) ℂ) _ _ fun ρ => this ρ.1
  isCompact_iff_compactSpace.1 (allReps G).range.isClosed_topologicalClosure.isCompact
instance : MeasurableSpace (Bohr G) := borel _
instance : BorelSpace (Bohr G) := ⟨rfl⟩

variable (G) in
abbrev haar : Measure (Bohr G) := .haarMeasure ⊤
instance : IsProbabilityMeasure (haar G) := ⟨Measure.haarMeasure_self⟩

def bohr : G →ₜ* Bohr G := ⟨(allReps G).codRestrict (allReps G).range.topologicalClosure fun g => subset_closure ⟨g, rfl⟩,
  Continuous.subtype_mk (continuous_pi fun ρ => ρ.2.continuous) _⟩

theorem dense_bohr : DenseRange (bohr (G := G)) := fun x => closure_subtype.2 (by erw [← Set.range_comp]; exact x.2)

theorem exists_extend (ρ : G →ₜ* unitaryGroup (Fin d) ℂ) : ∃ σ : Bohr G →ₜ* unitaryGroup (Fin d) ℂ, ∀ g, σ (bohr g) = ρ g :=
  ⟨⟨.mk' (fun x => x.1 ⟨d, ρ⟩) fun _ _ => rfl, continuous_pi_iff.1 continuous_subtype_val (⟨d, ρ⟩ : Σ d, G →ₜ* unitaryGroup (Fin d) ℂ)⟩, fun _ => rfl⟩

theorem char_extend {f : G → ℂ} (h : IsChar d f) : ∃ e, IsChar d e ∧ ∀ g, e (bohr g) = f g := by
  obtain ⟨ρ, c, u, t⟩ := h
  obtain ⟨σ, e⟩ := exists_extend ⟨ρ.codRestrict _ u, c.subtype_mk _⟩
  exact ⟨fun g => (σ g).1.trace, ⟨(Submonoid.subtype _).comp σ.1, σ.2.subtype_val, fun g => (σ g).2, fun _ => rfl⟩, fun g => by simp only [e]; exact t g⟩

variable [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G)

open GaussianFoundations.Zeros.LFun Complex in
theorem hasMean_zero {f : G → ℂ} (h : IsChar d f) (n : 0 ∉ W.poles f) : HasMean (f <| W.Fr ·) 0 := by
  obtain ⟨Λ, c⟩ : ∃ Λ, Completed (W.terms f) _ _ Λ := W.completed h
  have a : AnalyticAt ℂ (fun s => Λ s / exp (arch k0 (W.terms f) s + W.scale f * s)) (1 + (0 : ℝ) * I) :=
    DifferentiableOn.analyticAt (fun s p => ((c.entire s).div ((hasDerivAt_archimedean_k0 c.measurable (W.norm_terms_le h.norm_le) p).add
      (hasDerivAt_const_mul _)).differentiableAt.cexp (exp_ne_zero _)).differentiableWithinAt) ((GaussianFoundations.HeckeCharacters₂.isOpen_re 0).mem_nhds (by simp))
  have b := (Local.poles_mem (W.poles f)).1.analyticAt (1 + (0 : ℝ) * I)
  have z := b.analyticOrderAt_eq_zero.2 (Multiset.prod_ne_zero fun m => by
    obtain ⟨t, m, e⟩ := Multiset.mem_map.1 m
    rw [mul_eq_zero] at e; simp [Complex.ext_iff] at e; exact n (e ▸ m))
  have := (Covers.euler_char W h).residue b (z ▸ by simp) a fun s l => by simp [c.eq s l, GaussianFoundations.Motives.Conductors.logLocalFactorProduct, mul_div_assoc, ← exp_sub]
  rw [analyticOrderNatAt, analyticOrderNatAt, z, a.analyticOrderAt_eq_zero.2 (div_ne_zero (fun z => by simpa using c.riemann _ z) (exp_ne_zero _)), sub_self] at this
  exact hasMean_of_residue (fun _ => h.norm_le _) this

theorem exists_mean_le {f : Bohr G → ℂ} (h : IsChar d f) : ∃ m, HasMean (fun v => f (bohr (W.Fr v))) m ∧ 0 ≤ m ∧ m ≤ ∫ g, f g ∂haar G := by
  induction d generalizing f with
  | zero => exact ⟨0, (hasMean_const 0).of_eq (fun _ => .symm (by simpa using h.norm_le _)) rfl, le_rfl, (integral_char _ h).1⟩
  | succ d ih =>
    have k : IsChar _ fun g => f (bohr g) := h.comp bohr.1 bohr.2
    by_cases n : 0 ∈ W.poles fun g => f (bohr g); swap
    · have := hasMean_zero W k n; exact ⟨0, this, le_rfl, (integral_char _ h).1⟩
    obtain ⟨e, c, x⟩ := char_extend (W.pole k n)
    obtain rfl : f = (e · + 1) := dense_bohr.equalizer h.continuous (c.continuous.add_const 1) (by ext; simp [x])
    obtain ⟨m, a, p, l⟩ := ih c
    exact ⟨_, a.add (hasMean_const 1), by positivity, by simpa [integral_add (integrable _ c.continuous)]⟩

theorem hasMean_char {f : Bohr G → ℂ} (h : IsChar d f) : HasMean (fun v => f (bohr (W.Fr v))) (∫ g, f g ∂haar G) := by
  obtain ⟨m, a, -, l⟩ := exists_mean_le W h
  obtain ⟨-, s, e, p, c, k⟩ := integral_char (haar G) h
  choose n b q _ using fun r => exists_mean_le W (c r).choose_spec
  have := ((a.sub (hasMean_const _)).of_eq (fun _ => k _) rfl).unique (.sum s fun r _ => (b r).const_mul r)
  exact l.antisymm (sub_nonneg.1 (this ▸ sum_nonneg fun r i => mul_nonneg (mod_cast p r i) (q r))) ▸ a

theorem hasMean_class {f : Bohr G → ℝ} (c : Continuous f) (k : ∀ x g, f (x⁻¹ * g * x) = f g) : HasMean (fun v => f (bohr (W.Fr v))) (∫ g, f g ∂haar G) := by
  refine HasMean.re (g := fun v => f (bohr (W.Fr v))) (m := (∫ g, f g ∂haar G : ℝ)) (hasMean_of_approx fun ε pos => ?_)
  obtain ⟨p, m, l⟩ := exists_near (haar G) (f := (f ·)) (by fun_prop) (by simp [k]) pos
  have : Continuous p ∧ HasMean (fun v => p (bohr (W.Fr v))) (∫ g, p g ∂haar G) := by
    clear l
    induction m using Submodule.span_induction with
    | mem p h => exact h.elim fun _ h => ⟨h.continuous, hasMean_char W h⟩
    | zero => exact ⟨continuous_zero, by simpa using hasMean_const _⟩
    | add p q _ _ a b => exact ⟨a.1.add b.1, (a.2.add b.2).of_eq (fun _ => rfl) (integral_add (integrable _ a.1) (integrable _ b.1)).symm⟩
    | smul c p _ a => exact ⟨a.1.const_smul c, (a.2.const_mul c).of_eq (fun _ => rfl) (integral_const_mul ..).symm⟩
  refine ⟨_, _, _, _, this.2, hasMean_const ε, ?_, le_rfl, .of_forall fun _ => l _⟩
  grw [norm_sub_rev, ← integral_complex_ofReal, ← integral_sub (integrable _ (by fun_prop)) (integrable _ this.1), norm_integral_le_of_norm_le_const (.of_forall l)]
  simp

theorem exists_mean_pos {T : G → ℂ} {g} (m : T ∈ Submodule.span ℂ {f | ∃ d, IsChar d f}) (p : ∀ g, 0 ≤ (T g).re) (n : (T g).re ≠ 0) :
    ∃ m > 0, HasMean (fun v => (T (W.Fr v)).re) m := by
  obtain ⟨f, c, k, rfl⟩ : ∃ f : Bohr G → ℂ, Continuous f ∧ (∀ x g, f (x⁻¹ * g * x) = f g) ∧ f ∘ bohr = T := by
    refine Submodule.span_induction (fun _ ⟨d, h⟩ => ?_) ⟨0, continuous_zero, by simp, rfl⟩ ?_ ?_ m
    · exact (char_extend h).imp fun f ⟨h, e⟩ => ⟨h.continuous, fun x g => by simpa using h.map_conj g x⁻¹, funext e⟩
    · rintro _ _ - - ⟨f, c, k, rfl⟩ ⟨f', c', k', rfl⟩; exact ⟨f + f', c.add c', by simp [k, k'], rfl⟩
    · rintro a _ - ⟨f, c, k, rfl⟩; exact ⟨a • f, c.const_smul a, by simp [k], rfl⟩
  have c : Continuous fun g => (f g).re := by fun_prop
  exact ⟨_, c.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) (isClosed_property dense_bohr (isClosed_le continuous_const c) p) n,
    hasMean_class W c (by simp [k])⟩

end SteinbergRankThree.Analysis.Image
