import Gln.Reciprocity.FontaineMazur.Local.Defs
import Gln.Reciprocity.FontaineMazur.Local.Level
import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Defs

noncomputable section

open MeasureTheory Set
open scoped Matrix NNReal

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} {K' : Type} [Group K']

@[simps] def project (π : K →* K') : Pt K →* Pt K' where
  toFun x := ⟨x.u, π x.sheet⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

variable (G) in
structure Sites.IsCover (T : Sites K Λ) [SheetGroup K'] {law : FrobeniusLaw K'} (π : K →* K')
    (V : Cover.Places T.primes law) (Q : Form K') : Prop where
  continuous : Continuous π
  surjective : Function.Surjective π
  chart_eq : ∀ {p}, law.Good p → ∀ {f}, Integrable f (law.weighted p) →
    V.chart p f = T.chart ({v | T.prime v = p}.indicator fun v => f (π (T.sheet v)))
  map_eq : ∀ {p}, law.Good p → (volume.restrict {v | T.prime v = p}).map (π ∘ T.sheet) = law.weighted p
  hasCurve : G.HasCurve V Q
  isKernel : Kernel.IsKernel G V Q fun f => T.chart fun v => ∫ φ, f (project π φ) ∂T.kernel v
  total_le : ∀ {f}, IsTestDivisor f → 1 ∉ tsupport f → ∫ v, ∫ φ, f (project π φ) ∂T.kernel v ≤ Q f 1

variable (K Ω G) in
structure Tower extends Sites K Λ where
  gal : K →* Gal(Ω/ℚ)
  continuous_gal : Continuous gal
  surjective_gal : Function.Surjective gal
  isFrobenius : ∀ v, (prime v).Prime → Primes.IsFrobenius (prime v) (gal (sheet v))
  rank : ℕ
  rep : K →* Matrix (Fin rank) (Fin rank) ℝ
  rep_inv : ∀ k, rep k⁻¹ = (rep k)ᵀ
  continuous_rep : Continuous rep
  faithful : ∀ {k}, gal k = 1 → rep k = 1 → k = 1
  bad : Finset ℕ
  galoisCover : ∀ N : Level Ω, ∃ (V : Cover.Places primes (galoisLaw N.Fixed)) (Q : Form Gal(N.Fixed/ℚ)),
    toSites.IsCover G (N.res.comp gal) V Q
  jointCover : ∀ N : Level Ω, ∃ (K' : Type) (_ : Group K') (_ : SheetGroup K') (law : FrobeniusLaw K')
    (π : K →* K') (V : Cover.Places primes law) (Q : Form K'), toSites.IsCover G π V Q ∧
      law.bad ⊆ bad ∪ Primes.ramified N.Fixed ∧ ∀ k, π k = 1 ↔ gal k ∈ N ∧ rep k = 1
  one_le_kernel : ∀ {p j : ℕ}, p.Prime → 0 < j → ∀ᵐ v, prime v = p → 1 ≤ kernel v {φ | φ.u = j * Real.log p}
  solid : ∀ {f δ}, Integrable f → 0 ≤ δ → δ ≤ chart f → ∃ g, Integrable g ∧ chart g = δ
  places : Places Λ
  emb : Ω →+* AlgebraicClosure ℚ
  places_primes : places.primes = primes
  depth_eq : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] {p : ℕ}, p.Prime →
    p ∉ Primes.ramified F → ∀ g, toSites.depth {v | prime v = p ∧ AlgEquiv.restrictNormalHom F (gal (sheet v)) = g} =
      (places.field (emb.comp (algebraMap F Ω))).galois p g

namespace Tower

variable (T : Tower K Ω G) (a b c : K)

def lieDist : ℝ := dist (SheetGroup.vector T.rep a) (SheetGroup.vector T.rep b)

theorem lieDist_nonneg : 0 ≤ T.lieDist a b := dist_nonneg

@[simp] theorem lieDist_self : T.lieDist a a = 0 := dist_self _

theorem lieDist_comm : T.lieDist a b = T.lieDist b a := dist_comm ..

theorem lieDist_triangle : T.lieDist a c ≤ T.lieDist a b + T.lieDist b c := dist_triangle ..

theorem lieDist_eq : T.lieDist a b = √(T.rank - 2 * (T.rep (b * a⁻¹)).trace + T.rank) :=
  SheetGroup.dist_vector _ T.rep_inv ..

@[simp] theorem lieDist_mul_left : T.lieDist (c * a) (c * b) = T.lieDist a b := by
  rw [lieDist_eq, lieDist_eq, mul_assoc, map_mul, Matrix.trace_mul_comm, ← map_mul]
  simp [mul_assoc]

@[simp] theorem lieDist_mul_right : T.lieDist (a * c) (b * c) = T.lieDist a b := by
  simp only [lieDist_eq, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem lieDist_eq_zero : T.lieDist a b = 0 ↔ T.rep a = T.rep b := by
  simp [lieDist, SheetGroup.vector, funext_iff, ← Matrix.ext_iff]

theorem continuous_vector : Continuous (SheetGroup.vector T.rep) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : _ × _ => T.continuous_rep.matrix_elem i.1 i.2)

@[fun_prop] theorem continuous_lieDist {X : Type*} [TopologicalSpace X] {f g : X → K} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => T.lieDist (f x) (g x) :=
  (T.continuous_vector.comp hf).dist (T.continuous_vector.comp hg)

open Classical in
@[simps] def gauge (N : Level Ω) (M : ℝ≥0) : Gauge K where
  len x := (1 + M) * |x.u| + M * T.lieDist x.sheet 1 + if T.gal x.sheet ∈ N then 0 else 1
  continuous := by
    refine .add (by fun_prop) ?_
    simpa only [Function.comp_def, N.res_eq_one] using
      (continuous_of_discreteTopology (f := fun g : Gal(N.Fixed/ℚ) => if g = 1 then (0 : ℝ) else 1)).comp
        (N.continuous_res.comp (T.continuous_gal.comp TowerGroup.continuous_sheet))
  len_one := by simp
  len_inv x := by
    have := T.lieDist_mul_left x.sheet⁻¹ 1 x.sheet
    simp only [mul_inv_cancel, mul_one, T.lieDist_comm 1] at this
    simp [this]
  len_mul x y := by
    have h := T.lieDist_triangle (x.sheet * y.sheet) (1 * y.sheet) 1
    rw [lieDist_mul_right, one_mul] at h
    have k : (if T.gal (x * y).sheet ∈ N then (0 : ℝ) else 1) ≤
        (if T.gal x.sheet ∈ N then 0 else 1) + if T.gal y.sheet ∈ N then 0 else 1 := by
      have : T.gal x.sheet ∈ N → T.gal y.sheet ∈ N → T.gal (x * y).sheet ∈ N := by simpa using mul_mem
      grind
    have u : |(x * y).u| ≤ |x.u| + |y.u| := abs_add_le ..
    change T.lieDist (x * y).sheet 1 ≤ _ at h
    grw [k, u, h]
    linarith
  len_comm x y := by
    have h : T.lieDist (x.sheet * y.sheet) 1 = T.lieDist (y.sheet * x.sheet) 1 := by
      rw [← T.lieDist_mul_left _ _ y.sheet, ← T.lieDist_mul_right (y.sheet * x.sheet) 1 y.sheet, mul_one, one_mul, mul_assoc]
    have k : T.gal x.sheet * T.gal y.sheet ∈ N ↔ T.gal y.sheet * T.gal x.sheet ∈ N := N.isNormal'.mem_comm_iff
    simp [h, k, add_comm x.u]
  abs_u_le x := by
    have := T.lieDist_nonneg x.sheet 1
    rw [add_mul, one_mul, add_assoc, add_assoc]
    exact le_add_of_nonneg_right (by positivity)

structure Realises {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) (H : Subgroup Gal(Ω/ℚ)) (w : ℕ)
    (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) {r : ℕ} (U : K → Matrix (Fin r) (Fin r) ℂ) : Prop where
  map_mul : ∀ {a b}, T.gal a ∈ H → T.gal b ∈ H → U (a * b) = U a * U b
  unitary : ∀ {a}, T.gal a ∈ H → U a ∈ Matrix.unitaryGroup (Fin r) ℂ
  zero : ∀ {a}, T.gal a ∉ H → U a = 0
  rank_eq : τ 1 = r
  lipschitz : ∃ C, ∀ a b i j, ‖U a i j - U b i j‖ ≤ C * T.lieDist a b
  trace_eq : ∀ v, (T.prime v).Prime → T.prime v ∉ T.bad → ∀ (κ : K) (i : ℕ),
    (U (κ⁻¹ * T.sheet v ^ i * κ)).trace = σ (τ (T.gal (κ⁻¹ * T.sheet v ^ i * κ))) / (√(T.prime v) : ℝ) ^ (i * w)

end Tower

end FontaineMazurTheory.Local
