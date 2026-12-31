import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.EulerProducts
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Gaussians
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid coe_psi_add)
open scoped Classical SchwartzMap

variable [Rank] (S : Finset (Place F))

def lattice (N : ℕ) : AddSubgroup AdelicMatrices where
  carrier := {x | x ∈ order S ∧ ∀ v ∈ S, ∀ i j, ‖ev v (x i j)‖ ≤ ‖(N : v.adicCompletion F)‖}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun v h i j => by
    rw [Matrix.add_apply, map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a.2 v h i j) (b.2 v h i j))⟩

def base (N : ℕ) (γ : Inf → ℂ) (x : AdelicMatrices) : ℂ := if x ∈ lattice S N then γ (infinite x) else 0

def test (N : ℕ) (a : F) (γ : Inf → ℂ) (x : AdelicMatrices) : ℂ := base S N γ (x - 1) * psi (-((x - 1).trace * withArch 0 (algebraMap F _ a)))

variable {S} {N : ℕ} {a : F} {γ : Inf → ℂ} {Φ : AdelicMatrices → ℂ} {x y ξ : AdelicMatrices}

theorem mem_of_test (h : test S N a γ x ≠ 0) : x - 1 ∈ lattice S N := (ite_ne_right_iff.1 (left_ne_zero_of_mul h)).1

theorem Divides.mem (h : Divides N x) : x ∈ lattice S N :=
  ⟨mem_order.2 fun v _ => mem_whole.2 fun i j => integral_of_multiple (h i j) v, fun v _ => (h · · v)⟩

theorem lattice_congr (h : ∀ v i j, ev v (x i j) = ev v (y i j)) : x ∈ lattice S N ↔ y ∈ lattice S N :=
  and_congr (by simp only [mem_order, mem_whole, mat_apply, h]) (by simp only [h])

theorem base_add (h : y ∈ lattice S N) (z : infinite y = 0) (x) : base S N γ (x + y) = base S N γ x := by
  simp only [base, add_mem_cancel_right h, map_add, z, add_zero]

theorem isBruhat_base (z : N ≠ 0) (s : ∃ g : 𝓢(Inf, ℂ), ∀ u, γ u = g u) : IsBruhat (base S N γ) := by
  obtain ⟨g, e⟩ := s
  refine Automorphic.Tate.Bruhat.of_slices z (fun y h i => mul_mem (natCast_mem ..) fun v => ?_)
    (fun y u h => ?_) fun y => ⟨if coords.symm y ∈ lattice S N then g else 0, fun u => ?_⟩
  · have h := (ite_ne_right_iff.1 h).1
    by_cases s : v ∈ S
    exacts [(h.2 v s i.1 i.2).trans (norm_nat_le ..), mem_whole.1 (mem_order.1 h.1 v s) i.1 i.2]
  · rw [map_add, base_add (y := coords.symm u) (Divides.mem fun i j => (h (i, j)).2) (funext fun i => norm_le_zero_iff.1 (h i).1)]
  · have : coords.symm (fun i => withArch (u i) (y i)) ∈ lattice S N ↔ coords.symm y ∈ lattice S N := lattice_congr (by simp)
    simp only [base, this, e]; split
    exacts [congrArg g (funext fun i => by simp [infinite_apply]), rfl]

theorem transform_test : transform (test S N a γ) ξ = transform (base S N γ) (ξ - withArch 0 (algebraMap F (Adele F) a) • 1) * psi ξ.trace := by
  rw [transform, transform, ← integral_add_right_eq_self _ 1, ← integral_mul_const]
  congr 1; ext x
  simp only [test, add_sub_cancel_right, mul_assoc, ← coe_psi_add, add_one_mul, mul_sub, mul_smul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  congr 3; ring

theorem IsRapid.shift (r : IsRapid Φ) (y) {u : AdelicMatrices → Adele F} (c : Continuous u) : IsRapid fun x => Φ (x - y) * psi (u x) :=
  have := r.continuous
  (Rapid.translate r (-coords y)).of_le (by fun_prop) zero_le_one fun _ => by simp [sub_eq_add_neg]

theorem isBruhat_test (z : N ≠ 0) (s : ∃ g : 𝓢(Inf, ℂ), ∀ u, γ u = g u) : IsBruhat (test S N a γ) := by
  have b := isBruhat_iff.1 (isBruhat_base (S := S) z s)
  rw [isBruhat_iff, funext (f := transform (test S N a γ)) fun _ => transform_test]
  exact ⟨b.1.shift 1 (u := fun x => -((x - 1).trace * withArch 0 (algebraMap F _ a))) ((continuous_sub_right 1).matrix_trace.mul_const _).neg,
    b.2.shift _ continuous_id.matrix_trace⟩

theorem isUsual_test (l : ∀ v ∉ S, ‖algebraMap F (v.adicCompletion F) a‖ ≤ 1) : IsUsual S (test S N a γ) where
  support h := by simpa using add_mem (mem_of_test h).1 (one_mem _)
  period {v b} x h o := by
    have : emb v b ∈ lattice S N := ⟨mem_order.2 fun w _ => by
      obtain rfl | ne := eq_or_ne w v
      · rwa [mat_emb]
      · rw [mat_emb_ne ne]; exact zero_mem _, fun w s i => by simp [emb_apply, ev_adeleAt_ne (ne_of_mem_of_not_mem s h)]⟩
    rw [test, test, add_sub_right_comm, base_add this (infinite_emb _), Matrix.trace_add, add_mul, trace_emb, adeleAt_mul, AddChar.map_neg_eq_inv,
      AddChar.map_add_eq_mul, show psi (adeleAt v _) = 1 from Automorphic.Tate.psi_adeleAt ?_, mul_one, AddChar.map_neg_eq_inv]
    grw [norm_mul, norm_trace_le o, ev_withArch, ev_algebraMap, l v h, one_mul]

theorem psi_period (p : ∀ x, Φ (x + y) = Φ x) (z : transform Φ ξ ≠ 0) : psi (y * ξ).trace = 1 := by
  refine Circle.ext ((mul_eq_left₀ z).1 ?_)
  conv_rhs => rw [transform, ← integral_add_right_eq_self _ y]
  simp only [transform, p, add_mul, Matrix.trace_add, coe_psi_add, ← mul_assoc, integral_mul_const]

protected theorem IsUsual.transform (u : IsUsual S Φ) (d : ∀ v ∉ S, ‖ev v (Automorphic.Tate.different F).1‖ = 1) : IsUsual S (transform Φ) where
  support {ξ} z := mem_order.2 fun v h => mem_whole.2 fun i j => by
    rw [← one_mul ‖_‖]; nth_rw 1 [← d v h]
    rw [← norm_mul, ← Automorphic.Tate.psi_local_iff]
    intro r l
    have := psi_period (fun x => u.period (a := .single j i r) x h (mem_whole.2 fun a b => by
      rw [Matrix.single_apply]; split <;> simp only [l, norm_zero, zero_le_one])) z
    rwa [emb_mul, trace_emb, Matrix.trace_single_mul] at this
  period {v b} ξ h o := integral_congr_ae <| .of_forall fun x => mul_eq_mul_left_iff.2 <| or_iff_not_imp_right.2 fun z => by
    rw [mul_add, Matrix.trace_add, mul_emb, trace_emb, AddChar.map_add_eq_mul,
      show psi (adeleAt v _) = 1 from Automorphic.Tate.psi_adeleAt (norm_trace_le (mul_mem (mem_order.1 (u.support z) v h) o)), mul_one]

theorem IsForm.unramified {α φ v} (h : IsForm S α φ) (o : v ∉ S) : RamanujanBound.Statement.IsUnramified v φ := fun k c g => by
  simpa only [one_mul, map_one, mul_one] using (h.satake v o g).right 1 k c

theorem IsForm.exists_ne {α φ} (h : IsForm S α φ) {x} (z : φ x ≠ 0) (s) : ∃ δ > 0, ∀ (N : ℕ) a (γ : Inf → ℝ) φ' c, (∀ v ∈ S, ‖(N : v.adicCompletion F)‖ ≤ δ) →
    (∀ u, 0 ≤ γ u) → γ 0 = 1 → c ≠ 0 → Converges (test S N a (γ ·)) φ' → IntegrableOn (term (test S N a (γ ·)) φ' s) (core S) →
      (∀ g ∈ core S, g.1 - 1 ∈ lattice S N → φ' g = psi ((g.1 - 1).trace * withArch 0 (algebraMap F _ a)) * (c * φ (x * g))) →
        ∃ t > 0, ∫ g in core S, term (test S N a fun u => (gauss t u * γ u : ℝ)) φ' s g ≠ 0 := by
  let w (g) := φ (x * g) * (size g : ℂ) ^ (s + m / 2) / φ x
  have one : w 1 = 1 := by simp [w, z]
  have : Continuous w := .div_const ((h.continuous.comp (continuous_const_mul x)).mul <|
    (Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun g => .inl (size_pos g)) _
  obtain ⟨δ, p, k⟩ := exists_narrow (S := S) this (fun v o k c g => by simp only [w, ← mul_assoc, h.unramified o k c, map_mul size, size_matrixAt c, mul_one])
    ((Complex.continuous_re.tendsto _).eventually_const_le (u := 0) (by simp [one]))
  refine ⟨δ, p, fun N a γ φ' c l q o ne C i e => ?_⟩
  have e (g) (l : g ∈ core S) : term (test S N a (γ ·)) φ' s g / (c * φ x) = base S N (γ ·) (g - 1) * w g := by
    simp only [term, test, base]; split_ifs with b
    · rw [e g l b, AddChar.map_neg_eq_inv, Circle.coe_inv]; simp only [w]; field_simp [Circle.coe_ne_zero]
    · simp
  obtain ⟨B, r, b⟩ := (toEuclidean (E := Inf)).symm.toContinuousLinearMap.bound
  refine (exists_integral_ne (isOpen_core S) ((C.continuous_term s).div_const (c * φ x)) (Q := fun g => ‖toEuclidean (infinite (g.1 - 1))‖ ^ 2) (by fun_prop)
    (i.div_const _) (fun _ => sq_nonneg _) (one_mem (core S)) (by simp) (by rw [e 1 (one_mem _)]; simp [base, one, o]) (δ := (δ / B) ^ 2) (by positivity)
      fun g c d => ?_).imp fun t => And.imp_right <| mt fun z => ?_
  · rw [e g c, base]; split_ifs with j
    swap; · simp
    refine (mul_nonneg (q _) (k g c ?_ fun v s _ _ => (j.2 v s ..).trans (l v s))).trans (Complex.re_ofReal_mul ..).ge
    simpa using (b _).trans ((le_div_iff₀' r).1 (le_of_sq_le_sq d.le (by positivity)))
  · simp only [← mul_div_assoc, integral_div]
    refine div_eq_zero_iff.2 (.inl (.trans (congrArg _ (funext fun g => ?_)) z))
    simp only [term, test, base, gauss, Complex.ofReal_mul]; split <;> ring

end SteinbergForms.Actual.Linear
