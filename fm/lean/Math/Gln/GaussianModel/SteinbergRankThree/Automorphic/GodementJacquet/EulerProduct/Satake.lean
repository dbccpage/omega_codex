import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.Tamagawa

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Euler

open NumberField GaussianFoundations.Ideles Matrix Finset MulAction
open MeasureTheory hiding integral

variable [Datum] {v : Place E} {G : Type} [Group G]

local notation "K" => v.adicCompletion E

def spherical (q : ℂ) (α : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![1, q * (α 0 + α 1 + α 2) / (1 + q + q ^ 2), q * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / (1 + q + q ^ 2), α 0 * α 1 * α 2]

structure Satake (ι : GL (Fin 3) K →* G) (w : G → ℂ) (α : Fin 3 → ℂ) : Prop where
  unramified (g) : ∀ k ∈ compact K, w (g * ι k) = w g
  mean (i) : ∃ (X : Type) (T : Finset X) (k : X → compact K), (#T : ℂ) ≠ 0 ∧
    ∀ g, ∑ x ∈ T, w (g * ι (k x * step v i)) = #T * (spherical (pnorm v) α i * w g)

theorem satake (f : Statement.Eigenform E D) (h) : Satake (gl (f.ι v h)) f.φ (f.α v) := by
  have u (g : AdelicAlgebraˣ) (k) (c : k ∈ compact K) : f.φ (g * gl (f.ι v h) k : AdelicAlgebraˣ) = f.φ g := f.unramified v h g k (maximal_eq v ▸ c)
  have e (g : AdelicAlgebraˣ) (i) := f.eigen v h g (pi v) (step v i) <| by
    rw [pi, valued_algebraMap, v.valuation_of_algebraMap, intValuation_uniformiser]
  rw [maximal_eq] at e
  refine ⟨u, fun i => ?_⟩
  obtain rfl | z := eq_or_ne i 0
  · exact ⟨Unit, univ, 1, by simp, fun g => by simpa [spherical] using u g 1 (one_mem _)⟩
  obtain ⟨n, p, c, e⟩ : ∃ n ≠ 0, (orbit (compact K) (step v i : _ ⧸ compact K)).ncard = n ∧ ∀ g : AdelicAlgebraˣ,
      Statement.hecke (compact K) (step v i) (fun m => f.φ (g * gl (f.ι v h) m : AdelicAlgebraˣ)) = n * (spherical (pnorm v) (f.α v) i * f.φ g) := by
    have n : (1 + pnorm v + pnorm v ^ 2 : ℂ) ≠ 0 := by norm_cast; simp
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · refine ⟨_, by simp, card_orbit (by simp), fun g => ((e g 1).1 (congrArg diagonal (by simp [funext_iff, Fin.forall_fin_succ]))).trans ?_⟩
      simp [spherical]; field_simp
    · refine ⟨_, by simp, card_orbit (by simp), fun g => ((e g 2).2.1 (congrArg diagonal (by simp [funext_iff, Fin.forall_fin_succ]))).trans ?_⟩
      simp [spherical]; field_simp
    · refine ⟨1, by simp, Set.ncard_eq_one.2 ⟨step v 3, Set.range_eq_singleton fun k => ?_⟩,
        fun g => ((e g 3).2.2 (congrArg diagonal (by simp [funext_iff, Fin.forall_fin_succ]))).trans (by simp [spherical])⟩
      exact (congrArg QuotientGroup.mk (commute_step k.1).symm.eq).trans (QuotientGroup.mk_mul_of_mem _ k.2)
  obtain ⟨T, t⟩ := (Set.finite_of_ncard_ne_zero (c ▸ p)).exists_finset_coe
  have (x) (m : x ∈ T) : ∃ k : compact K, k • (step v i : _ ⧸ compact K) = x := t.le m
  choose! k m using this
  rw [← t, Set.ncard_coe_finset] at c
  refine ⟨_, T, k, by simpa [c], fun g => ?_⟩
  rw [c, ← e, Statement.hecke, ← t, finsum_mem_coe_finset]
  refine sum_congr rfl fun x a => ?_
  obtain ⟨l, o⟩ := QuotientGroup.mk_out_eq_mul (compact K) (k x * step v i)
  rw [← congrArg Quotient.out (m x a)]
  erw [o]
  rw [map_mul _ _ l.1, ← mul_assoc, u _ _ l.2]

def flip : GL (Fin 3) K →* GL (Fin 3) K := MonoidHom.toHomUnits
  { toFun g := g⁻¹.1ᵀ.submatrix Fin.revPerm Fin.revPerm
    map_one' := by simp
    map_mul' a b := by rw [submatrix_mul_equiv, ← transpose_mul]; rfl }

theorem flip_apply (g : GL (Fin 3) K) (i j) : (flip g).1 i j = g⁻¹.1 j.rev i.rev := rfl
@[simp] theorem flip_flip (g : GL (Fin 3) K) : flip (flip g) = g := Units.ext (by ext1; rw [flip_apply, ← map_inv, flip_apply]; simp)

theorem flip_mem_whole {g} : (flip g).1 ∈ whole K ↔ g⁻¹.1 ∈ whole K :=
  ⟨fun h i j => by simpa only [flip_apply, Fin.rev_rev] using h j.rev i.rev, fun h _ _ => h _ _⟩

theorem flip_mem_compact {g} : flip g ∈ compact K ↔ g ∈ compact K := (and_congr flip_mem_whole (flip_mem_whole (g := g⁻¹))).trans and_comm

theorem det_flip (g : GL (Fin 3) K) : (flip g).1.det = g.1.det⁻¹ := (det_submatrix_equiv_self Fin.revPerm g⁻¹.1ᵀ).trans (by simp)

theorem flip_step (i) : flip (step v i) * step v 3 = step v i.rev := Units.ext <| by
  ext1 a b
  rw [Units.val_mul, val_step, val_step, mul_diagonal, flip_apply, val_step_inv]
  obtain rfl | n := eq_or_ne a b
  · simp only [diagonal_apply_eq]; fin_cases i <;> fin_cases a <;> simp
  · simp [n, n.symm]

namespace Satake

variable {ι : GL (Fin 3) (v.adicCompletion E) →* G} {w u : G → ℂ} {α : Fin 3 → ℂ} (h : Satake ι w α)
include h

theorem translate (x) {y} (c : ∀ m, Commute (ι m) y) : Satake ι (fun g => w (x * g * y)) α := by
  have e (g m) : x * (g * ι m) * y = x * g * y * ι m := by simp only [mul_assoc, (c m).eq]
  refine ⟨fun g k m => by rw [e, h.unramified _ _ m], fun i => ?_⟩
  obtain ⟨X, T, k, n, s⟩ := h.mean i
  exact ⟨X, T, k, n, fun g => by simp only [e, s]⟩

theorem mul {z} (e : ∀ g m (n : ℕ), ‖m.1.det‖ = ‖pi v‖ ^ n → u (g * ι m) = z ^ n * u g) : Satake ι (fun g => u g * w g) fun i => α i * z := by
  refine ⟨fun g k m => by rw [e g k 0 (by simp [(mem_compact.1 m).2]), h.unramified _ _ m]; simp, fun i => ?_⟩
  obtain ⟨X, T, k, n, s⟩ := h.mean i
  refine ⟨X, T, k, n, fun g => ?_⟩
  have e (x) := e g (k x * step v i) i (by simp [(mem_compact.1 (k x).2).2, det_step])
  have : spherical (pnorm v) (fun i => α i * z) i = z ^ i.1 * spherical (pnorm v) α i := by fin_cases i <;> simp [spherical] <;> ring
  simp only [e, ← Finset.mul_sum, s, this]; ring

theorem central (g) : w (g * ι (step v 3)) = α 0 * α 1 * α 2 * w g := by
  obtain ⟨X, T, k, n, s⟩ := h.mean 3
  refine mul_left_cancel₀ n (.trans ?_ (s g))
  simp only [← (commute_step _).eq, map_mul, ← mul_assoc, h.unramified _ _ (k _).2, sum_const, nsmul_eq_mul]

theorem flip (z : ∀ i, α i ≠ 0) : Satake (ι.comp flip) w fun i => (α i)⁻¹ := by
  refine ⟨fun g k m => h.unramified _ _ (flip_mem_compact.2 m), fun i => ?_⟩
  obtain ⟨X, T, k, n, s⟩ := h.mean i.rev
  refine ⟨X, T, fun x => ⟨_, flip_mem_compact.2 (k x).2⟩, n, fun g => mul_left_cancel₀ (a := α 0 * α 1 * α 2) (by simp [z]) ?_⟩
  have : spherical (pnorm v) α i.rev = α 0 * α 1 * α 2 * spherical (pnorm v) (fun i => (α i)⁻¹) i := by
    have := z 0; have := z 1; have := z 2
    fin_cases i <;> simp [spherical] <;> field_simp <;> ring
  refine .trans ?_ ((s g).trans (by rw [this]; ring))
  rw [Finset.mul_sum]
  exact sum_congr rfl fun x _ => by rw [← h.central, ← flip_step]; simp [mul_assoc]

open Classical in
theorem integral [MeasurableSpace G] [MeasurableMul G] {ν : Measure G} [ν.IsMulRightInvariant] (π : G →* GL (Fin 3) K) (e : ∀ m, π (ι m) = m)
    (o : MeasurableSet {g | (π g).1 ∈ whole K}) {H : G → ℂ} (i : Integrable H ν) (d : ∀ g, H g = if (π g).1 ∈ whole K then w g else 0) :
    ∫ g, (if ‖(π g).1.det‖ = 1 then H g else 0) ∂ν = (∏ j, (1 - pnorm v * α j)) * ∫ g, H g ∂ν := by
  let V : Submodule ℂ ((GL (Fin 3) K → ℂ) × ℂ) :=
    { carrier := {p | Integrable (fun g => p.1 (π g) * w g) ν ∧ ∫ g, p.1 (π g) * w g ∂ν = p.2 * ∫ g, H g ∂ν}
      zero_mem' := by simp
      add_mem' a b := ⟨by simpa [add_mul] using a.1.fun_add b.1, by simp [add_mul, integral_add a.1 b.1, a.2, b.2]⟩
      smul_mem' c _ a := ⟨by simpa [mul_assoc] using a.1.const_mul c, by simp [mul_assoc, integral_const_mul, a.2]⟩ }
  let W (m : GL (Fin 3) K) (g) := if (π g * m⁻¹).1 ∈ whole K then w g else 0
  have int {m} (a : m.1 ∈ whole K) : Integrable (W m) ν := (i.indicator (measurable_mul_const (ι m⁻¹) o)).congr <| .of_forall fun g => by
    simp only [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, map_mul, e, W]
    exact if_ctx_congr .rfl (fun b => (d g).trans (ite_eq_left (by simpa only [← Units.val_mul, inv_mul_cancel_right] using mul_mem b a))) fun _ => rfl
  have shift (m g) : W m (g * ι m) = if (π g).1 ∈ whole K then w (g * ι m) else 0 := by simp only [W, map_mul, e, mul_inv_cancel_right]
  have val (j) : ∫ g, W (step v j) g ∂ν = spherical (pnorm v) α j * ∫ g, H g ∂ν ∧ Integrable (W (step v j)) ν := by
    have a := int (m := step v j) (mem_whole.2 fun a b => by rw [val_step, diagonal_apply]; split_ifs <;> simp [Nat.cast_inv_le_one])
    obtain ⟨X, T, k, n, s⟩ := h.mean j
    have l (x) : W (k x * step v j) = W (step v j) := funext fun g => by
      simp only [W, _root_.mul_inv_rev, ← mul_assoc, Units.val_mul, mul_mem_whole_iff (inv_mem (k x).2)]
    have := integral_finsetSum T fun x _ => a.comp_mul_right (ι (k x * step v j))
    simp only [integral_mul_right_eq_self (W _), sum_const, nsmul_eq_mul] at this
    refine ⟨mul_left_cancel₀ n ?_, a⟩
    rw [← this, ← integral_const_mul, ← integral_const_mul]
    congr 1; ext g
    rw [sum_congr rfl fun x _ => by rw [← l x, shift], d]
    split_ifs; exacts [s g, by simp]
  have := (tamagawa (V := V) (μ := spherical (pnorm v) α) rfl fun j c m => by
    have t (g) : (if (π g * c * (step v j)⁻¹).1 ∈ whole K then 1 else 0) * w g = W (step v j) (g * ι c) := by
      simp only [W, map_mul, e, h.unramified _ _ m, boole_mul]
    show _ ∧ _
    simp only [t, integral_mul_right_eq_self (W _)]
    exact ⟨(val j).2.comp_mul_right _, (val j).1⟩).2
  convert this using 2
  · ext g; simp only [d, mem_compact]; split_ifs <;> simp_all
  · have n : (1 + pnorm v + pnorm v ^ 2 : ℂ) ≠ 0 := by norm_cast; simp
    simp [spherical, Fin.prod_univ_three]; field_simp; ring

end Satake

end SteinbergRankThree.Analysis.Standard.Euler
