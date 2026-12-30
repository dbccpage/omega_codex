import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Motives.Trace
open Filter Topology MeasureTheory Set Rules
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z) {φ ψ β : Z → ℝ}

theorem isOpenProfile_indicator (h : IsOpenProfile ψ) {U : Set Z} (u : IsOpen U) : IsOpenProfile (U.indicator ψ) := by
  obtain ⟨c, b⟩ := h.bdd
  have le z : U.indicator ψ z ≤ ψ z := indicator_le_self' (fun z _ => h.nonneg z) z
  refine ⟨indicator_nonneg fun z _ => h.nonneg z, ?_, ⟨c, forall_mem_range.2 fun z => (le z).trans (b ⟨z, rfl⟩)⟩, h.compact.mono (by simp)⟩
  convert h.lsc.inf (u.lowerSemicontinuous_indicator ((h.nonneg 1).trans (b ⟨1, rfl⟩))) using 2 with z
  by_cases m : z ∈ U
  exacts [by simpa [m] using b ⟨z, rfl⟩, by simpa [m] using h.nonneg z]

def rest (ψ : Z → ℝ) : ℝ := (C.energy ψ).toReal - mass ψ * comass ψ

theorem rest_submodular (a : IsOpenProfile φ) (b : IsOpenProfile ψ) (e : C.energy φ ≠ ∞) (f : C.energy ψ ≠ ∞) :
    C.energy (φ ⊔ ψ) ≠ ∞ ∧ C.energy (φ ⊓ ψ) ≠ ∞ ∧ rest C (φ ⊔ ψ) + rest C (φ ⊓ ψ) ≤ rest C φ + rest C ψ := by
  obtain ⟨w, l⟩ := exists_nat_gt (mass (φ ⊔ ψ))
  have s := a.sup b; have i := a.inf b
  have la := (mass_mono a.profile s.profile le_sup_left).trans_lt l
  have lb := (mass_mono b.profile s.profile le_sup_right).trans_lt l
  have li := (mass_mono i.profile a.profile inf_le_left).trans_lt la
  have ba := (C.bdl_K a la).2 e; have bb := (C.bdl_K b lb).2 f
  have sup := C.K_sup a b l
  have anti {χ} (o : IsOpenProfile χ) (l : mass χ < w) (h : φ ⊓ ψ ≤ χ) : C.K w χ ≤ C.K w (φ ⊓ ψ) := by
    simpa [sup_eq_left.2 h] using C.K_sup (w := w) o i (by rwa [sup_eq_left.2 h])
  have inf : C.K w φ ⊔ C.K w ψ = C.K w (φ ⊓ ψ) := eq_of_le_of_rk_le (sup_le (anti a la inf_le_left) (anti b lb inf_le_right)) <| by
    have := rk_sup_add_inf (C.K w φ) (C.K w ψ)
    rw [← sup, C.rk_K s l, C.rk_K a la, C.rk_K b lb] at this
    rw [C.rk_K i li]; linear_combination -this - mass_sup_add_inf a.profile b.profile / w
  have es := (C.bdl_K s l).1 (sup ▸ Bdl.inf ba bb); have ei := (C.bdl_K i li).1 (inf ▸ Bdl.sup ba bb)
  have := mul_le_mul_of_nonneg_left (ht_sup_add_inf ba bb) w.cast_nonneg
  rw [inf, ← sup, mul_add, mul_add, C.ht_K s l es, C.ht_K i li ei, C.ht_K a la e, C.ht_K b lb f] at this
  exact ⟨es, ei, by unfold rest; linear_combination this - w * comass_sup_add_inf a.profile b.profile⟩

variable {Γ : Type*} {s : Z → Γ}

def part (s : Z → Γ) (γ : Γ) (ψ : Z → ℝ) : Z → ℝ := (s ⁻¹' {γ}).indicator ψ

theorem part_apply [DecidableEq Γ] (γ z) : part s γ ψ z = if s z = γ then ψ z else 0 := by split_ifs with h <;> simp [part, h]
theorem isOpenProfile_part (c : IsLocallyConstant s) (h : IsOpenProfile ψ) (γ) : IsOpenProfile (part s γ ψ) := isOpenProfile_indicator h (c _)

theorem sum_energy_part (c : IsLocallyConstant s) (a : IsOpenProfile ψ) (b : IsOpenProfile β) (l : ψ ≤ β) (A : Finset Γ) :
    ∑ γ ∈ A, C.energy (part s γ ψ) ≤ C.energy ψ + ∑ γ ∈ A, C.energy (part s γ β) + .ofReal (mass β * comass β) := by
  classical
  by_cases e : C.energy ψ = ∞; · simp [e]
  by_cases f : ∑ γ ∈ A, C.energy (part s γ β) = ∞; · simp only [f]; simp
  have mono {φ ψ : Z → ℝ} (a : IsOpenProfile φ) (b : IsOpenProfile ψ) (l : φ ≤ ψ) : mass φ * comass φ ≤ mass ψ * comass ψ :=
    mul_le_mul (mass_mono a.profile b.profile l) (comass_mono a.profile b.profile l) (comass_nonneg a.profile) (mass_nonneg b.profile)
  have key (A : Finset Γ) (f : ∀ γ ∈ A, C.energy (part s γ β) ≠ ∞) : (∀ γ ∈ A, C.energy (part s γ ψ) ≠ ∞) ∧
      ∃ φ, IsOpenProfile φ ∧ C.energy φ ≠ ∞ ∧ φ ≤ β ∧ (∀ z, s z ∉ A → φ z = ψ z) ∧
        rest C φ + ∑ γ ∈ A, (C.energy (part s γ ψ)).toReal ≤ rest C ψ + ∑ γ ∈ A, (C.energy (part s γ β)).toReal := by
    induction A using Finset.cons_induction with
    | empty => exact ⟨by simp, ψ, a, e, l, by simp⟩
    | cons γ A n ih =>
      simp only [Finset.forall_mem_cons, Finset.sum_cons] at f ⊢
      obtain ⟨fin, φ, o, e, le, same, h⟩ := ih f.2
      have b' := isOpenProfile_part c b γ
      have m : φ ⊓ part s γ β = part s γ ψ := funext fun z => by
        by_cases k : s z = γ
        exacts [by simpa [part_apply, k, same z (k ▸ n)] using l z, by simpa [part_apply, k] using o.nonneg z]
      obtain ⟨es, ei, k⟩ := m ▸ rest_submodular C o b' e f.1
      refine ⟨⟨ei, fin⟩, _, o.sup b', es, sup_le le (indicator_le_self' fun z _ => b.nonneg z), fun z k => ?_, ?_⟩
      · rw [Finset.mem_cons, not_or] at k; simpa [part_apply, k.1, same z k.2] using a.nonneg z
      · unfold rest at *; linarith [mono (isOpenProfile_part c a γ) b' fun z => indicator_le_indicator (l z)]
  obtain ⟨fin, φ, o, -, le, -, h⟩ := key A (ENNReal.sum_ne_top.1 f)
  have n {φ} (o : IsOpenProfile φ) : 0 ≤ mass φ * comass φ := mul_nonneg (mass_nonneg (Z := Z) o.profile) (comass_nonneg o.profile)
  rw [← ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fin) (by finiteness), ENNReal.toReal_add (by finiteness) (by simp), ENNReal.toReal_add e f,
    ENNReal.toReal_sum fin, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 f), ENNReal.toReal_ofReal (n b)]
  unfold rest at h; linarith [mono o b le, n a, (C.energy φ).toReal_nonneg]

end GaussianFoundations.Motives.Trace
