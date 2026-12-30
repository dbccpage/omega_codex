import Gln.GaussianModel.Foundations.CurveSquare.Jets
import Gln.GaussianModel.Foundations.Zeros.Energy

noncomputable section
namespace GaussianFoundations.Rules.Square
open Filter Topology MeasureTheory
variable {L : Lin} [World L] {Z : Flow} (C : Square L Z)

def cross (A B B' : Z → ℝ) : ℝ :=
  mass B * comass B' + comass B * mass B' - (C.E (A + B + B') - C.E (A + B) - C.E (A + B') + C.E A)

class Spreads : Prop where
  out (F : Factor C) {A B₁ B₂ B' P' P : Z → ℝ} {Y : L.Sub Unit} : C.Fin A → C.Fin B₁ → C.Fin B₂ → C.Fin B' → C.Fin P' → C.Fin P →
    B₁ ⊓ B₂ = 0 → B' ⊓ P = 0 → Fits C.box P' B' B₁ → Fits C.box P P' (Z.adj B₂) → mass (A + B₁ + B₂) < F.width →
    Bdl Y → F.K (A + B₁) ≤ Y → Y ≤ F.K A →
    mass B' * (ht (F.K (A + B₁)) - ht (F.K (A + B₁ + B₂)) - ht Y + ht (Y ⊓ F.K (A + B₂))) ≤ (rk Y - rk (F.K (A + B₁))) * C.cross 0 B' P

variable [C.Wide]

theorem fin_of_tendsto_dominated {A : ℕ → Z → ℝ} {B M : Z → ℝ} {c : ℝ} (b : IsOpenProfile B) (m : HasCompactSupport M)
    (h : ∀ n, C.Fin (A n) ∧ C.E (A n) ≤ c ∧ A n ≤ M) (t : Tendsto (fun n => Z.dist₁ (A n) B) atTop (𝓝 0)) : C.Fin B ∧ C.E B ≤ c := by
  refine fin_of_defect b fun a p a' p' => le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, q, H⟩ := exists_V_le (C := C) b (mass B + a) (comass B + a') hε
  obtain ⟨k, hk⟩ := (IsCompact.image m Z.continuous_exp).bddAbove
  obtain ⟨n, l, l'⟩ := ((t.eventually (ge_mem_nhds q)).and ((t.const_mul |k|).eventually (ge_mem_nhds (by simpa using q)))).exists
  obtain ⟨f, e, le⟩ := h n
  have d := Flow.dist₁_eq f.profile.integrable b.profile.integrable
  change _ = mass _ - mass _ at d
  have := H (A n) (mass (A n) + a) (comass (A n) + a') f.isOpen
    (by linarith [mass_mono (f.profile.inf b.profile) f.profile inf_le_left])
    (by linarith [mass_mono (f.profile.inf b.profile) b.profile inf_le_right, mass_mono f.profile (f.profile.sup b.profile) le_sup_left]) (by
      suffices comass (A n) - comass B ≤ |k| * Z.dist₁ (A n) B by linarith
      have i := f.profile.integrable_mul Z.continuous_exp; have j := b.profile.integrable_mul Z.continuous_exp
      rw [comass, comass, ← integral_sub i j, Flow.dist₁, ← integral_const_mul]
      refine integral_mono (i.sub j) ((f.profile.integrable.sub b.profile.integrable).abs.const_mul _) fun σ => ?_
      simp only [← mul_sub]
      rcases le_or_gt (A n σ) (B σ) with o | o
      · exact (mul_nonpos_of_nonneg_of_nonpos (Z.exp_pos σ).le (sub_nonpos.2 o)).trans (by positivity)
      · exact mul_le_mul ((hk ⟨σ, subset_tsupport M (((b.profile.nonneg σ).trans_lt o).trans_le (le σ)).ne', rfl⟩).trans (le_abs_self k))
          (le_abs_self _) (sub_pos.2 o).le (abs_nonneg k))
  have g := f.defect_le p p'
  unfold defect at *; linarith

variable [C.Subadditive] [C.Cancels] [C.Composes]

def energy : Zeros.Energy Z where
  Fin := C.Fin
  E := C.E
  profile h := ⟨h.1.1, h.1.2, h.1.3, h.1.4⟩
  nonneg := Fin.nonneg
  smul := Fin.smul
  add := Subadditive.out
  transpose h := ⟨h.adj, E_adj h.1⟩
  shift z h := h.shift z
  lattice := Fin.lattice
  lsc b m := C.fin_of_tendsto_dominated ⟨b.1, b.2, b.3, b.4⟩ m.4
  bump h := by
    obtain ⟨δ, p, s⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
    obtain ⟨α, d⟩ := (eventually_diagonal (C := C) p).exists
    exact ⟨α, d.fin, d.continuous, d.pos, (closure_minimal (fun _ => d.thin.near) Metric.isClosed_closedBall).trans s⟩
  cancel h _ ε p := (Cancels.out h ε p).imp fun _ h => ⟨h.1, fun R f _ => h.2 R f⟩
  conv := Composes.out

theorem energy_len : C.energy.len = C.cross := rfl

end GaussianFoundations.Rules.Square
