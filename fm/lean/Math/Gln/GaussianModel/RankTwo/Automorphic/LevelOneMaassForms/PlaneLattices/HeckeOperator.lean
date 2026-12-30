import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.Defs
import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.LatticeCovers

noncomputable section
namespace Automorphic.Plain
open Function Filter Topology MeasureTheory Set
open scoped MatrixGroups ENNReal
variable {p : ℕ} {E : Type*} {Λ Λ' : Lat}

def keeps (p : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ | (γ 0 1 : ZMod p) = 0}
  one_mem' := by simp
  mul_mem' {a b} (h : _ = _) (k : _ = _) := by simp [Matrix.mul_apply, h, k]
  inv_mem' {a} (h : _ = _) := by simp [Matrix.adjugate_fin_two, h]
theorem mem_keeps {γ} : γ ∈ keeps p ↔ (γ 0 1 : ZMod p) = 0 := .rfl

theorem conj_dil {r : ℝ} (h : 0 < r) (g : G) : ((dil r)⁻¹ * g * dil r).1 = !![g 0 0, g 0 1 / r; r * g 1 0, g 1 1] := by
  obtain ⟨t, p, rfl, e⟩ := exists_dil h
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_entry, inv_entries, e] <;> simp <;> field_simp

theorem conj_mem_iff (h : 0 < p) {γ} : (dil p)⁻¹ * ofInt γ * dil p ∈ Γ ↔ γ ∈ keeps p := by
  have z : (0 : ℝ) < p := mod_cast h
  rw [mem_keeps, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨δ, e⟩ => ⟨δ 0 1, ?_⟩, fun ⟨n, e⟩ => ?_⟩
  · have := congrArg (fun g : G => g 0 1) e
    simp only [conj_dil z] at this
    simp [eq_div_iff z.ne'] at this
    rify; linarith
  · obtain ⟨δ, d⟩ : ∃ δ : SL(2, ℤ), δ.1 = !![γ 0 0, n; p * γ 1 0, γ 1 1] := ⟨⟨_, by have := det_eq γ; simp; grind⟩, rfl⟩
    refine ⟨δ, ?_⟩
    apply ext_entries <;> rw [conj_dil z] <;> simp [d, e, h.ne']

theorem mul_dil_eq_iff (h : 0 < p) (g : G) (γ δ) : ((g * ofInt γ * dil p : G) : Lat) = (g * ofInt δ * dil p : G) ↔ (γ : _ ⧸ keeps p) = δ := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← conj_mem_iff h]; simp [mul_assoc]

theorem keeps_eq_iff {γ δ : SL(2, ℤ)} : (γ : _ ⧸ keeps p) = δ ↔ (γ 1 1 * δ 0 1 : ZMod p) = γ 0 1 * δ 1 1 := by
  simp [QuotientGroup.eq, mem_keeps, Matrix.mul_apply, Matrix.adjugate_fin_two, add_neg_eq_zero]

@[fun_prop] theorem measurable_neighbour₂ (p i) : Measurable (neighbourLattice p · i) := by unfold neighbourLattice; fun_prop
@[fun_prop] theorem measurable_hecke [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] {φ : Lat → E} (m : Measurable φ) (p) :
    Measurable (hecke p φ) := by unfold hecke; fun_prop

def edges (p : ℕ) : Measure (Lat × Lat) := ∑ i, volume.map fun Λ => (Λ, neighbourLattice p Λ i)

section
variable (P : p.Prime)
include P

theorem represents_turn : Represents (keeps p) (turn (p := p)) := by
  have := Fact.mk P
  constructor
  · rintro (_ | a) (_ | b) <;> simp [keeps_eq_iff, turn]
    simp [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.ext_iff, eq_comm]
  · refine QuotientGroup.mk_surjective.forall.2 fun γ => ?_
    by_cases z : (γ 1 1 : ZMod p) = 0
    · exact ⟨none, by simp [keeps_eq_iff, turn, z]⟩
    · exact ⟨some ⟨(γ 0 1 / γ 1 1 : ZMod p).val, ZMod.val_lt _⟩, by simp [keeps_eq_iff, turn, z]⟩

theorem exists_perm_neighbour (g : G) : ∃ σ : Option (Fin p) ≃ Option (Fin p), ∀ i, neighbourLattice p g (σ i) = (g * ofInt (turn i) * dil p : G) :=
  ((represents_turn P).exists_perm (coord g)).imp fun σ e i => ((mul_dil_eq_iff P.pos ..).2 (e i)).trans (by simp [← mul_assoc])

theorem neighbour_injective (Λ) : Injective (neighbourLattice p Λ) := fun _ _ e => (represents_turn P).1 ((mul_dil_eq_iff P.pos ..).1 e)

theorem mem_range_neighbour : Λ' ∈ range (neighbourLattice p Λ) ↔ ∃ g : G, g = Λ ∧ (g * dil p : G) = Λ' := by
  refine ⟨fun ⟨i, e⟩ => ⟨_, by simp, e⟩, ?_⟩
  rintro ⟨g, rfl, rfl⟩
  exact ((represents_turn P).2 (coord g)).imp fun i e => ((mul_dil_eq_iff P.pos ..).2 e).trans (by simp)

theorem mul_dil_twice (g : G) : g * dil p * quarter * dil p = g * quarter := by
  rw [mul_assoc g, dil_mul_quarter (mod_cast P.pos)]; group

theorem neighbour_symm (h : Λ' ∈ range (neighbourLattice p Λ)) : Λ ∈ range (neighbourLattice p Λ') := by
  obtain ⟨g, rfl, rfl⟩ := (mem_range_neighbour P).1 h
  exact (mem_range_neighbour P).2 ⟨g * dil p * quarter, by simp [mul_dil_twice P]⟩

theorem hecke_mk [AddCommMonoid E] (φ : Lat → E) (g : G) : hecke p φ g = ∑ i : Option (Fin p), φ (g * ofInt (turn i) * dil p : G) := by
  obtain ⟨σ, e⟩ := exists_perm_neighbour P g
  rw [hecke, ← σ.sum_comp]; simp only [e]

theorem hecke_smul [AddCommMonoid E] (φ : Lat → E) (g : G) (Λ) : hecke p φ (g • Λ) = hecke p (φ <| g • ·) Λ := by
  induction Λ using QuotientGroup.induction_on; simp [hecke_mk P, mul_assoc]

theorem hecke_upper [AddCommMonoid E] (φ : Lat → E) (g : G) :
    hecke p φ g = φ (g * (dil p)⁻¹ : G) + ∑ b ∈ .range p, φ (g * upper (b : ℝ) * dil p : G) := by
  have := mul_dil_twice P (g * (dil p)⁻¹)
  rw [inv_mul_cancel_right] at this
  simp [hecke_mk P, turn, this, Finset.sum_range]

theorem hecke_lower [AddCommMonoid E] (φ : Lat → E) (g : G) :
    hecke p φ (g * dil p : G) = φ (g * dil p * dil p : G) + ∑ b ∈ .range p, φ (g * lower (b / p : ℝ) : G) := by
  obtain ⟨t, z, q, e⟩ := exists_dil (r := p) (mod_cast P.pos)
  rw [← mk_mul_lower (g * dil p) (p - 1), ← mk_mul_quarter (_ * lower _), hecke_upper P, ← Finset.sum_range_reflect]
  congr 1
  · rw [← mk_mul_lower (g * dil p * dil p) (p * (p - 1)), ← mk_mul_quarter (_ * lower _)]
    simp only [mul_assoc]; congr 3
    entries [e] <;> rw [q] <;> field_simp; simp
  · refine Finset.sum_congr rfl fun b m => ?_
    rw [← mk_mul_quarter (g * lower _), Nat.cast_sub (by grind), Nat.cast_sub P.pos]
    simp only [mul_assoc]; congr 3
    entries [e] <;> (try rw [q]) <;> field_simp <;> ring

theorem edges_swap : (edges p).map Prod.swap = edges p := by
  have r := represents_turn P
  have := Finite.of_surjective _ r.2
  have := (keeps p).finiteIndex_of_finite_quotient
  set K := (keeps p).map ofInt
  have a : ∀ γ ∈ K, 1⁻¹ * γ * 1 ∈ Γ := by rintro _ ⟨γ, -, rfl⟩; simp [Γ]
  have b : ∀ γ ∈ K, (dil p)⁻¹ * γ * dil p ∈ Γ := by rintro _ ⟨γ, m, rfl⟩; exact (conj_mem_iff P.pos).2 m
  have c : ∀ γ ∈ K, (dil p * quarter)⁻¹ * γ * (dil p * quarter) ∈ K := fun γ m => by
    obtain ⟨δ, e⟩ := b γ m
    obtain ⟨γ, -, rfl⟩ := m
    refine ⟨quarter⁻¹ * δ * quarter, (conj_mem_iff P.pos).1 ⟨quarter⁻¹ * γ * quarter, ?_⟩, by simp [e, mul_assoc]⟩
    simpa [e, mul_assoc] using congrArg (fun w => w⁻¹ * ofInt γ * w) (mul_dil_twice P 1).symm
  let F (x : G ⧸ K) := (shift Γ 1 x, shift Γ (dil p) x)
  have m : Measurable F := (preserving_shift a).1.prodMk (preserving_shift b).1
  have e : edges p = (Fintype.card (Option (Fin p)) : ℝ≥0∞) • volume.map F := by
    rw [← Measure.map_smul _ m.aemeasurable, ← r.sum_map, Measure.map_finset_sum m.aemeasurable]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_map m (by fun_prop)]; simp [comp_def, F, shift_mk a, shift_mk b, neighbourLattice]
  have s : Prod.swap ∘ F = F ∘ shift K (dil p * quarter) := funext (QuotientGroup.mk_surjective.forall.2 fun g => by
    simp [F, shift_mk a, shift_mk b, shift_mk c, ← mul_assoc, mul_dil_twice P])
  rw [e, Measure.map_smul _ (by fun_prop), Measure.map_map measurable_swap m, s, ← Measure.map_map m (preserving_shift c).1, (preserving_shift c).2]

theorem lintegral_neighbour_comm {F : Lat → Lat → ℝ≥0∞} (m : Measurable (uncurry F)) : ∫⁻ Λ, ∑ i, F (neighbourLattice p Λ i) Λ = ∫⁻ Λ, ∑ i, F Λ (neighbourLattice p Λ i) := by
  have a {F} (m : Measurable F) : ∫⁻ z, F z ∂edges p = ∫⁻ Λ, ∑ i, F (Λ, neighbourLattice p Λ i) := by
    rw [lintegral_finsetSum _ fun _ _ => by fun_prop, edges, lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => lintegral_map m (by fun_prop)
  have := a m
  rwa [← edges_swap P, lintegral_map m measurable_swap, a (by fun_prop)] at this

theorem integral_neighbour_comm [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Lat → Lat → E} (i : Integrable (uncurry F) (edges p)) :
    ∫ Λ, ∑ i, F (neighbourLattice p Λ i) Λ = ∫ Λ, ∑ i, F Λ (neighbourLattice p Λ i) := by
  have a {F : _ → E} (i : Integrable F (edges p)) : ∫ z, F z ∂edges p = ∫ Λ, ∑ i, F (Λ, neighbourLattice p Λ i) := by
    have j := integrable_finsetSum_measure.1 i
    rw [integral_finsetSum _ fun i m => by exact (j i m).comp_measurable (by fun_prop), edges, integral_finsetSum_measure j]
    exact Finset.sum_congr rfl fun i m => integral_map (by fun_prop) (j i m).1
  have s : MeasurePreserving (MeasurableEquiv.prodComm (α := Lat) (β := Lat)) (edges p) (edges p) := ⟨measurable_swap, edges_swap P⟩
  exact (a (s.integrable_comp_of_integrable i)).symm.trans ((s.integral_comp' _).trans (a i))

theorem sum_map_neighbour : ∑ i, volume.map (neighbourLattice p · i) = (p + 1 : ℝ≥0∞) • volume := by
  have := congrArg (Measure.map Prod.fst) (edges_swap P)
  rw [Measure.map_map measurable_fst measurable_swap, edges, Measure.map_finset_sum (by fun_prop), Measure.map_finset_sum (by fun_prop)] at this
  have m i : Measurable fun Λ => (Λ, neighbourLattice p Λ i) := by fun_prop
  simp only [comp_def, Prod.fst_swap, Measure.map_map measurable_fst (m _), Measure.map_map measurable_snd (m _)] at this
  rw [this]; simp [← Nat.cast_smul_eq_nsmul ℝ≥0∞]

theorem map_neighbour_le (i) : volume.map (neighbourLattice p · i) ≤ (p + 1 : ℝ≥0∞) • volume :=
  sum_map_neighbour P ▸ Finset.single_le_sum (f := fun i => volume.map (neighbourLattice p · i)) (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
theorem quasiMeasurePreserving_neighbour (i) : Measure.QuasiMeasurePreserving (neighbourLattice p · i) := ⟨by fun_prop, Measure.absolutelyContinuous_of_le_smul (map_neighbour_le P i)⟩
theorem memLp_neighbour [NormedAddCommGroup E] {φ : Lat → E} {q} (h : MemLp φ q) (i) : MemLp (fun Λ => φ (neighbourLattice p Λ i)) q :=
  (h.of_measure_le_smul (by simp) (map_neighbour_le P i)).comp_of_map (by fun_prop)
theorem memLp_hecke [NormedAddCommGroup E] {φ : Lat → E} {q} (h : MemLp φ q) : MemLp (hecke p φ) q := memLp_finsetSum _ fun i _ => memLp_neighbour P h i

theorem lintegral_hecke {φ : Lat → ℝ≥0∞} (m : Measurable φ) : ∫⁻ Λ, hecke p φ Λ = (p + 1) * ∫⁻ Λ, φ Λ :=
  (lintegral_neighbour_comm P (F := fun Λ _ => φ Λ) (by fun_prop)).trans (by simp [lintegral_const_mul _ m])

theorem integral_hecke [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Lat → E} (i : Integrable φ) : ∫ Λ, hecke p φ Λ = (p + 1 : ℝ) • ∫ Λ, φ Λ := by
  have j := integrable_finsetSum_measure.1 (sum_map_neighbour P ▸ i.smul_measure (c := p + 1) (by simp))
  rw [show (p + 1 : ℝ) = (p + 1 : ℝ≥0∞).toReal by norm_cast, ← integral_smul_measure, ← sum_map_neighbour P, integral_finsetSum_measure j]
  exact (integral_finsetSum _ fun i m => by exact (j i m).comp_measurable (by fun_prop)).trans
    (Finset.sum_congr rfl fun i m => (integral_map (by fun_prop) (j i m).1).symm)

theorem integral_hecke_mul {φ ψ : Lat → ℝ} (a : MemLp φ 2) (b : MemLp ψ 2) : ∫ Λ, hecke p φ Λ * ψ Λ = ∫ Λ, φ Λ * hecke p ψ Λ := by
  simp only [hecke, Finset.sum_mul, Finset.mul_sum]
  refine integral_neighbour_comm P (F := fun Λ Λ' => φ Λ * ψ Λ') (integrable_finsetSum_measure.2 fun i _ => ?_)
  have m : Measurable fun Λ => (Λ, neighbourLattice p Λ i) := by fun_prop
  refine (integrable_map_measure (.mul ?_ ?_) m.aemeasurable).2 (a.integrable_mul (memLp_neighbour P b i))
  · exact a.aestronglyMeasurable.comp_measurePreserving ⟨measurable_fst, (Measure.map_map measurable_fst m).trans Measure.map_id⟩
  · exact b.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨measurable_snd, Measure.map_map measurable_snd m ▸ (quasiMeasurePreserving_neighbour P i).2⟩
end

namespace Lipschitz
variable {C D : ℝ} {φ : Lat → ℝ} (h : Lipschitz C φ)
include h
theorem nonneg : 0 ≤ C := (abs_nonneg _).trans (h.abs_le (1 : G))
theorem mono (l : C ≤ D) : Lipschitz D φ := ⟨fun Λ => (h.abs_le Λ).trans l, fun g Λ => (h.sub_le g Λ).trans (mul_le_mul_of_nonneg_right l (move_nonneg g))⟩
theorem continuous : Continuous φ := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.2 (continuous_iff_continuousAt.2 fun g =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun k => C * move (k * g⁻¹)) (fun _ => norm_nonneg _)
    (fun k => by simpa using h.sub_le (k * g⁻¹) g) (Continuous.tendsto' (by fun_prop) _ _ (by simp))))
theorem memLp (q) : MemLp φ q := .of_bound h.continuous.aestronglyMeasurable C (.of_forall h.abs_le)
theorem integrable : Integrable φ := memLp_one_iff_integrable.1 (h.memLp 1)
theorem smul (g : G) : Lipschitz (C * size g ^ 2) (φ <| g • ·) :=
  ⟨fun Λ => (h.abs_le _).trans (le_mul_of_one_le_right h.nonneg (by nlinarith [two_le_size g])), fun k Λ => by
    have := (h.sub_le (g * k * g⁻¹) (g • Λ)).trans (mul_le_mul_of_nonneg_left (move_conj_le g k) h.nonneg)
    simpa [mul_smul, mul_assoc] using this⟩
end Lipschitz

@[fun_prop] theorem Form.continuous (F : Form) : Continuous F.f := F.lipschitz.choose_spec.continuous

theorem Form.column (F : Form) : ∃ C, ∀ p : ℕ, p.Prime → ∀ g : G,
    |(∑ b ∈ .range p, √p * F.f (g * lower (b / p : ℝ) : G)) / p - F.a p * F.f (g * dil p : G)| ≤ C / √p := by
  refine F.lipschitz.imp fun C h p P g => ?_
  have z : 0 < √p := by simpa using P.pos
  have := hecke_lower P F.f g
  rw [F.eigen P, ← sub_eq_iff_eq_add'] at this
  grw [← h.abs_le (g * dil p * dil p : G), ← Finset.mul_sum, ← this, mul_div_right_comm, Real.sqrt_div_self, ← abs_neg]
  conv_rhs => rw [← abs_of_pos z, ← abs_div]
  exact (congrArg abs (by field_simp; ring)).le

end Automorphic.Plain
