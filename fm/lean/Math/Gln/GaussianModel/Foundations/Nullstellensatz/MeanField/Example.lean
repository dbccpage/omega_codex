import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.Equations
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology Lin.Sub Mean

theorem equations_example : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (P : Spins) (Z : ℕ → K.Sub Unit), Rich K ∧ (∀ d, On (P.sites (Iio d)) (Z d)) ∧
    (∃ (E : Extension K) (X : _), E.IsFlat ∧ P.Solves Z E.j X ∧ rk X = 2⁻¹) ∧ ∀ X, On (P.sites {0}) X → P.power X 2 ≤ Z 2 → X = ⊥ := by
  let G := Equiv.Perm Bool
  let _ : TopologicalSpace G := ⊥; let _ : MeasurableSpace G := ⊤
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨t, ne, two⟩ : ∃ t : G, t ≠ 1 ∧ ∀ g, g = 1 ∨ g = t := by decide
  obtain ⟨L, _, _, ρ, f, rich⟩ := every_group_occurs G
  obtain ⟨u, S, n, c, -, o⟩ := ρ.exists_normal_on f rich countable_empty
  obtain ⟨P, rfl, -⟩ := exists_spins c c
  obtain ⟨A, o, h⟩ : ∃ A : L.Sub Unit, On (P.sites {0}) A ∧ IsCompl A (ρ t A) :=
    ⟨u {1}, o _, by
      rw [n t _ trivial]; convert u.isCompl (V := {1}) trivial
      ext g; change g * t⁻¹ = 1 ↔ g ≠ 1; exact mul_inv_eq_one.trans ⟨(· ▸ ne), (two g).resolve_left⟩⟩
  have tt : t * t = 1 := (two _).resolve_right (by simpa)
  choose Z e using fun d => ρ.fixed.exists_incl (X := P.power A d ⊔ P.power (ρ t A) d) (ρ.fixed_apply.2 fun g => by
    obtain rfl | rfl := two g <;> simp [← Action.mul_apply, tt, sup_comm])
  replace rich : Rich ρ.fixed.lin := .of_image ρ.fixed.incl ((congrArg _ ρ.fixed.range_incl).mpr rich)
  refine ⟨_, _, inferInstance, P, Z, rich,
    fun d => ρ.fixed.incl.on_iff.1 (e d ▸ Class.sup _ (P.on_power o d) (P.on_power ((ρ t).on o) d)),
    ⟨⟨L, ρ.fixed.incl⟩, A, .galois rich ⟨G, _, _, inferInstance, inferInstance, inferInstance, ρ, f, ρ.fixed.range_incl.symm⟩, ⟨o, by simp [e]⟩, ?_⟩, fun X x l => ρ.fixed.incl.eq_iff.1 ?_⟩
  · have := rk_sup_add_inf A (ρ t A); simp [h.inf_eq_bot, h.sup_eq_top] at this; linarith
  replace l := ρ.fixed.incl.mono l; replace x := ρ.fixed.incl.on x
  have fix := ρ.fixed_apply.1 (ρ.fixed.incl_mem X) t
  rw [e, P.map_power] at l; generalize ρ.fixed.incl X = Y at *
  have k := excess_tensor₂ x o (P.on_compl (P.on_copy x 1)) (P.on_compl (P.on_copy ((ρ t).on o) 1))
  have q : Y ≤ ρ t A ↔ Y ≤ A := by rw [← (ρ t).le_iff (Y := A), fix]
  rw [excess_eq_zero₂.2, zero_eq_mul, Emb.excess_hom_eq, excess_eq_zero₂, excess_eq_zero₂, q, or_self] at k
  · simpa using h.disjoint k (q.2 k)
  replace l := l.trans (sup_le_sup (P.power_le _ two_pos) (P.power_le _ one_lt_two))
  simp only [P.power_succ, P.power_zero, top_inf_eq, P.copy_zero] at l
  have r (Y : L.Sub Unit) : Y.right Unit = Y.left Unit := by ext; simp
  simpa only [tens, r, ← left_inf, ← left_sup] using left_mono l

theorem closedSystem_example : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (s : ClosedSystem K), Rich K ∧ s.entropies.Nonempty ∧
    (∃ (E : Extension K) (ρ : _), E.IsFlat ∧ s.Solves E.j ρ) ∧ ∀ ρ, ¬s.Solves (.id K) ρ := by
  obtain ⟨K, _, _, P, Z, rich, o, ⟨E, X, f, s, r⟩, no⟩ := equations_example
  have u := isState_uniform s.1 (by simp [r])
  refine ⟨K, _, ‹_›, ⟨P, {(rk X)⁻¹}, by simp, {-Real.log (rk X)⁻¹}, Unit, fun _ => 2, _, fun _ => P.isTest_ind (P.on_compl (o 2)), fun _ => 1⟩, rich, by simp,
    ⟨E, _, f, u, fun _ e => e ▸ (lawSupportedIn_uniform X).mono Icc_subset_Iic_self, fun _ e => e ▸ le_entropy (lawSupportedIn_uniform X) u.mean,
      fun _ => by simpa using le_meanOn_uniform s.1 (by simp [r]) (s.2 2 one_le_two)⟩, fun ρ h => ?_⟩
  have : ρ.LawSupportedIn (Icc 0 0) := Flag.lawSupportedIn_Icc_iff.2 ⟨IsWeight.eq_top h.state.bounded le_rfl,
    fun t t0 => no _ (h.state.on t) (power_le_of_meanOn h.state t0 (by simpa using h.pair ()))⟩
  linarith [this.mean_mem.2, h.state.mean]

theorem ClosedSystem.Solves.approximate {k K : Lin} [Tensor k] [Tensor K] [Complete K] {s : ClosedSystem K} {E : Extension K} {ρ} (h : s.Solves E.j ρ) (c : SitedFieldEmbedding k K) :
    s.Approximate c (atTop : Filter ℕ) (fun _ => ⟨E.Ω, E.j.comp c⟩) (fun _ i => img E.j.toEmb (s.C i)) fun _ => ρ where
  state _ := h.state
  tests i := let ⟨S, _, c, o⟩ := Shadow.exists_countable (s.isTest i).on; let ⟨a, b, k⟩ := (s.isTest i).bounded
    ⟨S, a, b, c, fun _ => ⟨fun t => E.j.on (o t), k.map _⟩⟩
  type := tendsto_const_nhds_iff.2 (.trans (congrArg _ (Family.steps_img _ _)) (typeOver_image E.j c _))
  bound b m _ _ := .of_forall fun _ => (h.bound b m).mono (by grind)
  entropy b m _ _ := .of_forall fun _ => by linarith [h.entropy b m]
  pair i _ _ := .of_forall fun _ => by linarith [h.pair i]

end GaussianFoundations.Nullstellensatz
