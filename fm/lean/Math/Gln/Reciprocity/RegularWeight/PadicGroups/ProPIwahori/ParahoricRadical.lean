import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Parahoric
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.Invariants
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.ParahoricProPRadical
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}

def IsSmallAboveOrder (v : Pl F) (μ : ι → ℤ) (X : Matrix ι ι (Fv F v)) : Prop := IsIntegralMatrix₃ v X ∧ ∀ a b, μ a ≤ μ b → ‖X a b‖ ≤ (qv v)⁻¹

theorem IsSmallAboveOrder.add {X Y : Matrix ι ι (Fv F v)} (h : IsSmallAboveOrder v μ X) (k : IsSmallAboveOrder v μ Y) : IsSmallAboveOrder v μ (X + Y) :=
  ⟨fun a b => norm_add_le_of_le_local (h.1 a b) (k.1 a b), fun a b e => norm_add_le_of_le_local (h.2 a b e) (k.2 a b e)⟩
theorem IsSmallAboveOrder.neg {X : Matrix ι ι (Fv F v)} (h : IsSmallAboveOrder v μ X) : IsSmallAboveOrder v μ (-X) :=
  ⟨fun a b => by simpa using h.1 a b, fun a b e => by simpa using h.2 a b e⟩
theorem IsSmallAboveOrder.lmul {X : Matrix ι ι (Fv F v)} (h : IsSmallAboveOrder v μ X) {m : GLv ι v} (hm : m ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ) :
    IsSmallAboveOrder v μ (m.val * X) := by
  have hI := (mem_integralGLSubgroup.1 hm.1).1
  refine ⟨hI.mul h.1, fun a b e => ?_⟩
  rw [mul_apply]
  refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun c _ => ?_
  rw [norm_mul]
  rcases le_or_gt (μ c) (μ b) with l | l
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hI a c)).trans (h.2 c b l)
  · exact (mul_le_of_le_one_right (norm_nonneg _) (h.1 c b)).trans ((norm_lt_one_iff _).1 (hm.2 a c (by omega)))
theorem IsSmallAboveOrder.rmul {X : Matrix ι ι (Fv F v)} (h : IsSmallAboveOrder v μ X) {m : GLv ι v} (hm : m ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ) :
    IsSmallAboveOrder v μ (X * m.val) := by
  have hI := (mem_integralGLSubgroup.1 hm.1).1
  refine ⟨h.1.mul hI, fun a b e => ?_⟩
  rw [mul_apply]
  refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun c _ => ?_
  rw [norm_mul]
  rcases le_or_gt (μ a) (μ c) with l | l
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hI c b)).trans (h.2 a c l)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (h.1 a c)).trans ((norm_lt_one_iff _).1 (hm.2 c b (by omega)))

def PS (μ : ι → ℤ) (g : GLv ι v) : Prop := g ∈ IntegralGLSubgroup v ι ∧ ∀ a b, μ a ≤ μ b → ‖(g.val - 1) a b‖ ≤ (qv v)⁻¹

theorem PS.sm {g : GLv ι v} (h : PS μ g) : IsSmallAboveOrder v μ (g.val - 1) :=
  ⟨fun a b => norm_sub_le_of_le_local ((mem_integralGLSubgroup.1 h.1).1 a b) (IsIntegralMatrix₃.one a b), h.2⟩
theorem PS.mem_parahoric_of_radical {g : GLv ι v} (h : PS μ g) : g ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ := ⟨h.1, fun a b e => by
  have := h.2 a b e.le
  rw [Matrix.sub_apply, one_apply_ne (fun h => by simp [h] at e), sub_zero] at this
  exact (norm_lt_one_iff _).2 this⟩
theorem PS.mul {g h : GLv ι v} (a : PS μ g) (b : PS μ h) : PS μ (g * h) := by
  refine ⟨mul_mem a.1 b.1, fun i j e => ?_⟩
  have := ((a.sm.rmul b.mem_parahoric_of_radical).add b.sm).2 i j e
  rwa [sub_mul, one_mul, sub_add_sub_cancel, ← Units.val_mul] at this
theorem PS.inv {g : GLv ι v} (h : PS μ g) : PS μ g⁻¹ := by
  refine ⟨inv_mem h.1, fun i j e => ?_⟩
  have := ((h.sm.lmul (inv_mem h.mem_parahoric_of_radical)).neg).2 i j e
  rwa [mul_sub, Units.inv_mul, mul_one, neg_sub] at this

variable (v) in
def PP (μ : ι → ℤ) : Subgroup (GLv ι v) where
  carrier := {g | PS μ g}
  one_mem' := ⟨one_mem _, fun a b _ => by simp [(inv_residueCard_pos₂ v).le]⟩
  mul_mem' := PS.mul
  inv_mem' := PS.inv

theorem mem_proPRadical {g : GLv ι v} : g ∈ PP v μ ↔ g ∈ IntegralGLSubgroup v ι ∧ ∀ a b, μ a ≤ μ b → ‖(g.val - 1) a b‖ ≤ (qv v)⁻¹ := Iff.rfl
theorem proPRadical_le_parahoric : PP v μ ≤ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ := fun _ h => PS.mem_parahoric_of_radical h
theorem proPRadical_le_integralGL : PP v μ ≤ IntegralGLSubgroup v ι := fun _ h => h.1
theorem c_le : PrincipalCongruenceSubgroupGL v ι 1 ≤ PP v μ := fun g h => ⟨principalCongruenceSubgroupGL_le₄ 1 h, fun a b _ => by simpa using h.1 a b⟩
theorem isOpen_proPRadical₂ : IsOpen (PP v μ : Set (GLv ι v)) := Subgroup.isOpen_mono c_le (principalCongruenceSubgroupGL_open 1)
theorem isCompact_proPRadical₂ : IsCompact (PP v μ : Set (GLv ι v)) :=
  integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_proPRadical₂) proPRadical_le_integralGL
theorem conj_mem_proPRadical₃ {m g : GLv ι v} (hm : m ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ) (hg : g ∈ PP v μ) : m * g * m⁻¹ ∈ PP v μ := by
  refine ⟨mul_mem (mul_mem hm.1 hg.1) (inv_mem hm.1), fun a b e => ?_⟩
  have := ((PS.sm hg).lmul hm |>.rmul (inv_mem hm)).2 a b e
  rwa [Matrix.mul_sub, Matrix.sub_mul, mul_one, Units.mul_inv, ← Units.val_mul, ← Units.val_mul] at this
theorem inv_mul_mul_mem_proPRadical {m g : GLv ι v} (hm : m ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ) (hg : g ∈ PP v μ) : m⁻¹ * g * m ∈ PP v μ := by
  simpa using conj_mem_proPRadical₃ (inv_mem hm) hg
end FramedDeformation.ParahoricProPRadical
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open FramedDeformation.ParahoricProPRadical (PP mem_proPRadical isCompact_proPRadical₂ conj_mem_proPRadical₃ proPRadical_le_integralGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.RadicalFixedVectorTranslation
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}

theorem conj_entry (s : ι ≃ ι) (X : GLv ι v) (a b : ι) :
    (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * X * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹).val a b = X.val (s a) (s b) := by
  rw [AutomorphicTensorProduct.ParahoricSubgroups.mul_permMatrix_inv_apply₂, AutomorphicTensorProduct.ParahoricSubgroups.permMatrix_mul_apply₅]
theorem pw_conj_mem_proPRadical (s : ι ≃ ι) {g : GLv ι v} (h : g ∈ PP v (μ ∘ s)) :
    (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ * g * AutomorphicTensorProduct.ParahoricSubgroups.pw v s ∈ PP v μ := by
  refine ⟨mul_mem (mul_mem (inv_mem (AutomorphicTensorProduct.ParahoricSubgroups.pw_mem_integralGL s)) h.1) (AutomorphicTensorProduct.ParahoricSubgroups.pw_mem_integralGL s), fun a b e => ?_⟩
  obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
  have k := h.2 a b e
  have E := conj_entry (v := v) s ((AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ * g * AutomorphicTensorProduct.ParahoricSubgroups.pw v s) a b
  rw [show AutomorphicTensorProduct.ParahoricSubgroups.pw v s * ((AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ * g * AutomorphicTensorProduct.ParahoricSubgroups.pw v s) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ = g by group] at E
  rw [Matrix.sub_apply, ← E, one_apply]
  simp only [s.injective.eq_iff]
  rwa [Matrix.sub_apply, one_apply] at k
theorem pw_apply_mem_fx_proPRadical {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv ι v) V} (s : ι ≃ ι) {y}
    (h : y ∈ fx π (PP v μ)) : π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) y ∈ fx π (PP v (μ ∘ s)) := fun g hg => by
  rw [← pi_mul, show g * AutomorphicTensorProduct.ParahoricSubgroups.pw v s = AutomorphicTensorProduct.ParahoricSubgroups.pw v s * ((AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ * g * AutomorphicTensorProduct.ParahoricSubgroups.pw v s) by group, pi_mul,
    h _ (pw_conj_mem_proPRadical s hg)]

theorem eq_zero_of_orbit_fixed_or_mem_coinvariantKernel {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {π : Representation ℂ G V} (hs : Smooth π) {I : Subgroup G} (hI : IsCompact (I : Set G)) {s : G} {y : V}
    (fy : π s y ∈ fx π I) (hc : y ∈ cv π I) (dec : ∀ g ∈ I, π g y = y ∨ π s (π g y) ∈ cv π I) : y = 0 := by
  classical
  let O := (orb_fin hs hI y).toFinset
  have mO : ∀ z, z ∈ O ↔ ∃ g ∈ I, π g y = z := fun z => by simp [O]
  have st : ∀ g ∈ I, ∀ z ∈ O, π g z ∈ O := fun g hg z hz => by
    obtain ⟨h, a, rfl⟩ := (mO z).1 hz
    exact (mO _).2 ⟨_, mul_mem hg a, pi_mul _ _ _⟩
  have o : ∀ g ∈ I, π g y ∈ cv π I := fun g hg => by simpa using add_mem (action_sub_mem_coinvariantsKer hg y) hc
  have S : ∑ z ∈ O, z = 0 := eq_zero_of_fixed_of_mem_coinvariantsKer hs hI (fun g hg => by
    rw [map_sum]
    exact Finset.sum_nbij' (π g) (π g⁻¹) (st g hg) (st _ (inv_mem hg)) (fun _ _ => pi_inv _ _) (fun _ _ => pi_inv' _ _)
      fun _ _ => rfl) (Submodule.sum_mem _ fun z hz => by
    obtain ⟨h, a, rfl⟩ := (mO z).1 hz
    exact o h a)
  have yO : y ∈ O := (mO _).2 ⟨1, one_mem _, by simp⟩
  have S' := congrArg (π s) S
  rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ yO] at S'
  refine pi_eq_zero.1 (eq_zero_of_fixed_of_mem_coinvariantsKer hs hI fy ?_)
  rw [eq_neg_of_add_eq_zero_left S']
  refine neg_mem (Submodule.sum_mem _ fun z hz => ?_)
  obtain ⟨z1, z2⟩ := Finset.mem_erase.1 hz
  obtain ⟨h, a, rfl⟩ := (mO z).1 z2
  exact (dec h a).resolve_left z1
end FramedDeformation.RadicalFixedVectorTranslation
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open FramedDeformation.ParahoricProPRadical (PP mem_proPRadical isCompact_proPRadical₂ conj_mem_proPRadical₃ proPRadical_le_integralGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.RadicalCosetMatrices
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
variable {a a0 : ι}

theorem ord (inj : Function.Injective μ) (lt : μ a < μ a0) (mx : ∀ b, μ b < μ a0 → μ b ≤ μ a) {b c : ι}
    (l : μ b ≤ μ c) (n : ¬(b = a ∧ c = a0)) : μ (Equiv.swap a a0 b) ≤ μ (Equiv.swap a a0 c) := by
  have ne : a ≠ a0 := fun e => by simp [e] at lt
  by_cases hb : b = a
  · rw [hb] at l n ⊢
    have hc : c ≠ a0 := fun e => n ⟨rfl, e⟩
    by_cases hc' : c = a
    · rw [hc']
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc' hc]
    have : μ a ≠ μ c := fun e => hc' (inj e).symm
    have : μ c ≠ μ a0 := fun e => hc (inj e)
    by_contra k; have := mx c (by omega); omega
  by_cases hb0 : b = a0
  · rw [hb0] at l ⊢; rw [Equiv.swap_apply_right]
    by_cases hc : c = a
    · rw [hc, Equiv.swap_apply_left]; omega
    by_cases hc' : c = a0
    · rw [hc', Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne hc hc']; omega
  rw [Equiv.swap_apply_of_ne_of_ne hb hb0]
  by_cases hc : c = a
  · rw [hc] at l ⊢; rw [Equiv.swap_apply_left]; omega
  by_cases hc0 : c = a0
  · rw [hc0] at l ⊢; rw [Equiv.swap_apply_right]
    have : μ b ≠ μ a0 := fun e => hb0 (inj e)
    exact mx b (by omega)
  rw [Equiv.swap_apply_of_ne_of_ne hc hc0]; exact l

theorem crP (inj : Function.Injective μ) (lt : μ a < μ a0) (mx : ∀ b, μ b < μ a0 → μ b ≤ μ a) {g : GLv ι v}
    (hg : g ∈ PP v (μ ∘ Equiv.swap a a0)) (k : ‖g.val a a0‖ ≤ (qv v)⁻¹) : g ∈ PP v μ := by
  have ne : a ≠ a0 := fun e => by simp [e] at lt
  refine ⟨hg.1, fun b c l => ?_⟩
  by_cases e : b = a ∧ c = a0
  · rw [e.1, e.2, Matrix.sub_apply, one_apply_ne ne, sub_zero]; exact k
  · exact hg.2 b c (ord inj lt mx l e)

theorem mkU {p r : ι} (ne : p ≠ r) {c : Fv F v} (hc : ‖c‖ ≤ 1) :
    ∃ u : GLv ι v, u ∈ IntegralGLSubgroup v ι ∧ u.val = 1 - single p r c := by
  obtain ⟨u, hu, e⟩ := AutomorphicTensorProduct.ParahoricSubgroups.uni (v := v) (μ := fun _ : ι => (0 : ℤ)) (single p r c)
    (single_mul_single_of_ne _ _ _ _ ne.symm _) (fun b d => by rw [single_apply]; split_ifs <;> simp [hc])
    (fun _ _ l => absurd l (lt_irrefl _))
  exact ⟨u, hu.1, e⟩

theorem mem_single {ν : ι → ℤ} {g : GLv ι v} {p r : ι} {c : Fv F v} (hg : g ∈ IntegralGLSubgroup v ι)
    (e : g.val = 1 - single p r c) (h : ν p ≤ ν r → ‖c‖ ≤ (qv v)⁻¹) : g ∈ PP v ν := ⟨hg, fun b d l => by
  rw [e, sub_sub_cancel_left, Matrix.neg_apply, norm_neg, single_apply]
  split_ifs with k
  · obtain ⟨rfl, rfl⟩ := k; exact h l
  · simp [(inv_residueCard_pos₂ v).le]⟩

theorem n1 {x : Fv F v} (h : ‖x - 1‖ ≤ (qv v)⁻¹) : ‖x‖ = 1 := by
  have l : ‖x - 1‖ < ‖(1 : Fv F v)‖ := by rw [norm_one]; exact h.trans_lt (inv_residueCard_lt_one₂ v)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne
  rw [sub_add_cancel, norm_one] at this
  rw [this, max_eq_right (by simpa using l.le)]

theorem transvection_mul_transvection_entry {p r : ι} (ne : p ≠ r) {c : Fv F v} (c0 : c ≠ 0) (b d : ι) :
    ((1 + single p r c) * (1 - single r p c⁻¹) : Matrix ι ι (Fv F v)) b d =
      (if b = d ∧ ¬p = b then 1 else 0) + (if p = b ∧ r = d then c else 0) - (if r = b ∧ p = d then c⁻¹ else 0) := by
  rw [add_mul, one_mul, mul_sub, mul_one, single_mul_single_same, mul_inv_cancel₀ c0]
  simp only [Matrix.add_apply, Matrix.sub_apply, single_apply, one_apply]
  by_cases h5 : b = d
  · subst h5; by_cases h1 : p = b <;> by_cases h3 : r = b <;> simp_all
  · by_cases h1 : p = b <;> by_cases h2 : p = d <;> by_cases h3 : r = b <;> by_cases h4 : r = d <;> simp_all
end FramedDeformation.RadicalCosetMatrices
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open FramedDeformation.ParahoricProPRadical (PP mem_proPRadical isCompact_proPRadical₂ conj_mem_proPRadical₃ proPRadical_le_integralGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.RadicalDecomposition
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
variable {a a0 : ι}

theorem decP (inj : Function.Injective μ) (lt : μ a < μ a0) (mx : ∀ b, μ b < μ a0 → μ b ≤ μ a) {g : GLv ι v}
    (hg : g ∈ PP v (μ ∘ Equiv.swap a a0)) : ∃ u : GLv ι v, u ∈ PP v (μ ∘ Equiv.swap a a0) ∧ u ∈ AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0 ∧
      u * g ∈ PP v μ ∧ (u ∈ PP v μ ∨ ∃ L ∈ PP v μ,
        AutomorphicTensorProduct.ParahoricSubgroups.pw v (Equiv.swap a a0) * u⁻¹ * L ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (μ ∘ Equiv.swap a a0)) := by
  have ne : a ≠ a0 := fun e => by simp [e] at lt
  have g1 : ‖g.val a0 a0‖ = 1 := FramedDeformation.RadicalCosetMatrices.n1 (by simpa using hg.2 a0 a0 le_rfl)
  have k0 : g.val a0 a0 ≠ 0 := fun e => by simp [e] at g1
  have gI := (mem_integralGLSubgroup.1 hg.1).1
  have hc : ‖g.val a a0 / g.val a0 a0‖ = ‖g.val a a0‖ := by rw [norm_div, g1, div_one]
  obtain ⟨u, uK, ue⟩ := FramedDeformation.RadicalCosetMatrices.mkU (v := v) ne (c := g.val a a0 / g.val a0 a0) (hc ▸ gI a a0)
  have uP : u ∈ PP v (μ ∘ Equiv.swap a a0) := FramedDeformation.RadicalCosetMatrices.mem_single uK ue fun l =>
    absurd (show μ a0 ≤ μ a by simpa using l) (by omega)
  have uN : u ∈ AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0 := ⟨mem_unipotentRadicalGL.2 fun b d l => by
      rw [ue, Matrix.sub_apply, single_apply_of_ne, sub_zero]
      rintro ⟨rfl, rfl⟩; simp [AutomorphicTensorProduct.ParahoricSubgroups.n0, ne] at l, uK⟩
  have ug : u * g ∈ PP v μ := FramedDeformation.RadicalCosetMatrices.crP inj lt mx (mul_mem uP hg) (by
    rw [Units.val_mul, ue, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, single_mul_apply_same]
    simp [k0, (inv_residueCard_pos₂ v).le])
  refine ⟨u, uP, uN, ug, ?_⟩
  by_cases sm : ‖g.val a a0 / g.val a0 a0‖ ≤ (qv v)⁻¹
  · exact .inl (FramedDeformation.RadicalCosetMatrices.mem_single uK ue fun _ => sm)
  right
  set c := g.val a a0 / g.val a0 a0 with hcdef
  have c1 : ‖c‖ = 1 := le_antisymm (hc ▸ gI a a0) (not_lt.1 fun k => sm ((norm_lt_one_iff _).1 k))
  have c0 : c ≠ 0 := fun e => by simp [e] at c1
  obtain ⟨L, LK, Le⟩ := FramedDeformation.RadicalCosetMatrices.mkU (v := v) ne.symm (c := c⁻¹) (by rw [norm_inv, c1, inv_one])
  have LP : L ∈ PP v μ := FramedDeformation.RadicalCosetMatrices.mem_single LK Le fun l => absurd l (by omega)
  refine ⟨L, LP, ⟨mul_mem (mul_mem (AutomorphicTensorProduct.ParahoricSubgroups.pw_mem_integralGL _) (inv_mem uK)) LK, fun b d l => ?_⟩⟩
  have NN : single a a0 c * single a a0 c = 0 := single_mul_single_of_ne _ _ _ _ ne.symm _
  have h1 : u.val * (1 + single a a0 c) = 1 := by
    rw [ue, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, NN, add_zero, add_sub_cancel_right]
  have ui : (u⁻¹).val = 1 + single a a0 c := calc
    (u⁻¹).val = (u⁻¹).val * (u.val * (1 + single a a0 c)) := by rw [h1, Matrix.mul_one]
    _ = 1 + single a a0 c := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have l' : μ (Equiv.swap a a0 b) < μ (Equiv.swap a a0 d) := l
  have c1' : ¬(Equiv.swap a a0 b = d ∧ ¬a = Equiv.swap a a0 b) := by
    rintro ⟨rfl, h⟩
    rw [Equiv.swap_apply_self] at l'
    by_cases hb : b = a
    · rw [hb, Equiv.swap_apply_left] at l'; omega
    by_cases hb0 : b = a0
    · rw [hb0] at h; exact h (Equiv.swap_apply_right _ _).symm
    rw [Equiv.swap_apply_of_ne_of_ne hb hb0] at l'; omega
  have c2 : ¬(a = Equiv.swap a a0 b ∧ a0 = d) := by
    rintro ⟨h1, rfl⟩; rw [← h1, Equiv.swap_apply_right] at l'; exact lt_irrefl _ l'
  have c3 : ¬(a0 = Equiv.swap a a0 b ∧ a = d) := by
    rintro ⟨h1, h2⟩; rw [← h1, ← h2, Equiv.swap_apply_left] at l'; exact lt_irrefl _ l'
  rw [mul_assoc, AutomorphicTensorProduct.ParahoricSubgroups.permMatrix_mul_apply₅, Units.val_mul, ui, Le, FramedDeformation.RadicalCosetMatrices.transvection_mul_transvection_entry ne c0, if_neg c1', if_neg c2, if_neg c3]
  simp
end FramedDeformation.RadicalDecomposition
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open FramedDeformation.ParahoricProPRadical (PP mem_proPRadical isCompact_proPRadical₂ conj_mem_proPRadical₃ proPRadical_le_integralGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.RadicalWeightMoves
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv ι v) V}

theorem exists_proPRadical_fixed_swap (hs : Smooth π) {a a0 : ι} (inj : Function.Injective μ) (lt : μ a < μ a0)
    (mx : ∀ b, μ b < μ a0 → μ b ≤ μ a) {y} (h : y ∈ fx π (PP v μ)) (y0 : y ≠ 0) :
    ∃ y', y' ≠ 0 ∧ y' ∈ fx π (PP v (μ ∘ Equiv.swap a a0)) ∧ y' - y ∈ cv π (AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0) := by
  have key : ∀ g ∈ PP v (μ ∘ Equiv.swap a a0), ∃ u ∈ PP v (μ ∘ Equiv.swap a a0) ⊓ AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0, π g y = π u y ∧
      (u ∈ PP v μ ∨ ∃ m ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (μ ∘ Equiv.swap a a0),
        π (AutomorphicTensorProduct.ParahoricSubgroups.pw v (Equiv.swap a a0)) (π g y) = π m y) := by
    intro g hg
    obtain ⟨u, uP, uN, ug, r⟩ := FramedDeformation.RadicalDecomposition.decP inj lt mx hg
    have e : π g y = π u⁻¹ y := by
      conv_lhs => rw [← inv_mul_cancel_left u g, pi_mul, h _ ug]
    refine ⟨u⁻¹, Subgroup.mem_inf.2 ⟨inv_mem uP, inv_mem uN⟩, e, r.imp (fun k => inv_mem k) fun ⟨L, LP, Lm⟩ => ⟨_, Lm, ?_⟩⟩
    rw [e, ← pi_mul, pi_mul (AutomorphicTensorProduct.ParahoricSubgroups.pw v (Equiv.swap a a0) * u⁻¹) L y, h L LP]
  have cp : IsCompact (PP v (μ ∘ Equiv.swap a a0) : Set (GLv ι v)) := isCompact_proPRadical₂
  refine ⟨ej hs cp y, fun e => y0 ?_, ej_mem_fx _ _ _, cv_mono inf_le_right (ej_sub_mem_cv_of_orbit_subset hs cp inf_le_left y fun j hj => ?_)⟩
  · refine FramedDeformation.RadicalFixedVectorTranslation.eq_zero_of_orbit_fixed_or_mem_coinvariantKernel hs cp (FramedDeformation.RadicalFixedVectorTranslation.pw_apply_mem_fx_proPRadical _ h) ((ej_eq_zero_iff_mem_cv _ _).1 e) fun g hg => ?_
    obtain ⟨u, hu, e1, r⟩ := key g hg
    rcases r with k | ⟨m, hm, e2⟩
    · exact .inl (by rw [e1, h _ k])
    · right; rw [e2]; exact action_mem_coinvariantsKer_of_conj (fun x hx => conj_mem_proPRadical₃ hm hx) ((ej_eq_zero_iff_mem_cv _ _).1 e)
  · obtain ⟨u, hu, e1, -⟩ := key j hj; exact ⟨u, hu, e1⟩

theorem exists_proPRadical_fixed_minimal_index (hs : Smooth π) (a0 : ι) (N : ℕ) : ∀ μ : ι → ℤ, Function.Injective μ →
    (Finset.univ.filter fun b => μ b < μ a0).card = N →
    ∀ y ∈ fx π (PP v μ), y ≠ 0 → ∃ μ' y', Function.Injective μ' ∧ (∀ b, μ' a0 ≤ μ' b) ∧ y' ≠ 0 ∧ y' ∈ fx π (PP v μ') ∧
      y' - y ∈ cv π (AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro μ inj c y h y0
  rcases (Finset.univ.filter fun b => μ b < μ a0).eq_empty_or_nonempty with e | e
  · exact ⟨μ, y, inj, fun b => not_lt.1 fun k => by simpa using e.le (by simpa using k : b ∈ _), y0, h, by simp⟩
  obtain ⟨a, ha, mx⟩ := Finset.exists_max_image _ μ e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha mx
  obtain ⟨y1, b1, b2, b3⟩ := exists_proPRadical_fixed_swap hs inj ha mx h y0
  obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := ih _ (by
    rw [← c, Finset.card_equiv (Equiv.swap a a0) (t := Finset.univ.filter fun b => μ b < μ a) (by simp)]
    exact Finset.card_lt_card ⟨fun b => by simp; omega, fun k => by simpa using k (by simpa using ha : a ∈ _)⟩)
    _ (inj.comp (Equiv.swap a a0).injective) rfl y1 b2 b1
  exact ⟨μ', y', d1, d2, d3, d4, by simpa using add_mem d5 b3⟩

theorem N0_le {a0 : ι} (inj : Function.Injective μ) (d2 : ∀ b, μ a0 ≤ μ b) : AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0 ≤ PP v μ := fun u hu =>
  ⟨hu.2, fun b c l => by
    by_cases k : AutomorphicTensorProduct.ParahoricSubgroups.n0 a0 b ≤ AutomorphicTensorProduct.ParahoricSubgroups.n0 a0 c
    · rw [Matrix.sub_apply, mem_unipotentRadicalGL.1 hu.1 b c k, sub_self, norm_zero]; exact (inv_residueCard_pos₂ v).le
    exfalso
    by_cases hc : c = a0
    · by_cases hb : b = a0
      · exact k (by rw [hb, hc])
      · rw [hc] at l; exact hb (inj (le_antisymm l (d2 b)))
    · exact k (by simp only [AutomorphicTensorProduct.ParahoricSubgroups.n0, if_neg hc]; split_ifs <;> omega)⟩
end FramedDeformation.RadicalWeightMoves
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open FramedDeformation.ParahoricProPRadical (PP mem_proPRadical isCompact_proPRadical₂ conj_mem_proPRadical₃ proPRadical_le_integralGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.RadicalJacquetInjectivity
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv ι v) V}

theorem torus_conj_mem_radical {a0 : ι} (inj : Function.Injective μ) (d2 : ∀ b, μ a0 ≤ μ b) {B : ℤ} (hB : ∀ b, μ b < B + 1)
    {g : GLv ι v} (hg : g ∈ PP v (Function.update μ a0 (B + 1))) :
    tG v (-AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) * g * (tG v (-AutomorphicTensorProduct.ParahoricSubgroups.n0 a0))⁻¹ ∈ PP v μ := by
  have q1 := one_lt_residueCard₇ v
  have I := (mem_integralGLSubgroup.1 hg.1).1
  have hJ := FramedDeformation.ParahoricProPRadical.proPRadical_le_parahoric hg
  refine ⟨AutomorphicTensorProduct.ParahoricSubgroups.tK hg.1 fun a b => ?_, fun a b l => ?_⟩
  · simp only [Pi.neg_apply, AutomorphicTensorProduct.ParahoricSubgroups.n0]; split_ifs with e1 e2 e2
    · simpa using I a b
    · simpa using mul_le_one₀ (inv_le_one_of_one_le₀ q1.le) (norm_nonneg _) (I a b)
    · have := (norm_lt_one_iff _).1 (hJ.2 a b (by simp [e1, e2, hB]))
      simpa using (mul_le_mul_of_nonneg_left this (residueCard_pos₃ v).le).trans_eq (mul_inv_cancel₀ (residueCard_ne_zero₄ v))
    · simpa using I a b
  by_cases e : a = b
  · rw [← e]
    have := hg.2 a a le_rfl
    rw [Matrix.sub_apply, uniformizerTorus_conj_val, Cj, of_apply, sub_self, zpow_zero, Units.val_one, one_mul]
    simpa using this
  rw [Matrix.sub_apply, one_apply_ne e, sub_zero, AutomorphicTensorProduct.ParahoricSubgroups.nt]
  by_cases ha : a = a0
  · have hb : b ≠ a0 := fun h => e (ha.trans h.symm)
    simp only [Pi.neg_apply, AutomorphicTensorProduct.ParahoricSubgroups.n0, if_pos ha, if_neg hb]
    simpa using mul_le_mul_of_nonneg_left (I a b) (inv_residueCard_pos₂ v).le
  have hb : b ≠ a0 := fun h => ha (inj (le_antisymm (h ▸ l) (h ▸ d2 a)))
  simp only [Pi.neg_apply, AutomorphicTensorProduct.ParahoricSubgroups.n0, if_neg ha, if_neg hb]
  have := hg.2 a b (by simp [ha, hb, l])
  rw [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
  simpa using this

theorem proPRadical_fixed_eq_zero_of_pow_mem (hs : Smooth π) (a0 : ι) (k : ℕ) : ∀ μ : ι → ℤ, Function.Injective μ → ∀ y ∈ fx π (PP v μ),
    π (tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) ^ k) y ∈ cv π (AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0) → y = 0 := by
  have q1 := one_lt_residueCard₇ v
  have ct : ∀ u ∈ AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0, tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) * u * (tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0))⁻¹ ∈ AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0 := fun u hu =>
    ⟨par_norm (tG_mem_levGL (ν := AutomorphicTensorProduct.ParahoricSubgroups.n0 a0)).1 hu.1, AutomorphicTensorProduct.ParahoricSubgroups.tK hu.2 fun a b => by
      have := (mem_integralGLSubgroup.1 hu.2).1 a b
      rcases lt_or_ge (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0 a) (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0 b) with l | l
      · rw [rad_le_par hu.1 a b l]; simp
      · exact mul_le_one₀ (zpow_le_one_of_nonpos₀ q1.le (by omega)) (norm_nonneg _) this⟩
  have ck : ∀ k : ℕ, ∀ z ∈ cv π (AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0), π (tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) ^ k) z ∈ cv π (AutomorphicTensorProduct.ParahoricSubgroups.N0 v a0) :=
    fun k z hz => by
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ', pi_mul]; exact action_mem_coinvariantsKer_of_conj ct ih
  induction k with
  | zero =>
    intro μ inj y h c
    by_contra y0
    obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := FramedDeformation.RadicalWeightMoves.exists_proPRadical_fixed_minimal_index hs a0 _ μ inj rfl y h y0
    exact d3 (eq_zero_of_fixed_of_mem_coinvariantsKer hs isCompact_proPRadical₂ d4 (cv_mono (FramedDeformation.RadicalWeightMoves.N0_le d1 d2) (by simpa using add_mem d5 c)))
  | succ k ih =>
    intro μ inj y h c
    by_contra y0
    obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := FramedDeformation.RadicalWeightMoves.exists_proPRadical_fixed_minimal_index hs a0 _ μ inj rfl y h y0
    obtain ⟨B, hB⟩ := (Set.finite_range μ').bddAbove
    have hB : ∀ b, μ' b < B + 1 := fun b => Int.lt_add_one_iff.2 (hB ⟨b, rfl⟩)
    refine d3 (pi_eq_zero.1 (ih (Function.update μ' a0 (B + 1)) (fun a b e => ?_) (π (tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0)) y')
      (fun g hg => ?_) ?_))
    · simp only [Function.update_apply] at e; split_ifs at e with e1 e2 e2
      exacts [e1.trans e2.symm, absurd e (hB b).ne', absurd e (hB a).ne, d1 e]
    · rw [← pi_mul, show g * tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) = tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) *
          (tG v (-AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) * g * (tG v (-AutomorphicTensorProduct.ParahoricSubgroups.n0 a0))⁻¹) by rw [tG_map_neg]; group, pi_mul,
        d4 _ (torus_conj_mem_radical d1 d2 hB hg)]
    · rw [← pi_mul, ← pow_succ]
      simpa using add_mem (ck (k + 1) _ d5) c

theorem proPRadical_fixed_jacquet_injective (hs : Smooth π) (a0 : ι) (i : Function.Injective μ) {y} (h : y ∈ fx π (PP v μ))
    (c : y ∈ cv π (unipotentRadicalGL (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) (Fv F v))) : y = 0 := by
  obtain ⟨J, j1, j2, j3⟩ := ((glD v ι).exh (μ := AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) trivial).cv c
  obtain ⟨k, hk⟩ := (glD v ι).shrink j2 j1 one_pos
  refine proPRadical_fixed_eq_zero_of_pow_mem hs a0 k μ i y h (action_mem_coinvariantsKer_of_conj (fun u hu => ?_) j3)
  have := hk _ trivial ((glD v ι).gap_nsmul _ k) u hu
  rw [(glD v ι).t_nsmul trivial, show (glD v ι).t (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) = tG v (AutomorphicTensorProduct.ParahoricSubgroups.n0 a0) from (glD v ι).φ_t trivial]
    at this
  exact ⟨par_norm (pow_mem (tG_mem_levGL (ν := AutomorphicTensorProduct.ParahoricSubgroups.n0 a0)).1 k) (j1 hu), principalCongruenceSubgroupGL_le₄ 1 this⟩
end FramedDeformation.RadicalJacquetInjectivity
end
end
section
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Lc PiTensorProduct
open FramedDeformation.ParahoricProPRadical (PP mem_proPRadical isCompact_proPRadical₂ conj_mem_proPRadical₃ proPRadical_le_integralGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.RadicalLeviFactorization
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}

theorem dg1 (inj : Function.Injective μ) {j : GLv ι v} (hj : j ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v μ) (a : ι) : ‖j.val a a‖ = 1 := by
  have hi := inv_mem hj
  have E : ((j⁻¹).val * j.val) a a = 1 := by rw [Units.inv_mul]; simp
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at E
  have S : ‖∑ c ∈ Finset.univ.erase a, (j⁻¹).val a c * j.val c a‖ ≤ (qv v)⁻¹ := by
    refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun c hc => ?_
    have ca : c ≠ a := Finset.ne_of_mem_erase hc
    rw [norm_mul]
    rcases lt_trichotomy (μ a) (μ c) with l | l | l
    · exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 hj.1).1 c a)).trans
        ((norm_lt_one_iff _).1 (hi.2 a c l))
    · exact absurd (inj l).symm ca
    · exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integralGLSubgroup.1 hi.1).1 a c)).trans
        ((norm_lt_one_iff _).1 (hj.2 c a l))
  have P : ‖(j⁻¹).val a a * j.val a a - 1‖ ≤ (qv v)⁻¹ := by
    rw [show (j⁻¹).val a a * j.val a a - 1 = -∑ c ∈ Finset.univ.erase a, (j⁻¹).val a c * j.val c a by
      linear_combination E, norm_neg]
    exact S
  have k := FramedDeformation.RadicalCosetMatrices.n1 P
  rw [norm_mul] at k
  have h1 := (mem_integralGLSubgroup.1 hi.1).1 a a
  have h2 := (mem_integralGLSubgroup.1 hj.1).1 a a
  nlinarith [norm_nonneg ((j⁻¹).val a a), norm_nonneg (j.val a a)]

theorem iwahori_eq_diagonal_mul_proP {j : GLv (Fin n) v} (hj : j ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n)) :
    ∃ u : Fin n → (Fv F v)ˣ, dg u ∈ IntegralGLSubgroup v (Fin n) ∧ ∃ j' ∈ PP v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n), j = dg u * j' := by
  have d1 := dg1 AutomorphicTensorProduct.ParahoricSubgroups.m0_inj hj
  have ne : ∀ i, j.val i i ≠ 0 := fun i e => by simpa [e] using d1 i
  let u : Fin n → (Fv F v)ˣ := fun i => Units.mk0 _ (ne i)
  have uK : dg u ∈ IntegralGLSubgroup v (Fin n) := diagonal_mem_integralGL_iff.2 fun i => d1 i
  refine ⟨u, uK, (dg u)⁻¹ * j, ⟨mul_mem (inv_mem uK) hj.1, fun a b l => ?_⟩, by group⟩
  rw [← diagonalGL_inv₃, Units.val_mul, diagonalGL_val, Matrix.sub_apply, diagonal_mul]
  by_cases e : a = b
  · subst e; simp [u, ne a, (inv_residueCard_pos₂ v).le]
  · rw [one_apply_ne e, sub_zero, norm_mul]
    have : ‖(u⁻¹ a).val‖ = 1 := by simp [u, d1 a]
    rw [this, one_mul]
    exact (norm_lt_one_iff _).1 (hj.2 a b (lt_of_le_of_ne l fun k => e (AutomorphicTensorProduct.ParahoricSubgroups.m0_inj k)))

theorem conj_diagonal_mem_parabolic (s : Fin n ≃ Fin n) (u : Fin n → (Fv F v)ˣ) :
    AutomorphicTensorProduct.ParahoricSubgroups.pw v s * dg u * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ ∈ weightParabolicGL v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n) := fun a b l => by
  rw [FramedDeformation.RadicalFixedVectorTranslation.conj_entry, diagonalGL_val, diagonal_apply_ne]
  intro k; rw [s.injective k] at l; exact lt_irrefl _ l

theorem levi_mem_proPRadical₂ {κ : Fin n → ℤ} {β : Blocks n} {l : ∀ i, GLv (β.B i) v} (h : ∀ i, l i ∈ PP v fun a : β.B i => κ a.1) :
    β.levi l ∈ PP v κ := by
  refine ⟨(AutomorphicTensorProduct.ParahoricSubgroups.levi_mem_parahoricSubgroup (fun i => FramedDeformation.ParahoricProPRadical.proPRadical_le_parahoric (h i))).1, fun a b e => ?_⟩
  rw [Matrix.sub_apply]
  simp only [Blocks.levi_val, Blocks.leviMatrix]
  split_ifs with k
  · have := (h _).2 ⟨a, rfl⟩ ⟨b, k⟩ e
    rw [Matrix.sub_apply] at this
    convert this using 3
    simp [Matrix.one_apply, Subtype.ext_iff]
  · rw [one_apply_ne (fun h => k (by rw [h])), sub_zero, norm_zero]; exact (inv_residueCard_pos₂ v).le
end FramedDeformation.RadicalLeviFactorization
end
end
section
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Lc PiTensorProduct
open FramedDeformation.ParahoricProPRadical (PP mem_proPRadical isCompact_proPRadical₂ conj_mem_proPRadical₃ proPRadical_le_integralGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.RadicalMackeyTheory
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ}

theorem fixes_radical_of_fixes_induced (h : Fixes (AutomorphicTensorProduct.ParahoricSubgroups.IR β π z) (PP v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n))) :
    ∃ s : Fin n ≃ Fin n, ∀ i, Fixes (π i) (PP v fun a : β.B i => AutomorphicTensorProduct.ParahoricSubgroups.m0 n (s a.1)) := by
  obtain ⟨f, f0, hf⟩ := h
  obtain ⟨x, hx⟩ := not_forall.1 fun e => f0 (Subtype.ext (funext e))
  obtain ⟨p, hp, s, j, hj, rfl⟩ := AutomorphicTensorProduct.ParahoricSubgroups.borel_weyl_iwahori_decomposition x
  obtain ⟨u, uK, j', hj', rfl⟩ := FramedDeformation.RadicalLeviFactorization.iwahori_eq_diagonal_mul_proP hj
  have hp' := mul_mem hp (FramedDeformation.RadicalLeviFactorization.conj_diagonal_mem_parabolic (v := v) s u)
  obtain ⟨l, e⟩ := β.exists_hasLeviComponent (p := p * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * dg u * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹)) fun a b k =>
    hp' a b (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using β.mono.reflect_lt k)
  have e1 : f.1 (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * j') = f.1 (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) :=
    congrFun (congrArg Subtype.val (hf j' hj')) (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)
  rw [show p * AutomorphicTensorProduct.ParahoricSubgroups.pw v s * (dg u * j') =
      p * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * dg u * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * j') by group,
    (mem_I.1 f.2).2 l _ _ e, e1] at hx
  refine ⟨s, AutomorphicTensorProduct.ParahoricSubgroups.fixes_of_act_fixed_ne_zero (z := z) (fun _ => proPRadical_le_integralGL) (y := f.1 (AutomorphicTensorProduct.ParahoricSubgroups.pw v s))
    (fun k => hx (by rw [k, map_zero]; rfl)) fun l hl => ?_⟩
  have := congrFun (congrArg Subtype.val (FramedDeformation.RadicalFixedVectorTranslation.pw_apply_mem_fx_proPRadical (π := (AutomorphicTensorProduct.ParahoricSubgroups.IR β π z).π) s hf _
    (FramedDeformation.RadicalLeviFactorization.levi_mem_proPRadical₂ (κ := AutomorphicTensorProduct.ParahoricSubgroups.m0 n ∘ s) hl))) 1
  rw [← (mem_I.1 f.2).2 l _ _ (β.hasLeviComponent_levi l)]
  have : f.1 (1 * β.levi l * AutomorphicTensorProduct.ParahoricSubgroups.pw v s) = f.1 (1 * AutomorphicTensorProduct.ParahoricSubgroups.pw v s) := this
  simpa using this
end FramedDeformation.RadicalMackeyTheory
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.Jac hiding act
open SymplecticTransfer.LB AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc PiTensorProduct
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq dm_class_eq_card Dat ClassEmbedsInProduct)
open FramedDeformation.ParahoricProPRadical (PP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FramedDeformation.RadicalFixedCuspidal
variable {x : Pt} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem rx_mem_proPRadical₂ (e : ι' ≃ ι) {μ : ι → ℤ} {g : GLv ι' x.v} (h : g ∈ PP x.v (μ ∘ e)) : rx e g ∈ PP x.v μ :=
  ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => (mem_integralGLSubgroup.1 h.1).1 _ _, by rw [det_reindexGL₂, norm_det_integralGLSubgroup h.1]⟩, fun a b l => by
    have := h.2 (e.symm a) (e.symm b) (by simpa using l)
    rw [Matrix.sub_apply, reindexGL_val₅]; rw [Matrix.sub_apply] at this
    simpa [one_apply] using this⟩

theorem fixes_proPRadical_of_class_eq {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} {μ : ι' → ℤ} (e : cl ρ = cl ρ')
    (h : Fixes ρ' (PP x.v μ)) : ∃ e : ι ≃ ι', Fixes ρ (PP x.v (μ ∘ e)) := by
  obtain ⟨e, i⟩ := cl_eq.1 e.symm
  obtain ⟨y, a, b⟩ := h
  exact ⟨e, AutomorphicTensorProduct.ParahoricSubgroups.fix_iso i ⟨y, a, fun k hk => b _ (rx_mem_proPRadical₂ e hk)⟩⟩

theorem cuspidal_size_eq_one_of_fixes_proPRadical {ρ : Rp (GLv ι x.v)} {μ : ι → ℤ} (i : Function.Injective μ) (c : Cu (cl ρ))
    (h : Fixes ρ (PP x.v μ)) : dm (cl ρ) = 1 := by
  obtain ⟨m, σ, sc, e⟩ := c
  obtain ⟨s, y, y0, hy⟩ := fixes_proPRadical_of_class_eq e h
  rw [← e, dm_class_eq_card sc.2.1, Fintype.card_fin]
  by_contra m1
  have := sc.1
  have k := sc.2.2 ⟨m - 2, by omega⟩ ⟨⟨m - 1, by omega⟩, by simp [Fin.lt_def]; omega⟩ y
  refine y0 (FramedDeformation.RadicalJacquetInjectivity.proPRadical_fixed_jacquet_injective sc.2.1.1 ⟨m - 1, by omega⟩ (i.comp s.injective) hy ?_)
  rwa [show AutomorphicTensorProduct.ParahoricSubgroups.n0 (⟨m - 1, by omega⟩ : Fin m) = fun a => if a ≤ ⟨m - 2, by omega⟩ then 1 else 0 from
    funext fun a => by
      have := a.2
      simp only [AutomorphicTensorProduct.ParahoricSubgroups.n0, Fin.ext_iff, Fin.le_def]; split_ifs <;> first | rfl | omega]
end FramedDeformation.RadicalFixedCuspidal

theorem FramedDeformation.GlDSt.suppOne_holds : FramedDeformation.GlDSt.T.SuppOne := by
  intro x n ρ g ⟨y, y0, hy⟩ a ha
  have f : Fixes ρ (PP x.v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n)) := ⟨y, y0, fun k hk => hy k ⟨FramedDeformation.ParahoricProPRadical.proPRadical_le_parahoric hk, fun i =>
    (norm_lt_one_iff _).2 (by simpa using hk.2 i i le_rfl)⟩⟩
  have d : dm (cl ρ) = n := (dm_class_eq_card g).trans (Fintype.card_fin n)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    rw [LocalHarmonicAnalysis.LinkedSegments.supp] at ha
    split_ifs at ha with h
    · have D := LocalHarmonicAnalysis.LinkedSegments.ClassProductRelation.dim h.choose_spec.2
      have m := Multiset.mem_coe.1 ha
      have p := D.2 a m
      have : dm a ≤ (h.choose.map dm).sum := List.le_sum_of_mem (List.mem_map_of_mem m)
      omega
    · simp at ha
  obtain ⟨M, cu, el⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  rw [el.sq.supp_eq_of_subquotient_supercuspidal cu] at ha
  have D := el.dim
  obtain ⟨β, π, c⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat D.2 (D.1.symm.trans d)
  obtain ⟨s, hs⟩ := FramedDeformation.RadicalMackeyTheory.fixes_radical_of_fixes_induced (AutomorphicTensorProduct.ParahoricSubgroups.fix_emb (el.any g c) f)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (c.2 ▸ Multiset.mem_coe.1 ha)
  exact FramedDeformation.RadicalFixedCuspidal.cuspidal_size_eq_one_of_fixes_proPRadical (fun a b e => Subtype.ext (s.injective (AutomorphicTensorProduct.ParahoricSubgroups.m0_inj e))) (cu _ (c.mem i)) (hs i)

end
end
