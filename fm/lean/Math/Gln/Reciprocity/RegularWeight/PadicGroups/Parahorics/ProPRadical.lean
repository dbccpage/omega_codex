import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL AutomorphicTensorProduct.ParahoricSubgroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.ParahoricRadical
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}

def IsParahoricRadicalMatrix (μ : ι → ℤ) (X : Matrix ι ι (Fv F v)) : Prop := IsIntegralMatrix₃ v X ∧ ∀ a b, μ a ≤ μ b → ‖X a b‖ < 1
theorem add_lt {x y : Fv F v} (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt a b)
theorem IsParahoricRadicalMatrix.add {X Y : Matrix ι ι (Fv F v)} (a : IsParahoricRadicalMatrix μ X) (b : IsParahoricRadicalMatrix μ Y) : IsParahoricRadicalMatrix μ (X + Y) :=
  ⟨a.1.add b.1, fun i j e => add_lt (a.2 i j e) (b.2 i j e)⟩
theorem IsParahoricRadicalMatrix.neg {X : Matrix ι ι (Fv F v)} (a : IsParahoricRadicalMatrix μ X) : IsParahoricRadicalMatrix μ (-X) :=
  ⟨a.1.neg, fun i j e => by simpa using a.2 i j e⟩
theorem IsParahoricRadicalMatrix.lmul {j : GLv ι v} {X : Matrix ι ι (Fv F v)} (a : j ∈ ParahoricSubgroup₂ v μ) (b : IsParahoricRadicalMatrix μ X) : IsParahoricRadicalMatrix μ (j.val * X) := by
  have a1 := (mem_integralGLSubgroup.1 a.1).1
  refine ⟨fun i k => by simpa using norm_mul_entry_le_nonarchimedean zero_le_one zero_le_one a1 b.1 i k, fun i l e => ?_⟩
  rw [SymplecticTransfer.norm_lt_one_iff, mul_apply]
  refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun k _ => ?_
  rw [norm_mul]
  rcases lt_or_ge (μ i) (μ k) with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _) (b.1 _ _)).trans ((SymplecticTransfer.norm_lt_one_iff _).1 (a.2 _ _ h))
  · exact (mul_le_of_le_one_left (norm_nonneg _) (a1 _ _)).trans ((SymplecticTransfer.norm_lt_one_iff _).1 (b.2 _ _ (h.trans e)))
theorem IsParahoricRadicalMatrix.rmul {j : GLv ι v} {X : Matrix ι ι (Fv F v)} (a : j ∈ ParahoricSubgroup₂ v μ) (b : IsParahoricRadicalMatrix μ X) : IsParahoricRadicalMatrix μ (X * j.val) := by
  have a1 := (mem_integralGLSubgroup.1 a.1).1
  refine ⟨fun i k => by simpa using norm_mul_entry_le_nonarchimedean zero_le_one zero_le_one b.1 a1 i k, fun i l e => ?_⟩
  rw [SymplecticTransfer.norm_lt_one_iff, mul_apply]
  refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun k _ => ?_
  rw [norm_mul]
  rcases lt_or_ge (μ k) (μ l) with h | h
  · exact (mul_le_of_le_one_left (norm_nonneg _) (b.1 _ _)).trans ((SymplecticTransfer.norm_lt_one_iff _).1 (a.2 _ _ h))
  · exact (mul_le_of_le_one_right (norm_nonneg _) (a1 _ _)).trans ((SymplecticTransfer.norm_lt_one_iff _).1 (b.2 _ _ (e.trans h)))
theorem mem_parahoric_of_radical_sub_one {g : GLv ι v} (k : g ∈ IntegralGLSubgroup v ι) (h : IsParahoricRadicalMatrix μ (g.val - 1)) : g ∈ ParahoricSubgroup₂ v μ := ⟨k, fun a b e => by
  have := h.2 a b e.le
  rwa [Matrix.sub_apply, one_apply_ne (fun h => by simp [h] at e), sub_zero] at this⟩
theorem int_sub {g : GLv ι v} (k : g ∈ IntegralGLSubgroup v ι) : IsIntegralMatrix₃ v (g.val - 1) := by
  rw [sub_eq_add_neg]; exact (mem_integralGLSubgroup.1 k).1.add IsIntegralMatrix₃.one.neg
variable (v) in
def ParahoricProPRadical₂ (μ : ι → ℤ) : Subgroup (GLv ι v) where
  carrier := {g | g ∈ IntegralGLSubgroup v ι ∧ IsParahoricRadicalMatrix μ (g.val - 1)}
  one_mem' := ⟨one_mem _, by simpa using ⟨fun a b => by simp, fun a b _ => by simp⟩⟩
  mul_mem' := fun {g h} a b => ⟨mul_mem a.1 b.1, by
    have := (a.2.rmul (mem_parahoric_of_radical_sub_one b.1 b.2)).add b.2
    rwa [sub_mul, one_mul, sub_add_sub_cancel] at this⟩
  inv_mem' := fun {g} a => ⟨inv_mem a.1, by
    have := (a.2.lmul (inv_mem (mem_parahoric_of_radical_sub_one a.1 a.2))).neg
    rwa [mul_sub, Units.inv_mul, mul_one, neg_sub] at this⟩
theorem mem_parahoricProPRadical {g : GLv ι v} : g ∈ ParahoricProPRadical₂ v μ ↔ g ∈ IntegralGLSubgroup v ι ∧ ∀ a b, μ a ≤ μ b → ‖(g.val - 1) a b‖ < 1 :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, int_sub h.1, h.2⟩⟩
theorem parahoricProPRadical_le_parahoric : ParahoricProPRadical₂ v μ ≤ ParahoricSubgroup₂ v μ := fun _ h => mem_parahoric_of_radical_sub_one h.1 h.2
theorem norm_diag_sub_one_lt_of_mem_proPRadical {g : GLv ι v} (h : g ∈ ParahoricProPRadical₂ v μ) (a) : ‖g.val a a - 1‖ < 1 := by simpa using h.2.2 a a le_rfl
theorem mem_proPRadical_of_norm_diag_sub_one_lt (i : Function.Injective μ) {g : GLv ι v} (h : g ∈ ParahoricSubgroup₂ v μ) (d : ∀ a, ‖g.val a a - 1‖ < 1) : g ∈ ParahoricProPRadical₂ v μ :=
  mem_parahoricProPRadical.2 ⟨h.1, fun a b e => by
    rcases e.lt_or_eq with e | e
    · rw [Matrix.sub_apply, one_apply_ne (fun h => by simp [h] at e), sub_zero]; exact h.2 a b e
    · obtain rfl := i e; simpa using d a⟩
theorem conj_mem_proPRadical {j g : GLv ι v} (a : j ∈ ParahoricSubgroup₂ v μ) (h : g ∈ ParahoricProPRadical₂ v μ) : j * g * j⁻¹ ∈ ParahoricProPRadical₂ v μ :=
  ⟨mul_mem (mul_mem a.1 h.1) (inv_mem a.1), by
    have := (h.2.lmul a).rmul (inv_mem a)
    rwa [mul_sub, sub_mul, mul_one, Units.mul_inv] at this⟩
theorem c_le' : PrincipalCongruenceSubgroupGL v ι 1 ≤ ParahoricProPRadical₂ v μ := fun g h => mem_parahoricProPRadical.2 ⟨principalCongruenceSubgroupGL_le₄ 1 h, fun a b _ => by
  have := h.1 a b
  rw [pow_one] at this
  exact (SymplecticTransfer.norm_lt_one_iff _).2 this⟩
theorem isOpen_proPRadical : IsOpen (ParahoricProPRadical₂ v μ : Set (GLv ι v)) := Subgroup.isOpen_mono c_le' (principalCongruenceSubgroupGL_open 1)
theorem isCompact_proPRadical : IsCompact (ParahoricProPRadical₂ v μ : Set (GLv ι v)) :=
  integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_proPRadical) fun _ h => h.1
theorem norm_one_of {x : Fv F v} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)
  rw [sub_add_cancel] at this
  rw [this, norm_one, max_eq_right h.le]
theorem conj_val (s : ι ≃ ι) (g : GLv ι v) (a b) : ((pw v s)⁻¹ * g * pw v s).val (s a) (s b) = g.val a b := by
  rw [← mul_permMatrix_inv_apply₂, ← permMatrix_mul_apply₅]; group
theorem pw_inv_conj_mem_proPRadical (s : ι ≃ ι) {g : GLv ι v} (h : g ∈ ParahoricProPRadical₂ v (μ ∘ s)) : (pw v s)⁻¹ * g * pw v s ∈ ParahoricProPRadical₂ v μ :=
  mem_parahoricProPRadical.2 ⟨mul_mem (mul_mem (inv_mem (pw_mem_integralGL s)) h.1) (pw_mem_integralGL s), fun a b e => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    have := h.2.2 a b e
    rw [Matrix.sub_apply] at this ⊢
    rw [conj_val]; simpa [one_apply] using this⟩
theorem pw_mem_fx_parahoricProPRadical {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv ι v) V} (s : ι ≃ ι) {y}
    (h : y ∈ fx π (ParahoricProPRadical₂ v μ)) : π (pw v s) y ∈ fx π (ParahoricProPRadical₂ v (μ ∘ s)) := fun g hg => by
  rw [← pi_mul, show g * pw v s = pw v s * ((pw v s)⁻¹ * g * pw v s) by group, pi_mul, h _ (pw_inv_conj_mem_proPRadical s hg)]
theorem exists_mem_proPRadical_eq_one_sub (N : Matrix ι ι (Fv F v)) (h : N * N = 0) (h1 : IsIntegralMatrix₃ v N) (h2 : ∀ a b, μ a ≤ μ b → ‖N a b‖ < 1) :
    ∃ a ∈ ParahoricProPRadical₂ v μ, a.val = 1 - N := by
  obtain ⟨a, ha, e⟩ := uni (μ := μ) N h h1 fun a b e => h2 a b e.le
  exact ⟨a, mem_parahoricProPRadical.2 ⟨ha.1, fun c d l => by simpa [e] using h2 c d l⟩, e⟩
theorem diag_unit (i : Function.Injective μ) {j : GLv ι v} (h : j ∈ ParahoricSubgroup₂ v μ) (a) : ‖j.val a a‖ = 1 := by
  refine ((mem_integralGLSubgroup.1 h.1).1 a a).eq_of_not_lt fun l => ?_
  have h' := inv_mem h
  have e : (j.val * (j⁻¹).val) a a = 1 := by rw [Units.mul_inv, one_apply_eq]
  have : ‖(j.val * (j⁻¹).val) a a‖ < 1 := by
    rw [SymplecticTransfer.norm_lt_one_iff, mul_apply]
    refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun k _ => ?_
    rw [norm_mul]
    rcases lt_trichotomy (μ a) (μ k) with t | t | t
    · exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 h.1).2 _ _)).trans ((SymplecticTransfer.norm_lt_one_iff _).1 (h.2 _ _ t))
    · obtain rfl := i t
      exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 h.1).2 _ _)).trans ((SymplecticTransfer.norm_lt_one_iff _).1 l)
    · exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integralGLSubgroup.1 h.1).1 _ _)).trans ((SymplecticTransfer.norm_lt_one_iff _).1 (h'.2 _ _ t))
  rw [e] at this; simp at this
theorem split_diag (i : Function.Injective μ) {j : GLv ι v} (h : j ∈ ParahoricSubgroup₂ v μ) :
    ∃ d : GLv ι v, (∀ a b, a ≠ b → d.val a b = 0) ∧ d⁻¹ * j ∈ ParahoricProPRadical₂ v μ := by
  have u := diag_unit i h
  have z : ∀ a, j.val a a ≠ 0 := fun a e => by simpa [e] using u a
  let d : GLv ι v := ⟨diagonal fun a => j.val a a, diagonal fun a => (j.val a a)⁻¹, by simp [z], by simp [z]⟩
  have e : ∀ a b, (d⁻¹ * j).val a b = (j.val a a)⁻¹ * j.val a b := fun a b => by
    show (diagonal (fun a => (j.val a a)⁻¹) * j.val) a b = _
    rw [diagonal_mul]
  have dK : d ∈ IntegralGLSubgroup v ι := mem_integralGLSubgroup.2 ⟨fun a b => by
    show ‖diagonal (fun a => j.val a a) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs <;> simp [u], fun a b => by
    show ‖diagonal (fun a => (j.val a a)⁻¹) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs <;> simp [u]⟩
  refine ⟨d, fun a b l => diagonal_apply_ne _ l, mem_proPRadical_of_norm_diag_sub_one_lt i ⟨mul_mem (inv_mem dK) h.1, fun a b l => ?_⟩ fun a => ?_⟩
  · rw [e, norm_mul, norm_inv, u]; simpa using h.2 a b l
  · rw [e]; simp [z]
theorem bruhat_proPIwahori_decomposition (x : GLv (Fin n) v) : ∃ p ∈ weightParabolicGL v (m0 n), ∃ s, ∃ j ∈ ParahoricProPRadical₂ v (m0 n), x = p * pw v s * j := by
  obtain ⟨p, hp, s, j, hj, rfl⟩ := borel_weyl_iwahori_decomposition x
  obtain ⟨d, h1, h2⟩ := split_diag m0_inj hj
  refine ⟨p * (pw v s * d * (pw v s)⁻¹), mul_mem hp fun a b l => ?_, s, _, h2, by group⟩
  rw [mul_permMatrix_inv_apply₂, permMatrix_mul_apply₅]
  exact h1 _ _ fun e => by simp [s.injective e] at l
end WeightedShifting.ParahoricRadical
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL AutomorphicTensorProduct.ParahoricSubgroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.ProPAdjacentMoves
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open WeightedShifting.ParahoricRadical
theorem adj1 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : Representation ℂ G V} (hs : Smooth π)
    {I I' : Subgroup G} (hI : IsCompact (I : Set G)) (hI' : IsCompact (I' : Set G)) {y} (fy : y ∈ fx π I)
    (hc : y ∈ cv π I') (dec : ∀ g ∈ I', π g y = y ∨ π g y ∈ cv π I) : y = 0 := by
  classical
  let O := (orb_fin hs hI' y).toFinset
  have mO : ∀ z, z ∈ O ↔ ∃ g ∈ I', π g y = z := fun z => by simp [O]
  have st : ∀ g ∈ I', ∀ z ∈ O, π g z ∈ O := fun g hg z hz => by
    obtain ⟨h, a, rfl⟩ := (mO z).1 hz
    exact (mO _).2 ⟨_, mul_mem hg a, pi_mul _ _ _⟩
  have o : ∀ {A : Subgroup G}, y ∈ cv π A → ∀ g ∈ A, π g y ∈ cv π A := fun h g hg => by
    simpa using add_mem (action_sub_mem_coinvariantsKer hg y) h
  have S : ∑ z ∈ O, z = 0 := eq_zero_of_fixed_of_mem_coinvariantsKer hs hI' (fun g hg => by
    rw [map_sum]
    exact Finset.sum_nbij' (π g) (π g⁻¹) (st g hg) (st _ (inv_mem hg)) (fun _ _ => pi_inv _ _) (fun _ _ => pi_inv' _ _)
      fun _ _ => rfl) (Submodule.sum_mem _ fun z hz => by
    obtain ⟨h, a, rfl⟩ := (mO z).1 hz
    exact o hc h a)
  rw [← Finset.add_sum_erase _ _ ((mO y).2 ⟨1, one_mem _, by simp⟩)] at S
  refine eq_zero_of_fixed_of_mem_coinvariantsKer hs hI fy ?_
  rw [eq_neg_of_add_eq_zero_left S]
  refine neg_mem (Submodule.sum_mem _ fun z hz => ?_)
  obtain ⟨z1, z2⟩ := Finset.mem_erase.1 hz
  obtain ⟨h, a, rfl⟩ := (mO z).1 z2
  exact (dec h a).resolve_left z1
variable {π : Representation ℂ (GLv ι v) V} (hs : Smooth π)
include hs
theorem mv1' (inj : Function.Injective μ) {a a0 : ι} (lt : μ a < μ a0) (mx : ∀ b, μ b < μ a0 → μ b ≤ μ a) {y}
    (h : y ∈ fx π (ParahoricProPRadical₂ v μ)) (y0 : y ≠ 0) :
    ∃ y', y' ≠ 0 ∧ y' ∈ fx π (ParahoricProPRadical₂ v (μ ∘ Equiv.swap a a0)) ∧ y' - y ∈ cv π (N0 v a0) := by
  set s := Equiv.swap a a0
  let τ := Function.update μ a (μ a0)
  have ne : a ≠ a0 := fun e => by simp [e] at lt
  have ts : ∀ b, τ (s b) = τ b := fun b => by
    simp only [τ, s, Equiv.swap_apply_def]; split_ifs with e1 e2 <;> simp_all [ne.symm]
  have t1 : ∀ b c, τ b < τ c → μ b < μ c := fun b c => by
    simp only [τ, Function.update_apply]; split_ifs with e1 e2 e2 <;> intro k
    · omega
    · subst e1; omega
    · subst e2; exact (mx b k).lt_of_ne fun e => e1 (inj e)
    · exact k
  have cr : ∀ g ∈ ParahoricSubgroup₂ v τ, ‖g.val a a0‖ < 1 → g ∈ ParahoricSubgroup₂ v μ := fun g hg k => ⟨hg.1, fun b c l => by
    by_cases e : b = a ∧ c = a0
    · rw [e.1, e.2]; exact k
    refine hg.2 b c ?_
    simp only [τ, Function.update_apply]; split_ifs with e1 e2 e2
    · simp [e1, e2] at l
    · subst e1
      by_contra k
      have := mx c ((not_lt.1 k).lt_of_ne fun e' => e ⟨rfl, inj e'⟩); omega
    · subst e2; omega
    · exact l⟩
  have le : ParahoricSubgroup₂ v (μ ∘ s) ≤ ParahoricSubgroup₂ v τ := parahoricSubgroup_mono fun b c k => t1 _ _ (by rwa [ts, ts])
  have leμ : ParahoricSubgroup₂ v μ ≤ ParahoricSubgroup₂ v τ := parahoricSubgroup_mono fun b c k => t1 b c k
  have sP : pw v s ∈ ParahoricSubgroup₂ v τ := ⟨pw_mem_integralGL s, fun b c k => by
    have : s b ≠ c := fun e => by simp [← e, ts] at k
    show ‖(1 : Matrix ι ι (Fv F v)) (s b) c‖ < 1
    simp [one_apply_ne this]⟩
  have ss : pw v s * pw v s = 1 := Units.ext (Matrix.ext fun b c => by
    rw [permMatrix_mul_apply₅]; show (1 : Matrix ι ι (Fv F v)) (s (s b)) c = _
    rw [show s (s b) = b from Equiv.swap_apply_self _ _ _]; rfl)
  have ps : (pw v s)⁻¹ = pw v s := inv_eq_of_mul_eq_one_right ss
  have crU : ∀ g ∈ ParahoricProPRadical₂ v (μ ∘ s), ‖g.val a a0‖ < 1 → g ∈ ParahoricProPRadical₂ v μ := fun g hg k =>
    mem_proPRadical_of_norm_diag_sub_one_lt inj (cr g (le (parahoricProPRadical_le_parahoric hg)) k) (norm_diag_sub_one_lt_of_mem_proPRadical hg)
  have fs : ∀ g ∈ ParahoricProPRadical₂ v (μ ∘ s), ¬ ‖g.val a a0‖ < 1 → y ∈ cv π (ParahoricProPRadical₂ v (μ ∘ s)) → π g y ∈ cv π (ParahoricProPRadical₂ v μ) := fun g hg k hc => by
    have g1 : ‖g.val a a0‖ = 1 := le_antisymm ((mem_integralGLSubgroup.1 hg.1).1 _ _) (not_lt.1 k)
    have g0 : g.val a a0 ≠ 0 := fun e => by simp [e] at g1
    obtain ⟨b, hb, eb⟩ := exists_mem_proPRadical_eq_one_sub (v := v) (μ := μ) (single a0 a (g.val a a / g.val a a0))
      (single_mul_single_of_ne _ _ _ _ ne _) (fun c d => by
        rw [single_apply]; split_ifs
        · rw [norm_div, g1, div_one]; exact (mem_integralGLSubgroup.1 hg.1).1 _ _
        · simp) fun c d l => by
        rw [single_apply_of_ne]; · simp
        rintro ⟨rfl, rfl⟩; omega
    have e1 : (g * b).val a a = 0 := by
      rw [Units.val_mul, eb, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_single_apply_same,
        mul_div_cancel₀ _ g0, sub_self]
    have jm : g * b * pw v s ∈ ParahoricSubgroup₂ v μ := cr _ (mul_mem (mul_mem (le (parahoricProPRadical_le_parahoric hg)) (leμ (parahoricProPRadical_le_parahoric hb))) sP) (by
      rw [← ps, mul_permMatrix_inv_apply₂, show s a0 = a from Equiv.swap_apply_right _ _, e1]; simp)
    have := action_mem_coinvariantsKer_of_conj (B := ParahoricProPRadical₂ v μ) (g := g * b) (fun u hu => by
      have := conj_mem_proPRadical jm (pw_inv_conj_mem_proPRadical s hu)
      convert this using 1; group) hc
    rwa [pi_mul, h b hb] at this
  refine ⟨ej hs isCompact_proPRadical y, fun e => y0 (adj1 hs isCompact_proPRadical isCompact_proPRadical h ((ej_eq_zero_iff_mem_cv _ _).1 e) fun g hg => ?_), ej_mem_fx _ _ _,
    cv_mono inf_le_right (ej_sub_mem_cv_of_orbit_subset hs _ inf_le_left y fun j hj => ?_)⟩
  · by_cases k : ‖g.val a a0‖ < 1
    · exact .inl (h _ (crU g hg k))
    · exact .inr (fs g hg k ((ej_eq_zero_iff_mem_cv _ _).1 e))
  · have d1 := norm_one_of (norm_diag_sub_one_lt_of_mem_proPRadical hj a0)
    have k0 : j.val a0 a0 ≠ 0 := fun e => by simp [e] at d1
    obtain ⟨u, hu, e⟩ := exists_mem_proPRadical_eq_one_sub (v := v) (μ := μ ∘ s) (single a a0 (j.val a a0 / j.val a0 a0))
      (single_mul_single_of_ne _ _ _ _ ne.symm _) (fun b c => by
        rw [single_apply]; split_ifs
        · rw [norm_div, d1, div_one]; exact (mem_integralGLSubgroup.1 hj.1).1 _ _
        · simp) fun b c l => by
        rw [single_apply_of_ne]; · simp
        rintro ⟨rfl, rfl⟩; simp [s] at l; omega
    refine ⟨u⁻¹, inv_mem ⟨hu, mem_unipotentRadicalGL.2 fun b c l => ?_, hu.1⟩, ?_⟩
    · rw [e, Matrix.sub_apply, single_apply_of_ne, sub_zero]
      rintro ⟨rfl, rfl⟩; simp [n0, ne] at l
    · conv_lhs => rw [← inv_mul_cancel_left u j, pi_mul, h _ (crU _ (mul_mem hu hj) (by
        rw [Units.val_mul, e, sub_mul, one_mul, Matrix.sub_apply, single_mul_apply_same]; simp [k0]))]
end WeightedShifting.ProPAdjacentMoves
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL AutomorphicTensorProduct.ParahoricSubgroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.ProPConjugationInjective
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open WeightedShifting.ParahoricRadical WeightedShifting.ProPAdjacentMoves
variable {π : Representation ℂ (GLv ι v) V} (hs : Smooth π)
include hs
theorem mv2' (a0 : ι) (N : ℕ) : ∀ μ : ι → ℤ, Function.Injective μ → (Finset.univ.filter fun b => μ b < μ a0).card = N →
    ∀ y ∈ fx π (ParahoricProPRadical₂ v μ), y ≠ 0 → ∃ μ' y', Function.Injective μ' ∧ (∀ b, μ' a0 ≤ μ' b) ∧ y' ≠ 0 ∧ y' ∈ fx π (ParahoricProPRadical₂ v μ') ∧
      y' - y ∈ cv π (N0 v a0) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro μ inj c y h y0
  rcases (Finset.univ.filter fun b => μ b < μ a0).eq_empty_or_nonempty with e | e
  · exact ⟨μ, y, inj, fun b => not_lt.1 fun k => by simpa using e.le (by simpa using k : b ∈ _), y0, h, by simp⟩
  obtain ⟨a, ha, mx⟩ := Finset.exists_max_image _ μ e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha mx
  obtain ⟨y1, b1, b2, b3⟩ := mv1' hs inj ha mx h y0
  obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := ih _ (by
    rw [← c, Finset.card_equiv (Equiv.swap a a0) (t := Finset.univ.filter fun b => μ b < μ a) (by simp)]
    exact Finset.card_lt_card ⟨fun b => by simp; omega, fun k => by simpa using k (by simpa using ha : a ∈ _)⟩)
    _ (inj.comp (Equiv.swap a a0).injective) rfl y1 b2 b1
  exact ⟨μ', y', d1, d2, d3, d4, by simpa using add_mem d5 b3⟩
omit hs in
theorem conj_mem_proPRadical₂ {μ' : ι → ℤ} {a0 : ι} {B : ℤ} (d1 : Function.Injective μ') (d2 : ∀ b, μ' a0 ≤ μ' b) (hB : ∀ b, μ' b < B + 1)
    {g : GLv ι v} (hg : g ∈ ParahoricProPRadical₂ v (Function.update μ' a0 (B + 1))) :
    tG v (-n0 a0) * g * (tG v (-n0 a0))⁻¹ ∈ ParahoricProPRadical₂ v μ' := by
  have q1 := one_lt_residueCard₇ v
  have G1 : ∀ a b, ‖(g.val - 1) a b‖ ≤ 1 := fun a b => hg.2.1 a b
  have key : ∀ a b, qv v ^ (n0 a0 a - n0 a0 b) * ‖(g.val - 1) a b‖ ≤ 1 ∧
      (μ' a ≤ μ' b → qv v ^ (n0 a0 a - n0 a0 b) * ‖(g.val - 1) a b‖ < 1) := fun a b => by
    by_cases ha : a = a0 <;> by_cases hb : b = a0
    · rw [ha, hb]
      exact ⟨by simpa using G1 a0 a0, fun _ => by simpa using hg.2.2 a0 a0 le_rfl⟩
    · subst ha
      have e : n0 a a - n0 a b = -1 := by simp [n0, hb]
      have q0 : qv v ^ (-1 : ℤ) < 1 := by rw [_root_.zpow_neg_one]; exact inv_lt_one_of_one_lt₀ q1
      rw [e]
      exact ⟨mul_le_one₀ q0.le (norm_nonneg _) (G1 a b), fun _ => mul_lt_one_of_nonneg_of_lt_one_left (by positivity) q0 (G1 a b)⟩
    · subst hb
      have e : n0 b a - n0 b b = 1 := by simp [n0, ha]
      have l := hg.2.2 a b (by simp [ha, (hB a).le])
      rw [e, zpow_one]
      refine ⟨?_, fun l' => absurd (d1 (le_antisymm l' (d2 a))) ha⟩
      have := (SymplecticTransfer.norm_lt_one_iff _).1 l
      calc qv v * ‖(g.val - 1) a b‖ ≤ qv v * (qv v)⁻¹ := mul_le_mul_of_nonneg_left this (residueCard_pos₃ v).le
        _ = 1 := mul_inv_cancel₀ (residueCard_ne_zero₄ v)
    · have e : n0 a0 a - n0 a0 b = 0 := by simp [n0, ha, hb]
      rw [e, zpow_zero, one_mul]
      exact ⟨G1 a b, fun l => hg.2.2 a b (by simpa [Function.update_apply, ha, hb] using l)⟩
  have ex : ∀ a b, -((-n0 a0) a - (-n0 a0) b) = n0 a0 a - n0 a0 b := fun a b => by simp only [Pi.neg_apply]; ring
  refine mem_parahoricProPRadical.2 ⟨tK hg.1 fun a b => ?_, fun a b l => ?_⟩
  · rw [ex]
    by_cases e : a = b
    · subst e; simpa using (mem_integralGLSubgroup.1 hg.1).1 a a
    · have := (key a b).1
      rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
  · rw [uniformizerTorus_conj_val, SymplecticTransfer.LB.norm_torusConj_sub_one]
    have := (key a b).2 l
    convert this using 3; simp only [Pi.neg_apply]; ring
theorem eq_zero_of_pow_apply_mem_cv (a0 : ι) (k : ℕ) : ∀ μ : ι → ℤ, Function.Injective μ → ∀ y ∈ fx π (ParahoricProPRadical₂ v μ),
    π (tG v (n0 a0) ^ k) y ∈ cv π (N0 v a0) → y = 0 := by
  have q1 := one_lt_residueCard₇ v
  have ct : ∀ u ∈ N0 v a0, tG v (n0 a0) * u * (tG v (n0 a0))⁻¹ ∈ N0 v a0 := fun u hu =>
    ⟨par_norm (tG_mem_levGL (ν := n0 a0)).1 hu.1, tK hu.2 fun a b => by
      have := (mem_integralGLSubgroup.1 hu.2).1 a b
      rcases lt_or_ge (n0 a0 a) (n0 a0 b) with l | l
      · rw [rad_le_par hu.1 a b l]; simp
      · exact mul_le_one₀ (zpow_le_one_of_nonpos₀ q1.le (by omega)) (norm_nonneg _) this⟩
  have ck : ∀ k : ℕ, ∀ z ∈ cv π (N0 v a0), π (tG v (n0 a0) ^ k) z ∈ cv π (N0 v a0) := fun k z hz => by
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ', pi_mul]; exact action_mem_coinvariantsKer_of_conj ct ih
  induction k with
  | zero =>
    intro μ inj y h c
    by_contra y0
    obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := mv2' hs a0 _ μ inj rfl y h y0
    refine d3 (eq_zero_of_fixed_of_mem_coinvariantsKer hs isCompact_proPRadical d4 (cv_mono (A := N0 v a0) (fun u hu => mem_parahoricProPRadical.2 ⟨hu.2, fun a b l => ?_⟩)
      (by simpa using add_mem d5 c)))
    by_cases hb : b = a0
    · rw [hb] at l ⊢
      obtain rfl : a = a0 := d1 (le_antisymm l (d2 a))
      rw [Matrix.sub_apply, mem_unipotentRadicalGL.1 hu.1 a a le_rfl, sub_self]; simp
    · rw [Matrix.sub_apply, mem_unipotentRadicalGL.1 hu.1 a b (by simp only [n0, if_neg hb]; split_ifs <;> simp), sub_self]; simp
  | succ k ih =>
    intro μ inj y h c
    by_contra y0
    obtain ⟨μ', y', d1, d2, d3, d4, d5⟩ := mv2' hs a0 _ μ inj rfl y h y0
    obtain ⟨B, hB⟩ := (Set.finite_range μ').bddAbove
    have hB : ∀ b, μ' b < B + 1 := fun b => Int.lt_add_one_iff.2 (hB ⟨b, rfl⟩)
    refine d3 (pi_eq_zero.1 (ih (Function.update μ' a0 (B + 1)) (fun a b e => ?_) (π (tG v (n0 a0)) y') (fun g hg => ?_) ?_))
    · simp only [Function.update_apply] at e; split_ifs at e with e1 e2 e2
      exacts [e1.trans e2.symm, absurd e (hB b).ne', absurd e (hB a).ne, d1 e]
    · rw [← pi_mul, show g * tG v (n0 a0) = tG v (n0 a0) * (tG v (-n0 a0) * g * (tG v (-n0 a0))⁻¹) by
          rw [tG_map_neg]; group, pi_mul, d4 _ (conj_mem_proPRadical₂ d1 d2 hB hg)]
    · rw [← pi_mul, ← pow_succ]
      simpa using add_mem (ck (k + 1) _ d5) c
theorem eq_zero_of_fixed_of_mem_cv_radGL (a0 : ι) (i : Function.Injective μ) {y} (h : y ∈ fx π (ParahoricProPRadical₂ v μ)) (c : y ∈ cv π (unipotentRadicalGL (n0 a0) (Fv F v))) :
    y = 0 := by
  obtain ⟨J, j1, j2, j3⟩ := ((glD v ι).exh (μ := n0 a0) trivial).cv c
  obtain ⟨k, hk⟩ := (glD v ι).shrink j2 j1 one_pos
  refine eq_zero_of_pow_apply_mem_cv hs a0 k μ i y h (action_mem_coinvariantsKer_of_conj (fun u hu => ?_) j3)
  have := hk _ trivial ((glD v ι).gap_nsmul _ k) u hu
  rw [(glD v ι).t_nsmul trivial, show (glD v ι).t (n0 a0) = tG v (n0 a0) from (glD v ι).φ_t trivial] at this
  exact ⟨par_norm (pow_mem (tG_mem_levGL (ν := n0 a0)).1 k) (j1 hu), principalCongruenceSubgroupGL_le₄ 1 this⟩
end WeightedShifting.ProPConjugationInjective
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.Jac hiding act
open SymplecticTransfer.LB AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc PiTensorProduct AutomorphicTensorProduct.ParahoricSubgroups
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq dm_class_eq_card Dat ClassEmbedsInProduct)
open BaseChangeAndInduction (nu ch Chr)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.ProPMackeyFixed
open WeightedShifting.ParahoricRadical WeightedShifting.ProPAdjacentMoves WeightedShifting.ProPConjugationInjective
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
theorem rx_mem_proPRadical (e : ι' ≃ ι) {g : GLv ι' x.v} (h : g ∈ ParahoricProPRadical₂ x.v (μ ∘ e)) : rx e g ∈ ParahoricProPRadical₂ x.v μ :=
  mem_parahoricProPRadical.2 ⟨(rx_mem_parahoric e (parahoricProPRadical_le_parahoric h)).1, fun a b l => by
    have := h.2.2 (e.symm a) (e.symm b) (by simpa using l)
    rw [Matrix.sub_apply, reindexGL_val₅]
    simpa [Matrix.sub_apply, Matrix.one_apply] using this⟩
theorem fixes_reidx_proPRadical (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : Fixes ρ (ParahoricProPRadical₂ x.v μ)) : Fixes (reidx e ρ) (ParahoricProPRadical₂ x.v (μ ∘ e)) :=
  let ⟨y, a, b⟩ := h
  ⟨y, a, fun k hk => b _ (rx_mem_proPRadical e hk)⟩
theorem exists_fixes_proPRadical_of_cl_eq {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} {μ : ι' → ℤ} (e : cl ρ = cl ρ') (h : Fixes ρ' (ParahoricProPRadical₂ x.v μ)) :
    ∃ e : ι ≃ ι', Fixes ρ (ParahoricProPRadical₂ x.v (μ ∘ e)) := by
  obtain ⟨e, i⟩ := cl_eq.1 e.symm
  exact ⟨e, fix_iso i (fixes_reidx_proPRadical e h)⟩
theorem dm_eq_one_of_cuspidal_of_fixes {ρ : Rp (GLv ι x.v)} (c : Cu (cl ρ)) (i : Function.Injective μ) (h : Fixes ρ (ParahoricProPRadical₂ x.v μ)) :
    dm (cl ρ) = 1 := by
  obtain ⟨m, σ, sc, e⟩ := c
  obtain ⟨s, y, y0, hy⟩ := exists_fixes_proPRadical_of_cl_eq e h
  rw [← e, dm_class_eq_card sc.2.1, Fintype.card_fin]
  by_contra m1
  have := sc.1
  have k := sc.2.2 ⟨m - 2, by omega⟩ ⟨⟨m - 1, by omega⟩, by simp [Fin.lt_def]; omega⟩ y
  refine y0 (eq_zero_of_fixed_of_mem_cv_radGL sc.2.1.1 ⟨m - 1, by omega⟩ (i.comp s.injective) (fun g hg => hy g hg) ?_)
  rwa [show n0 (⟨m - 1, by omega⟩ : Fin m) = fun a => if a ≤ ⟨m - 2, by omega⟩ then 1 else 0 from funext fun a => by
    have := a.2
    simp only [n0, Fin.ext_iff, Fin.le_def]; split_ifs <;> first | rfl | omega]
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {z : Fin β.r → ℂ} {κ : Fin n → ℤ}
theorem levi_mem_proPRadical {l : ∀ i, GLv (β.B i) x.v} (h : ∀ i, l i ∈ ParahoricProPRadical₂ x.v fun a : β.B i => κ a.1) : β.levi l ∈ ParahoricProPRadical₂ x.v κ :=
  mem_parahoricProPRadical.2 ⟨(levi_mem_parahoricSubgroup fun i => parahoricProPRadical_le_parahoric (h i)).1, fun a b e => by
    rw [Matrix.sub_apply, Blocks.levi_val, show (1 : Matrix (Fin n) (Fin n) _) = β.leviMatrix (fun _ => 1) from Blocks.leviMatrix_one.symm]
    simp only [Blocks.leviMatrix]; split_ifs with hb
    · have := (h (β.blk a)).2.2 ⟨a, rfl⟩ ⟨b, hb⟩ e
      simpa [Matrix.sub_apply] using this
    · simp⟩
theorem mackeyU (h : Fixes (IR β π z) (ParahoricProPRadical₂ x.v (m0 n))) :
    ∃ s : Fin n ≃ Fin n, ∀ i, Fixes (π i) (ParahoricProPRadical₂ x.v fun a : β.B i => m0 n (s a.1)) := by
  obtain ⟨f, f0, hf⟩ := h
  obtain ⟨y, hy⟩ := not_forall.1 fun e => f0 (Subtype.ext (funext e))
  obtain ⟨p, hp, s, j, hj, rfl⟩ := bruhat_proPIwahori_decomposition y
  obtain ⟨l, e⟩ := β.exists_hasLeviComponent (p := p) fun a b k => hp a b (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using β.mono.reflect_lt k)
  have e1 : f.1 (pw x.v s * j) = f.1 (pw x.v s) := congrFun (congrArg Subtype.val (hf j hj)) (pw x.v s)
  rw [mul_assoc, (mem_I.1 f.2).2 l p _ e, e1] at hy
  refine ⟨s, fixes_of_act_fixed_ne_zero (z := z) (fun _ _ h => h.1) (y := f.1 (pw x.v s)) (fun k => hy (by rw [k, map_zero]; rfl)) fun l hl => ?_⟩
  have := congrFun (congrArg Subtype.val (pw_mem_fx_parahoricProPRadical (π := (IR β π z).π) s hf _ (levi_mem_proPRadical (κ := m0 n ∘ s) hl))) 1
  rw [← (mem_I.1 f.2).2 l _ _ (β.hasLeviComponent_levi l)]
  have : f.1 (1 * β.levi l * pw x.v s) = f.1 (1 * pw x.v s) := this
  simpa using this
theorem rank_one {ρ : Rp (GLv ι x.v)} (d : dm (cl ρ) = 1) : Module.finrank ℂ ρ.Y = 1 := by
  obtain ⟨χ, c, e'⟩ := BaseChangeAndInduction.exists_charClass_of_dim_eq_one d
  obtain ⟨s, T, -⟩ := cl_eq.1 e'
  rw [← T.finrank_eq]; exact Module.finrank_self ℂ
end WeightedShifting.ProPMackeyFixed
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.Jac hiding act
open SymplecticTransfer.LB AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc PiTensorProduct AutomorphicTensorProduct.ParahoricSubgroups
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq dm_class_eq_card Dat ClassEmbedsInProduct)
open BaseChangeAndInduction (nu ch Chr)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.ProPIwahoriFixedInjection
open WeightedShifting.ParahoricRadical WeightedShifting.ProPAdjacentMoves WeightedShifting.ProPConjugationInjective WeightedShifting.ProPMackeyFixed
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
def orbitKernel (ρ : Rp (GLv (Fin n) x.v)) (q : ρ.Y →ₗ[ℂ] ℂ) : Submodule ℂ ρ.Y :=
  ⨅ g : GLv (Fin n) x.v, LinearMap.ker (q ∘ₗ ρ.π g)
theorem mem_orbitKernel {ρ : Rp (GLv (Fin n) x.v)} {q : ρ.Y →ₗ[ℂ] ℂ} {y : ρ.Y} : y ∈ orbitKernel ρ q ↔ ∀ g, q (ρ.π g y) = 0 := by
  simp [orbitKernel, Submodule.mem_iInf]
theorem orbitKernel_eq_bot {ρ : Rp (GLv (Fin n) x.v)} (irr : SymplecticTransfer.Irred ρ.π) {q : ρ.Y →ₗ[ℂ] ℂ} (q0 : q ≠ 0) : orbitKernel ρ q = ⊥ := by
  rcases irr.2 (orbitKernel ρ q) (fun h y hy => mem_orbitKernel.2 fun g => by
    rw [← Module.End.mul_apply, ← map_mul]; exact mem_orbitKernel.1 hy _) with e | e
  · exact e
  · refine absurd (LinearMap.ext fun y => ?_) q0
    have := mem_orbitKernel.1 (e ▸ Submodule.mem_top (x := y)) 1
    simpa using this
theorem borel_aux {ρ : Rp (GLv (Fin n) x.v)} (hn : 0 < n) (g : ρ.Good) (f : Fixes ρ (ParahoricProPRadical₂ x.v (m0 n))) :
    ∃ q : ρ.Y →ₗ[ℂ] ℂ, q ≠ 0 ∧ ∀ b, IsUpperTriangular₂ b → ∃ c : ℂ, ∀ y, q (ρ.π b y) = c * q y := by
  have d : dm (cl ρ) = n := (dm_class_eq_card g).trans (Fintype.card_fin n)
  obtain ⟨M, cu, el⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  have D := el.dim
  obtain ⟨β, π, c⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat D.2 (D.1.symm.trans d)
  have E := el.any g c
  obtain ⟨s, hs⟩ := mackeyU (fix_emb E f)
  have r1 : ∀ i, Module.finrank ℂ (π i).Y = 1 := fun i => rank_one (dm_eq_one_of_cuspidal_of_fixes (cu _ (c.mem i))
    (fun a b e => Subtype.ext (s.injective (m0_inj e))) (hs i))
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 E
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 q0
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨L ∘ₗ q, fun k => by simpa [hL] using LinearMap.congr_fun k y, fun b ub => ?_⟩
  obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := b) fun a c k => ub a c (β.mono.reflect_lt k)
  choose cc hc using fun i => (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (r1 i) ((π i).π (l i))).exists
  have A : ∀ zz, act β π zz l = ((∏ i, (‖(l i).val.det‖ : ℂ) ^ (zz i + β.rho i)) * ∏ i, cc i) • 1 := fun zz => by
    unfold act; simp only [hc]; rw [Lc.map_smul', smul_smul, PiTensorProduct.map_id]; rfl
  exact ⟨(∏ i, (‖(l i).val.det‖ : ℂ) ^ (0 + β.rho i)) * ∏ i, cc i, fun y' => by
    rw [LinearMap.comp_apply, hq l b y' hl, A, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]; rfl⟩
theorem eq_zero_of_perm_values_eq_zero {ρ : Rp (GLv (Fin n) x.v)} (irr : SymplecticTransfer.Irred ρ.π) {q : ρ.Y →ₗ[ℂ] ℂ} (q0 : q ≠ 0)
    (hq : ∀ b, IsUpperTriangular₂ b → ∃ c : ℂ, ∀ y, q (ρ.π b y) = c * q y) {y : ρ.Y} (hy : y ∈ fx ρ.π (ParahoricProPRadical₂ x.v (m0 n)))
    (h0 : ∀ s, q (ρ.π (pw x.v s) y) = 0) : y = 0 := by
  have : y ∈ orbitKernel ρ q := mem_orbitKernel.2 fun g => by
    obtain ⟨p, hp, s, j, hj, rfl⟩ := bruhat_proPIwahori_decomposition g
    have ut : IsUpperTriangular₂ p := fun a c e => hp a c (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)
    obtain ⟨c, hc⟩ := hq p ut
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hy j hj, hc, h0, mul_zero]
  rw [orbitKernel_eq_bot irr q0] at this
  simpa using this
end WeightedShifting.ProPIwahoriFixedInjection
end
end
section
open Polynomial
open scoped Matrix
namespace WeightedShifting
namespace LinearFactorProducts
variable {K : Type} [Field K] {n : ℕ}

theorem tr_aeval (M : Matrix (Fin n) (Fin n) K) (q : K[X]) : (aeval M q)ᵀ = aeval Mᵀ q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

theorem semi_aeval {A B Y : Matrix (Fin n) (Fin n) K} (h : A * Y = Y * B) (q : K[X]) :
    aeval A q * Y = Y * aeval B q := by
  have h' : SemiconjBy Y B A := h.symm
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, (h'.pow_right i).eq]

theorem lin_ev (Ψ : Matrix (Fin n) (Fin n) K) (Q a : K) :
    aeval (Q • Ψ) (C a * X - C Q) = (a * Q) • Ψ - Q • (1 : Matrix (Fin n) (Fin n) K) := by
  simp [Algebra.algebraMap_eq_smul_one, smul_smul]; rw [mul_comm]

theorem lin_ev' (Φ : Matrix (Fin n) (Fin n) K) (a : K) :
    aeval Φ (X - C a) = Φ - a • (1 : Matrix (Fin n) (Fin n) K) := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem pw {ι : Type} [DecidableEq ι] (Φ Ψ : Matrix (Fin n) (Fin n) K) (h1 : Φ * Ψ = 1) (h2 : Ψ * Φ = 1)
    (Q : K) (t : ι → K) (S : Finset ι) :
    Φ ^ S.card * aeval (Q • Ψ) (∏ s ∈ S, (C (t s) * X - C Q)) =
      (-Q) ^ S.card • aeval Φ (∏ s ∈ S, (X - C (t s))) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, map_mul, map_mul,
      lin_ev, lin_ev']
    have hc0 : Commute Φ ((t a * Q) • Ψ - Q • (1 : Matrix (Fin n) (Fin n) K)) := by
      refine Commute.sub_right (Commute.smul_right ?_ _) (Commute.smul_right (Commute.one_right _) _)
      exact h1.trans h2.symm
    have hc := hc0.pow_left S.card
    have hM : Φ * ((t a * Q) • Ψ - Q • (1 : Matrix (Fin n) (Fin n) K)) =
        (-Q) • (Φ - t a • (1 : Matrix (Fin n) (Fin n) K)) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, h1, Matrix.mul_one]
      module
    calc Φ ^ (S.card + 1) * (((t a * Q) • Ψ - Q • 1) * aeval (Q • Ψ) (∏ s ∈ S, (C (t s) * X - C Q)))
        = (Φ * ((t a * Q) • Ψ - Q • 1)) * (Φ ^ S.card * aeval (Q • Ψ) (∏ s ∈ S, (C (t s) * X - C Q))) := by
          rw [pow_succ', mul_assoc, ← mul_assoc (Φ ^ S.card), hc.eq, mul_assoc, mul_assoc]
      _ = _ := by
          rw [hM, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_comm ((-Q) ^ S.card)]


noncomputable def lm (Q : K) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K[X] :=
  (X : K[X]) • (C : K →+* K[X]).mapMatrix M - C Q • (1 : Matrix (Fin n) (Fin n) K[X])

theorem lm_conj (Q : K) (S : GL (Fin n) K) (T : Matrix (Fin n) (Fin n) K) :
    lm Q ((S⁻¹ : GL (Fin n) K).val * T * S.val) =
      (C : K →+* K[X]).mapMatrix (S⁻¹ : GL (Fin n) K).val * lm Q T * (C : K →+* K[X]).mapMatrix S.val := by
  have e : (C : K →+* K[X]).mapMatrix (S⁻¹ : GL (Fin n) K).val * (C : K →+* K[X]).mapMatrix S.val = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  simp only [lm, map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, e]

theorem det_lm_conj (Q : K) (S : GL (Fin n) K) (T : Matrix (Fin n) (Fin n) K) :
    (lm Q ((S⁻¹ : GL (Fin n) K).val * T * S.val)).det = (lm Q T).det := by
  rw [lm_conj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (lm Q T).det, mul_assoc, ← Matrix.det_mul, ← map_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, Matrix.det_one, mul_one]

theorem det_lm_tri (Q : K) (T : Matrix (Fin n) (Fin n) K) (hT : T.BlockTriangular id) :
    (lm Q T).det = ∏ i, (X * C (T i i) - C Q) := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [lm]
  · intro i j hij
    have h0 : T i j = 0 := hT hij
    have hne : i ≠ j := (ne_of_lt hij).symm
    simp [lm, h0, hne]

theorem det_mul_charpoly_smul_inv (Q : K) (Φ : Matrix (Fin n) (Fin n) K) (hΦ : IsUnit Φ) :
    C Φ.det * (Q • Φ⁻¹).charpoly = (lm Q Φ).det := by
  have h1 : Φ * Φ⁻¹ = 1 := Matrix.mul_nonsing_inv Φ ((Matrix.isUnit_iff_isUnit_det Φ).1 hΦ)
  rw [Matrix.charpoly, show C Φ.det = ((C : K →+* K[X]).mapMatrix Φ).det from RingHom.map_det _ _, ← Matrix.det_mul]
  congr 1
  rw [Matrix.charmatrix, Matrix.mul_sub, lm, ← map_mul, Matrix.mul_smul, h1]
  congr 1
  · ext i j : 2
    simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    ring_nf
  · ext i j : 2
    by_cases h : i = j <;> simp [h]


theorem prod_fin (d : Fin n → K) :
    (∏ i, (X - C (d i)) : K[X]) = ((Finset.univ.val.map d).map fun a => X - C a).prod := by
  rw [Multiset.map_map]; rfl

theorem det_eq_prod_and_charpoly_smul_inv [IsAlgClosed K] (Φ : Matrix (Fin n) (Fin n) K) (hΦ : IsUnit Φ) (Q : K) (s : Multiset K)
    (hs : Φ.charpoly = (s.map fun a => X - C a).prod) :
    Φ.det = s.prod ∧ C Φ.det * (Q • Φ⁻¹).charpoly = (s.map fun a => C a * X - C Q).prod := by
  obtain ⟨S, hS⟩ := TameTaylorWilesSystems.PowerSumTriangular.tri n Φ
  set T := TameTaylorWilesSystems.PowerSumTriangular.conjugation₂ S Φ with hTdef
  have hT : Φ = (S⁻¹ : GL (Fin n) K).val * T * S.val := by
    rw [hTdef]; simp [TameTaylorWilesSystems.PowerSumTriangular.conjugation₂, mul_assoc]
  have hcpT : Φ.charpoly = ∏ i, (X - C (T i i)) := by
    rw [hT, Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    exact Matrix.charpoly_of_isUpperTriangular T hS
  have hsT : s = Finset.univ.val.map fun i => T i i := by
    have := congrArg Polynomial.roots (hs.symm.trans (hcpT.trans (prod_fin _)))
    rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  have hdet : Φ.det = s.prod := by
    rw [hT, Matrix.det_units_conj', Matrix.det_of_isUpperTriangular hS, hsT]; rfl
  refine ⟨hdet, ?_⟩
  rw [det_mul_charpoly_smul_inv Q Φ hΦ, hT, det_lm_conj, det_lm_tri Q T hS, hsT, Multiset.map_map]
  change _ = ∏ i, (C (T i i) * X - C Q)
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]


theorem charpoly_eq_charpoly_smul_inv (A Φ : Matrix (Fin n) (Fin n) K) (Y : GL (Fin n) K) (Q : K) (hΦ : IsUnit Φ)
    (hA : A * Y.val * Φᵀ = Q • Y.val) : A.charpoly = (Q • Φ⁻¹).charpoly := by
  have e : Φᵀ * (Φ⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul Φ ((Matrix.isUnit_iff_isUnit_det Φ).1 hΦ),
      Matrix.transpose_one]
  have hA' : A = Y.val * (Q • Φ⁻¹)ᵀ * (Y⁻¹ : GL (Fin n) K).val := by
    calc A = A * Y.val * (Φᵀ * (Φ⁻¹)ᵀ) * (Y⁻¹ : GL (Fin n) K).val := by
          rw [e, mul_one, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = _ := by rw [← mul_assoc (A * Y.val), hA, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hA', Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_transpose]

theorem esym_part (m d : ℕ) (hd : d = m) (β : Fin d → K) (hβ : ∀ j, β j ≠ 0) (Q : K) (b : Fin (m + 1) → K)
    (hb : ∀ k : Fin (m + 1), b k = (Finset.univ.val.map fun j => Q / β j).esymm k) :
    (∏ j, (C (β j) * X - C Q) : K[X]) =
      C (∏ j, β j) * ∑ k : Fin (m + 1), C ((-1 : K) ^ (k : ℕ) * b k) * X ^ (m - k) := by
  subst hd
  have h1 : (∏ j, (C (β j) * X - C Q) : K[X]) = ∏ j, (C (β j) * (X - C (Q / β j))) :=
    Finset.prod_congr rfl fun j _ => by
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ (hβ j)]
  rw [h1, Finset.prod_mul_distrib, ← map_prod]
  congr 1
  have h2 := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map fun j => Q / β j)
  rw [Multiset.map_map] at h2
  rw [show (∏ j, (X - C (Q / β j)) : K[X]) = _ from h2, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hb k, map_mul, map_pow, map_neg, map_one, mul_assoc]

theorem prod_fin2 (d : Fin n → K) (Q : K) :
    ((Finset.univ.val.map d).map fun a => C a * X - C Q).prod = (∏ i, (C (d i) * X - C Q) : K[X]) := by
  rw [Multiset.map_map]; rfl

theorem filt {N m : ℕ} (hm : N = 2 * m) (f : Fin N → K) :
    ((Finset.univ.filter fun i : Fin N => m ≤ i.val).val.map f) =
      Finset.univ.val.map fun j : Fin (N - m) => f ⟨m + j, by omega⟩ := by
  have hf : (Finset.univ.filter fun i : Fin N => m ≤ i.val) =
      Finset.univ.map ⟨fun j : Fin (N - m) => (⟨m + j, by omega⟩ : Fin N), fun a b h => by
        simpa [Fin.ext_iff] using h⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨i - m, by omega⟩, Fin.ext (show m + (i.val - m) = i.val by omega)⟩
    · rintro ⟨j, rfl⟩
      exact Nat.le_add_right _ _
  rw [hf, Finset.map_val, Multiset.map_map]
  rfl

end LinearFactorProducts
end WeightedShifting
end
