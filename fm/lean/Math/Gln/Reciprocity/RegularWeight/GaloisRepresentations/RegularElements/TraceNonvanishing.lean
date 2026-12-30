import Mathlib
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
section
set_option linter.unusedVariables false
noncomputable section
section
open scoped Matrix
namespace EichlerShimuraIwahori.TraceIdealNonvanishing
section
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {n : ℕ}
variable (Δ : Set Γ) (A : Γ → Matrix (Fin n) (Fin n) K)
def spanAlgebra : Submodule K (Matrix (Fin n) (Fin n) K) := Submodule.span K (A '' Δ)
def traceOrthogonalIdeal (T : Matrix (Fin n) (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | X ∈ spanAlgebra Δ A ∧ ∀ Y ∈ spanAlgebra Δ A, (T * (X * Y)).trace = 0}
  add_mem' {X X'} hX hX' := ⟨add_mem hX.1 hX'.1, fun Y hY => by
    rw [add_mul, mul_add, Matrix.trace_add, hX.2 Y hY, hX'.2 Y hY, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun Y _ => by simp⟩
  smul_mem' a X hX := ⟨Submodule.smul_mem _ a hX.1, fun Y hY => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hX.2 Y hY, smul_zero]⟩
variable {Δ A}
theorem alg_mul (hΔ : ∀ a ∈ Δ, ∀ b ∈ Δ, a * b ∈ Δ) (hA : ∀ a ∈ Δ, ∀ b ∈ Δ, A (a * b) = A a * A b)
    {X Y : Matrix (Fin n) (Fin n) K} (hX : X ∈ spanAlgebra Δ A) (hY : Y ∈ spanAlgebra Δ A) : X * Y ∈ spanAlgebra Δ A := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [← hA a ha b hb]
      exact Submodule.subset_span ⟨a * b, hΔ a ha b hb, rfl⟩
    | zero => rw [Matrix.mul_zero]; exact zero_mem _
    | add y y' _ _ h h' => rw [Matrix.mul_add]; exact add_mem h h'
    | smul t y _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ t h
  | zero => rw [Matrix.zero_mul]; exact zero_mem _
  | add x x' _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
  | smul t x _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ t h
theorem mul_mem_traceOrthogonalIdeal_right (hΔ : ∀ a ∈ Δ, ∀ b ∈ Δ, a * b ∈ Δ) (hA : ∀ a ∈ Δ, ∀ b ∈ Δ, A (a * b) = A a * A b)
    {T X Z : Matrix (Fin n) (Fin n) K} (hX : X ∈ traceOrthogonalIdeal Δ A T) (hZ : Z ∈ spanAlgebra Δ A) : X * Z ∈ traceOrthogonalIdeal Δ A T :=
  ⟨alg_mul hΔ hA hX.1 hZ, fun Y hY => by rw [Matrix.mul_assoc]; exact hX.2 _ (alg_mul hΔ hA hZ hY)⟩
end
end EichlerShimuraIwahori.TraceIdealNonvanishing

namespace EichlerShimuraIwahori.TraceIdealNonvanishing
section
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {n : ℕ}
variable (Δ : Subgroup Γ) (A : Γ →* Matrix (Fin n) (Fin n) K) (c : Γ →* K)
theorem mem_alg {h : Γ} (hh : h ∈ Δ) : A h ∈ spanAlgebra (Δ : Set Γ) (fun a => A a) := Submodule.subset_span ⟨h, hh, rfl⟩
theorem one_alg : (1 : Matrix (Fin n) (Fin n) K) ∈ spanAlgebra (Δ : Set Γ) (fun a => A a) := by
  rw [← map_one A]; exact mem_alg Δ A (one_mem _)
theorem alg_mul' {X Y : Matrix (Fin n) (Fin n) K} (hX : X ∈ spanAlgebra (Δ : Set Γ) (fun a => A a)) (hY : Y ∈ spanAlgebra (Δ : Set Γ) (fun a => A a)) : X * Y ∈ spanAlgebra (Δ : Set Γ) (fun a => A a) :=
  alg_mul (fun a ha b hb => mul_mem ha hb) (fun a _ b _ => map_mul A a b) hX hY
theorem mul_mem_traceOrthogonalIdeal_left [Δ.Normal] (g : Γ) {X Z : Matrix (Fin n) (Fin n) K} (hX : X ∈ traceOrthogonalIdeal (Δ : Set Γ) (fun a => A a) (A g))
    (hZ : Z ∈ spanAlgebra (Δ : Set Γ) (fun a => A a)) : Z * X ∈ traceOrthogonalIdeal (Δ : Set Γ) (fun a => A a) (A g) := by
  refine ⟨alg_mul' Δ A hZ hX.1, ?_⟩
  induction hZ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨h, hh, rfl⟩ := hz
    intro Y hY
    have hc : g * h * g⁻¹ ∈ Δ := Subgroup.Normal.conj_mem inferInstance h hh g
    have e : A g * A h = A (g * h * g⁻¹) * A g := by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    have := hX.2 _ (alg_mul' Δ A hY (mem_alg Δ A hc))
    calc (A g * (A h * X * Y)).trace = (A (g * h * g⁻¹) * (A g * (X * Y))).trace := by
          rw [show A g * (A h * X * Y) = (A g * A h) * (X * Y) by simp only [Matrix.mul_assoc], e,
            Matrix.mul_assoc]
      _ = (A g * (X * (Y * A (g * h * g⁻¹)))).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = 0 := this
  | zero => intro Y _; simp
  | add z z' _ _ h h' => intro Y hY; rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, h Y hY, h' Y hY, add_zero]
  | smul t z _ h => intro Y hY; rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, h Y hY, smul_zero]
theorem sub_smul_one_mem_traceOrthogonalIdeal (g : Γ) (hz : ∀ h ∈ Δ, (A (g * h)).trace + c (g * h) = 0) {h : Γ} (hh : h ∈ Δ) :
    A h - c h • (1 : Matrix (Fin n) (Fin n) K) ∈ traceOrthogonalIdeal (Δ : Set Γ) (fun a => A a) (A g) := by
  refine ⟨sub_mem (mem_alg Δ A hh) (Submodule.smul_mem _ _ (one_alg Δ A)), fun Y hY => ?_⟩
  induction hY using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h', hh', rfl⟩ := hy
    have e1 := hz (h * h') (mul_mem hh hh')
    have e2 := hz h' hh'
    rw [← mul_assoc] at e1
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, ← map_mul, ← mul_assoc]
    rw [eq_neg_of_add_eq_zero_left e1, eq_neg_of_add_eq_zero_left e2]
    simp only [map_mul, smul_eq_mul]
    ring
  | zero => simp
  | add y y' _ _ h1 h2 => rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, h1, h2, add_zero]
  | smul t y _ h1 => rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, h1, smul_zero]
end
end EichlerShimuraIwahori.TraceIdealNonvanishing
end
section
open scoped Matrix
namespace EichlerShimuraIwahori.TraceIdealNonvanishing
open TraceIdealNonvanishing
section
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {n : ℕ}
variable (Δ : Subgroup Γ) [Δ.Normal] (A : Γ →* Matrix (Fin n) (Fin n) K) (c : Γ →* K)
def evalL (v : Fin n → K) : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K) where
  toFun X := X *ᵥ v
  map_add' X Y := Matrix.add_mulVec X Y v
  map_smul' t X := Matrix.smul_mulVec t X v
theorem fix_vec (g : Γ) (hz : ∀ h ∈ Δ, (A (g * h)).trace + c (g * h) = 0)
    (hss : ∀ W : Submodule K (Fin n → K), (∀ h ∈ Δ, ∀ w ∈ W, A h *ᵥ w ∈ W) →
      ∃ W', (∀ h ∈ Δ, ∀ w ∈ W', A h *ᵥ w ∈ W') ∧ IsCompl W W')
    (hev : ∀ v, (∀ h ∈ Δ, A h *ᵥ v = c h • v) → v = 0) (v : Fin n → K) :
    ∃ Y ∈ traceOrthogonalIdeal (Δ : Set Γ) (fun a => A a) (A g), Y *ᵥ v = v := by
  let Jv := (traceOrthogonalIdeal (Δ : Set Γ) (fun a => A a) (A g)).map (evalL v)
  have inv : ∀ h ∈ Δ, ∀ w ∈ Jv, A h *ᵥ w ∈ Jv := by
    rintro h hh w ⟨X, hX, rfl⟩
    refine ⟨A h * X, mul_mem_traceOrthogonalIdeal_left Δ A g hX (mem_alg Δ A hh), ?_⟩
    show (A h * X) *ᵥ v = A h *ᵥ (X *ᵥ v)
    rw [Matrix.mulVec_mulVec]
  obtain ⟨C, hC, hcp⟩ := hss Jv inv
  have hv : v ∈ Jv ⊔ C := by rw [hcp.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, ⟨X, hX, rfl⟩, z, hz', hyz⟩ := Submodule.mem_sup.1 hv
  have hzX : z = (1 - X) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact eq_sub_of_add_eq' hyz
  have hz0 : z = 0 := by
    refine hev z fun h hh => ?_
    have hE := mul_mem_traceOrthogonalIdeal_right (fun a ha b hb => mul_mem ha hb) (fun a _ b _ => map_mul A a b)
      (sub_smul_one_mem_traceOrthogonalIdeal Δ A c g hz hh) (sub_mem (one_alg Δ A) hX.1)
    have h1 : A h *ᵥ z - c h • z ∈ Jv := by
      refine ⟨_, hE, ?_⟩
      show ((A h - c h • (1 : Matrix (Fin n) (Fin n) K)) * (1 - X)) *ᵥ v = A h *ᵥ z - c h • z
      rw [← Matrix.mulVec_mulVec, ← hzX, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : A h *ᵥ z - c h • z ∈ C := sub_mem (hC h hh z hz') (Submodule.smul_mem _ _ hz')
    have h3 : A h *ᵥ z - c h • z ∈ Jv ⊓ C := ⟨h1, h2⟩
    rw [hcp.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at h3
    exact h3
  refine ⟨X, hX, ?_⟩
  rw [hz0, add_zero] at hyz
  exact hyz
end
end EichlerShimuraIwahori.TraceIdealNonvanishing

namespace EichlerShimuraIwahori.TraceIdealNonvanishing
open TraceIdealNonvanishing
section
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {n : ℕ}
variable (Δ : Subgroup Γ) [Δ.Normal] (A : Γ →* Matrix (Fin n) (Fin n) K) (c : Γ →* K)
theorem nonvan_core (hc0 : ∀ a, c a ≠ 0)
    (hss : ∀ W : Submodule K (Fin n → K), (∀ h ∈ Δ, ∀ w ∈ W, A h *ᵥ w ∈ W) →
      ∃ W', (∀ h ∈ Δ, ∀ w ∈ W', A h *ᵥ w ∈ W') ∧ IsCompl W W')
    (hev : ∀ v, (∀ h ∈ Δ, A h *ᵥ v = c h • v) → v = 0) (g : Γ) :
    ∃ h ∈ Δ, (A (g * h)).trace + c (g * h) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hs : ∀ s : Finset (Fin n), ∃ X ∈ traceOrthogonalIdeal (Δ : Set Γ) (fun a => A a) (A g),
      ∀ i ∈ s, X *ᵥ Pi.single i 1 = Pi.single i 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | @insert j s hj ih =>
      obtain ⟨X, hX, hXs⟩ := ih
      obtain ⟨Y, hY, hYu⟩ := fix_vec Δ A c g hno hss hev (Pi.single j 1 - X *ᵥ Pi.single j 1)
      have hYX := mul_mem_traceOrthogonalIdeal_right (fun a ha b hb => mul_mem ha hb) (fun a _ b _ => map_mul A a b) hY hX.1
      refine ⟨X + Y - Y * X, sub_mem (add_mem hX hY) hYX, fun i hi => ?_⟩
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Matrix.mulVec_sub] at hYu
        rw [add_sub_assoc, hYu]; abel
      · rw [hXs i hi]; abel
  obtain ⟨X, hX, hXs⟩ := hs Finset.univ
  have h1 : X = 1 := Matrix.ext_of_mulVec_single fun i => by
    rw [hXs i (Finset.mem_univ i), Matrix.one_mulVec]
  rw [h1] at hX
  have := hX.2 1 (one_alg Δ A)
  rw [Matrix.mul_one, Matrix.mul_one] at this
  have e := hno 1 (one_mem _)
  rw [mul_one, this, zero_add] at e
  exact hc0 g e
end
end EichlerShimuraIwahori.TraceIdealNonvanishing
end
end
end
section
set_option linter.unusedVariables false
noncomputable section
section
open scoped Matrix
namespace EichlerShimuraIwahori.SemisimpleRestriction
section
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {n : ℕ} (A : Γ →* Matrix (Fin n) (Fin n) K)
def IsStableUnder (T : Set Γ) (W : Submodule K (Fin n → K)) : Prop := ∀ h ∈ T, ∀ w ∈ W, A h *ᵥ w ∈ W
def IsIrreducibleUnder (T : Set Γ) (U : Submodule K (Fin n → K)) : Prop :=
  U ≠ ⊥ ∧ IsStableUnder A T U ∧ ∀ U' ≤ U, IsStableUnder A T U' → U' = ⊥ ∨ U' = U
variable {A}
theorem inv_sup {T : Set Γ} {W₁ W₂ : Submodule K (Fin n → K)} (h₁ : IsStableUnder A T W₁) (h₂ : IsStableUnder A T W₂) :
    IsStableUnder A T (W₁ ⊔ W₂) := by
  intro h hh w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  rw [Matrix.mulVec_add]
  exact add_mem (Submodule.mem_sup_left (h₁ h hh a ha)) (Submodule.mem_sup_right (h₂ h hh b hb))
theorem inv_inf {T : Set Γ} {W₁ W₂ : Submodule K (Fin n → K)} (h₁ : IsStableUnder A T W₁) (h₂ : IsStableUnder A T W₂) :
    IsStableUnder A T (W₁ ⊓ W₂) := fun h hh w hw => ⟨h₁ h hh w hw.1, h₂ h hh w hw.2⟩
theorem exists_irr {T : Set Γ} : ∀ (d : ℕ) (W : Submodule K (Fin n → K)), Module.finrank K W = d → W ≠ ⊥ →
    IsStableUnder A T W → ∃ U ≤ W, IsIrreducibleUnder A T U := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro W hd hW hi
    by_cases hirr : ∀ U' ≤ W, IsStableUnder A T U' → U' = ⊥ ∨ U' = W
    · exact ⟨W, le_rfl, hW, hi, hirr⟩
    · push Not at hirr
      obtain ⟨U', hle, hU', hne, hne'⟩ := hirr
      have hlt : Module.finrank K U' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne')
      obtain ⟨U, hU, hirrU⟩ := ih _ hlt U' rfl hne hU'
      exact ⟨U, hU.trans hle, hirrU⟩
theorem semis_of_cover {T : Set Γ}
    (hcov : ∀ W, IsStableUnder A T W → W ≠ ⊤ → ∃ U, IsIrreducibleUnder A T U ∧ ¬ U ≤ W) :
    ∀ (d : ℕ) (W : Submodule K (Fin n → K)), n - Module.finrank K W = d → IsStableUnder A T W →
      ∃ W', IsStableUnder A T W' ∧ IsCompl W W' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro W hd hi
    by_cases htop : W = ⊤
    · subst htop
      exact ⟨⊥, fun h _ w hw => by rw [(Submodule.mem_bot K).1 hw, Matrix.mulVec_zero]; exact zero_mem _,
        isCompl_top_bot⟩
    obtain ⟨U, ⟨hU0, hUi, hUm⟩, hUW⟩ := hcov W hi htop
    have hUW0 : U ⊓ W = ⊥ := by
      rcases hUm (U ⊓ W) inf_le_left (inv_inf hUi hi) with h | h
      · exact h
      · exact absurd (h ▸ inf_le_right) hUW
    have hlt : W < W ⊔ U := lt_of_le_of_ne le_sup_left fun e => hUW (e ▸ le_sup_right)
    have hfl := Submodule.finrank_lt_finrank_of_lt hlt
    have hfle : Module.finrank K (W ⊔ U : Submodule K (Fin n → K)) ≤ n := by
      have := Submodule.finrank_le (W ⊔ U); rwa [Module.finrank_fin_fun] at this
    obtain ⟨C, hCi, hC⟩ := ih (n - Module.finrank K (W ⊔ U : Submodule K (Fin n → K))) (by omega)
      (W ⊔ U) rfl (inv_sup hi hUi)
    refine ⟨U ⊔ C, inv_sup hUi hCi, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxW hx
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      have hz' : z ∈ W ⊔ U := by
        have : z = (u + z) - u := by abel
        rw [this]
        exact sub_mem (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hu)
      have hz0 : z = 0 := (Submodule.disjoint_def.1 hC.disjoint) z hz' hz
      subst hz0
      rw [add_zero] at hxW ⊢
      have : u ∈ U ⊓ W := ⟨hu, hxW⟩
      rwa [hUW0, Submodule.mem_bot] at this
    · rw [codisjoint_iff, ← sup_assoc, hC.sup_eq_top]
end
end EichlerShimuraIwahori.SemisimpleRestriction
end
section
open scoped Matrix
namespace EichlerShimuraIwahori.SemisimpleRestriction
open SemisimpleRestriction
section
variable {Γ : Type} [Group Γ] {K : Type} [Field K] {n : ℕ} {A : Γ →* Matrix (Fin n) (Fin n) K}
theorem map_map' (a b : Γ) (U : Submodule K (Fin n → K)) :
    (U.map (A a).mulVecLin).map (A b).mulVecLin = U.map (A (b * a)).mulVecLin := by
  rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, map_mul]
theorem map_one'' (U : Submodule K (Fin n → K)) : U.map (A 1).mulVecLin = U := by
  rw [map_one, Matrix.mulVecLin_one, Submodule.map_id]
theorem map_inv_map (g : Γ) (U : Submodule K (Fin n → K)) :
    (U.map (A g).mulVecLin).map (A g⁻¹).mulVecLin = U := by
  rw [map_map', inv_mul_cancel, map_one'']
theorem map_map_inv (g : Γ) (U : Submodule K (Fin n → K)) :
    (U.map (A g⁻¹).mulVecLin).map (A g).mulVecLin = U := by
  rw [map_map', mul_inv_cancel, map_one'']
variable (Δ : Subgroup Γ) [Δ.Normal]
theorem inv_map (g : Γ) {U : Submodule K (Fin n → K)} (hU : IsStableUnder A Δ U) : IsStableUnder A Δ (U.map (A g).mulVecLin) := by
  rintro h hh _ ⟨u, hu, rfl⟩
  have hc : g⁻¹ * h * g ∈ Δ := by
    have := Subgroup.Normal.conj_mem inferInstance h hh g⁻¹; rwa [inv_inv] at this
  refine ⟨A (g⁻¹ * h * g) *ᵥ u, hU _ hc u hu, ?_⟩
  show A g *ᵥ (A (g⁻¹ * h * g) *ᵥ u) = A h *ᵥ (A g *ᵥ u)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
  congr 2; group
theorem irr_map (g : Γ) {U : Submodule K (Fin n → K)} (hU : IsIrreducibleUnder A Δ U) : IsIrreducibleUnder A Δ (U.map (A g).mulVecLin) := by
  obtain ⟨h0, hi, hm⟩ := hU
  refine ⟨fun e => h0 ?_, inv_map Δ g hi, fun U' hle hU' => ?_⟩
  · rw [← map_inv_map g U, e, Submodule.map_bot]
  · have hle' : U'.map (A g⁻¹).mulVecLin ≤ U := by
      rw [← map_inv_map g U]; exact Submodule.map_mono hle
    rcases hm _ hle' (inv_map Δ g⁻¹ hU') with e | e
    · left; rw [← map_map_inv g U', e, Submodule.map_bot]
    · right; rw [← map_map_inv g U', e]
theorem semis_res (hΓ : ∀ W, IsStableUnder A Set.univ W → ∃ W', IsStableUnder A Set.univ W' ∧ IsCompl W W') :
    ∀ W, IsStableUnder A Δ W → ∃ W', IsStableUnder A Δ W' ∧ IsCompl W W' := by
  intro W hW
  refine semis_of_cover ?_ _ W rfl hW
  intro W hW hne
  by_contra hno
  push Not at hno
  let soc := sSup {U : Submodule K (Fin n → K) | IsIrreducibleUnder A Δ U}
  have hsW : soc ≤ W := sSup_le fun U hU => hno U hU
  have hinv : IsStableUnder A Set.univ soc := by
    intro g _ w hw
    have : soc ≤ soc.comap (A g).mulVecLin :=
      sSup_le fun U hU => Submodule.map_le_iff_le_comap.1 (le_sSup (irr_map Δ g hU))
    exact this hw
  obtain ⟨C, hC, hcp⟩ := hΓ soc hinv
  have hC0 : C ≠ ⊥ := by
    intro e
    rw [e] at hcp
    have htop : soc = ⊤ := by have := hcp.sup_eq_top; rwa [sup_bot_eq] at this
    exact hne (top_le_iff.1 (htop ▸ hsW))
  obtain ⟨U, hUC, hU⟩ := exists_irr _ C rfl hC0 (fun h _ w hw => hC h (Set.mem_univ _) w hw)
  have hUs : U ≤ soc := le_sSup hU
  have : U ≤ soc ⊓ C := le_inf hUs hUC
  rw [hcp.inf_eq_bot, le_bot_iff] at this
  exact hU.1 this
end
end EichlerShimuraIwahori.SemisimpleRestriction
end
end
end
section

namespace EichlerShimuraIwahori.AdjointCommonEigenvector

section

variable {F V : Type} [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem common_eig (S : Set (Module.End F V)) (W₀ : Submodule F V) (hS : ∀ f ∈ S, ∀ v ∈ W₀, f v ∈ W₀)
    (hc : ∀ f ∈ S, ∀ g ∈ S, ∀ v ∈ W₀, f (g v) = g (f v)) (h0 : W₀ ≠ ⊥) :
    ∃ v ∈ W₀, v ≠ 0 ∧ ∀ f ∈ S, ∃ a : F, f v = a • v := by
  suffices key : ∀ d : ℕ, ∀ W : Submodule F V, W ≤ W₀ → Module.finrank F W = d → W ≠ ⊥ →
      (∀ f ∈ S, ∀ v ∈ W, f v ∈ W) → ∃ v ∈ W, v ≠ 0 ∧ ∀ f ∈ S, ∃ a : F, f v = a • v by
    obtain ⟨v, hv, h1, h2⟩ := key _ W₀ le_rfl rfl h0 hS
    exact ⟨v, hv, h1, h2⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W hW hd hne hinv
  have heig : ∀ f ∈ S, ∃ a : F, ∃ w ∈ W, w ≠ 0 ∧ f w = a • w := by
    intro f hf
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hne
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (f.restrict (p := W) (q := W) (fun v hv => hinv f hf v hv))
    obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
    refine ⟨a, w, w.2, fun h => hw.2 (Subtype.ext h), ?_⟩
    have := hw.apply_eq_smul
    exact congrArg Subtype.val this
  by_cases hall : ∀ f ∈ S, ∃ a : F, ∀ w ∈ W, f w = a • w
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨w, hw, hw0, fun f hf => by obtain ⟨a, ha⟩ := hall f hf; exact ⟨a, ha w hw⟩⟩
  · push Not at hall
    obtain ⟨f, hf, hnot⟩ := hall
    obtain ⟨a, w, hwW, hw0, hfw⟩ := heig f hf
    let W' : Submodule F V := W ⊓ LinearMap.ker (f - a • 1)
    have hW'le : W' ≤ W := inf_le_left
    have hmem : ∀ v, v ∈ W' ↔ v ∈ W ∧ f v = a • v := fun v => by
      simp only [W', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_eq_zero]
    have hne' : W' ≠ ⊥ := fun h => hw0 (by
      have : w ∈ W' := (hmem w).2 ⟨hwW, hfw⟩
      rw [h] at this; exact (Submodule.mem_bot F).1 this)
    have hlt : W' < W := by
      refine lt_of_le_of_ne hW'le fun h => ?_
      obtain ⟨v, hv, hfv⟩ := hnot a
      exact hfv ((hmem v).1 (h ▸ hv)).2
    have hinv' : ∀ g ∈ S, ∀ v ∈ W', g v ∈ W' := fun g hg v hv => by
      obtain ⟨hvW, hfv⟩ := (hmem v).1 hv
      refine (hmem _).2 ⟨hinv g hg v hvW, ?_⟩
      rw [hc f hf g hg v (hW hvW), hfv, map_smul]
    have hd' : Module.finrank F W' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨v, hv, hv0, hv'⟩ := ih _ hd' W' (hW'le.trans hW) rfl hne' hinv'
    exact ⟨v, hW'le hv, hv0, hv'⟩
end

section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
variable {p n : ℕ} [Fact p.Prime]

theorem eps_mul (g h : G) : eps p (g * h) = eps p g * eps p h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [AutomorphyLiftingStatement.eps, this, map_mul, Units.val_mul, PadicInt.coe_mul]

theorem eps_one : eps p (1 : G) = 1 := by
  simp only [AutomorphyLiftingStatement.eps]
  rw [show (1 : G).toRingEquiv = 1 from rfl]
  simp

theorem eps_inv {g : G} (h : eps p g = 1) : eps p g⁻¹ = 1 := by
  have := eps_mul (p := p) g⁻¹ g
  rw [inv_mul_cancel, eps_one, h, mul_one] at this
  exact this.symm

variable (p) in
noncomputable def hsub (K : Fld) : Subgroup G where
  carrier := {g | g ∈ Gal K ∧ eps p g = 1}
  one_mem' := ⟨(Gal K).one_mem, eps_one⟩
  mul_mem' := fun ha hb => ⟨(Gal K).mul_mem ha.1 hb.1, by rw [eps_mul, ha.2, hb.2, one_mul]⟩
  inv_mem' := fun ha => ⟨(Gal K).inv_mem ha.1, eps_inv ha.2⟩

theorem hsub_le_gal (K : Fld) : hsub p K ≤ Gal K := fun _ h => h.1

theorem conj_mem_hsub {K : Fld} {g h : G} (hg : g ∈ Gal K) (hh : h ∈ hsub p K) : g * h * g⁻¹ ∈ hsub p K := by
  refine ⟨(Gal K).mul_mem ((Gal K).mul_mem hg hh.1) ((Gal K).inv_mem hg), ?_⟩
  rw [eps_mul, eps_mul, hh.2, mul_one, ← eps_mul, mul_inv_cancel, eps_one]

theorem commutator_mem_hsub {K : Fld} {g g' : G} (hg : g ∈ Gal K) (hg' : g' ∈ Gal K) :
    (g' * g)⁻¹ * (g * g') ∈ hsub p K := by
  have hm := (Gal K).mul_mem hg hg'
  have hm' := (Gal K).mul_mem hg' hg
  refine ⟨(Gal K).mul_mem ((Gal K).inv_mem hm') hm, ?_⟩
  have e1 := eps_mul (p := p) (g' * g)⁻¹ (g' * g)
  rw [inv_mul_cancel, eps_one] at e1
  rw [eps_mul, eps_mul g g', show eps p g * eps p g' = eps p g' * eps p g from mul_comm _ _, ← eps_mul, ← e1]

section rep
variable {r : Rep n (Ol p)} {H : Subgroup G}

theorem gen_hom (hr : IsHom H r) : IsHom H (gen r) := fun a ha b hb => by
  simp only [gen, hr a ha b hb, map_mul]

theorem gen_one (hr : IsHom H r) : gen r 1 = 1 := (gen_hom hr).one

theorem gen_inv (hr : IsHom H r) {g : G} (hg : g ∈ H) : (gen r g).val * (gen r g⁻¹).val = 1 := by
  rw [← Units.val_mul, ← gen_hom hr g hg _ (H.inv_mem hg), mul_inv_cancel, gen_one hr, Units.val_one]

theorem gen_inv' (hr : IsHom H r) {g : G} (hg : g ∈ H) : (gen r g⁻¹).val * (gen r g).val = 1 := by
  rw [← Units.val_mul, ← gen_hom hr _ (H.inv_mem hg) g hg, inv_mul_cancel, gen_one hr, Units.val_one]

end rep
end

section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
variable {p n : ℕ} [Fact p.Prime] {r : Rep n (Ol p)} {K : Fld}

noncomputable def adConj (r : Rep n (Ol p)) (g : G) : Module.End (Ql p) (Matrix (Fin n) (Fin n) (Ql p)) :=
  (LinearMap.mulLeft (Ql p) (gen r g).val) ∘ₗ (LinearMap.mulRight (Ql p) (gen r g⁻¹).val)

theorem ad_apply (g : G) (Z : Matrix (Fin n) (Fin n) (Ql p)) :
    adConj r g Z = (gen r g).val * (Z * (gen r g⁻¹).val) := rfl

variable (p r K) in
noncomputable def tracelessCommutant : Submodule (Ql p) (Matrix (Fin n) (Fin n) (Ql p)) where
  carrier := {Z | (∀ h ∈ hsub p K, Z * (gen r h).val = (gen r h).val * Z) ∧ Z.trace = 0}
  zero_mem' := ⟨fun h _ => by simp, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨fun h hh => by rw [add_mul, mul_add, ha.1 h hh, hb.1 h hh],
    by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  smul_mem' := fun c a ha => ⟨fun h hh => by rw [smul_mul_assoc, mul_smul_comm, ha.1 h hh],
    by rw [Matrix.trace_smul, ha.2, smul_zero]⟩

theorem mem_tracelessCommutant {Z : Matrix (Fin n) (Fin n) (Ql p)} :
    Z ∈ tracelessCommutant p r K ↔ (∀ h ∈ hsub p K, Z * (gen r h).val = (gen r h).val * Z) ∧ Z.trace = 0 := Iff.rfl

theorem rmul (hr : IsHom (Gal K) r) {x y : G} (hx : x ∈ Gal K) (hy : y ∈ Gal K) :
    (gen r (x * y)).val = (gen r x).val * (gen r y).val := by
  rw [gen_hom hr x hx y hy, Units.val_mul]

theorem ad_mem (hr : IsHom (Gal K) r) {g : G} (hg : g ∈ Gal K) {Z : Matrix (Fin n) (Fin n) (Ql p)}
    (hZ : Z ∈ tracelessCommutant p r K) : adConj r g Z ∈ tracelessCommutant p r K := by
  have hgi := (Gal K).inv_mem hg
  refine ⟨fun h hh => ?_, ?_⟩
  · have hh' : g⁻¹ * h * g ∈ hsub p K := by simpa using conj_mem_hsub hgi hh
    have hhK := hsub_le_gal K hh
    have hh'K := hsub_le_gal K hh'
    have e1 : (gen r g⁻¹).val * (gen r h).val = (gen r (g⁻¹ * h * g)).val * (gen r g⁻¹).val := by
      rw [← rmul hr hgi hhK, ← rmul hr hh'K hgi]; congr 2; group
    have e2 : (gen r h).val * (gen r g).val = (gen r g).val * (gen r (g⁻¹ * h * g)).val := by
      rw [← rmul hr hhK hg, ← rmul hr hg hh'K]; congr 2; group
    rw [ad_apply]
    calc (gen r g).val * (Z * (gen r g⁻¹).val) * (gen r h).val
        = (gen r g).val * (Z * ((gen r g⁻¹).val * (gen r h).val)) := by simp only [mul_assoc]
      _ = (gen r g).val * ((Z * (gen r (g⁻¹ * h * g)).val) * (gen r g⁻¹).val) := by rw [e1]; simp only [mul_assoc]
      _ = ((gen r h).val * (gen r g).val) * (Z * (gen r g⁻¹).val) := by
          rw [hZ.1 _ hh', e2]; simp only [mul_assoc]
      _ = (gen r h).val * ((gen r g).val * (Z * (gen r g⁻¹).val)) := by simp only [mul_assoc]
  · rw [ad_apply, Matrix.trace_mul_comm, mul_assoc, gen_inv' hr hg, mul_one, hZ.2]

theorem ad_comm (hr : IsHom (Gal K) r) {g g' : G} (hg : g ∈ Gal K) (hg' : g' ∈ Gal K)
    {Z : Matrix (Fin n) (Fin n) (Ql p)} (hZ : Z ∈ tracelessCommutant p r K) : adConj r g (adConj r g' Z) = adConj r g' (adConj r g Z) := by
  have key : ∀ x y : G, x ∈ Gal K → y ∈ Gal K → adConj r x (adConj r y Z) =
      (gen r (x * y)).val * Z * (gen r (x * y)⁻¹).val := fun x y hx hy => by
    rw [ad_apply, ad_apply, rmul hr hx hy, mul_inv_rev, rmul hr ((Gal K).inv_mem hy) ((Gal K).inv_mem hx)]
    simp only [mul_assoc]
  rw [key g g' hg hg', key g' g hg' hg]
  set a := g' * g
  have ha : a ∈ Gal K := (Gal K).mul_mem hg' hg
  have hc := commutator_mem_hsub (p := p) hg hg'
  set c := a⁻¹ * (g * g')
  have hcK := hsub_le_gal K hc
  have e : g * g' = a * c := by simp [c]
  rw [e, mul_inv_rev, rmul hr ha hcK, rmul hr ((Gal K).inv_mem hcK) ((Gal K).inv_mem ha)]
  calc (gen r a).val * (gen r c).val * Z * ((gen r c⁻¹).val * (gen r a⁻¹).val)
      = (gen r a).val * (Z * (gen r c).val) * ((gen r c⁻¹).val * (gen r a⁻¹).val) := by
        rw [hZ.1 c hc]; simp only [mul_assoc]
    _ = (gen r a).val * Z * ((gen r c).val * (gen r c⁻¹).val) * (gen r a⁻¹).val := by simp only [mul_assoc]
    _ = (gen r a).val * Z * (gen r a⁻¹).val := by rw [gen_inv hr hcK, mul_one]
end

end EichlerShimuraIwahori.AdjointCommonEigenvector
end
section

namespace EichlerShimuraIwahori.BurnsideAdjoinedAlgebraSemisimple

section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
variable {A : Type} [Field A] {m : ℕ}

noncomputable def adjAlg (H : Subgroup G) (r : Rep m A) : Subalgebra A (Module.End A (Fin m → A)) :=
  Algebra.adjoin A ((fun g => Matrix.toLin' (r g).val) '' H)

theorem mem_adj {H : Subgroup G} {r : Rep m A} {g : G} (hg : g ∈ H) : Matrix.toLin' (r g).val ∈ adjAlg H r :=
  Algebra.subset_adjoin ⟨g, hg, rfl⟩

theorem burnside_span_eq_top [IsAlgClosed A] (H : Subgroup G) (r : Rep m A) (hr : IsHom H r)
    [IsSemisimpleModule (adjAlg H r) (Fin m → A)]
    (hc : ∀ X : Matrix (Fin m) (Fin m) A, (∀ g ∈ H, X * (r g).val = (r g).val * X) → ∃ a : A, X = a • 1) :
    Submodule.span A ((fun g => (r g).val) '' H) = ⊤ := by
  set S := adjAlg H r
  have hS : ∀ g ∈ H, Matrix.toLin' (r g).val ∈ S := fun g hg => mem_adj hg
  have : Module.Finite (Module.End S (Fin m → A)) (Fin m → A) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have key : ∀ f : Module.End A (Fin m → A), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin m → A)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := hc (LinearMap.toMatrix' (c.restrictScalars A)) fun g hg => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact LinearMap.ext fun v => c.map_smul ⟨_, hS g hg⟩ v
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g ∈ H, ∀ Y ∈ Submodule.span A ((fun g => (r g).val) '' H),
      (r g).val * Y ∈ Submodule.span A ((fun g => (r g).val) '' H) := fun g hg Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', hg', rfl⟩ := hx
                  exact Submodule.subset_span ⟨_, H.mul_mem hg hg', by simp [hr g hg g' hg']⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin m) (Fin m) A) ∈ Submodule.span A ((fun g => (r g).val) '' H) :=
    Submodule.subset_span ⟨1, H.one_mem, by simp [hr.one]⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ Submodule.span A ((fun g => (r g).val) '' H),
      LinearMap.toMatrix' f * Y ∈ Submodule.span A ((fun g => (r g).val) '' H) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; simpa using hmul g hg
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1
end

section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
variable {A : Type} [Field A] {m : ℕ} {H G' : Subgroup G} {r : Rep m A}

noncomputable def repLinearMap (r : Rep m A) (g : G) : Module.End A (Fin m → A) := Matrix.toLin' (r g).val

theorem repLinearMap_mul (hr : IsHom G' r) {g g' : G} (hg : g ∈ G') (hg' : g' ∈ G') : repLinearMap r (g * g') = repLinearMap r g * repLinearMap r g' := by
  unfold repLinearMap; rw [hr g hg g' hg', Units.val_mul, Matrix.toLin'_mul]; rfl

theorem repLinearMap_one (hr : IsHom G' r) : repLinearMap r 1 = 1 := by
  unfold repLinearMap; rw [hr.one, Units.val_one, Matrix.toLin'_one]; rfl

theorem repLinearMap_mul_inv (hr : IsHom G' r) {g : G} (hg : g ∈ G') : repLinearMap r g * repLinearMap r g⁻¹ = 1 := by
  rw [← repLinearMap_mul hr hg (G'.inv_mem hg), mul_inv_cancel, repLinearMap_one hr]

theorem repLinearMap_inv_mul (hr : IsHom G' r) {g : G} (hg : g ∈ G') : repLinearMap r g⁻¹ * repLinearMap r g = 1 := by
  rw [← repLinearMap_mul hr (G'.inv_mem hg) hg, inv_mul_cancel, repLinearMap_one hr]

theorem conj_mem (hr : IsHom G' r) (hH : H ≤ G') (hn : ∀ g ∈ G', ∀ h ∈ H, g * h * g⁻¹ ∈ H) {g : G} (hg : g ∈ G')
    {s : Module.End A (Fin m → A)} (hs : s ∈ adjAlg H r) : repLinearMap r g * s * repLinearMap r g⁻¹ ∈ adjAlg H r := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    have e : repLinearMap r g * Matrix.toLin' (r h).val * repLinearMap r g⁻¹ = repLinearMap r (g * h * g⁻¹) := by
      rw [repLinearMap_mul hr (G'.mul_mem hg (hH hh)) (G'.inv_mem hg), repLinearMap_mul hr hg (hH hh)]; rfl
    rw [e]; exact mem_adj (hn g hg h hh)
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, repLinearMap_mul_inv hr hg]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) a
  | add x y _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
  | mul x y _ _ a b =>
    have e : repLinearMap r g * (x * y) * repLinearMap r g⁻¹ = (repLinearMap r g * x * repLinearMap r g⁻¹) * (repLinearMap r g * y * repLinearMap r g⁻¹) := by
      rw [show repLinearMap r g * x * repLinearMap r g⁻¹ * (repLinearMap r g * y * repLinearMap r g⁻¹) = repLinearMap r g * x * (repLinearMap r g⁻¹ * repLinearMap r g) * y * repLinearMap r g⁻¹ by
        simp only [mul_assoc], repLinearMap_inv_mul hr hg, mul_one]; simp only [mul_assoc]
    rw [e]; exact mul_mem a b

section trSub
variable (hr : IsHom G' r) (hH : H ≤ G') (hn : ∀ g ∈ G', ∀ h ∈ H, g * h * g⁻¹ ∈ H)
include hr hH hn

noncomputable def trSub (g : G') (V : Submodule (adjAlg H r) (Fin m → A)) : Submodule (adjAlg H r) (Fin m → A) where
  carrier := (fun v => repLinearMap r g v) '' V
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, V.add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, V.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro s _ ⟨v, hv, rfl⟩
    have hc := conj_mem hr hH hn (G'.inv_mem g.2) s.2
    rw [inv_inv] at hc
    refine ⟨(⟨_, hc⟩ : adjAlg H r) • v, V.smul_mem _ hv, ?_⟩
    change repLinearMap r g ((repLinearMap r (g : G)⁻¹ * s * repLinearMap r g) v) = (s : Module.End A (Fin m → A)) (repLinearMap r g v)
    rw [← Module.End.mul_apply, ← mul_assoc, ← mul_assoc, repLinearMap_mul_inv hr g.2, one_mul]; rfl

theorem mem_tr {g : G'} {V : Submodule (adjAlg H r) (Fin m → A)} {x : Fin m → A} :
    x ∈ trSub hr hH hn g V ↔ ∃ v ∈ V, repLinearMap r g v = x := Iff.rfl

theorem tr_mono {g : G'} {U V : Submodule (adjAlg H r) (Fin m → A)} (h : U ≤ V) : trSub hr hH hn g U ≤ trSub hr hH hn g V := by
  rintro _ ⟨v, hv, rfl⟩; exact ⟨v, h hv, rfl⟩

theorem tr_bot {g : G'} : trSub hr hH hn g (⊥ : Submodule (adjAlg H r) (Fin m → A)) = ⊥ := by
  ext x; constructor
  · rintro ⟨v, hv, rfl⟩; rw [(Submodule.mem_bot _).1 hv]; show repLinearMap r g 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
  · intro hx; rw [(Submodule.mem_bot _).1 hx]; exact Submodule.zero_mem _

theorem tr_tr {g : G'} {V : Submodule (adjAlg H r) (Fin m → A)} : trSub hr hH hn g (trSub hr hH hn g⁻¹ V) = V := by
  ext x; constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change (repLinearMap r g * repLinearMap r (g : G)⁻¹) v ∈ V
    rw [repLinearMap_mul_inv hr g.2]; exact hv
  · intro hx
    refine ⟨repLinearMap r (g : G)⁻¹ x, ⟨x, hx, rfl⟩, ?_⟩
    change (repLinearMap r g * repLinearMap r (g : G)⁻¹) x = x
    rw [repLinearMap_mul_inv hr g.2]; rfl

theorem tr_atom {g : G'} {V : Submodule (adjAlg H r) (Fin m → A)} (hV : IsAtom V) : IsAtom (trSub hr hH hn g V) := by
  have key : ∀ U, U ≤ trSub hr hH hn g V → U = ⊥ ∨ U = trSub hr hH hn g V := fun U hU => by
    have h1 : trSub hr hH hn g⁻¹ U ≤ V := by
      have := tr_mono hr hH hn (g := g⁻¹) hU
      rwa [show trSub hr hH hn g⁻¹ (trSub hr hH hn g V) = V by
        simpa using tr_tr hr hH hn (g := g⁻¹) (V := V)] at this
    rcases hV.le_iff.1 h1 with h2 | h2
    · left; rw [← tr_tr hr hH hn (g := g) (V := U), h2, tr_bot]
    · right; rw [← tr_tr hr hH hn (g := g) (V := U), h2]
  refine ⟨fun h0 => hV.1 ?_, fun U hU => ?_⟩
  · rw [← tr_tr hr hH hn (g := g⁻¹) (V := V)]; simp only [inv_inv]; rw [h0, tr_bot]
  · rcases key U hU.le with h | h
    · exact h
    · exact absurd h hU.ne

theorem semis (hm : 0 < m) (hI : Irr G' r) : IsSemisimpleModule (adjAlg H r) (Fin m → A) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : IsArtinian (adjAlg H r) (Fin m → A) := isArtinian_of_tower A inferInstance
  obtain ⟨V₀, hV₀, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule (adjAlg H r) (Fin m → A))).resolve_left top_ne_bot
  let p : G' → Submodule (adjAlg H r) (Fin m → A) := fun g => trSub hr hH hn g V₀
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := p) (fun g => ?_) ?_
  · have h := tr_atom hr hH hn (g := g) hV₀
    have := (isSimpleModule_iff_isAtom (R := adjAlg H r) (M := Fin m → A) (m := p g)).2 h
    infer_instance
  · set T := ⨆ g, p g with hT
    have hinv : ∀ g ∈ G', ∀ v ∈ T.restrictScalars A, (r g).val *ᵥ v ∈ T.restrictScalars A := by
      intro g hg v hv
      refine Submodule.iSup_induction p (motive := fun x => (r g).val *ᵥ x ∈ T) hv ?_ ?_ ?_
      · rintro i _ ⟨w, hw, rfl⟩
        apply Submodule.mem_iSup_of_mem ⟨g * i, G'.mul_mem hg i.2⟩
        refine ⟨w, hw, ?_⟩
        change (repLinearMap r (g * i)) w = (r g).val *ᵥ repLinearMap r i w
        rw [repLinearMap_mul hr hg i.2]; rfl
      · simp
      · intro x y hx hy; rw [Matrix.mulVec_add]; exact add_mem hx hy
    rcases hI _ hinv with h | h
    · exfalso
      apply hV₀.1
      rw [Submodule.restrictScalars_eq_bot_iff] at h
      rw [eq_bot_iff, ← h]
      intro v hv
      apply Submodule.mem_iSup_of_mem (⟨1, G'.one_mem⟩ : G')
      refine ⟨v, hv, ?_⟩
      change repLinearMap r 1 v = v
      rw [repLinearMap_one hr]; rfl
    · exact (Submodule.restrictScalars_eq_top_iff _ _ _).1 h

end trSub
end

end EichlerShimuraIwahori.BurnsideAdjoinedAlgebraSemisimple
end
section

namespace EichlerShimuraIwahori.OpenCentraliserScalar

section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
open EichlerShimuraIwahori.AdjointCommonEigenvector
variable {p n : ℕ} [Fact p.Prime] {r : Rep n (Ol p)}

noncomputable def galoisCentralizer (r : Rep n (Ol p)) (K : Fld) (hr : IsHom (Gal K) r) (c : Matrix (Fin n) (Fin n) (Ql p)) :
    Subgroup G where
  carrier := {g | g ∈ Gal K ∧ (gen r g).val * c = c * (gen r g).val}
  one_mem' := ⟨(Gal K).one_mem, by rw [gen_one hr]; simp⟩
  mul_mem' := fun {x y} hx hy => ⟨(Gal K).mul_mem hx.1 hy.1, by
    rw [rmul hr hx.1 hy.1, mul_assoc, hy.2, ← mul_assoc, hx.2, mul_assoc]⟩
  inv_mem' := fun {x} hx => ⟨(Gal K).inv_mem hx.1, by
    have h1 := gen_inv hr hx.1
    have h2 := gen_inv' hr hx.1
    calc (gen r x⁻¹).val * c = (gen r x⁻¹).val * c * ((gen r x).val * (gen r x⁻¹).val) := by rw [h1, mul_one]
      _ = (gen r x⁻¹).val * (c * (gen r x).val) * (gen r x⁻¹).val := by simp only [mul_assoc]
      _ = (gen r x⁻¹).val * ((gen r x).val * c) * (gen r x⁻¹).val := by rw [hx.2]
      _ = c * (gen r x⁻¹).val := by rw [← mul_assoc, h2, one_mul]⟩

theorem isOpen_cent (k K : Fld) [FiniteDimensional ℚ K] (hK : Gal K ≤ Gal k) (hrep : IsRep (Gal k) r)
    (hr : IsHom (Gal K) r) (hn : 0 < n) {c : Matrix (Fin n) (Fin n) (Ql p)} (hc0 : c ≠ 0)
    (hev : ∀ g ∈ Gal K, ∃ a : Ql p, a ^ n = 1 ∧ (gen r g).val * (c * (gen r g⁻¹).val) = a • c) :
    IsOpen (galoisCentralizer r K hr c : Set G) := by
  classical
  set φ : G → Matrix (Fin n) (Fin n) (Ql p) := fun g => (gen r g).val * (c * (gen r g⁻¹).val)
  have h1 : ContinuousOn (fun g => (gen r g).val) (Gal K) := hrep.2.mono hK
  have h2 : ContinuousOn (fun g : G => (gen r g⁻¹).val) (Gal K) :=
    h1.comp continuous_inv.continuousOn fun g hg => (Gal K).inv_mem hg
  have hφ : ContinuousOn φ (Gal K) := h1.mul (continuousOn_const.mul h2)
  set T : Set (Matrix (Fin n) (Fin n) (Ql p)) :=
    (fun a : Ql p => a • c) '' {a | a ∈ (Polynomial.nthRoots n (1 : Ql p)).toFinset ∧ a ≠ 1}
  have hT : IsClosed T := (((Polynomial.nthRoots n (1 : Ql p)).toFinset.finite_toSet.subset
    fun a ha => ha.1).image _).isClosed
  have hsm : ∀ a b : Ql p, a • c = b • c → a = b := fun a b h => by
    by_contra hab
    apply hc0
    have : (a - b) • c = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)
  have e : (galoisCentralizer r K hr c : Set G) = (Gal K : Set G) ∩ φ ⁻¹' Tᶜ := by
    ext g
    constructor
    · rintro ⟨hg, hgc⟩
      refine ⟨hg, fun ⟨a, ha, hac⟩ => ha.2 (hsm a 1 ?_)⟩
      have hac' : a • c = φ g := hac
      rw [hac', one_smul]
      show (gen r g).val * (c * (gen r g⁻¹).val) = c
      rw [← mul_assoc, hgc, mul_assoc, gen_inv hr hg, mul_one]
    · rintro ⟨hg, hgT⟩
      obtain ⟨a, han, ha⟩ := hev g hg
      have ha1 : a = 1 := by
        by_contra hne
        refine hgT ⟨a, ⟨?_, hne⟩, ha.symm⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
        exact han
      rw [ha1, one_smul] at ha
      refine ⟨hg, ?_⟩
      calc (gen r g).val * c = (gen r g).val * (c * (gen r g⁻¹).val) * (gen r g).val := by
            rw [mul_assoc, mul_assoc, gen_inv' hr hg, mul_one]
        _ = c * (gen r g).val := by rw [ha]
  rw [e]
  exact hφ.isOpen_inter_preimage (isOpen_Gal K) hT.isOpen_compl
end

section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
open EichlerShimuraIwahori.AdjointCommonEigenvector
variable {p n : ℕ} [Fact p.Prime] {r : Rep n (Ol p)}

theorem comm_scalar (k K : Fld) [FiniteDimensional ℚ K] (hK : Gal K ≤ Gal k) (hrep : IsRep (Gal k) r)
    (hS : ∀ K' : Fld, FiniteDimensional ℚ K' → Gal K' ≤ Gal k → Irr (Gal K') (gen r)) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin n) (Ql p)) (hX : ∀ h ∈ hsub p K, X * (gen r h).val = (gen r h).val * X) :
    ∃ a : Ql p, X = a • 1 := by
  have hr : IsHom (Gal K) r := fun a ha b hb => hrep.1 a (hK ha) b (hK hb)
  have hn0 : (n : Ql p) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set Y := X - (X.trace / n) • (1 : Matrix (Fin n) (Fin n) (Ql p)) with hYdef
  have hY : Y ∈ tracelessCommutant p r K := by
    refine ⟨fun h hh => ?_, ?_⟩
    · rw [hYdef, sub_mul, mul_sub, hX h hh, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · rw [hYdef, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hn0, sub_self]
  suffices hY0 : Y = 0 from ⟨X.trace / n, sub_eq_zero.1 hY0⟩
  by_contra hY0
  have hW : tracelessCommutant p r K ≠ ⊥ := fun h => hY0 (by rw [h] at hY; exact (Submodule.mem_bot _).1 hY)
  obtain ⟨c, hc, hc0, hcev⟩ := common_eig {f | ∃ g ∈ Gal K, f = adConj r g} (tracelessCommutant p r K)
    (by rintro f ⟨g, hg, rfl⟩ v hv; exact ad_mem hr hg hv)
    (by rintro f ⟨g, hg, rfl⟩ f' ⟨g', hg', rfl⟩ v hv; exact ad_comm hr hg hg' hv) hW
  have hev : ∀ g ∈ Gal K, ∃ a : Ql p, (gen r g).val * (c * (gen r g⁻¹).val) = a • c := fun g hg => by
    obtain ⟨a, ha⟩ := hcev _ ⟨g, hg, rfl⟩
    exact ⟨a, ha⟩
  have hcomm : ∀ g ∈ Gal K, ∃ b : Ql p, c * (gen r g).val = b • ((gen r g).val * c) := fun g hg => by
    obtain ⟨b, hb⟩ := hev g⁻¹ ((Gal K).inv_mem hg)
    rw [inv_inv] at hb
    refine ⟨b, ?_⟩
    calc c * (gen r g).val = (gen r g).val * ((gen r g⁻¹).val * (c * (gen r g).val)) := by
          rw [← mul_assoc, gen_inv hr hg, one_mul]
      _ = (gen r g).val * (b • c) := by rw [hb]
      _ = b • ((gen r g).val * c) := by rw [mul_smul_comm]
  have hIrr := hS K inferInstance hK
  set V := LinearMap.ker (Matrix.toLin' c) with hV
  have hExp_neg_tsum_add_half_pairing : ∀ g ∈ Gal K, ∀ v ∈ V, (gen r g).val *ᵥ v ∈ V := by
    intro g hg v hv
    obtain ⟨b, hb⟩ := hcomm g hg
    rw [hV, LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hb, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]
  have hdet : c.det ≠ 0 := by
    rcases hIrr V hExp_neg_tsum_add_half_pairing with h | h
    · intro hd
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
      have hvV : v ∈ V := by rw [hV, LinearMap.mem_ker, Matrix.toLin'_apply]; exact hv
      rw [h] at hvV
      exact hv0 ((Submodule.mem_bot _).1 hvV)
    · exfalso
      apply hc0
      have h0 : Matrix.toLin' c = 0 := LinearMap.ker_eq_top.1 h
      exact Matrix.toLin'.injective (by rw [h0, map_zero])
  have hev' : ∀ g ∈ Gal K, ∃ a : Ql p, a ^ n = 1 ∧ (gen r g).val * (c * (gen r g⁻¹).val) = a • c := by
    intro g hg
    obtain ⟨a, ha⟩ := hev g hg
    refine ⟨a, ?_, ha⟩
    have hd := congrArg Matrix.det ha
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hd
    have h1 : (gen r g).val.det * (gen r g⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, gen_inv hr hg, Matrix.det_one]
    have h2 : (a ^ n - 1) * c.det = 0 := by linear_combination (-1 : Ql p) * hd + c.det * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hdet)
  have hO := isOpen_cent k K hK hrep hr hn hc0 hev'
  let Hc : ClosedSubgroup G := ⟨galoisCentralizer r K hr c, Subgroup.isClosed_of_isOpen _ hO⟩
  have hG : Gal (IntermediateField.fixedField (galoisCentralizer r K hr c)) = galoisCentralizer r K hr c :=
    InfiniteGalois.fixingSubgroup_fixedField Hc
  have hfin : FiniteDimensional ℚ (IntermediateField.fixedField (galoisCentralizer r K hr c)) := by
    apply (InfiniteGalois.isOpen_iff_finite _).1
    change IsOpen (Gal (IntermediateField.fixedField (galoisCentralizer r K hr c)) : Set G)
    rw [hG]; exact hO
  have hle : Gal (IntermediateField.fixedField (galoisCentralizer r K hr c)) ≤ Gal k := by
    rw [hG]; exact fun g hg => hK hg.1
  obtain ⟨a, ha⟩ := (hS _ hfin hle).schur hn c (fun g hg => by rw [hG] at hg; exact hg.2.symm)
  apply hc0
  have htr : c.trace = 0 := hc.2
  rw [ha, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have ha0 : a = 0 := (mul_eq_zero.1 htr).resolve_right hn0
  rw [ha, ha0, zero_smul]

theorem irr_span (k K : Fld) [FiniteDimensional ℚ K] (hK : Gal K ≤ Gal k) (hrep : IsRep (Gal k) r)
    (hS : ∀ K' : Fld, FiniteDimensional ℚ K' → Gal K' ≤ Gal k → Irr (Gal K') (gen r)) (hn : 0 < n) :
    Submodule.span (Ql p) ((fun g => (gen r g).val) '' (hsub p K : Set G)) = ⊤ := by
  have hr : IsHom (Gal K) r := fun a ha b hb => hrep.1 a (hK ha) b (hK hb)
  have hrH : IsHom (hsub p K) r := fun a ha b hb => hr a ha.1 b hb.1
  have : IsSemisimpleModule (BurnsideAdjoinedAlgebraSemisimple.adjAlg (hsub p K) (gen r)) (Fin n → Ql p) :=
    BurnsideAdjoinedAlgebraSemisimple.semis (gen_hom hr) (hsub_le_gal K) (fun g hg h hh => conj_mem_hsub hg hh) hn (hS K inferInstance hK)
  exact BurnsideAdjoinedAlgebraSemisimple.burnside_span_eq_top (hsub p K) (gen r) (gen_hom hrH) (comm_scalar k K hK hrep hS hn)
end

end EichlerShimuraIwahori.OpenCentraliserScalar
end
