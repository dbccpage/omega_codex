import Gln.GaussianModel.Varieties.CycleClasses.Norm
import Gln.GaussianModel.Varieties.CycleClasses.AuerbachLemma

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety

variable {F F' R : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {X Y Z : Variety Qbar} {S T U : Blocks} [e : Embedded X S] [Embedded Y T] [Embedded Z U] (γ : Germs F R)

variable (R X) in
theorem Λ.exists_frame (u : S.ι → ℕ) : ∃ f : ClassSpace X R ≃ₗ[ℝ] Fin (Module.finrank ℝ (ClassSpace X R)) → ℝ, (∀ i, 0 < u i) →
    ∀ x, ‖f x‖ * S.vol (u ·) ≤ e.norm R u x ∧ e.norm R u x ≤ Module.finrank ℝ (ClassSpace X R) * (‖f x‖ * S.vol (u ·)) := by
  by_cases h : ∀ i, 0 < u i
  · obtain ⟨f, hf⟩ := Class.exists_frame (e.norm R u) fun _ => e.norm_eq_zero h
    have p : 0 < S.vol (u ·) := S.vol_pos fun i => Nat.cast_pos.2 (h i)
    refine ⟨f ≪≫ₗ .smulOfNeZero ℝ _ _ (inv_ne_zero p.ne'), fun _ x => ?_⟩
    simpa [norm_smul, abs_of_pos p, inv_mul_eq_div, p.ne'] using hf x
  · exact ⟨(Module.finBasis ℝ _).equivFun, fun a => (h a).elim⟩

variable (X) in
def Λ.frame (n : ℕ) : ClassSpace X R ≃ₗ[ℝ] Λ X γ := (Λ.exists_frame R X (S.units n)).choose

theorem Λ.norm_frame {n : ℕ} (h : 0 < n) (x : ClassSpace X R) : ‖frame X γ n x‖ * S.volAt n ≤ e.norm R (S.units n) x ∧
    e.norm R (S.units n) x ≤ Module.finrank ℝ (ClassSpace X R) * (‖frame X γ n x‖ * S.volAt n) := by
  have := (Λ.exists_frame R X (S.units n)).choose_spec (S.units_pos h) x
  rw [show S.volAt n = S.vol fun i => (S.units n i : ℕ) by simp [Blocks.volAt]]
  exact this

variable {γ} in
def Λ.lift (a : Λ X γ) (i : ℕ) : ClassSpace X R := (frame X γ (γ.n i)).symm a

namespace Germs

def LimCl (x : ℕ → ClassSpace X R) (a : Λ X γ) : Prop := Tendsto (fun i => Λ.frame X γ (γ.n i) (x i)) γ.filter (𝓝 a)

def limCl (x : ℕ → ClassSpace X R) : Λ X γ := limUnder γ.filter fun i => Λ.frame X γ (γ.n i) (x i)

variable {γ} {x y : ℕ → ClassSpace X R} {a b : Λ X γ}

theorem _root_.GaussianVarieties.Λ.lim (a : Λ X γ) : γ.LimCl a.lift a := by simp [LimCl, Λ.lift]

theorem limCl_zero_iff : γ.LimCl x 0 ↔ Tendsto (fun i => e.norm R (S.units (γ.n i)) (x i) / S.volAt (γ.n i)) γ.filter (𝓝 0) := by
  rw [LimCl, tendsto_zero_iff_norm_tendsto_zero]
  refine ⟨fun h => squeeze_zero (fun i => div_nonneg (apply_nonneg ..) (γ.volAt_pos S i).le) (fun i => ?_)
    (by simpa using h.const_mul (Module.finrank ℝ (ClassSpace X R) : ℝ)), squeeze_zero (fun _ => norm_nonneg _) fun i => ?_⟩
  · rw [div_le_iff₀ (γ.volAt_pos S i), mul_assoc]; exact (Λ.norm_frame γ (γ.pos i) _).2
  · exact (le_div_iff₀ (γ.volAt_pos S i)).2 (Λ.norm_frame γ (γ.pos i) _).1

theorem BoundedCl.lim (h : γ.BoundedCl x) : γ.LimCl x (γ.limCl x) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨a, -, l⟩ := (isCompact_closedBall (0 : Λ X γ) C).ultrafilter_le_nhds' (γ.filter.map fun i => Λ.frame X γ (γ.n i) (x i)) <|
    h.mono fun i h => mem_closedBall_zero_iff.2 (le_of_mul_le_mul_right ((Λ.norm_frame γ (γ.pos i) _).1.trans h) (γ.volAt_pos S i))
  exact tendsto_nhds_limUnder ⟨a, l⟩

namespace LimCl

theorem bounded (h : γ.LimCl x a) : γ.BoundedCl x :=
  ⟨Module.finrank ℝ (ClassSpace X R) * (‖a‖ + 1), (Tendsto.norm h |>.eventually_le_const (lt_add_one _)).mono fun i l =>
    (Λ.norm_frame γ (γ.pos i) _).2.trans (by have := γ.volAt_pos S i; rw [mul_assoc]; gcongr)⟩

theorem congr' (h : γ.LimCl x a) (p : ∀ᶠ i in γ.filter, x i = y i) : γ.LimCl y a := Tendsto.congr' (p.mono fun _ p => by simp only [p]) h

theorem congr (h : γ.LimCl x a) (p : ∀ i, x i = y i) : γ.LimCl y a := h.congr' (.of_forall p)

theorem unique' (h : γ.LimCl x a) (h' : γ.LimCl y b) (p : ∀ᶠ i in γ.filter, x i = y i) : a = b := tendsto_nhds_unique (h.congr' p) h'

theorem unique (h : γ.LimCl x a) (h' : γ.LimCl y b) (p : ∀ i, x i = y i) : a = b := h.unique' h' (.of_forall p)

theorem limCl_eq (h : γ.LimCl x a) : γ.limCl x = a := Tendsto.limUnder_eq h

theorem zero : γ.LimCl (fun _ => (0 : ClassSpace X R)) 0 := by simp [LimCl]

theorem add (h : γ.LimCl x a) (h' : γ.LimCl y b) : γ.LimCl (fun i => x i + y i) (a + b) := by simpa [LimCl] using Tendsto.add h h'

theorem neg (h : γ.LimCl x a) : γ.LimCl (fun i => -x i) (-a) := by simpa [LimCl] using Tendsto.neg h

theorem sub (h : γ.LimCl x a) (h' : γ.LimCl y b) : γ.LimCl (fun i => x i - y i) (a - b) := by simpa [LimCl] using Tendsto.sub h h'

theorem smul {c : ℕ → ℝ} {t : ℝ} (h : γ.LimCl x a) (l : Tendsto c γ.filter (𝓝 t)) : γ.LimCl (fun i => c i • x i) (t • a) := by
  simpa [LimCl] using l.smul h

theorem const_smul (h : γ.LimCl x a) (t : ℝ) : γ.LimCl (fun i => t • x i) (t • a) := h.smul tendsto_const_nhds

theorem sum {ι : Type*} (s : Finset ι) {x : ι → ℕ → ClassSpace X R} {a : ι → Λ X γ} (h : ∀ j ∈ s, γ.LimCl (x j) (a j)) :
    γ.LimCl (fun i => ∑ j ∈ s, x j i) (∑ j ∈ s, a j) := by simpa [LimCl] using tendsto_finsetSum s h

theorem cast {x : ℕ → ClassSpace X R} (h : γ.LimCl (fun i => x (γ.n i)) a) (γ' : Germs F' R) (l : Tendsto γ'.n γ'.filter (map γ.n γ.filter)) :
    γ'.LimCl (fun i => x (γ'.n i)) (Λ.cast γ γ' a) := (tendsto_map'_iff (f := fun n => Λ.frame X γ n (x n)) (g := γ.n) |>.2 h).comp l

end LimCl

theorem boundedCl_iff : γ.BoundedCl x ↔ ∃ a, γ.LimCl x a := ⟨fun h => ⟨_, h.lim⟩, fun ⟨_, h⟩ => h.bounded⟩

theorem BoundedCl.congr (h : γ.BoundedCl x) (p : ∀ i, x i = y i) : γ.BoundedCl y := (h.lim.congr p).bounded

theorem exists_linear (f : ℕ → ClassSpace X R →ₗ[ℝ] ClassSpace Y R) (h : ∀ x, γ.BoundedCl x → γ.BoundedCl fun i => f i (x i)) :
    ∃ g : Λ X γ →L[ℝ] Λ Y γ, ∀ x a, γ.LimCl x a → γ.LimCl (fun i => f i (x i)) (g a) := by
  let b := Module.finBasis ℝ (Λ X γ)
  refine ⟨(b.constr ℝ fun j => γ.limCl fun i => f i ((b j).lift i)).toContinuousLinearMap, fun x a l => ?_⟩
  rw [LinearMap.coe_toContinuousLinearMap', b.constr_apply_fintype ℝ]
  refine (LimCl.sum _ fun j _ => (h _ (b j).lim.bounded).lim.smul (((b.coord j).continuous_of_finiteDimensional.tendsto a).comp l)).congr fun i => ?_
  simp only [Λ.lift, ← map_smul, ← map_sum]; simp

theorem exists_form (f : ℕ → ClassSpace X R →ₗ[ℝ] ℝ) (h : ∀ x, γ.BoundedCl x → ∃ C, ∀ᶠ i in γ.filter, |f i (x i)| ≤ C) :
    ∃ g : Λ X γ →L[ℝ] ℝ, ∀ x a, γ.LimCl x a → Tendsto (fun i => f i (x i)) γ.filter (𝓝 (g a)) := by
  let b := Module.finBasis ℝ (Λ X γ)
  have this (j) : ∃ t, Tendsto (fun i => f i ((b j).lift i)) γ.filter (𝓝 t) :=
    have ⟨C, h⟩ := h _ (b j).lim.bounded
    ((isCompact_closedBall (0 : ℝ) C).ultrafilter_le_nhds' (γ.filter.map fun i => f i ((b j).lift i)) (h.mono fun _ => (mem_closedBall_zero_iff (E := ℝ)).2)).imp fun _ => And.right
  choose t ht using this
  refine ⟨(b.constr ℝ t).toContinuousLinearMap, fun x a l => ?_⟩
  rw [LinearMap.coe_toContinuousLinearMap', b.constr_apply_fintype ℝ]
  refine (tendsto_finsetSum _ fun j _ => (((b.coord j).continuous_of_finiteDimensional.tendsto a).comp l).smul (ht j)).congr fun i => ?_
  simp only [Λ.lift, ← map_smul, ← map_sum]; simp

theorem exists_bilinear (f : ℕ → ClassSpace X R →ₗ[ℝ] ClassSpace Y R →ₗ[ℝ] ClassSpace Z R) (h : ∀ x y, γ.BoundedCl x → γ.BoundedCl y → γ.BoundedCl fun i => f i (x i) (y i)) :
    ∃ g : Λ X γ →L[ℝ] Λ Y γ →L[ℝ] Λ Z γ, ∀ x a y b, γ.LimCl x a → γ.LimCl y b → γ.LimCl (fun i => f i (x i) (y i)) (g a b) := by
  let b := Module.finBasis ℝ (Λ X γ)
  choose g hg using fun j => exists_linear (γ := γ) (fun i => f i ((b j).lift i)) fun y => h _ y (b j).lim.bounded
  refine ⟨(b.constr ℝ g).toContinuousLinearMap, fun x a y c l l' => ?_⟩
  rw [LinearMap.coe_toContinuousLinearMap', b.constr_apply_fintype ℝ, sum_apply]
  refine (LimCl.sum _ fun j _ => (hg j y c l').smul (((b.coord j).continuous_of_finiteDimensional.tendsto a).comp l)).congr fun i => ?_
  simp only [Λ.lift, ← LinearMap.smul_apply, ← LinearMap.sum_apply, ← map_smul (f i), ← map_smul (Λ.frame X γ _).symm, ← map_sum]; simp

end Germs

theorem Λ.lim_const (h : ∀ i, S.moving i = false) (x : ClassSpace X R) : γ.LimCl (fun _ => x) (frame X γ 1 x) :=
  tendsto_const_nhds.congr fun i => congrArg (fun u => (Λ.exists_frame R X u).choose x) (funext fun j => by simp [Blocks.units, h])

theorem Blocks.volAt_fixed (h : ∀ i, S.moving i = false) (n : ℕ) : S.volAt n = 1 := by simp [volAt, vol, units, h]

end GaussianVarieties
