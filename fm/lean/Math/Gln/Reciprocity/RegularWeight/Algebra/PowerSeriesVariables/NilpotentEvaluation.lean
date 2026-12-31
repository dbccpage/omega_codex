import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PolydiscDifferentialForms
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.VanishingVariables
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.MvPolynomial.Basic
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedPointRestriction
open MvPowerSeries MvPowerSeries.WithPiTopology

variable {σ O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O] [Finite σ] [DecidableEq σ]

def evalVariablesAt (V : Finset σ) (b : σ → O) (hb : ∀ s, IsTopologicallyNilpotent (b s)) :
    MvPowerSeries σ O →+* MvPowerSeries σ O :=
  (setVariablesZero V).comp (shift b hb)

theorem evalVariablesAt_C (V : Finset σ) (b : σ → O) (hb : ∀ s, IsTopologicallyNilpotent (b s)) (c : O) :
    evalVariablesAt V b hb (C c) = C c := by
  simp [evalVariablesAt, shift_C, setVariablesZero_C]

theorem evalVariablesAt_X (V : Finset σ) (b : σ → O) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (hb0 : ∀ s, s ∉ V → b s = 0) (s : σ) :
    evalVariablesAt V b hb (X s) = if s ∈ V then C (b s) else X s := by
  simp only [evalVariablesAt, RingHom.comp_apply, shift_X, map_add, setVariablesZero_C, setVariablesZero_X]
  by_cases hs : s ∈ V
  · simp [hs]
  · simp [hs, hb0 s hs]

theorem ker_evalVariablesAt (V : Finset σ) (b : σ → O) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (hb' : ∀ s, IsTopologicallyNilpotent ((-b) s)) (hb0 : ∀ s, s ∉ V → b s = 0) :
    RingHom.ker (evalVariablesAt V b hb) = Ideal.span ((fun s => (X s : MvPowerSeries σ O) - C (b s)) '' (V : Set σ)) := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have h1 := mem_span_X_of_setVariablesZero_eq_zero V (shift b hb f) hf
    have h2 := Ideal.mem_map_of_mem (shift (-b) hb') h1
    rw [shift_neg, Ideal.map_span, Set.image_image] at h2
    convert h2 using 3
    funext s
    rw [shift_X, Pi.neg_apply, map_neg, sub_eq_add_neg]
  · rw [Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, evalVariablesAt_X V b hb hb0, evalVariablesAt_C, if_pos (Finset.mem_coe.1 hs), sub_self]

end ShiftedPointRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedPointRestriction
open MvPowerSeries MvPowerSeries.WithPiTopology Filter

variable {σ τ O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O] [Finite σ] [Finite τ] [DecidableEq σ]

theorem continuous_setVariablesZero (V : Finset σ) : Continuous (setVariablesZero V : MvPowerSeries σ O → MvPowerSeries σ O) := by
  classical
  refine continuous_pi fun m => ?_
  change Continuous fun f => coeff m (setVariablesZero V f)
  simp_rw [coeff_setVariablesZero]
  split_ifs
  · exact continuous_coeff O m
  · exact continuous_const

theorem continuous_evalVariablesAt (V : Finset σ) (b : σ → O) (hb : ∀ s, IsTopologicallyNilpotent (b s)) :
    Continuous (evalVariablesAt V b hb) :=
  (continuous_setVariablesZero V).comp (shift_cont b hb)

def rhoPt (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) : σ → MvPowerSeries τ O := fun s =>
  if h : s ∈ V then C (b s) else X (e.symm ⟨s, h⟩)

theorem hasEvalRho (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V})
    (hb : ∀ s, IsTopologicallyNilpotent (b s)) : HasEval (rhoPt V b e) := by
  refine ⟨fun s => MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff ?_, ?_⟩
  · unfold rhoPt
    split_ifs
    · simpa using hb s
    · simpa using IsTopologicallyNilpotent.zero
  · rw [Filter.cofinite_eq_bot]; exact tendsto_bot

def evalToComplementRingHom (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s)) :
    MvPowerSeries σ O →+* MvPowerSeries τ O :=
  eval₂Hom continuous_C (hasEvalRho V b e hb)

theorem hasEvalIota (V : Finset σ) (e : τ ≃ {s // s ∉ V}) :
    HasEval (fun t => (X (e t).1 : MvPowerSeries σ O)) := by
  refine ⟨fun t => MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff ?_, ?_⟩
  · simpa using IsTopologicallyNilpotent.zero
  · rw [Filter.cofinite_eq_bot]; exact tendsto_bot

def iota (V : Finset σ) (e : τ ≃ {s // s ∉ V}) : MvPowerSeries τ O →+* MvPowerSeries σ O :=
  eval₂Hom continuous_C (hasEvalIota V e)

theorem rho_C (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (c : O) : evalToComplementRingHom V b e hb (C c) = C c := by
  simp [evalToComplementRingHom, coe_eval₂Hom]

theorem rho_X (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (s : σ) : evalToComplementRingHom V b e hb (X s) = rhoPt V b e s := by
  simp [evalToComplementRingHom, coe_eval₂Hom]

theorem iota_C (V : Finset σ) (e : τ ≃ {s // s ∉ V}) (c : O) : iota V e (C c) = (C c : MvPowerSeries σ O) := by
  simp [iota, coe_eval₂Hom]

theorem iota_X (V : Finset σ) (e : τ ≃ {s // s ∉ V}) (t : τ) :
    iota V e (X t) = (X (e t).1 : MvPowerSeries σ O) := by
  simp [iota, coe_eval₂Hom]

theorem rho_cont (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s)) :
    Continuous (evalToComplementRingHom V b e hb) := by
  rw [evalToComplementRingHom, coe_eval₂Hom]; exact continuous_eval₂ continuous_C (hasEvalRho V b e hb)

theorem iota_cont (V : Finset σ) (e : τ ≃ {s // s ∉ V}) : Continuous (iota (O := O) V e) := by
  rw [iota, coe_eval₂Hom]; exact continuous_eval₂ continuous_C (hasEvalIota V e)

theorem rho_iota (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (g : MvPowerSeries τ O) : evalToComplementRingHom V b e hb (iota V e g) = g := by
  have := homExt (f := (evalToComplementRingHom V b e hb).comp (iota V e)) (g := RingHom.id _)
    ((rho_cont V b e hb).comp (iota_cont V e)) continuous_id
    (fun c => by simp [iota_C, rho_C]) (fun t => by
      simp only [RingHom.comp_apply, iota_X, rho_X, rhoPt, RingHom.id_apply]
      rw [dif_neg (e t).2]
      simp)
  exact RingHom.congr_fun this g

theorem iota_rho (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (hb0 : ∀ s, s ∉ V → b s = 0) (f : MvPowerSeries σ O) : iota V e (evalToComplementRingHom V b e hb f) = evalVariablesAt V b hb f := by
  have := homExt (f := (iota V e).comp (evalToComplementRingHom V b e hb)) (g := evalVariablesAt V b hb)
    ((iota_cont V e).comp (rho_cont V b e hb)) (continuous_evalVariablesAt V b hb)
    (fun c => by simp [iota_C, rho_C, evalVariablesAt_C]) (fun s => by
      simp only [RingHom.comp_apply, rho_X, rhoPt, evalVariablesAt_X V b hb hb0]
      by_cases hs : s ∈ V
      · rw [dif_pos hs, if_pos hs, iota_C]
      · rw [dif_neg hs, if_neg hs, iota_X]
        simp)
  exact RingHom.congr_fun this f

theorem ker_rho (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (hb0 : ∀ s, s ∉ V → b s = 0) : RingHom.ker (evalToComplementRingHom V b e hb) = RingHom.ker (evalVariablesAt V b hb) := by
  ext f
  rw [RingHom.mem_ker, RingHom.mem_ker, ← iota_rho V b e hb hb0]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    have := congrArg (evalToComplementRingHom V b e hb) h
    rwa [rho_iota, map_zero] at this

theorem rho_surj (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s)) :
    Function.Surjective (evalToComplementRingHom V b e hb) := fun g => ⟨iota V e g, rho_iota V b e hb g⟩

end ShiftedPointRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedPointRestriction
open MvPowerSeries MvPowerSeries.WithPiTopology

variable {σ τ O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O] [Finite σ] [Finite τ] [DecidableEq σ]

def evalToComplementAlgHom (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s)) :
    MvPowerSeries σ O →ₐ[O] MvPowerSeries τ O :=
  { evalToComplementRingHom V b e hb with commutes' := fun c => rho_C V b e hb c }

theorem quoCore (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V})
    (hb : ∀ s, IsTopologicallyNilpotent (b s)) (hb' : ∀ s, IsTopologicallyNilpotent ((-b) s))
    (hb0 : ∀ s, s ∉ V → b s = 0) :
    Nonempty ((MvPowerSeries σ O ⧸
      Ideal.span ((fun s => (X s : MvPowerSeries σ O) - C (b s)) '' (V : Set σ))) ≃ₐ[O] MvPowerSeries τ O) := by
  have h : Ideal.span ((fun s => (X s : MvPowerSeries σ O) - C (b s)) '' (V : Set σ)) =
      RingHom.ker (evalToComplementAlgHom V b e hb) := by
    rw [← ker_evalVariablesAt V b hb hb' hb0, ← ker_rho V b e hb hb0]
    rfl
  exact ⟨(Ideal.quotientEquivAlgOfEq O h).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := evalToComplementAlgHom V b e hb) (rho_surj V b e hb))⟩

end ShiftedPointRestriction
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.AdicLimitSumFiniteness
open IsLocalRing

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]

theorem pow_smod_iff (J : Ideal A) (n : ℕ) (a b : A) :
    a ≡ b [SMOD (J ^ n • (⊤ : Submodule A A))] ↔ a - b ∈ J ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem mem_of_forall (x : A) (n : ℕ) (y : A) (h : ∀ k, ∃ z ∈ maximalIdeal A ^ k, y - z ∈ Ideal.span {x ^ n}) :
    y ∈ Ideal.span {x ^ n} := by
  set Q := A ⧸ Ideal.span {x ^ n}
  have hH : IsHausdorff (maximalIdeal A) Q := inferInstance
  have h0 : (Ideal.Quotient.mk (Ideal.span {x ^ n}) y) = 0 := by
    refine hH.haus' _ fun k => ?_
    obtain ⟨z, hz, hyz⟩ := h k
    rw [SModEq.sub_mem, sub_zero]
    have : Ideal.Quotient.mk (Ideal.span {x ^ n}) y = Ideal.Quotient.mk (Ideal.span {x ^ n}) z := by
      rw [Ideal.Quotient.eq]; exact hyz
    rw [this]
    have : (Ideal.Quotient.mk (Ideal.span {x ^ n}) z : Q) = z • (1 : Q) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hz trivial
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

theorem mem_top_pow_iff (I J : Ideal A) (n : ℕ) (y : A ⧸ I) :
    y ∈ (J ^ n • (⊤ : Submodule A (A ⧸ I))) ↔ ∃ a ∈ J ^ n, Ideal.Quotient.mk I a = y := by
  constructor
  · intro hy
    refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun u v hu hv => ?_)
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨a * z, Ideal.mul_mem_right _ _ ha, by rw [map_mul]; rfl⟩
    · obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  · rintro ⟨a, ha, rfl⟩
    have : Ideal.Quotient.mk I a = a • (1 : A ⧸ I) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [this]; exact Submodule.smul_mem_smul ha trivial

theorem isAdicComplete_quotient_module (I : Ideal A) (x : A) (hx : x ∈ maximalIdeal A) : IsAdicComplete (Ideal.span {x}) (A ⧸ I) := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (h ▸ (Ideal.span_le.2 (by simpa using hx))))
  refine { toIsHausdorff := IsHausdorff.of_isLocalRing _ _ hne, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  have hd : ∀ n, ∃ c : A, Ideal.Quotient.mk I (x ^ n * c) = f (n + 1) - f n := by
    intro n
    have h1 := (hf (Nat.le_succ n)).symm
    rw [SModEq.sub_mem, mem_top_pow_iff] at h1
    obtain ⟨a, ha, he⟩ := h1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    exact ⟨c, he⟩
  choose c hc using hd
  obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (f 0)
  set g : ℕ → A := fun n => a0 + ∑ i ∈ Finset.range n, x ^ i * c i with hg
  have hgf : ∀ n, Ideal.Quotient.mk I (g n) = f n := by
    intro n
    induction n with
    | zero => simp [hg, ha0]
    | succ n ih =>
      have : g (n + 1) = g n + x ^ n * c n := by
        simp only [hg, Finset.sum_range_succ]; ring
      rw [this, map_add, ih, hc]; ring
  have hgd : ∀ m n, m ≤ n → g n - g m ∈ Ideal.span {x ^ m} := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : g (n + 1) - g m = (g n - g m) + x ^ n * c n := by
        simp only [hg, Finset.sum_range_succ]; ring
      rw [this]
      refine add_mem ih (Ideal.mem_span_singleton.2 ?_)
      exact Dvd.dvd.mul_right (pow_dvd_pow x hmn) _
  have hxm : ∀ m, Ideal.span {x ^ m} ≤ maximalIdeal A ^ m := fun m =>
    Ideal.span_le.2 (by simpa using Ideal.pow_mem_pow hx m)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal A) g (fun {m n} hmn => by
    rw [pow_smod_iff, ← neg_sub]
    exact neg_mem (hxm m (hgd m n hmn)))
  refine ⟨Ideal.Quotient.mk I L, fun n => ?_⟩
  have hn : g n - L ∈ Ideal.span {x ^ n} := by
    refine mem_of_forall x n _ fun k => ⟨g (max n k) - L, ?_, ?_⟩
    · have := (pow_smod_iff _ _ _ _).1 (hL (max n k))
      exact Ideal.pow_le_pow_right (le_max_right n k) this
    · have : g n - L - (g (max n k) - L) = -(g (max n k) - g n) := by ring
      rw [this]; exact neg_mem (hgd n _ (le_max_left n k))
  rw [SModEq.sub_mem, mem_top_pow_iff]
  refine ⟨g n - L, by rw [Ideal.span_singleton_pow]; exact hn, ?_⟩
  rw [map_sub, hgf]

theorem isAdicComplete_quotient_span_singleton (I : Ideal A) (x : A) (hx : x ∈ maximalIdeal A) :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk I x}) (A ⧸ I) := by
  have h := (IsAdicComplete.map_algebraMap_iff (S := A ⧸ I) (M := A ⧸ I) (Ideal.span {x})).2 (isAdicComplete_quotient_module I x hx)
  rwa [Ideal.map_span, Set.image_singleton] at h

end
end ChangeOfWeight.AdicLimitSumFiniteness
end
section

namespace ChangeOfWeight.PolynomialEvaluationFiniteness

theorem fin_ev {A B V : Type} [CommRing A] [IsNoetherianRing A] [CommRing B] (σ : A →+* B) {Γ : Type}
    [Fintype Γ] (L : Γ → Type) [∀ γ, AddCommGroup (L γ)] [∀ γ, Module B (L γ)] (T : ∀ γ, Finset (L γ)) (π : B)
    (hspan : ∀ γ (x : L γ), ∃ coef : L γ → A, π • x = ∑ y ∈ T γ, σ (coef y) • y)
    (ev : MvPolynomial V A →+* B) (hev : ∀ r, ev (MvPolynomial.C r) = σ r) (w : ∀ γ, L γ) :
    ∃ s0 : Finset (MvPolynomial V A), ∀ g, ∃ coef : MvPolynomial V A → A, ∀ γ,
      (π * ev (g - ∑ y ∈ s0, MvPolynomial.C (coef y) * y)) • w γ = 0 := by
  classical
  letI : ∀ γ, Module A (L γ) := fun γ => Module.compHom (L γ) σ
  have hsm : ∀ γ (c : A) (x : L γ), c • x = σ c • x := fun _ _ _ => rfl
  let N : ∀ γ, Submodule A (L γ) := fun γ => Submodule.span A (T γ : Set (L γ))
  haveI : ∀ γ, IsNoetherian A (N γ) := fun γ =>
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (T γ).finite_toSet)
  have hmem : ∀ γ (x : L γ), π • x ∈ N γ := by
    intro γ x
    obtain ⟨coef, hx⟩ := hspan γ x
    rw [hx]
    exact Submodule.sum_mem _ fun y hy => by
      rw [← hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
  let b : MvPolynomial V A →ₗ[A] (∀ γ, N γ) :=
    { toFun := fun g γ => ⟨π • (ev g • w γ), hmem γ _⟩
      map_add' := fun g g' => funext fun γ => Subtype.ext (by
        show π • (ev (g + g') • w γ) = π • (ev g • w γ) + π • (ev g' • w γ)
        rw [map_add, add_smul, smul_add])
      map_smul' := fun r g => funext fun γ => Subtype.ext (by
        show π • (ev (r • g) • w γ) = σ r • π • (ev g • w γ)
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hev, mul_smul, smul_comm π (σ r)]) }
  have hb : ∀ g γ, ((b g γ : N γ) : L γ) = π • (ev g • w γ) := fun _ _ => rfl
  obtain ⟨T', hT'⟩ := IsNoetherian.noetherian (LinearMap.range b)
  let pre : (∀ γ, N γ) → MvPolynomial V A := fun z => if h : z ∈ LinearMap.range b then h.choose else 0
  have hpre : ∀ z ∈ T', b (pre z) = z := by
    intro z hz
    have h : z ∈ LinearMap.range b := hT' ▸ Submodule.subset_span hz
    simp only [pre, dif_pos h]
    exact h.choose_spec
  refine ⟨T'.image pre, fun g => ?_⟩
  have hg : b g ∈ Submodule.span A (T' : Set (∀ γ, N γ)) := hT'.symm ▸ LinearMap.mem_range_self b g
  obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hg
  refine ⟨fun y => f (b y), fun γ => ?_⟩
  have hinj : Set.InjOn pre T' := fun z hz z' hz' h => by rw [← hpre z hz, ← hpre z' hz', h]
  have key : b g = ∑ y ∈ T'.image pre, f (b y) • b y := by
    rw [Finset.sum_image hinj, ← hf]
    exact Finset.sum_congr rfl fun z hz => by rw [hpre z hz]
  have kγ := congrArg (fun F => ((F γ : N γ) : L γ)) key
  simp only [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul, hb, hsm] at kγ
  rw [map_sub, map_sum, mul_sub, sub_smul, Finset.mul_sum, Finset.sum_smul, mul_smul, kγ, sub_eq_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, hev, mul_left_comm, mul_smul, mul_smul]

end ChangeOfWeight.PolynomialEvaluationFiniteness
end
section

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

section
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] (s : R)

theorem awayLocalizedAddHom_of_eq_add (f g h : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (hg : ∀ x, g (s • x) = s • g x)
    (hh : ∀ x, h (s • x) = s • h x) (e : ∀ x, h x = f x + g x) (y : LocalizedModule (Submonoid.powers s) X) :
    IwahoriHeckeAction.awayLocalizedAddHom s h hh y = IwahoriHeckeAction.awayLocalizedAddHom s f hf y + IwahoriHeckeAction.awayLocalizedAddHom s g hg y := by
  induction y using LocalizedModule.induction_on with
  | h m t =>
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, LocalizedModule.mk_add_mk, e, ← smul_add,
      LocalizedModule.mk_cancel_common_left]

theorem awayLocalizedAddHom_of_eq_smul (f h : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (hh : ∀ x, h (s • x) = s • h x) (c : R)
    (e : ∀ x, h x = c • f x) (y : LocalizedModule (Submonoid.powers s) X) :
    IwahoriHeckeAction.awayLocalizedAddHom s h hh y = algebraMap R (Localization (Submonoid.powers s)) c • IwahoriHeckeAction.awayLocalizedAddHom s f hf y := by
  induction y using LocalizedModule.induction_on with
  | h m t =>
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul, e]

theorem awayLocalizedAddHom_of_eq_scalar (h : X →+ X) (hh : ∀ x, h (s • x) = s • h x) (c : R) (e : ∀ x, h x = c • x)
    (y : LocalizedModule (Submonoid.powers s) X) :
    IwahoriHeckeAction.awayLocalizedAddHom s h hh y = algebraMap R (Localization (Submonoid.powers s)) c • y := by
  induction y using LocalizedModule.induction_on with
  | h m t =>
    rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul, e]

theorem awayLocalizedAddHom_of_eq_comp (f g h : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (hg : ∀ x, g (s • x) = s • g x)
    (hh : ∀ x, h (s • x) = s • h x) (e : ∀ x, h x = f (g x)) (y : LocalizedModule (Submonoid.powers s) X) :
    IwahoriHeckeAction.awayLocalizedAddHom s h hh y = IwahoriHeckeAction.awayLocalizedAddHom s f hf (IwahoriHeckeAction.awayLocalizedAddHom s g hg y) := by
  induction y using LocalizedModule.induction_on with
  | h m t => rw [IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, IwahoriHeckeAction.awayLocalizedAddHom_mk, e]

theorem awayLocalizedAddHom_algebraMap_smul (f : X →+ X) (hf : ∀ x, f (s • x) = s • f x) (c : R) (hc : ∀ x, f (c • x) = c • f x)
    (y : LocalizedModule (Submonoid.powers s) X) :
    IwahoriHeckeAction.awayLocalizedAddHom s f hf (algebraMap R (Localization (Submonoid.powers s)) c • y) =
      algebraMap R (Localization (Submonoid.powers s)) c • IwahoriHeckeAction.awayLocalizedAddHom s f hf y := by
  rw [← Localization.mk_one_eq_algebraMap]
  exact IwahoriHeckeAction.awayLocalizedAddHom_mk_smul s f hf c hc 1 y

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
