import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.GeneralLinearLemmas
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Levi
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

open Filter Real
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Spectral.Facts

variable {K : Type} [Field K] [NumberField K] {n k l d N m : ℕ} {M Λ X : ℝ} {b : Place K → Fin d → ℂ} {ω : ℝ → ℂ}

theorem weighted_eigen {β : Place K → Fin n → ℂ} {φ : G K n → ℂ} (h : IsForm N β φ)
    (hb : ∀ v, Divides v N → b v = 0) {α : ℝ → ℝ} (hα : Weil.IsTest α) (x : ℝ) (g : G K n) :
    weighted (fun t => α (x - t)) b φ g = smoothSum α (tensor b β) x * φ g := by
  simpa only [weighted, sub_sub_eq_add_sub, add_sub_cancel_right] using
    Hecke.raise_eq_smoothSum hb h.eigen hα.2 (x + degree g) g

theorem lower_eq (F : G K n → ℂ) (g : G K n) : lower b F g = raise b (fun y => F (dual y)) (dual g) :=
  congrFun (Hecke.lower_eq b F) g

theorem automorphic_dual {F : G K n → ℂ} (h : IsAutomorphic F) : IsAutomorphic fun g => F (dual g) := fun γ g => by
  simp only [map_mul, dual_rat, h _]

private theorem weighted_eq (h : ∀ t, X < t → ω t = 0) : weighted ω b = Hecke.act (Hecke.weighted n b ω X) :=
  funext₂ (Hecke.raise_weight (fun t ht => not_lt.1 (mt (h t) ht)) b)

private theorem isCombination_act {S : Set (G K n)} {t} (h : Hecke.HasMass S M t) : IsCombination S M (Hecke.act t) := by
  obtain ⟨ι, _, w, r, mem, mass, rfl⟩ := h
  exact ⟨ι, .univ, w, r, fun i _ => mem i, mass, by ext F g; simp⟩

private theorem isHecke_act {t} (ht : t ∈ Hecke.algebra K n N)
    (h : Hecke.HasMass {r | r ∈ Hecke.away K n N ∧ |degree r| ≤ Λ} Λ t) : IsHecke N Λ (Hecke.act t) :=
  ⟨(isCombination_act h).mono (fun _ h => ⟨Hecke.displacement_eq_zero.2 h.1.1, h.2⟩) le_rfl, level_act ht,
    fun _ hv s _ => act_heckeAt ht hv s⟩

private theorem isHecke_conj {H : (G K n → ℂ) → G K n → ℂ} (h : IsHecke N Λ H) :
    IsHecke N Λ fun F g => conj (H (fun y => conj (F y)) g) := by
  have level {F : G K n → ℂ} (h : Level N F) : Level N fun y => conj (F y) := fun u l d g => congrArg conj (h u l d g)
  refine ⟨?_, fun hF => level (h.level (level hF)), fun v hv t F hF => ?_⟩
  · obtain ⟨ι, s, w, r, mem, mass, rfl⟩ := h.1
    exact ⟨ι, s, fun i => conj (w i), r, mem, by simpa, by simp⟩
  · have e (F : G K n → ℂ) : (fun y => conj (heckeAt v t F y)) = heckeAt v t fun y => conj (F y) := by
      ext y; simp only [heckeAt, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit v t), map_sum]
    rw [e, h.comm v hv t (level hF), e]

private theorem raise_levi {F : G K (k + l) → ℂ} {D : ℝ} (hb : Hecke.Omits N b) (hD : Hecke.DegreeLE D F) (hF : Hecke.IsSpherical N F)
    (inv : ∀ x g, F (radical k x * g) = F g) (g₁ : G K k) (g₂ : G K l) : raise b F (levi (g₁, g₂)) = raise b (fun y => raise b (fun z =>
      exp (l / 2 * (degree y - degree g₁) + -(k / 2) * (degree z - degree g₂)) * F (levi (y, z))) g₂) g₁ := by
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (exp_ne_zero _))
    ((Hecke.descend_raise (.inl ⟨rfl, inv⟩) hb hD hF (g₁, g₂)).trans ?_)
  simp only [Hecke.descend, ← Hecke.raise_const_mul, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]
  exact congrArg (raise b · g₁) (funext fun y => congrArg (raise b · g₂) (funext fun z => by congr 3; ring))

variable (K n k l d)

theorem exists_truncation : ∃ C : ℕ, ∀ b : Place K → Fin d → ℂ, (∀ v i, ‖b v i‖ ≤ 1) → ∀ X ≥ 1, ∃ T,
    IsCombination {r : G K n | 0 ≤ degree r} (exp (C * X)) T ∧
      ∀ F g, (∀ y, X < degree y - degree g → F y = 0) → raise b F g = T F g := by
  obtain ⟨C, h⟩ := Hecke.exists_hasMass_weighted (K := K) (n := n) (k := d)
  refine ⟨2 * C, fun b hb X hX => ⟨_, (isCombination_act (h 1 b 1 1 X (Hecke.omits_one b) hb (by simp) (by linarith))).mono
    (fun r hr => hr.2.2.1.1) ?_, fun F g zero =>
      Hecke.raise_eq_act (fun y hy => sub_le_iff_le_add'.1 (not_lt.1 (mt (zero y) hy))) b le_rfl⟩⟩
  rw [one_mul, exp_le_exp]; push_cast; nlinarith [C.cast_nonneg (α := ℝ)]

theorem exists_hecke : ∃ C : ℕ, ∀ (b : Place K → Fin d → ℂ) (N : ℕ) (ω : ℝ → ℂ) (X : ℝ), 1 ≤ X →
    (∀ v i, ‖b v i‖ ≤ 1) → (∀ v, Divides v N → b v = 0) → (∀ t, ‖ω t‖ ≤ X) → (∀ t, X < t → ω t = 0) →
    ∃ H' : (G K n → ℂ) → G K n → ℂ, IsHecke (n := n) N (exp (C * X)) (weighted ω b) ∧ IsHecke N (exp (C * X)) H' ∧
      IsAdjoint N (weighted ω b) H' := by
  obtain ⟨C, h⟩ := Hecke.exists_hasMass_weighted (K := K) (n := n) (k := d)
  refine ⟨2 * C + 1, fun b N ω X hX hb omits le zero => ?_⟩
  have big : X * exp (C * (X + 1)) ≤ exp ((2 * C + 1 : ℕ) * X) := by
    refine (mul_le_mul_of_nonneg_right ((lt_add_one X).le.trans (add_one_le_exp X)) (exp_nonneg _)).trans ?_
    rw [← exp_add, exp_le_exp]; push_cast; nlinarith [C.cast_nonneg (α := ℝ)]
  generalize exp ((2 * C + 1 : ℕ) * X) = Λ at big
  have mass := (h N b ω X X omits hb (fun _ _ => le _) (by linarith)).mono (s' := {r | r ∈ Hecke.away K n N ∧ |degree r| ≤ Λ})
    (fun r hr => ⟨hr.1, (abs_of_nonneg hr.2.2.1.1).trans_le (hr.2.2.1.2.trans
      ((le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))).trans big))⟩) big
  have mem := Hecke.weighted_mem (n := n) omits ω X
  rw [weighted_eq zero]
  refine ⟨_, isHecke_act mem mass, isHecke_conj (isHecke_act (Hecke.dual_mem_algebra mem)
    (mass.push dual fun r hr => ⟨Hecke.dual_mem_away hr.1, by simpa using hr.2⟩)), fun f left right => ?_⟩
  simp only [Complex.conj_conj, Hecke.act_dual, map_one]
  exact mass.act_congr fun r hr => by
    rw [one_mul, (Hecke.isSpherical_of_level left).transpose_eq (Hecke.isSpherical_of_level right) hr.1]

theorem oscillation_comp_dual : ∃ c > 0, ∀ m, ∀ᶠ N in divisible, ∀ M (F : G K n → ℂ), HasOscillation N m M F → HasOscillation (N ^ c) m M fun g => F (dual g) :=
  ⟨2, two_pos, fun _ => (eventually_ge_nat (2 * n + 2)).mono fun N big _ _ h => sq N ▸ h.dual (by omega) big⟩

theorem oscillation_smoothTransition_mul : ∃ c > 0, ∀ m, ∀ᶠ N in divisible, ∀ t M (F : G K n → ℂ), HasOscillation N m M F →
    HasOscillation (N ^ c) m M fun g => smoothTransition (degree g - t) * F g := by
  refine ⟨2, two_pos, fun m => ?_⟩
  have weight := eventually_oscillation_weight (K := K) (n := n) (χ := Complex.ofRealLI ∘ smoothTransition)
    (Complex.ofRealLI.contDiff.comp smoothTransition.contDiff) one_pos
    (fun t => (Complex.norm_of_nonneg (smoothTransition.nonneg t)).trans_le (smoothTransition.le_one t))
    (fun i => (Weil.exists_abs_iteratedDeriv_smoothTransition_le i).imp fun C h t => by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        (smoothTransition.contDiffAt (n := i)) le_rfl, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact h t) m
  filter_upwards [divisible_le_atTop weight, eventually_ge_nat 1, eventually_ge_nat (3 ^ m)] with N h pos big t M F osc
  exact sq N ▸ ((h t).mul_of_le osc pos big).mono (one_mul M).le

theorem exists_descent : ∃ c > 0, ∀ m > 0, ∀ᶠ N in divisible, ∀ (b : Place K → Fin d → ℂ) (ω : ℝ → ℂ) (F : G K (k + l) → ℂ) (M : ℝ),
    (∀ v, Divides v N → b v = 0) → (∃ X, ∀ t, X < t → ω t = 0) → IsParabolic k F → HasOscillation N m M F → ∀ g,
    ∃ (f : G K k → G K l → ℂ) (g₁ : G K k) (g₂ : G K l), (∀ z, IsAutomorphic (f · z) ∧ HasOscillation (N ^ c) m M (f · z)) ∧
      (∀ y, IsAutomorphic (f y) ∧ HasOscillation (N ^ c) m M (f y)) ∧
      weighted ω b F g = raise b (fun y => raise b (fun z =>
        exp (l / 2 * (degree y - degree g₁) + -(k / 2) * (degree z - degree g₂)) *
          ω (degree y - degree g₁ + (degree z - degree g₂)) * f y z) g₂) g₁ := by
  refine ⟨3, three_pos, fun m hm => (eventually_ge_nat (k + l)).mono fun N big b ω F M omits ⟨X, zero⟩ par osc g => ?_⟩
  obtain ⟨x, ⟨g₁, g₂⟩, κ, hκ, rfl⟩ := exists_radical_mul_levi_mul g
  have hasOscillation_comp_mean : HasOscillation (N ^ 3) m M fun g => F (g * κ) := pow_succ' N 2 ▸ osc.right (hκ.mem_ball N big)
  have aut (γ δ) (y : G K k) (z : G K l) : F (levi (rat K γ * y, rat K δ * z) * κ) = F (levi (y, z) * κ) := by
    rw [← Prod.mk_mul_mk, map_mul, ← rat_levi (γ, δ), mul_assoc, par.rational]
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [val_levi]
  refine ⟨fun y z => F (levi (y, z) * κ), g₁, g₂, fun z => ⟨fun γ y => by simpa using aut γ 1 y z, hasOscillation_comp_mean.levi_left z⟩,
    fun y => ⟨fun δ z => by simpa using aut 1 δ y z, hasOscillation_comp_mean.levi_right y⟩, ?_⟩
  have sph := Hecke.isSpherical_of_oscillation osc hm
  have unit := Hecke.mem_unitsOff_of_hasLevel (N := N) hκ.level
  rw [weighted_eq zero, mul_assoc, Hecke.act_left, funext (par.radical x), Hecke.act_right (Hecke.weighted_mem omits ω X) sph unit,
    ← weighted_eq zero, weighted, raise_levi (D := X + degree (levi (g₁, g₂))) omits
      (fun y hy => sub_le_iff_le_add.1 (not_lt.1 (mt (zero _) (left_ne_zero_of_mul hy))))
      ((Hecke.isSpherical_degree fun t => ω (t - degree (levi (g₁, g₂)))).comp₂ (sph.right unit) (· * ·))
      fun x g => by simp only [degree_mul, degree_radical, zero_add, mul_assoc, par.radical]]
  simp only [degree_levi, add_sub_add_comm, mul_assoc]

end FontaineMazurTheory.Automorphy.Spectral.Facts
