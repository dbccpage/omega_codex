import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.EvaluationHom
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Matrix.Mul
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UnitriangularElimination
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

noncomputable section
namespace PhiModuleTheory.RestrictedSeriesMatrixEvaluation
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

section
variable {O : Type} [CommRing O] {ϖ : O} {ι : Type}

theorem resSum {κ : Type} (s : Finset κ) (f : κ → MvPowerSeries ι O)
    (h : ∀ k ∈ s, IsRes (Ideal.span {ϖ}) (f k)) : IsRes (Ideal.span {ϖ}) (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isRes_C (I := Ideal.span {ϖ}) (ι := ι) (0 : O))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem resProd {κ : Type} (s : Finset κ) (f : κ → MvPowerSeries ι O)
    (h : ∀ k ∈ s, IsRes (Ideal.span {ϖ}) (f k)) : IsRes (Ideal.span {ϖ}) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isRes_C (I := Ideal.span {ϖ}) (ι := ι) (1 : O))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem resPow {f : MvPowerSeries ι O} (hf : IsRes (Ideal.span {ϖ}) f) (k : ℕ) :
    IsRes (Ideal.span {ϖ}) (f ^ k) := by
  have := resProd (Finset.range k) (fun _ => f) (fun _ _ => hf)
  simpa using this

variable [IsAdicComplete (Ideal.span {ϖ}) O]

theorem evZero (y : ι → O) : evF (Ideal.span {ϖ}) (0 : MvPowerSeries ι O) y = 0 := by
  simpa using restricted_eval_C (I := Ideal.span {ϖ}) (0 : O) y

theorem evOne (y : ι → O) : evF (Ideal.span {ϖ}) (1 : MvPowerSeries ι O) y = 1 := by
  simpa using restricted_eval_C (I := Ideal.span {ϖ}) (1 : O) y

theorem evSum {κ : Type} (s : Finset κ) (f : κ → MvPowerSeries ι O)
    (h : ∀ k ∈ s, IsRes (Ideal.span {ϖ}) (f k)) (y : ι → O) :
    evF (Ideal.span {ϖ}) (∑ k ∈ s, f k) y = ∑ k ∈ s, evF (Ideal.span {ϖ}) (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evZero y
  | insert a s ha ih =>
    have h' : ∀ k ∈ s, IsRes (Ideal.span {ϖ}) (f k) := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, restricted_eval_add (h a (Finset.mem_insert_self a s)) (resSum s f h'), ih h']

theorem evProd {κ : Type} (s : Finset κ) (f : κ → MvPowerSeries ι O)
    (h : ∀ k ∈ s, IsRes (Ideal.span {ϖ}) (f k)) (y : ι → O) :
    evF (Ideal.span {ϖ}) (∏ k ∈ s, f k) y = ∏ k ∈ s, evF (Ideal.span {ϖ}) (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evOne y
  | insert a s ha ih =>
    have h' : ∀ k ∈ s, IsRes (Ideal.span {ϖ}) (f k) := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, restricted_eval_mul (h a (Finset.mem_insert_self a s)) (resProd s f h'), ih h']

theorem evSub {f g : MvPowerSeries ι O} (hf : IsRes (Ideal.span {ϖ}) f) (hg : IsRes (Ideal.span {ϖ}) g) (y : ι → O) :
    evF (Ideal.span {ϖ}) (f - g) y = evF (Ideal.span {ϖ}) f y - evF (Ideal.span {ϖ}) g y := by
  have hng : IsRes (Ideal.span {ϖ}) (-g) := by
    have := (isRes_C (I := Ideal.span {ϖ}) (ι := ι) (-1 : O)).mul hg
    simpa using this
  have e1 := restricted_eval_add hg hng y
  rw [add_neg_cancel, evZero] at e1
  rw [sub_eq_add_neg, restricted_eval_add hf hng, sub_eq_add_neg]
  linear_combination -e1

theorem restrictedEval_C_mul (a : O) {f : MvPowerSeries ι O} (hf : IsRes (Ideal.span {ϖ}) f) (y : ι → O) :
    evF (Ideal.span {ϖ}) (MvPowerSeries.C a * f) y = a * evF (Ideal.span {ϖ}) f y := by
  rw [restricted_eval_mul (isRes_C a) hf, restricted_eval_C]

theorem evPow {f : MvPowerSeries ι O} (hf : IsRes (Ideal.span {ϖ}) f) (k : ℕ) (y : ι → O) :
    evF (Ideal.span {ϖ}) (f ^ k) y = evF (Ideal.span {ϖ}) f y ^ k := by
  have := evProd (Finset.range k) (fun _ => f) (fun _ _ => hf) y
  simpa using this


theorem evInv {f g : MvPowerSeries ι O} (hf : IsRes (Ideal.span {ϖ}) f) (hg : IsRes (Ideal.span {ϖ}) g)
    (h : f * g = 1) (y : ι → O) : evF (Ideal.span {ϖ}) f y * evF (Ideal.span {ϖ}) g y = 1 := by
  rw [← restricted_eval_mul hf hg, h, evOne]

theorem evMat {n : ℕ} (M M' : Matrix (Fin n) (Fin n) (MvPowerSeries ι O))
    (hM : ∀ i j, IsRes (Ideal.span {ϖ}) (M i j)) (hM' : ∀ i j, IsRes (Ideal.span {ϖ}) (M' i j)) (y : ι → O) :
    (M * M').map (fun f => evF (Ideal.span {ϖ}) f y) =
      M.map (fun f => evF (Ideal.span {ϖ}) f y) * M'.map (fun f => evF (Ideal.span {ϖ}) f y) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [evSum _ _ (fun k _ => (hM i k).mul (hM' k j))]
  exact Finset.sum_congr rfl fun k _ => restricted_eval_mul (hM i k) (hM' k j) y

theorem truncDvd {f : MvPowerSeries ι O} (hf : IsRes (Ideal.span {ϖ}) f) (y : ι → O) (R : ℕ)
    (S : Finset (ι →₀ ℕ)) (hS : ∀ l ∉ S, ϖ ^ R ∣ MvPowerSeries.coeff l f) :
    ϖ ^ R ∣ ∑ l ∈ S, MvPowerSeries.coeff l f * (l.prod fun x k => y x ^ k) - evF (Ideal.span {ϖ}) f y := by
  have h := (isLimSum_nsum (hf.isNull_terms y)).sub_mem (k := R) (S := S) fun l hl => by
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.2 (dvd_mul_of_dvd_left (hS l hl) _)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  exact h
end

end PhiModuleTheory.RestrictedSeriesMatrixEvaluation

end
end
section

noncomputable section
namespace PhiModuleTheory.PowerSeriesDecay
open ChangeOfWeight

section
variable {A : Type} [CommRing A] {ι : Type}

def Decay (ϖ : A) (w : ι → ℕ) (c : ℕ) (o : ℤ) (f : MvPowerSeries ι A) : Prop :=
  ∀ (l : ι →₀ ℕ) (r : ℕ), o + c * r ≤ (weightedDegree w l : ℤ) + c - 1 → ϖ ^ r ∣ MvPowerSeries.coeff l f

variable {ϖ : A} {w : ι → ℕ} {c : ℕ}

theorem weightedDegree_add (w : ι → ℕ) (a b : ι →₀ ℕ) : weightedDegree w (a + b) = weightedDegree w a + weightedDegree w b := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem wdeg_finsupp_single (w : ι → ℕ) (i : ι) (k : ℕ) : weightedDegree w (Finsupp.single i k) = w i * k := by
  unfold weightedDegree; simp

theorem weightedDegree_zero (w : ι → ℕ) : weightedDegree w (0 : ι →₀ ℕ) = 0 := by
  unfold weightedDegree; simp

theorem degLe (hw : ∀ i, 0 < w i) (l : ι →₀ ℕ) : l.degree ≤ weightedDegree w l := by
  rw [Finsupp.degree_apply]
  unfold weightedDegree Finsupp.sum
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hw i)

theorem finDeg [Finite ι] (hw : ∀ i, 0 < w i) (d : ℕ) : {l : ι →₀ ℕ | weightedDegree w l ≤ d}.Finite :=
  (Finsupp.finite_of_degree_le d).subset fun l hl => (degLe hw l).trans hl

theorem Decay.mono {o o' : ℤ} {f : MvPowerSeries ι A} (h : Decay ϖ w c o f) (ho : o ≤ o') : Decay ϖ w c o' f :=
  fun l r hr => h l r (by linarith)

theorem decay_zero (o : ℤ) : Decay ϖ w c o (0 : MvPowerSeries ι A) := fun l r _ => by simp

theorem Decay.add {o : ℤ} {f g : MvPowerSeries ι A} (hf : Decay ϖ w c o f) (hg : Decay ϖ w c o g) :
    Decay ϖ w c o (f + g) := fun l r hr => by rw [map_add]; exact dvd_add (hf l r hr) (hg l r hr)

theorem Decay.neg {o : ℤ} {f : MvPowerSeries ι A} (hf : Decay ϖ w c o f) : Decay ϖ w c o (-f) :=
  fun l r hr => by rw [map_neg]; exact (dvd_neg).2 (hf l r hr)

theorem Decay.sub {o : ℤ} {f g : MvPowerSeries ι A} (hf : Decay ϖ w c o f) (hg : Decay ϖ w c o g) :
    Decay ϖ w c o (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Decay.sum {o : ℤ} {κ : Type} (s : Finset κ) (f : κ → MvPowerSeries ι A) (h : ∀ k ∈ s, Decay ϖ w c o (f k)) :
    Decay ϖ w c o (∑ k ∈ s, f k) := fun l r hr => by
  rw [map_sum]; exact Finset.dvd_sum fun k hk => h k hk l r hr

theorem smallR {r : ℕ} (hr : (c : ℤ) * r ≤ c - 1) : r = 0 := by
  rcases Nat.eq_zero_or_pos r with h | h
  · exact h
  · exfalso
    have : (c : ℤ) ≤ c * r := le_mul_of_one_le_right (by positivity) (by exact_mod_cast h)
    linarith

theorem decay_C (a : A) : Decay ϖ w c 0 (MvPowerSeries.C a : MvPowerSeries ι A) := by
  classical
  intro l r hr
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h
    rw [weightedDegree_zero] at hr
    rw [smallR (c := c) (r := r) (by simpa using hr), pow_zero]; exact one_dvd _
  · exact dvd_zero _

theorem dcOne : Decay ϖ w c 0 (1 : MvPowerSeries ι A) := by
  rw [← map_one (MvPowerSeries.C (σ := ι) (R := A))]; exact decay_C 1

theorem decay_X (i : ι) : Decay ϖ w c (w i) (MvPowerSeries.X i : MvPowerSeries ι A) := by
  classical
  intro l r hr
  rw [MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h
    rw [wdeg_finsupp_single, mul_one] at hr
    rw [smallR (c := c) (r := r) (by linarith), pow_zero]
  · exact dvd_zero _

theorem Decay.decay_C_pow_mul {o : ℤ} {f : MvPowerSeries ι A} (h : Decay ϖ w c o f) (a : A) (k : ℕ) :
    Decay ϖ w c (o - c * k) (MvPowerSeries.C (ϖ ^ k * a) * f) := by
  intro l r hr
  rw [MvPowerSeries.coeff_C_mul]
  rcases le_or_gt r k with hrk | hrk
  · exact (pow_dvd_pow ϖ hrk).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · have h2 := h l (r - k) (by push_cast [Nat.cast_sub hrk.le]; linarith)
    rw [show r = k + (r - k) by omega, pow_add]
    exact mul_dvd_mul (dvd_mul_right _ _) h2

theorem Decay.cmul' {o : ℤ} {f : MvPowerSeries ι A} (h : Decay ϖ w c o f) (a : A) :
    Decay ϖ w c o (MvPowerSeries.C a * f) := by
  have := h.decay_C_pow_mul a 0
  simpa using this

theorem exMinR (hc : 0 < c) (x : ℤ) : ∃ r : ℕ, x ≤ c * r ∧ (r = 0 ∨ (c : ℤ) * r < x + c) := by
  classical
  rcases le_or_gt x 0 with hx | hx
  · exact ⟨0, by simpa using hx, Or.inl rfl⟩
  · have hex : ∃ r : ℕ, x ≤ c * r := ⟨x.toNat, by
      have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
      rw [h1]; exact le_mul_of_one_le_left hx.le (by exact_mod_cast hc)⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, Or.inr ?_⟩
    have hne : Nat.find hex ≠ 0 := by
      intro h0; have := Nat.find_spec hex; rw [h0] at this; simp at this; linarith
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin
    have : ((Nat.find hex - 1 : ℕ) : ℤ) = (Nat.find hex : ℤ) - 1 := by push_cast [Nat.one_le_iff_ne_zero.2 hne]; ring
    rw [this] at hmin
    linarith

theorem pairDvd (hc : 0 < c) {o₁ o₂ : ℤ} {D₁ D₂ : ℕ} {x y : A}
    (hx : ∀ r : ℕ, o₁ + c * r ≤ (D₁ : ℤ) + c - 1 → ϖ ^ r ∣ x)
    (hy : ∀ r : ℕ, o₂ + c * r ≤ (D₂ : ℤ) + c - 1 → ϖ ^ r ∣ y) (r : ℕ)
    (hr : o₁ + o₂ + c * r ≤ ((D₁ + D₂ : ℕ) : ℤ) + c - 1) : ϖ ^ r ∣ x * y := by
  obtain ⟨r₁, h₁, h₁'⟩ := exMinR hc ((D₁ : ℤ) - o₁)
  obtain ⟨r₂, h₂, h₂'⟩ := exMinR hc ((D₂ : ℤ) - o₂)
  have d₁ : ϖ ^ r₁ ∣ x := by
    rcases h₁' with h | h
    · rw [h, pow_zero]; exact one_dvd _
    · exact hx r₁ (by linarith)
  have d₂ : ϖ ^ r₂ ∣ y := by
    rcases h₂' with h | h
    · rw [h, pow_zero]; exact one_dvd _
    · exact hy r₂ (by linarith)
  have hlt : (c : ℤ) * r < c * ((r₁ + r₂ + 1 : ℕ) : ℤ) := by push_cast at hr ⊢; linarith
  have : r < r₁ + r₂ + 1 := by exact_mod_cast lt_of_mul_lt_mul_left hlt (by positivity)
  exact (pow_dvd_pow ϖ (show r ≤ r₁ + r₂ by omega)).trans (by rw [pow_add]; exact mul_dvd_mul d₁ d₂)

theorem Decay.mul (hc : 0 < c) {o₁ o₂ : ℤ} {f g : MvPowerSeries ι A} (hf : Decay ϖ w c o₁ f) (hg : Decay ϖ w c o₂ g) :
    Decay ϖ w c (o₁ + o₂) (f * g) := by
  classical
  intro l r hr
  rw [MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  refine pairDvd hc (fun r h => hf q.1 r h) (fun r h => hg q.2 r h) r ?_
  rw [← weightedDegree_add, hq]; exact hr

theorem Decay.pow (hc : 0 < c) {o : ℤ} {f : MvPowerSeries ι A} (hf : Decay ϖ w c o f) (k : ℕ) :
    Decay ϖ w c (k * o) (f ^ k) := by
  induction k with
  | zero => simpa using (dcOne : Decay ϖ w c 0 (1 : MvPowerSeries ι A))
  | succ k ih => rw [pow_succ]; exact (ih.mul hc hf).mono (by push_cast; linarith)

theorem Decay.prod (hc : 0 < c) {κ : Type} (s : Finset κ) (o : κ → ℤ) (f : κ → MvPowerSeries ι A)
    (h : ∀ k ∈ s, Decay ϖ w c (o k) (f k)) : Decay ϖ w c (∑ k ∈ s, o k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (dcOne : Decay ϖ w c 0 (1 : MvPowerSeries ι A))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hc (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Decay.rate {c' : ℕ} (hcc : c ≤ c') {o : ℤ} {f : MvPowerSeries ι A} (h : Decay ϖ w c o f) : Decay ϖ w c' o f := by
  intro l r hr
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · rw [h0, pow_zero]; exact one_dvd _
  · refine h l r ?_
    have h1 : ((c' : ℤ) - c) * (1 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by have : (c : ℤ) ≤ c' := (by exact_mod_cast hcc); linarith)
        (by have : (1 : ℤ) ≤ r := (by exact_mod_cast h0); linarith)
    nlinarith

theorem Decay.dvdAll {o : ℤ} {f : MvPowerSeries ι A} (h : Decay ϖ w c o f) {m : ℕ} (hm : o + c * m ≤ c - 1)
    (l : ι →₀ ℕ) : ϖ ^ m ∣ MvPowerSeries.coeff l f :=
  h l m (by have : (0 : ℤ) ≤ weightedDegree w l := by positivity
            linarith)

theorem Decay.map {A' : Type} [CommRing A'] (φ : A →+* A') {o : ℤ} {f : MvPowerSeries ι A} (h : Decay ϖ w c o f) :
    Decay (φ ϖ) w c o (MvPowerSeries.map φ f) := fun l r hr => by
  rw [MvPowerSeries.coeff_map, ← map_pow]; exact map_dvd φ (h l r hr)

theorem Decay.isRes [Finite ι] (hw : ∀ i, 0 < w i) {o : ℤ} {f : MvPowerSeries ι A} (h : Decay ϖ w c o f) :
    ChangeOfWeight.TateRestrictedSeries.IsRes (Ideal.span {ϖ}) f := by
  intro k
  refine (finDeg hw (o + c * k).toNat).subset fun l hl => ?_
  simp only [Set.mem_ofPred_eq] at hl ⊢
  by_contra hlt
  push Not at hlt
  apply hl
  rw [Ideal.span_singleton_pow]
  refine Ideal.mem_span_singleton.2 (h l k ?_)
  have := Int.self_le_toNat (o + c * k)
  have h2 : ((o + c * k).toNat : ℤ) < weightedDegree w l := by exact_mod_cast hlt
  have : (0 : ℤ) ≤ c := by positivity
  linarith
end

end PhiModuleTheory.PowerSeriesDecay

end
end
section

noncomputable section
namespace PhiModuleTheory.DecayInverseElimination
open ChangeOfWeight PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.UnitriangularExtension

section
variable {A : Type} [CommRing A] {ι : Type} {ϖ : A} {w : ι → ℕ} {c : ℕ}

theorem exists_inverse_decay (hc : 0 < c) {f : MvPowerSeries ι A} (hf : Decay ϖ w c 0 f)
    (hu : IsUnit (MvPowerSeries.constantCoeff f)) : ∃ g, f * g = 1 ∧ Decay ϖ w c 0 g := by
  classical
  have hfg : f * MvPowerSeries.invOfUnit f hu.unit = 1 := MvPowerSeries.mul_invOfUnit f _ hu.unit_spec.symm
  refine ⟨_, hfg, ?_⟩
  set g := MvPowerSeries.invOfUnit f hu.unit
  have key : ∀ n (l : ι →₀ ℕ), l.degree = n → ∀ r : ℕ, (0 : ℤ) + c * r ≤ (weightedDegree w l : ℤ) + c - 1 →
      ϖ ^ r ∣ MvPowerSeries.coeff l g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl r hr
      by_cases h0 : l = 0
      · subst h0
        rw [weightedDegree_zero] at hr
        rw [smallR (c := c) (r := r) (by simpa using hr), pow_zero]
        exact one_dvd _
      · have hc1 : MvPowerSeries.coeff l (f * g) = 0 := by
          rw [hfg, MvPowerSeries.coeff_one, if_neg h0]
        rw [MvPowerSeries.coeff_mul] at hc1
        have hmem : ((0 : ι →₀ ℕ), l) ∈ Finset.HasAntidiagonal.antidiagonal l := by simp
        rw [← Finset.add_sum_erase _ _ hmem] at hc1
        have hrest : ϖ ^ r ∣ ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal l).erase (0, l),
            MvPowerSeries.coeff q.1 f * MvPowerSeries.coeff q.2 g := by
          refine Finset.dvd_sum fun q hq => ?_
          obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
          have h1 : q.1 ≠ 0 := by
            intro h1; apply hne
            rw [h1, zero_add] at hq
            exact Prod.ext h1 hq
          have hdeg : q.2.degree < n := by
            have h2 := congrArg Finsupp.degree hq
            rw [map_add] at h2
            have h3 : 0 < q.1.degree := by
              rcases Nat.eq_zero_or_pos q.1.degree with h | h
              · exact absurd ((Finsupp.degree_eq_zero_iff _).1 h) h1
              · exact h
            omega
          refine pairDvd (o₁ := 0) (o₂ := 0) hc (fun r h => hf q.1 r h)
            (fun r' h => ih _ hdeg q.2 rfl r' (by simpa using h)) r ?_
          rw [← weightedDegree_add, hq]; simpa using hr
        have hmain : ϖ ^ r ∣ MvPowerSeries.coeff (0 : ι →₀ ℕ) f * MvPowerSeries.coeff l g :=
          (dvd_add_left hrest).1 (by rw [hc1]; exact dvd_zero _)
        have e : MvPowerSeries.coeff l g = ((hu.unit⁻¹ : Aˣ) : A) *
            (MvPowerSeries.coeff (0 : ι →₀ ℕ) f * MvPowerSeries.coeff l g) := by
          rw [← mul_assoc, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, IsUnit.val_inv_mul, one_mul]
        rw [e]; exact dvd_mul_of_dvd_right hmain _
  intro l r hr; exact key _ l rfl r hr
end

section
variable {A : Type} [CommRing A] [IsLocalRing A] {ι : Type} {ϖ : A} {w : ι → ℕ} {c : ℕ}

def IsOffsetDecayMatrix (ϖ : A) (w : ι → ℕ) (c : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) : Prop :=
  ∀ i j : Fin n, Decay ϖ w c ((j : ℤ) - i) (X i j) ∧ (i = j → IsUnit (MvPowerSeries.constantCoeff (X i j)))

def BoundedULDecomposition (ϖ : A) (w : ι → ℕ) (c : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) : Prop :=
  ∃ (Z : Fin n → Fin n → MvPowerSeries ι A) (B : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)),
    (∀ i j : Fin n, i < j → Decay ϖ w c ((j : ℤ) - i) (Z i j)) ∧ B.IsLowerTriangular ∧
    (∀ i j : Fin n, Decay ϖ w c ((j : ℤ) - i) (B i j)) ∧
    (∀ i, IsUnit (MvPowerSeries.constantCoeff (B i i))) ∧ X = UpMat (1 : A) 0 Z * B

theorem unitSub {a b : A} (ha : IsUnit a) (hb : b ∈ IsLocalRing.maximalIdeal A) : IsUnit (a - b) := by
  by_contra h
  have h1 : a - b ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : a ∈ IsLocalRing.maximalIdeal A := by simpa using add_mem h1 hb
  exact (IsLocalRing.mem_maximalIdeal a).1 h2 ha

theorem elim (hc : 0 < c) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal A) :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)), IsOffsetDecayMatrix ϖ w c X → BoundedULDecomposition ϖ w c X := by
  intro n
  induction n with
  | zero =>
    intro X _
    exact ⟨fun _ _ => 0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      Subsingleton.elim _ _⟩
  | succ n ih =>
    intro X hX
    have hLL := hX (Fin.last n) (Fin.last n)
    obtain ⟨d, hd1, hdD⟩ := exists_inverse_decay hc (by simpa using hLL.1) (hLL.2 rfl)
    set S : Matrix (Fin n) (Fin n) (MvPowerSeries ι A) := fun i j =>
      X i.castSucc j.castSucc - X i.castSucc (Fin.last n) * d * X (Fin.last n) j.castSucc with hSdef
    have hS : IsOffsetDecayMatrix ϖ w c S := by
      intro i j
      have hij := (hX i.castSucc j.castSucc).1
      have hin := (hX i.castSucc (Fin.last n)).1
      have hnj := (hX (Fin.last n) j.castSucc).1
      simp only [Fin.val_castSucc, Fin.val_last] at hij hin hnj
      refine ⟨hij.sub (((hin.mul hc hdD).mul hc hnj).mono (by linarith)), fun h => ?_⟩
      subst h
      have hni : ϖ ∣ MvPowerSeries.coeff (0 : ι →₀ ℕ) (X (Fin.last n) i.castSucc) := by
        have := hnj.dvdAll (m := 1) (by have := i.2; push_cast; omega) 0
        simpa using this
      have hu := (hX i.castSucc i.castSucc).2 rfl
      simp only [hSdef, map_sub, map_mul]
      refine unitSub hu (Ideal.mul_mem_left _ _ ?_)
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      obtain ⟨t, ht⟩ := hni
      rw [ht]; exact Ideal.mul_mem_right _ _ hϖ
    obtain ⟨Z, B, hZ, hBl, hBD, hBu, hSeq⟩ := ih S hS
    refine ⟨extendByLastColumn Z (fun i => X i.castSucc (Fin.last n) * d), extB B (fun j => X (Fin.last n) j), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
          rw [extZ_castSucc_last]
          have := ((hX i.castSucc (Fin.last n)).1.mul hc hdD)
          simpa using this
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.castSucc_lt_last j).le)
        | cast i =>
          rw [extZ_castSucc_castSucc]
          have := hZ i j (Fin.castSucc_lt_castSucc_iff.1 hij)
          simpa using this
    · intro i j hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last j))
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact extB_castSucc_last B _ i
        | cast j => rw [extB_castSucc_castSucc]; exact hBl (Fin.castSucc_lt_castSucc_iff.1 hij)
    · intro i j
      induction i using Fin.lastCases with
      | last => rw [extB_last]; exact (hX (Fin.last n) j).1
      | cast i =>
        induction j using Fin.lastCases with
        | last => rw [extB_castSucc_last]; exact decay_zero _
        | cast j =>
          rw [extB_castSucc_castSucc]
          have := hBD i j
          simpa using this
    · intro i
      induction i using Fin.lastCases with
      | last => rw [extB_last]; exact (hX (Fin.last n) (Fin.last n)).2 rfl
      | cast i => rw [extB_castSucc_castSucc]; exact hBu i
    · refine prodExt (1 : A) 0 X Z B (fun i => X i.castSucc (Fin.last n)) d (fun i => by simp) hd1 ?_
      rw [← hSeq]
end

end PhiModuleTheory.DecayInverseElimination

end
end
section

noncomputable section
namespace PhiModuleTheory.RootHeightWeights
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.RestrictedSeriesMatrixEvaluation Classicality

theorem mapMulH {α β F : Type*} [CommRing α] [CommRing β] [FunLike F α β] [RingHomClass F α β] (f : F)
    {n : ℕ} (M M' : Matrix (Fin n) (Fin n) α) : (M * M').map f = M.map f * M'.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

def htInt {N : ℕ} (α : PositiveRoot N) : ℤ := (α.1.2 : ℤ) - α.1.1

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : Classicality.LocalDataAtPrime p O E) {N : ℕ}

def wtVar (x : L.Var N) : ℕ := (x.2.1.2 : ℕ) - x.2.1.1

theorem wtVarPos (x : L.Var N) : 0 < wtVar L x := by
  unfold wtVar
  have h : (x.2.1.1 : ℕ) < x.2.1.2 := x.2.2
  omega

open Classical in
def integralEmbeddingValue (e : L.Emb) (x : L.K (L.pl e)) : O :=
  if h : L.τ e x ∈ (algebraMap O E).range then h.choose else 0

theorem tauOSpec {e : L.Emb} {x : L.K (L.pl e)} (hx : x ∈ L.Ov (L.pl e)) :
    algebraMap O E (integralEmbeddingValue L e x) = L.τ e x := by
  have h := L.τint e x hx
  rw [integralEmbeddingValue, dif_pos h]; exact h.choose_spec

theorem tauNe (e : L.Emb) : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ≠ 0 :=
  (map_ne_zero (L.τ e)).2 (Units.ne_zero _)

variable (ϖ : O) (c : ℕ)

def Good (e : L.Emb) (δ : L.G N) : Prop :=
  ∀ Y : PositiveRoot N → MvPowerSeries (L.Var N) O, (∀ α, Decay ϖ (wtVar L) c (htInt α) (Y α)) →
    ∃ (Z : PositiveRoot N → MvPowerSeries (L.Var N) O) (k : Fin N → ℤ) (Bd : Fin N → MvPowerSeries (L.Var N) O),
      (∀ α, Decay ϖ (wtVar L) c (htInt α) (Z α)) ∧
      (∀ i, Decay ϖ (wtVar L) c 0 (Bd i) ∧ IsUnit (MvPowerSeries.constantCoeff (Bd i))) ∧
      ∀ y : L.Var N → O, ∃ b : Matrix (Fin N) (Fin N) E, (∀ i j, i < j → b i j = 0) ∧
        (∀ i, b i i = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k i *
          algebraMap O E (evF (Ideal.span {ϖ}) (Bd i) y)) ∧
        (δ (L.pl e)).val.map (L.τ e) * (upperUnipotentMatrix fun α => evF (Ideal.span {ϖ}) (Y α) y).map (algebraMap O E) =
          (upperUnipotentMatrix fun α => evF (Ideal.span {ϖ}) (Z α) y).map (algebraMap O E) * b

variable [IsAdicComplete (Ideal.span {ϖ}) O]

theorem goodOne (e : L.Emb) : Good L ϖ c e (1 : L.G N) := by
  intro Y hY
  refine ⟨Y, 0, fun _ => 1, hY, fun i => ⟨dcOne, by simp⟩, fun y =>
    ⟨1, fun i j h => Matrix.one_apply_ne h.ne, fun i => by simp [evOne], ?_⟩⟩
  rw [Pi.one_apply, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]

theorem goodMul (hc : 0 < c) {e : L.Emb} {δ₁ δ₂ : L.G N}
    (h₁ : Good L ϖ c e δ₁) (h₂ : Good L ϖ c e δ₂) : Good L ϖ c e (δ₁ * δ₂) := by
  intro Y hY
  obtain ⟨Z₂, k₂, B₂, hZ₂, hB₂, hy₂⟩ := h₂ Y hY
  obtain ⟨Z₁, k₁, B₁, hZ₁, hB₁, hy₁⟩ := h₁ Z₂ hZ₂
  have hw := wtVarPos L (N := N)
  refine ⟨Z₁, k₁ + k₂, fun i => B₁ i * B₂ i, hZ₁, fun i => ⟨by simpa using (hB₁ i).1.mul hc (hB₂ i).1,
    by rw [map_mul]; exact (hB₁ i).2.mul (hB₂ i).2⟩, fun y => ?_⟩
  obtain ⟨b₂, hl₂, hd₂, he₂⟩ := hy₂ y
  obtain ⟨b₁, hl₁, hd₁, he₁⟩ := hy₁ y
  refine ⟨b₁ * b₂, fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases lt_or_ge i m with h | h
    · rw [hl₁ i m h, zero_mul]
    · rw [hl₂ m j (lt_of_le_of_lt h hij), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun m _ hm => ?_) (by simp), hd₁, hd₂,
      restricted_eval_mul ((hB₁ i).1.isRes hw) ((hB₂ i).1.isRes hw), map_mul, Pi.add_apply, zpow_add₀ (tauNe L e)]
    · ring
    · rcases lt_or_gt_of_ne hm with h | h
      · rw [hl₂ m i h, mul_zero]
      · rw [hl₁ i m h, zero_mul]
  · rw [Pi.mul_apply, Units.val_mul, mapMulH, Matrix.mul_assoc, he₂, ← Matrix.mul_assoc, he₁, Matrix.mul_assoc]

theorem goodTor (e : L.Emb) (a : L.V → Fin N → ℤ) (ha : ∀ v, Antitone (a v)) : Good L ϖ c e (L.tor a) := by
  intro Y hY
  have hw := wtVarPos L (N := N)
  have htE : algebraMap O E (integralEmbeddingValue L e (L.ϖ (L.pl e) : L.K (L.pl e))) = L.τ e (L.ϖ (L.pl e)) :=
    tauOSpec L (L.mem _).1
  refine ⟨fun α => MvPowerSeries.C (integralEmbeddingValue L e (L.ϖ (L.pl e) : L.K (L.pl e)) ^
      (a (L.pl e) α.1.1 - a (L.pl e) α.1.2).toNat) * Y α, a (L.pl e), fun _ => 1,
    fun α => (hY α).cmul' _, fun i => ⟨dcOne, by simp⟩, fun y =>
    ⟨Matrix.diagonal fun i => L.τ e (L.ϖ (L.pl e)) ^ a (L.pl e) i, fun i j h => Matrix.diagonal_apply_ne _ h.ne,
      fun i => by simp [evOne], ?_⟩⟩
  have hT : (L.tor a (L.pl e)).val.map (L.τ e) =
      Matrix.diagonal fun i => L.τ e (L.ϖ (L.pl e)) ^ a (L.pl e) i := by
    ext i j
    simp only [LocalDataAtPrime.tor, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [map_zpow₀]
  rw [hT]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Matrix.map_apply, upperUnipotentMatrix, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [restrictedEval_C_mul _ ((hY _).isRes hw), map_mul, map_pow, htE]
    have hij : a (L.pl e) j ≤ a (L.pl e) i := ha _ h1.le
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    have e2 : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ (a (L.pl e) i - a (L.pl e) j) *
        L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ a (L.pl e) j = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ a (L.pl e) i := by
      rw [← zpow_add₀ (tauNe L e), sub_add_cancel]
    rw [← e2]; ring
  · subst h2; simp
  · simp
end

end PhiModuleTheory.RootHeightWeights

end
end
section

noncomputable section
namespace PhiModuleTheory.IwahoriGenerators
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.RootHeightWeights Classicality

open Matrix in
theorem invBelow {K : Type} [Field K] (Ov : ValuationSubring K) (ϖ : Kˣ) (hϖ : (ϖ : K) ∈ Ov) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, A i j ∈ Ov) (hB : ∀ i j, B i j ∈ Ov) (hAB : A * B = 1)
    (hb : ∀ i j, j < i → A i j * ((ϖ⁻¹ : Kˣ) : K) ∈ Ov) :
    ∀ i j, j < i → B i j * ((ϖ⁻¹ : Kˣ) : K) ∈ Ov := by
  let R := Ov.toSubring
  let w : R := ⟨ϖ, hϖ⟩
  let A' : Matrix (Fin n) (Fin n) R := fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix (Fin n) (Fin n) R := fun i j => ⟨B i j, hB i j⟩
  have hAB' : A' * B' = 1 := by
    apply Matrix.map_injective (f := R.subtype) Subtype.val_injective
    show (A' * B').map R.subtype = (1 : Matrix (Fin n) (Fin n) R).map R.subtype
    rw [mapMulH, Matrix.map_one _ (map_zero _) (map_one _)]
    exact hAB
  let φ := Ideal.Quotient.mk (Ideal.span {w})
  have hAB2 : A'.map φ * B'.map φ = 1 := by rw [← mapMulH, hAB', Matrix.map_one _ (map_zero _) (map_one _)]
  have hup : (A'.map φ).BlockTriangular id := by
    intro i j hij
    simp only [Matrix.map_apply]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨⟨_, hb i j hij⟩, ?_⟩)
    apply Subtype.ext
    show A i j * ((ϖ⁻¹ : Kˣ) : K) * ϖ = A i j
    rw [mul_assoc, Units.inv_mul, mul_one]
  let _ := invertibleOfRightInverse _ _ hAB2
  have hinv : (A'.map φ)⁻¹ = B'.map φ := Matrix.inv_eq_right_inv hAB2
  have hB2 := Matrix.blockTriangular_inv_of_blockTriangular hup
  rw [hinv] at hB2
  intro i j hij
  have h0 : φ (B' i j) = 0 := hB2 hij
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have ht' : B i j = t.1 * ϖ := congrArg Subtype.val ht.symm
  rw [ht', mul_assoc, Units.mul_inv, mul_one]
  exact t.2

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : Classicality.LocalDataAtPrime p O E) {N : ℕ}

def IwahoriGeneratorSet : Set (L.G N) := {g | ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
  (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)}

theorem iwahoriGen_mul_mem {g h : L.G N} (hg : g ∈ IwahoriGeneratorSet L) (hh : h ∈ IwahoriGeneratorSet L) : g * h ∈ IwahoriGeneratorSet L := by
  intro v i j
  simp only [Pi.mul_apply, Units.val_mul, mul_inv_rev, Matrix.mul_apply]
  refine ⟨Subring.sum_mem _ fun m _ => Subring.mul_mem _ (hg v i m).1 (hh v m j).1,
    Subring.sum_mem _ fun m _ => Subring.mul_mem _ (hh v i m).2.1 (hg v m j).2.1, fun hji => ?_⟩
  rw [Finset.sum_mul]
  refine Subring.sum_mem _ fun m _ => ?_
  rcases lt_or_ge m i with hm | hm
  · rw [mul_assoc, mul_comm ((h v).val m j), ← mul_assoc]
    exact Subring.mul_mem _ ((hg v i m).2.2 hm) (hh v m j).1
  · rw [mul_assoc]
    exact Subring.mul_mem _ (hg v i m).1 ((hh v m j).2.2 (lt_of_lt_of_le hji hm))

theorem iwahoriGen_one_mem : (1 : L.G N) ∈ IwahoriGeneratorSet L := by
  intro v i j
  simp only [Pi.one_apply, Units.val_one, inv_one, Matrix.one_apply]
  refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, fun hji => ?_⟩
  rw [if_neg (ne_of_gt hji), zero_mul]; exact Subring.zero_mem _

theorem iwahoriGen_inv_mem {g : L.G N} (hg : g ∈ IwahoriGeneratorSet L) : g⁻¹ ∈ IwahoriGeneratorSet L := by
  intro v i j
  simp only [Pi.inv_apply, inv_inv]
  refine ⟨(hg v i j).2.1, (hg v i j).1, fun hji => ?_⟩
  exact invBelow (L.Ov v) (L.ϖ v) (L.mem v).1 (g v).val (g v)⁻¹.val (fun i j => (hg v i j).1)
    (fun i j => (hg v i j).2.1) (Units.mul_inv _) (fun i j h => (hg v i j).2.2 h) i j hji

def iwahoriGenSubgroup : Subgroup (L.G N) where
  carrier := IwahoriGeneratorSet L
  mul_mem' := iwahoriGen_mul_mem L
  one_mem' := iwahoriGen_one_mem L
  inv_mem' := iwahoriGen_inv_mem L

theorem iwahori_le_iwahoriGenSubgroup : L.SemilocalIwahoriSubgroup N ≤ iwahoriGenSubgroup L := (Subgroup.closure_le _).2 fun _ hg => hg
end

end PhiModuleTheory.IwahoriGenerators

end
end
section

noncomputable section
namespace PhiModuleTheory.DecayUnitPowerCongruence
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.DecayInverseElimination PhiModuleTheory.RestrictedSeriesMatrixEvaluation

section
variable {O : Type} [CommRing O] {ι : Type}

theorem mvDvd {a : O} {f : MvPowerSeries ι O} (h : ∀ l, a ∣ MvPowerSeries.coeff l f) :
    MvPowerSeries.C a ∣ f := by
  classical
  choose t ht using h
  let T : MvPowerSeries ι O := t
  exact ⟨T, by ext l; rw [MvPowerSeries.coeff_C_mul]; exact ht l⟩

theorem powStep {R : Type} [CommRing R] {π : R} {p : ℕ} (hp : p.Prime) (hπ : π ∣ (p : R)) {m : ℕ} (hm : 1 ≤ m)
    {x : R} (hx : π ^ m ∣ x) : π ^ (m + 1) ∣ (1 + x) ^ p - 1 := by
  rw [add_comm (1 : R) x, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rcases Nat.lt_or_ge (k + 1) p with h | h
  · obtain ⟨t, ht⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) h
    rw [ht, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul (hx.trans (dvd_pow_self x (Nat.succ_ne_zero k))) (dvd_mul_of_dvd_left hπ _)
  · have h' : k + 1 = p := by omega
    rw [h', Nat.choose_self, Nat.cast_one, mul_one]
    have := hp.two_le
    exact (pow_dvd_pow π (show m + 1 ≤ m * p by nlinarith)).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx p)

theorem powIter {R : Type} [CommRing R] {π : R} {p : ℕ} (hp : p.Prime) (hπ : π ∣ (p : R)) {f : R}
    (h1 : π ∣ f - 1) (a : ℕ) : π ^ (a + 1) ∣ f ^ (p ^ a) - 1 := by
  induction a with
  | zero => simpa using h1
  | succ a ih =>
    have := powStep hp hπ (by omega : 1 ≤ a + 1) ih
    rwa [add_sub_cancel, ← pow_mul, ← pow_succ] at this

variable {ϖ : O} {w : ι → ℕ} {c : ℕ}

def decayZeroUnits (ϖ : O) (w : ι → ℕ) (c : ℕ) (hc : 0 < c) : Subgroup (MvPowerSeries ι O)ˣ where
  carrier := {u | Decay ϖ w c 0 (u : MvPowerSeries ι O) ∧ Decay ϖ w c 0 ((u⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O)}
  mul_mem' := fun {a b} ha hb => ⟨by rw [Units.val_mul]; simpa using ha.1.mul hc hb.1,
    by rw [mul_inv_rev, Units.val_mul]; simpa using hb.2.mul hc ha.2⟩
  one_mem' := ⟨by simpa using (dcOne : Decay ϖ w c 0 (1 : MvPowerSeries ι O)),
    by simpa using (dcOne : Decay ϖ w c 0 (1 : MvPowerSeries ι O))⟩
  inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩

theorem unitOf (hc : 0 < c) {f : MvPowerSeries ι O} (hf : Decay ϖ w c 0 f)
    (hu : IsUnit (MvPowerSeries.constantCoeff f)) : ∃ U ∈ decayZeroUnits ϖ w c hc, (U : MvPowerSeries ι O) = f := by
  obtain ⟨g, hg, hgD⟩ := exists_inverse_decay hc hf hu
  exact ⟨⟨f, g, hg, by rw [mul_comm]; exact hg⟩, ⟨hf, hgD⟩, rfl⟩

variable [Finite ι] [IsAdicComplete (Ideal.span {ϖ}) O]

def evUnit (hw : ∀ i, 0 < w i) (hc : 0 < c) (y : ι → O) : decayZeroUnits ϖ w c hc →* Oˣ where
  toFun u := ⟨evF (Ideal.span {ϖ}) (u.1 : MvPowerSeries ι O) y,
    evF (Ideal.span {ϖ}) ((u.1⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) y,
    by rw [← restricted_eval_mul (u.2.1.isRes hw) (u.2.2.isRes hw), Units.mul_inv, evOne],
    by rw [← restricted_eval_mul (u.2.2.isRes hw) (u.2.1.isRes hw), Units.inv_mul, evOne]⟩
  map_one' := Units.ext (by simp [evOne])
  map_mul' := fun a b => Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact restricted_eval_mul (a.2.1.isRes hw) (b.2.1.isRes hw) y)

theorem evUVal (hw : ∀ i, 0 < w i) (hc : 0 < c) (y : ι → O) (u : decayZeroUnits ϖ w c hc) :
    ((evUnit hw hc y u : Oˣ) : O) = evF (Ideal.span {ϖ}) (u.1 : MvPowerSeries ι O) y := rfl
end

section
variable {O : Type} [CommRing O] [IsLocalRing O] {ι : Type} {ϖ : O} {w : ι → ℕ} {c : ℕ}

theorem powOne [Finite (IsLocalRing.ResidueField O)] (hw : ∀ i, 0 < w i) (hc : 0 < c) {p : ℕ} (hp : p.Prime)
    (hpϖ : ϖ ∣ (p : O)) (hmax : ∀ y : O, ¬ IsUnit y → ϖ ∣ y) (k : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ U ∈ decayZeroUnits ϖ w c hc,
      MvPowerSeries.C (ϖ ^ (k + 1)) ∣ (U : MvPowerSeries ι O) ^ M₀ - 1 := by
  classical
  have : Fintype (IsLocalRing.ResidueField O)ˣ := Fintype.ofFinite _
  set q := Fintype.card (IsLocalRing.ResidueField O)ˣ
  refine ⟨q * p ^ k, Nat.mul_pos Fintype.card_pos (pow_pos hp.pos k), fun U hU => ?_⟩
  set f : MvPowerSeries ι O := (U : MvPowerSeries ι O)
  set v0 := MvPowerSeries.constantCoeff f
  have hv0 : IsUnit v0 := U.isUnit.map _
  have hfv : MvPowerSeries.C ϖ ∣ f - MvPowerSeries.C v0 := by
    refine mvDvd fun l => ?_
    rw [map_sub, MvPowerSeries.coeff_C]
    by_cases hl : l = 0
    · subst hl; rw [if_pos rfl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, sub_self]; exact dvd_zero _
    · rw [if_neg hl, sub_zero]
      have h1 : 1 ≤ weightedDegree w l := by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hl
        have := degLe hw l
        have : 0 < l.degree := by
          rcases Nat.eq_zero_or_pos l.degree with h | h
          · exact absurd ((Finsupp.degree_eq_zero_iff _).1 h) hl
          · exact h
        omega
      have h2 : (1 : ℤ) ≤ weightedDegree w l := by exact_mod_cast h1
      have := hU.1 l 1 (by push_cast; linarith)
      simpa using this
  have hres : ϖ ∣ v0 ^ q - 1 := by
    refine hmax _ fun hu => ?_
    have h1 : IsLocalRing.residue O (v0 ^ q) = 1 := by
      rw [map_pow]
      have h2 : ((hv0.map (IsLocalRing.residue O)).unit ^ q : (IsLocalRing.ResidueField O)ˣ) = 1 := pow_card_eq_one
      have h3 := congrArg Units.val h2
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h3
      exact h3
    have h3 : v0 ^ q - 1 ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, h1, map_one, sub_self]
    exact (IsLocalRing.mem_maximalIdeal _).1 h3 hu
  have hq : MvPowerSeries.C ϖ ∣ f ^ q - 1 := by
    have e1 : f ^ q - 1 = (f ^ q - MvPowerSeries.C v0 ^ q) + MvPowerSeries.C (v0 ^ q - 1) := by
      rw [map_sub, map_pow, map_one]; ring
    rw [e1]
    exact dvd_add (hfv.trans (sub_dvd_pow_sub_pow _ _ _)) (map_dvd _ hres)
  have hπ : MvPowerSeries.C ϖ ∣ ((p : ℕ) : MvPowerSeries ι O) := by
    rw [← map_natCast (MvPowerSeries.C (σ := ι) (R := O))]; exact map_dvd _ hpϖ
  have := powIter hp hπ hq k
  rwa [← pow_mul, ← map_pow] at this
end

end PhiModuleTheory.DecayUnitPowerCongruence

end
end
