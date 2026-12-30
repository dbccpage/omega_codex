import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields

noncomputable section

namespace SteinbergForms.Leaf.Rigid

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology

variable [SteinbergRankThree.Datum] {S T : Type} {𝕜 : Coef} {Y V : Set S} {A B : Subalgebra 𝕜.int (S → Cl)} {f g : S → Cl} {a b c : Cl} {ε C : ℝ≥0}

export SteinbergRankThree.Half (one_lt_ell ell_pos)

@[simp] theorem ell_ne_zero : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero

theorem inv_ell_pos : (0 : ℝ≥0) < (ℓ : ℝ≥0)⁻¹ := inv_pos.2 ell_pos

theorem inv_ell_lt : (ℓ : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_ell

omit [SteinbergRankThree.Datum] in
theorem eventually_pow_lt {q : ℝ≥0} (h : q < 1) (C : ℝ≥0) (p : 0 < ε) : ∀ᶠ m : ℕ in atTop, q ^ m * C < ε :=
  ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h).mul_const C).eventually_lt_const (by simpa)

theorem add_le (h : ‖a‖₊ ≤ ε) (k : ‖b‖₊ ≤ ε) : ‖a + b‖₊ ≤ ε := NormedField.valuation.map_add_le h k

theorem sub_le (h : ‖a‖₊ ≤ ε) (k : ‖b‖₊ ≤ ε) : ‖a - b‖₊ ≤ ε := NormedField.valuation.map_sub_le h k

theorem add_lt (h : ‖a‖₊ < ε) (k : ‖b‖₊ < ε) : ‖a + b‖₊ < ε := NormedField.valuation.map_add_lt h k

theorem flip_le (h : ‖a - b‖₊ ≤ ε) : ‖b - a‖₊ ≤ ε := by rwa [← neg_sub, nnnorm_neg]

theorem tri (h : ‖a - b‖₊ ≤ ε) (k : ‖b - c‖₊ ≤ ε) : ‖a - c‖₊ ≤ ε := by simpa using add_le h k

theorem le_iff (h : ‖a - b‖₊ ≤ ε) : ‖a‖₊ ≤ ε ↔ ‖b‖₊ ≤ ε := ⟨fun k => by simpa using sub_le k h, fun k => by simpa using add_le h k⟩

theorem eq_right (h : ‖a - b‖₊ < ‖b‖₊) : ‖a‖₊ = ‖b‖₊ := NormedField.valuation.map_eq_of_sub_lt h

theorem eq_left (h : ‖a - b‖₊ < ‖a‖₊) : ‖b‖₊ = ‖a‖₊ := eq_right ((flip_le le_rfl).trans_lt h)

theorem lt_iff (h : ‖a - b‖₊ < ε) : ‖a‖₊ < ε ↔ ‖b‖₊ < ε :=
  ⟨fun k => by simpa using add_lt ((flip_le le_rfl).trans_lt h) k, fun k => by simpa using add_lt h k⟩

theorem perturb {ι : Type} {f f' : Cl} {g g' : ι → Cl} {ε δ : ℝ≥0} (a : ‖f - f'‖₊ ≤ ε) (b : ∀ i, ‖g i - g' i‖₊ ≤ ε) (p : ε < δ) (l : (∀ i, ‖g i‖₊ ≤ ‖f‖₊) → δ ≤ ‖f‖₊) :
    (∀ i, ‖g i‖₊ ≤ ‖f‖₊) ↔ δ ≤ ‖f'‖₊ ∧ ∀ i, ‖g' i‖₊ ≤ ‖f'‖₊ := by
  refine ⟨fun h => ?_, fun ⟨k, h⟩ => ?_⟩
  · have p := p.trans_le (l h)
    rw [eq_left (a.trans_lt p)]; exact ⟨l h, fun i => (le_iff ((b i).trans p.le)).1 (h i)⟩
  · have p := p.trans_le k
    rw [eq_right (a.trans_lt p)]; exact fun i => (le_iff ((b i).trans p.le)).2 (h i)

@[simp] theorem algebraMap_int (c : 𝕜.int) : algebraMap 𝕜.int Cl c = c := rfl

variable (𝕜 Y) in
def integralFunctions₃ : Subalgebra 𝕜.int (S → Cl) where
  carrier := {f | ∀ z ∈ Y, ‖f z‖₊ ≤ 1}
  add_mem' a b z m := add_le (a z m) (b z m)
  mul_mem' a b z m := (nnnorm_mul_le ..).trans (mul_le_one' (a z m) (b z m))
  algebraMap_mem' c _ _ := c.2.2

variable (𝕜 Y) in
def bdd : Subalgebra 𝕜.int (S → Cl) where
  carrier := {f | ∃ C > 0, ∀ z ∈ Y, ‖f z‖₊ ≤ C}
  add_mem' := fun ⟨_, p, a⟩ ⟨_, q, b⟩ => ⟨_, add_pos p q, fun z m => (nnnorm_add_le ..).trans (add_le_add (a z m) (b z m))⟩
  mul_mem' := fun ⟨_, p, a⟩ ⟨_, q, b⟩ => ⟨_, mul_pos p q, fun z m => nnnorm_mul_le_of_le (a z m) (b z m)⟩
  algebraMap_mem' c := ⟨1, one_pos, fun _ _ => c.2.2⟩

theorem mem_bdd (h : ∀ z ∈ Y, ‖f z‖₊ ≤ C) : f ∈ bdd 𝕜 Y := ⟨C + 1, by positivity, fun z m => (h z m).trans le_self_add⟩

theorem integralFunctions_le_boundedFunctions : integralFunctions₃ 𝕜 Y ≤ bdd 𝕜 Y := fun _ => mem_bdd

theorem const_mem (h : c ∈ 𝕜) (l : ‖c‖₊ ≤ 1) : (fun _ => c) ∈ A := A.algebraMap_mem ⟨c, h, l⟩

theorem ell_pow_mem (m : ℕ) : (ℓ : S → Cl) ^ m ∈ A := pow_mem (natCast_mem ..) m

variable (A) in
def frac : Subalgebra 𝕜.int (S → Cl) where
  carrier := {f | ∃ m : ℕ, (ℓ : S → Cl) ^ m * f ∈ A}
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert add_mem (mul_mem a (ell_pow_mem j)) (mul_mem b (ell_pow_mem i)) using 1; ring⟩
  mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert mul_mem a b using 1; ring⟩
  algebraMap_mem' _ := ⟨0, by simp⟩

theorem eventually_frac (h : f ∈ frac A) : ∀ᶠ m : ℕ in atTop, (ℓ : S → Cl) ^ m * f ∈ A :=
  let ⟨i, a⟩ := h; (eventually_ge_atTop i).mono fun m l => by rw [← pow_sub_mul_pow _ l, mul_assoc]; exact mul_mem (ell_pow_mem _) a

theorem le_frac : A ≤ frac A := fun _ h => ⟨0, by simpa⟩

theorem frac_mono (l : A ≤ B) : frac A ≤ frac B := fun _ ⟨m, h⟩ => ⟨m, l h⟩

theorem const_frac (h : c ∈ 𝕜) : (fun _ => c) ∈ frac A := (eventually_pow_lt inv_ell_lt ‖c‖₊ one_pos).exists.imp fun m l =>
  const_mem (c := ℓ ^ m * c) (mul_mem (pow_mem (natCast_mem ..) m) h) (by simpa using l.le)

theorem frac_le (l : A ≤ B) (h : (fun _ => (ℓ : Cl)⁻¹) ∈ B) : frac A ≤ B := fun f ⟨m, k⟩ => by
  convert mul_mem (pow_mem h m) (l k); ext; simp

theorem frac_le_bdd (l : A ≤ bdd 𝕜 Y) : frac A ≤ bdd 𝕜 Y := frac_le l (mem_bdd fun _ _ => le_rfl)

theorem frac_le_frac (l : A ≤ frac B) : frac A ≤ frac B := frac_le l (const_frac (by simp))

variable (Y A) in
def near : Subalgebra 𝕜.int (S → Cl) where
  carrier := {f | f ∈ bdd 𝕜 Y ∧ ∀ ε > (0 : ℝ≥0), ∃ g ∈ A, ∀ z ∈ Y, ‖f z - g z‖₊ ≤ ε}
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem .., fun _ _ => ⟨_, A.algebraMap_mem c, by simp⟩⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun ε p => let ⟨_, i, h⟩ := a.2 ε p; let ⟨_, j, k⟩ := b.2 ε p
    ⟨_, add_mem i j, fun z m => by simpa [add_sub_add_comm] using add_le (h z m) (k z m)⟩⟩
  mul_mem' {f g} a b := ⟨mul_mem a.1 b.1, fun ε o => by
    obtain ⟨⟨M, p, x⟩, N, q, y⟩ := And.intro a.1 b.1
    obtain ⟨F, i, h⟩ := a.2 (ε / N) (by positivity)
    obtain ⟨G, j, k⟩ := b.2 (min (ε / M) N) (by positivity)
    refine ⟨_, mul_mem i j, fun z m => tri (b := f z * G z) ?_ ?_⟩
    · grw [Pi.mul_apply, ← mul_sub, nnnorm_mul, x z m, k z m, min_le_left, mul_div_cancel₀ _ p.ne']
    · grw [Pi.mul_apply, ← sub_mul, nnnorm_mul, h z m, (le_iff (le_min_iff.1 (k z m)).2).1 (y z m), div_mul_cancel₀ _ q.ne']⟩

variable (Y A) in
abbrev hull := near Y (frac A)

theorem mem_near (h : f ∈ A) (b : f ∈ bdd 𝕜 Y) : f ∈ near Y A := ⟨b, fun _ _ => ⟨f, h, by simp⟩⟩

theorem le_near (l : A ≤ bdd 𝕜 Y) : A ≤ near Y A := fun _ h => mem_near h (l h)

theorem of_near (h : ∀ ε > (0 : ℝ≥0), ∃ g ∈ near Y A, ∀ z ∈ Y, ‖f z - g z‖₊ ≤ ε) : f ∈ near Y A := by
  refine ⟨?_, fun ε p => ?_⟩
  · obtain ⟨g, m, l⟩ := h 1 one_pos
    simpa using add_mem (mem_bdd (f := f - g) l) m.1
  · obtain ⟨g, m, l⟩ := h ε p
    obtain ⟨a, i, k⟩ := m.2 ε p
    exact ⟨a, i, fun z m => tri (l z m) (k z m)⟩

theorem near_congr (h : f ∈ near Y A) (e : ∀ z ∈ Y, f z = g z) : g ∈ near Y A := of_near fun _ _ => ⟨f, h, fun z m => by simp [e z m]⟩

theorem near_mono (l : A ≤ B) : near Y A ≤ near Y B := fun _ h => ⟨h.1, fun ε p => (h.2 ε p).imp fun _ => .imp_left (l ·)⟩

theorem near_subset (l : V ⊆ Y) : near Y A ≤ near V A := fun _ ⟨⟨_, _, b⟩, h⟩ =>
  ⟨mem_bdd fun z m => b z (l m), fun ε p => (h ε p).imp fun _ => .imp_right fun k z m => k z (l m)⟩

theorem near_le (l : A ≤ near Y B) : near Y A ≤ near Y B := fun _ h => of_near (near_mono l h).2

theorem near_le_hull : near Y A ≤ hull Y A := near_mono le_frac

theorem hull_mono (l : A ≤ B) : hull Y A ≤ hull Y B := near_mono (frac_mono l)

theorem const_hull (h : c ∈ 𝕜) : (fun _ => c) ∈ hull Y A := mem_near (const_frac h) (mem_bdd fun _ _ => le_rfl)

theorem hull_le (l : A ≤ hull Y B) : hull Y A ≤ hull Y B := near_le (frac_le l (const_hull (by simp)))

theorem uniformLimits_le_integralFunctions (l : A ≤ integralFunctions₃ 𝕜 Y) : near Y A ≤ integralFunctions₃ 𝕜 Y := fun _ h z m => let ⟨_, a, k⟩ := h.2 1 one_pos; (le_iff (k z m)).2 (l a z m)

theorem inv_near {q : ℝ≥0} (h : f ∈ near Y A) (o : q < 1) (l : ∀ z ∈ Y, ‖1 - f z‖₊ ≤ q) : f⁻¹ ∈ near Y A := of_near fun ε p => by
  obtain ⟨k, e⟩ := NNReal.exists_pow_lt_of_lt_one p o
  refine ⟨∑ i ∈ .range k, (1 - f) ^ i, sum_mem fun _ _ => pow_mem (sub_mem (one_mem _) h) _, fun z m => ?_⟩
  have u : ‖f z‖₊ = 1 := by simpa using eq_left (a := 1) (by simpa using (l z m).trans_lt o)
  have : f z ≠ 0 := fun e => by simp [e] at u
  grw [← e, ← l z m, ← mul_one ‖_‖₊, ← u, ← nnnorm_mul]
  have := geom_sum_mul_neg (1 - f z) k
  simp_all [sub_mul]

theorem aeval_apply {ι R : Type*} [CommRing R] [Algebra R Cl] (t : ι → S → Cl) (F : MvPolynomial ι R) (z) : F.aeval t z = F.aeval (t · z) :=
  MvPolynomial.comp_aeval_apply t (Pi.evalAlgHom R _ z) F

theorem mem_adjoin_range {ι R : Type*} [CommRing R] [Algebra R Cl] {t : ι → S → Cl} :
    f ∈ Algebra.adjoin R (.range t) ↔ ∃ F : MvPolynomial ι R, (fun z => F.aeval (t · z)) = f := by
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range, ← aeval_apply]

end SteinbergForms.Leaf.Rigid
