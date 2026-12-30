import Mathlib

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Exchange

open MeasureTheory Set Function BoundedContinuousFunction

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, MeasureSpace (G i)] [∀ i, SigmaFinite (volume : Measure (G i))]

def pair (A : ∀ i, G i → ℂ) (F : (∀ i, G i) → ℂ) : ℂ := ∫ g, (∏ i, A i (g i)) * F g

theorem preserving_swap [DecidableEq ι] (I : Finset ι) :
    MeasurePreserving fun z : (∀ i, G i) × ∀ i, G i => (I.piecewise z.2 z.1, I.piecewise z.1 z.2) := by
  have m : Measurable fun z : (∀ i, G i) × ∀ i, G i => (I.piecewise z.2 z.1, I.piecewise z.1 z.2) := by
    refine .prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_pi_iff.2 fun i => ?_) <;> by_cases h : i ∈ I <;> simp [h] <;> fun_prop
  have s := Measure.FiniteSpanningSetsIn.pi fun i => (volume : Measure (G i)).toFiniteSpanningSetsIn
  refine ⟨m, (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi s s ?_).symm⟩
  rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
  rw [Measure.map_apply m (.prod (.univ_pi (mem_univ_pi.1 p)) (.univ_pi (mem_univ_pi.1 q)))]
  convert Measure.prod_prod (μ := volume) (ν := volume) (univ.pi (I.piecewise b a)) (univ.pi (I.piecewise a b)) using 1
  · congr 1; ext z
    simp only [mem_preimage, mem_prod, mem_univ_pi, ← forall_and]
    exact forall_congr' fun i => by by_cases h : i ∈ I <;> simp [h, and_comm]
  · simp only [volume_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ I <;> simp [h, mul_comm]

theorem preserving_split [DecidableEq ι] (i : ι) : MeasurePreserving (Equiv.piSplitAt i G).symm := by
  have m : Measurable (Equiv.piSplitAt i G).symm := measurable_pi_iff.2 fun j => by
    obtain rfl | n := eq_or_ne j i
    · simpa using measurable_fst
    · simp [n]; fun_prop
  refine ⟨m, (Measure.pi_eq fun s h => ?_).symm⟩
  rw [Measure.map_apply m (.univ_pi h), Fintype.prod_eq_mul_prod_subtype_ne _ i, ← Measure.pi_pi, ← Measure.prod_prod]
  congr 1; ext z
  obtain ⟨g, rfl⟩ := (Equiv.piSplitAt i G).surjective z
  rw [mem_preimage, Equiv.symm_apply_apply]
  simp; grind

variable [∀ i, TopologicalSpace (G i)] [∀ i, BorelSpace (G i)] [∀ i, SecondCountableTopology (G i)] {A B C : ∀ i, G i → ℂ}

theorem integrable_mul (a : ∀ i, Integrable (A i)) (F : (∀ i, G i) →ᵇ ℂ) : Integrable fun g => (∏ i, A i (g i)) * F g :=
  (Integrable.fintype_prod_dep a).mul_bdd F.continuous.aestronglyMeasurable (.of_forall F.norm_coe_le_norm)

theorem pair_near {b : ∀ i, G i → ℝ} (p : 0 ≤ b) (o : ∀ i, ∫ g, b i g = 1) (F : (∀ i, G i) →ᵇ ℂ) {z : ℂ} {r : ℝ}
    (h : ∀ g, (∀ i, b i (g i) ≠ 0) → ‖F g - z‖ ≤ r) : ‖pair (b · ·) F - z‖ ≤ r := by
  have a (i) := integrable_of_integral_eq_one (o i)
  have t : ∫ g : ∀ i, G i, ∏ i, b i (g i) = 1 := by simp [integral_fintype_prod_volume_eq_prod, o]
  convert norm_integral_le_of_norm_le (f := fun g => (∏ i, (b i (g i) : ℂ)) * F g - (∏ i, (b i (g i) : ℂ)) * z)
    ((integrable_of_integral_eq_one t).mul_const r) (.of_forall fun g => ?_) using 1
  · rw [integral_sub (integrable_mul (A := (b · ·)) (fun i => (a i).ofReal) F) 
      (.mul_const (.fintype_prod_dep (f := fun i x => (b i x : ℂ)) fun i => (a i).ofReal) z), integral_mul_const, pair]
    simp only [← Complex.ofReal_prod, integral_complex_ofReal, t]; simp
  · rw [integral_mul_const, t, one_mul]
  have n : 0 ≤ ∏ i, b i (g i) := Finset.prod_nonneg fun i _ => p i _
  rw [← mul_sub, norm_mul, ← Complex.ofReal_prod, Complex.norm_of_nonneg n]
  obtain e | e := eq_or_ne (∏ i, b i (g i)) 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (h g (by simpa using Finset.prod_ne_zero_iff.1 e)) n

omit [∀ i, SigmaFinite (volume : Measure (G i))] in
theorem exists_bounded {X : Type} [TopologicalSpace X] [FirstCountableTopology X] (a : Integrable fun g : ∀ i, G i => ∏ i, A i (g i))
    (F : X × (∀ i, G i) →ᵇ ℂ) : ∃ H : X →ᵇ ℂ, ∀ x, H x = pair A fun g => F (x, g) :=
  have b (x) : ∀ᵐ g : ∀ i, G i, ‖(∏ i, A i (g i)) * F (x, g)‖ ≤ ‖∏ i, A i (g i)‖ * ‖F‖ := .of_forall fun _ => norm_mul_le_of_le le_rfl (F.norm_coe_le_norm _)
  ⟨.ofNormedAddCommGroup _ (continuous_of_dominated (fun _ => a.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) b (a.norm.mul_const _)
    (.of_forall fun _ => by fun_prop)) _ fun x => norm_integral_le_of_norm_le (a.norm.mul_const _) (b x), fun _ => rfl⟩

variable [DecidableEq ι] (F : (∀ i, G i) →ᵇ ℂ)

theorem pair_split (a : ∀ i, Integrable (A i)) (i) :
    pair A F = ∫ x, A i x * pair (fun j : {j // j ≠ i} => A j) fun r => F ((Equiv.piSplitAt i G).symm (x, r)) := by
  have e := (Homeomorph.piSplitAt i G).symm.measurableEmbedding
  refine ((preserving_split i).integral_comp e _).symm.trans ((integral_prod _ (((preserving_split i).integrable_comp_emb e).2 (integrable_mul a F))).trans ?_)
  simp only [pair, ← integral_const_mul, comp_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_assoc]
  congr! 6 with x r
  · simp
  · exact Finset.prod_congr rfl fun j _ => by simp [j.2]

def IsSlice (A : ∀ i, G i → ℂ) (i) (H : G i → ℂ) : Prop :=
  ∀ B : ∀ i, G i → ℂ, (∀ j, Integrable (B j)) → (∀ j ≠ i, B j = A j) → pair B F = ∫ x, B i x * H x

theorem exists_slice (a : ∀ i, Integrable (A i)) (i) : ∃ H : G i →ᵇ ℂ, IsSlice F A i H ∧
    ∀ x, H x = pair (fun j : {j // j ≠ i} => A j) fun r => F ((Equiv.piSplitAt i G).symm (x, r)) := by
  obtain ⟨H, h⟩ := exists_bounded (A := fun j : {j // j ≠ i} => A j) (.fintype_prod_dep fun j => a j)
    (F.compContinuous ⟨_, (Homeomorph.piSplitAt i G).symm.continuous⟩)
  refine ⟨H, fun B b e => ?_, h⟩
  rw [pair_split F b i, funext fun j : {j // j ≠ i} => e j j.2, funext h]; rfl

theorem exists_slice_near {b : ∀ i, G i → ℝ} (p : 0 ≤ b) (o : ∀ i, ∫ g, b i g = 1) {i} (x : G i) {z : ℂ} {r : ℝ}
    (h : ∀ g : ∀ i, G i, g i = x → (∀ j ≠ i, b j (g j) ≠ 0) → ‖F g - z‖ ≤ r) : ∃ H : G i →ᵇ ℂ, IsSlice F (b · ·) i H ∧ ‖H x - z‖ ≤ r := by
  obtain ⟨H, s, e⟩ := exists_slice F (A := (b · ·)) (fun i => (integrable_of_integral_eq_one (o i)).ofReal) i
  refine ⟨H, s, ?_⟩
  rw [e]
  exact pair_near (b := fun j : {j // j ≠ i} => b j) (fun j => p j) (fun j => o j)
    (F.compContinuous ⟨fun r => (Equiv.piSplitAt i G).symm (x, r), (Homeomorph.piSplitAt i G).symm.continuous.comp (.prodMk_right x)⟩)
    fun g k => h ((Equiv.piSplitAt i G).symm (x, g)) (by simp) fun j n => by simpa [n] using k ⟨j, n⟩

variable [∀ i, Group (G i)] [∀ i, IsTopologicalGroup (G i)]

def Rel (A B : ∀ i, G i → ℂ) (c : ℂ) : Prop := ∀ x y, pair B (fun g => F (x * g * y)) = c * pair A fun g => F (x * g * y)

def double (A B : ∀ i, G i → ℂ) : ℂ := ∫ z : (∀ i, G i) × ∀ i, G i, (∏ i, A i (z.1 i)) * (∏ i, B i (z.2 i)) * F (z.1 * z.2)

theorem double_eq (I : Finset ι) (a : ∀ i, Integrable (A i)) (c : ∀ i, Integrable (C i)) :
    double F (I.piecewise A C) (I.piecewise C A) = pair C fun h => pair A fun g => F (I.piecewise 1 h * g * I.piecewise h 1) := by
  have p := preserving_swap (G := G) I
  rw [double, ← p.integral_comp (MeasurableEquiv.ofInvolutive _ (by simp [Involutive, Finset.piecewise_same]) p.1).measurableEmbedding]
  have k (f g : (∀ i, G i) × (∀ i, G i) → ∀ i, G i) (u : Continuous f) (v : Continuous g) : Continuous fun z => I.piecewise (f z) (g z) :=
    continuous_pi fun i => by by_cases h : i ∈ I <;> simp [h] <;> fun_prop
  have j := ((Integrable.fintype_prod_dep c).mul_prod (Integrable.fintype_prod_dep a)).mul_bdd (F.continuous.comp
    (((k _ _ continuous_one continuous_fst).mul continuous_snd).mul (k _ _ continuous_fst continuous_one))).aestronglyMeasurable
    (.of_forall fun _ => F.norm_coe_le_norm _)
  refine .trans (integral_congr_ae (.of_forall fun z => ?_)) ((integral_prod _ j).trans ?_)
  · simp only [← Finset.prod_mul_distrib, comp_apply]
    congr 2 <;> ext i <;> by_cases h : i ∈ I <;> simp [h, mul_comm]
  · simp only [mul_assoc (G := ℂ), integral_const_mul]; rfl

variable {F} in
theorem Rel.double {c} (r : Rel F A B c) (I : Finset ι) (a : ∀ i, Integrable (A i)) (b : ∀ i, Integrable (B i)) (k : ∀ i, Integrable (C i)) :
    double F (I.piecewise B C) (I.piecewise C B) = c * double F (I.piecewise A C) (I.piecewise C A) := by
  rw [double_eq F I a k, double_eq F I b k]
  simp only [r _ _]
  rw [pair, pair, ← integral_const_mul]; simp only [mul_left_comm]

theorem exists_product {X : ι → Type} [∀ i, Nonempty (X i)] {A B : ∀ i, X i → G i → ℂ} {Γ : (∀ i, X i) → ℂ} (a : ∀ i x, Integrable (A i x))
    (b : ∀ i x, Integrable (B i x)) (r : ∀ x, Rel F (fun i => A i (x i)) (fun i => B i (x i)) (Γ x))
    (n : ∀ x y : ∀ i, X i, double F (fun i => A i (x i)) (fun i => A i (y i)) ≠ 0) : ∃ y c, ∀ x, Γ x = c * ∏ i, Γ (update y i (x i)) := by
  have two (I : Finset ι) (x y : ∀ i, X i) : double F (fun i => B i (I.piecewise x y i)) (fun i => B i (I.piecewise y x i)) =
      Γ x * Γ y * double F (fun i => A i (I.piecewise x y i)) fun i => A i (I.piecewise y x i) := by
    have e (A : ∀ i, X i → G i → ℂ) (x y : ∀ i, X i) : (fun i => A i (I.piecewise x y i)) = I.piecewise (fun i => A i (x i)) fun i => A i (y i) :=
      funext fun i => apply_ite ..
    have := (r y).double Iᶜ (fun i => a i _) (fun i => b i _) fun i => a i (x i)
    simp only [Finset.piecewise_compl] at this
    rw [e, e, e, e, (r x).double I (fun i => a i _) (fun i => b i _) fun i => b i _, this, mul_assoc]
  have swap (I : Finset ι) (x y : ∀ i, X i) : Γ (I.piecewise x y) * Γ (I.piecewise y x) = Γ x * Γ y :=
    mul_right_cancel₀ (n _ _) (.trans (by simpa using (two .univ (I.piecewise x y) (I.piecewise y x)).symm) (two I x y))
  by_cases! z : ∀ y, Γ y = 0
  · exact ⟨Classical.ofNonempty, 0, by simpa⟩
  obtain ⟨y, z⟩ := z
  refine ⟨y, Γ y / Γ y ^ Fintype.card ι, fun x => ?_⟩
  suffices ∀ I : Finset ι, Γ (I.piecewise x y) = Γ y / Γ y ^ I.card * ∏ i ∈ I, Γ (update y i (x i)) by simpa using this .univ
  refine Finset.induction (by simp) fun i I m h => mul_right_cancel₀ z ?_
  have u : ({i} : Finset ι).piecewise y ((insert i I).piecewise x y) = I.piecewise x y := by ext j; simp only [Finset.piecewise]; grind
  rw [← swap {i}, u, h, Finset.piecewise_singleton]
  simp [m, pow_succ, field]

end SteinbergRankThree.Analysis.Standard.Exchange
