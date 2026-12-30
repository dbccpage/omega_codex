import Gln.GaussianModel.MaassForms.Variety.Degree.EvenSystems

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

theorem Height.IsBox.mono {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {ι : Type} {h : ι → Height k F} {V a} {t t' η η' : ℝ} (b : IsBox h V a t η)
    (l : t ≤ t') (e : η ≤ η') : IsBox h V a t' η' := ⟨b.1, fun i => (b.2 i).mono l e, fun n => (b.3 n).mono l e⟩

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {X Y : ∀ n, Sys (Ω n)} {a b : ι → ℝ}

theorem even_of_isBox [DecidableEq ι] {V : ∀ n, ι → Sys (Ω n)} {d : I → ι → ℝ} (t : ∀ i, Tendsto (d · i) 𝓕.𝒰 (𝓝 (a i)))
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Height.IsBox (𝓕.term n).height (V n) (fun i => d n i * 𝓕.unit n) (ε * 𝓕.unit n) ε) (i) :
    𝓕.Even (V · i) (Pi.single i (a i)) := by
  refine Over.even_of_tendsto (d := fun n => Pi.single i (d n i)) ((h 1 one_pos).mono fun _ b => b.1 i) (fun j => ?_) fun j ε e => (h ε e).mono fun n b => ?_
  all_goals obtain rfl | ne := eq_or_ne j i
  · simpa using t j
  · simp [ne]
  · simpa using b.same j
  · simpa [ne] using b.other ne

theorem Box.exists_factors [DecidableEq ι] (x : 𝓕.Box X a) :
    ∃ V : ι → ∀ n, Sys (Ω n), (∀ i, 𝓕.Even (V i) (Pi.single i (a i))) ∧ ∀ᶠ n in 𝓕.𝒰, ∏ i, V i n = X n := by
  obtain ⟨f, t, h⟩ := exists_slow fun m : ℕ => x (1 / (m + 1)) (by positivity)
  obtain ⟨V, h⟩ := Filter.skolem.1 (h.mono fun n h => h _ le_rfl)
  refine ⟨fun i n => V n i, even_of_isBox (fun _ => tendsto_const_nhds) fun ε e => ?_, h.mono fun _ h => h.2⟩
  filter_upwards [h, (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const e] with n h l
  exact h.1.mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l

theorem box_of_factors [DecidableEq ι] {V : ι → ∀ n, Sys (Ω n)} (v : ∀ i, 𝓕.Even (V i) (Pi.single i (a i))) (e : ∀ᶠ n in 𝓕.𝒰, ∏ i, V i n = X n) :
    𝓕.Box X a := fun ε p => by
  filter_upwards [e, eventually_all.2 fun i => (v i).over, eventually_all.2 fun i => eventually_all.2 fun j => (v i).even j ε p] with n e o h
  exact ⟨_, ⟨o, fun i => by simpa using h i i, fun {i j} ne => by simpa [ne] using h i j⟩, e⟩

theorem Box.congr (x : 𝓕.Box X a) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Box Y a := fun ε p => by filter_upwards [x ε p, e] with _ x e using e ▸ x

open scoped Classical in
theorem Box.even (x : 𝓕.Box X a) : 𝓕.Even X a := by
  obtain ⟨V, v, e⟩ := x.exists_factors
  simpa only [Finset.univ_sum_single] using (Even.prod (s := .univ) fun i _ => v i).congr (Y := X) (by simpa using e)

open scoped Classical in
theorem Box.one : 𝓕.Box 1 0 := box_of_factors (V := 1) (fun _ => by simpa using Even.one) (by simp)

open scoped Classical in
theorem Box.mul (x : 𝓕.Box X a) (y : 𝓕.Box Y b) : 𝓕.Box (X * Y) (a + b) := by
  obtain ⟨V, v, e⟩ := x.exists_factors
  obtain ⟨W, w, f⟩ := y.exists_factors
  refine box_of_factors (V := V * W) (fun i => by simpa [Pi.single_add] using (v i).mul (w i)) ?_
  filter_upwards [e, f] with n e f
  simp [Finset.prod_mul_distrib, e, f]

open scoped Classical in
theorem Even.box {i} (x : 𝓕.Even X a) (z : ∀ j ≠ i, a j = 0) : 𝓕.Box X a := by
  refine box_of_factors (V := fun j n => if j = i then X n else 1) (fun j => ?_) (by simp)
  obtain rfl | ne := eq_or_ne j i
  · convert x using 1
    · simp
    · ext i; by_cases h : i = j <;> simp [h, z]
  · simp only [ne, z j ne, Pi.single_zero, ite_false]; exact .one

open scoped Classical in
theorem Box.slow_ray (x : 𝓕.Box X a) : ∀ᶠ k in 𝓕.slow, ∀ (m : I → ℕ) (t : ℝ), Tendsto (fun n => (m n / k n : ℝ)) 𝓕.𝒰 (𝓝 t) →
    (𝓕.scale k).Box (fun n => X n ^ m n) (t • a) := by
  obtain ⟨V, v, e⟩ := x.exists_factors
  filter_upwards [eventually_all.2 fun i => (v i).rational.slow_ray] with k h m t l
  refine box_of_factors (V := fun i n => V i n ^ m n) (fun i => ?_) (e.mono fun n e => by rw [Finset.prod_pow, e])
  rw [Pi.smul_apply, Pi.single_smul', ← (v i).deg_eq]
  exact h i m t l

theorem Box.slow (x : 𝓕.Box X a) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Box (fun n => X n ^ k n) a := by
  filter_upwards [slow_pos, x.slow_ray] with k p h
  simpa using h k 1 (by simp [(p _).ne'])

open scoped Classical in
theorem exists_box (𝓕 : Varieties Ω ι) (p : ∀ i, 0 ≤ a i) : ∃ X, 𝓕.Box X a := by
  obtain ⟨δ, q, t⟩ : ∃ δ : I → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ 𝓕.𝒰 (𝓝 0) :=
    ⟨_, fun _ => Nat.one_div_pos_of_nat, tendsto_one_div_add_atTop_nhds_zero_nat.comp 𝓕.unbounded.out.choose_spec⟩
  choose V _ h _ using fun n => (𝓕.term n).exists_pad ∅ (fun i => mul_pos (add_pos_of_nonneg_of_pos (p i) (q n)) (𝓕.unit_pos n))
    (lt_min (mul_pos (q n) (𝓕.unit_pos n)) (q n))
  refine ⟨_, box_of_factors (even_of_isBox (V := V) (d := fun n i => a i + δ n) (fun i => by simpa using t.const_add (a i)) fun ε e => ?_)
    (.of_forall fun _ => rfl)⟩
  filter_upwards [t.eventually_le_const e] with n l
  exact (h n).mono (min_le_of_left_le (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le)) (min_le_of_right_le l)

end Varieties
end
end Maass
