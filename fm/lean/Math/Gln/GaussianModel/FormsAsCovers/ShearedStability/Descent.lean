import Gln.GaussianModel.FormsAsCovers.ShearedStability.FibreDescent

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {L : Point D} {A E O M P T : D} {n : ℕ} {m w η θ a : ℝ}
  {Φ : D ⥤ D} [Φ.CommShift ℤ] [Φ.IsTriangulated] {ι : Type*} [Fintype ι] {y : ∀ E, E ⟶ Φ.obj E} {ν : ι → ∀ E, E ⟶ Φ.obj E}

theorem slice_relation (low : σ.Lowers σ.toSlicing Φ.obj π) (hν : ∀ k, Natural Φ (ν k)) {γ : ι → (T ⟶ E)} (h : ∑ k, γ k ≫ ν k E = 0) (a b : ℝ) :
    ∑ k, σ.sliceMap a b (γ k) ≫ ν k _ = 0 := by
  have l : ∑ k, σ.loMap b (γ k) ≫ ν k _ = 0 := by
    refine ((σ.isTri b E).map Φ).cancel_left ((σ.below_lo b T).perp ((low (σ.above_hi b E)).shift (θ := b) (-1))) ?_
    simp only [Preadditive.sum_comp, Category.assoc, ← hν _ _, loMap_ι_assoc, ← Preadditive.comp_sum, h, comp_zero, zero_comp]
  refine (σ.isTri a _).cancel_right (((σ.below_lo a _).shift (θ := a - π) 1).perp (low (σ.above_hi a _))) ?_
  simpa [Preadditive.sum_comp, Preadditive.comp_sum, ← hν _ _] using l =≫ Φ.map (σ.hiπ a _)

namespace Point
variable (t : σ.Turns σ.toSlicing L.up.obj (π / 6))
include t

theorem rk_fib_slice (M : D) {a b c : ℝ} (l : a ≤ b) (l' : b - π / 2 ≤ c) : σ.rk c (L.fib (σ.slice a b M)) ≤ defect σ b (L.x M) := by
  have bF := below_fib t (σ.below_lo b M)
  have key c (l : b - π / 2 ≤ c) (l' : c ≤ b) : σ.rk c (L.fib (σ.lo b M)) ≤ defect σ b (L.x M) := by
    have u := below_up t (σ.below_lo b M)
    let j := u.lift (L.up.map (σ.loι b M))
    have e : L.x _ ≫ j = σ.loMap b (L.x M) := (σ.below_lo b M).hom_ext (by simp [j, L.comm (σ.loι b M)])
    have bG : σ.above (b - π / 6) (cone j) := (ext_comp (u.lift_ι _)).above₁
      ((t.above (σ.above_hi b M)).of_iso ((σ.isTri b M).map L.up).coneIso.symm) ((σ.above_hi b _).of_iso (σ.isTri b _).coneIso.symm)
    grw [σ.rk_le₁ (ext_comp e) c, σ.rk_of_above bG, add_zero, ← σ.rk_hi (a := b - π), σ.rk_le_mass]; rfl
  refine (rk_fib_le t (θ := b - π) _ (((σ.below_lo a _).shift 1).of_iso (σ.isTri a (σ.lo b M)).coneIso'.symm) (by angles)).trans ?_
  rcases le_total c b with o | o
  · exact key c l' o
  refine le_trans (MeasureTheory.integral_mono_ae (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _) ?_) (key b (by angles) le_rfl)
  filter_upwards [σ.ae_of_below bF] with s k
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ((min_le_right ..).trans (by angles)) (min_le_min_right _ ?_)
  rw [abs_of_nonpos, abs_of_nonpos] <;> linarith

variable (nat : Natural Φ y) (pow : ∀ E, L.IsPow n (y E)) (hν : ∀ k, Natural Φ (ν k)) (p : O ⟶ P) (q : O ⟶ M) (γ : ι → (T ⟶ O))
include nat pow hν

theorem descends_of_eq (i : T ⟶ M) (e₁ : ∑ k, (γ k ≫ p) ≫ ν k P = 0) (e₂ : ∑ k, (γ k ≫ q) ≫ ν k M = i ≫ y M) (hw : w ∈ Ioc 0 (1 / 2))
    (hm : σ.mass M ≤ m) (h : σ.mass (cone p) + σ.mass (cone i) + n * (σ.mass (L.fib M) + σ.mass (L.fib P)) ≤ w ^ 2 * m) :
    L.Descends σ M (σ.mass M + 1000 * w * m) (1000 * w * m) := by
  obtain ⟨w₀, w₁⟩ := hw
  have low : σ.Lowers σ.toSlicing Φ.obj π := fun _ E => (pow E).above t
  let g θ := defect σ θ p + defect σ θ i + n * defect σ θ (L.x M) + n * defect σ θ (L.x P)
  let G θ := σ.mass (σ.lo (θ - π) (cone p)) + σ.mass (σ.lo (θ - π) (cone i)) + w * σ.mass (σ.lo θ M)
  have pos θ {A B : D} (f : A ⟶ B) : 0 ≤ n * defect σ θ f := mul_nonneg n.cast_nonneg (defect_nonneg ..)
  have step a b (e : b = a + w) : L.Descends σ (σ.slice a b M) (σ.mass (σ.slice a b M) + 60 * (g a + g b + G b - G a))
      (60 * (g a + g b + G b - G a)) := by
    have l : a ≤ b := by linarith
    refine narrow t (n := n) (σ.sliceMap a b p) (σ.sliceMap a b q) (σ.sliceMap a b i) ⟨w₀.le, w₁⟩ (σ.between_slice a b O).2 (σ.between_slice a b P).2
      (σ.between_slice a b M).mono (fun c k => add_le_add (rk_fib_slice t M l k) (rk_fib_slice t P l k)) (fun X u v k => (pow X).kills ?_) ?_
    · have r₁ := slice_relation low hν e₁ a b =≫ Φ.map v
      have r₂ := slice_relation (ι := Option ι) (ν := fun k => k.elim (fun E => -y E) ν) (γ := fun k => k.elim i (γ · ≫ q)) low
        (Option.rec (fun _ _ f => by simp [nat f]) hν) (by simp [← e₂]) a b =≫ Φ.map u
      simp only [Fintype.sum_option, Option.elim, Preadditive.add_comp, Preadditive.sum_comp, sliceMap, loMap_comp, hiMap_comp, Category.assoc,
        Preadditive.neg_comp, Preadditive.comp_neg, ← hν _ _, ← nat _, zero_comp] at r₁ r₂ k
      simpa only [reassoc_of% k, r₁, add_zero, neg_eq_zero, Category.assoc] using r₂
    · simp only [g, G, σ.mass_slice l]
      linarith [mass_cone_slice σ p l, mass_cone_slice σ i l, pos a (L.x M), pos a (L.x P)]
  obtain ⟨R, -, b⟩ := σ.exists_between M
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * R + w) / w)
  rw [div_le_iff₀ w₀] at hN
  let F : Fin 4 → Σ A B : D, A ⟶ B := ![⟨_, _, p⟩, ⟨_, _, i⟩, ⟨_, _, L.x M⟩, ⟨_, _, L.x P⟩]
  obtain ⟨s, ⟨s₀, s₁⟩, k⟩ := exists_grid σ (fun j => (F j).2.2) (c := ![1, 1, n, n]) (fun j => by fin_cases j <;> simp) w₀ (-R - w) (N + 1)
  replace k : ∑ j ∈ .range (N + 1), g (s + j * w) ≤ 6 * w * m := by
    simp only [Fin.sum_univ_four] at k
    refine le_trans (Finset.sum_le_sum fun _ _ => ?_) (k.trans ((mul_le_mul_of_nonneg_left (le_trans ?_ h) (by positivity)).trans (by field_simp; rfl)))
    · change _ ≤ 1 * defect σ _ p + 1 * defect σ _ i + n * defect σ _ (L.x M) + n * defect σ _ (L.x P)
      simp [g]
    · change 1 * σ.mass (cone p) + 1 * σ.mass (cone i) + n * σ.mass (L.fib M) + n * σ.mass (L.fib P) ≤ _
      linarith
  let c (j : ℕ) := 2 * ∑ j ∈ .range j, g (s + j * w) + g (s + j * w) + G (s + j * w)
  have g₀ θ : 0 ≤ g θ := by linarith [pos θ (L.x M), pos θ (L.x P), defect_nonneg σ θ p, defect_nonneg σ θ i, (rfl : g θ = _ + _ + _ + _)]
  have all (j : ℕ) : L.Descends σ (σ.lo (s + j * w) M) (σ.mass (σ.lo (s + j * w) M) + 60 * c j) (60 * c j) := by
    induction j with
    | zero =>
      have z : σ.mass (σ.lo (s + (0 : ℕ) * w) M) = 0 := σ.mass_lo_eq_zero.2 b.above.mono
      have : 0 ≤ c 0 := add_nonneg (by simpa using g₀ s) (add_nonneg (add_nonneg (by simp) (by simp)) (mul_nonneg w₀.le (by simp)))
      exact (Descends.self σ L _).mono (by linarith) (by linarith)
    | succ j ih =>
      have u := σ.cuts_lo (a := s + j * w) (b := s + (j + 1 : ℕ) * w) (by angles) M
      refine (ih.ext u.1 (step _ _ (by push_cast; ring))).mono ?_ ?_ <;> simp only [c, Finset.sum_range_succ] <;> linarith [σ.mass_cuts u]
  have z : σ.mass (σ.hi (s + N * w) M) = 0 := σ.mass_hi_eq_zero.2 b.below.mono
  have m₀ := mul_nonneg w₀.le ((σ.mass_nonneg M).trans hm)
  have : c N ≤ 14 * w * m := by
    rw [Finset.sum_range_succ] at k
    simp only [c, G]
    linarith [g₀ (s + N * w), σ.mass_lo_le (s + N * w - π) (cone p), σ.mass_lo_le (s + N * w - π) (cone i), mul_le_mul_of_nonneg_left w₁ m₀,
      mul_le_mul_of_nonneg_left ((σ.mass_lo_le (s + N * w) M).trans hm) w₀.le,
      mul_nonneg n.cast_nonneg (add_nonneg (σ.mass_nonneg (L.fib M)) (σ.mass_nonneg (L.fib P)))]
  exact ((all N).ext (σ.isExt _ M) (.self σ L _)).mono (by linarith [σ.mass_lo_le (s + N * w) M]) (by linarith)

theorem descends (kills : Faint σ (∑ k, γ k ≫ p ≫ ν k P) η) (hw : w ∈ Ioc 0 (1 / 2)) (hm : σ.mass M ≤ m)
    (h : σ.mass (cone p) + η + σ.mass (cone (∑ k, γ k ≫ q ≫ ν k M)) + n * (σ.mass (L.fib M) + σ.mass (L.fib P)) ≤ w ^ 2 * m) :
    L.Descends σ M (σ.mass M + 1000 * w * m) (1000 * w * m) := by
  obtain ⟨K, a, b, e, l⟩ := kills
  obtain ⟨T', j, s⟩ := IsTri.cocone a
  let g := j ≫ ∑ k, γ k ≫ q ≫ ν k M
  obtain ⟨T'', i, s'⟩ := IsTri.cocone (y M ≫ toCone g)
  obtain ⟨j', e'⟩ := (tri_cone g).lift (i ≫ y M) (by simpa using s'.zero)
  refine descends_of_eq t nat pow hν p q (fun k => j' ≫ j ≫ γ k) i ?_ ?_ hw hm ?_
  · simp only [Category.assoc, ← Preadditive.comp_sum, ← e, s.zero_assoc, zero_comp, comp_zero]
  · simp only [Category.assoc, ← Preadditive.comp_sum, ← e', g]
  · linarith [σ.mass_iso s'.coneIso, σ.mass_iso s.coneIso, σ.isNorm.le_add (ext_comp (f := j) (h := g) rfl)]

end Point
end FormsAsCovers.Shear
