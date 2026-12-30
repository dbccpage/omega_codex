import Gln.GaussianModel.RankTwo.FatPointMass.Clusters
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace RankTwoForms.Points.RandomLegLoss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open Mass (IsTerm)
variable {α ι κ μ ν I : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {L K : Lin} {θ θ' : ℝ}

abbrev Term (α ι : Type) [Finite ι] := ∀ (L : Lin) [Sited L], (α → L.Sub Unit) → L.Sub ι

variable {X : Term α ι} {T : Term α κ}

theorem isTerm_prod (h : IsTerm X) (k : IsTerm T) : IsTerm fun L _ A => (X L A).prod (T L A) := (h.comap _).inf (k.comap _)

theorem bdl_of_isTerm [World L] (h : IsTerm X) {A} (b : ∀ a, Bdl (A a)) : Bdl (X L A) := by
  induction h with
  | copy | top => simp [b]
  | inf _ _ h k => exact Bdl.inf h k
  | map _ _ h => exact Bdl.map h
  | comap _ _ h => exact Bdl.comap h

variable (L) in
theorem exists_ht_le [Fintype α] [World L] (h : IsTerm X) : ∃ ω : α → ℝ, 0 ≤ ω ∧ ∀ A, (∀ a, Bdl (A a)) → ht (X L A) ≤ ∑ a, ω a * ht (A a) := by
  induction h with
  | copy g a => exact ⟨1, zero_le_one, fun A b => by simpa [ht_perm g (b a)] using Finset.single_le_sum (fun a _ => ht_nonneg (b a)) (Finset.mem_univ a)⟩
  | top => exact ⟨0, by simp⟩
  | inf x y h k =>
    obtain ⟨⟨ω, p, h⟩, ω', q, k⟩ := And.intro h k
    exact ⟨ω + ω', add_nonneg p q, fun A b => by grw [ht_inf_le (bdl_of_isTerm x b) (bdl_of_isTerm y b), h A b, k A b]; simp [add_mul, Finset.sum_add_distrib]⟩
  | map f x h => exact h.imp fun _ => .imp_right fun h A b => (ht_map_le f (bdl_of_isTerm x b)).trans (h A b)
  | comap f x h => exact h.imp fun _ => .imp_right fun h A b => (ht_comap_le f (bdl_of_isTerm x b)).trans (h A b)

variable (L) in
theorem exists_dist_le [Tensor L] (h : IsTerm X) : ∃ c : ℝ, ∀ A B δ, (∀ a, dist (A a) (B a) ≤ δ) → dist (X L A) (X L B) ≤ c * δ := by
  induction h with
  | copy g a => exact ⟨1, fun A B δ d => by simpa using d a⟩
  | top => exact ⟨0, by simp⟩
  | inf _ _ h k =>
    obtain ⟨⟨c, h⟩, c', k⟩ := And.intro h k
    exact ⟨c + c', fun A B δ d => by grw [dist_inf_inf, h A B δ d, k A B δ d, add_mul]⟩
  | map f _ h => exact h.imp fun _ h A B δ d => (dist_map_le ..).trans (h A B δ d)
  | comap f _ h => exact h.imp fun _ h A B δ d => (dist_comap_le ..).trans (h A B δ d)

variable [Tensor L] [Tensor K]

theorem ultralimit_term (𝒰 : Ultrafilter I) (h : IsTerm X) (A : I → α → L.Sub Unit) [∀ a, HasLim (A · a)] :
    (HasLim fun i => X L (A i)) ∧ (ulim 𝒰 fun i => X L (A i)) = X _ fun a => ulim 𝒰 (A · a) := by
  induction h with
  | copy | top => exact ⟨inferInstance, by simp⟩
  | inf _ _ h k => have := h.1; have := k.1; exact ⟨inferInstance, by simp [h.2, k.2]⟩
  | map _ _ h | comap _ _ h => have := h.1; exact ⟨inferInstance, by simp [h.2]⟩

theorem testLoss_prod (x : Spec L K) (f : Mat ι κ) (g : Mat μ ν) (A B) : x.testLoss (f.prod g) (.prod A B) = x.testLoss f A + x.testLoss g B := by
  simp [Spec.testLoss, ← Lin.Sub.prod_map]; ring

theorem exists_test (h : IsTerm X) : ∃ (μ ν : Type) (_ : Finite μ) (_ : Finite ν) (g : Mat μ ν) (T : Term α μ), IsTerm T ∧
    ∀ {L K : Lin} [Tensor L] [Tensor K] (x : Galois.Point L K) A, dist (x.toSpec (X L A)) (X K fun a => x (A a)) ≤ x.testLoss g (T L A) := by
  induction h with
  | copy | top => exact ⟨Unit, Unit, inferInstance, inferInstance, 0, _, .top, by simp⟩
  | @inf ι _ X X' a b h k =>
    obtain ⟨⟨_, _, _, _, g, T, t, h⟩, _, _, _, _, g', T', t', k⟩ := And.intro h k
    refine ⟨_, _, _, inferInstance, (.fst + .snd : Mat (ι ⊕ ι) ι).prod (g.prod g'), _, isTerm_prod (isTerm_prod a b) (isTerm_prod t t'), fun {L _} _ _ x A => ?_⟩
    grw [testLoss_prod, testLoss_prod, dist_triangle _ (x.toSpec (X L A) ⊓ x.toSpec (X' L A)), dist_inf_inf, h, k, Spec.dist_inf]
    simp [Spec.testLoss, ← Lin.Sub.sup_eq_map, exc]
  | @map _ _ _ _ f X a h =>
    obtain ⟨_, _, _, _, g, T, t, h⟩ := h
    refine ⟨_, _, _, inferInstance, f.prod g, _, isTerm_prod a t, fun {L _} _ _ x A => ?_⟩
    grw [testLoss_prod, dist_triangle _ ((x.toSpec (X L A)).map f), dist_map_le, h, Spec.dist_map_eq_testLoss]
  | @comap ι κ _ _ f X a h =>
    obtain ⟨_, _, _, _, g, T, t, h⟩ := h
    refine ⟨_, _, _, inferInstance, (f.comp .fst + .snd : Mat (ι ⊕ κ) κ).prod g, _, isTerm_prod (isTerm_prod (.top (ι := ι)) a) t, fun {L _} _ _ x A => ?_⟩
    grw [testLoss_prod, dist_triangle _ ((x.toSpec (X L A)).comap f), dist_comap_le, h, Spec.dist_comap_eq]
    simp [Spec.testLoss, map_prod_comp_add, exc]

def lossMod [ValuedField K] (θ : ℝ) (f : Mat ι κ) (A : K.Sub ι) : ℝ := rk (A.map f) - rk ((redMod θ A).map f)

def lossOf (t : Tests L) (θ : ℝ) (f : Mat ι κ) (A : L.Sub ι) : ℝ := rk (A.map f) - t θ f A

theorem lossMod_eq [ValuedField K] (p : 0 < θ) (f : Mat ι κ) (A : K.Sub ι) : lossMod θ f A = rk (A.map f) - test θ f A := testLoss_redMod f A

theorem lossMod_mem [ValuedField K] (θ) (f : Mat ι κ) (A : K.Sub ι) : lossMod θ f A ∈ Set.Icc (0 : ℝ) (Nat.card κ) :=
  ⟨(redMod θ).testLoss_nonneg f A, (sub_le_self _ (rk_nonneg _)).trans (rk_le_card _)⟩

theorem exists_lossMod_le (h : IsTerm X) : ∃ (μ ν : Type) (_ : Finite μ) (_ : Finite ν) (g : Mat μ ν) (T : Term α μ), IsTerm T ∧
    ∀ {I 𝒰} {t : I → Tests L} (V : ValuedLimit 𝒰 (fun _ => L) t) (A : I → α → L.Sub Unit) [∀ a, HasLim (A · a)] (f : Mat ι κ) {θ θ'}, 0 < θ → 0 < θ' →
      lossMod θ f (X V.K fun a => V.lim (A · a)) ≤ (ultrafilterLimitMean 𝒰 fun i => lossOf (t i) θ f (X L (A i))) + ultrafilterLimitMean 𝒰 fun i => lossOf (t i) θ' g (T L (A i)) := by
  obtain ⟨μ, ν, _, _, g, T, k, d⟩ := exists_test h
  refine ⟨μ, ν, ‹_›, ‹_›, g, T, k, fun {I 𝒰 t} V A _ f θ θ' p q => ?_⟩
  obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (ultralimit_term 𝒰 h A) (ultralimit_term 𝒰 k A)
  specialize d V.point fun a => ulim 𝒰 (A · a)
  rw [← a, ← b] at d
  change dist (V.lim _) (X V.K fun a => V.lim _) ≤ _ - rk ((V.lim _).map g) at d
  simp only [lossOf]
  rw [ultrafilterLimitMean_eq ((tendsto_rk_ultralimit ..).sub (V.tendsto_test_lim f _ p)), ultrafilterLimitMean_eq ((tendsto_rk_ultralimit ..).sub (V.tendsto_test_lim g _ q)), lossMod_eq p, ultralimit_map₂ _ g]
  have e := rk_mono (V.map_lim_le (fun i => X L (A i)) f)
  rw [V.rk_lim] at e
  generalize X V.K _ = B, V.lim (fun i => X L (A i)) = B' at *
  linarith [test_le_add_excess f B' B p, excess_map_le₃ f B B', rk_le_rk_add_excess (B.map f) (B'.map f), dist_eq_excess_add_excess B' B, test_le_rk_map g (V.lim fun i => T L (A i)) q]

end RankTwoForms.Points.RandomLegLoss
