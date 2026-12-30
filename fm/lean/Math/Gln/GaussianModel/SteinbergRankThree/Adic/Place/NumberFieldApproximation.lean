import Gln.GaussianModel.SteinbergRankThree.Adic.Place.ScalarExtension
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.Padic
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations.Galois Maass Maass.Adic Half Filter Place
open GaussianFoundations hiding Admissible SizeLe
open GaussianFoundations.Motives (Qbar)

variable [Datum] {τ : Scale} {𝒱 : Ultrafilter ℕ} {ι : τ.outer 𝒱 → Type} {a : ∀ i, Matrix (ι i) (ι i) Cl}

theorem Ordinary.exists_rational (h : Ordinary a) (free : (𝒱 : Filter ℕ) ≤ atTop) (num : Qbar →+* Cl) :
    ∃ (J : Type) (_ : Fintype J) (c : J → Qbar) (b : J → ∀ i, Matrix (ι i) (ι i) ℚ), (∀ t, Levelwise (b t)) ∧
      (∀ t C, BoundedBy a C → ∀ D > C, BoundedBy (fun i => (b t i).map (algebraMap ℚ ℚ_[ℓ])) D) ∧
      ∀ (K : Lin) [Tensor K] [AdicAction (τ.outer 𝒱) K] R,
        ordMap K R a = ∑ t, ordMap K R fun i => num (c t) • ((b t i).map (algebraMap ℚ ℚ_[ℓ])).map (algebraMap ℚ_[ℓ] Cl) := by
  obtain ⟨J, b, c, e⟩ := exists_basis num
  obtain ⟨s, sum⟩ := exists_sum h b
  obtain ⟨φ, -, near⟩ := exists_near τ free
  have k (t : J) := bounded_coord h (b.coord t)
  refine ⟨s, inferInstance, (c ·), _, fun t => (near (k t)).1, fun t C l D p => (near (k t)).2.boundedBy ?_, fun K _ _ R => ?_⟩
  · filter_upwards [l, norm_coord_le h (b.coord t) (sub_pos.2 p)] with i l n u v
    exact (n u v).trans (by grw [l, ← Real.exp_add, ← add_mul, sub_add_cancel])
  rw [ordMap_congr R sum, ordMap_sum R fun t _ => ordinary_pure (k t) _, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun t _ => .symm ?_
  rw [e]
  refine ordMap_congr_null R ?_ (ordinary_pure ((k t).imp fun _ => (near (k t)).2.boundedBy) _) (ordinary_pure (k t) _)
  exact (nullMatrix_iff.2 (near (k t)).2).mono 1 ((exists_norm_le_exp _ (.toSpanSingleton ℚ_[ℓ] (b t))).mono fun i l r _ k p =>
    .trans (le_of_eq (congrArg _ (by simp [Algebra.smul_def]; ring))) (l _ _ (k p)))

theorem Ordinary.exists_hat (h : Ordinary a) (num : Qbar →+* Cl) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (j : F →+* Qbar) (b : ∀ i, Matrix (ι i) (ι i) F), Adic.Levelwise b ∧
      ∀ {L K : Lin} [World L] [Tensor K] [AdicAction (τ.outer 𝒱) K] {W : AllFields τ L} (D : Deep W 𝒱 K) (R : Chart ι), D.num.comp j = num.comp j →
        D.hat (ulim 𝒱 fun m => ((W.wide j).act ((R.slice m).kernel fun i => b (m, i))).graph) = (ordMap K R a).graph := by
  by_cases free : (𝒱 : Filter ℕ) ≤ atTop; swap
  · exact ⟨ℚ, inferInstance, inferInstance, Rat.castHom _, fun _ => 0, fun _ => .zero, fun D => (free D.free).elim⟩
  obtain ⟨J, _, c, b, l, le, e⟩ := h.exists_rational free num
  obtain ⟨F, _, _, j, x, lies⟩ := exists_field c
  obtain ⟨C, k⟩ := h.bounded
  have o (t : J) := ordinary_pure ⟨_, le t C k _ (lt_add_one _)⟩ (num (c t))
  replace l : Levelwise fun i => ∑ t, x t • (b t i).map (algebraMap ℚ F) := fun m => .sum fun t _ => ((l t m).map _).const_smul _
  refine ⟨F, _, inferInstance, j, _, l, fun D R n => ?_⟩
  have (i : τ.outer 𝒱) : (∑ t, x t • (b t i).map (algebraMap ℚ F)).map (D.num.comp j) = ∑ t, num (c t) • ((b t i).map (algebraMap ℚ ℚ_[ℓ])).map (algebraMap ℚ_[ℓ] Cl) := by
    rw [n]; ext; simp [Matrix.sum_apply, lies]
  rw [e, ← ordMap_sum R fun t _ => o t]
  have k := D.hat_act j R (fun i => ∑ t, x t • (b t i).map (algebraMap ℚ F)) l
  rw [funext this] at k
  exact k (Ordinary.sum fun t _ => o t).bounded

end SteinbergRankThree
