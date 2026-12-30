import Gln.GaussianModel.SteinbergRankThree.Coordinates.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.JetCount
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.MarkedConditions

set_option linter.unusedSectionVars false

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {m : σ → ℕ} {w w' : ℝ} {A B : Addr → ℝ} {M N L : Set (Mark F K)} {μ ν : Mark F K} {Y Y' : K.Sub Unit}
  (R : Chart (Idx m w)) {S : K.Sub Unit}

theorem IsProblem.empty : IsProblem (∅ : Set (Mark F K)) := ⟨Set.finite_empty, by simp⟩

theorem IsProblem.insert (hM : IsProblem M) (h : IsThickness μ.thick) : IsProblem (insert μ M) :=
  ⟨hM.finite.insert _, Set.forall_mem_insert.2 ⟨h, hM.thick⟩⟩

theorem IsProblem.union (hM : IsProblem M) (hN : IsProblem N) : IsProblem (M ∪ N) :=
  ⟨hM.finite.union hN.finite, fun μ h => h.elim (hM.thick μ) (hN.thick μ)⟩

theorem IsProblem.subset (hM : IsProblem M) (h : N ⊆ M) : IsProblem N := ⟨hM.finite.subset h, fun μ k => hM.thick μ (h k)⟩

theorem IsProblem.range {J : Type*} [Finite J] {μ : J → Mark F K} (h : ∀ a, IsThickness (μ a).thick) : IsProblem (.range μ) :=
  ⟨Set.finite_range _, Set.forall_mem_range.2 h⟩

theorem IsProblem.image {J : Type*} {s : Set J} (hs : s.Finite) {μ : J → Mark F K} (h : ∀ a ∈ s, IsThickness (μ a).thick) : IsProblem (μ '' s) :=
  ⟨hs.image _, Set.forall_mem_image.2 h⟩

def Stronger (M N : Set (Mark F K)) : Prop := ∀ ν ∈ N, ∃ μ ∈ M, μ.shift = ν.shift ∧ (∀ u, ν.thick u ≤ max (μ.thick u) 0) ∧ μ.sub ≤ ν.sub

theorem Stronger.of_subset (h : N ⊆ M) : Stronger M N := fun ν k => ⟨ν, h k, rfl, fun _ => le_max_left .., le_rfl⟩

theorem hasSize_idx (hm : σ.Poly fun i => ℓ ^ m i) (hw : 0 ≤ w) : HasSize (Idx m w) (fun i => unitDeg m i ^ 3) (w ^ 3) := by
  constructor
  · refine (((Scale.Poly.const ⌈w⌉₊).mul (Scale.Poly.N.mul (hm.pow 3))).pow 3).mono (.of_forall fun i => ?_)
    simp only [Fintype.card_fun, Fintype.card_fin]
    gcongr
    rw [Nat.ceil_le, ← pow_mul', Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil w) (Nat.cast_nonneg _)
  · have t : Tendsto (fun i => (unitDeg m i : ℝ)) σ.𝒰 atTop := tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : ℓ.Prime).pos _)) σ.tendsto_N)
    simpa [div_pow] using ((tendsto_nat_ceil_mul_div_atTop hw).comp t).pow 3

theorem IsProblem.exists_chart (hM : IsProblem M) (hm : σ.Poly fun i => ℓ ^ m i) (hw : 0 < w) {S : Set Site} (c : S.Countable) :
    ∃ R : Chart (Idx m w), Disjoint S R.sites ∧ 𝒜.top R = ⊤ ∧ ∀ μ ∈ M, On (↑R.sites)ᶜ μ.sub :=
  exists_chart_off 𝒜 (hasSize_idx hm hw.le).poly ((hasSize_idx hm hw.le).nonempty (by positivity)) hM.finite _ c

variable (z ζ m w) in
def jetRows (s : σ → Set (D × (Fin 3 →₀ ℕ))) (i : σ) : Matrix (s i) (Idx m w i) F :=
  .of fun p k => (shifted (site z (matL p.1.1) + ζ) (binom₃ z (m i) fun j => k j)).coeff p.1.2

theorem jetRows_mulVec (s i x p) : (jetRows z ζ m w s i).mulVec x p = (shifted (site z (matL p.1.1) + ζ) (poly z i x)).coeff p.1.2 := by
  simp [jetRows, poly, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, MvPolynomial.coeff_sum, mul_comm]

theorem vanishes_eq_kills : (fun x : ∀ i, Idx m w i → F => Vanishes z m ζ A fun i => poly z i (x i)) =
    Kills (jetRows z ζ m w fun i => jetsOf (m i) (σ.N i) A) := by
  funext x; exact congrArg Adic.Null (by ext i p; exact (jetRows_mulVec (fun i => jetsOf (m i) (σ.N i) A) ..).symm)

theorem bounded_jetRows (hz : LinearIndependent ℚ_[ℓ] z) (hm : σ.Poly fun i => ℓ ^ m i) {s : σ → Set (D × (Fin 3 →₀ ℕ))}
    (h : ∀ i, ∀ p ∈ s i, matL p.1 ∈ matricesWithRowsInSubgroup (m i)) : Bounded (jetRows z ζ m w s) := by
  obtain ⟨B, d⟩ := exists_hasBoundedDistortion hz
  refine ⟨3 * w * (B * max 1 ‖ζ‖) ^ 3 + 1, (eventually_size_poly_le F hm (w := w) (B := B) (r := max 1 ‖ζ‖) (by positivity) (lt_add_one _)).mono fun i l p k => ?_⟩
  have e := jetRows_mulVec (z := z) (ζ := ζ) s i (Pi.single k 1) p
  specialize l z d (Pi.single k 1)
  rw [Pi.norm_single, norm_one, mul_one, ← size_shifted fun j => le_max_of_le_right (norm_le_pi_norm ζ j)] at l
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at e
  rw [e, ← shifted_shifted]
  exact size_one_le_iff.1 ((size_mono (ρ := 1) (ρ' := fun _ => max 1 ‖ζ‖) zero_le_one fun _ => le_max_left ..).trans l) _ (h i _ p.2) _

variable (z m w) in
def Mark.cond (μ : Mark F K) : Cond F (Idx m w) := fun x => Vanishes z m μ.shift μ.thick fun i => poly z i (x i)

theorem Mark.isCond (μ : Mark F K) (hz : LinearIndependent ℚ_[ℓ] z) (hm : σ.Poly fun i => ℓ ^ m i) : IsCond (μ.cond z m w) := by
  unfold Mark.cond; rw [vanishes_eq_kills]; exact isCond_kills (bounded_jetRows hz hm fun _ _ h => h.1)

private theorem null_union {X : Type} {f : σ → X → F} {s t u : σ → Set X} (h : Null fun i (p : s i) => f i p) (k : Null fun i (p : t i) => f i p)
    (l : ∀ i, u i ⊆ s i ∪ t i) : Null fun i (p : u i) => f i p := fun C => by
  filter_upwards [h C, k C] with i h k p using (l i p.2).elim (fun e => h ⟨_, e⟩) fun e => k ⟨_, e⟩

theorem Mark.cond_rename (hm : IsLevel m) (a : D) :
    (⟨ζ + site z (matL a), fun u => A (u + addr a), Y⟩ : Mark F K).cond z m w = (⟨ζ, A, Y⟩ : Mark F K).cond z m w := by
  funext x
  refine propext (forall_congr' fun C => eventually_congr ((hm.tendsto.eventually (eventually_mem_matricesWithRowsInSubgroup (matL a))).mono fun i h => ?_))
  simp only [Subtype.forall, Prod.forall, jetsOf, Set.mem_ofPred_eq]
  refine (Equiv.addRight a).forall_congr fun b => ?_
  simp only [Equiv.coe_addRight, map_add, add_mem_cancel_right h, add_comm ζ, add_assoc]

theorem on_kernel : On R.sites (kernel 𝒜 z R ζ A) := on_ker ..
theorem kernel_le_top : kernel 𝒜 z R ζ A ≤ 𝒜.top R := ker_le_top ..

theorem kernel_le_kernel (h : ∀ u, A u ≤ max (B u) 0) : kernel 𝒜 z R ζ B ≤ kernel 𝒜 z R ζ A :=
  ker_mono _ _ fun _ _ k => Null.comp k fun _ => Set.inclusion (jetsOf_subset h _ _)

theorem kernel_anti : Antitone (kernel 𝒜 z R ζ) := fun _ _ h => kernel_le_kernel 𝒜 R fun u => le_max_of_le_left (h u)

theorem kernel_of_nonpos (h : ∀ u, A u ≤ 0) : kernel 𝒜 z R ζ A = 𝒜.top R :=
  ker_eq_top _ _ fun _ _ _ => .of_forall fun _ p =>
    (p.2.2.not_ge ((mul_nonpos_of_nonpos_of_nonneg (h _) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _))).elim

theorem kernel_sup (hz : LinearIndependent ℚ_[ℓ] z) (hm : σ.Poly fun i => ℓ ^ m i) :
    kernel 𝒜 z R ζ (A ⊔ B) = kernel 𝒜 z R ζ A ⊓ kernel 𝒜 z R ζ B := by
  refine le_antisymm (le_inf (kernel_anti 𝒜 R le_sup_left) (kernel_anti 𝒜 R le_sup_right)) ?_
  refine (ker_and 𝒜 R (Mark.isCond (K := K) ⟨ζ, A, ⊥⟩ hz hm) (Mark.isCond (K := K) ⟨ζ, B, ⊥⟩ hz hm)).ge.trans (ker_mono _ _ fun x _ h => ?_)
  exact null_union (f := fun i (p : D × _) => (shifted (site z (matL p.1) + ζ) (poly z i (x i))).coeff p.2) h.1 h.2 fun _ => (jetsOf_max ..).le

theorem excess_kernel_le₂ (hz : LinearIndependent ℚ_[ℓ] z) (hm : IsLevel m) (hw : 0 < w) (hA : IsThickness A) (hB : IsThickness B) :
    exc (kernel 𝒜 z R ζ A) (kernel 𝒜 z R ζ B) ≤ rk (𝒜.top R) * (mass (A ⊔ B) - mass A) / w ^ 3 := by
  let s (i : σ) := jetsOf (m i) (σ.N i) (A ⊔ B) \ jetsOf (m i) (σ.N i) A
  have _ (i) : Fintype (s i) := (((hA.sup hB).finite_jets _ _).subset fun _ h => h.1).fintype
  have c := isCond_kills (bounded_jetRows (ζ := ζ) (w := w) hz hm.poly (s := s) fun _ _ h => h.1.1)
  have l : kernel 𝒜 z R ζ A ⊓ 𝒜.ker R (Kills (jetRows z ζ m w s)) ≤ kernel 𝒜 z R ζ B := by
    refine (ker_and 𝒜 R (Mark.isCond (K := K) ⟨ζ, A, ⊥⟩ hz hm.poly) c).ge.trans (ker_mono _ _ fun x _ h => ?_)
    exact null_union (t := s) (f := fun i (p : D × _) => (shifted (site z (matL p.1) + ζ) (poly z i (x i))).coeff p.2) h.1
      (Null.congr h.2 (.of_forall fun i => funext fun p => jetRows_mulVec ..)) fun _ => by simp [s, jetsOf_max]
  have t := (hasSize_idx hm.poly hw.le).tendsto
  have r := le_share_of_card (jetRows z ζ m w s) (((t.sub (((hA.sup hB).tendsto_ncard_jets hm).sub (hA.tendsto_ncard_jets hm))).div t
    (by positivity)).congr fun i => by
      have u : jetsOf (m i) (σ.N i) A ⊆ jetsOf (m i) (σ.N i) (A ⊔ B) := by simp [jetsOf_max]
      have e := Set.ncard_sdiff_add_ncard_of_subset u ((hA.sup hB).finite_jets _ _)
      have p := unitDeg_pos m i
      rw [Fintype.card_eq_nat_card (α := s i), Nat.card_coe_set_eq]
      simp only [Pi.div_apply, ← e, Nat.cast_add, Nat.cast_pow, ← sub_div, add_sub_cancel_right]
      exact div_div_div_cancel_right₀ (by positivity) ..)
  have p := rk_nonneg (𝒜.top R)
  grw [← l, excess_inf_le₂, excess_self₃, kernel_le_top, excess_of_ge₂ (ker_le_top ..), rk_ker _ _ c, ← r]
  apply le_of_eq; field_simp; ring

theorem kernel_rename (hm : IsLevel m) (a : D) : (kernel 𝒜 z R (ζ + site z (matL a)) fun u => A (u + addr a)) = kernel 𝒜 z R ζ A :=
  congrArg (𝒜.ker R) (Mark.cond_rename (K := K) (Y := ⊥) hm a)

theorem le_sol : S ≤ sol 𝒜 z R M ↔ S ≤ 𝒜.top R ∧ ∀ μ ∈ M, S ≤ kernel 𝒜 z R μ.shift μ.thick ⊔ μ.sub := by simp [sol]
theorem sol_le_top : sol 𝒜 z R M ≤ 𝒜.top R := inf_le_left
theorem sol_le_mark (h : μ ∈ M) : sol 𝒜 z R M ≤ kernel 𝒜 z R μ.shift μ.thick ⊔ μ.sub := ((le_sol 𝒜 R).1 le_rfl).2 μ h

theorem sol_insert : sol 𝒜 z R (insert μ M) = sol 𝒜 z R M ⊓ (kernel 𝒜 z R μ.shift μ.thick ⊔ μ.sub) :=
  eq_of_forall_le_iff fun _ => by simp only [le_inf_iff, le_sol, Set.forall_mem_insert]; tauto

theorem sol_union : sol 𝒜 z R (M ∪ N) = sol 𝒜 z R M ⊓ sol 𝒜 z R N := by rw [sol, iInf_union]; exact inf_inf_distrib_left ..

theorem Stronger.sol_le (h : Stronger M N) : sol 𝒜 z R M ≤ sol 𝒜 z R N := (le_sol 𝒜 R).2 ⟨sol_le_top 𝒜 R, fun ν k => by
  obtain ⟨μ, a, b, c, d⟩ := h ν k
  exact (sol_le_mark 𝒜 R a).trans (sup_le_sup (b ▸ kernel_le_kernel 𝒜 R c) d)⟩

theorem on_sol {S : Set Site} (h : ∀ μ ∈ M, On S μ.sub) : On (R.sites ∪ S) (sol 𝒜 z R M) :=
  (On _).inf (On.inl (on_top 𝒜 R)) (on_iInf fun μ => on_iInf fun k => (On _).sup (On.inl (on_kernel 𝒜 R)) (On.inr (h μ k)))

theorem sol_eq_solve : sol 𝒜 z R M = solve 𝒜 R (Mark.cond z m w) Mark.sub M := rfl

theorem countAt_eq_portion : countAt 𝒜 z m w M = w ^ 3 * portion 𝒜 (Mark.cond z m w) Mark.sub M := by unfold countAt; rfl

theorem rk_sol_countAt (hz : LinearIndependent ℚ_[ℓ] z) (hm : σ.Poly fun i => ℓ ^ m i) (hw : 0 < w) (hM : IsProblem M)
    (o : ∀ μ ∈ M, On (↑R.sites)ᶜ μ.sub) : rk (sol 𝒜 z R M) = rk (𝒜.top R) * countAt 𝒜 z m w M / w ^ 3 := by
  rw [sol_eq_solve, rk_solve 𝒜 hM.finite (fun μ _ => μ.isCond hz hm) o, countAt_eq_portion]; field_simp

end SteinbergRankThree.Coordinates
