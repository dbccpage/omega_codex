import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.DisjointSupports
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Inequalities
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.JetEmbedding

namespace SteinbergRankThree.Coordinates.Separate
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ ζ' : Fin 3 → F} {m : σ → ℕ} {B w w' η : ℝ} {A A' : Addr → ℝ} {M : Set (Mark F K)} {Y : K.Sub Unit} {J : Type*}

def Samples (B w : ℝ) (A : Addr → ℝ) : Prop :=
  ∃ r η, 0 ≤ r ∧ r ≤ 1 ∧ 81 * (B ^ 2 * r) ^ 3 * w < η ∧ ∀ b : M3 ℚ_[ℓ], ∃ a : D, η ≤ A (addr a) ∧ ∀ j, ‖b j - matL a j‖ ≤ r

theorem exists_window (B w : ℝ) (p : 0 < η) : ∃ C, IsCompact C ∧ ∀ A : Addr → ℝ, (∀ u ∈ C, η ≤ A u) → Samples B w A := by
  have : ∀ᶠ r : ℝ in 𝓝 0, r ≤ 1 ∧ 81 * (B ^ 2 * r) ^ 3 * w < η :=
    (eventually_le_nhds one_pos).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
  obtain ⟨r, q, l, k⟩ := this.exists_gt
  obtain ⟨C, c, h⟩ := exists_compact_addr (V := {b | ∀ j, ‖b j‖ < r}) <| eventually_all.2 fun j =>
    (continuous_apply j).norm.continuousAt.eventually_lt continuousAt_const (norm_zero.trans_lt q)
  exact ⟨C, c, fun A a => ⟨r, η, q.le, l, k, fun b => (h 0 (-b)).imp fun d k =>
    ⟨a _ (by simpa using k.1), fun j => by rw [norm_sub_rev, sub_eq_add_neg]; exact (k.2 j).le⟩⟩⟩

namespace Samples

theorem mono (h : Samples B w' A) (hz : HasBoundedDistortion z B) (l : w ≤ w') : Samples B w A :=
  have := hz.pos
  let ⟨r, η, a, b, c, d⟩ := h; ⟨r, η, a, b, lt_of_le_of_lt (by gcongr) c, d⟩

theorem kernel_eq (h : Samples B w A) (hz : HasBoundedDistortion z B) (hm : IsLevel m) (R : Chart (Idx m w)) : kernel 𝒜 z R ζ A = ⊥ :=
  let ⟨_, _, _, b, c, d⟩ := h
  𝒜.ker_eq_bot R fun x _ v => (hz.faint_poly hm.poly).1 <| hz.faint_of_vanishes hm.poly c (ofDegree_poly z x)
    (.of_forall fun _ => b.trans (one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos ℓ)))) d v

theorem sol_le (h : Samples B w A) (hz : HasBoundedDistortion z B) (hm : IsLevel m) (R : Chart (Idx m w)) (i : ⟨ζ, A, Y⟩ ∈ M) : sol 𝒜 z R M ≤ Y := by
  simpa [h.kernel_eq 𝒜 hz hm] using sol_le_mark 𝒜 R (z := z) i

theorem count_le (h : Samples B w A) (hz : HasBoundedDistortion z B) (hw : 0 < w) (hM : IsProblem M) (i : ⟨ζ, A, Y⟩ ∈ M) : count 𝒜 z w M ≤ rk Y * w ^ 3 := by
  obtain ⟨R, -, t, o⟩ := hM.exists_chart 𝒜 (isLevel_stdLevel σ).poly hw countable_empty
  have := rk_mono (h.sol_le 𝒜 hz (isLevel_stdLevel σ) R i)
  rwa [rk_sol 𝒜 R hz.indep (isLevel_stdLevel σ) hw hM o, t, rk_top, Nat.card_unique, Nat.cast_one, one_mul, div_le_iff₀ (by positivity)] at this

theorem count_le_count (h : Samples B w A) (hz : HasBoundedDistortion z B) (hw : 0 < w) (hM : IsProblem M) (a : IsThickness A) (b : IsThickness A') :
    count 𝒜 z w (insert ⟨ζ, A, Y⟩ M) ≤ count 𝒜 z w (insert ⟨ζ', A', Y⟩ M) := by
  obtain ⟨R, -, t, o⟩ := (hM.insert (μ := ⟨ζ, A, Y⟩) a).exists_chart 𝒜 (isLevel_stdLevel σ).poly hw countable_empty
  have : rk (sol 𝒜 z R (insert ⟨ζ, A, Y⟩ M)) ≤ rk (sol 𝒜 z R (insert ⟨ζ', A', Y⟩ M)) := by
    simp only [sol_insert, h.kernel_eq 𝒜 hz (isLevel_stdLevel σ)]; gcongr; exact bot_le
  rwa [rk_sol 𝒜 R hz.indep (isLevel_stdLevel σ) hw (hM.insert a) o, rk_sol 𝒜 R hz.indep (isLevel_stdLevel σ) hw (hM.insert b) (by simpa using o), t,
    rk_top, Nat.card_unique, Nat.cast_one, one_mul, one_mul, div_le_div_iff_of_pos_right (by positivity)] at this

theorem count_add_le (h : Samples B w A) (hz : HasBoundedDistortion z B) (hw : 0 < w) (hM : IsProblem M) (i : ⟨ζ, A, Y⟩ ∈ M) {C : J → Addr → ℝ}
    {X : J → K.Sub Unit} (c : ∀ a, ⟨ζ, C a, X a⟩ ∈ M) (l : ∀ a u, 0 < C a u → C a u ≤ A u ∧ ∀ b, 0 < C b u → b = a) (s : Finset J) :
    count 𝒜 z w M + ∑ a ∈ s, mass (C a) * exc Y (X a) ≤ mass A * rk Y := by
  classical
  obtain ⟨R, -, t, o⟩ := hM.exists_chart 𝒜 (isLevel_stdLevel σ).poly hw countable_empty
  have y : On _ Y := o _ i
  have k (A) := on_kernel 𝒜 R (z := z) (ζ := ζ) (A := A)
  have le := h.sol_le 𝒜 hz (isLevel_stdLevel σ) R i
  have ex {A A'} (a : IsThickness A) (b : IsThickness A') (l : ∀ u, A u ≤ max (A' u) 0) :
      exc (kernel 𝒜 z R ζ A) (kernel 𝒜 z R ζ A') ≤ (mass A' - mass A) / w ^ 3 := by
    grw [excess_kernel_le₂ 𝒜 R hz.indep (isLevel_stdLevel σ) hw a b, t, rk_top, Nat.card_unique, Nat.cast_one, one_mul, mass_le_mass (A := A ⊔ A') b fun u => max_le (l u) le_sup_left]
  obtain ⟨U, u, v, e, r⟩ : ∃ U, IsThickness U ∧ (∀ u, 0 < U u → ∃ a ∈ s, C a u = U u) ∧ mass U = ∑ a ∈ s, mass (C a) ∧
      exc (sol 𝒜 z R M) (kernel 𝒜 z R ζ U) ≤ ∑ a ∈ s, mass (C a) / w ^ 3 * rk (Y ⊓ X a) := by
    induction s using Finset.induction with
    | empty => exact ⟨0, .zero, by simp, by simp [mass_of_nonpos], by rw [kernel_of_nonpos 𝒜 R (by simp), excess_eq_zero₂.2 (sol_le_top ..)]; rfl⟩
    | insert a s n ih =>
      obtain ⟨U, u, v, e, r⟩ := ih
      have b : IsThickness (C a) := hM.thick _ (c a)
      have x : On _ (X a) := o _ (c a)
      have d : Misses (C a) U := fun u p q => let ⟨b, m, e⟩ := v u q; n ((l a u p).2 b (e ▸ q) ▸ m)
      refine ⟨_, b.sup u, fun u => max_rec' (fun t => 0 < t → ∃ b ∈ insert a s, C b u = t) (by simp) fun p => by simp [v u p],
        by rw [d.mass_sup b u, Finset.sum_insert n, e], ?_⟩
      have : sol 𝒜 z R M ≤ ⊤ ⊓ (Y ⊓ X a) ⊔ kernel 𝒜 z R ζ (C a) := by
        have := inf_sup_pow (On.indep y (k (C a)) disjoint_compl_left) (On.indep x (k _) disjoint_compl_left)
        simp only [Lin.Sub.pow_unit] at this
        rw [top_inf_eq, this, sup_comm (X a)]; exact le_inf (le_sup_of_le_left le) (sol_le_mark 𝒜 R (c a) :)
      have f := ex .zero b fun _ => le_sup_right
      rw [kernel_of_nonpos 𝒜 R (by simp), t, mass_of_nonpos (A := 0) (by simp), sub_zero] at f
      grw [kernel_sup 𝒜 R hz.indep (isLevel_stdLevel σ).poly, excess_inf_le₂, r, Finset.sum_insert n, this, excess_sup_le₂, excess_self₃, add_zero, ← f,
        ← isProduct_inf.excess_tensor_eq .top_left (On.indep_compl (k _) ((On _).inf y x))]
      · exact add_le_add (excess_mono₃ le_rfl inf_le_left) le_rfl
      · simp
  have f := ex u (hM.thick _ i) fun u => (le_or_gt (U u) 0).elim le_sup_of_le_right fun p =>
    let ⟨a, _, e⟩ := v u p; le_sup_of_le_left (e ▸ (l a u (e ▸ p)).1)
  simp only [h.kernel_eq 𝒜 hz (isLevel_stdLevel σ), excess_bot₂] at f
  have g : rk (sol 𝒜 z R M ⊓ kernel 𝒜 z R ζ U) ≤ rk Y * ((mass A - mass U) / w ^ 3) := by
    grw [le, (On.indep_compl (k _) y).symm.rk_inf, f]; simp
  rw [excess_eq_rank_sub_rank_inf₂, rk_sol 𝒜 R hz.indep (isLevel_stdLevel σ) hw hM o, t, rk_top, Nat.card_unique, Nat.cast_one, one_mul] at r
  have := add_le_add r g
  simp only [sub_add_cancel, div_mul_eq_mul_div, ← Finset.sum_div, mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right (pow_pos hw 3)] at this
  simp only [excess_eq_rank_sub_rank_inf₂, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← e]; linarith

end Samples

theorem exists_translates_count_insert_eq (B w' : ℝ) {β : Addr → ℝ} (b : IsThickness β) (p : 0 < β 0) : ∃ s : Finset D,
    ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (𝒜 : Adic σ F K) {z w M Y}, HasBoundedDistortion z B →
      0 < w → w ≤ w' → IsProblem M → (∀ a ∈ s, count 𝒜 z w (insert ⟨0, fun u => β (u - addr a), Y⟩ M) = count 𝒜 z w M) →
        ∀ ζ A, IsThickness A → count 𝒜 z w (insert ⟨ζ, A, Y⟩ M) = count 𝒜 z w M := by
  classical
  obtain ⟨C, c, h⟩ := exists_window B w' (half_pos p)
  have := b.continuous
  obtain ⟨s, l⟩ := c.elim_finite_subcover (fun a : D => {u | β 0 / 2 < β (u - addr a)}) (fun a => isOpen_lt (by fun_prop) (by fun_prop))
    fun u _ => mem_iUnion.2 (denseRange_addr.exists_mem_open (s := {v | β 0 / 2 < β (u - v)}) (isOpen_lt (by fun_prop) (by fun_prop)) ⟨u, by simpa⟩)
  refine ⟨insert 0 s, fun 𝒜 z w M Y hz hw le hM e ζ A a => (count_insert_le 𝒜 hz.indep hw hM a).antisymm ?_⟩
  obtain ⟨t, e⟩ := Finset.sup'_induction (s.insert_nonempty 0) (fun a u => β (u - addr a))
    (p := fun A => IsThickness A ∧ count 𝒜 z w M ≤ count 𝒜 z w (insert ⟨0, A, Y⟩ M)) (fun A a A' b => ⟨a.1.sup b.1, by
      have := count_sub_insert_le 𝒜 hz.indep hw (hM.insert (μ := ⟨0, A', Y⟩) b.1) hM (μ := ⟨0, A, Y⟩) a.1 (.of_subset (subset_insert ..)) le_rfl
      rw [count_insert_sup 𝒜 hz.indep hw hM a.1 b.1]; linarith [a.2, b.2]⟩)
    fun a m => ⟨by simpa only [sub_eq_add_neg] using b.comp_add _, (e a m).ge⟩
  refine e.trans (((h _ fun u m => ?_).mono hz le).count_le_count 𝒜 hz hw hM t a)
  obtain ⟨a, m, k⟩ := mem_iUnion₂.1 (l m)
  exact (le_of_lt k).trans (Finset.le_sup' (fun a u => β (u - addr a)) (Finset.mem_insert_of_mem m) u)

end SteinbergRankThree.Coordinates.Separate
