import Gln.GaussianModel.RankTwo.MainComponent.Pencil.PetridisDoubling
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.PetridisInequality
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Component.Column
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {α Ω : Type} {R S T : Set Site} {N V : K.Sub Unit} {Θ μ η n v x c : ℝ} {p q : ℕ}

theorem len_van_perm {k B : α → K.Sub Unit} (g h : Equiv.Perm Site) (Θ t) (cR : R.Countable) (cT : T.Countable) (ok : ∀ r, On R (k r)) (oV : On T V)
    (oB : ∀ r, On T (B r)) (d : Disjoint R T) (d' : Disjoint (g '' R) (h '' T)) :
    len (lat (perm h V)) (van (fun r => perm g (k r) ⊔ perm h (B r)) Θ t) = len (lat V) (van (k ⊔ B) Θ t) := by
  obtain ⟨σ, a, b⟩ := Site.exists_glue₂ cR cT g h d d'
  simp [← len_move σ (lat V), On.congr oV b, On.congr (oB _) b, On.congr (ok _) a]

theorem bdd_len_van {Y : Ω → K.Mod Unit} (l : ∀ ω, Y ω ≤ ball 0) (D : Ω → α → K.Sub Unit) (Θ t) : Bdd fun ω => len (Y ω) (van (D ω) Θ t) :=
  .of_mem fun ω => ⟨len_nonneg .., len_mono (l ω) (ball_le_van ..)⟩

theorem len_kernel_le {E : K.Sub Unit} {X Z J M : K.Mod Unit} (cT : T.Countable) (_ : On T V) (_ : On (T ∪ R) E) (_ : Lies (T ∪ R)ᶜ X) (_ : Lies (T ∪ R)ᶜ Z)
    (_ : X ≤ ball 0) (_ : ball Θ ≤ Z) (j : Z ≤ J) (m : M ≤ X ⊓ sub E ⊓ J) (h : hallLen T (lat V) (rk E) X J ≤ len (lat E • X) J + η) :
    ∃ Y, IsHallMin T (lat V) (rk E) X J Y ∧ len M Z ≤ rk E * len Y Z + η := by
  obtain ⟨Y, y⟩ := IsPencil.exists_isHallMin (T := T) (S := lat V) (X := X) (J := J) ⟨cT, by rw [lat_smul]; within, by sites, by sites⟩ _ (rk_nonneg E)
  have e := len_lat_smul (N := E) bot_le X Z
  rw [lat_smul] at e h; simp [exc, rk_bot] at e h
  refine ⟨Y, y, ?_⟩
  linarith [y.eq, len_mono_left m Z, len_eq_of_le_right (X ⊓ sub E) j, len_nonneg (lat V • Y) J,
    mul_le_mul_of_nonneg_left (len_triangle X Y Z y.within (by within [y.le])) (rk_nonneg E)]

variable [DecidableEq α]

theorem exists_low (F : α → ℝ) {u : Finset α} (h : #u = p + q) : ∃ t ⊆ u, #t = p ∧ #(u \ t) = q ∧ q * ∑ r ∈ t, F r ≤ p * ∑ r ∈ u \ t, F r := by
  obtain ⟨t, m, low⟩ := (u.powersetCard p).exists_min_image (∑ r ∈ ·, F r) (by simp [h])
  obtain ⟨i, e⟩ := mem_powersetCard.1 m
  have f : #(u \ t) = q := by grind
  have : ∑ a ∈ t, ∑ _b ∈ u \ t, F a ≤ ∑ _a ∈ t, ∑ b ∈ u \ t, F b := by
    gcongr with a m b m'
    have := low (insert b (t.erase a)) (by grind)
    rw [sum_insert (by grind), ← add_sum_erase _ _ m] at this; linarith
  exact ⟨t, i, e, f, by simpa [e, f, mul_sum] using this⟩

theorem mean_len_le [Fintype α] (m : Weight Ω) [m.IsMean] {k A B : Ω → α → K.Sub Unit} {Y : Ω → K.Mod Unit} {s u : Finset α}
    (hN : ∀ ω, System S N (A ω) n) (hV : ∀ ω, System T V (B ω) v) (cR : R.Countable) (cS : S.Countable) (cT : T.Countable) (_ : Disjoint S T)
    (_ : Disjoint R (S ∪ T)) (double : ∀ ω (Q : Set Site), Q.Countable → ∃ R', Disjoint Q R' ∧ Nonempty (Double R R' (k ω) μ η))
    (y : ∀ ω, Y ω ≤ lat N ⊓ van (k ω ⊔ A ω) Θ s) (oY : ∀ ω, Lies Tᶜ (Y ω)) (ratio : ∀ ω, HasRatio T (lat V) (x * v) (Y ω) (van (k ω ⊔ A ω ⊔ B ω) Θ u))
    (det : ∀ t ⊆ u, #t = p → (m fun ω => len (lat N ⊓ van (k ω ⊔ A ω) Θ (s ∪ t)) (van (k ω ⊔ A ω) Θ univ)) ≤ η * (p * (μ * n)))
    (fills : ∀ t, #t = q → (1 - η ^ 3) * (q * (μ * v)) ≤ m fun ω => len (lat V) (van (k ω ⊔ B ω) 1 t)) (size : #u = p + q) (few : x * p < c * q)
    (c1 : c ≤ 1) (Θ0 : 0 ≤ Θ) (μ0 : 0 < μ) (η0 : 0 < η) (n0 : 0 ≤ n) (v0 : 0 < v) (x0 : 0 ≤ x) :
    (1 - c) * (m fun ω => len (Y ω) (van (k ω ⊔ A ω) Θ univ)) ≤ 4 * (Θ + 1) * η * (p * (μ * n)) := by
  have yN (ω) : Y ω ≤ lat N := (y ω).trans inf_le_left
  have this (ω) : ∃ f : α → ℝ, (∀ r, f r ∈ Set.Icc 0 (Θ * n / η ^ 2)) ∧ ∀ t,
      let e := len (lat N ⊓ van (k ω ⊔ A ω) Θ (s ∪ t)) (van (k ω ⊔ A ω) Θ univ)
      len (Y ω) (van (k ω ⊔ A ω) Θ univ) ≤ ∑ r ∈ t, (f r + η * (μ * n)) + e ∧ ∀ t' ⊆ u, v * (∑ r ∈ t', f r - #t' * (3 * η * Θ * (μ * n))) ≤
        x * v * (∑ r ∈ t, f r + e) + n * (Θ + 1) / η ^ 2 * (#t' * (μ * v) - len (lat V) (van (k ω ⊔ B ω) 1 t')) := by
    clear det fills
    specialize y ω; specialize yN ω; specialize hN ω; specialize hV ω; specialize oY ω
    obtain ⟨Q, cQ, _⟩ := exists_lies (Y ω)
    obtain ⟨R', _, ⟨d⟩⟩ := double ω _ (cQ.union (cS.union cT))
    have off : Disjoint S (R ∪ R') := by sites
    have u0 : 0 < rk d.U := d.large.trans_lt' (by positivity)
    refine ⟨fun r => d.value (A ω) Θ (Y ω) r / rk d.U, fun r => ⟨div_nonneg (len_nonneg ..) u0.le, ?_⟩, fun t => ⟨?_, fun t' i => ?_⟩⟩
    · dsimp only; grw [d.value_le hN off Θ0 yN, ← d.large]; apply le_of_eq; field_simp
    · have b := ball_le_van (k ω ⊔ A ω) Θ
      refine (len_mono_right _ (inf_le_right (a := van (k ω ⊔ A ω) Θ t))).trans ?_
      rw [len_inf_eq _ _ _]
      refine add_le_add ((len_finsetInf_le _ _ _).trans (sum_le_sum fun r _ => ?_)) (len_mono_left ?_ _)
      · rw [← sub_le_iff_le_add, le_div_iff₀' u0]; exact d.le_value hN off η0.le yN (by sites) r
      · grw [y, inf_assoc, van, van, van, inf_union]
    · have b := ball_le_van (k ω ⊔ A ω ⊔ B ω) Θ u
      have l : lat V • Y ω ≤ Y ω := smul_le_self (lat_le_ball _) (by sites [hV.source])
      have key := d.le_len hN off hV (by sites) Θ0 (by positivity) yN (by sites) ((ratio ω).quot (van_mono (fun _ => le_rfl) i)) (subset_univ t')
      have e := len_van_perm d.g 1 1 t' cR cT d.on_ker hV.source hV.kernel (by sites) (by simpa using Set.disjoint_of_subset_left d.copy (by sites))
      have most : 0 ≤ #t' * (μ * v) - len (lat V) (van (k ω ⊔ B ω) 1 t') := sub_nonneg.2 <| (len_finsetInf_le _ _ _).trans <| by
        simp [-Hom.map_sup, fun r => len_point (hV.le r) (k ω r) zero_le_one (by sites [hV.source, hV.kernel r, d.on_ker r]), d.excessColumnKerEq, hV.rank]
      simp only [perm_one] at e
      grw [e, d.len_le hN off y t] at key
      refine le_of_mul_le_mul_left ?_ u0
      have := mul_le_mul_of_nonneg_left d.large (mul_nonneg (show 0 ≤ n * (Θ + 1) / η ^ 2 by positivity) most)
      simp only [← sum_div]
      linear_combination (norm := (apply le_of_eq; field_simp; ring)) key + this
  choose f mem h using this
  have bf (r) : Bdd (f · r) := .of_mem fun ω => mem ω r
  obtain ⟨t, i, ep, eq, low⟩ := exists_low (fun r => m (f · r)) size
  have be := bdd_len_van (Y := fun ω => lat N ⊓ van (k ω ⊔ A ω) Θ (s ∪ t)) (fun _ => inf_le_of_left_le (lat_le_ball _)) (fun ω => k ω ⊔ A ω) Θ univ
  have bV := bdd_len_van (fun _ => lat_le_ball V) (fun ω => k ω ⊔ B ω) 1 (u \ t)
  have a := m.mono (fun ω => (h ω t).1) (bdd_len_van (fun ω => (yN ω).trans (lat_le_ball _)) ..) (.add (by fun_prop) be)
  have b := m.mono (fun ω => (h ω t).2 (u \ t) sdiff_subset) (by fun_prop) (.add (.mul (.const _) (.add (by fun_prop) be)) (.mul (.const _) (.sub (.const _) bV)))
  simp only [m.map_add, m.map_sub, m.const_mul, m.map_sum, m.const, Weight.IsMean.mass_eq, one_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ep, eq] at a b
  have F0 : 0 ≤ ∑ r ∈ t, m (f · r) := sum_nonneg fun r _ => m.nonneg (fun ω => (mem ω r).1) (bf r)
  grw [det t i ep] at a; grw [det t i ep, ← fills _ eq] at b
  generalize ∑ r ∈ t, m (f · r) = F, ∑ r ∈ u \ t, m (f · r) = G at *
  replace b : G ≤ x * (F + η * (p * (μ * n))) + (4 * Θ + 1) * η * (q * (μ * n)) :=
    le_of_mul_le_mul_left (by linear_combination (norm := (apply le_of_eq; field_simp; ring)) b) v0
  have cq : 0 < c * q := few.trans_le' (by positivity)
  have c0 : 0 < c := pos_of_mul_pos_left cq q.cast_nonneg
  have : F ≤ c * (F + η * (p * (μ * n))) + (4 * Θ + 1) * η * (p * (μ * n)) :=
    le_of_mul_le_mul_left (by linear_combination low + (p : ℝ) * b + (F + η * (p * (μ * n))) * few.le) (pos_of_mul_pos_right cq c0.le)
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 c1), show 0 ≤ (1 + c) * η * (p * (μ * n)) by positivity]

end RankTwoForms.Component.Column
