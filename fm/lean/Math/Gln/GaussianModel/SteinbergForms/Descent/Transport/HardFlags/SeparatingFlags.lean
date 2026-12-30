import Gln.GaussianModel.SteinbergForms.Descent.Transport.HardFlags.TwoConstants
import Gln.GaussianModel.Ramanujan.HardFields.Flags

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Filter Topology RamanujanBound RamanujanBound.HardFields Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open Maass.HardSubspace₂ (Bits Unimodular displacement repeats Separating moved unimodular_swap)
open scoped BigOperators

section
variable {L : Lin} [Ranked L] {ι κ κ' : Type} [Finite ι] [Finite κ] [Finite κ']

theorem displacement_ind (X : L.Sub ι) {g : Mat (κ × ι) (κ × ι)} (h : Unimodular g) : displacement (.ind X) h = √(2 * moved X g) := by
  have r : rk ((X.right κ).map g) = rk (X.right κ) := rk_map_eq fun _ _ e => (h _).1 (by simpa)
  rw [displacement, Flag.map_ind, Flag.map_ind, Flag.d2_ind, ← Real.sqrt_div dist_nonneg, moved, ← mul_div_assoc, dist_comm, Nat.card_prod, Nat.cast_mul]; congr 2
  exact (dist_eq_two_mul_excess ((X.right κ).map g) (X.right κ)).trans (by rw [r]; ring)

theorem exists_moved (e : κ ≃ κ') (g : Mat (κ × ι) (κ × ι)) : ∃ g' : Mat (κ' × ι) (κ' × ι), ∀ X : L.Sub ι, moved X g ≤ moved X g' := by
  let p : Mat (κ' × ι) (κ × ι) := .pull (Prod.map e id)
  refine ⟨(Mat.pull (Prod.map e.symm id)).comp (g.comp p), fun X => ?_⟩
  have h : (X.right κ').map p = X.right κ := le_antisymm (Lin.Sub.map_le_iff.2 fun x m => by simp_all [p])
    fun x m => ⟨x ∘ Prod.map e.symm id, by simp_all, by ext ⟨_, _⟩; simp [p]⟩
  rw [moved, moved, Nat.card_congr e]; gcongr ?_ / _
  refine le_trans (le_of_eq ?_) (excess_map_le₃ p ..)
  rw [← h, Lin.Sub.map_map, Lin.Sub.map_map]; congr 2; ext x ⟨_, _⟩; simp [p]

theorem exists_wideFlag {α σ : Type} [Fintype α] [Nonempty α] [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] {K K' : ℝ} (k0 : 0 < K) (le : K ≤ K')
    {π : α → Equiv.Perm σ} {F : GaussianFoundations.Flag (L.Sub α)} (s : F.LawSupportedIn (.Icc (-1) 1)) (still : displacement F (unimodular_permute π) ≤ K' / √n)
    (wide : K⁻¹ ≤ 𝔼 y : σ × Fin n → Bool, 𝔼 x : σ × Fin n → Bool, mix F (part (Fin n) π .univ (sgn ∘ x) (sgn ∘ y))) : ∃ H : HardFlag L K' n, Wide H K := by
  obtain ⟨y, -, wide⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty wide
  have b := Flag.lawSupportedIn_Icc_iff.1 s
  have w : √n / K ≤ 𝔼 ξ, wid F fun a => matchSum ξ y.curry (π a) := by
    grw [div_eq_mul_inv, wide, Finset.mul_expect]
    refine (Fintype.expect_equiv (.curry ..) _ _ fun x => ?_).le
    rw [← abs_of_nonneg (Real.sqrt_nonneg n), ← mix_smul, wid, Nat.card_eq_fintype_card, neg_add']
    simp only [show ∀ f : α → ℝ, obs (L := L) f = ofFun f from fun _ => by ext; simp]
    refine congrArg (mix F) (funext fun a => ?_)
    have (a b : Bool) : sgn a * sgn b = if a = b then 1 else -1 := by cases a <;> cases b <;> simp [sgn]
    have p := NeZero.pos n
    simp only [Pi.smul_apply, part_apply, matchSum, Function.comp_apply, this, Real.sqrt_mul (Nat.cast_nonneg _), smul_eq_mul, Fintype.card_fin]; field_simp; rfl
  refine ⟨{ σ, α, π, ν := F, word := y.curry, bdd := ⟨2, top_unique (b.1.ge.trans (F.antitone (by simp))), b.2 _ one_lt_two⟩,
            norm_le := by simpa [normalisedDist, d] using d_zero_le s, still := ?_, wide := le_trans (by gcongr) w }, w⟩
  rw [← normalisedDist_map _ _ (isEmb (unimodular_permute π)), normalisedDist_comm]
  refine le_trans (le_of_eq (congrArg (normalisedDist · _) (GaussianFoundations.Flag.ext fun t => ?_))) still
  exact le_antisymm (Lin.Sub.map_le_iff.2 le_rfl) ((unimodular_permute π _).2.forall.2 fun x m => ⟨x, m, rfl⟩)

theorem frequently_wide [Complete L] (sep : Separating (⊤ : Class L)) : ∃ K > 0, ∀ ε > 0, ∃ᶠ n : ℕ in atTop, ∃ H : HardFlag L (ε * √n) n, Wide H K := by
  obtain ⟨c, c0, sep⟩ := sep
  have m0 := Maass.HardSubspace₂.Permutations.meanPos_pos
  obtain ⟨γ, γ0, eγ⟩ : ∃ γ > 0, 3 * γ = Maass.HardSubspace₂.Permutations.meanPos / 24576 * (c / 160) := ⟨_, by positivity, mul_div_cancel₀ _ three_ne_zero⟩
  obtain ⟨T, T0, signs⟩ := exists_signs (L := L) γ0
  refine ⟨T / γ, by positivity, fun ε pos => frequently_iff.2 fun {U} late => ?_⟩
  obtain ⟨δ, δ0, δε, δc⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ c / 40 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have e0 : 0 < c * δ ^ 2 / 4 := by positivity
  obtain ⟨N, late⟩ := eventually_atTop.1 <| Eventually.and late <| (eventually_ge_atTop 3).and <|
    (((tendsto_const_div_atTop_nhds_zero_nat (32 : ℝ)).rpow_const (.inr c0.le)).eventually_le_const (by rwa [Real.zero_rpow c0.ne'] : _ < c * δ ^ 2 / 4)).and
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pos).eventually_ge_atTop (T / γ))
  obtain ⟨l, big, sep⟩ := frequently_atTop.1 (sep 3 _ e0) ((N + 1) * 2 ^ (4 * (N + 1)) + 1)
  obtain ⟨m, lo, hi⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => l ≤ n * 2 ^ (4 * n)) (by omega) ⟨l, Nat.le_mul_of_pos_right _ (by positivity)⟩
  have Nm : N < m := not_le.1 fun h => (hi.trans (by gcongr)).not_gt big
  obtain ⟨n, en⟩ : ∃ n, m + 1 = n := ⟨_, rfl⟩
  have ratio : 2 ^ (4 * n) * n ≤ 32 * l := by
    rw [← en, mul_add 4, pow_add, show 2 ^ (4 * 1) = 16 from rfl]; generalize 2 ^ (4 * m) = a at lo ⊢
    nlinarith only [not_le.1 lo, Nat.le_mul_of_pos_left a (N.zero_le.trans_lt Nm)]
  obtain ⟨mem, three, small, large⟩ := late n (by omega)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨π, -, apart⟩ := exists_perms (α := Bits l) (Λ := Bits (4 * n)) (r := 1) three (by simp) (by simpa using Nat.pow_le_pow_right two_pos (en ▸ hi))
  obtain ⟨g, hg⟩ := exists_moved (L := L) (κ' := Fin (2 ^ (4 * n)) → Bool) (Fintype.equivOfCardEq (by simp)) (permute π)
  choose f hf using fun b => exists_moved (L := L) (.refl _) (Maass.HardSubspace₂.Copies.inside (Fin 0 → Bool) (shears (Fin l) b 1))
  obtain ⟨X, -, far, low⟩ := sep ![2 ^ (4 * n), 0, 0] fun | 0 => g | 1 => f false | 2 => f true
  have still {x : ℝ} {y} (l : x ≤ y) (h : c * y ≤ c * δ ^ 2 / 4 + c * δ ^ 2 / 4) : √(2 * x) ≤ δ :=
    Real.sqrt_le_iff.2 ⟨δ0.le, le_of_mul_le_mul_left (by linear_combination 2 * h + 2 * c * l) c0⟩
  have s : (Flag.ind X).LawSupportedIn (.Icc (-1) 1) := Flag.lawSupportedIn_Icc_iff.2 (by simp only [Flag.ind_apply]; clear * -; grind)
  obtain ⟨S, wide⟩ := exists_wide (κ := Fin 0 → Bool) s (ε := δ) fun b => by
    rw [displacement_ind]; refine still (hf b X) (le_add_of_le_of_nonneg ?_ e0.le)
    cases b; exacts [by simpa [Real.zero_rpow c0.ne'] using! low 1, by simpa [Real.zero_rpow c0.ne'] using! low 2]
  rw [displacement_ind, Real.sq_sqrt (by linarith only [far, c0])] at wide
  refine ⟨n, mem, exists_wideFlag (π := π) (by positivity) large s ?_ ?_⟩
  · rw [mul_div_cancel_right₀ _ (by positivity), displacement_ind]
    refine (still (hg X) ((low 0).trans (add_le_add_right (le_trans (Real.rpow_le_rpow (by positivity) ?_ c0.le) small) _))).trans δε
    exact (div_le_div_iff₀ (by norm_cast; omega) (by positivity)).2 (by norm_cast)
  · have := (mix_large (.ind X) (fun _ _ => Subsingleton.elim ..) apart S).trans (signs π .univ s)
    grw [← show c / 160 ≤ mixSet (.ind X) S by linarith only [wide, far, δc], ← eγ] at this
    rw [inv_div, div_le_iff₀ T0]; linarith only [this]

end

open GaussianFoundations.Laurent RamanujanBound.Pigeon in
theorem exists_opRelation {L : Lin} [Tensor L] [Complete L] [Products L] (sep : Separating (⊤ : Class L)) (J : Type) [Fintype J] [Nonempty J] {η : ℝ}
    (pos : 0 < η) : ∃ R, ∀ {S : Set Site} (G : Letters (Op L) J (Fin R) Bool), S.Countable → (∀ l a v, Lies S (G.u l a v)) →
      ∃ δ ≤ η, Nonempty (OpRelation S G δ) := by
  obtain ⟨K, k0, H⟩ := frequently_wide sep
  have J0 := Fintype.card_pos (α := J)
  obtain ⟨ε, ε0, a, b⟩ : ∃ ε > 0, ε ≤ η / (4800 * Fintype.card J ^ 2 * K ^ 2) ∧ ε ≤ 1 / (32 * K) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨n, four, H, w⟩ := frequently_atTop.1 (H ε ε0) 4
  have b0 : 0 < n / 4 := by omega
  refine ⟨2 ^ (n / 4), fun {S} G c0 oG => ?_⟩
  obtain ⟨T, cT, o⟩ := Maass.exists_on_of_stronglyMeasurable H.ν.antitone.stronglyMeasurable
  obtain ⟨g, d⟩ := Site.exists_disjoint cT c0
  obtain ⟨h⟩ := hallData_of_wide c0 G oG b0 (by simp) (H.map (perm g)).isUniform_uniform (cT.image g) d (fun t => (On _).right (On.image (o t) g)) k0
    (by positivity) (Wide.uniform (le_of_le_of_eq w (Finset.expect_congr rfl fun _ _ => (width_extend (perm g) H.ν _).symm))) (by omega) ((HardFlag.phase_reading_le_sqrt _ (k := 1) (by simp) id).trans (by
      grw [b]; simp; field_simp; norm_num))
  refine ⟨_, ?_, (h.packed c0 oG).some.relation c0 oG⟩
  have : √n ≤ 3 * √(n / 4 : ℕ) := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by simp)]; norm_cast; omega⟩
  grw [a, this]; field_simp; norm_num

end SteinbergForms.Descent.Transport
