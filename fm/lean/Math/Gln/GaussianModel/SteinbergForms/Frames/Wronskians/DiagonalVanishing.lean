import Gln.GaussianModel.SteinbergForms.HalfSpace.GraphIdeals

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open SteinbergRankThree.Half SteinbergForms.Hs Function Filter Ideals Finset
open scoped NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {x y z : Hs m} {p q : Fin (m + 1) → ℚ_[ℓ]}

def beyond (x z : Hs m) : ℝ≥0 := 1 ⊔ spread x z / ℓ ^ 4

@[simp] theorem one_le_beyond (x z : Hs m) : 1 ≤ beyond x z := le_sup_left

theorem exists_rootPeak (x : Hs m) : ∃ θ : Hs m → Cl, IsFn ⊥ θ ∧ ‖θ x‖₊ = canon x ^ (peakDeg m * 2) ∧
    ∀ z, ‖θ z‖₊ * beyond x z ≤ canon z ^ (peakDeg m * 2) := by
  obtain ⟨γ, e⟩ := exists_crest x
  rw [mem_crest] at e
  refine ⟨(slash (peakDeg m) γ peak · ^ 2), (isFn_slash isFn_peak _ _).pow _, by simp [e, pow_mul], fun z => ?_⟩
  have k := peak_pow_mul_spread γ x z
  rw [e, div_self (by simp), one_mul, div_pow, div_mul_eq_mul_div, div_le_comm₀ (by simp) (pow_pos ell_pos _), mul_div_assoc] at k
  rw [beyond, mul_max, nnnorm_pow, pow_mul]
  exact max_le (by grw [slash_peak_le, mul_one]) k

theorem nnnorm_sub_eq {a b : Cl} (n : ‖a‖₊ ≠ ‖b‖₊) : ‖a - b‖₊ = ‖a‖₊ ⊔ ‖b‖₊ := by
  rw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by simpa), nnnorm_neg]

theorem form_lt (n : p ≠ 0) (h : ℓ ^ 4 * ‖x.form p‖₊ ≤ ‖x.form q‖₊) : ‖x.form p‖₊ < ‖x.form q‖₊ :=
  h.trans_lt' (lt_mul_of_one_lt_left (by simpa) (one_lt_pow₀ one_lt_ell (by simp)))

theorem sup_form_le (n : p ≠ 0) (h : ℓ ^ 4 * ‖x.form p‖₊ ≤ ‖x.form q‖₊) (z : Hs m) :
    ‖z.form p‖₊ ⊔ ‖z.form q‖₊ ≤ (if ‖z.form p‖₊ = ‖z.form q‖₊ then beyond x z else 1) * ‖z.form p - z.form q‖₊ := by
  split_ifs with e
  swap; rw [one_mul, nnnorm_sub_eq e]
  have k := spread_le_iff.1 (le_refl (spread x z)) (p - q) p
  rw [map_sub, map_sub, nnnorm_sub_eq (form_lt n h).ne, sup_eq_right.2 (form_lt n h).le] at k
  grw [← e, max_self, beyond, ← le_sup_right, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ell_pos _)]
  grw [← h] at k
  exact le_of_mul_le_mul_left (a := ‖x.form p‖₊) (by convert k using 1 <;> ring) (by simpa)

theorem exists_ratios {r : ℕ} (h : ℓ ^ (r + 8) < spread x y) : ∃ v : Fin r → Hs m → Cl, (∀ i, IsFn ⊥ (v i) ∧ ‖v i x - v i y‖₊ = 1 ∧
    ∀ z z', spread z z' = 1 → ‖v i z‖₊ = ‖v i z'‖₊) ∧ ∀ z, ∏ i, (1 ⊔ ‖v i z‖₊) ≤ beyond x z ⊓ beyond y z := by
  have k := mt spread_le_iff.2 h.not_ge
  push Not at k
  obtain ⟨a, b, k⟩ := k
  have na : a ≠ 0 := by rintro rfl; simp at k
  have nb : b ≠ 0 := by rintro rfl; simp at k
  have pa : 0 < ‖x.form a‖₊ := by simpa
  have pb : 0 < ‖x.form b‖₊ := by simpa
  have L := ell_pos
  obtain ⟨e, lo, hi⟩ := NNReal.exists_mem_Ico_zpow (x := ℓ ^ 4 * ‖x.form b‖₊ / ‖x.form a‖₊) (by positivity) one_lt_ell
  obtain ⟨c, N⟩ : ∃ c : Fin r → Fin (m + 1) → ℚ_[ℓ], ∀ i (z : Hs m), ‖z.form (c i)‖₊ = ℓ ^ (i + 1 : ℕ) * (ℓ ^ e * ‖z.form a‖₊) :=
    ⟨fun i => (ℓ : ℚ_[ℓ])⁻¹ ^ (i + 1 : ℕ) • (ℓ : ℚ_[ℓ])⁻¹ ^ e • a, fun i z => by
      simp only [map_smul, nnnorm_smul, nnnorm_pow, nnnorm_zpow, nnnorm_inv, nnnorm_ell_padic, inv_inv]⟩
  have nc (i) : c i ≠ 0 := fun z => (N i x).not_lt (by rw [z, map_zero, nnnorm_zero]; positivity)
  have X (i) : ℓ ^ 4 * ‖x.form b‖₊ ≤ ‖x.form (c i)‖₊ := by
    grw [N, (div_le_iff₀ pa).1 hi.le, ← le_self_pow₀ one_lt_ell.le (Nat.succ_ne_zero i), zpow_add_one₀ L.ne']; exact le_of_eq (by ring)
  have Y (i) : ℓ ^ 4 * ‖y.form (c i)‖₊ ≤ ‖y.form b‖₊ := by
    grw [N, lo, ← (div_le_iff₀' pa).2 k.le, pow_le_pow_right' one_lt_ell.le (show i + 1 ≤ r from i.2)]; exact le_of_eq (by ring)
  refine ⟨fun i z => z.form b * (z.form (b - c i))⁻¹, fun i => ⟨(isFn_form isFn_id _).mul (isFn_form_inv isFn_id _), ?_,
    fun z z' s => by simp only [nnnorm_mul, nnnorm_inv, spread_eq_one.1 s]⟩, fun z => ?_⟩ <;> simp only [← div_eq_mul_inv, map_sub]
  · have u := form_lt nb (X i); have w := form_lt (nc i) (Y i)
    have u : ‖x.form b / (x.form b - x.form (c i))‖₊ < 1 := by rwa [nnnorm_div, nnnorm_sub_eq u.ne, sup_eq_right.2 u.le, div_lt_one u.pos]
    have w : ‖y.form b / (y.form b - y.form (c i))‖₊ = 1 := by rw [nnnorm_div, nnnorm_sub_eq w.ne', sup_eq_left.2 w.le, div_self w.pos.ne']
    rw [nnnorm_sub_eq (w ▸ u.ne), w, sup_eq_right.2 u.le]
  have key (w) (l : ∀ i, ‖z.form b‖₊ ≤ (if ‖z.form b‖₊ = ‖z.form (c i)‖₊ then beyond w z else 1) * ‖z.form b - z.form (c i)‖₊) :
      ∏ i, (1 ⊔ ‖z.form b / (z.form b - z.form (c i))‖₊) ≤ beyond w z := by
    refine (prod_le_prod fun i _ => sup_le (by split_ifs <;> simp) ((nnnorm_div ..).trans_le (NNReal.div_le_of_le_mul (l i)))).trans ?_
    rw [← prod_filter, prod_const]
    refine (pow_le_pow_right' (one_le_beyond ..) (card_le_one.2 fun i u j v => ?_)).trans (pow_one _).le
    have := (mem_filter.1 u).2.symm.trans (mem_filter.1 v).2
    rw [N, N] at this
    exact Fin.ext (Nat.succ_injective (pow_right_injective₀ L one_lt_ell.ne' (mul_right_cancel₀ (mul_ne_zero (by positivity) (by simpa)) this)))
  exact le_inf (key x fun i => le_sup_left.trans (sup_form_le nb (X i) z))
    (key y fun i => by simpa only [eq_comm, ← nndist_eq_nnnorm, nndist_comm] using le_sup_right.trans (sup_form_le (nc i) (Y i) z))

theorem exists_narrow (m) : ∃ C ≥ (1 : ℝ≥0), ∀ (r : ℕ) (x y : Hs m), ℓ ^ (r + 8) < spread x y → ∃ f : Hs m × Hs m → Cl, IsFn ⊥ f ∧ ‖f (x, y)‖₊ = 1 ∧
    ∀ z z', ‖f (z, z')‖₊ ≤ beyond x z * beyond y z' * (1 ⊓ C * gap z z') ^ r := by
  obtain ⟨C, o, S⟩ := schwarz_gap (m := m)
  refine ⟨C, o, fun r x y h => ?_⟩
  obtain ⟨v, k, l⟩ := exists_ratios h
  refine ⟨fun z => ∏ i, (v i z.1 - v i z.2), .prod fun i _ => ((k i).1.comp isFn_fst).sub ((k i).1.comp isFn_snd), by simp [(k _).2.1], fun z z' => ?_⟩
  grw [← (l z).trans inf_le_left, ← (l z').trans inf_le_right, nnnorm_prod, ← Fin.prod_const r, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod fun i _ => ?_
  have b (w) (s : spread z' w = 1) : ‖v i z - v i w‖₊ ≤ (1 ⊔ ‖v i z‖₊) * (1 ⊔ ‖v i z'‖₊) :=
    Ideals.sub_le (le_mul_of_le_of_one_le le_sup_right le_sup_left) (le_mul_of_one_le_of_le le_sup_left (le_sup_of_le_right ((k i).2.2 _ _ s).ge))
  obtain ⟨𝕜, c⟩ := (Coef.eventually_has z).exists
  rw [mul_min, mul_one]
  exact le_min (b _ (by simp)) (pow_one (C * _) ▸ S 𝕜 (v i z - v i ·) z z' 1 _ ((isFn_const (((k i).1.mono bot_le).apply_mem c)).sub ((k i).1.mono bot_le))
    (by
      intro d l
      obtain rfl : d = 0 := by simpa [Finsupp.degree_eq_zero_iff] using l
      simp [((isFn_const (((k i).1.mono bot_le).apply_mem c)).sub ((k i).1.mono (bot_le (a := 𝕜)))).constantCoeff_taylor]) b)

variable {P : Type} [Leaf P] {𝕜 : Coef} {ω θ : P → ℝ≥0}

theorem exists_envelope (n : Nef 𝕜 ω) (p : ∀ z, 0 < ω z) (o : ∀ z, θ z ≤ 1) : ∃ g ≤ θ, Nef 𝕜 (ω * g) ∧
    ∀ x, ∀ f ∈ Sec 𝕜 .univ (ω * θ), ‖f x‖₊ = ω x → g x = 1 := by
  let e (z) := ⨆ f : Sec 𝕜 .univ (ω * θ), ‖f.1 z‖₊
  have up (z) : e z ≤ ω z * θ z := ciSup_le fun f => f.2.2 z trivial
  have low (f : Sec 𝕜 .univ (ω * θ)) (z) : ‖f.1 z‖₊ ≤ e z := le_ciSup (f := fun f : Sec 𝕜 .univ (ω * θ) => ‖f.1 z‖₊) ⟨_, Set.forall_mem_range.2 fun f => f.2.2 z trivial⟩ f
  have le : e / ω ≤ θ := fun z => NNReal.div_le_of_le_mul' (up z)
  refine ⟨_, le, fun R => ?_, fun x f m h => ((le x).trans (o x)).antisymm ((one_le_div (p x)).2 (h ▸ low ⟨f, m⟩ x))⟩
  obtain ⟨B, b⟩ := (domain_region 𝕜 R).exists_le (n R)
  refine .congr (ρ := e) ((domain_region 𝕜 R).nefOn_of_sup ⟨B, Set.forall_mem_image.2 fun z r => by grw [up, o, mul_one, b z r]⟩ fun x _ C h =>
    ciSup_le fun f => h f ⟨f.2.1, fun z _ => low f z⟩) fun z _ => (mul_div_cancel₀ _ (p z).ne').symm

end SteinbergForms.Lam.Wronskian
