import Gln.GaussianModel.SteinbergForms.Local.Residue.GaussNorm
import Gln.GaussianModel.SteinbergForms.Local.Residue.PolynomialJets

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial SteinbergRankThree.Half
open Filter hiding map
open SteinbergRankThree.Datum (ℓ)
open Finset (univ)
open Fintype (card)

variable {ι φ ν : Type} {D c n M : ℕ} {e : ι → ℝ} {s t θ : ℝ}

def wt [Fintype ι] (e : ι → ℝ) (J : ι →₀ ℕ) : ℝ := ∑ j, e j * J j

variable [SteinbergRankThree.Datum] {Φ : ι ⊕ φ → MvPolynomial ι ValuationIntegers}

variable (e n s) in
def tube {R : Type} [CommRing R] [Algebra R ℂ_[ℓ]] (Φ : ι ⊕ φ → MvPolynomial ι R) : Set (ι → ℂ_[ℓ]) := {x | (∀ j, ‖x j‖ ≤ 1) ∧ ∀ j, ‖aeval x (Φ j) / n‖ ≤ pw (Sum.elim e 0 j * s)}

theorem tube_mono (p : ∀ j, 0 < e j) (l : s ≤ t) : tube n e t Φ ⊆ tube n e s Φ := fun _ h =>
  ⟨h.1, fun j => (h.2 j).trans (negPower_le_negPower_iff.2 (mul_le_mul_of_nonneg_left l (by cases j <;> simp [(p _).le])))⟩

variable [Fintype ι] [Fintype φ] [Fintype ν]

theorem Dual.splits (d : Dual ν ℓ D (eqs n Φ) c) (p : ∀ j, 0 < e j) (n₀ : n ≠ 0) {S : Finset (ι →₀ ℕ)} {N} (o : ∀ J ∉ S, N ≤ wt e J) (l : θ ≤ M) {f}
    (H : ∀ r ∈ univ ×ˢ S, ‖ι₀ (d.jet M r f)‖ ≤ pw θ) : ∃ h : MvPolynomial ι ℂ_[ℓ],
      (∀ x ∈ tube n e 0 Φ, ‖aeval x f - eval x h‖ ≤ pw (θ - c)) ∧ ∀ s ≥ 0, ∀ x ∈ tube n e s Φ, ‖eval x h‖ ≤ pw (N * s - c) := by
  obtain ⟨h, a, b⟩ := d.expand M S f
  let v (x : ι → ℂ_[ℓ]) : Tot ValuationIntegers ι φ →ₐ[ValuationIntegers] ℂ_[ℓ] := value x fun j => aeval x (Φ j) / n
  have le {x} (m : x ∈ tube n e 0 Φ) (g) : ‖v x g‖ ≤ 1 := by
    have k (j) : ‖v x (gen j)‖ ≤ 1 := by rw [value_gen]; simpa only [mul_zero, negPower_zero_eq_one] using m.2 j
    refine hom_le (v x).toRingHom (hom_le ((v x).toRingHom.comp C) (by simp [v, ValuationIntegers.norm_le]) fun j => k (.inl j)) ?_ g
    rintro (j | j)
    exacts [by simpa [v, value] using m.1 j, k (.inr j)]
  obtain ⟨g, E⟩ : ∃ g : MvPolynomial ι ℂ_[ℓ], ∀ x, eval x g = v x h := by
    refine ⟨value X (fun j => map ι₀ (Φ j) * C (n : ℂ_[ℓ])⁻¹) h, fun x => ?_⟩
    refine RingHom.congr_fun (f := (eval x).comp (AlgHom.toRingHom (value _ _))) (g := (v x).toRingHom) ?_ h
    ext j
    · simp [v]
    · simp [v, div_eq_mul_inv, aeval_def]
    · cases j <;> simp [v, value, div_eq_mul_inv, aeval_def]
  have z : (ℓ : ℂ_[ℓ]) ^ c ≠ 0 := norm_pos_iff.1 (norm_p_pow (K := ℂ_[ℓ]) c ▸ zero_lt_negPower _)
  refine ⟨g * C ((ℓ : ℂ_[ℓ]) ^ c)⁻¹, fun x m => ?_, fun s q x m => ?_⟩ <;> rw [map_mul, eval_C, E, ← div_eq_mul_inv, negPower_sub_eq_div]
  · rw [sub_div' z, norm_div, norm_p_pow]
    refine div_le_div_of_nonneg_right ?_ (zero_lt_negPower _).le
    have k := le_of_span (v x).toRingHom (le m) b (zero_lt_negPower θ).le <| by
      rintro _ (rfl | ⟨j, rfl⟩)
      · rwa [map_pow, map_natCast, norm_p_pow, negPower_le_negPower_iff]
      · simp [eqs, v, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀ : (n : ℂ_[ℓ]) ≠ 0), (zero_lt_negPower θ).le]
    have q : ‖v x (∑ r ∈ univ ×ˢ S, d.jet M r f • (C (monomial r.2 1) * d.β r.1))‖ ≤ pw θ := by
      rw [map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zero_lt_negPower θ).le fun r o => ?_
      grw [map_smul, Algebra.smul_def, norm_mul, le m, mul_one, H r o]
    convert add_le k q using 2
    change _ = v x _ + _
    rw [map_sub, map_sub, map_smul, Algebra.smul_def, map_pow, map_natCast, show v x (lift f) = _ from value_lift ..]; ring
  · rw [norm_div, norm_p_pow]
    refine div_le_div_of_nonneg_right (le_of_span (v x).toRingHom (le (tube_mono p q m)) a (zero_lt_negPower _).le <| Set.forall_mem_image.2 fun J k => ?_) (zero_lt_negPower _).le
    change ‖value _ _ _‖ ≤ _
    refine le_trans ?_ (negPower_le_negPower_iff.2 (mul_le_mul_of_nonneg_right (o J k) q))
    rw [value_C, aeval_monomial, Finsupp.prod_pow, map_one, one_mul, norm_prod, wt, Finset.sum_mul, negPower_sum]
    gcongr with j
    grw [norm_pow, m.2 (.inl j), negPower_pow_eq_negPower_mul, mul_right_comm, Sum.elim_inl]

theorem Dual.dvd_jet (d : Dual ν ℓ D (eqs n Φ) c) (ζ : ι → ValuationIntegers) {δ t : ValuationIntegers} (l : t ∣ ℓ ^ M) {f}
    (h : ∀ (x : ι → ValuationIntegers) (z : ι ⊕ φ → ValuationIntegers), (∀ j, ζ j ∣ z (.inl j)) → (∀ j, δ ∣ n * z j - eval x (Φ j)) → t ∣ eval x f) (r) :
    t ∣ δ ^ (card (ι ⊕ φ) * (D + 1) ^ card (ι ⊕ φ) + 1) * ((∏ j, ζ j ^ r.2 j) * d.jet M r f) := by
  rw [jet_apply, ← coeff_rescale, ← coeff_C_mul]
  refine ValuationIntegers.gauss _ (fun z => ?_) _
  rw [map_mul, eval_C, eval_aeval, ← d.coord_map _ fun _ => rfl]
  refine Dual.dvd_coord ValuationIntegers.gauss ValuationIntegers.splits _ l (fun x H => ?_) _
  have E (z : ι → ValuationIntegers) (f) : eval x (map (eval z) (lift f)) = eval (fun j => x (.inl j)) f := by induction f using MvPolynomial.induction_on <;> simp [*, -eval_map]
  rw [E]
  refine h _ (Sum.elim (ζ * z) fun j => x (.inr j)) (by simp) fun j => ?_
  have := H j
  cases j <;> simpa [eqs, gen, E, -eval_map] using this

variable (φ ν D c) in
theorem exists_eventually_le (p : ∀ j, 0 < e j) (n₀ : n ≠ 0) (q : 0 ≤ s) : ∃ B : ℝ, ∀ {Φ : ι ⊕ φ → _} (d : Dual ν ℓ D (eqs n Φ) c) g θ,
    (∀ x ∈ tube n e s Φ, ‖eval x g‖ ≤ pw θ) → ∀ r, ∀ᶠ M in atTop, ‖(d.base ι₀).jet M r g‖ ≤ pw (θ - B - wt e r.2 * (s + 1 / 4)) := by
  have (j : ι) : ∃ ζ, pw (e j * (s + 1 / 4)) ≤ ‖ι₀ ζ‖ ∧ ‖ι₀ ζ‖ ≤ pw (e j * s) := by
    obtain ⟨c, a, b⟩ := exists_norm_between (t := pw (e j * s)) (zero_lt_negPower (e j * (s + 1 / 4))) (by rw [← not_le, negPower_le_negPower_iff]; linarith [p j])
    rw [← PadicComplex.norm_extends] at a b
    obtain ⟨ζ, E⟩ := ValuationIntegers.exists_eq (b.le.trans (negPower_le_one (mul_nonneg (p j).le q)))
    exact ⟨ζ, E ▸ a.le, E ▸ b.le⟩
  choose ζ a b using this
  have z : ι₀ (n * ∏ j, ζ j) ≠ 0 := by simp [n₀, Finset.prod_eq_zero_iff, fun j => norm_pos_iff.1 ((zero_lt_negPower _).trans_le (a j))]
  obtain ⟨B, hB⟩ := exists_negPower_eq_of_pos (norm_pos_iff.2 (pow_ne_zero (card (ι ⊕ φ) * (D + 1) ^ card (ι ⊕ φ) + 1) z))
  refine ⟨B + 1, fun {Φ} d g θ H r => ?_⟩
  obtain ⟨m, ⟨f, E⟩, l⟩ := ((ValuationIntegers.eventually_lift g).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (-θ))).exists
  filter_upwards [eventually_ge_atTop ⌊m + θ⌋₊] with M le
  have k := d.dvd_jet ζ (δ := n * ∏ j, ζ j) (f := f) (pow_dvd_pow _ le) (fun x z u v => by
    have ev (f : MvPolynomial ι ValuationIntegers) : aeval (fun j => ι₀ (x j)) f = ι₀ (eval x f) := aeval_algebraMap_apply _ x f
    rw [ValuationIntegers.dvd_iff, map_pow, map_natCast, norm_p_pow, MvPolynomial.map_eval, E, smul_eval, norm_mul, norm_p_pow]
    refine (mul_le_mul_of_nonneg_left (H _ ⟨fun _ => ValuationIntegers.norm_le _, fun j => ?_⟩) (zero_lt_negPower _).le).trans
      (negPower_add_eq_mul m θ ▸ negPower_le_negPower_iff.2 (Nat.floor_le (by linarith)))
    obtain ⟨w, v⟩ := v j
    rw [ev, show eval x (Φ j) = n * (z j - (∏ j, ζ j) * w) by linear_combination -v, map_mul, map_natCast, mul_div_cancel_left₀ _ (mod_cast n₀)]
    obtain j | j := j
    · exact (ValuationIntegers.dvd_iff.1 ((u j).sub ((Finset.dvd_prod_of_mem ζ (Finset.mem_univ j)).mul_right w))).trans (b j)
    · exact (ValuationIntegers.norm_le _).trans (by simp)) r
  rw [ValuationIntegers.dvd_iff, map_mul, map_mul, ← d.jet_base, E, map_smul, norm_mul, norm_mul, norm_smul, map_pow, ← hB, map_pow, map_natCast, norm_p_pow, norm_p_pow] at k
  have w : pw (wt e r.2 * (s + 1 / 4)) ≤ ‖ι₀ (∏ j, ζ j ^ r.2 j)‖ := by
    rw [map_prod, norm_prod, wt, Finset.sum_mul, negPower_sum]
    gcongr with j
    · exact fun _ _ => (zero_lt_negPower _).le
    rw [mul_right_comm, ← negPower_pow_eq_negPower_mul, map_pow, norm_pow]; exact pow_le_pow_left₀ (zero_lt_negPower _).le (a j) _
  have p₁ := zero_lt_negPower B
  have p₂ := zero_lt_negPower m
  grw [← w, ← mul_assoc, ← mul_assoc, ← negPower_add_eq_mul, ← negPower_add_eq_mul, ← le_div_iff₀' (zero_lt_negPower _), ← negPower_sub_eq_div] at k
  exact k.trans (negPower_le_negPower_iff.2 (by linarith [Nat.lt_floor_add_one (m + θ)]))

variable (φ ν D c) in
theorem exists_jet_le (p : ∀ j, 0 < e j) (n₀ : n ≠ 0) (hs : 0 ≤ s) (ht : 0 ≤ t) : ∃ B : ℝ, ∀ {Φ : ι ⊕ φ → _} (d : Dual ν ℓ D (eqs n Φ) c) f g (θ N : ℝ),
    (∀ x ∈ tube n e s Φ, ‖aeval x f - eval x g‖ ≤ pw (θ + B + N * (s + 1 / 4))) → (∀ x ∈ tube n e t Φ, ‖eval x g‖ ≤ pw (θ + B + N * (t + 1 / 4))) →
      ∀ (M : ℕ) r, θ ≤ M → wt e r.2 ≤ N → ‖ι₀ (d.jet M r f)‖ ≤ pw θ := by
  obtain ⟨A, a⟩ := exists_eventually_le φ ν D c p n₀ hs
  obtain ⟨B, b⟩ := exists_eventually_le φ ν D c p n₀ ht
  refine ⟨max A B, fun d f g θ N u v M r l w => ?_⟩
  obtain ⟨M', le, a, b⟩ := ((eventually_ge_atTop M).and ((a d (map ι₀ f - g) _ (fun x m => by rw [map_sub, eval_map]; exact u x m) r).and (b d g _ v r))).exists
  have k := ValuationIntegers.dvd_iff.1 (d.dvd_jet_sub le r f)
  rw [map_pow, map_natCast, norm_p_pow] at k
  convert sub_le (add_le (a.trans (negPower_le_negPower_iff.2 ?_)) (b.trans (negPower_le_negPower_iff.2 ?_))) (k.trans (negPower_le_negPower_iff.2 l)) using 2
  · rw [map_sub, map_sub, d.jet_base]; ring
  · nlinarith [le_max_left A B]
  · nlinarith [le_max_right A B]

end SteinbergForms.Local.Residue
