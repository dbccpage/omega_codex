import Gln.Reciprocity.FontaineMazur.Boxes.Ground.TameFibreTheorem
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Model
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Defs

noncomputable section

open Finset Real NumberField FontaineMazurTheory.Primes FontaineMazurTheory.Registers FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (window mem_window)
open FontaineMazurTheory.Traces.Galois (restrict restrict_surjective)
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Boxes

theorem le_index_mul_expect {K : Type} [Group K] [Fintype K] (S : Subgroup K) {f : K → ℝ} (nonneg : ∀ κ, 0 ≤ f κ)
    {κ : K} (h : ∀ k ∈ S, f (κ * k) = f κ) : f κ ≤ S.index * 𝔼 k, f k := by
  classical
  have le : Nat.card S * f κ ≤ ∑ k, f k := by
    grw [← Equiv.sum_comp (Equiv.mulLeft κ) f, ← sum_le_sum_of_subset_of_nonneg (filter_subset (· ∈ S) _) fun _ _ _ => nonneg _]
    simp +contextual [h, Fintype.card_subtype, sum_congr]
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, le_div_iff₀ (by positivity), ← Nat.card_eq_fintype_card,
    ← S.index_mul_card]
  grw [← le]
  exact le_of_eq (by push_cast; ring)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {U H : Subgroup Gal(Ω/ℚ)}
  {Λ : DepthSpace} {G : Ground Λ} {V : Places Λ} {A : Type} [Finite A] [Nonempty A]

variable (Ω G V) in
def _root_.FontaineMazurTheory.Ground.HasGaloisFibres (C : ℕ × ℕ) : Prop :=
  ∀ U : Subgroup Gal(Ω/ℚ), U.Normal → IsOpen (U : Set Gal(Ω/ℚ)) → ∀ γ : ℝ, 2 ≤ γ →
    (∀ p ∈ ramified (fieldOf U), (p : ℝ) ≤ γ) → logRootDiscr (fieldOf U) ≤ γ →
    HasFibres (V.galoisIn Ω (fieldOf U)) G.toBundle C.1 γ ∧ HasVariation (V.galoisIn Ω (fieldOf U)) G.toBundle C.2 γ

theorem IsLevel.apply_liftFrob (h : IsLevel bad H) {α : Type} {f : Gal(Ω/ℚ) → α}
    (invariant : ∀ k ∈ H, ∀ g, f (k * g) = f g) (g : Gal(Ω/ℚ)) :
    f (liftFrob Ω 0 (restrict Ω (fieldOf H) g)) = f g := by
  simpa using invariant (liftFrob Ω 0 (restrict Ω (fieldOf H) g) * g⁻¹) (h.ker.le (by simp)) g

variable [Registers G] {z : ℝ → Gal(Ω/ℚ) → Point G A} {b X c L : ℝ}

omit [IsGalois ℚ Ω] in
theorem IsMarking.isTameMarking (h : IsMarking G.points U c L z) {K : Type} (lift : K → Gal(Ω/ℚ)) :
    IsTameMarking L fun u κ => z u (lift κ) :=
  ⟨h.two_le.trans h.le, fun _ _ => h.tame _ _,
    h.continuous.imp fun _ k => ⟨k.1, fun u u' a b c d _ => k.2 u u' a b c d _⟩⟩

theorem IsLevel.filt_centre (h : IsLevel bad U) [H.Normal] (le : U ≤ H) (invariant : ∀ k ∈ H, ∀ u g, z u (k * g) = z u g)
    (hb : 0 < b) (hX : 0 < X) (large : ∀ p ∈ bad, (p : ℝ) < X) (γ : Gal(Ω/ℚ)) :
    Point.filt ((frobModel U G V).centre z b X γ) = eta (V.galoisIn Ω (fieldOf H)) b
      (windowMarking fun u κ => (z u (liftFrob Ω 0 κ)).filt) (log X) (restrict Ω (fieldOf H) γ) := by
  rw [eta_windowMarking _ hb hX]
  refine h.filt_barycentre (le.trans (h.mono le).ker.ge) hb.le hX.le large
    (z' := fun p g => (z (log p - log X) (liftFrob Ω 0 ((restrict Ω (fieldOf H) γ)⁻¹ * g))).filt) fun p _ v => ?_
  rw [← map_inv, ← map_mul, (h.mono le).apply_liftFrob fun k hk => invariant k hk _]

variable (Ω bad) in
theorem eventually_congruent (C : ℕ × ℕ) : ∀ᶠ e : ℕ in .atTop, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : Places Λ}
    {U : Subgroup Gal(Ω/ℚ)}, G.HasGaloisFibres Ω V C → IsLevel bad U →
    ∀ {A : Type} [Finite A] [Nonempty A] {z : ℝ → Gal(Ω/ℚ) → Point G A} {c L : ℝ}, IsMarking G.points U c L z →
    ∀ {b X δ : ℝ}, 0 < b → L ^ e ≤ X → 0 < δ → δ * c ^ e ≤ b * X → ∀ {q : ℕ}, q.Prime → q ∉ bad →
    ∀ (j : ℕ) (γ : (frobModel U G V).Place q → Gal(Ω/ℚ)),
    𝔼 v, ((frobModel U G V).atDepth v δ).dis ((frobModel U G V).centre z b X (γ v))
      ((frobModel U G V).centre z b (q ^ j * X) ((frobModel U G V).frob v ^ j * γ v)) ≤ L⁻¹ := by
  obtain ⟨a, conductor⟩ := exists_conductor_le Ω bad
  obtain ⟨e₀, mean⟩ := exists_expect_defect_le C.1 (a + 4)
  filter_upwards [Filter.eventually_ge_atTop (e₀ + a + 1)] with e he Λ G _ V U fibres h A _ _ z c L marking b X δ hb
    large hδ depth q hq good j γ
  have two := marking.two_le.trans marking.le
  have pos : 0 < L := by linarith
  have pow {i j : ℕ} (h : i ≤ j) : L ^ i ≤ L ^ j := pow_le_pow_right₀ (by linarith) h
  obtain rfl | hj := j.eq_zero_or_pos
  · simpa only [pow_zero, one_mul, Traces.Points.Pairing.dis_self_eq_zero, expect_const_zero, inv_nonneg] using pos.le
  obtain ⟨H, _, le, index, invariant⟩ := marking.invariant
  obtain ⟨H₁, le₁, index₁, symmetric⟩ := marking.symmetric
  have hH := h.mono le
  obtain ⟨c₁, c₂, c₃⟩ := conductor hH marking.two_le index
  have hX : 0 < X := large.trans_lt' (by positivity)
  have grows : X ≤ q ^ j * X := le_mul_of_one_le_left hX.le (one_le_pow₀ (mod_cast hq.pos))
  have filt {Y} (ge : X ≤ Y) := h.filt_centre (V := V) le invariant hb (hX.trans_le ge) fun p hp => (c₂ p hp).trans_le <| by
    grw [← ge, ← large, marking.le, natCast_le_pow two a, ← pow_succ]; exact pow (by omega)
  have bound := mean (fibres H ‹_› hH.isOpen _ c₁ (fun p hp => (c₂ p (hH.ramified_subset hH.ker.ge hp)).le) c₃).1
    (by omega) (marking.isTameMarking (liftFrob Ω 0)) marking.two_le marking.le marking.log_le hb
    ((pow (by omega)).trans large) hδ.le (le_trans (by gcongr; exacts [by linarith [marking.two_le], by omega]) depth)
    hq (hH.notMem_ramified good) hj
  let d (v : (frobModel U G V).Place q) (γ) := ((frobModel U G V).atDepth v δ).dis ((frobModel U G V).centre z b X γ)
    ((frobModel U G V).centre z b (q ^ j * X) ((frobModel U G V).frob v ^ j * γ))
  have lift (v γ) : d v (liftFrob Ω 0 (restrict Ω (fieldOf H) γ)) = d v γ :=
    by
      unfold d
      refine congrArg₂ (Traces.Points.Pairing.dis _) (Point.ext ?_) (Point.ext ?_)
      · rw [filt le_rfl, filt le_rfl, restrict_liftFrob]
      · rw [filt grows, filt grows, map_mul, map_mul, restrict_liftFrob]
  have move (v γ k) (hk : k ∈ H₁) : d v (γ * k) = d v γ := by
    obtain ⟨σ, hσ⟩ := symmetric _ (inv_mem hk)
    have eq {Y} (hY : 0 < Y) (γ) := ((frobModel U G V).isBarycentre_centre z hb hY (γ * k)).unique
      ((((frobModel U G V).isBarycentre_centre z hb hY γ).relabel σ).congr fun p _ v => by
        rw [mul_inv_rev, mul_assoc, hσ])
    unfold d
    rw [← mul_assoc, eq hX, eq (hX.trans_le grows), Traces.Points.Pairing.dis_relabel_relabel]
  have sheet (v γ) : d v γ ^ 2 ≤ L * 𝔼 κ : Gal(fieldOf H/ℚ), d v (liftFrob Ω 0 κ) ^ 2 := by
    have := h.finiteIndex
    have small := Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le₁).1)
      (H₁.index_map_dvd (restrict_surjective Ω (fieldOf H)))
    grw [← index₁, ← small, ← lift]
    refine le_index_mul_expect _ (f := fun κ => d v (liftFrob Ω 0 κ) ^ 2) (fun _ => sq_nonneg _) ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [← map_mul, lift, lift, move v γ k hk]
  have total : 𝔼 κ : Gal(fieldOf H/ℚ), 𝔼 v, d v (liftFrob Ω 0 κ) ^ 2 ≤ 2 / L ^ (a + 4) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hδ (log_prime_pos hq))
    grw [mul_div_left_comm, ← bound, mul_expect, mul_expect]
    exact expect_le_expect fun κ _ => (h.mul_expect_localDistance_sq_eq_sum_defect (le.trans hH.ker.ge) hq good hδ
      (fun v => by rw [filt le_rfl, restrict_liftFrob])
      (fun v => by rw [filt grows, map_mul, map_pow, restrict_liftFrob 0])).le
  have square : 𝔼 v, d v (γ v) ^ 2 ≤ L⁻¹ ^ 2 := by
    grw [expect_le_expect fun v _ => sheet v (γ v), ← mul_expect, expect_comm, total, ← pow (show 4 ≤ a + 4 by omega), two]
    exact le_of_eq (by field_simp)
  have cauchy := expect_mul_sq_le_sq_mul_sq univ (fun v => d v (γ v)) fun _ => 1
  rw [expect_const (univ_nonempty_iff.2 ((levelPlaces U V).nonemptyPlace q))] at cauchy
  simp only [mul_one, one_pow] at cauchy
  exact le_of_sq_le_sq (cauchy.trans square) (by positivity)

open Classical in
theorem IsLevel.expect_coset (h : IsLevel bad U) [H.Normal] (le : U ≤ H) {p : ℕ} (hp : p.Prime) (good : p ∉ bad)
    (g : Gal(Ω/ℚ)) : (𝔼 v : (frobModel U G V).Place p, if g⁻¹ * (frobModel U G V).frob v ∈ H then 1 else 0) =
      law (fieldOf H) p (restrict Ω (fieldOf H) g) := by
  have := h.expect_frob G V (le.trans (h.mono le).ker.ge) hp good fun κ => if restrict Ω (fieldOf H) g = κ then 1 else 0
  simpa only [(h.mono le).restrict_eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true] using this

open Classical in
theorem IsLevel.le_share (h : IsLevel bad U) [H.Normal] (le : U ≤ H) {p : ℕ} {φ : Gal(Ω/ℚ)}
    (frob : Character.IsGoodFrobenius bad p φ) : (H.index : ℝ)⁻¹ ≤
      𝔼 v : (frobModel U G V).Place p, if φ⁻¹ * (frobModel U G V).frob v ∈ H then 1 else 0 := by
  have good := (h.mono le).notMem_ramified frob.good
  have mem := (mem_frobenii frob.prime good).2 (frob.isFrobenius.law_pos (fieldOf H) frob.prime)
  rw [h.expect_coset le frob.prime frob.good, (V.galoisIn Ω _).law_frobenii frob.prime good ⟨_, mem⟩,
    (h.mono le).index_eq, Fintype.card_coe]
  exact inv_anti₀ (mod_cast card_pos.2 ⟨_, mem⟩) (mod_cast card_le_univ _)

theorem eventually_abs_sum_window_sub_le {a : ℕ → ℝ} {δ : ℝ} (h : HasDensity a δ (1 / 20)) :
    ∀ᶠ C : ℕ in .atTop, ∀ {L w X : ℝ}, 2 ≤ L → L ^ C ≤ X → 0 ≤ w →
      |∑ p ∈ window w X, log p / p * a p - δ * w| ≤ L⁻¹ := by
  obtain ⟨A, -, upper⟩ := h.sum_le
  obtain ⟨B, -, lower⟩ := h.le_sum
  obtain ⟨n, hn⟩ := exists_nat_ge (max A B)
  filter_upwards [Filter.eventually_ge_atTop ((n + 1) * 20)] with C hC L w X two large hw
  have pos : 0 < L := by linarith
  have hX : 0 < X := large.trans_lt' (by positivity)
  have le : X ≤ exp w * X := le_mul_of_one_le_left hX.le (one_le_exp hw)
  have small {D} (hD : D ≤ max A B) : D * X ^ (-(1 / 20) : ℝ) ≤ L⁻¹ := by
    have root : L ^ (n + 1) ≤ X ^ (1 / 20 : ℝ) := by
      rw [one_div, le_rpow_inv_iff_of_pos (by positivity) hX.le (by simp), rpow_ofNat, ← pow_mul]
      exact (pow_le_pow_right₀ (by linarith) hC).trans large
    grw [hD, hn, natCast_le_pow two n, rpow_neg hX.le, ← root]
    exact le_of_eq (by field_simp; ring)
  have u := upper _ _ _ hX le Traces.Window.subset_between
  have l := lower (window w X) _ _ hX le fun p hp a b => mem_window.2 ⟨hp, a.le, b⟩
  rw [mul_div_cancel_right₀ _ hX.ne', log_exp] at u l
  exact abs_le.2 ⟨by linarith [small (le_max_right A B)], by linarith [small (le_max_left A B)]⟩

variable (bad H) in
open Classical in
theorem exists_equidistributed : ∃ C : ℕ, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : Places Λ}
    {U : Subgroup Gal(Ω/ℚ)}, IsLevel bad U → H.Normal → U ≤ H → ∀ (g : Gal(Ω/ℚ)) {L w X : ℝ}, 2 ≤ L → L ^ C ≤ X → 0 ≤ w →
    |(frobModel U G V).integral (window w X) (fun _ v => if g⁻¹ * (frobModel U G V).frob v ∈ H then 1 else 0) -
      w / H.index| ≤ L⁻¹ := by
  obtain ⟨C, bound, lt⟩ := ((Filter.eventually_all.2 fun g => eventually_abs_sum_window_sub_le
    (hasDensity_law (fieldOf H) g)).and (bad.eventually_all.2 fun p _ => Filter.eventually_gt_atTop p)).exists
  refine ⟨C, fun {Λ G} _ V U h _ le g L w X two large hw => le_of_eq_of_le ?_ (bound (restrict Ω _ g) two large hw)⟩
  rw [(h.mono le).index_eq, div_eq_inv_mul w]
  refine congrArg (|· - _|) (sum_congr rfl fun p mem => congrArg _ ?_)
  obtain ⟨hp, ge, -⟩ := mem_window.1 mem
  exact h.expect_coset le hp (fun m => (lt p m).not_ge (mod_cast ((natCast_le_pow two C).trans large).trans ge)) g

end FontaineMazurTheory.Boxes
