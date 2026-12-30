import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalKummerFiniteness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.EigenvalueMultisets
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace UltralimitIntegrality

theorem sub_sum {l : ℕ} [Fact l.Prime] {N s : ℕ} (C : Fin s → Matrix (Fin N) (Fin N) (Ql l)) (u v : Fin s → Ql l) :
    (∑ i, u i • C i) - ∑ i, v i • C i = ∑ i, (u i - v i) • C i := by
  rw [← Finset.sum_sub_distrib]; simp only [sub_smul]

theorem ultralimit_integral : T.ULimInt := by
  intro l _ L _ U S N t a j Φ r hBd hX hmul hfin htr hGF
  refine ⟨hmul, hfin, fun K => ?_⟩
  obtain ⟨s, g, C, hgL, hrC⟩ := hGF
  obtain ⟨B, hB0, hCB⟩ := IntegralProjectionEntryBounds.ent_bd C
  obtain ⟨e, he⟩ := IntegralProjectionEntryBounds.e_exists (l := l) hB0
  obtain ⟨x, hx1, hx2⟩ := hX (K + e)
  have hlK : ‖(l : Ql l)‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) LocalLiftingRing.norm_l.le
  have hε : 0 < ‖(l : Ql l)‖ ^ (K + e) := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) _
  refine ⟨fun n y => (∑ i, x n (y * g i n) • C i).map IntegralProjectionEntryBounds.prj, ?_, ?_⟩
  · filter_upwards [hx1] with n hn
    obtain ⟨J, hJ, σ, b, hσ, hQ⟩ := hn
    obtain ⟨M, hMf, hM⟩ := UltralimitApproximation.near σ (fun i => (hσ i).1) b (x n) a hε hQ
    have key : ∀ y ∈ Gal L, ∀ h ∈ Gal L, (h ∈ Gal M ∨ ∀ i, σ i h = 1) →
        FramedDeformation.CrystallineBox.Small K ((((∑ i, x n (y * h * g i n) • C i).map IntegralProjectionEntryBounds.prj) -
          (∑ i, x n (y * g i n) • C i).map IntegralProjectionEntryBounds.prj).map (↑) : Matrix (Fin N) (Fin N) (Ql l)) := by
      intro y hy h hh hor p q
      rw [Matrix.map_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply]
      push_cast
      refine IntegralProjectionEntryBounds.prj_close hlK ?_
      rw [← Matrix.sub_apply, sub_sum]
      exact IntegralProjectionEntryBounds.comb_le C hCB he _ (fun i => hM y hy (g i n) (hgL i n) h hh hor) p q
    exact ⟨⟨M, hMf, fun y hy h hh => key y hy h hh.1 (Or.inl hh.2)⟩,
      fun w P hw hP y hy h hh => key y hy h hh.2 (Or.inr fun i => (hσ i).2.1 w P hw hP h hh)⟩
  · intro a' ha'
    have hev : ∀ᶠ n in (U : Filter ℕ), ∀ i, ‖x n ((a' * g i) n) - t (a' * g i)‖ ≤ ‖(l : Ql l)‖ ^ (K + e) :=
      Filter.eventually_all.2 fun i => hx2 (a' * g i) (fun n => (Gal L).mul_mem (ha' n) (hgL i n))
    filter_upwards [hev] with n hn p q
    obtain ⟨E, -, hE⟩ := hfin
    have hr1 : ‖(r a').val p q‖ ≤ 1 := (LocalLiftingRing.mem_coefficientRing_iff.1 (hE a' ha' p q)).2
    have hd : ‖(∑ i, x n (a' n * g i n) • C i) p q - (r a').val p q‖ ≤ ‖(l : Ql l)‖ ^ K := by
      rw [hrC a' ha', ← Matrix.sub_apply, sub_sum]
      exact IntegralProjectionEntryBounds.comb_le C hCB he _ (fun i => hn i) p q
    have hA1 : ‖(∑ i, x n (a' n * g i n) • C i) p q‖ ≤ 1 := by
      have : (∑ i, x n (a' n * g i n) • C i) p q =
          (r a').val p q + ((∑ i, x n (a' n * g i n) • C i) p q - (r a').val p q) := by ring
      rw [this]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ hr1 (hd.trans hlK)
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, IntegralProjectionEntryBounds.prj_eq hA1]
    exact hd
end UltralimitIntegrality
end Classicality
end
end
section

namespace Classicality
theorem uLimInt_holds : T.ULimInt := UltralimitIntegrality.ultralimit_integral
end Classicality

end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace IntegralIdealPowers
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def EntriesNormLeOne (A : Matrix (Fin N) (Fin N) (Ql l)) : Prop := ∀ s t, ‖A s t‖ ≤ 1

theorem eps_le (K : ℕ) : ‖(l : Ql l)‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) LocalLiftingRing.norm_l.le

theorem eps_nn (K : ℕ) : 0 ≤ ‖(l : Ql l)‖ ^ K := by positivity

theorem eps_mono {K K' : ℕ} (h : K ≤ K') : ‖(l : Ql l)‖ ^ K' ≤ ‖(l : Ql l)‖ ^ K :=
  pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le h

theorem small_mono {K K' : ℕ} (h : K ≤ K') {A : Matrix (Fin N) (Fin N) (Ql l)} (hA : FramedDeformation.CrystallineBox.Small K' A) :
    FramedDeformation.CrystallineBox.Small K A := fun s t => (hA s t).trans (eps_mono h)

theorem small_add {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (hA : FramedDeformation.CrystallineBox.Small K A) (hB : FramedDeformation.CrystallineBox.Small K B) :
    FramedDeformation.CrystallineBox.Small K (A + B) := fun s t => by
  rw [Matrix.add_apply]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ (hA s t) (hB s t)

theorem small_neg {K : ℕ} {A : Matrix (Fin N) (Fin N) (Ql l)} (hA : FramedDeformation.CrystallineBox.Small K A) : FramedDeformation.CrystallineBox.Small K (-A) :=
  fun s t => by rw [Matrix.neg_apply, norm_neg]; exact hA s t

theorem small_symm {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (h : FramedDeformation.CrystallineBox.Small K (A - B)) :
    FramedDeformation.CrystallineBox.Small K (B - A) := by
  rw [← neg_sub]; exact small_neg h

theorem small_trans {K : ℕ} {A B C : Matrix (Fin N) (Fin N) (Ql l)} (h1 : FramedDeformation.CrystallineBox.Small K (A - B))
    (h2 : FramedDeformation.CrystallineBox.Small K (B - C)) : FramedDeformation.CrystallineBox.Small K (A - C) := by
  have : A - C = (A - B) + (B - C) := by abel
  rw [this]; exact small_add h1 h2

theorem int_of_small {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (hB : EntriesNormLeOne B) (h : FramedDeformation.CrystallineBox.Small K (A - B)) :
    EntriesNormLeOne A := fun s t => by
  have : A s t = B s t + (A - B) s t := by rw [Matrix.sub_apply]; ring
  rw [this]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ (hB s t) ((h s t).trans (eps_le K))

theorem int_mul {A B : Matrix (Fin N) (Fin N) (Ql l)} (hA : EntriesNormLeOne A) (hB : EntriesNormLeOne B) : EntriesNormLeOne (A * B) := fun s t => by
  rw [Matrix.mul_apply]
  refine UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ zero_le_one fun k => ?_
  rw [norm_mul]; exact mul_le_one₀ (hA s k) (norm_nonneg _) (hB k t)

theorem small_mul_left {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (hA : EntriesNormLeOne A) (hB : FramedDeformation.CrystallineBox.Small K B) :
    FramedDeformation.CrystallineBox.Small K (A * B) := fun s t => by
  rw [Matrix.mul_apply]
  refine UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ (eps_nn K) fun k => ?_
  rw [norm_mul]
  calc ‖A s k‖ * ‖B k t‖ ≤ 1 * ‖(l : Ql l)‖ ^ K := mul_le_mul (hA s k) (hB k t) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem small_mul_right {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (hA : FramedDeformation.CrystallineBox.Small K A) (hB : EntriesNormLeOne B) :
    FramedDeformation.CrystallineBox.Small K (A * B) := fun s t => by
  rw [Matrix.mul_apply]
  refine UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ (eps_nn K) fun k => ?_
  rw [norm_mul]
  calc ‖A s k‖ * ‖B k t‖ ≤ ‖(l : Ql l)‖ ^ K * 1 := mul_le_mul (hA s k) (hB k t) (norm_nonneg _) (eps_nn K)
    _ = _ := mul_one _

theorem mul_close {K : ℕ} {A A' B B' : Matrix (Fin N) (Fin N) (Ql l)} (hA' : EntriesNormLeOne A') (hB : EntriesNormLeOne B)
    (h1 : FramedDeformation.CrystallineBox.Small K (A - A')) (h2 : FramedDeformation.CrystallineBox.Small K (B - B')) : FramedDeformation.CrystallineBox.Small K (A * B - A' * B') := by
  have : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [this]; exact small_add (small_mul_right h1 hB) (small_mul_left hA' h2)

theorem tr_close {K : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql l)} (h : FramedDeformation.CrystallineBox.Small K (A - B)) :
    ‖A.trace - B.trace‖ ≤ ‖(l : Ql l)‖ ^ K := by
  rw [← Matrix.trace_sub, Matrix.trace]
  exact UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ (eps_nn K) fun s => h s s

theorem small_one_sub {K : ℕ} : FramedDeformation.CrystallineBox.Small K ((1 : Matrix (Fin N) (Fin N) (Ql l)) - 1) := fun s t => by
  rw [sub_self, Matrix.zero_apply, norm_zero]; exact eps_nn K

theorem small_self {K : ℕ} (A : Matrix (Fin N) (Fin N) (Ql l)) : FramedDeformation.CrystallineBox.Small K (A - A) := fun s t => by
  rw [sub_self, Matrix.zero_apply, norm_zero]; exact eps_nn K

theorem int_one : EntriesNormLeOne (1 : Matrix (Fin N) (Fin N) (Ql l)) := fun s t => by
  rw [Matrix.one_apply]; split_ifs <;> simp

def NormBallIdeal (l : ℕ) [Fact l.Prime] (K : ℕ) : Ideal (Ol l) where
  carrier := {x | ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K}
  add_mem' {a b} ha hb := by
    show ‖((a + b : Ol l) : Ql l)‖ ≤ _
    rw [show ((a + b : Ol l) : Ql l) = (a : Ql l) + b from rfl]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ ha hb
  zero_mem' := by
    show ‖((0 : Ol l) : Ql l)‖ ≤ _
    rw [show ((0 : Ol l) : Ql l) = 0 from rfl, norm_zero]; exact eps_nn K
  smul_mem' c x hx := by
    show ‖((c * x : Ol l) : Ql l)‖ ≤ _
    rw [show ((c * x : Ol l) : Ql l) = (c : Ql l) * x from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 c.2)).trans hx

theorem mem_normBallIdeal {K : ℕ} {x : Ol l} : x ∈ NormBallIdeal l K ↔ ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := Iff.rfl

theorem mk_eq_iff {K : ℕ} (A B : Matrix (Fin N) (Fin N) (Ol l)) :
    A.map (Ideal.Quotient.mk (NormBallIdeal l K)) = B.map (Ideal.Quotient.mk (NormBallIdeal l K)) ↔
      FramedDeformation.CrystallineBox.Small K (A.map (↑) - B.map (↑) : Matrix (Fin N) (Fin N) (Ql l)) := by
  constructor
  · intro h s t
    have := congrFun (congrFun h s) t
    simp only [Matrix.map_apply, Ideal.Quotient.eq] at this
    rw [mem_normBallIdeal] at this
    simpa [Matrix.sub_apply] using this
  · intro h; ext s t
    simp only [Matrix.map_apply, Ideal.Quotient.eq, mem_normBallIdeal]
    simpa [Matrix.sub_apply] using h s t
end IntegralIdealPowers
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace SequenceRepInverseIntegrality
open IntegralIdealPowers
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem los {α : Type} (U : Ultrafilter ℕ) (X : Set α) {x0 : α} (hx0 : x0 ∈ X) (Q : ℕ → α → Prop)
    (h : ∀ a : ℕ → α, (∀ n, a n ∈ X) → ∀ᶠ n in (U : Filter ℕ), Q n (a n)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ g ∈ X, Q n g := by
  by_contra hn
  have hb : ∀ᶠ n in (U : Filter ℕ), ∃ g ∈ X, ¬ Q n g := by
    have := Ultrafilter.eventually_not.2 hn
    filter_upwards [this] with n hn'
    by_contra hc; exact hn' fun g hg => by_contra fun hq => hc ⟨g, hg, hq⟩
  let a : ℕ → α := fun n => if hq : ∃ g ∈ X, ¬ Q n g then hq.choose else x0
  have ha : ∀ n, a n ∈ X := fun n => by
    simp only [a]; split_ifs with hq
    · exact hq.choose_spec.1
    · exact hx0
  obtain ⟨n, h1, h2⟩ := ((h a ha).and hb).exists
  simp only [a, dif_pos h2] at h1
  exact h2.choose_spec.2 h1

theorem map_sub' (A B : Matrix (Fin N) (Fin N) (Ol l)) :
    ((A - B).map ((↑) : Ol l → Ql l)) = A.map (↑) - B.map (↑) := by
  ext s t; simp [Matrix.sub_apply]

theorem map_mul' (A B : Matrix (Fin N) (Fin N) (Ol l)) :
    ((A * B).map ((↑) : Ol l → Ql l)) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := (Ol l).subtype)

theorem int_map (A : Matrix (Fin N) (Fin N) (Ol l)) : EntriesNormLeOne (A.map ((↑) : Ol l → Ql l)) := fun s t =>
  AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (A s t).2

theorem gal_seq_one (L : Fld) : ∀ n, (1 : ℕ → G) n ∈ Gal L := fun n => (Gal L).one_mem

theorem r_one {L : Fld} {r : (ℕ → G) → GL (Fin N) (Ql l)}
    (hmul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b) : r 1 = 1 := by
  have e := hmul 1 1 (gal_seq_one L) (gal_seq_one L)
  rw [mul_one] at e
  exact (mul_eq_left.1 e.symm)

theorem r_inv {L : Fld} {r : (ℕ → G) → GL (Fin N) (Ql l)}
    (hmul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b) {a : ℕ → G}
    (ha : ∀ n, a n ∈ Gal L) : (r a)⁻¹ = r a⁻¹ := by
  have e := hmul a a⁻¹ ha (fun n => (Gal L).inv_mem (ha n))
  rw [mul_inv_cancel, r_one hmul] at e
  exact inv_eq_of_mul_eq_one_right e.symm

theorem r_int {L : Fld} {r : (ℕ → G) → GL (Fin N) (Ql l)}
    (hfin : ∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (r a).val i j ∈ LocalLiftingRing.OE E)
    {a : ℕ → G} (ha : ∀ n, a n ∈ Gal L) : EntriesNormLeOne (r a).val := fun s t => by
  obtain ⟨E, -, hE⟩ := hfin
  exact (LocalLiftingRing.mem_coefficientRing_iff.1 (hE a ha s t)).2
end SequenceRepInverseIntegrality
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace FiniteLevelMultiplicativity
open IntegralIdealPowers SequenceRepInverseIntegrality
variable {l : ℕ} [Fact l.Prime] {N : ℕ} {L : Fld} {U : Ultrafilter ℕ} {K : ℕ}
  {r : (ℕ → G) → GL (Fin N) (Ql l)} {ρ : ℕ → G → Matrix (Fin N) (Fin N) (Ol l)}

theorem eventually_small_map_one_sub_one (hmul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b)
    (happ : ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (r a).val)) :
    ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n 1).map ((↑) : Ol l → Ql l) - 1) := by
  filter_upwards [happ 1 (gal_seq_one L)] with n hn
  rw [r_one hmul, Units.val_one] at hn; exact hn

theorem eventually_small_map_mul_sub (hmul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b)
    (hfin : ∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (r a).val i j ∈ LocalLiftingRing.OE E)
    (happ : ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (r a).val)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal L, ∀ h ∈ Gal L, FramedDeformation.CrystallineBox.Small K ((ρ n (g * h)).map ((↑) : Ol l → Ql l) -
      (ρ n g).map (↑) * (ρ n h).map (↑)) := by
  have := los U {p : G × G | p.1 ∈ Gal L ∧ p.2 ∈ Gal L} (x0 := (1, 1)) ⟨(Gal L).one_mem, (Gal L).one_mem⟩
    (fun n p => FramedDeformation.CrystallineBox.Small K ((ρ n (p.1 * p.2)).map ((↑) : Ol l → Ql l) - (ρ n p.1).map (↑) * (ρ n p.2).map (↑)))
    (fun p hp => by
      have ha : ∀ n, (fun n => (p n).1) n ∈ Gal L := fun n => (hp n).1
      have hb : ∀ n, (fun n => (p n).2) n ∈ Gal L := fun n => (hp n).2
      filter_upwards [happ _ fun n => (Gal L).mul_mem (ha n) (hb n), happ _ ha, happ _ hb] with n h1 h2 h3
      have e : (r fun n => (p n).1 * (p n).2).val = (r fun n => (p n).1).val * (r fun n => (p n).2).val := by
        rw [show (fun n => (p n).1 * (p n).2) = (fun n => (p n).1) * (fun n => (p n).2) from rfl,
          hmul _ _ ha hb, Units.val_mul]
      rw [e] at h1
      exact small_trans h1 (mul_close (int_map _) (r_int hfin hb) (small_symm h2) (small_symm h3)))
  filter_upwards [this] with n hn g hg h hh
  exact hn (g, h) ⟨hg, hh⟩

theorem eventually_small_sub_finite_set (E : LocalLiftingRing.Cf l) (hE : ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (r a).val i j ∈ LocalLiftingRing.OE E) (T : Finset (LocalLiftingRing.OE E))
    (hT : ∀ o : LocalLiftingRing.OE E, ∃ t ∈ T, ‖((o - t : LocalLiftingRing.OE E) : Ql l)‖ < ‖(l : Ql l)‖ ^ K)
    (happ : ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (r a).val)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal L, ∃ A : Fin N → Fin N → T, FramedDeformation.CrystallineBox.Small K ((ρ n g).map ((↑) : Ol l → Ql l) -
      Matrix.of fun s t => (((A s t : T) : LocalLiftingRing.OE E) : Ql l)) := by
  refine los U (Gal L : Set G) (Gal L).one_mem _ fun a ha => ?_
  filter_upwards [happ a ha] with n hn
  have hc : ∀ s t, ∃ x ∈ T, ‖((⟨(r a).val s t, hE a ha s t⟩ - x : LocalLiftingRing.OE E) : Ql l)‖ < ‖(l : Ql l)‖ ^ K :=
    fun s t => hT _
  choose x hxT hx using hc
  refine ⟨fun s t => ⟨x s t, hxT s t⟩, small_trans hn fun s t => ?_⟩
  have := (hx s t).le
  simpa [Matrix.sub_apply] using this
end FiniteLevelMultiplicativity
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace ReductionLocalGalois
open IntegralIdealPowers SequenceRepInverseIntegrality FiniteLevelMultiplicativity
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def reduceModPrimePow (K : ℕ) (A : Matrix (Fin N) (Fin N) (Ol l)) : Matrix (Fin N) (Fin N) (Ol l ⧸ NormBallIdeal l K) :=
  A.map (Ideal.Quotient.mk (NormBallIdeal l K))

theorem map_one_coe : ((1 : Matrix (Fin N) (Fin N) (Ol l)).map ((↑) : Ol l → Ql l)) = 1 := by
  ext s t; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

theorem red_one (K : ℕ) : reduceModPrimePow K (1 : Matrix (Fin N) (Fin N) (Ol l)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem red_mul (K : ℕ) (A B : Matrix (Fin N) (Fin N) (Ol l)) : reduceModPrimePow K (A * B) = reduceModPrimePow K A * reduceModPrimePow K B :=
  Matrix.map_mul

theorem red_eq_one {K : ℕ} {A : Matrix (Fin N) (Fin N) (Ol l)} :
    reduceModPrimePow K A = 1 ↔ FramedDeformation.CrystallineBox.Small K (A.map ((↑) : Ol l → Ql l) - 1) := by
  rw [← red_one K, reduceModPrimePow, reduceModPrimePow, mk_eq_iff, map_one_coe]

theorem loc_gal {L : Fld} {P : Ideal Zb} {g : G} (h : g ∈ loc L P) : g ∈ Gal L := h.2

def phi (D : Subgroup G) (K : ℕ) (f : G → Matrix (Fin N) (Fin N) (Ol l)) (h1 : reduceModPrimePow K (f 1) = 1)
    (h2 : ∀ g ∈ D, ∀ h ∈ D, reduceModPrimePow K (f (g * h)) = reduceModPrimePow K (f g) * reduceModPrimePow K (f h)) :
    D →* Matrix (Fin N) (Fin N) (Ol l ⧸ NormBallIdeal l K) where
  toFun g := reduceModPrimePow K (f g)
  map_one' := h1
  map_mul' g h := h2 g g.2 h h.2
end ReductionLocalGalois
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace FiniteLevelTriviality
open IntegralIdealPowers SequenceRepInverseIntegrality FiniteLevelMultiplicativity ReductionLocalGalois
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem reduceModPrimePow_eq_one_on_inf_gal (hLF : T.LocFin) (L : Fld) [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal) (K : ℕ) (E : LocalLiftingRing.Cf l)
    (T0 : Finset (LocalLiftingRing.OE E)) : ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ f : G → Matrix (Fin N) (Fin N) (Ol l),
      reduceModPrimePow K (f 1) = 1 → (∀ g ∈ loc L P, ∀ h ∈ loc L P, reduceModPrimePow K (f (g * h)) = reduceModPrimePow K (f g) * reduceModPrimePow K (f h)) →
      (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ loc L P, g ∈ Gal M → reduceModPrimePow K (f g) = 1) →
      (∀ g ∈ loc L P, ∃ A : Fin N → Fin N → T0, FramedDeformation.CrystallineBox.Small K ((f g).map ((↑) : Ol l → Ql l) -
        Matrix.of fun s t => (((A s t : T0) : LocalLiftingRing.OE E) : Ql l))) →
      ∀ g ∈ loc L P ⊓ Gal N', reduceModPrimePow K (f g) = 1 := by
  obtain ⟨N', hN'f, hN'⟩ := hLF L P ((T0.card ^ N) ^ N) hP
  refine ⟨N', hN'f, fun f h1 h2 ⟨M, hMf, hM⟩ h3 g hg => ?_⟩
  set D := loc L P
  let ψ := (phi D K f h1 h2).toHomUnits
  let F : (Fin N → Fin N → T0) → Matrix (Fin N) (Fin N) (Ol l ⧸ NormBallIdeal l K) := fun A =>
    reduceModPrimePow K (Matrix.of fun s t => (⟨(((A s t : T0) : LocalLiftingRing.OE E) : Ql l), AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (LocalLiftingRing.nle _)⟩ : Ol l))
  have hA : ∀ x : ψ.range, ∃ A, ((x : (Matrix (Fin N) (Fin N) (Ol l ⧸ NormBallIdeal l K))ˣ) : Matrix _ _ _) = F A := by
    rintro ⟨x, g, rfl⟩
    obtain ⟨A, hA⟩ := h3 g g.2
    refine ⟨A, ?_⟩
    show reduceModPrimePow K (f g) = F A
    simp only [F, reduceModPrimePow]; rw [mk_eq_iff]
    convert hA using 2
    ext s t; rfl
  let Af := fun x => (hA x).choose
  have hAf : ∀ x, _ = F (Af x) := fun x => (hA x).choose_spec
  have hinj : Function.Injective Af := fun x y hxy => by
    apply Subtype.ext; apply Units.ext; rw [hAf, hAf, hxy]
  have hfin0 : Finite (Fin N → Fin N → T0) := Finite.of_fintype _
  have : Finite ψ.range := Finite.of_injective _ hinj
  have hcard : Nat.card ψ.range ≤ (T0.card ^ N) ^ N := by
    have h0 := Nat.card_le_card_of_injective _ hinj
    have h1 : Nat.card (Fin N → Fin N → T0) = (T0.card ^ N) ^ N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact h1 ▸ h0
  let fh : G → ψ.range := fun x => if hx : x ∈ D then ⟨ψ ⟨x, hx⟩, ⟨_, rfl⟩⟩ else 1
  have hfh : ∀ x (hx : x ∈ D), fh x = ⟨ψ ⟨x, hx⟩, ⟨_, rfl⟩⟩ := fun x hx => dif_pos hx
  have hhom : IsHom D fh := fun a ha b hb => by
    simp only [fh, dif_pos ha, dif_pos hb, dif_pos (D.mul_mem ha hb)]
    apply Subtype.ext
    show ψ ⟨a * b, _⟩ = ψ ⟨a, ha⟩ * ψ ⟨b, hb⟩
    rw [← map_mul]; rfl
  have hsm : LocalLiftingRing.Sm D fh := ⟨M, hMf, fun x hx hxM => by
    simp only [fh, dif_pos hx]
    apply Subtype.ext; apply Units.ext
    exact hM x hx hxM⟩
  have key := hN' ψ.range fh hcard hhom hsm g hg
  have e : (fh g).1.val = (1 : ψ.range).1.val := by rw [key]
  rw [hfh g hg.1] at e
  exact e
end FiniteLevelTriviality
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace UniformLevelTriviality
open IntegralIdealPowers SequenceRepInverseIntegrality FiniteLevelMultiplicativity ReductionLocalGalois FiniteLevelTriviality
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem unif (hLF : T.LocFin) {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (AdelicSymplecticBasics.Pl L)}
    {r : (ℕ → G) → GL (Fin N) (Ql l)} (hS : IsInternalSequenceRep L U S r) {P : Ideal Zb} (hP : P.IsMaximal) (K : ℕ) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ u : ℕ → G, (∀ n, u n ∈ loc L P ⊓ Gal N') →
      FramedDeformation.CrystallineBox.Small K ((r u).val - 1) := by
  obtain ⟨E, fd, hE⟩ := hS.fin
  obtain ⟨T0, hT0⟩ := LocalLiftingRing.net fd (show (0 : ℝ) < ‖(l : Ql l)‖ ^ K from pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) _)
  obtain ⟨N', hN'f, hN'⟩ := reduceModPrimePow_eq_one_on_inf_gal (N := N) hLF L P hP K E T0
  refine ⟨N', hN'f, fun u hu => ?_⟩
  obtain ⟨ρ, hρ1, hρ2⟩ := hS.int K
  have hall := (hρ1.and ((eventually_small_map_one_sub_one hS.mul hρ2).and ((eventually_small_map_mul_sub hS.mul hS.fin hρ2).and (eventually_small_sub_finite_set E hE T0 hT0 hρ2)))).and
    (hρ2 u fun n => loc_gal (hu n).1)
  obtain ⟨n, ⟨⟨⟨M, hMf, hM⟩, -⟩, h1, h2, h3⟩, h4⟩ := hall.exists
  have e1 : reduceModPrimePow K (ρ n 1) = 1 := red_eq_one.2 h1
  have e2 : ∀ g ∈ loc L P, ∀ h ∈ loc L P, reduceModPrimePow K (ρ n (g * h)) = reduceModPrimePow K (ρ n g) * reduceModPrimePow K (ρ n h) :=
    fun g hg h hh => by
      rw [← red_mul, reduceModPrimePow, reduceModPrimePow, mk_eq_iff, SequenceRepInverseIntegrality.map_mul']; exact h2 g (loc_gal hg) h (loc_gal hh)
  have e3 : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ loc L P, g ∈ Gal M → reduceModPrimePow K (ρ n g) = 1 :=
    ⟨M, hMf, fun g hg hgM => red_eq_one.2 (by
      have := hM 1 (Gal L).one_mem g ⟨loc_gal hg, hgM⟩
      rw [one_mul, SequenceRepInverseIntegrality.map_sub'] at this; exact small_trans this h1)⟩
  have := red_eq_one.1 (hN' (ρ n) e1 e2 e3 (fun g hg => h3 g (loc_gal hg)) (u n) (hu n))
  exact small_trans (small_symm h4) this
end UniformLevelTriviality
end Classicality
end
end
