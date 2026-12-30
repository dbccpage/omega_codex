import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.PetridisInequality

namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {U V : Set Site} {C T Γ : K.Mod Unit} {Y J J₁ R₀ R₁ R : K.Mod ι} {ρ E E' : ℝ}

theorem exists_general {α : Type} [Finite α] {X J : α → K.Mod ι} (p : ∀ a, IsPencil V T (X a) (J a)) [Nonempty α] (c : U.Countable) (b : T ≲ ball 0)
    (r : 0 ≤ ρ) (e : 0 < E) : ∃ (Γ : _) (Q : Set Site), Γ ≤ T ∧ rk (span Γ) ≤ ρ ∧ Lies (V ∪ Q) Γ ∧ Disjoint U Q ∧
      ∀ a, Lies Qᶜ (X a) ∧ hallLen V T ρ (X a) (J a) ≤ len (Γ • X a) (J a) + E := by
  have p₀ := p (Classical.arbitrary α)
  obtain ⟨Γ, Q, g, d, h⟩ := exists_hall_family (fun a => (p a).within) p₀.countable c (min_le_right ρ _) e p₀.on_sites (fun a => (p a).off) b
    (le_min r (rk_nonneg _))
  refine ⟨Γ, Q, g.le, g.rk_eq.trans_le (min_le_left ..), g.on_sites, d, fun a => ⟨(h a).1, le_trans ?_ (h a).2.2⟩⟩
  rcases min_choice ρ (rk (span T)) with e | e <;> rw [e]
  exact ((p a).hallLen_le_len ρ).trans ((p a).len_le_hallLen (Q := ∅) le_rfl (by simpa using p₀.on_sites) (by simp) (by simp))

theorem len_le_rk_mul (w : Y ≲ J) (g : Γ ≲ ball 0) (r : rk (span Γ) ≤ ρ) (a : Apart Γ Y := by sites) (b : Apart Γ J := by sites) :
    len (Γ • Y) (Γ • J) ≤ ρ * len Y J := by
  rw [len_smul_right Γ Y J, fibreRank_eq₂ Γ]; exact mul_le_mul_of_nonneg_right r (len_nonneg ..)

variable (U V C T Y R₀ R₁ R) in
structure Crossed : Prop where
  fst : IsPencil U C Y R₀
  snd : IsPencil V T Y R₁
  disjoint : Disjoint U V
  bounded : T ≲ ball 0
  bounded' : C ≲ ball 0
  off₀ : Lies Vᶜ R₀
  off₁ : Lies Uᶜ R₁
  le₀ : T • R₀ ≤ R
  le₁ : C • R₁ ≤ R

namespace Crossed
variable (h : Crossed U V C T Y R₀ R₁ R)
include h

theorem base : IsPencil V T (C • Y) R := by
  obtain ⟨⟨_, w, _, _⟩, ⟨c, _, _, _⟩, _, _, _, _, _, l, _⟩ := h
  exact ⟨c, (Within.smul (.refl T) w).trans (.of_le l), by sites, by sites⟩

theorem pencil : IsPencil U C (T • Y) R := by
  have w := h.base.within
  obtain ⟨⟨c, _, _, _⟩, ⟨_, _, _, _⟩, _⟩ := h
  exact ⟨c, by rwa [smul_comm], by sites, by sites⟩

theorem mul_hallLen_le (i : Γ ≤ T) (r : rk (span Γ) ≤ ρ) (o : Lies Uᶜ Γ) (a : Apart Γ Y) (a' : Apart Γ R₀) (inj : ρ * len (C • Y) R₀ ≤ len (Γ • C • Y) R + E)
    {x} (p : 0 ≤ x) : ρ * hallLen U C x Y R₀ ≤ hallLen U C x (T • Y) R + E := by
  have ⟨⟨c, w, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩ := h
  have top := h.pencil.within
  have le : Γ • Y ≤ T • Y := smul_le_left i
  have le' : Γ • R₀ ≤ R := (smul_le_left i).trans h.le₀
  have pen := h.fst.smul Γ
  have kernel := pen.hallLen_le_add_kernel x (h.pencil.of_le le).within
  have split := len_eq_of_le_right (C • Γ • Y) le' pen.within
  have mono : hallLen U C x (Γ • Y) R ≤ hallLen U C x (T • Y) R := h.pencil.le_hallLen fun J j v o =>
    ((h.pencil.of_le le).hallLen_le x (inf_le_left (b := J))).trans <| add_le_add (by rw [len_inf]; exact mul_le_mul_of_nonneg_left (len_mono_left le _ v) p)
      (len_mono_left (smul_le_right inf_le_right) _ (h.pencil.of_le j).within)
  rw [h.fst.hallLen_smul x Γ] at kernel
  rw [smul_comm C, len_smul_right Γ (C • Y) R₀ w, fibreRank_eq₂ Γ] at split; rw [smul_comm C] at kernel
  linarith [mul_le_mul_of_nonneg_left (h.fst.hallLen_le_len x) (sub_nonneg.2 r)]

theorem lower (r : 0 ≤ ρ) (inj : ρ * len (C • Y) R₀ < hallLen V T ρ (C • Y) R + E) {x} (p : 0 ≤ x) : ρ * hallLen U C x Y R₀ ≤ hallLen U C x (T • Y) R + E := by
  have ⟨⟨c, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩ := h
  obtain ⟨S, s, _⟩ := exists_lies R₀; obtain ⟨S', s', _⟩ := exists_lies Y
  obtain ⟨Γ, Q, i, k, _, _, hall⟩ := exists_general (fun _ : Unit => h.base) (c.union (s.union s')) h.bounded r (sub_pos.2 inj)
  exact h.mul_hallLen_le i k (by sites) (by sites) (by sites) (by linarith [(hall ()).2]) p

theorem exists_le {q d t Δ : ℝ} (r : 0 ≤ ρ) (onto : len (T • Y) R₁ < hallLen V T ρ Y R₁ + E) (inj : ρ * len (C • Y) R₀ < hallLen V T ρ (C • Y) R + E')
    (m : IsHallMin U C q Y R₀ J) (m₁ : IsHallMin U C (q + 2 * d) Y R₀ J₁) (d0 : 0 ≤ d) (t0 : 0 ≤ t) (t1 : t ≤ 1) (hΔ : E' + (q + 2 * d) * E ≤ Δ) :
    ∃ Z ≤ J, J ≲ Z ∧ Lies Uᶜ Z ∧ Lies Vᶜ Z ∧ d * (t * ρ * len J Z) ≤ Δ ∧
      d * (len (T • C • Z) R - ρ * len (C • J) R₀ - t * ρ * len (C • Y) R₀) ≤ (q + d) * (2 * d * ρ * (len Y J - len Y J₁) + Δ) := by
  have ⟨⟨c, w₀, oC, _⟩, ⟨c', w₁, oT, oY⟩, _, _, _, _, _, _, _⟩ := h
  have q0 := m.nonneg; have := m.le; have := m.within; have := m.off
  have : Lies Vᶜ J := m.lies oY (Lies.inr h.off₀)
  obtain ⟨J', m'⟩ := h.pencil.exists_isHallMin (q + d)
  have := m'.le; have := m'.within; have := m'.off
  have leJ := h.snd.smul_le m.le
  have pen : IsPencil V T J J' := ⟨c', by within, oT, ‹_›⟩
  have E0 : 0 < E := by linarith [h.snd.hallLen_le_len ρ]
  obtain ⟨e, e0, he⟩ := exists_between (lt_min E0 (lt_min (sub_pos.2 onto) (sub_pos.2 inj)))
  simp only [lt_min_iff] at he
  obtain ⟨S, s, _⟩ := exists_lies R₀
  obtain ⟨Γ, Q, i, k, _, _, hall⟩ := exists_general (V := V) (T := T) (X := ![Y, C • Y, J]) (J := ![R₁, R, J'])
    (fun a => by fin_cases a; exacts [h.snd, h.base, pen]) (c.union s) h.bounded r e0
  obtain ⟨o : Lies Qᶜ Y, h₁ : hallLen V T ρ Y R₁ ≤ len (Γ • Y) R₁ + e⟩ := hall 0
  obtain ⟨-, h₂ : hallLen V T ρ (C • Y) R ≤ len (Γ • C • Y) R + e⟩ := hall 1
  obtain ⟨o' : Lies Qᶜ J, h₃ : hallLen V T ρ J J' ≤ len (Γ • J) J' + e⟩ := hall 2
  clear hall
  have lower {x} := h.mul_hallLen_le (E := E') (x := x) i k (by sites) (by sites) (by sites) (by linarith [he.2.2])
  have le₁ : Γ • Y ≤ T • Y := smul_le_left i
  have le₂ : Γ • J ≤ Γ • Y := smul_le_right m.le
  obtain ⟨G, g, g', oG, gJ, up, up'⟩ : ∃ G ≤ T • Y, T • Y ≲ G ∧ Lies Uᶜ G ∧ Γ • J ≤ G ∧ len (T • Y) G ≤ ρ * len Y J + E ∧ len (C • G) R ≤ ρ * len (C • J) R₀ := by
    refine ⟨T • Y ⊓ (Γ • J ⊔ R₁), inf_le_left, by within, by sites, le_inf (le₂.trans le₁) le_sup_left, ?_, ?_⟩
    · have w : Γ • Y ≲ Γ • J := Within.smul (.refl Γ) m.within
      rw [len_inf]
      linarith [len_triangle (T • Y) (Γ • Y ⊔ R₁) (Γ • J ⊔ R₁), len_sup_right _ _ R₁ w, len_le_rk_mul m.within (by within) k, len_eq_of_le_left le₁ R₁, he.2.1]
    have w : Γ • C • J ≲ Γ • R₀ := Within.smul (.refl Γ) m.isPencil.within
    have l : Γ • R₀ ≤ R := (smul_le_left i).trans h.le₀
    have : C • (T • Y ⊓ (Γ • J ⊔ R₁)) ≤ Γ • C • J ⊔ R := (smul_le_right inf_le_right).trans (by rw [smul_sup_eq, smul_comm]; exact sup_le_sup_left h.le₁ _)
    exact (len_mono_left this R).trans ((len_sup ..).trans_le ((len_mono_right _ l w).trans (len_le_rk_mul m.isPencil.within (by within) k)))
  have cost := congrArg (ρ * ·) m.eq
  have near : d * len G J' ≤ E' + q * E := by
    have a := m'.eq.trans_le (h.pencil.hallLen_le (q + d) (sup_le g m'.le))
    have b := (lower q0).trans (add_le_add (h.pencil.hallLen_le q (inf_le_left (b := J').trans g)) le_rfl)
    have c := len_submodular_left (C • G) (C • J') R ((h.pencil.of_le g).within.sup m'.isPencil.within)
    have e := len_add le_sup_right (sup_le g m'.le) m'.within
    rw [len_sup] at e; rw [smul_sup_eq, ← e] at a; rw [smul_inf_eq, len_inf_eq (T • Y) G J', inf_of_le_right g] at b
    linarith [mul_le_mul_of_nonneg_left up q0]
  obtain ⟨Z, z⟩ := pen.exists_isHallMin (t * ρ)
  have := z.off; have := z.le
  have oZ : Lies Uᶜ Z := z.lies m.off (Lies.inr m'.off)
  refine ⟨Z, z.le, z.within, oZ, z.off, ?_, ?_⟩
  · have : hallLen V T (t * ρ) J J' ≤ hallLen V T ρ J J' := pen.le_hallLen fun X i w o => (pen.hallLen_le (t * ρ) i w o).trans
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left r t1) (len_nonneg ..)) le_rfl)
    have : t * ρ * len J Z ≤ len G J' + E := by linarith [z.eq, len_nonneg (T • Z) J', len_mono_left gJ J', he.1]
    linarith [mul_le_mul_of_nonneg_left this d0, mul_nonneg d0 E0.le]
  have wZ := (h.fst.of_le (z.le.trans m.le)).within
  have leZ := h.fst.smul_le (z.le.trans m.le)
  have petridis := z.petridis (Z := C) (inf_le_left (b := R₀)) (by within) (by sites) (by sites) (by sites) (by sites) h.bounded'
  have l : T • (C • Z ⊓ R₀) ≤ R := (smul_le_right inf_le_right).trans h.le₀
  have w : T • C • Z ≲ T • (C • Z ⊓ R₀) := Within.smul (.refl T) (by within)
  have w' := m'.isPencil.within
  have sum := len_triangle (T • C • Z) (T • (C • Z ⊓ R₀) ⊔ C • J') R
  rw [len_inf] at petridis; nth_rw 2 [sup_comm] at sum; rw [len_sup_of_le l] at sum
  have a : len (T • C • Z) R - t * ρ * len (C • Y) R₀ ≤ len (C • J') R := by linarith [mul_le_mul_of_nonneg_left (len_mono_left leZ R₀ w₀) (mul_nonneg t0 r)]
  have b := (m'.eq.trans_le (h.pencil.hallLen_le (q + d) g)).trans (add_le_add (mul_le_mul_of_nonneg_left up (add_nonneg q0 d0)) up')
  have c := (lower m₁.nonneg).trans (add_le_add (h.pencil.hallLen_le (q + 2 * d) m'.le) le_rfl)
  rw [← m₁.eq] at c
  have : d * (ρ * len Y J + E - len (T • Y) J') ≤ 2 * d * ρ * (len Y J - len Y J₁) + Δ := by
    linarith [mul_le_mul_of_nonneg_left (h.fst.hallLen_le q m₁.le m₁.within m₁.off) r]
  linarith [mul_le_mul_of_nonneg_left this (add_nonneg q0 d0), mul_le_mul_of_nonneg_left (add_le_add a b) d0]

end Crossed

theorem exists_stable {p B ε : ℝ} (p0 : 0 < p) (B0 : 0 < B) (ε0 : 0 < ε) : ∃ e > 0, ∀ ⦃U V C T⦄ ⦃Y R₀ R₁ R : K.Mod ι⦄ ⦃ρ u μ : ℝ⦄, Crossed U V C T Y R₀ R₁ R →
    0 < ρ → 0 < u → 0 < μ → len (C • Y) R₀ ≤ B * (u * μ) → len (T • Y) R₁ < hallLen V T ρ Y R₁ + e * (ρ * u) →
    ρ * len (C • Y) R₀ < hallLen V T ρ (C • Y) R + e * (ρ * u * μ) →
    ∃ Z ≤ Y, Y ≲ Z ∧ Lies Uᶜ Z ∧ Lies Vᶜ Z ∧ ρ * (p * μ * len Y Z) + len (T • C • Z) R ≤ hallLen U C (p * μ) (T • Y) R + ε * (ρ * u * μ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((9 * B + 5) / ε))
  obtain ⟨n1, hn⟩ := max_lt_iff.1 hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨t, t0, tn⟩ : ∃ t > (0 : ℝ), n * t = 1 := ⟨_, inv_pos.2 n0, mul_inv_cancel₀ n0.ne'⟩
  have t1 : t ≤ 1 := by nlinarith
  have hε : (9 * B + 5) * t ≤ ε := le_of_mul_le_mul_left (by linear_combination (div_lt_iff₀ ε0).1 hn + (9 * B + 5) * tn) n0
  obtain ⟨e, e0, he⟩ := exists_pos_mul_lt (pow_pos t0 4) (1 + 3 * p)
  refine ⟨e, e0, fun U V C T Y R₀ R₁ R ρ u μ h r u0 μ0 bound onto inj => ?_⟩
  have P : 0 < ρ * u * μ := by positivity
  have Q := mul_pos p0 μ0
  choose J m using fun j : ℕ => h.fst.exists_isHallMin (p * μ * (1 + 2 * j * t ^ 2))
  have m₀ : IsHallMin U C (p * μ) Y R₀ (J 0) := by simpa using m 0
  have first : p * μ * len Y (J 0) ≤ B * (u * μ) := by linarith [m₀.eq.trans_le (h.fst.hallLen_le_len _ Q.le), len_nonneg (C • J 0) R₀]
  obtain ⟨j, jn, gap⟩ : ∃ j ∈ Finset.range n, p * μ * (len Y (J j) - len Y (J (j + 1))) ≤ t * B * (u * μ) :=
    Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (mod_cast n0.ne')) <| by
      rw [← Finset.mul_sum, Finset.sum_range_sub' fun j => len Y (J j), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linear_combination first - B * (u * μ) * tn + mul_nonneg Q.le (len_nonneg Y (J n))
  have jt : (j + 1) * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.1 jn) t0.le).trans tn.le
  replace jt : (j + 1) * t ^ 2 ≤ t := by linear_combination t * jt
  obtain ⟨Z, i, w, o, o', a, b⟩ := h.exists_le (d := p * μ * t ^ 2) (J₁ := J (j + 1)) (Δ := t ^ 4 * (ρ * u * μ)) r.le onto inj (m j)
    (by convert m (j + 1) using 1; push_cast; ring) (by positivity) t0.le t1 (by linear_combination ρ * u * μ * he + 2 * p * e * (ρ * u * μ) * (jt.trans t1))
  refine ⟨Z, i.trans (m j).le, (m j).within.trans w, o, o', ?_⟩
  replace a : ρ * (p * μ * len (J j) Z) ≤ t * (ρ * u * μ) := le_of_mul_le_mul_left (by linear_combination a) (pow_pos t0 3)
  replace b : len (T • C • Z) R - ρ * len (C • J j) R₀ - t * ρ * len (C • Y) R₀ ≤ (6 * B + 3) * t * (ρ * u * μ) :=
    le_of_mul_le_mul_left (b.trans <| calc
      _ ≤ (p * μ * (1 + 2 * j * t ^ 2) + p * μ * t ^ 2) * ((2 * B + 1) * t ^ 3 * (ρ * u * μ)) :=
        mul_le_mul_of_nonneg_left (by linear_combination 2 * t ^ 2 * ρ * gap + t ^ 3 * (ρ * u * μ) * t1) (by positivity)
      _ ≤ 3 * (p * μ) * _ := mul_le_mul_of_nonneg_right (by linear_combination 2 * (p * μ) * (jt.trans t1) + p * μ * sq_nonneg t) (by positivity)
      _ = _ := by ring) (by positivity)
  have c := (m j).eq.trans_le (h.fst.hallLen_le _ m₀.le m₀.within m₀.off (m j).nonneg)
  have d := mul_le_mul (by linarith [sq_nonneg t] : j * t ^ 2 ≤ t) first (mul_nonneg Q.le (len_nonneg ..)) t0.le
  have et : e ≤ t := by linarith [pow_le_of_le_one t0.le t1 four_ne_zero, mul_pos p0 e0]
  linear_combination a + b + ρ * c + 2 * ρ * d + ρ * m₀.eq + h.lower r.le inj Q.le + t * ρ * bound + ρ * u * μ * hε + ρ * u * μ * et +
    ρ * (p * μ) * len_triangle Y (J j) Z (m j).within w + 2 * ρ * (p * μ) * j * t ^ 2 * len_nonneg Y (J j)

end RankTwoForms.Heights.Complete
