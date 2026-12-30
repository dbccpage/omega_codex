import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.AuxiliaryLattice
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Defs

namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {T : Set Site} {S Z : K.Mod Unit} {X Y J : K.Mod ι} {r : ℝ}

namespace IsPencil
variable (p : IsPencil T S X J)
include p

protected theorem smul (Z : K.Mod Unit) (z : Lies Tᶜ Z := by sites) (x : Apart Z X := by sites) (j : Apart Z J := by sites) : IsPencil T S (Z • X) (Z • J) :=
  have ⟨c, w, s, _⟩ := p; ⟨c, smul_comm Z S X ▸ Within.rfl.smul w, s, by sites⟩

theorem hallLen_smul (r : ℝ) (Z : K.Mod Unit) (z : Lies Tᶜ Z := by sites) (x : Apart Z X := by sites) (j : Apart Z J := by sites)
    (b : Z ≲ ball 0 := by within) (l : 0 ≤ r := by positivity) : hallLen T S r (Z • X) (Z • J) = rk (span Z) * hallLen T S r X J := by
  have q := p.smul Z
  have ⟨c, w, s, o⟩ := p
  obtain ⟨V, cV, t, x, j, z⟩ : ∃ V : Set Site, V.Countable ∧ T ⊆ V ∧ Lies V X ∧ Lies V J ∧ Lies Vᶜ Z := by
    obtain ⟨⟨A, a, x⟩, B, b, j⟩ := And.intro x j
    obtain ⟨A', _, a', _⟩ := Lies.exists_countable x; obtain ⟨B', _, b', _⟩ := Lies.exists_countable j
    exact ⟨T ∪ (A' ∪ B'), c.union (a'.union b'), by sites, by sites, by sites, by sites⟩
  apply le_antisymm
  · obtain ⟨Y, h⟩ := p.exists_isHallMin r
    have := h.off; have := h.lies x (Lies.inr j)
    refine (q.hallLen_le r (smul_le_right h.le) (Within.rfl.smul h.within)).trans_eq ?_
    rw [smul_comm S, len_smul_right _ _ _ h.within, len_smul_right _ _ _ h.isPencil.within, fibreRank_eq₂ _, ← h.eq]; ring
  obtain rfl | n := eq_or_ne Z ⊥
  · simpa [rk_bot] using q.hallLen_nonneg r
  refine q.le_hallLen fun Y i v y => ?_
  obtain ⟨A, a, _⟩ := exists_lies Y; obtain ⟨B, b', _⟩ := exists_lies Z
  obtain ⟨e⟩ := nonempty_spectator n cV (cV.union (a.union b'))
  rw [← e.len_down (by sites) (by sites) (smul_le_span_pow ..) v, ← e.len_down (by sites) (by sites)
    ((q.smul_le i).trans (smul_comm Z S X ▸ smul_le_span_pow ..)) (q.of_le i).within, e.cancel x, e.cancel j, e.down_smul (by sites) (by sites)]
  linear_combination mul_le_mul_of_nonneg_left (p.hallLen_le r (e.cancel x ▸ e.mono i) (e.cancel x ▸ e.within v) (e.off t y)) (rk_nonneg (span Z))

end IsPencil

theorem HasRatio.smul (h : HasRatio T S r X J) (p : IsPencil T S X J) (Z : K.Mod Unit) (z : Lies Tᶜ Z := by sites) (x : Apart Z X := by sites)
    (j : Apart Z J := by sites) (b : Z ≲ ball 0 := by within) (l : 0 ≤ r := by positivity) : HasRatio T S r (Z • X) (Z • J) := by
  have s := p.on_sites
  rw [(p.smul Z).hasRatio_iff, p.hallLen_smul r Z, smul_comm, len_smul_right _ _ _ p.within, fibreRank_eq₂ _]
  exact mul_le_mul_of_nonneg_left (p.hasRatio_iff.1 h) (rk_nonneg _)

theorem HasRatio.quot (h : HasRatio T S r X J) {J'} (i : J ≤ J') (w : S • X ≲ J := by within) : HasRatio T S r X J' := fun Y l v y =>
  (len_mono_right _ (sup_le_sup_left i _) (w.trans_le le_sup_right)).trans (h Y l v y)

theorem HasRatio.mono (h : HasRatio T S r X J) {r'} (l : r ≤ r') : HasRatio T S r' X J := fun Y i v y =>
  (h Y i v y).trans (mul_le_mul_of_nonneg_right l (len_nonneg ..))

theorem IsHallMin.petridis (h : IsHallMin T S r X J Y) {V : K.Mod ι} (i : V ≤ Z • Y) (v : Z • Y ≲ V := by within) (o : Lies Tᶜ V := by sites)
    (z : Lies Tᶜ Z := by sites) (x : Apart Z X := by sites) (j : Apart Z J := by sites) (b : Z ≲ ball 0 := by within) :
    len (S • Z • Y) (S • V ⊔ Z • J) ≤ r * len (Z • Y) V :=
  have ⟨A, _, _⟩ := x; have ⟨B, _, _⟩ := j
  h.hasRatio.smul h.isPencil Z z ⟨A ∩ B, by sites, h.lies (by sites) (by sites)⟩ j b h.nonneg V i v o

end RankTwoForms.ValuedField
