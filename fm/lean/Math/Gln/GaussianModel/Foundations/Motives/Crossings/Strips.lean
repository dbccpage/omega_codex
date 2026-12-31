import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Motives.FullCurveStrips
open Filter MeasureTheory Places Set Rules
open Integers (placesOver)
variable {Z : Flow} {h ξ ι : ℝ} {g : Z.ker}

theorem strip_pos {z} (p : 0 < stripOf h ξ ι g z) : Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g :=
  mem_of_indicator_ne_zero (s := {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}) (f := fun _ => h) p.ne'

variable [Finite Z.ker]

theorem isClopen_phase (g : Z.ker) : IsClopen {z | Z.phase z = g} := by
  simpa [Subtype.ext_iff, preimage] using (isClopen_discrete {g}).preimage (f := fun z : Z => (⟨Z.phase z, Z.pos_phase z⟩ : Z.ker)) (by fun_prop)

theorem isOpen_strip (p : 0 ≤ h) : IsOpenProfile (stripOf h ξ ι g) where
  nonneg := indicator_nonneg fun _ _ => p
  lsc := ((isOpen_Ioo.preimage Z.continuous_pos).inter (isClopen_phase g).2).lowerSemicontinuous_indicator p
  bdd := ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => p)⟩
  compact := .intro (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + ι)) fun _ n => by
    unfold stripOf constIndicatorProfile; exact indicator_apply_eq_zero.2 fun m => (n (Ioo_subset_Icc_self m.1)).elim

theorem sum_mass [Fintype Z.ker] (p : 0 ≤ h) (i : 0 ≤ ι) : ∑ g : Z.ker, mass (stripOf h ξ ι g) = h * ι := by
  classical
  have e z : ∑ g, stripOf h ξ ι g z = constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + ι)) z := by
    rw [Fintype.sum_eq_single (α := Z.ker) ⟨Z.phase z, Z.pos_phase z⟩]
    · simp [stripOf, constIndicatorProfile, indicator]
    · unfold stripOf constIndicatorProfile; exact fun g n => indicator_apply_eq_zero.2 fun m => (n (Subtype.ext m.2.symm)).elim
  unfold mass; rw [← integral_finsetSum _ fun g _ => (isOpen_strip p).profile.integrable]
  simp [e, constIndicatorProfile, integral_indicator (Z.measurable_pos measurableSet_Ioo), Measure.real, Z.volume_preimage_pos, i, mul_comm]

variable {L : Lin} [World L] [Sheaves L] [Places L] {K : (Z → ℝ) → L.Sub Unit} {v : L.Place} {w : ℕ} {p : Nat.Primes}

theorem vanishes {Q : ℝ → ℝ → ℝ → (Z → ℝ) → Prop} (H : ∀ (a h ξ : ℝ) (α : Z → ℝ), IsOpenProfile α → mass α < w → 0 < h →
    α ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + 1 / 2)) → a ∈ Ioc (h * Real.log p) w → Q a h ξ α) (a h ξ ι : ℝ) (g) (h0 : 0 < h) (i : ι ∈ Ioc 0 (1 / 2))
    (m : a ∈ Ioc (h * Real.log p) w) : Q a h ξ (stripOf h ξ ι g) := by
  have := Fintype.ofFinite Z.ker
  have two := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (mod_cast p.2.two_le : (2 : ℝ) ≤ p))
  refine H a h ξ _ (isOpen_strip h0.le) ((Finset.single_le_sum (f := fun g : Z.ker => mass (stripOf h ξ ι g))
    (fun _ _ => mass_nonneg (isOpen_strip h0.le).profile) (Finset.mem_univ g)).trans_lt ?_) h0
    (indicator_le_indicator_of_subset (fun z k => ⟨k.1.1, by linarith [k.1.2, i.2]⟩) fun _ => h0.le) m
  rw [sum_mass h0.le i.1.le]; nlinarith [m.1, m.2, i.2]

theorem apart (rank : ∀ {ψ}, IsOpenProfile ψ → mass ψ < w → rk (K ψ) = 1 - mass ψ / w)
    (sup : ∀ {φ ψ}, IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → K (φ ⊔ ψ) = K φ ⊓ K ψ)
    (H : ∀ (ξ : ℝ) (φ ψ : Z → ℝ), IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → φ ⊓ ψ = 0 →
      (∀ z, 0 < (φ ⊔ ψ) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → val v (K φ) ⊔ val v (K ψ) = ⊤)
    (n : ℕ) (h ξ ι : ℝ) (h0 : 0 < h) (i : ι ∈ Ioc 0 (1 / 2)) (short : n * ι ≤ Real.log p) (wide : h * Real.log p < w) :
    rk (Lin.Sub.inter fun i : Fin n × Z.ker => val v (K (stripOf h (ξ + i.1 * ι) ι i.2))) = 1 - n * (h * ι) / w := by
  have := Fintype.ofFinite Z.ker
  have i0 := i.1
  let α (i : Fin n × Z.ker) := stripOf h (ξ + i.1 * ι) ι i.2
  have o i : IsOpenProfile (α i) := isOpen_strip h0.le
  have total : ∑ i, mass (α i) = n * (h * ι) := by simp [α, Fintype.sum_prod_type, sum_mass h0.le i.1.le]
  have lt (s : Finset _) : ∑ i ∈ s, mass (α i) < w :=
    (Finset.sum_le_univ_sum_of_nonneg fun i => mass_nonneg (o i).profile).trans_lt (by rw [total]; nlinarith)
  have key (s : Finset _) : ∃ φ, IsOpenProfile φ ∧ mass φ = ∑ i ∈ s, mass (α i) ∧ (∀ z, 0 < φ z → ∃ i ∈ s, 0 < α i z) ∧
      val v (K φ) = s.inf fun i => val v (K (α i)) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, .zero, by simp, by simp, eq_of_le_of_rk_le le_top (by simp [rank .zero (mass_zero.trans_lt (lt ∅))])⟩
    | cons a s out ih =>
      obtain ⟨φ, k, m, on, e⟩ := ih
      have z : α a ⊓ φ = 0 := le_antisymm (fun z => not_lt.1 fun l => by
        obtain ⟨b, mem, y⟩ := on z (lt_inf_iff.1 l).2
        obtain ⟨⟨⟩, x⟩ := strip_pos (lt_inf_iff.1 l).1; obtain ⟨⟨⟩, y⟩ := strip_pos y
        have le {a b : ℕ} (l : a * ι < (b + 1) * ι) : a ≤ b := Nat.le_of_lt_add_one (by rify; exact lt_of_mul_lt_mul_right l i0.le)
        exact out (by rwa [show a = b from Prod.ext (Fin.ext ((le (by linarith)).antisymm (le (by linarith)))) (Subtype.ext (x.symm.trans y))]))
        (le_inf (o a).nonneg k.nonneg)
      have m' : mass (α a ⊔ φ) = ∑ i ∈ s.cons a out, mass (α i) := by simpa [z, m] using mass_sup_add_inf (o a).profile k.profile
      have on' z (l : 0 < (α a ⊔ φ) z) : ∃ i ∈ s.cons a out, 0 < α i z := by
        simpa only [Finset.mem_cons, exists_eq_or_imp] using (lt_sup_iff.1 l).imp_right (on z)
      have l := m'.trans_lt (lt _)
      refine ⟨_, (o a).sup k, m', on', ?_⟩
      rw [Finset.inf_cons, ← e]
      refine eq_of_le_of_rk_le (sup (o a) k l ▸ (val v).inf_le ..) ?_
      have r := rk_sup_add_inf (val v (K (α a))) (val v (K φ))
      rw [H ξ _ _ (o a) k l z fun z l => by
        obtain ⟨b, -, y⟩ := on' z l
        obtain ⟨⟨⟩, -⟩ := strip_pos y
        have : (b.1 : ℝ) + 1 ≤ n := mod_cast b.1.2
        constructor <;> nlinarith [b.1.1.cast_nonneg (α := ℝ)]] at r
      simp only [Spec.rk_eq, rk_top, Nat.card_unique, Nat.cast_one, rank (o a) (by simpa using lt {a}), rank k (m.trans_lt (lt s))] at r
      rw [Spec.rk_eq, rank ((o a).sup k) l, m', Finset.sum_cons, ← m, add_div]; linarith
  obtain ⟨φ, k, m, -, e⟩ := key .univ
  rw [← total, ← m, ← rank k (m.trans_lt (lt _)), ← (val v).rk_eq, e, Lin.Sub.inter]; congr!

end GaussianFoundations.Motives.FullCurveStrips
