import Gln.GaussianModel.Foundations.Lines.Product.Powers
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.MainResults

namespace GaussianFoundations.Lines.Product
open ENNReal Special
variable {N L F : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'} {k l : Fin 8}
  {a : F → A.Point} {b : F → A'.Point} {c c' : F → ℝ} {Y : L} {d w ε τ : ℝ}

theorem sections_divide (h : k ≠ l) (hε : 0 ≤ ε) (z : A'.Point) (ne : Y ≠ ⊥) (le : Y ≤ sections k l a b d w 1 c) (div : Y ≤ z.step l ε)
    (same : ∀ α, b α = z → c' α ≤ max (c α - ε) 0) (other : ∀ α, b α ≠ z → c' α = c α) : sections k l a b d (w - ε) 1 c' ≠ ⊥ := by
  obtain ⟨g, s⟩ := z.exists_shift hε l {(r, k)}
  obtain ⟨hd, hw, ord⟩ := le_sections_one.1 le
  have orders (α e) (p : g.Carries ((b α).step l) fun t => z.step l ε ⊓ (b α).step l (t + e)) :
      g.symm.image Y ≤ total ((a α).step k) ((b α).step l) (c α - e) := by
    rw [total_comm]
    refine g.symm.image_le (p.total ((a α).step k) (by legs) _) ((le_inf div (ord α)).trans ?_)
    rw [total_comm, Corr.inf_total_eq {(r', l)} ((b α).flag l).anti ((a α).flag k).anti _]
    exact iSup_le fun t => le_iSup_of_le (t - e) (by simp only [sub_add_cancel, sub_sub_sub_cancel_right, le_rfl])
  refine ne_bot_of_le_ne_bot ((g.symm.image_eq_bot_iff s.top div).not.2 ne) (le_sections_one.2 ⟨?_, ?_, fun α => ?_⟩)
  · exact (g.symm.image_le (g.inf_passive s.top ((A.tripod k).deg d)) (le_inf div hd)).trans inf_le_right
  · exact g.symm.image_le (s.deg _) (le_inf div (by simpa))
  have f := ((a α).flag k).total ((b α).flag l)
  obtain e | e := eq_or_ne (b α) z
  · obtain m | m := le_max_iff.1 (same α e)
    · exact (orders α ε (e ▸ s.self)).trans (f.anti m)
    · simp [f.top m]
  · simpa [other α e] using orders α 0 fun t => by simpa using s.other e t

theorem nonpos_of_quadratic {x y z : ℝ} (h : ∀ n : ℕ, x * n ^ 2 ≤ y * n + z) : x ≤ 0 := by
  by_contra! p
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((y + |z|) / x))
  rw [max_lt_iff, div_lt_iff₀ p] at hn
  nlinarith [h n, le_abs_self z, abs_nonneg z, hn.1, hn.2]

variable [Fintype F]

theorem sum_orders (ha : a.Injective) (h : k ≠ l) (ne : sections k l a b d w 1 c ≠ ⊥) : ∑ α, c α ≤ d + Fintype.card F * w := by
  obtain ⟨hd, hw, ord⟩ := le_sections_one.1 (le_refl (sections k l a b d w 1 c))
  simpa using Line.sum_orders_le k .univ a (fun α => c α - w) ha.injOn ne hd fun α _ =>
    le_x_of_total ((b α).graded l) ((a α).graded k) (by legs) hw ((ord α).trans (congrFun (total_comm _ _) _).le) (by simp)

theorem exists_zero [A'.Closed] [Nonempty F] (ha : a.Injective) (h : k ≠ l) (hε : 0 < ε) (hc : ∀ α, 0 ≤ c α)
    (big : 15 * Fintype.card F * ε ≤ defect d w 1 c) (z : A.Point)
    (inf : ¬sections k l a b d w 1 c ≤ z.step k ε ⊔ (A'.tripod l).deg (w - ε)) :
    ∃ y : A'.Point, sections k l a b d w 1 c ≤ z.step k ε ⊔ y.step l ε := by
  by_contra fin
  have ne : sections k l a b d w 1 c ≠ ⊥ := fun e => inf (e.trans_le bot_le)
  obtain ⟨hd, hw, ord⟩ := le_sections_one.1 (le_refl (sections k l a b d w 1 c))
  obtain ⟨w₀, p₀, powers⟩ := exists_powers h z hε lies_sections hd hw (not_exists.1 fin) inf
  have pw := pos_of_le_deg _ hw ne
  have sum := sum_orders ha h ne
  have hi : ∑ α, max (c α - 6 * ε) 0 ≤ ∑ α, c α := Finset.sum_le_sum fun α _ => max_le (by linarith) (hc α)
  have lo : ∑ α, c α - Fintype.card F * (6 * ε) ≤ ∑ α, max (c α - 6 * ε) 0 :=
    le_of_eq_of_le (by simp) (Finset.sum_le_sum fun α _ => le_max_left ..)
  have pq : (0 : ℝ) < Fintype.card F := by positivity
  rw [defect_eq] at big
  generalize hq : (Fintype.card F : ℝ) = q at *
  refine not_le.2 (show 0 < q * (w * ε / 2 + 65 / 2 * ε ^ 2) by positivity) (nonpos_of_quadratic
    (y := w₀ * q * (w - 13 / 2 * ε) + (w + 5 * ε) * (ε + q * w₀ / 2)) (z := w₀ * (ε + q * w₀ / 2)) fun n => ?_)
  obtain rfl | pn := n.eq_zero_or_pos
  · simp; positivity
  have wide : 0 < w - ε := by nlinarith
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, n * q * w ≤ m * ε ∧ m * ε ≤ n * q * w + ε := ⟨⌈n * q * w / ε⌉₊, (div_le_iff₀ hε).1 (Nat.le_ceil _),
    (le_div_iff₀ hε).1 (by rw [add_div, div_self hε.ne']; exact (Nat.ceil_lt_add_one (by positivity)).le)⟩
  obtain ⟨Z, hZ, fst, snd, large, orders⟩ := powers n m
  have le : Z ≤ sections k l a b _ _ 1 fun α => n * max (c α - 6 * ε) 0 := le_sections_one.2 ⟨fst, snd, fun α => by
    obtain e | e := max_choice (c α - 6 * ε) 0 <;> rw [e]
    exacts [orders _ _ _ (ord α), by simp [(((a α).flag k).total ((b α).flag l)).top]]⟩
  have small := (rank_mono _ le hZ lies_sections).trans (rank_sections_le (by legs) ha (by positivity) one_pos (fun _ => by positivity)
    (by rw [← Finset.mul_sum]; linarith [mul_le_mul_of_nonneg_left (hi.trans sum) n.cast_nonneg]))
  have u := mul_pos A.unit_pos A'.unit_pos
  have key := le_of_mul_le_mul_left ((ofReal_le_ofReal_iff'.1 ((ofReal_le_of_le_toReal large).trans small)).resolve_right
    (not_le.2 (mul_pos u (mul_pos (lt_of_lt_of_le (by positivity) m₁) (by positivity))))) u
  have def' : -defect (n * d + m * ε) (w₀ + n * (w + 5 * ε)) 1 (fun α => n * max (c α - 6 * ε) 0) ≤
      n * q * (w - 13 / 2 * ε) + (ε + q * w₀ / 2) := by
    rw [defect_eq, ← Finset.mul_sum, hq]
    linarith [mul_le_mul_of_nonneg_left lo n.cast_nonneg, mul_le_mul_of_nonneg_left big n.cast_nonneg]
  linarith [(mul_le_mul_of_nonneg_right m₁ (by positivity)).trans (key.trans (mul_le_mul_of_nonneg_left def' (by positivity)))]

theorem curve_of_special [Infinite A.Point] [A'.Closed] (ha : a.Injective) (hb : b.Injective) (h : k ≠ l) (hq : 2 ≤ Fintype.card F)
    (s : IsSpecial k l a b d w 1 c) : ∃ ε > 0, ∃ Y d w, Lies {(r, k), (r', l)} Y ∧ Y ≠ ⊥ ∧ Y ≤ (A.tripod k).deg d ⊓ (A'.tripod l).deg w ∧
      ∃ (a : ℕ → A.Point) (b : ℕ → A'.Point), a.Injective ∧ b.Injective ∧ ∀ n, Y ≤ (a n).step k ε ⊔ (b n).step l ε := by
  classical
  have : Nonempty F := Fintype.card_pos_iff.1 (by omega)
  replace hq : (2 : ℝ) ≤ Fintype.card F := mod_cast hq
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt s.defect_pos (15 * Fintype.card F)
  let S := {w | ∃ d c, (∀ α, 0 ≤ c α) ∧ 15 * Fintype.card F * ε ≤ defect d w 1 c ∧ sections k l a b d w 1 c ≠ ⊥}
  have bdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, ne⟩ => (pos_of_le_deg _ (le_sections_one.1 le_rfl).2.1 ne).le⟩
  obtain ⟨w, ⟨d, c, hc, big, ne⟩, near⟩ := Real.lt_sInf_add_pos (s := S) ⟨w, d, c, s.order_nonneg, lt.le, s.ne_bot⟩ hε
  have least : w - ε ∉ S := notMem_of_lt_csInf (by linarith) bdd
  obtain ⟨hd, hw, ord⟩ := le_sections_one.1 (le_refl (sections k l a b d w 1 c))
  have inf : ¬sections k l a b d w 1 c ≤ (A'.tripod l).deg (w - ε) := fun le =>
    least ⟨d, c, hc, by rw [defect_eq] at big ⊢; nlinarith, ne_bot_of_le_ne_bot ne (le_sections_one.2 ⟨hd, le, ord⟩)⟩
  have fin (y : A'.Point) : ¬sections k l a b d w 1 c ≤ y.step l ε := fun le => by
    refine least ⟨d, fun α => max (c α - if b α = y then ε else 0) 0, fun _ => le_max_right .., ?_,
      sections_divide h hε.le y ne le_rfl le (fun α e => by simp only [e, ite_true, le_rfl]) fun α e => by simp [e, hc]⟩
    have one : ∑ α, (if b α = y then ε else 0) ≤ ε := by
      by_cases! e : ∃ α, b α = y
      · obtain ⟨α, rfl⟩ := e; simp [hb.eq_iff]
      · simp [e, hε.le]
    have := Finset.sum_le_sum (s := .univ) fun α _ => le_max_left (c α - if b α = y then ε else 0) 0
    rw [Finset.sum_sub_distrib] at this
    rw [defect_eq] at big ⊢; nlinarith
  choose! f hf using exists_zero (b := b) ha h hε hc big
  have many : (f '' {z | sections k l a b d w 1 c ≤ z.step k ε ⊔ (A'.tripod l).deg (w - ε)}ᶜ).Infinite := fun few =>
    (finite_zeros hε hd inf).infinite_compl ((few.biUnion fun y _ => finite_zeros hε hd (fin y)).subset fun z m =>
      Set.mem_biUnion (Set.mem_image_of_mem f m) (hf z m))
  choose z hz e using fun n => (many.natEmbedding _ n).2
  have inj : (f ∘ z).Injective := fun m n p => (many.natEmbedding _).injective (Subtype.ext ((e m).symm.trans (p.trans (e n))))
  exact ⟨ε, hε, _, d, w, lies_sections, ne, le_inf hd hw, z, f ∘ z, inj.of_comp, inj, fun n => hf _ (hz n)⟩

theorem exists_curve [A.Closed] [A'.Closed] {F : Type} [Field F] [Fintype F] (hr : r ≠ r') (h : k ≠ l) (hq : 47 ≤ Fintype.card F)
    (f : F →+* A.Point) (g : F →+* A'.Point) :
    ∃ ε > 0, ∃ Y w, Lies {(r, k), (r', l)} Y ∧ Y ≠ ⊥ ∧ Y ≤ (A.tripod k).deg w ⊓ (A'.tripod l).deg w ∧
      ∃ (a : ℕ → A.Point) (b : ℕ → A'.Point), a.Injective ∧ b.Injective ∧ ∀ n, Y ≤ (a n).step k ε ⊔ (b n).step l ε := by
  obtain ⟨d, w, τ, c, hτ, hc, pos, ne⟩ := exists_isSpecial hr k l hq f g
  have s : IsSpecial k l f (A'.rescaleEquiv τ hτ ∘ g) d (τ * w) 1 c :=
    ⟨one_pos, hc, by simpa [defect] using pos, by simpa [sections, Tripod.rescale, hτ.ne'] using ne⟩
  obtain ⟨ε, hε, Y, d, w, hY, ne, bd, a, b, ha, hb, zeros⟩ :=
    curve_of_special f.injective ((Equiv.injective _).comp g.injective) h (by omega) s
  refine ⟨min ε (ε / τ), by positivity, Y, max d (w / τ), hY, ne,
    bd.trans (inf_le_inf ((A.tripod k).mono (le_max_left ..)) ((A'.tripod l).mono (le_max_right ..))),
    a, (A'.rescaleEquiv τ hτ).symm ∘ b, ha, (Equiv.injective _).comp hb, fun n => (zeros n).trans ?_⟩
  exact sup_le_sup (((a n).flag k).anti (min_le_left ..)) (((b n).flag l).anti ((le_div_iff₀ hτ).1 (min_le_right ε _)))

end GaussianFoundations.Lines.Product
