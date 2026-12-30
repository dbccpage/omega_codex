import Gln.GaussianModel.RankTwo.Points.Line.Bezout
import Gln.GaussianModel.RankTwo.Points.Line.Relations

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : Frame W Q) (κ : Type) [Finite κ] {α : Type}
  {A : Qbar → L.Sub Unit} {N : L.Sub Unit} {S : Finset α} {c : α → Qbar} {ε : α → ℝ} {e r v d t H ξ : ℝ}

theorem Balanced.mono {X : L.Sub Unit} {t' Λ Λ' : ℝ} (b : Balanced X r d t Λ) (p : 0 ≤ r) (l : t ≤ t') (o : 0 ≤ Λ') (k : Λ' ≤ Λ) : Balanced X r d t' Λ' :=
  ⟨by grw [tiltHt_mono o k, b.le, l], fun {Z} z => by have := exc_nonneg X Z; grw [← l, b.ge z]⟩

theorem le_rankOn_of_mass (σ : 0 < Q.scale) (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (inj : Set.InjOn c S)
    (rank : Tendsto (fun ζ : ℕ => rk N - rk (A ζ)) atTop (𝓝 r)) (reg : ∀ j ∈ S, 0 < ε j ∧ Regular W A (ε j * Q.scale) (ξ ^ 2 * r) (c j))
    (bal : ∃ᶠ ζ : ℕ in atTop, Balanced (A ζ) r (d * (Q.scale * log ζ)) (t * (Q.scale * log ζ)) (3 * H * (Q.scale * log ζ)))
    (hd : 0 ≤ d) (t0 : 0 ≤ t) (margin : t ≤ v) (fit : v ≤ Nat.card κ) (size : v + d ≤ H) (p : 0 < ξ) (o : ξ ≤ 1) (small : t ≤ ξ ^ 3 * H) (hr : 0 < r) (hH : 0 < H)
    (lo : v + d + 3 * ξ * H ≤ ∑ j ∈ S, ε j) (hi : ∑ j ∈ S, ε j ≤ 5 * H) : (v + d - 40 * ξ * H) * r ≤ rankOn F.toActs κ v N A S c ε := by
  have tξ : t ≤ ξ * H := small.trans (by gcongr; exact pow_le_of_le_one p.le o (by simp))
  have g : 0 < ξ * H * r := by positivity
  obtain rfl | hv := (t0.trans margin).eq_or_lt
  · obtain ⟨ζ, b, l⟩ := (bal.and_eventually ((tendsto_log.const_mul_atTop σ).eventually_gt_atTop 0)).exists
    have : d * (Q.scale * log ζ) * r ≤ 0 := by simpa [margin.antisymm t0, excess_eq_rank_sub_rank_inf₂] using b.ge Bdl.bot
    exact le_trans (by nlinarith) (rankOn_nonneg _)
  obtain ⟨n, n0, least, fit', tiny⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat v).eventually
    ((S.eventually_all.2 fun j m => eventually_le_nhds (reg j m).1).and ((eventually_le_nhds hv).and (eventually_le_nhds g))))).exists
  have he : 0 < v / n := by positivity
  have eq : n * (v / n) = v := by field_simp
  generalize v / n = e at *
  obtain ⟨ζ, b, l, rank, rel, gen⟩ := (bal.and_eventually (((tendsto_log.const_mul_atTop σ).eventually_gt_atTop 0).and ((rank.eventually_const_le (sub_lt_self r (mul_pos p hr))).and
    ((rk_relations_le F (c := c) σ oN oA (fun j m => (reg j m).1.le) he eq fit (fit'.trans fit) hH.le).and
    (excess_generic_le F (K := F.polys κ v ⊓ N.pow κ ⊓ conditions F.toActs κ A S c ε) σ oA inj he hv.le (fun j m => ⟨least j m, (reg j m).2⟩)
      (inf_le_inf_right _ inf_le_left) (mul_pos p hH) (mul_pos he (mul_pos p hr))))))).exists
  generalize Q.scale * log ζ = ℓ at b l rel gen
  have P : 0 ≤ (d + 2 * ξ * H) * ℓ := by positivity
  obtain ⟨X, x, off, min⟩ := exists_tiltHt' P (A ζ)
  have off := off _ (oA _)
  have near : exc X (A ζ) + exc (A ζ) X ≤ 2 * ξ ^ 2 * r := by
    have a := (min.trans_le (tiltHt_mono P (mul_le_mul_of_nonneg_right (by nlinarith) l.le) _)).trans b.le
    have k := b.ge x
    have := exc_nonneg X (A ζ)
    have := exc_nonneg (A ζ) X
    nth_grw 2 [tξ] at k
    rw [dist_eq_excess_add_excess] at a
    refine le_of_mul_le_mul_left ?_ (show 0 < ξ * H * ℓ by positivity)
    linarith [mul_le_mul_of_nonneg_right small (mul_pos l hr).le, show 0 ≤ ℓ * (d * exc (A ζ) X + ξ * H * exc X (A ζ)) by positivity]
  have rel := rel (A ζ) (v * rk (A ζ) - (d - t) * r) (oA _) <| GaussianFoundations.Rules.hp_le fun Z z => by
    have k := b.ge z
    have := exc_nonneg Z (A ζ)
    have := exc_nonneg (A ζ) Z
    nth_grw 2 [margin] at k
    rw [excess_swap₂] at k
    grw [abs_of_nonneg (by positivity), ← size]; linarith
  have gen := gen X off x ((slopesLe_of_tiltHt P min ⊤).mono (mul_le_mul_of_nonneg_right (by linarith) l.le))
  have := exc_nonneg (A ζ) X
  grw [hi, show exc (A ζ) X ≤ 2 * ξ ^ 2 * r by linarith [exc_nonneg X (A ζ)],
    show 2 * (5 * H) / (ξ * H) * (e * (ξ ^ 2 * r + 2 * ξ ^ 2 * r)) = 30 * e * ξ * r by field_simp; ring] at gen
  grw [excess_triangle₄ _ (condition F.toActs κ ζ e X), gen, excess_condition_le F off (oA _) he.le, show exc X (A ζ) ≤ 2 * ξ ^ 2 * r by linarith,
    pow_le_of_le_one p.le o two_ne_zero] at rel
  rw [rankOn, excess_eq_rank_sub_rank_inf₂, F.rk_polys_inf oN hv.le fit]
  have rel : rk (F.polys κ v ⊓ N.pow κ ⊓ conditions F.toActs κ A S c ε) ≤ v * rk (A ζ) - (d - t) * r + 2 * e + 33 * ξ * H * r := le_of_mul_le_mul_left (by linarith) he
  linarith [mul_le_mul_of_nonneg_left rank hv.le, mul_le_mul_of_nonneg_right tξ hr.le, mul_le_mul_of_nonneg_right (show v ≤ H by linarith) (mul_pos p hr).le]

theorem exists_subset_mass {m : ℝ} (p : 0 ≤ m) (he : 0 ≤ e) (l : ∀ j ∈ S, ε j ≤ e) (h : m ≤ ∑ j ∈ S, ε j) :
    ∃ T ⊆ S, (∀ j ∈ T, 0 < ε j) ∧ m ≤ ∑ j ∈ T, ε j ∧ ∑ j ∈ T, ε j ≤ m + e := by
  classical
  obtain ⟨T, s, h⟩ := exists_minimal_le_of_wellFoundedLT (fun T => m ≤ ∑ j ∈ T, ε j) S h
  have k j (i : j ∈ T) : ∑ j ∈ T, ε j - ε j < m := sum_erase_eq_sub (f := ε) i ▸ not_le.1 (h.not_prop_of_lt (erase_ssubset i))
  refine ⟨T, s, fun j i => by linarith [k j i, h.1], h.1, ?_⟩
  obtain rfl | ⟨j, i⟩ := T.eq_empty_or_nonempty
  exacts [add_nonneg p he, by linarith [k j i, l j (s i)]]

theorem le_rankOn (σ : 0 < Q.scale) (oN : On F.sitesᶜ N) (oA : ∀ z, On F.sitesᶜ (A z)) (le : ∀ z, A z ≤ N) (J : Jets S c ε e)
    (rank : Tendsto (fun ζ : ℕ => rk N - rk (A ζ)) atTop (𝓝 r)) (reg : ∀ j ∈ S, Regular W A (e * Q.scale) (ξ ^ 2 * r) (c j))
    (many : {z | Regular W A (e * Q.scale) (ξ ^ 2 * r) z}.Infinite)
    (bal : ∃ᶠ ζ : ℕ in atTop, Balanced (A ζ) r (d * (Q.scale * log ζ)) (t * (Q.scale * log ζ)) (3 * H * (Q.scale * log ζ)))
    (hd : 0 ≤ d) (ht : 0 ≤ t) (margin : t ≤ v) (fit : v ≤ Nat.card κ) (size : v + d ≤ H) (o : ξ ≤ 1) (thin : e ≤ ξ * H) (small : t ≤ ξ ^ 3 * H) :
    (min (∑ j ∈ S, ε j) (v + d) - 100 * ξ * H) * r ≤ rankOn F.toActs κ v N A S c ε := by
  classical
  have he := J.pos
  have hv := ht.trans margin
  have p : 0 < ξ := pos_of_mul_pos_left (he.trans_le thin) (by linarith)
  have hH : 0 < H := pos_of_mul_pos_right (he.trans_le thin) p.le
  obtain rfl | hr := (ge_of_tendsto' rank fun _ => sub_nonneg.2 (rk_mono (le _))).eq_or_lt
  · simpa using rankOn_nonneg _
  have big := mul_le_of_le_one_left hH.le o
  set m := max (v + d + 3 * ξ * H - ∑ j ∈ S, ε j) 0
  obtain ⟨T, new, card⟩ := (many.sdiff (S.finite_toSet.image c)).exists_subset_card_eq ⌈m / e⌉₊
  have lo : m ≤ #T * e := (div_le_iff₀ he).1 (card ▸ Nat.le_ceil _)
  have hi : #T * e ≤ m + e := by grw [card, Nat.ceil_lt_add_one (by positivity)]; field_simp; rfl
  have all : ∀ j ∈ S.disjSum T, Sum.elim ε (fun _ => e) j ≤ e ∧ Regular W A (e * Q.scale) (ξ ^ 2 * r) (Sum.elim c id j) := by
    simpa using ⟨fun j m => ⟨J.le j m, reg j m⟩, fun z m => (new m).1⟩
  have inj : Set.InjOn (Sum.elim c id) (S.disjSum T) := by
    rintro (j | z) a (k | y) b h <;> simp at a b h ⊢
    exacts [J.inj a b h, (new b).2 ⟨j, a, h⟩, (new a).2 ⟨k, b, h.symm⟩, h]
  obtain ⟨U, s, pos, a, b⟩ := exists_subset_mass (m := v + d + 3 * ξ * H) (by positivity) he.le (fun j m => (all j m).1) (by simp; linarith only [le_of_max_le_left lo])
  have k := le_rankOn_of_mass F κ σ oN oA (inj.mono s) rank (fun j m => ⟨pos j m, (all j (s m)).2.mono (mul_pos (pos j m) σ) (by grw [(all j (s m)).1]) le_rfl⟩)
    bal hd ht margin fit size p o small hr hH a (by linarith only [b, size, thin, big])
  grw [rankOn_mono _ (s.trans (show _ ⊆ S.map .inl ∪ T.map .inr by rintro (_ | _) <;> simp)), rankOn_union_le F oN oA (by simp [he.le]), sum_map,
    sum_le_card_nsmul T _ (e * (r + ξ * r)) fun z m => ?_, nsmul_eq_mul, ← mul_assoc, hi, thin] at k
  · have : m ≤ v + d + 3 * ξ * H - min (∑ j ∈ S, ε j) (v + d) := max_le (by gcongr; exact min_le_left ..) (by linarith only [mul_pos p hH, min_le_right (∑ j ∈ S, ε j) (v + d)])
    have top : m + ξ * H ≤ 5 * H := by linarith only [this, size, big, le_min (sum_nonneg J.nonneg) (add_nonneg hv hd)]
    rw [show rankOn F.toActs κ v N A (S.map .inl) (Sum.elim c id) (Sum.elim ε fun _ => e) = rankOn F.toActs κ v N A S c ε by
      simp [rankOn, conditions, Function.comp_def]] at k
    linarith only [k, mul_le_mul_of_nonneg_right this hr.le, mul_le_mul_of_nonneg_right top (mul_pos p hr).le, show 0 < ξ * H * r by positivity]
  have := (abs_le.1 (Regular.abs_sub_le (new m).1 (mul_pos he σ) (t := rk N - r) (by simpa using rank.const_sub (rk N)))).1
  grw [pow_le_of_le_one p.le o two_ne_zero] at this
  exact mul_le_mul_of_nonneg_left ((excess_of_ge₂ (le z)).trans_le (by linarith only [this])) he.le

end RankTwoForms.Points.Line
