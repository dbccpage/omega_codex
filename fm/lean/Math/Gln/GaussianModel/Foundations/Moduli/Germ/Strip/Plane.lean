import Gln.GaussianModel.Foundations.Moduli.Germ.Strip.TreeEvents

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Strip
open Set
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {N t a b c w δ : ℝ} {lies : Set (Fin 4) → α → Prop}
  {e : Fin 4 → Fin 4 → ℝ → α} {U V : Set (Fin 4 → ℝ)} {i j : Fin 4} {s : ℝ → α}

theorem exc_sup_inf_eq_sub {Z S : α} (l : Z ≤ S) (Y : α) : exc ((Y ⊔ Z) ⊓ S) Z = exc Y Z - exc Y S := by
  have := rk_sup_add_inf (Y ⊔ Z) S
  rw [show Y ⊔ Z ⊔ S = Y ⊔ S by order] at this
  rw [excess_of_ge₂ (le_inf le_sup_right l), exc, exc]; linarith

variable [CompleteSpace α]

def tree (e : Fin 4 → Fin 4 → ℝ → α) (p : Fin 4 → Fin 4) (i : Fin 4) : ℝ → α := e i (p i)

abbrev Move (p q : Fin 4 → Fin 4) (i j : Fin 4) : Prop := (∀ k, p k ≤ k) ∧ (∀ k, q k ≤ k) ∧ j < i ∧ (∀ k ≠ i, p k = q k) ∧
  (p i = j ∧ q i = (if p j = j then i else p j) ∨ q i = j ∧ p i = if p j = j then i else p j)

variable (N e) in
def order (i j : Fin 4) (t : ℝ) : α := event N (tree e id) {p | t ≤ p i + p j}

theorem order_anti : Antitone (order N e i j) := fun _ _ l => event_mono fun _ m _ => l.trans m

variable (F : IsFamily N lies e) (pos : 0 < N)
include F pos

theorem edge_zero (l : j ≤ i) : e i j 0 = ⊤ := eq_of_le_of_rk_le le_top <| by
  have := F.corank_edge l le_rfl pos.le
  rw [latticeCorank, zero_div] at this; linarith [F.rk_top]

theorem isTree (p : Fin 4 → Fin 4) (h : ∀ i, p i ≤ i := by decide) : IsTree N (tree e p) :=
  ⟨pos, fun i => F.anti (h i), fun i => edge_zero F pos (h i), F.tree p h⟩

theorem move (p q : Fin 4 → Fin 4) (i j : Fin 4) (U V : Set (Fin 4 → ℝ)) (m : Move p q i j := by decide) (v : IsUpperSet V := by coords)
    (h : ∀ c ∈ U, (∀ k, c k ∈ Icc 0 N) → ∀ p : Fin 4 → ℝ, 0 ≤ p i → min (c i + c j) N ≤ p i + p j → (∀ k ≠ i, c k ≤ p k) → p ∈ V := by coords) :
    event N (tree e p) U ≤ event N (tree e q) V := by
  obtain ⟨hp, hq, l, same, m⟩ := m
  refine (isTree F pos q hq).move (F.anti (hp j)) l.ne (fun k n => congrArg (e k) (same k n)) ?_ v h
  unfold tree
  obtain r | r := (hp j).eq_or_lt
  · rw [ite_eq_left r] at m; obtain m | m := m <;> rw [m.1, m.2, r]
    exacts [(F.root l).1, (F.root l).2]
  · rw [ite_eq_right r.ne] at m; obtain m | m := m <;> rw [m.1, m.2]
    exacts [(F.triangle r l).1, (F.triangle r l).2]

theorem sum_eq (h : IsSum (e i i) (e j j) s) (l : t ≤ N) (p : 0 ≤ t) : s t = order N e i j t :=
  le_antisymm ((isTree F pos id).le_sum l fun a p q => by simpa [tree] using h.le_sup p (sub_nonneg.2 q))
    (event_le fun _ m b _ w => (le_inf (w i) (w j)).trans ((h.inf_le (b i).1 (b j).1).trans (h.anti m)))

theorem inf_le_order (ha : a ≤ N) (hb : b ≤ N) (l : t ≤ a + b) : e i i a ⊓ e j j b ≤ order N e i j t := by
  have T := isTree F pos id
  change tree e id i a ⊓ tree e id j b ≤ _
  rw [T.coord i ha, T.coord j hb, T.inter (upper_coord ..) (upper_coord ..)]
  exact event_mono fun _ m _ => l.trans (add_le_add m.1 m.2)

theorem lies_order (p : 0 ≤ t) (l : t ≤ N) : lies {i, j} (order N e i j t) := by
  have : order N e i j t = plus (e i i) (e j j) t := le_antisymm
    (event_le fun c m b _ w => le_trans (le_inf ((w i).trans (F.anti le_rfl (min_le_left ..))) ((w j).trans (F.anti le_rfl (by have := (b j).1; grind))))
      (Flag.le_lub (fun a : Icc 0 t => e i i a ⊓ e j j (t - a)) ⟨min (c i) t, le_min (b i).1 p, min_le_right ..⟩))
    (Flag.lub_le fun a => inf_le_order F pos (a.2.2.trans l) (by linarith [a.2.1]) (by simp))
  exact this ▸ (F.lat _).lub (F.closed _) fun a => (F.lat _).inf (F.mono (F.on_edge le_rfl _) (by simp)) (F.mono (F.on_edge le_rfl _) (by simp))

variable (lt : j < i)
include lt

theorem excess_box₂ (ha : a ∈ Icc 0 N) (hb : b ∈ Icc 0 N) (l : t ≤ N) :
    exc (e i i a ⊓ e j j b) (order N e i j t) = area (t - a - b) / (side N i * side N j) := (isTree F pos id).excess_two_flags lt.ne' ha hb l

theorem excess_diagonal (hc : c ∈ Icc 0 N) (l : t ≤ N) : exc (e i j c) (order N e i j t) = area (t - c) / (side N i * side N j) := by
  have m : ∀ i j : Fin 4, j < i → Move id (Function.update id i j) i j ∧ Move (Function.update id i j) id i j := by decide
  have k p q (m : Move p q i j) := move F pos p q i j {p | t ≤ p i + p j} _ m (upper_sum i j t) fun _ m _ _ _ h _ => (le_min m l).trans h
  rw [order, le_antisymm (k _ _ (m i j lt).1) (k _ _ (m i j lt).2)]
  simpa [tree, lt.ne, edge_zero F pos] using (isTree F pos _ (m i j lt).2.1).excess_two_flags lt.ne' hc ⟨le_rfl, pos.le⟩ l

theorem exc_top_order (l : t ≤ N) : exc ⊤ (order N e i j t) = area t / (side N i * side N j) := by
  simpa [edge_zero F pos lt.le] using excess_diagonal F pos lt ⟨le_rfl, pos.le⟩ l

theorem order_split (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = w) (l : w ≤ N) :
    e i i a ⊓ e j j b ⊓ order N e i j w ⊔ e i j c ⊓ order N e i j w = order N e i j w := by
  refine eq_of_le_of_rk_le (sup_le inf_le_right inf_le_right) ?_
  have h₁ := excess_box₂ F pos lt ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ l
  have h₂ := excess_diagonal F pos lt ⟨hc, by linarith⟩ l
  have h₃ := exc_top_order F pos lt l
  have h₄ := F.orders lt ha hb hc (h ▸ l)
  rw [area_of_nonneg (by linarith), GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at h₁ h₂ h₃
  generalize order N e i j w = S, e i i a ⊓ e j j b = P, e i j c = D at *
  have h₅ := excess_sup_sup P D (P ⊓ S) (D ⊓ S)
  rw [excess_of_ge₂ (by order), excess_of_ge₂ inf_le_left, excess_of_ge₂ inf_le_left] at h₅
  rw [top_inf_eq, F.rk_top] at h₃; rw [latticeCorank] at h₄; subst h
  linear_combination h₁ + h₂ - h₃ + h₄ + h₅

theorem slab_approximate_bound (hδ : 0 < δ) (l : w + δ ≤ N) (ht : t ∈ Icc 0 w) (ha : a ∈ Icc 0 w) (hc : c ∈ Icc 0 w) :
    let f Y := (Y ⊔ order N e i j (w + δ)) ⊓ order N e i j w
    side N i * side N j * exc (f (e j j (w - t)) ⊓ f (e i i a) ⊓ f (e i j c)) (order N e i j (w + δ)) - δ * max (t - a - c) 0 ∈ Icc 0 (δ ^ 2 / 2) := by
  intro f
  have R := mul_pos (pos.trans_le (le_side pos i)) (pos.trans_le (le_side pos j))
  have lw : w ≤ N := by linarith
  have ma : a ∈ Icc 0 N := ⟨ha.1, ha.2.trans lw⟩
  have mb : w - t ∈ Icc 0 N := by grind
  have le : order N e i j (w + δ) ≤ order N e i j w := order_anti (by linarith)
  have box : f (e j j (w - t)) ⊓ f (e i i a) = f (e i i a ⊓ e j j (w - t)) := by
    have T := isTree F pos id
    refine (inf_inf_distrib_right ..).symm.trans (congrArg (· ⊓ _) ?_)
    rw [show e i i a = _ from T.coord i ma.2, show e j j (w - t) = _ from T.coord j mb.2, T.inter (upper_coord ..) (upper_coord ..)]
    simp only [order, event_union]
    rw [T.inter ((upper_coord ..).union (upper_sum ..)) ((upper_coord ..).union (upper_sum ..)), inter_union_distrib_right, inter_comm]
  let r Y := side N i * side N j * exc Y (order N e i j (w + δ))
  have mono {X Y} (l : X ≤ Y) : r X ≤ r Y := mul_le_mul_of_nonneg_left (excess_mono₃ l le_rfl) R.le
  have add X Y : r (f X ⊔ f Y) + r (f X ⊓ f Y) = r (f X) + r (f Y) := by
    have z X : order N e i j (w + δ) ≤ f X := le_inf le_sup_right le
    simp only [r, excess_of_ge₂ (z _), excess_of_ge₂ (le_inf (z _) (z _)), excess_of_ge₂ (le_sup_of_le_left (z _))]
    linear_combination side N i * side N j * rk_sup_add_inf (f X) (f Y)
  have rP : r (f (e i i a ⊓ e j j (w - t))) = area (t - a + δ) - area (t - a) := by
    simp only [r, f, exc_sup_inf_eq_sub le, excess_box₂ F pos lt ma mb, l, lw, ← sub_div, mul_div_cancel₀ _ R.ne']; congr 2 <;> ring
  have rU {c} (hc : c ∈ Icc 0 w) : r (f (e i j c)) = δ * (w - c) + δ ^ 2 / 2 := by
    simp only [r, f, exc_sup_inf_eq_sub le, excess_diagonal F pos lt ⟨hc.1, hc.2.trans lw⟩, l, lw, ← sub_div, mul_div_cancel₀ _ R.ne']
    rw [area_of_nonneg (by linarith [hc.2]), area_of_nonneg (by linarith [hc.2])]; ring
  have rS : r (order N e i j w) = δ * w + δ ^ 2 / 2 := by simpa [f, edge_zero F pos lt.le] using rU ⟨le_rfl, ha.1.trans ha.2⟩
  rw [box]; change r _ - _ ∈ _
  have span {c} (p : 0 ≤ c) (q : c ≤ t - a) : order N e i j w ≤ f (e i i a ⊓ e j j (w - t)) ⊔ f (e i j c) :=
    (order_split F pos lt ha.1 mb.1 (p.trans q) (by ring) lw).ge.trans
      (sup_le_sup (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ (le_sup_of_le_left (F.anti lt.le q))))
  generalize e i i a ⊓ e j j (w - t) = P at *
  constructor
  · obtain q | q := le_total (t - a - c) 0
    · simpa [q] using mul_nonneg R.le (exc_nonneg (f P ⊓ f (e i j c)) (order N e i j (w + δ)))
    rw [area_of_nonneg (by linarith [hc.1]), area_of_nonneg (by linarith [hc.1])] at rP; rw [max_eq_left q]
    linarith [add P (e i j c), rU hc, sq_nonneg δ, mono (show f P ⊔ f (e i j c) ≤ order N e i j w from sup_le inf_le_right inf_le_right)]
  obtain q | q := le_total (t - a) 0
  · rw [max_eq_right (by linarith [hc.1])]
    linarith [mono (inf_le_left (a := f P) (b := f (e i j c))), area_nonneg (t - a), area_mono (show t - a + δ ≤ δ by linarith), area_of_nonneg hδ.le]
  obtain ⟨d, p, q₁, q₂, m⟩ : ∃ d, 0 ≤ d ∧ d ≤ c ∧ d ≤ t - a ∧ max (t - a - c) 0 = t - a - d := ⟨min c (t - a), le_min hc.1 q, by grind⟩
  rw [area_of_nonneg (by linarith), area_of_nonneg q] at rP; rw [m]
  linarith [add P (e i j d), rU ⟨p, q₁.trans hc.2⟩, mono (span p q₂),
    mono (inf_le_inf_left (f P) (show f (e i j c) ≤ f (e i j d) from inf_le_inf_right _ (sup_le_sup_right (F.anti lt.le q₁) _)))]

theorem near {I : Cuts} {ε : ℝ} (h : IsSum (e i i) (e j j) s) (hδ : 0 < I.δ) (fine : I.δ ≤ ε) (far : ε⁻¹ ≤ I.w) (n : 0 < (I.n : ℝ))
    (l : I.w + I.n * I.δ ≤ N) : Slabs.Near ⟨I, (side N i * side N j)⁻¹, e i i, e j j, e i j, s⟩ ε := by
  intro t ht a ha c hc
  have sub : Icc 0 ε⁻¹ ⊆ Icc 0 I.w := Icc_subset_Icc_right far
  have R := mul_pos (pos.trans_le (le_side pos i)) (pos.trans_le (le_side pos j))
  have avg {R m : ℝ} (p : 0 < R) {f : ℕ → ℝ} (h : ∀ k ∈ Finset.range I.n, R * f k - I.δ * m ∈ Icc 0 (I.δ ^ 2 / 2)) :
      |(∑ k ∈ .range I.n, f k) / (I.n * I.δ * R⁻¹) - m| ≤ ε := by
    rw [show _ - m = (∑ k ∈ .range I.n, (R * f k - I.δ * m)) / (I.n * I.δ) by simp [← Finset.mul_sum]; field_simp,
      abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k m => (h k m).1) (by positivity)), div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_sum fun k m => (h k m).2.trans (show _ ≤ ε * I.δ by nlinarith)).trans_eq ?_
    simp; ring
  refine avg R fun k m => ?_
  have : (k : ℝ) + 1 ≤ I.n := by exact_mod_cast Finset.mem_range.1 m
  have le : I.w + k * I.δ + I.δ ≤ N := by nlinarith
  have ge : I.w ≤ I.w + k * I.δ := le_add_of_nonneg_right (by positivity)
  have := (sub ht).1.trans (sub ht).2
  replace sub := sub.trans (Icc_subset_Icc_right ge)
  simp only [Slabs.A, Slabs.X, Slabs.M, Slabs.induce, Slabs.zero]
  rw [sum_eq F pos h le (by linarith), sum_eq F pos h (t := I.w + k * I.δ) (by linarith) (by linarith)]
  exact slab_approximate_bound F pos lt hδ le (sub ht) (sub ha) (sub hc)

end GaussianFoundations.Moduli.Germ.Strip
