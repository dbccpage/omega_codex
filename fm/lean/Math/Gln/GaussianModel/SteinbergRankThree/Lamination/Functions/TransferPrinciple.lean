import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.LinearCompactness
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Shadows

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ}
  [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [OpensMeasurableSpace H]

namespace Cuts

open Jets

variable {L : Cuts K P H} {s : κ → L.Fun} {ρ : κ → σ → H → P → ℝ≥0} [Finite κ] [Finite κ']

section

variable (Y : ℕ → σ → H → Set (κ ⊕ κ' → P → Cl)) (a : Antitone Y) (n : ∀ R i g, ∀ f ∈ Y R i g, ∀ k, IsFn 𝕜 (f k))
  (b : ∀ k R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ f ∈ Y R i g, ∀ z ∈ region P R, ‖f k z‖₊ ≤ size t i) (e : ∀ k, L.only .univ (s k) = s k)
  (h : ∀ R, ∀ᶠ Z in L.fine, L.Lies (fun i => (· ∘ Sum.inl) '' Y R i Z.pt) fun k => L.only Z.set (s k)) (C : Set L.Patch) (c : C.Countable)

include a n b e h c

private theorem exists_values : ∃ v : (κ ⊕ κ') × L.jetDeterminingPoints → Bop K, (∀ k y, v (.inl k, y) = s k y) ∧ ∀ (Z : Option C) R,
    Spanned L.chart (fun i => L.jetsAtDeterminingPoints i '' {f | ∃ g ∈ Z.elim L.window (·.1.set), f ∈ Y R i g}) fun p => Z.elim 1 (L.cut ·.1.set) * v p := by
  classical
  have := c.to_subtype
  have := L.countable_test_points.to_subtype
  let W (Z : Option C) := Z.elim L.window (·.1.set)
  let Λ (Z R i) := L.jetsAtDeterminingPoints i '' {f | ∃ g ∈ W Z, f ∈ Y R i g}
  let D : Set ((κ ⊕ κ') × L.jetDeterminingPoints) := {p | p.1.isLeft}
  let w (p : (κ ⊕ κ') × L.jetDeterminingPoints) := p.1.elim (s · p.2) 0
  let A (j : ℕ × Finset ((κ ⊕ κ') × L.jetDeterminingPoints)) : Set _ := {p | p ∈ j.2 ∧ p.2.1 ∈ region P j.1}
  have fin (j) : (A j).Finite := j.2.finite_toSet.subset fun _ m => m.1
  have ord (Z j) : OrdinaryOn (A j) (Λ Z j.1) := fun p m => by
    obtain ⟨⟨t, b⟩, 𝕜', l, k⟩ := And.intro (b p.1 j.1) ((eventually_ge_atTop 𝕜).and (Coef.eventually_has p.2.1)).exists
    refine ⟨𝕜', Real.log ℓ * (t + Fintype.card (Var P) * (j.1 + 1)), b.mono fun i b => ?_⟩
    rintro _ ⟨f, ⟨g, r, y⟩, rfl⟩ u
    refine ⟨((n _ i g f y _).mono l).coeff_mem k _, ?_⟩
    rw [← size_eq_exp, size_add]
    exact pi_nnnorm_le_iff.1 (L.jet_le ⟨n _ i g f y _, b g (by cases Z; exacts [r, Patch.subset _ r]) f y⟩ m.2) u
  obtain ⟨v, d, k⟩ := SpannedOn.compact (β := Option C × _) (D := D) (w := fun p => L.cut .univ * w p) L.chart_one (·.1.elim 1 (L.cut ·.1.set)) (A ·.2)
    (fun j => Λ j.1 j.2.1) (fin ·.2) (fun j => ord j.1 j.2) (fun p => ⟨(none, level p.2.1, {p}), ⟨by simp, level_le.1 le_rfl⟩, rfl⟩) fun E => by
      obtain ⟨J, l⟩ := (E.image (·.2)).exists_le
      replace l (j m) := l _ (E.mem_image_of_mem (a := j) _ m)
      refine fine_induction (fun x => ∃ v, D.EqOn v (x * w ·) ∧ ∀ j ∈ E, SpannedOn L.chart (A j.2) (Λ j.1 j.2.1) fun p => j.1.elim 1 (L.cut ·.1.set) * v p)
        .univ ⟨fun _ => 0, fun _ _ => (zero_mul _).symm, fun _ _ => by simp only [mul_zero]; exact Spanned.zero⟩
        (fun x y ⟨v, a, b⟩ ⟨u, c, d⟩ => ⟨fun p => v p + u p, fun p m => by simp [a m, c m, add_mul], fun j m => by
          simp only [mul_add]; exact Spanned.add (b j m) (d j m)⟩) ?_
      have k (X : Option C) : ∀ᶠ Z in L.fine, X.elim 1 (L.cut ·.1.set) * L.cut Z.set = if Z.pt ∈ W X then L.cut Z.set else 0 :=
        X.rec (.of_forall fun Z => by simp [W, Z.subset Z.mem]) fun X => fine_cut X.1.measurable
      filter_upwards [h J.1, E.eventually_all.2 fun j _ => k j.1] with Z h k _
      have : SpannedOn L.chart D (fun i => L.jetsAtDeterminingPoints i '' Y J.1 i Z.pt) (L.cut Z.set * w ·) := by
        unfold SpannedOn
        convert Spanned.comp h (fun p : D => (p.1.1.getLeft p.2, p.1.2)) (.of_forall fun i => ?_) using 2 with p
        · obtain ⟨⟨_ | _, _⟩, ⟨⟩⟩ := p; exact (only_apply ..).symm
        · rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
          exact ⟨_, ⟨f, m, rfl⟩, funext fun p => by simp [jetsAtDeterminingPoints]⟩
      obtain ⟨v, d, r⟩ := this.extend L.chart_one (fin J) fun p m => let ⟨𝕜, C, h⟩ := ord none J p m
        ⟨𝕜, C, h.mono fun i h v ⟨f, m, e⟩ => h v ⟨f, ⟨_, Z.subset Z.mem, m⟩, e⟩⟩
      refine ⟨(L.cut Z.set * v ·), fun p m => by simp [d m, ← mul_assoc, ← L.cut_inter Z.measurable Z.measurable], fun j m => ?_⟩
      simp only [← mul_assoc, k j m]; split_ifs with g
      · exact Spanned.mul_left (r.mono (D := A j.2) (Λ' := Λ j.1 j.2.1) (fun p k => ⟨(l j m).2 k.1, region_mono (l j m).1 k.2⟩)
          fun i => Set.image_mono fun f k => ⟨_, g, a (l j m).1 i _ k⟩) (L.norm_cut _) ((L.on_cut _).mono L.disjoint.subset_compl_right)
      · simp only [zero_mul]; exact Spanned.zero
  refine ⟨v, fun k y => (@d (.inl k, y) rfl).trans ((only_apply ..).symm.trans (by rw [e])), fun Z R => SpannedOn.spanned fun E => ?_⟩
  exact (k (Z, R ⊔ E.sup (level ·.2.1), E)).mono (fun p m => ⟨m, level_le.1 (le_sup_of_le_right (E.le_sup (f := (level ·.2.1)) m))⟩)
    fun i => Set.image_mono fun f ⟨g, m, k⟩ => ⟨g, m, a le_sup_left i g k⟩

private theorem exists_extension : ∃ s' : κ' → L.Fun, ∀ Z ∈ C, ∃ (𝔉 : Filter (σ × (κ ⊕ κ' → P → Cl))) (p : L.Pairing 𝔉),
    (∀ k, p.Like (·.2 k) (L.only Z.set (Sum.elim s s' k))) ∧ ∀ R, ∀ᶠ x in 𝔉, ∃ g ∈ Z.set, x.2 ∈ Y R x.1 g := by
  obtain ⟨v, d, k⟩ := exists_values Y a n b e h C c
  have (Z : Option C) := exists_pairing_of_test_points (J := L.toJets) (Λ := fun R i => {f | ∃ g ∈ Z.elim L.window (·.1.set), f ∈ Y R i g})
    (fun _ _ l i f ⟨g, m, k⟩ => ⟨g, m, a l i g k⟩) (fun R i f ⟨g, _, k⟩ => n R i g f k)
    (fun k R => (b k R).imp fun t b => b.mono fun i b f ⟨g, m, k⟩ => b g (by cases Z; exacts [m, Patch.subset _ m]) f k) (k Z)
  obtain ⟨_, p, b, r, -⟩ := this none
  choose s' _ q using fun k => p.exists_like (s := Function.extend Subtype.val (fun y => v (.inr k, y)) 0) (b (.inr k))
    (Subtype.forall'.2 fun y => by simpa [Subtype.val_injective.extend_apply] using r (.inr k) y)
  simp only [Subtype.forall', Subtype.val_injective.extend_apply] at q
  refine ⟨s', fun Z m => ?_⟩
  obtain ⟨𝔉, p, b, r, y⟩ := this (some ⟨Z, m⟩)
  exact ⟨𝔉, p, fun k => p.like_of_rel_test_points (b k) (Subtype.forall'.2 fun y => by have := r k y; cases k <;> simpa [only_apply, d, q] using this), y⟩

end

variable [Countable α] {Φ : α → (κ → L.Fun) → L.Fun} {A : α → σ → H → (κ → P → Cl) → P → Cl} {Ψ : α → (κ' → L.Fun) → L.Fun}
  {B : α → σ → H → (κ' → P → Cl) → P → Cl} {τ : κ' → σ → H → P → ℝ≥0}

variable (𝕜 A B τ) in
def _root_.SteinbergRankThree.Lam.Shadow.Solves (x : Shadow σ P H κ) : Prop := ∀ (F : Finset α) (R t), ∀ ε > 0, ∀ᶠ i in σ.𝒰, ∃ f' : κ' → P → Cl,
  (∀ k, f' k ∈ Sec 𝕜 (region P R) fun z => size ε i * τ k i (x.g i) z) ∧
    ∀ n ∈ F, ∀ z ∈ region P R, ‖B n i (x.g i) f' z - A n i (x.g i) (x.f i) z‖₊ ≤ size t i

theorem transfer_over (mA : ∀ n, L.Models (Φ n) (A n)) (mB : ∀ n, L.Models (Ψ n) (B n)) (w : ∀ k, IsWeight (ρ k)) (w' : ∀ k, IsWeight (τ k))
    (e : ∀ k, L.only .univ (s k) = s k) (l : ∀ k, L.LeOver 𝕜 (s k) (ρ k)) (h : ∀ᶠ x in L.shadow 𝕜 s ρ, x.Solves 𝕜' A B τ) :
    ∃ s' : κ' → L.Fun, (∀ k, L.only .univ (s' k) = s' k ∧ L.LeOver 𝕜' (s' k) (τ k)) ∧ ∀ n, Ψ n s' = Φ n s := by
  obtain ⟨E, mE, tE⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset α)
  obtain ⟨δ, mδ, pδ, tδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let Y (R : ℕ) (i g) := {f : κ ⊕ κ' → P → Cl | (∀ k, f (.inl k) ∈ Sec 𝕜 (region P R) (ρ k i g)) ∧
    (∀ k, f (.inr k) ∈ Sec 𝕜' (region P R) fun z => size (δ R) i * τ k i g z) ∧
    ∀ n ∈ E R, ∀ z ∈ region P R, ‖B n i g (f ∘ .inr) z - A n i g (f ∘ .inl) z‖₊ ≤ size (-R) i}
  choose C hC using fun n => exists_patches (((mA n).fine.and (mA n).like).and ((mB n).fine.and (mB n).like))
  choose D hD using fun k R => exists_patches (L.fine_weight (w' k) R)
  obtain ⟨s', r⟩ := exists_extension (𝕜 := 𝕜 ⊔ 𝕜') Y
    (fun R R' l i g f ⟨a, b, c⟩ => ⟨fun k => Sec_mono (region_mono l) (by simp) (a k), fun k => Sec_mono (region_mono l)
      (fun _ _ => by gcongr; exact mδ.antitone l) (b k), fun n m z r => (c n (mE l m) z (region_mono l r)).trans (by simpa)⟩)
    (fun R i g f m => Sum.rec (fun k => (m.1 k).1.mono le_sup_left) fun k => (m.2.1 k).1.mono le_sup_right)
    (by
      rintro (k | k) R
      · exact ((w k).eventually_le R L.bounded).exists.imp fun t l => l.mono fun i l g m f y z r => ((y.1 k).2 z r).trans (l g (subset_closure m) z r)
      · exact (((IsMetric.size (δ R)).toIsWeight.mul (w' k)).eventually_le R L.bounded).exists.imp fun t l => l.mono fun i l g m f y z r =>
          ((y.2.1 k).2 z r).trans (l g (subset_closure m) z r)) e
    (fun R => lies_of_shadow (Λ := fun i g => (· ∘ Sum.inl) '' Y R i g) w l <| by
      filter_upwards [h, L.shadow_obeys ..] with x h k
      filter_upwards [h (E R) R (-R) _ (pδ R), eventually_all.2 (k.2.2 · R)] with i ⟨f, h⟩ k using ⟨Sum.elim (x.f i) f, ⟨k, h⟩, rfl⟩)
    ((⋃ n, C n) ∪ ⋃ (k) (R), D k R)
    ((Set.countable_iUnion fun _ => Finset.countable_toSet _).union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Finset.countable_toSet _))
  have u (k) : L.only .univ (L.only .univ (s' k)) = L.only .univ (s' k) := by simp [only_only]
  refine ⟨fun k => L.only .univ (s' k), fun k => ⟨u k, .only (ρ := τ k) (.of_forall_pos fun ε p => .of_fine fun R => ?_) .univ (by simp)⟩,
    fun n => sub_eq_zero.1 (eq_zero_of_fine (by rw [map_sub, (mA n).in_label e, (mB n).in_label u]) ?_)⟩
  · filter_upwards [hD k R] with X ⟨Z, m, c, l⟩
    obtain ⟨_, q, a, b⟩ := r Z (.inr (Set.mem_iUnion₂.2 ⟨k, R, m⟩))
    obtain ⟨R', x, y⟩ := ((eventually_ge_atTop R).and (tδ.eventually_le_const p)).exists
    rw [← Set.inter_eq_left.2 l, ← only_only X.measurable Z.measurable, coe_only]
    refine ((a (.inr k)).isIn ((b R').mono fun f ⟨g, m, h⟩ => ?_)).left (L.off_cut _) (L.norm_cut _)
    exact Sec_mono (region_mono x) (fun z r => by grw [y, c _ g m r, c _ _ (l X.mem) r]) (h.2.1 k)
  · filter_upwards [hC n] with X ⟨Z, m, ⟨⟨c, d⟩, c', d'⟩, l⟩
    obtain ⟨_, q, a, b⟩ := r Z (.inl (Set.mem_iUnion.2 ⟨n, m⟩))
    suffices L.only Z.set (Ψ n s') = L.only Z.set (Φ n s) by
      rw [← Set.inter_eq_left.2 l, ← only_only X.measurable Z.measurable, map_sub, ← (mB n).map_only .univ, only_only Z.measurable .univ]; simp [this]
    refine DFunLike.ext' ((d' _ _ q (·.2 ∘ .inr) s' fun k => a (.inr k)).eq_of_null (d _ _ q (·.2 ∘ .inl) s fun k => a (.inl k)) fun R t => ?_)
    obtain ⟨R', x, y, v⟩ := ((eventually_ge_atTop R).and ((tE.eventually_ge_atTop {n}).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (-t)))).exists
    filter_upwards [b R'] with f ⟨g, m, h⟩ z r
    rw [← c g m, ← c' g m]; exact (h.2.2 n (by simpa using y) z (region_mono x r)).trans (size_mono (neg_le.1 v))

theorem transfer (mA : ∀ n, L.Models (Φ n) (A n)) (mB : ∀ n, L.Models (Ψ n) (B n)) (w : ∀ k, IsWeight (ρ k)) (w' : ∀ k, IsWeight (τ k))
    (l : ∀ k, L.Le (s k) (ρ k)) (h : ∀ᶠ 𝕜 in atTop, ∀ᶠ x in L.shadow 𝕜 s ρ, x.Solves 𝕜 A B τ) :
    ∃ s' : κ' → L.Fun, (∀ k, L.Le (s' k) (τ k)) ∧ ∀ n, Ψ n s' = Φ n s :=
  let ⟨𝕜, h, k⟩ := (h.and (eventually_all.2 fun k => (l k).eventually)).exists
  (transfer_over mA mB w w' (fun k => (l k).1) k h).imp fun _ h => ⟨fun k => ⟨(h.1 k).1, 𝕜, (h.1 k).2⟩, h.2⟩

theorem Le.split [Fintype κ'] {s : L.Fun} {ρ} {B : κ' → σ → (P → Cl) → P → Cl} (l : L.Le s ρ) (w : IsWeight ρ) (w' : ∀ k, IsWeight (τ k))
    (o : ∀ k, IsOper (B k)) (h : ∀ᶠ 𝕜 in atTop, ∀ R t, ∀ ε > 0, ∃ R', ∀ g ∈ L.window, ∀ᶠ i in σ.𝒰,
      ∀ f ∈ Sec 𝕜 (region P R') (ρ i g), ∃ f' : κ' → P → Cl, (∀ k, f' k ∈ Sec 𝕜 (region P R) fun z => size ε i * τ k i g z) ∧
        ∀ z ∈ region P R, ‖∑ k, B k i (f' k) z - f z‖₊ ≤ size t i) :
    ∃ s' : κ' → L.Fun, (∀ k, L.Le (s' k) (τ k)) ∧ ∑ k, L.app (B k) (s' k) = s := by
  refine (transfer (α := Unit) (s := fun _ => s) (fun _ => .var ()) (fun _ => .sum (F := .univ) fun k _ => (Models.var k).app (o k)) (fun _ => w) w' (fun _ => l)
    (h.mono fun 𝕜 h => (L.shadow_obeys ..).mono fun x k _ R t ε p => ?_)).imp fun _ h => ⟨h.1, h.2 ()⟩
  obtain ⟨R', h⟩ := h R t ε p
  have := ((w.step R').prodMk (IsStep.pi fun k => (w' k).step R)).uniform L.bounded subset_closure (fun i g g' e h f m => by
    refine (h f (Sec_mono le_rfl (fun z r => ge_of_eq congr(($e).1 i ⟨z, r⟩)) m)).imp fun f' h => ⟨fun k => ?_, h.2⟩
    exact Sec_mono le_rfl (fun z r => by rw [show τ k i g z = τ k i g' z from congr(($e).2 k i ⟨z, r⟩)]) (h.1 k)) h
  filter_upwards [this, k.2.2 () R'] with i h m using (h _ (k.1 i) _ m).imp fun _ h => ⟨h.1, fun _ _ => by simpa using h.2⟩

end Cuts

end SteinbergRankThree.Lam
