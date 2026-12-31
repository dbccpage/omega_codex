import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.InvariantDeficiency

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E₀ E E' : Stage F} (K : Rounding F.first) (Δ : Deform F)
  (g : Point) (ω : ℝ) (k : ℕ) (c₀ : Lat.Copy E₀ E) {τ : ℝ} {V : ℕ → (K.on E).Part}

def corner (n : ι) : Shifted (E.M n) 0 := c₀.hom (.central _ 0 1)

theorem isLike_corner : IsLike E₀ (corner c₀) :=
  have one n a : (Shifted.central (E₀.M n) 0 1).app a a = .id := congrArg ModuleCat.Hom.hom ((E₀.M n).act_one a)
  .copy c₀ ⟨fun n a _ v => by rw [one]; rfl, fun n a _ => by rw [breadth, one, LinearMap.range_id]; rfl⟩

theorem whole_copy [∀ E, Δ.Fits (K.family E)] {c : Lat.Copy E E'} (prep : c.IsPrepared) {I} (h : (K.family E).Def g I) (u) :
    whole Δ (K.family E') g u ((copy K c).map g I) ≤ whole Δ (K.family E) g u I := by
  rw [whole_eq, whole_eq, φ_bot h.has, φ_bot (𝒟 := K.family E') h.has]
  exact sub_le_sub (sub_le_sub_right ((maps K c).φ_le (prep.pow _) Δ h) _) (congrArg _ ((maps K c).len_map h)).ge

def polygon (V : ℕ → (K.on E).Part) : ℝ := ∑ j ∈ range k, whole Δ (K.family E) g ((steep d)⁻¹ + j * ω) (V j)

def Inside (V : ℕ → (K.on E).Part) : Prop := ∀ j < k, (K.family E).Def g (V j) ∧ Sits g (V j) (crown K (corner c₀))

structure Optimal (V : ℕ → (K.on E).Part) (τ : ℝ) : Prop where
  inside : Inside K g k c₀ V
  le ⦃E' : Stage F⦄ (c : Lat.Copy E₀ E') ⦃U : ℕ → (K.on E').Part⦄ : Inside K g k c U → polygon K Δ g ω k V ≤ polygon K Δ g ω k U + τ

variable {K Δ g ω k c₀}

namespace Optimal

variable [fits : ∀ E, Δ.Fits (K.family E)] (h : Optimal K Δ g ω k c₀ V τ)
include h

omit fits in
theorem best {j} (l : j < k) : Best Δ (K.family E) g ((steep d)⁻¹ + j * ω) (crown K (corner c₀)) (V j) τ := ⟨(h.1 j l).1, (h.1 j l).2, fun N n s => by
  have := sub_le_iff_le_add'.2 (h.2 c₀ (U := fun i => if i = j then N else V i) fun i l => by dsimp only; split; exacts [⟨n, s⟩, h.1 i l])
  rw [polygon, polygon, ← sum_sub_distrib, sum_eq_single_of_mem j (mem_range.2 l) fun i _ e => by rw [ite_eq_right e, sub_self], ite_eq_left rfl, whole, whole] at this
  linarith⟩

theorem copy {c : Lat.Copy E E'} (prep : c.IsPrepared) {U : ℕ → (K.on E').Part} (a : ∀ j < k, Copies c g (V j) (U j)) : Optimal K Δ g ω k (c₀.trans c) U τ := by
  refine ⟨fun j l => ⟨(a j l).2, (a j l).sits_of (copies_crown c _ (a j l).1.has) (h.1 j l).2⟩, fun _ c' _ i => le_trans (sum_le_sum fun j m => ?_) (h.2 c' i)⟩
  replace a := a j (mem_range.1 m)
  rw [whole, ← value_congr₂ Δ ((First.copy K c).isDef a.1) a.2 a.agree.1 a.agree.2]; exact whole_copy K Δ g prep a.1 _

theorem isLowInEveryCopy_of_lt {j} (l : j < k) : IsLowInEveryCopy K Δ g ((steep d)⁻¹ + j * ω) (V j) τ := fun _ c prep => by
  choose! U a using fun j l => exists_copies c (h.1 j l).1
  exact ⟨_, a j l, ((h.copy prep a).best l).lows⟩

end Optimal

theorem exists_optimal {𝓢 : Profiles} {Δ : 𝓢.Ψ → Deform F} [∀ ψ E, (Δ ψ).Fits (K.family E)] {q β} (slice : 𝓢.Slice (1 / 2) q) (pos : 0 < τ) (βp : 0 < β)
    (total : k * ω = steep d - (steep d)⁻¹) (concave : ∀ ⦃E I⦄, (K.family E).Def g I → ∀ u, 𝓢.Concave fun ψ => whole (Δ ψ) (K.family E) g u I)
    {G : ∀ {E}, Lat.Copy E₀ E → (ℕ → (K.on E).Part) → Prop}
    (dense : ∀ ψ E (c : Lat.Copy E₀ E), ∀ τ > 0, ∃ V, G c V ∧ ∀ j < k, Best (Δ ψ) (K.family E) g ((steep d)⁻¹ + j * ω) (crown K (corner c)) (V j) τ) :
    ∃ (E : _) (c : Lat.Copy E₀ E) (V : _), G c V ∧ 𝓢.Slice β fun ψ => q ψ ∧ Optimal K (Δ ψ) g ω k c V τ := by
  let C := Σ (E : _) (c : Lat.Copy E₀ E), {V // G c V ∧ Inside K g k c V}
  have : Nonempty C :=
    let ⟨_, _, _, ⟨ψ, _⟩, _⟩ := slice
    let ⟨V, a, b⟩ := dense ψ _ (.refl E₀) 1 one_pos
    ⟨_, _, V, a, fun j l => ⟨(b j l).1, (b j l).2⟩⟩
  obtain ⟨m, -, size⟩ := exists_part_le K
  obtain ⟨⟨E, c, V, good, inside⟩, s⟩ := slice.best (v := fun (x : C) ψ => polygon K (Δ ψ) g ω k x.2.2.1)
    (fun x => .sum _ fun j i => concave (x.2.2.2.2 j (mem_range.1 i)).1 _) (fun x ψ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j i =>
      have a := x.2.2.2.2 j (mem_range.1 i)
      (abs_whole_le K a.1 a.2 (slope_mem total (mem_range.1 i).le)).trans (mul_le_mul_of_nonneg_left (size (isLike_corner _) g) (steep_pos d).le))) (half_pos pos) βp
  obtain ⟨t, p, small⟩ := exists_pos_mul_lt (half_pos pos) k
  refine ⟨E, c, V, good, s.mono fun ψ h => ⟨h.1, inside, fun E' c' U i => ?_⟩⟩
  obtain ⟨V', a, b⟩ := dense ψ E' c' t p
  have x : polygon K (Δ ψ) g ω k V' ≤ _ := sum_le_sum fun j m =>
    (sub_le_sub_right ((b j (mem_range.1 m)).3 (i j (mem_range.1 m)).1 (i j (mem_range.1 m)).2) _).trans_eq (add_sub_right_comm ..)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at x
  linarith [show polygon K (Δ ψ) g ω k V ≤ polygon K (Δ ψ) g ω k V' + _ from h.2 ⟨E', c', V', a, fun j l => ⟨(b j l).1, (b j l).2⟩⟩,
    show _ ≤ polygon K (Δ ψ) g ω k U + _ from x]

end FormsAsCovers.Summit.Products.First
