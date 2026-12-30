import Gln.GaussianModel.TensorProducts.Hodge.MildData
import Gln.GaussianModel.TensorProducts.Hodge.Excess
import Gln.GaussianModel.TensorProducts.Hodge.Horocycle

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real Filter Theory Finset

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Fintype J] {R : ι → ℝ} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {ρ : ℝ} {N q C : ℕ}
  {β : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {𝒯 : Theory R P} {S : ι → Set P} {u V : ι → P → ℝ}

theorem below_indicator (h : (bare R fun i => 𝒯.good i ∩ S i).Below u V) : 𝒯.Below (fun i => (S i).indicator (u i)) V := by
  obtain ⟨Q, δ, a, b, l⟩ := h
  refine ⟨_, _, a.abs, b.abs, fun i p m => ?_⟩
  have := majorant_pos p
  by_cases k : p ∈ S i
  · simp only [Set.indicator_of_mem k]; exact (l i p ⟨m, k⟩).trans (by gcongr <;> exact le_abs_self _)
  simp only [Set.indicator_of_notMem k, abs_zero]; positivity

omit [Fintype J] in
theorem exists_union {U : J → ι → P → ℝ} {X : ι → Loc P} (h : ∀ j, 𝒯.Slim (U j) ∧ 𝒯.NullOff S fun i => cut (U j i) * X i) (s : Finset J) :
    ∃ b, 𝒯.Slim b ∧ (𝒯.NullOff S fun i => cut (b i) * X i) ∧ ∀ j ∈ s, U j ≤ b := by
  induction s using cons_induction with
  | empty => exact ⟨_, .zero, .congr .zero (by simp), by simp⟩
  | cons j s _ ih => ?_
  obtain ⟨b, slim, off, l⟩ := ih
  refine ⟨_, (h j).1.max slim, (((h j).2.add off).sub ((h j).2.mul (.cut slim))).congr fun i => ?_,
    forall_mem_cons .. |>.2 ⟨le_sup_left, fun k m => (l k m).trans le_sup_right⟩⟩
  ext p t
  simp only [cut, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, lt_max_iff]
  by_cases x : t < U j i p <;> by_cases y : t < b i p <;> simp [x, y]

namespace Mild
variable [Nonempty I] {f : Fixed P F β ρ N q C} {α : J → ℝ} (m : Mild R f α) {χ : J → ι → ℝ → ℂ} (pr : ∀ j, IsProfile R (fun _ => α j) (χ j))

theorem fits (low : ∀ᶠ B in wide R, ∀ k i, ∀ p ∈ places P N q C R i ∩ S i, ∃ σ, Reaches (B i) (chain k p) σ) :
    ∀ᶠ M in wide R, ∀ {e : I → ι → ℝ}, (∀ k, Width R (e k)) → ∀ᶠ Q in wide R, ∀ {D : I → Bool → Datum P ι} {H},
      (∀ k, IsPair R (chain k) M (e k) Q (D k false) (D k true)) → IsHodge R (places P N q C R) M D H → ∀ᶠ L in wide R, ∀ {𝒮 : Theory R P} {Ω : ι → P → ℝ},
        𝒮.good = places P N q C R → 𝒮.hodge = H → (𝒮.HasVerticalGraphs fun i => log (big (L i))) → (𝒮.Vertical fun i => (S i)ᶜ.indicator majorant) →
        (∃ Q : ι → ℝ, Bounded R Q ∧ ∀ j i, ∀ p ∈ places P N q C R i, p ∈ core F ρ (R i) (α j) → Ω i p < strip ρ (α j) p / 2 →
          |top m.L i p| ≤ 2 * (4 * log (big (m.L i)) + 5) * (strip ρ (α j) p / 2) ∧ |𝒮.roof i p| ≤ Q i * (strip ρ (α j) p / 2)) →
        (m.seed pr).Fits 𝒮 (top L) Ω := by
  have := Factors.neZero P
  obtain ⟨B, bB, -, low⟩ := exists_wide low
  have d₀ (k) := m.hodge.datum k ()
  filter_upwards [eventually_all.2 fun k => (d₀ k).excess (m.clears k) bB, eventually_all.2 fun k => (d₀ k).eventually_x_le_of_isDatum,
    eventually_all.2 fun k => wide_clears (n k) m.bB, wide_bounded, wide_ge (.const 1)] with M excess later clears bM one e we
  obtain ⟨Q₀, bQ, q1, V⟩ := exists_wide (eventually_all.2 fun j => eventually_all.2 fun k =>
    vanishes (P := P) (α := fun _ => α j) (f.vector k) f.pos f.small (.const _) m.bB (we k).symm (.of_one_le bM one))
  filter_upwards [wide_ge (bQ.add (.const 1))] with Q lQ D H pair d
  choose U c mem size bc lower upper using fun k => excess k (pair k)
  choose v hv lower using fun k => @lower k (bare R fun i => places P N q C R i ∩ S i)
    ⟨obeying (𝒯 := bare R _) (fun i => Set.inter_subset_left.trans (places_le i)) k, bB, low k⟩
  choose w hw upper using fun j k => upper k (tubed (𝒯 := m.theory) places_le ((m.cycles j).killed k).weighs)
  let side (L) := plain R (places P N q C R) (fun i p => m.H i p + H i p) L
  have cvx (L) : (side L).Cvx fun i p => m.H i p + H i p := m.hodge.cvx.add d.cvx
  have g₀ (L) : (side L).Good m.H := m.hodge.cvx.good_of_add d.cvx (cvx L).good_hodge
  have g₁ (L) : (side L).Good H := ((cvx L).good_hodge.sub (g₀ L)).congr fun _ _ _ => add_sub_cancel_left ..
  have le₀ : m.theory.TheoryLe (side m.L) := ⟨fun _ => subset_rfl, .refl, g₀ _⟩
  have early (j k b i p) (mem : p ∈ places P N q C R i) := (m.le j k i p mem).trans (later k (d.datum k b) i p (by simpa using z_of_over mem))
  choose A a b κ mA sA bκ ga gb z up idle using fun j => d.splits (𝒯 := side m.L) places_le (g₁ _) clears (fun k => (((m.cycles j).killed k).le le₀).weighs) (early j)
  have unit (𝒯 : Theory R P) : 𝒯.Actual fun i p => ∑ k, U k i p := .sum fun k _ => .unit (mem k) (size k)
  obtain ⟨δ, bδ, near⟩ : ∃ δ, (bare R (places P N q C R)).IsNegligibleAtGoodPlaces δ ∧ ∀ i p, H i p - m.H i p - ∑ k, U k i p =
      ∑ k, ((D k false).value (chain k) i p + (D k true).value (chain k) i p - (m.D k).value (chain k) i p - U k i p) + δ i p :=
    ⟨_, m.hodge.near.sub d.near, fun i p => by simp only [Fintype.sum_bool, Fintype.sum_unique, sum_add_distrib, sum_sub_distrib]; ring⟩
  have small (S : ι → Set P) : Upright (bare R fun i => places P N q C R i ∩ S i) δ := (Upright.upright_of_idle bδ).shrink fun _ => Set.inter_subset_left
  have neg := ((Upright.sum hv).add (small _)).abs.of_le (u := fun i p => min (H i p - m.H i p - ∑ k, U k i p) 0) fun i p mem => by
    have l := sum_le_sum fun k (_ : k ∈ univ) => lower k i p mem
    rw [abs_of_nonpos (min_le_right ..), neg_le, near]
    exact le_min ((neg_abs_le _).trans (by linarith)) (neg_nonpos.2 (abs_nonneg _))
  filter_upwards [neg.out, eventually_all.2 (up · |>.out), eventually_all.2 fun j => ((Upright.sum (hw j)).add (small _)).out, plain_le (cvx m.L) m.bL,
    eventually_all.2 fun k => (pair k).second.ready (obeying (𝒯 := m.theory) places_le k), wide_bounded] with L neg up rest le ready bL
  rintro ⟨_, _, r⟩ Ω rfl rfl roofed out deep
  refine ⟨rfl, le.roof, roofed.vertical, deep, fun j => ⟨A j, a j, b j, κ j, mA j, sA j, bκ j, (ga j).le le, (gb j).le le, z j,
    .trans (below_indicator (up j)) roofed.vertical, .below_of_isNegligibleAtGoodPlaces (idle j)⟩, _, fun i => ?_, (unit m.theory).size, ?_, fun j => ?_⟩
  · simpa only [sum_fn] using sum_mem fun k (_ : k ∈ univ) => mem k i
  · obtain ⟨K, bK, l⟩ := (d.size.sub m.hodge.size).sub (unit m.theory).size
    refine ((Below.trans (below_indicator neg) roofed.vertical).abs.add (out.const_mul bK)).of_le fun i p _ => ?_
    by_cases k : p ∈ S i
    · simp [k]
    simpa [k] using abs_min_le_max_abs_abs.trans (max_le ((l i).abs_le p) ((abs_zero.trans_le (abs_nonneg _)).trans ((l i).abs_le p)))
  obtain ⟨K, ε, bK, bε, l⟩ := (rest j).trans (roofed.vertical.shrink fun _ => Set.inter_subset_left)
  have cy := m.cycles j
  have killed (k) := (cy.killed k).le (le₀.trans le)
  obtain ⟨b, slim, ⟨Y, lives, null⟩, above⟩ := exists_union (𝒯 := side L) (S := discarded Q₀) (X := fun i => cut ((m.seed pr).ϑ j i) * (m.seed pr).X j i) (fun k =>
    (V j k (𝒯 := side L) (fun i => (inv_le_one_of_one_le₀ ((one i).trans ((pair k).le_ratio i))).trans (one i)) places_le
      (ready k rfl (plain_roofed places_le bL) (d.good (𝒯 := side L) places_le (g₁ L) k true) bQ fun i => ⟨one_pos.trans_le (q1 i), lQ i⟩) (killed k).weighs
      (early j k true) (cy.slim.le (le₀.trans le))).imp_right fun off => by
        obtain ⟨Z, tame, e⟩ := exists_rest killed k
        have label := (cy.label (pr j)).le (le₀.trans le)
        exact (((off.mul tame).mul label.tame).mul (.cut label.slim)).congr fun i => by simp only [seed, cycleAt, e]; ring) univ
  obtain ⟨T, bT, t1, l₁, l₂, l₃⟩ := exists_wide ((wide_ge bQ).and ((wide_ge bK).and (wide_ge (Bounded.sum (s := univ) fun k _ => (bc k).abs))))
  refine ⟨b, Y, T, _, bT, fun i => one_pos.trans_le (t1 i), bε.abs, slim, fun i p mem tube => ?_,
    lives.mono fun i _ _ => .imp fun _ h => ⟨h.1, h.2.1.trans (l₁ i), h.2.2⟩, null⟩
  have pos := mul_nonneg (abs_nonneg (ε i)) (majorant_pos p).le
  obtain lt | lt := le_or_gt (strip ρ (α j) p / 2) (b i p)
  · exact min_le_of_left_le (lt.trans (le_add_of_nonneg_right pos))
  refine min_le_of_right_le (sub_le_iff_le_add.2 ((div_le_iff₀ (one_pos.trans_le (t1 i))).2 ((near i p).trans_le ?_)))
  have each (k) (_ : k ∈ univ) := (upper j k i p ⟨mem, tube⟩).trans (c := |c k i| * b i p + w j k i p) <| by
    obtain ⟨K, -, k1, tidy⟩ := (d.datum k true).stop.clean
    have z : (chain k p).z = 0 := by simpa using z_of_over mem
    refine add_le_add_left (mul_le_mul (le_abs_self _) ((min_le_iff.1 (above k (mem_univ k) i p)).resolve_left lt.not_ge) ?_ (abs_nonneg _)) _
    exact sub_nonneg.2 (Tidy.after_anti (tidy i p z) z (inv_pos.2 (one_pos.trans_le (k1 i))) ((we k).symm.pos i)
      ((inv_le_one_of_one_le₀ ((one i).trans ((pair k).le_ratio i))).trans (one i)))
  have total := sum_le_sum each
  rw [sum_add_distrib, ← sum_mul] at total
  have := le_of_abs_le (l i p ⟨mem, tube⟩)
  beta_reduce at this ⊢
  linarith [mul_le_mul_of_nonneg_right (l₃ i) (slim.nonneg i p mem), mul_le_mul_of_nonneg_right (l₂ i) (abs_nonneg (r i p)),
    mul_le_mul_of_nonneg_right (t1 i) pos, mul_le_mul_of_nonneg_right (le_abs_self (ε i)) (majorant_pos p).le]

end Mild

end GaussianTensorProducts.Hodge
