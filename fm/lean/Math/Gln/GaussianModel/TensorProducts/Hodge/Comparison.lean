import Gln.GaussianModel.TensorProducts.Hodge.Annihilation
import Gln.GaussianModel.TensorProducts.Base.Label
import Gln.GaussianModel.TensorProducts.Polarisation.Defs

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real Filter Theory Finset

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Fintype J] {R B Q L L' α : ι → ℝ} {𝒯 𝒮 : Theory R P} {G : ι → Set P} {H : ι → P → ℝ}
  {x E : I → ι → P → ℝ} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {ρ : ℝ} {N : ℕ} {D : I → J → Datum P ι}

variable (R) in
abbrev bare (G : ι → Set P) : Theory R P := ⟨G, fun _ _ => 0, fun _ _ => 0⟩

variable (R) in
abbrev plain (G : ι → Set P) (H : ι → P → ℝ) (L : ι → ℝ) : Theory R P := ⟨G, H, top L⟩

structure IsHodge (R : ι → ℝ) (G : ι → Set P) (Q : ι → ℝ) (D : I → J → Datum P ι) (H : ι → P → ℝ) : Prop where
  datum (k j) : IsDatum R (chain k) Q (D k j)
  convex (i) : IsConvex (H i)
  size : BoundedSize R H
  near : (bare R G).Near (fun i p => ∑ k, ∑ j, (D k j).value (chain k) i p) H

omit [Fintype J] in
theorem convex_sum₂ {u : J → ι → P → ℝ} (h : ∀ j, 𝒯.Cvx (u j)) (s : Finset J) : 𝒯.Cvx fun i p => ∑ j ∈ s, u j i p := by
  induction s using cons_induction with
  | empty => exact ⟨_, fun _ => .zero, NegligibleSize.zero.boundedSize, .refl⟩
  | cons j s _ ih => simpa using (h j).add ih

theorem good_of_sum {u : J → ι → P → ℝ} (h : ∀ j, 𝒯.Cvx (u j)) (g : 𝒯.Good fun i p => ∑ j, u j i p) (j) : 𝒯.Good (u j) := by
  classical exact (h j).good_of_add (convex_sum₂ h (univ.erase j)) (by simpa)

theorem bounded_top (b : Bounded R L) : Bounded R fun i => exp (log (big (L i))) := by simpa [exp_log (big_pos _)] using b.big

theorem wide_log {a : ι → ℝ} (b : Bounded R fun i => exp (a i)) : ∀ᶠ L in wide R, ∀ i, a i ≤ log (big (L i)) := (wide_ge b).mono fun _ l i => le_log_big (l i)

theorem wide_strip (b : Bounded R fun i => exp |α i|) (c : ℝ) : ∀ᶠ L in wide R, ∀ i, |α i| + c ≤ log (big (L i)) :=
  wide_log (by simpa only [exp_add] using b.mul (.const _))

theorem wide_top (b : Bounded R L) : ∀ᶠ L' in wide R, ∀ 𝒯 : Theory R P, 𝒯.Below (top L) (top L') :=
  (wide_log (bounded_top b)).mono fun _ l _ => .of_le .refl fun i p _ => (abs_of_nonneg (top_nonneg i p)).trans_le (baseUpperBound_mono (log_big_nonneg _) (l i) p)

theorem IsHodge.cvx (h : IsHodge R G Q D H) : 𝒯.Cvx H := ⟨H, h.convex, h.size, .refl⟩

theorem plain_le (h : (bare R G).Cvx H) (b : Bounded R L) : ∀ᶠ L' in wide R, (plain R G H L).TheoryLe (plain R G H L') :=
  (wide_top b).mono fun L' l => ⟨fun _ => subset_rfl, l _, Cvx.good_hodge (𝒯 := plain R G H L') h⟩

theorem plain_roofed (g : ∀ i, G i ⊆ placesOver {q | ¬q ∣ 6 * N}) (b : Bounded R L) : (plain R G H L).HasVerticalGraphs fun i => log (big (L i)) :=
  ⟨fun i _ m => z_of_over (g i m), fun _ => log_big_nonneg _, bounded_top b, .refl⟩

theorem exists_hodge (g : ∀ i, G i ⊆ placesOver {q | ¬q ∣ 6 * N}) (d : ∀ k j, IsDatum R (chain k) Q (D k j)) : ∃ H, IsHodge R G Q D H :=
  have := Factors.neZero P
  (convex_sum₂ (fun k => convex_sum₂ (fun j => (d k j).cvx (obeying (𝒯 := bare R G) g k).sharp) univ) univ).imp fun _ h => ⟨d, h.1, h.2.1, h.2.2⟩

theorem IsHodge.good (h : IsHodge R 𝒯.good Q D H) (g : ∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) (a : 𝒯.Good H) (k j) : 𝒯.Good ((D k j).value (chain k)) :=
  have := Factors.neZero P
  have c (k j) := (h.datum k j).cvx (obeying g k).sharp
  good_of_sum (c k) (good_of_sum (fun k => convex_sum₂ (c k) univ) (a.near h.near) k) j

theorem tubed (g : ∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) {k x E}
    (w : 𝒯.Weighs (fun _ => chain k) B α x E fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i)) :
    LiesInTubes (bare R fun i => 𝒯.good i ∩ core F ρ (R i) (α i)) (chain k) B :=
  ⟨obeying (𝒯 := bare R _) (fun i => Set.inter_subset_left.trans (g i)) k, w.bounded, fun _ _ m => (w.mem_tube m.1 (m.2 k)).imp fun _ => And.right⟩

def Splits (𝒯 : Theory R P) (S : ι → Set P) (y : J → ι → P → ℝ) (H : ι → P → ℝ) : Prop :=
  ∃ (F u v : ι → P → ℝ) (c : J → ι → ℝ), (∀ i, F i ∈ units P) ∧ BoundedSize R F ∧ (∀ k, Bounded R (c k)) ∧ 𝒯.Good u ∧ 𝒯.Good v ∧
    (∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p ∧ 0 ≤ v i p) ∧ Upright (bare R fun i => 𝒯.good i ∩ S i) (fun i p => u i p + v i p) ∧
    𝒯.IsNegligibleAtGoodPlaces fun i p => H i p - F i p - ∑ k, c k i * y k i p - u i p + v i p

variable (R B x) in
abbrev annihilatingDivisors (a : I × Bool) : ι → P → ℝ := killer R B (chain a.1) (x a.1) a.2

theorem IsHodge.splits (h : IsHodge R 𝒯.good Q D H) (g : ∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) (good : 𝒯.Good H) (clears : ∀ k, Clears (n k) R B Q)
    (w : ∀ k, 𝒯.Weighs (fun _ => chain k) B α (x k) (E k) fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i))
    (le : ∀ k j i, ∀ p ∈ 𝒯.good i, x k i p ≤ (D k j).x i p) : Splits 𝒯 (fun i => core F ρ (R i) (α i)) (annihilatingDivisors R B x) H := by
  have := Factors.neZero P
  have d := h.datum
  have o := obeying g
  refine ⟨fun i p => ∑ k, ∑ j, (D k j).unit (chain k) i p,
    fun i p => ∑ k, ∑ j, (D k j).mass (n k) i * (annihilatingDivisors R B x (k, true) i p - after (chain k p) ((D k j).x i p) ((D k j).W i)),
    fun i p => ∑ k, ∑ j, (D k j).K i * ((D k j).x i p - x k i p), fun a i => -∑ j, bif a.2 then (D a.1 j).mass (n a.1) i else (D a.1 j).K i,
    fun i => ?_, ?_, fun ⟨k, b⟩ => .neg (.sum fun j _ => by cases b; exacts [(d k j).bK, (d k j).bounded_mass]),
    .sum fun k _ => .sum fun j _ => .const_mul ((good_killer (w k).ends true).sub ?_) (d k j).bounded_mass,
    .sum fun k _ => .sum fun j _ => (((d k j).good (o k).sharp (h.good g good k j)).sub (w k).isCut.good).const_mul (d k j).bK,
    fun i p m => ⟨sum_nonneg fun k _ => sum_nonneg fun j _ => mul_nonneg ((d k j).mass_pos i).le ?_,
      sum_nonneg fun k _ => sum_nonneg fun j _ => mul_nonneg ((d k j).nonneg i) (sub_nonneg.2 (le k j i p m))⟩, ?_, .congr h.near.symm fun i p _ => ?_⟩
  · simpa only [sum_fn] using sum_mem fun k (_ : k ∈ univ) => sum_mem fun j (_ : j ∈ univ) => (d k j).unit_mem i
  · exact (Actual.sum (𝒯 := 𝒯) fun k _ => .sum fun j _ => .unit (d k j).unit_mem (d k j).unit_size).size
  · exact (((Actual.unit (fun _ => (chains P k).unit _) ((d k j).width.size (d k j).stop.chains)).good.sub
      ((d k j).good_before (o k).sharp (h.good g good k j))).const_mul ((d k j).width.inv.pow (n k))).congr fun _ _ _ => by rw [inv_pow]; rfl
  · obtain ⟨K, -, one, tidy⟩ := (d k j).stop.clean
    have t : Tidy _ _ _ := tidy i p ((o k).z m)
    have r := inv_pos.2 (one_pos.trans_le (one i))
    have pos := (width_clear (m := n k) (w k).bounded).pos i
    exact sub_nonneg.2 ((t.after_anti ((o k).z m) r pos ((clears k).mono (d k j).wide i)).trans (sub_nonneg.1 (t.after_sub ((o k).z m) r pos (le k j i p m)).1))
  · have t (k) := tubed g (w k)
    have r (k) : Round (bare R fun i => 𝒯.good i ∩ core F ρ (R i) (α i)) (chain k) (x k) := .of (t k).width (t k).width fun i p m => by
      obtain ⟨σ, l, s⟩ := (w k).mem_tube m.1 (m.2 k)
      exact ((w k).eq i p m.1 σ l s).1 ▸ ⟨s.thick.mono le_rfl (sub_le_self _ s.dwell_pos.le), s.tidy⟩
    exact .add (.sum fun k => .sum fun j => ((t k).wide (d k j) (clears k) (r k) (width_clear (w k).bounded) (fun _ => le_rfl)
      ((clears k).mono (d k j).wide)).const_mul (d k j).bounded_mass)
      (.sum fun k => .sum fun j => ((t k).gap ((t k).round (d k j) (clears k)) (r k)).const_mul (d k j).bK)
  have e := sum_congr rfl fun k (_ : k ∈ univ) => sum_congr rfl fun j (_ : j ∈ univ) => (d k j).error_eq (y := x k) (w := fun i => big (R i) * scale (n k) (B i)) i p
  simp only [Datum.error, sum_add_distrib, sum_sub_distrib] at e
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cond, annihilatingDivisors, killer, neg_mul, sum_mul, sum_add_distrib, sum_neg_distrib]
  linarith

def cycleAt (ρ a : ℝ) (χ : ℝ → ℂ) (X : Loc P) : Loc P := cut (fun p => strip ρ a p / 2) * (lab (fun p => χ (spot a p)) * X)

variable (R F ρ α x E) in
abbrev product (i : ι) : Loc P := ∏ k, test (n k) (cuspLabel F ρ (R i) (α i) k) (x k i) (E k i)

structure Cycles (𝒯 : Theory R P) (F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ) (ρ : ℝ) (B α : ι → ℝ) (x E : I → ι → P → ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1 / 8
  killed (k) : Killed 𝒯 F ρ B α k (x k) (E k)
  slim : 𝒯.Slim fun i => strip ρ (α i)
  label {χ} : IsProfile R α χ → 𝒯.Label (fun i p => strip ρ (α i) p / 2) fun i p => χ i (spot (α i) p)
  hodge : ∃ v, 𝒯.Good v ∧ 𝒯.Vertical v ∧
    𝒯.Null fun i => cut (fun p => strip ρ (α i) p / 2) * product R α x E F ρ i * (dv (𝒯.hodge i) - dv (v i))

theorem isProduct (h : ∀ k, Killed 𝒯 F ρ B α k (x k) (E k)) : 𝒯.IsProduct F ρ α (product R α x E F ρ) := ⟨fun _ => B, x, E, fun k => (h k).weighs, rfl⟩

theorem exists_rest (h : ∀ k, Killed 𝒯 F ρ B α k (x k) (E k)) (k) :
    ∃ Y, 𝒯.Tame Y ∧ ∀ i, product R α x E F ρ i = test (n k) (cuspLabel F ρ (R i) (α i) k) (x k i) (E k i) * Y i := by
  classical exact ⟨_, .prod fun k _ => ((h k).weighs.label.lives_test (h k).weighs.isCut.good (n k)).tame, fun i => (mul_prod_erase _ _ (mem_univ k)).symm⟩

theorem kills (h : ∀ k, Killed 𝒯 F ρ B α k (x k) (E k)) (a) :
    𝒯.Null fun i => cut (fun p => strip ρ (α i) p / 2) * product R α x E F ρ i * dv (annihilatingDivisors R B x a i) :=
  let ⟨_, t, e⟩ := exists_rest h a.1; (((h a.1).kills a.2).mul t).congr fun i => by rw [e]; ring

theorem Splits.cycles (s : Splits 𝒯 (fun i => core F ρ (R i) (α i)) (annihilatingDivisors R B x) H) (h : ∀ k, Killed 𝒯 F ρ B α k (x k) (E k))
    (g : ∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * N}) (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (b : Bounded R fun i => exp |α i|) :
    ∀ᶠ L in wide R, ∀ {𝒮}, 𝒯.TheoryLe 𝒮 → 𝒮.hodge = H → (𝒮.HasVerticalGraphs fun i => log (big (L i))) → Cycles 𝒮 F ρ B α x E := by
  obtain ⟨U, u, v, c, mem, size, bc, gu, gv, z, up, idle⟩ := s
  obtain ⟨L₀, l, bL, label⟩ := exists_label_strip P b
  filter_upwards [up.out, wide_log bL, wide_strip b (2 * ρ)] with L ⟨Q, δ, bQ, bδ, below⟩ l₀ l₁ 𝒮 le e roofed
  replace h (k) := (h k).le le
  have slim := roofed.slim_strip_of_le r l₁
  have half := (under r r' slim).slim
  refine ⟨r, r', h, slim, fun pr => (label (roofed.lower (fun i => le_trans (by positivity) (l i)) l₀) (fun i p m => ?_) r r' pr).mono half (.const 2⁻¹)
    fun _ _ _ => (div_eq_inv_mul ..).le, ?_⟩
  · obtain ⟨q, out, pr, pos⟩ := g i (le.good i m)
    exact ⟨q, pr.five_le_of_ne_two_of_ne_three (by rintro rfl; exact out (by omega)) (by rintro rfl; exact out (by omega)), pr, pos⟩
  have small : 𝒮.IsNegligibleAtGoodPlaces fun i p => δ i * majorant p := (BoundedSize.negligible_mul ⟨_, .const 1, fun _ => sizeLE_majorant⟩ bδ).on _
  have ceil := Slim.abs ((roofed.slim_ceilingFunction.good.const_mul bQ).add (.good_of_isNegligibleAtGoodPlaces small)) ((roofed.slim_ceilingFunction.vertical.const_mul bQ).add (.below_of_isNegligibleAtGoodPlaces small))
  have lives := (Lives.cut half).mul (isProduct h).lives
  have clip {w : ι → P → ℝ} (gw : 𝒮.Good w) (k : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ w i p ∧ w i p ≤ u i p + v i p) :
      ∃ w', 𝒮.Slim w' ∧ 𝒮.Null fun i => cut (fun p => strip ρ (α i) p / 2) * product R α x E F ρ i * dv fun p => w i p - w' i p := by
    have s := ceil.min_good gw fun i p m => (k i p (le.good i m)).1
    refine ⟨_, s, (lives.mul (.dv (gw.sub s.good) (by simp))).null fun i p m ⟨⟨pos, core⟩, ne⟩ => ne (sub_eq_zero.2 (min_eq_right ?_).symm)⟩
    have := le_of_abs_le (below i p ⟨le.good i m, core⟩)
    rw [abs_of_nonneg (top_nonneg i p), top, roof_eq_ceiling_of_tau_ne_zero (exists_of_strip r r' (div_ne_zero_iff.1 (ne_of_gt pos)).1).choose_spec.2.1] at this
    exact (k i p (le.good i m)).2.trans (this.trans (le_abs_self _))
  obtain ⟨u', su, nu⟩ := clip (gu.le le) (by simpa using z)
  obtain ⟨v', sv, nv⟩ := clip (gv.le le) (by simpa [and_comm] using z)
  refine ⟨_, su.good.sub sv.good, su.vertical.sub sv.vertical, (((((Null.idle (idle.le le)).add (.unit mem size)).mul lives.tame).add
    (.sum (s := univ) fun a _ => (kills h a).smul (bc a).ofReal)).add (nu.sub nv)).congr fun i => ?_⟩
  simp only [e, divisor_add₂, divisor_sub₂, divisor_sum, divisor_const_mul, ← mul_smul_comm, ← mul_sum]; ring

namespace Cycles
variable (h : Cycles 𝒯 F ρ B α x E) {χ : ι → ℝ → ℂ} (pr : IsProfile R α χ) {Y : ι → Loc P}
include h pr

theorem lives : 𝒯.Lives (fun i => core F ρ (R i) (α i)) fun i => cycleAt ρ (α i) (χ i) (product R α x E F ρ i) :=
  ((isProduct h.killed).lives.mul_left (h.label pr).tame).congr fun _ => mul_assoc ..

theorem null (k : 𝒯.Null fun i => cut (fun p => strip ρ (α i) p / 2) * product R α x E F ρ i * Y i) :
    𝒯.Null fun i => cut (fun p => strip ρ (α i) p / 2) * cycleAt ρ (α i) (χ i) (product R α x E F ρ i) * Y i :=
  (k.mul (h.label pr).tame).congr fun _ => by unfold cycleAt; ring

theorem isCycle {A : ι → P → ℝ} (a : 𝒯.Actual A) (z : ∀ i p, 0 ≤ A i p) (e : ∀ i, ∀ p ∈ 𝒯.good i, A i p = strip ρ (α i) p)
    (le : ∃ L, IsLinear R L ∧ ∀ i p, A i p ≤ L i p) : 𝒯.IsCycle (fun i p => strip ρ (α i) p / 2) (fun i p => A i p / 2) (fun i => core F ρ (R i) (α i))
      fun i => cycleAt ρ (α i) (χ i) (product R α x E F ρ i) where
  test := (IsTest.mul (h.label pr) ((isProduct h.killed).isTest h.pos h.small h.slim)).congr_null
    (.congr .zero fun _ => by simp [cycleAt, mul_sub, ← mul_assoc]) (h.lives pr).tame.step
  homog i := ((Homog.cut _).mul ((Homog.lab _).mul ((isProduct h.killed).homog i))).cast (by simp)
  lives := (h.lives pr).mul_left (.cut (h.label pr).slim)
  hodge := h.hodge.imp fun _ k => ⟨k.1, k.2.1, h.null pr k.2.2⟩
  actual := (a.const_mul (.const 2⁻¹)).congr fun _ _ => inv_mul_eq_div ..
  nonneg i p := div_nonneg (z i p) zero_le_two
  near := .of_eq fun i p m => by rw [e i p m]
  le := le.imp fun _ => .imp_right fun l i p => (half_le_self (z i p)).trans (l i p)

end Cycles

end GaussianTensorProducts.Hodge
