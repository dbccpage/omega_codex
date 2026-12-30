import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.LinesToGrids

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Finset FormsAsCovers.Blur.Zero
open scoped BigOperators

variable {p M : ℕ} [Fact p.Prime] {σ P : Type} [Fintype σ] [DecidableEq σ] [Fintype P] {η e : ℝ}

theorem expect_mem {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} (h : ∀ a, f a ∈ Set.Icc 0 1) : 𝔼 a, f a ∈ Set.Icc 0 1 :=
  ⟨expect_nonneg fun a _ => (h a).1, expect_le univ_nonempty fun a _ => (h a).2⟩

theorem exists_folner {G : Type} [AddCommGroup G] (S : Finset G) (z : 0 < η) : ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (x : H → G),
    ∀ g ∈ S, ∀ f : G → ℝ, (∀ a, f a ∈ Set.Icc 0 1) → |𝔼 i, f (x i + g) - 𝔼 i, f (x i)| ≤ η := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt z
  induction S using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, inferInstance, 0, by simp⟩
  | cons g S _ ih =>
    obtain ⟨H, _, _, x, h⟩ := ih
    refine ⟨H × Fin (n + 1), inferInstance, inferInstance, fun i => x i.1 + i.2.1 • g, (forall_mem_cons ..).2 ⟨fun f b => ?_, fun k m f b => ?_⟩⟩ <;>
      simp only [← univ_product_univ, expect_product]
    · rw [← expect_sub_distrib]
      refine (abs_expect_le ..).trans (expect_le univ_nonempty fun i _ => le_trans ?_ l.le)
      simp only [← expect_sub_distrib, add_assoc, ← succ_nsmul]
      rw [Fintype.expect_eq_sum_div_card, ← sum_range fun j => f (x i + (j + 1) • g) - f (x i + j • g), sum_range_sub fun j => f (x i + j • g), abs_div, Nat.abs_cast,
        Fintype.card_fin, Nat.cast_add_one]
      gcongr; exact abs_sub_le_of_nonneg_of_le (b _).1 (b _).2 (b _).1 (b _).2
    · simpa only [add_right_comm] using h k m (fun a => 𝔼 j : Fin (n + 1), f (a + j.1 • g)) fun _ => expect_mem fun _ => b _

variable (p σ η) in
structure Lifts where
  H : Type
  [fintype : Fintype H]
  [nonempty : Nonempty H]
  (h u : H → σ → ℤ)
  near {a b : σ → ℤ} (f : (σ → ℤ) → (σ → ℤ) → ℝ) : a ∈ Set.Icc (0 : σ → ℤ) (p * p) → b ∈ Set.Icc (0 : σ → ℤ) (p * p) → (∀ a b, f a b ∈ Set.Icc 0 1) →
    |𝔼 i, f (h i + a) (u i + b) - 𝔼 i, f (h i) (u i)| ≤ η

attribute [instance] Lifts.fintype Lifts.nonempty

omit [Fact p.Prime] in
theorem nonempty_lifts (z : 0 < η) : Nonempty (Lifts p σ η) :=
  let ⟨H, _, _, x, h⟩ := exists_folner (Icc (0 : σ → ℤ) (p * p) ×ˢ Icc (0 : σ → ℤ) (p * p)) z
  ⟨⟨H, fun i => (x i).1, fun i => (x i).2, fun {a b} f u v w => h (a, b) (mk_mem_product (mem_Icc.2 u) (mem_Icc.2 v)) f.uncurry fun _ => w ..⟩⟩

variable (p) in
def SchwarzAt (M : ℕ) (e : ℝ) (Φ : (σ → ℤ) → (σ → ℤ) → ℝ) (a u : σ → ℤ) : Prop := ∀ (d : σ → ℤ) (w : ℤ) (S : Finset (ZMod p)), #S ≤ M →
  ∑ c ∈ S, 𝔼 b : ZMod p, Φ (a + c.val • d) (u + b.val • d) ≤ M * (𝔼 c : ZMod p, Φ (a + c.val • d) (u + w • d) + e)

namespace Lifts
variable (Λ : Lifts p σ η) {Φ : (σ → ℤ) → (σ → ℤ) → ℝ}

def lift (x : σ → ZMod p) (i : Λ.H) : σ → ℤ := (fun j => ((x j).val : ℤ)) + p • Λ.h i

variable (Φ) in
def mean (J : Finset σ) (x : σ → ZMod p) : ℝ := 𝔼 i, Φ (Λ.lift x i) (J.piecewise (Λ.u i) 0)

include Λ in
theorem nonneg : 0 ≤ η := (abs_nonneg _).trans (Λ.near (a := 0) (b := 0) 0 ⟨le_rfl, by positivity⟩ ⟨le_rfl, by positivity⟩ (by simp))

variable (bound : ∀ a u, Φ a u ∈ Set.Icc 0 1)
include bound

theorem abs_mean_sub (J) (x d : σ → ZMod p) (c b : ZMod p) :
    |𝔼 i, Φ (Λ.lift x i + c.val • fun j => ((d j).val : ℤ)) (J.piecewise (Λ.u i + b.val • fun j => ((d j).val : ℤ)) 0) - Λ.mean Φ J (x + c • d)| ≤ η := by
  have l (c : ZMod p) := c.val_lt
  refine le_of_eq_of_le ?_ (Λ.near (a := fun j => (((x j).val + c.val * (d j).val) / p : ℕ)) (b := b.val • fun j => ((d j).val : ℤ))
    (fun h u => Φ ((fun j => (((x + c • d) j).val : ℤ)) + p • h) (J.piecewise u 0)) ⟨fun _ => Nat.cast_nonneg _, fun j => ?_⟩
    ⟨fun j => by dsimp; positivity, fun j => ?_⟩ fun _ _ => bound ..)
  · congr 3; ext i; congr 1; ext j
    have := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div ((x j).val + c.val * (d j).val) p)
    simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod, Nat.cast_add, Nat.cast_mul] at this ⊢
    simp only [nsmul_eq_mul]; linarith
  · exact Int.ofNat_le.2 ((Nat.div_le_self ..).trans (show _ ≤ p * p by nlinarith [l c, l (d j), l (x j)]))
  · exact Int.ofNat_le.2 (Nat.mul_le_mul (l b).le (l (d j)).le)

variable (h : ∀ x i (J : Finset σ), SchwarzAt p M e Φ (Λ.lift x i) (J.piecewise (Λ.u i) 0))
include h

theorem sum_mean_le {J J' : Finset σ} (x) {d : σ → ZMod p} (on : ∀ j ∉ J, d j = 0)
    (line : ∀ u : σ → ℤ, ∃ w : ℤ, J.piecewise u 0 + w • (fun j => ((d j).val : ℤ)) = J'.piecewise u 0) {S : Finset (ZMod p)} (l : #S ≤ M) :
    ∑ c ∈ S, Λ.mean Φ J (x + c • d) ≤ M * (𝔼 c : ZMod p, Λ.mean Φ J' (x + c • d) + (e + 2 * η)) := by
  choose w line using line
  have key := expect_le_expect (s := univ) fun i _ => h x i J (fun j => (d j).val) (w (Λ.u i)) S l
  simp only [line, ← mul_expect, expect_add_distrib, Fintype.expect_const, expect_sum_comm] at key
  have a (c : ZMod p) : Λ.mean Φ J (x + c • d) - η ≤
      𝔼 i, 𝔼 b : ZMod p, Φ (Λ.lift x i + c.val • fun j => ((d j).val : ℤ)) (J.piecewise (Λ.u i) 0 + b.val • fun j => ((d j).val : ℤ)) := by
    rw [expect_comm]
    refine le_expect univ_nonempty fun b _ => (sub_le_of_abs_sub_le_left (Λ.abs_mean_sub bound J x d c b)).trans_eq ?_
    congr 1; ext i; congr 1; ext j; by_cases m : j ∈ J <;> simp [m, on]
  have b : 𝔼 i, 𝔼 c : ZMod p, Φ (Λ.lift x i + c.val • fun j => ((d j).val : ℤ)) (J'.piecewise (Λ.u i) 0) ≤ 𝔼 c : ZMod p, (Λ.mean Φ J' (x + c • d) + η) := by
    rw [expect_comm]
    exact expect_le_expect fun c _ => by simpa only [ZMod.val_zero, zero_smul, add_zero, sub_le_iff_le_add'] using le_of_abs_le (Λ.abs_mean_sub bound J' x d c 0)
  replace key := (sum_le_sum fun c _ => a c).trans key
  grw [b] at key
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, expect_add_distrib, Fintype.expect_const] at key
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) Λ.nonneg]

theorem expect_mean_le (M0 : 0 < M) (l : M < p) (J : Finset σ) : 𝔼 x, Λ.mean Φ J x ≤ 𝔼 x, 𝔼 i, Φ (Λ.lift x i) 0 + #J * (e + 2 * η) := by
  obtain ⟨S, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod p))) (n := M) (by simpa using l.le)
  induction J using Finset.induction with
  | empty => simp [mean]
  | insert j J n ih =>
    have := expect_le_expect (s := univ) fun x _ => Λ.sum_mean_le bound h (J := insert j J) (J' := J) x (d := Pi.single j 1) (by simp +contextual)
      (fun u => ⟨-u j, by ext k; by_cases e : k = j <;> simp [piecewise, e, n, -ZMod.natCast_val, ZMod.val_one]⟩) le_rfl
    rw [expect_sum_comm, sum_congr rfl fun (c : ZMod p) _ => Fintype.expect_equiv (.addRight (c • Pi.single j 1)) (fun x => Λ.mean Φ (insert j J) (x + c • Pi.single j 1))
      (Λ.mean Φ (insert j J)) fun _ => rfl,
      sum_const, nsmul_eq_mul, ← mul_expect, expect_add_distrib, expect_line, Fintype.expect_const] at this
    rw [card_insert_of_notMem n]; push_cast; linarith [le_of_mul_le_mul_left this (mod_cast M0)]

theorem sum_le (z : 0 ≤ e) (M0 : 0 < M) (l : M < p) {a : P → σ → ZMod p} (simple : IsSimple M a) :
    ∑ j, 𝔼 i, Φ (Λ.lift (a j) i) (Λ.u i) ≤ M ^ Fintype.card σ * (𝔼 x, 𝔼 i, Φ (Λ.lift x i) 0 + Fintype.card σ * (2 * e + 4 * η + M / p)) := by
  have o : OnLines (ZMod p) M (e + 2 * η) (Λ.mean Φ univ) :=
    ⟨fun _ => expect_mem fun _ => bound .., fun x d S => Λ.sum_mean_le bound h x (by simp) fun _ => ⟨0, by simp⟩⟩
  have := o.sum_simple_le (by linarith [Λ.nonneg]) (by simpa) simple
  grw [Λ.expect_mean_le bound h M0 l] at this
  simp only [mean, piecewise_univ, ZMod.card, card_univ] at this
  exact this.trans_eq (by ring)

end Lifts
end FormsAsCovers.Blur.Gauss
