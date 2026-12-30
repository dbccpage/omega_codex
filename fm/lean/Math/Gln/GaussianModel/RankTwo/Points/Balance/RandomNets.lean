import Gln.GaussianModel.RankTwo.Points.Balance.NewtonInterpolation
import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology Equiv
open scoped BigOperators

section
variable {a : Axis} (σ : Perm a) {b h m : ℝ}

def seg (b h : ℝ) : Finset a :=
  ({i : a | i.1 ∈ Ico (min ⌊b / a.ε⌋₊ (a.n - ⌊h / a.ε⌋₊)) (min ⌊b / a.ε⌋₊ (a.n - ⌊h / a.ε⌋₊) + ⌊h / a.ε⌋₊)} : Finset a).map σ.toEmbedding

theorem card_seg (b h) : #(seg σ b h) = min a.n ⌊h / a.ε⌋₊ := by
  have (i j : ℕ) : #({k : a | k.1 ∈ Ico i j} : Finset a) = #(Ico i (min a.n j)) :=
    card_bij (fun k _ => k.1) (by grind) (fun _ _ _ _ => Fin.ext) fun k m => ⟨⟨k, by grind⟩, by grind, rfl⟩
  rw [seg, card_map, this, Nat.card_Ico]; omega

theorem mass_seg_le (b) (p : 0 ≤ h := by positivity) : a.mass (seg σ b h) ≤ h := by
  rw [Axis.mass, ← le_div_iff₀ a.pos, card_seg, Nat.cast_min]; exact min_le_of_right_le (Nat.floor_le (div_nonneg p a.pos.le))

theorem mass_seg_le_abs (b h) : a.mass (seg σ b h) ≤ |h| := le_trans (by
  have := a.pos; simp only [Axis.mass, card_seg]; gcongr; exact le_abs_self h) (mass_seg_le σ b (abs_nonneg h))

theorem le_mass_seg (b) (l : h ≤ a.mass univ) : h - a.ε ≤ a.mass (seg σ b h) := by
  have := a.pos; have := (div_lt_iff₀ a.pos).1 (Nat.lt_floor_add_one (h / a.ε))
  rw [Axis.mass, card_univ, Fintype.card_fin] at l
  rw [Axis.mass, card_seg]; rcases min_choice a.n ⌊h / a.ε⌋₊ with e | e <;> rw [e] <;> linarith

theorem floor_add_le (l : b + h ≤ m) (p : 0 ≤ b) (q : 0 ≤ h) : ⌊b / a.ε⌋₊ + ⌊h / a.ε⌋₊ ≤ ⌊m / a.ε⌋₊ := Nat.le_floor <| by
  have := a.pos; push_cast
  exact (add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))).trans (by rw [← add_div]; gcongr)

theorem seg_subset (b h m : ℝ) (l : b + h ≤ m := by linarith) (p : 0 ≤ b := by linarith) (q : 0 ≤ h := by linarith) : seg σ b h ⊆ seg σ 0 m := by
  have := floor_add_le (a := a) l p q
  refine map_subset_map.2 fun i => ?_
  simp only [Finset.mem_filter, mem_univ, true_and, mem_Ico, zero_div, Nat.floor_zero]; omega

theorem disjoint_seg (l : b + h ≤ a.mass univ) (p : 0 ≤ b := by linarith) (q : 0 ≤ h := by linarith) : Disjoint (seg σ 0 b) (seg σ b h) := by
  have := floor_add_le (a := a) l p q
  simp only [Axis.mass, mul_div_cancel_right₀ _ a.pos.ne', card_univ, Fintype.card_fin, Nat.floor_natCast] at this
  refine (Finset.disjoint_map _).2 (disjoint_left.2 fun i => ?_)
  simp only [Finset.mem_filter, mem_univ, true_and, mem_Ico, zero_div, Nat.floor_zero]; omega

theorem seg_mul (τ : Perm a) : seg (σ * τ) b h = (seg τ b h).map σ.toEmbedding := by rw [seg, seg, Finset.map_map]; rfl

theorem expect_seg (f : Finset a → ℝ) (b h) : 𝔼 σ : Perm a, f (seg σ b h) = 𝔼 σ : Perm a, f (seg σ 0 h) := by
  obtain ⟨τ, e⟩ := Perm.exists_map_finset_eq (seg (1 : Perm a) 0 h) (seg 1 b h) (by simp only [card_seg])
  exact Fintype.expect_equiv (Equiv.mulRight (τ * 1)) _ _ fun σ => by rw [coe_mulRight, seg_mul, seg_mul, e, ← seg_mul, mul_one]

theorem expect_sum_seg (f : a → ℝ) (b h) : 𝔼 σ : Perm a, a.ε * ∑ i ∈ seg σ b h, f i = a.mass (seg 1 b h) * 𝔼 i, f i := by
  have (i : a) : 𝔼 σ : Perm a, f (σ i) = 𝔼 i, f i := by
    have : Nonempty a := ⟨i⟩
    calc _ = 𝔼 j : a, 𝔼 σ : Perm a, f (σ i) := (Fintype.expect_const _).symm
      _ = 𝔼 j : a, 𝔼 σ : Perm a, f (σ j) := expect_congr rfl fun j _ => Fintype.expect_equiv (Equiv.mulRight (swap i j)) _ _ (by simp)
      _ = 𝔼 σ : Perm a, 𝔼 j, f j := (expect_comm ..).trans (expect_congr rfl fun σ _ => Fintype.expect_equiv σ _ _ (by simp))
      _ = _ := Fintype.expect_const _
  have e (σ : Perm a) : ∑ i ∈ seg σ b h, f i = ∑ i ∈ seg (1 : Perm a) b h, f (σ i) := by rw [← mul_one σ, seg_mul, sum_map]; rfl
  rw [← mul_expect, expect_congr rfl fun σ _ => e σ, expect_sum_comm]
  simp only [this, sum_const, nsmul_eq_mul, Axis.mass]; ring

end

section
variable {α : Type} (E : Weight α) {β : α → Type} [∀ a, Fintype (β a)]

theorem bdd_expect {f : ∀ a, β a → ℝ} (h : Bdd fun y : Σ a, β a => f y.1 y.2) : Bdd fun a => 𝔼 b, f a b := by
  obtain ⟨C, p, h⟩ := h.exists_pos
  refine ⟨C, fun a => (abs_expect_le ..).trans ?_⟩
  rcases (univ : Finset (β a)).eq_empty_or_nonempty with e | e
  exacts [by simp [e, p.le], expect_le e fun b _ => h ⟨a, b⟩]

variable (β) in
def pick : Weight (Σ a, β a) where
  toLinearMap := ⟨⟨fun f => E fun a => 𝔼 b, f ⟨a, b⟩, by simp [expect_add_distrib]⟩, by simp [← mul_expect]⟩
  nonneg' _ b p := E.nonneg (fun _ => expect_nonneg fun _ _ => p _) (bdd_expect b)

theorem pick_apply (f) : pick E β f = E fun a => 𝔼 b, f ⟨a, b⟩ := rfl

theorem pick_mono {f g : (Σ a, β a) → ℝ} (h : ∀ᶠ a in E.ae, ∀ b, f ⟨a, b⟩ ≤ g ⟨a, b⟩) (p : Bdd f) (q : Bdd g) : pick E β f ≤ pick E β g :=
  E.mono_ae (h.mono fun _ h => expect_le_expect fun b _ => h b) (bdd_expect p) (bdd_expect q)

end

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {Y Z : K.Mod Unit} {b h m : ℝ}

variable (K) in
structure Nets (w : Weight P) where
  E : Weight (Net K P)
  law {g} : Bdd g → (E fun x => 𝔼 r, 𝔼 c, g (x.pt r c)) = w g
  off {T : Set Site} : T.Countable → ∀ᶠ x in E.ae, Disjoint x.sites T
  fine {η : ℝ} : 0 < η → ∀ᶠ x in E.ae, x.ρ.ε ≤ η ∧ x.γ.ε ≤ η
  long (M : ℝ) : ∀ᶠ x in E.ae, M ≤ x.ρ.mass univ ∧ M ≤ x.γ.mass univ

variable (K P) in
abbrev Row := Σ x : Net K P, x.ρ × Perm x.γ

def Row.len (A : P → K.Sub Unit) (Y Z : K.Mod Unit) (b m : ℝ) (y : Row K P) : ℝ := y.1.rowLen A Y Z y.2.1 (seg y.2.2 b m)

def Row.total (g : P → ℝ) (b m : ℝ) (y : Row K P) : ℝ := y.1.total g y.2.1 (seg y.2.2 b m)

theorem abs_sum_seg_le {a : Axis} (σ : Perm a) {f : a → ℝ} {C} (p : 0 ≤ C) (l : ∀ i, |f i| ≤ C) : |a.ε * ∑ i ∈ seg σ b h, f i| ≤ |h| * C := by
  have := a.pos
  rw [abs_mul, abs_of_pos a.pos]
  grw [abs_sum_le_sum_abs, sum_le_card_nsmul _ _ _ fun i _ => l i, ← mass_seg_le_abs σ b h]
  exact le_of_eq (by rw [nsmul_eq_mul, Axis.mass]; ring)

@[fun_prop] theorem bdd_gap (v : Y ≲ Z) : Bdd (gap A Y Z) :=
  .of_mem (a := 0) (b := len Y Z) fun _ => ⟨len_nonneg .., len_mono_right _ le_sup_left⟩

@[fun_prop] theorem Row.bdd_len (v : Y ≲ Z) (i : Y ≲ ball 0) : Bdd (Row.len A Y Z b m) :=
  let ⟨k, p, h⟩ := v.exists_pos
  .of_mem (a := 0) (b := |m| * k) fun y => ⟨y.1.rowLen_nonneg .., (y.1.rowLen_le_mass p.le h i).trans (by grw [mass_seg_le_abs])⟩

@[fun_prop] theorem Row.bdd_total {g : P → ℝ} (h : Bdd g) : Bdd (Row.total (K := K) g b m) :=
  let ⟨_, p, h⟩ := h.exists_pos
  ⟨_, fun _ => abs_sum_seg_le _ p.le fun _ => h _⟩

namespace Nets
variable (𝒩 : Nets K w)

def swap : Nets K w where
  E := 𝒩.E.map Net.swap
  law b := (𝒩.E.congr fun _ => expect_comm ..).trans (𝒩.law b)
  off c := by simpa using 𝒩.off c
  fine p := by rw [Weight.ae_map]; exact (𝒩.fine p).mono fun _ => And.symm
  long M := by rw [Weight.ae_map]; exact (𝒩.long M).mono fun _ => And.symm

@[simp] theorem swap_swap : 𝒩.swap.swap = 𝒩 := rfl

theorem lies (Y : K.Mod Unit) : ∀ᶠ x in 𝒩.E.ae, Lies x.sitesᶜ Y :=
  let ⟨_, c, h⟩ := exists_lies Y
  (𝒩.off c).mono fun _ => Lies.compl h

theorem on (A : P → K.Sub Unit) [HasLim A] : ∀ᶠ x in 𝒩.E.ae, ∀ z, On x.sitesᶜ (A z) :=
  let ⟨_, c, _, h⟩ := exists_common_sites ⊥ A
  (𝒩.off c).mono fun _ d z => On.mono (h z) d.subset_compl_left

def line : Weight (Row K P) := pick 𝒩.E _

theorem line_mono (f g : Row K P → ℝ) (h : ∀ᶠ x in 𝒩.E.ae, ∀ r π, f ⟨x, r, π⟩ ≤ g ⟨x, r, π⟩) (p : Bdd f := by fun_prop (disch := within))
    (q : Bdd g := by fun_prop (disch := within)) : 𝒩.line f ≤ 𝒩.line g := pick_mono _ (h.mono fun _ h b => h b.1 b.2) p q

theorem line_apply (f) : 𝒩.line f = 𝒩.E fun x => 𝔼 r, 𝔼 π, f ⟨x, r, π⟩ := 𝒩.E.congr fun _ => by rw [← univ_product_univ, expect_product]

def len (A : P → K.Sub Unit) (Y Z : K.Mod Unit) (m : ℝ) : ℝ := 𝒩.line (Row.len A Y Z 0 m)

@[simp] theorem line_len : 𝒩.line (Row.len A Y Z b m) = 𝒩.len A Y Z m := by
  rw [len, line_apply, line_apply]; exact 𝒩.E.congr fun x => expect_congr rfl fun r _ => expect_seg (x.rowLen A Y Z r) ..

theorem mean_mass_mul {f : Net K P → ℝ} (d : Bdd f) (p : 0 ≤ h) : (𝒩.E fun x => x.ρ.mass (seg 1 b h) * f x) = h * 𝒩.E f := by
  obtain ⟨C, c, l⟩ := d.exists_pos
  have : Bdd fun x : Net K P => x.ρ.mass (seg 1 b h) := .of_mem fun x => ⟨mass_nonneg .., mass_seg_le _ _ p⟩
  rw [← Weight.const_mul, ← sub_eq_zero, ← abs_nonpos_iff]
  refine (𝒩.E.abs_sub_le).trans ((𝒩.E.eq_zero_iff fun _ => abs_nonneg _).2 fun ε e => ?_).le
  filter_upwards [𝒩.fine (div_pos e c), 𝒩.long h] with x a k
  have := le_mass_seg 1 b k.1
  rw [← sub_mul, abs_mul, abs_of_nonpos (sub_nonpos.2 (mass_seg_le _ _ p))]
  exact (mul_le_mul (b := ε / C) (by linarith) (l x) (abs_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem line_total {g : P → ℝ} (d : Bdd g) (p : 0 ≤ m) : 𝒩.line (Row.total g b m) = m * w g := by
  rw [← 𝒩.law d, line_apply]
  refine Eq.trans (𝒩.E.congr fun x => ?_) (𝒩.swap.mean_mass_mul (b := b) (f := fun x => 𝔼 c, 𝔼 r, g (x.pt r c))
    (bdd_expect (bdd_expect (d.comp _))) p)
  simp only [Row.total, Net.total, expect_sum_seg]; exact (mul_expect ..).symm

def ElementaryDivisorCountLE (A : P → K.Sub Unit) (Y : K.Mod Unit) (d : ℝ) : Prop :=
  ∀ Θ ≥ 0, ∀ m ≥ 0, 𝒩.len A Y (twist Θ Y) m ≤ w.share A (span Y) * Θ ^ 2 / 2 + d * Θ

end Nets
end RankTwoForms.Points.Balance
