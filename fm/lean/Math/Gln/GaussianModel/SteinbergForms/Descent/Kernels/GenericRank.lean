import Gln.GaussianModel.SteinbergForms.Descent.Kernels.RankConvexity
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Function Kernel

variable {Ω : Lin} [Tensor Ω] {J I Λ : Type} [Preorder J] [DecidableEq I] [DecidableEq Λ] {j j' j'' : Λ → ℤ} {l : Λ} {a b c n : ℤ} {S : J} {ρ ρ' δ δ' : ℝ}

namespace Family
variable {F : Family Ω J Λ}

variable (F n S j j' ρ δ) in
def Spreads : Prop := ∀ X Y, (F.twist j).bounds n S ≤ X → X ≤ (F.twist j).cycles n S → (F.twist j').bounds n S ≤ Y → Y ≤ (F.twist j').cycles n S →
  (∀ a, 0 ≤ a → j + a ≤ j' → X.map (F.t a) ≤ Y) → ρ * (rk X - rk ((F.twist j).bounds n S)) ≤ rk Y - rk ((F.twist j').bounds n S) + δ

theorem Spreads.refl (e : 0 ≤ δ) : F.Spreads j j n S 1 δ := fun X Y _ _ _ _ h => by
  have := rk_mono (h 0 le_rfl (by simp)); rw [rk_map_t] at this; linarith

theorem Spreads.mono (h : F.Spreads j j' n S ρ δ) (e : δ + |ρ' - ρ| * (F.twist j).h n S ≤ δ') : F.Spreads j j' n S ρ' δ' := fun X Y p q r s t => by
  have := h X Y p q r s t; have := rk_mono p; have := rk_mono q
  rw [Cx.h_eq] at e; nlinarith [le_abs_self (ρ' - ρ), abs_nonneg (ρ' - ρ)]

theorem Spreads.trans [Fintype Λ] (h : F.Spreads j j' n S ρ δ) (h' : F.Spreads j' j'' n S ρ' δ') (z : 0 ≤ ρ') :
    F.Spreads j j'' n S (ρ' * ρ) (ρ' * δ + δ') := fun X Y p q r s t => by
  let Z := (F.twist j').bounds n S ⊔ (Finset.Icc 0 (j' - j)).sup fun a => X.map (F.t a)
  have m {a} : a ∈ Finset.Icc 0 (j' - j) ↔ 0 ≤ a ∧ j + a ≤ j' := by simp [le_sub_iff_add_le']
  have k : Z ≤ (F.twist j').cycles n S :=
    sup_le (Cx.bounds_le ..) (Finset.sup_le fun a e => (Lin.Sub.map_mono _ q).trans ((F.monomial (m.1 e).1 (m.1 e).2).map_cycles n S))
  have h := h X Z p q le_sup_left k fun a x y => le_sup_of_le_right (Finset.le_sup (f := fun a => X.map (F.t a)) (m.2 ⟨x, y⟩))
  have h' := h' Z Y le_sup_left k r s fun b x y => map_le_iff.2 <| sup_le (map_le_iff.1 (((F.monomial x y).map_bounds n S).trans r)) <|
    Finset.sup_le fun a e => map_le_iff.2 fun w u => by
      simpa [F.move_add] using map_le_iff.1 (t (a + b) (add_nonneg (m.1 e).1 x) (by grw [← add_assoc, (m.1 e).2, y])) u
  nlinarith

theorem grow_le {X Y} (p : a ≤ b) (h : ∀ e, 0 ≤ e → update j l a + e ≤ update j l b → X.map (F.t e) ≤ Y) : (F.grow l)^[(b - a).toNat] X ≤ Y := by
  replace h (i : ℕ) (q : i ≤ (b - a).toNat) := h (Pi.single l i) (by simp) fun k => by by_cases e : k = l <;> simp [e]; omega
  generalize (b - a).toNat = m at h
  induction m generalizing X with
  | zero => exact fun x m => by simpa using map_le_iff.1 (h 0 le_rfl) m
  | succ m H =>
    refine H fun i q => map_le_iff.2 (sup_le (map_le_iff.1 (h i (by omega))) (map_le_iff.2 fun x u => ?_))
    simpa [add_comm (i : ℤ), Pi.single_add, F.move_add] using map_le_iff.1 (h (i + 1) (by omega)) u

namespace Triple
variable (h : F.Triple j l a b c) (n S)
include h

theorem forward (z : a < c) :
    F.Spreads (update j l a) (update j l b) n S ((c - b) / (c - a)) (gap (fun i => (F.twist (update j l i)).h n S) a b c / (c - a)) := fun X Y p _ _ _ t => by
  have z : (0 : ℝ) < c - a := by simpa using z
  have s := h.span n S p
  grw [grow_le h.left t] at s
  have := h.cycles n S
  simp only [gap, Cx.h_eq] at *; field_simp; linarith

theorem backward (z : a < b) :
    F.Spreads (update j l b) (update j l c) n S ((c - a) / (b - a)) ((c - b) / (b - a) * (F.twist (update j l a)).h n S) := fun X Y _ _ _ p t => by
  have z : (0 : ℝ) < b - a := by simpa using z
  have : (0 : ℝ) ≤ c - a := by simpa using h.left.trans h.right
  have g (m) : GaloisConnection (F.grow l)^[m] (F.shrink l)^[m] := by
    induction m with
    | zero => exact .id
    | succ m g => rw [iterate_succ, iterate_succ']; exact (F.gc l).compose g
  have s := h.cospan n S p
  grw [← (g _).le_u (grow_le h.right t)] at s
  have := h.bounds n S
  simp only [gap, Cx.h_eq] at *; field_simp; linarith

theorem fall : (c - b) * (F.twist (update j l a)).h n S ≤
    (c - a) * (F.twist (update j l b)).h n S + gap (fun i => (F.twist (update j l i)).h (n - 1) S) a b c := by
  have : (0 : ℝ) ≤ c - a := by simpa using h.left.trans h.right
  have s := h.span n S (Cx.bounds_le ..)
  grw [grow_le h.left fun _ p q => (F.monomial p q).map_cycles n S] at s
  have := h.sub (n - 1) S; have := h.bounds (n - 1) S
  rw [Cx.h_eq, Cx.h_eq]; simp only [gap, Cx.h_eq_sub, sub_add_cancel] at *; linarith

end Triple

variable {α : Type} [Finite α] {g : Ω.Sub α}

theorem cycles_tens : ((F.tens g).twist j).cycles n S = ((F.twist j).cycles n S).tens g := by ext; simp [Cx.cycles, funext_iff]; aesop

theorem bounds_tens (i : ∀ n, Indep (F.sub j n S) g) : ((F.tens g).twist j).bounds n S = ((F.twist j).bounds n S).tens g := by
  rw [Cx.bounds, Cx.bounds, map_tens (i _)]; ext; simp [funext_iff]

theorem h_tens (i : ∀ n, Indep (F.sub j n S) g) : ((F.tens g).twist j).h n S = (F.twist j).h n S * rk g := by
  rw [Cx.h, cycles_tens, bounds_tens i]
  exact exc_tens_left_eq_mul_rk ((i n).inf_left (by indep)) ((Apart g).map (i _))

theorem size_tens (i : ∀ n, Indep (F.sub j n S) g) : ((F.tens g).twist j).size S = (F.twist j).size S * rk g := by
  simp only [Cx.size, h_tens i, finsum_mul]

end Family

theorem Kernel.spaces_mem {K : Kernel Ω I Λ} {P : Class Ω} (h : P K.sub) (j n S) : P ((K.spaces J).sub j n S) :=
  P.inf (P.inf h (P.comap P.bot)) (P.comap P.bot)

theorem Kernel.exists_form [Fintype Λ] [Complete Ω] [IsRich Ω] (K : Kernel Ω I Λ) {m : Λ → ℤ} (z : 0 ≤ m) {r ε : ℝ} (lo : 0 ≤ r) (e : 0 < ε) :
    ∃ s : Form Ω Λ, s.width = m ∧ rk s.sub = r ∧ Indep K.sub s.sub ∧ ∀ j n ρ δ, (K.spaces Unit).Spreads (j - s.width) j n () ρ δ →
      min r ρ * K.h n (j - s.width) ≤ ((K.spaces Unit).hom s j).rank n () + δ + ε := by
  obtain ⟨R, cR, o⟩ := exists_on K.sub
  have : Nonempty (Finset.Icc 0 m) := ⟨0, by simpa⟩
  obtain ⟨G, -, o', g, H⟩ := exists_hall_matrix (L := Ω) (ε := ε / (Nat.card K.κ + 1)) (Finset.Icc 0 m × Fin (⌈r⌉₊ + 1)) rich_top cR lo
    ((Nat.le_ceil r).trans (by rw [Nat.card_prod, Nat.card_fin]; exact_mod_cast (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ Nat.card_pos))) (by positivity)
  let s : Form Ω Λ := ⟨_, m, fun c => c.1.1, G, fun c => (Finset.mem_Icc.1 c.1.2).1, fun c => (Finset.mem_Icc.1 c.1.2).2⟩
  have i := On.indep_compl o o'
  refine ⟨s, rfl, g, i, fun j n ρ δ h => ?_⟩
  let F := K.spaces Unit
  let f := F.hom s j
  have k (j) : (F.twist j).In fun _ => Apart G := K.spaces_mem (P := Apart G) i j
  obtain ⟨X, p, -, -, H⟩ := H (X := (F.twist (j - m)).cycles n ()) (J := ((F.twist j).bounds n ()).comap f.mat) ((k _).cycles n ())
    ((Apart G).comap ((k _).bounds n ()))
  have ex (A) (D : Ω.Sub K.κ) : exc A (D.comap f.mat) = exc (A.map f.mat) D := by
    have a := rk_exact f.mat A; have b := rk_exact f.mat (A ⊓ D.comap f.mat)
    rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f.mat (bot_le (a := D)))] at b
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith
  have h := h (X ⊔ (F.twist (j - m)).bounds n ()) ((X.left s.α).map f.mat ⊔ (F.twist j).bounds n ()) le_sup_right (sup_le p (Cx.bounds_le ..)) le_sup_right
    (sup_le (map_le_iff.2 fun x u => by
      simp only [Lin.Sub.mem_comap, f, Family.hom_mat, Mat.of_app, ← Finset.sum_fn]
      exact sum_mem fun c _ => by
        simpa using (map_le_iff (f := F.t _)).1 ((F.monomial (j' := j) (s.exp_nonneg c) (by grw [s.exp_le c]; exact (sub_add_cancel ..).le)).map_cycles n ())
          (p (mem_left.1 u c))) (Cx.bounds_le ..))
    fun a x y => map_le_iff.2 <| sup_le (fun w u => by
      let c : s.α := (⟨a, Finset.mem_Icc.2 ⟨x, fun l => by have := y l; simp [s] at this; linarith⟩⟩, 0)
      refine (le_sup_left : (X.left s.α).map f.mat ≤ _ ⊔ (F.twist j).bounds n ()) (Lin.Sub.mem_map.2 ⟨fun q => if q.2 = c then w q.1 else 0, mem_left.2 fun q => ?_, ?_⟩)
      · by_cases e : q = c <;> simp [e, u]
      · simp only [f, Family.hom_mat, Mat.of_app, Finset.sum_ite_eq']; simp [c, s, F])
      (map_le_iff.1 (le_sup_of_le_right ((F.monomial x y).map_bounds n ())))
  rw [ex, ex] at H
  rw [Cx.Hom.rank, Family.cycles_tens, Kernel.h, Cx.h_eq]
  have q : ε / (Nat.card K.κ + 1) * rk ((F.twist (j - m)).cycles n ()) ≤ ε := by
    grw [rk_le_card]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have a := rk_mono (le_sup_left (a := X) (b := (F.twist (j - m)).bounds n ()))
  have b := rk_mono (le_sup_right (a := X) (b := (F.twist (j - m)).bounds n ()))
  have c := rk_mono (sup_le p (Cx.bounds_le ..))
  have a := mul_le_mul_of_nonneg_left a lo
  have b := mul_le_mul_of_nonneg_right (min_le_right r ρ) (sub_nonneg.2 b)
  have c := mul_le_mul_of_nonneg_right (min_le_left r ρ) (sub_nonneg.2 c)
  unfold exc at *; dsimp only [f, F, s] at *; linarith

end SteinbergForms.Descent
