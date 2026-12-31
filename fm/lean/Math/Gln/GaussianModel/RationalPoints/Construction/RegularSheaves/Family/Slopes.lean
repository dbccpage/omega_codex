import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.DirectSums

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Filter Topology Lin.Sub

namespace Peel.Deg
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (D : Deg α) {a b a' b' T : α} {g : ℝ}

structure Same (a b a' b' : α) : Prop where
  mem : D.C b
  le : a ≤ b
  le' : a ≤ a'
  sup : a' ⊔ b = b'
  rk_eq : rk b' - rk a' = rk b - rk a
  d_eq : D.d b' - D.d a' = D.d b - D.d a

variable {D}

theorem Same.meet (h : D.Same a b a' b') (m : D.C T) (l : a' ≤ T) (u : T ≤ b') :
    D.d T - D.d a' ≤ D.d (T ⊓ b) - D.d a ∧ rk T - rk a' = rk (T ⊓ b) - rk a := by
  have e : T ⊔ b = b' := le_antisymm (sup_le u (h.sup ▸ le_sup_right)) (h.sup ▸ sup_le_sup_right l b)
  exact ⟨by linarith [e ▸ D.super m h.mem, h.d_eq], by linarith [e ▸ rk_sup_add_inf T b, h.rk_eq]⟩

theorem Same.slopesLe (h : D.Same a b a' b') (s : D.hn.Le a b g) : D.hn.Le a' b' g := fun T m l u => by
  grw [(h.meet m l u).1, (h.meet m l u).2]
  exact s _ (D.inf m h.mem) (le_inf (h.le'.trans l) h.le) inf_le_right

theorem bounded_of_slopes (m : D.C a) (ge : ∀ᶠ K in atTop, D.hn.QuotientSlopesGe ⊥ a (-K)) (le : ∀ᶠ K in atTop, D.hn.Le a ⊤ K) : D.Bounded a := by
  obtain ⟨K, p, ge, le⟩ := ((eventually_ge_atTop 0).and (ge.and le)).exists
  refine ⟨K, m, p, fun {X} x => ?_⟩
  rw [dist_eq_rk]; linarith [D.super x m, ge _ (D.inf x m) bot_le inf_le_right, le _ (D.sup x m) le_sup_right le_top]

end Peel.Deg

namespace Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι J σ : Type} [Finite ι] [Finite J] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  {E E' : (Fam (J → M k) L).Sub ι} {W : ℕ → (Fam (J → M k) L).Sub ι} {n i j : ℕ} {G : ℕ → (J → ℤ) → ℝ} {g : (J → ℤ) → ℝ} (A : L.Sub Unit) (t : J → ℤ)

def IsStep (E : (Fam (J → M k) L).Sub ι) : Prop := ∃ W n G, IsTower W n 1 G ∧ ∃ j ≤ n, W j = E

theorem IsStep.plain (h : IsStep E) : Plain k J L E := by obtain ⟨W, n, G, h, j, -, rfl⟩ := h; exact h.plain j

theorem IsTower.line (h : IsTower W n 1 G) (l : j < n) : IsLine (W j) (W (j + 1)) (G j) := ⟨W, n, G, h, j, l, rfl, rfl, rfl⟩

namespace IsLine
variable (h : IsLine E' E g)
include h

theorem left : IsStep E' := by obtain ⟨W, n, G, h, j, l, e, -⟩ := h; exact ⟨W, n, G, h, j, l.le, e⟩
theorem right : IsStep E := by obtain ⟨W, n, G, h, j, l, -, e, -⟩ := h; exact ⟨W, n, G, h, _, l, e⟩
theorem le : E' ≤ E := by obtain ⟨W, n, G, h, j, l, rfl, rfl, -⟩ := h; exact h.le l
theorem rk_eq : rk E = rk E' + 1 := by obtain ⟨W, n, G, h, j, l, rfl, rfl, -⟩ := h; exact h.rk_eq l
theorem deg_eq : Fam.deg t E = Fam.deg t E' + g t := by obtain ⟨W, n, G, h, j, l, rfl, rfl, rfl⟩ := h; simpa using h.deg_eq l t

theorem slopesLe : (toDeg k ι L t).hn.Le E' E (g t) := fun T m l u => by
  have ⟨o', f'⟩ := h.left.plain; have ⟨o, f⟩ := h.right.plain
  obtain ⟨Y, rfl, y, -⟩ := exists_inf_pow o' o h.le h.rk_eq l u
  have r : rk (E' ⊔ E ⊓ Y.pow ι) = rk E' + rk Y := by
    have r {E : (Fam (J → M k) L).Sub ι} (o : Plain k J L E) : rk (E ⊓ Y.pow ι) = rk E * rk Y := eventually_const (f := general (J → M k)).1 <| by
      filter_upwards [Plain.on o, fibre_rk (E ⊓ Y.pow ι), fibre_rk E, fibre_rk Y, fibre_inf E (Y.pow ι), fibre_pow ι Y] with p o a b c i e
      rw [← a, ← b, ← c, i, e, rk_inf_pow (On.indep_compl o (by simpa using on_univ _))]
    have := rk_sup_add_inf E' (E ⊓ Y.pow ι)
    rw [← inf_assoc, inf_eq_left.2 h.le, r h.left.plain, r h.right.plain, h.rk_eq] at this; linarith
  simp only [toDeg_d]
  rw [deg_inf_pow o' o h.le (f' t) (f t) (y t m), r, h.rk_eq, h.deg_eq]; linarith [deg_nonpos (t := t) (Y := Y)]

theorem fixed_le : (toDeg k ι L t).hn.Le (fixed k ι J A ⊓ E') (fixed k ι J A ⊓ E) (g t) :=
  (HarderNarasimhanLattice.le_self _ _ _).inf (h.slopesLe t) ⟨fin_fixed, fin_fixed, le_rfl⟩ ⟨h.left.plain.2 t, h.right.plain.2 t, h.le⟩

theorem fixed_ge : (toDeg k ι L t).hn.QuotientSlopesGe (fixed k ι J A ⊓ E') (fixed k ι J A ⊓ E) (g t) := fun T m l u => by
  have := h.fixed_le A t T m l u
  simp only [toDeg_d, rk_fixed_inf (Plain.on h.left.plain), rk_fixed_inf (Plain.on h.right.plain), deg_fixed_inf (Plain.on h.left.plain),
    deg_fixed_inf (Plain.on h.right.plain), h.rk_eq, h.deg_eq] at this ⊢
  linarith

end IsLine

theorem IsTower.bounded (h : IsTower W n 1 G) (l : i ≤ j) (u : j ≤ n) : W i ≤ W j ∧ ∀ᶠ K in atTop,
    (toDeg k ι L t).hn.Le (fixed k ι J A ⊓ W i) (fixed k ι J A ⊓ W j) K ∧ (toDeg k ι L t).hn.QuotientSlopesGe (fixed k ι J A ⊓ W i) (fixed k ι J A ⊓ W j) (-K) := by
  induction j, l using Nat.le_induction with
  | base => exact ⟨le_rfl, .of_forall fun _ => ⟨HarderNarasimhanLattice.le_self _ _ _, HarderNarasimhanLattice.ge_self _ _ _⟩⟩
  | succ j _ ih =>
    obtain ⟨l, e⟩ := ih (by omega)
    have f j : Fam.Fin t (fixed k ι J A ⊓ W j) := Class.inf _ fin_fixed ((h.plain j).2 t)
    have p {i j} (l : W i ≤ W j) : HarderNarasimhanLattice.Pair (toDeg k ι L t).C _ _ := ⟨f i, f j, inf_le_inf_left _ l⟩
    refine ⟨l.trans (h.le u), ?_⟩
    filter_upwards [e, eventually_ge_atTop |G j t|] with K e b
    exact ⟨e.1.trans (((h.line u).fixed_le A t).mono (f _) (abs_le.1 b).2) (p l) (p (h.le u)),
      e.2.trans (((h.line u).fixed_ge A t).mono (f _) (abs_le.1 b).1) (p l) (p (h.le u))⟩

theorem Direct.bounded {K : σ → L.Sub Unit} {F : σ → (Fam (J → M k) L).Sub ι} (d : Direct K) (h : ∀ a, IsStep (F a)) (s) :
    (toDeg k ι L t).Bounded (total K F s) := by
  have f a := (h a).plain.2 t
  have key : ∀ᶠ b in atTop, (toDeg k ι L t).hn.QuotientSlopesGe ⊥ (total K F s) (-b) ∧ (toDeg k ι L t).hn.Le (total K F s) (fixed k ι J (s.sup K)) b := by
    induction s using cons_induction with
    | empty => exact .of_forall fun _ => by simpa using ⟨HarderNarasimhanLattice.ge_self _ _ _, HarderNarasimhanLattice.le_self _ _ _⟩
    | cons a s m ih =>
      obtain ⟨W, n, G, w, j, l, e⟩ := h a
      have x : Fam.Fin t (fixed k ι J (K a) ⊓ F a) := Class.inf _ fin_fixed (f a)
      have y : Fam.Fin t (total K F s) := fin_total f
      filter_upwards [ih, (w.bounded (K a) t (Nat.zero_le j) l).2, (w.bounded (K a) t l le_rfl).2] with b ⟨ge, le⟩ ⟨_, p⟩ ⟨q, _⟩
      rw [e, w.bot, inf_bot_eq] at p; rw [e, w.top, inf_top_eq] at q
      have up {A B : L.Sub Unit} {X Y : (Fam (J → M k) L).Sub ι} (d : Disjoint A B) (l : X ≤ fixed k ι J A) (u : Y ≤ fixed k ι J B) (x : Fam.Fin t X)
          (y : Fam.Fin t Y) : (toDeg k ι L t).Same X (fixed k ι J A) (X ⊔ Y) (fixed k ι J A ⊔ Y) :=
        ⟨fin_fixed, l, le_sup_left, by rw [sup_right_comm, sup_eq_right.2 l], by rw [rk_direct d l u, rk_direct d le_rfl u]; ring,
          by simp only [toDeg_d]; rw [deg_direct d l u x y, deg_direct d le_rfl u fin_fixed y]; ring⟩
      have r := (up (d m).symm total_le le_rfl y fin_fixed).slopesLe le
      rw [sup_comm, sup_comm (fixed k ι J (s.sup K))] at r
      rw [total_cons, sup_cons, fixed_sup]
      exact ⟨by simpa using p.sup ge ⟨Peel.Deg.bot _, x, bot_le⟩ ⟨Peel.Deg.bot _, y, bot_le⟩, ((up (d m) inf_le_left total_le x y).slopesLe q).trans r
        ⟨Class.sup _ x y, Class.sup _ fin_fixed y, sup_le_sup_right inf_le_left _⟩
        ⟨Class.sup _ fin_fixed y, Class.sup _ fin_fixed fin_fixed, sup_le_sup_left total_le _⟩⟩
  refine Peel.Deg.bounded_of_slopes (fin_total f) (key.mono fun _ h => h.1) ?_
  filter_upwards [key, eventually_ge_atTop 0] with b h p
  exact h.2.trans (fun T _ l _ => by simpa using deg_nonpos.trans (mul_nonneg p (sub_nonneg.2 (rk_mono l))))
    ⟨fin_total f, fin_fixed, total_le⟩ ⟨fin_fixed, (Fam.Fin t).top, le_top⟩

theorem IsStep.bounded (h : IsStep E) : (toDeg k ι L t).Bounded E := by
  simpa [total] using (direct_of_rk (K := fun _ : Unit => (⊤ : L.Sub Unit)) (by simp)).bounded t (fun _ => h) univ

end Fam
end GaussianFoundations.Points.Construction
