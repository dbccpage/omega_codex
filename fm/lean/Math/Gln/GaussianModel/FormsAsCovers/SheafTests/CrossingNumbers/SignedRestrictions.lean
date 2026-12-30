import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.VonMangoldtIdentity

noncomputable section
namespace FormsAsCovers.Tests
open Filter Sheaves
open MvPolynomial (X)
variable {P ι : Type} {T : Sheaves P} {Q : T.Ob → Prop} {t s : T.Ob → ℝ} {u v z z' D D' S : P → ℝ}

namespace Below

theorem zero : Below 0 z := ⟨0, by simp⟩

theorem mono (h : Below u z) (l : ∀ p, |v p| ≤ |u p|) : Below v z := h.imp fun _ h => ⟨h.1, fun p => (l p).trans (h.2 p)⟩

theorem add : Below u z → Below v z → Below (u + v) z
  | ⟨c, _, l⟩, ⟨c', _, l'⟩ => ⟨c + c', by positivity, fun p => (abs_add_le ..).trans (by linarith [l p, l' p])⟩

theorem trans : Below u v → Below v z → Below u z
  | ⟨c, n, l⟩, ⟨c', _, l'⟩ => ⟨c * c', by positivity, fun p => by nlinarith [l p, le_of_abs_le (l' p)]⟩

end Below

namespace Sheaves

variable (T) in
structure Small (z u : P → ℝ) : Prop where
  div : u ∈ T.Div
  sup : u ⊔ 0 ∈ T.Div
  below : Below u z

theorem Small.pos (h : T.Small z u) : T.Eff (u ⊔ 0) ∧ Below (u ⊔ 0) z :=
  ⟨⟨h.sup, le_sup_right⟩, h.below.mono fun p => by simp only [Pi.sup_apply, Pi.zero_apply]; grind⟩

theorem Small.neg (h : T.Small z u) : T.Eff (u ⊔ 0 - u) ∧ Below (u ⊔ 0 - u) z :=
  ⟨⟨sub_mem h.sup h.div, by simp⟩, h.below.mono fun p => by simp only [Pi.sup_apply, Pi.zero_apply, Pi.sub_apply]; grind⟩

theorem eff_below_add (a : T.Eff D ∧ Below D z) (b : T.Eff D' ∧ Below D' z) : T.Eff (D + D') ∧ Below (D + D') z :=
  ⟨⟨add_mem a.1.1 b.1.1, add_nonneg a.1.2 b.1.2⟩, a.2.add b.2⟩

namespace Formal
variable (F : T.Formal z)

def mono (l : Below z' z) : T.Formal z' :=
  ⟨F.cone, fun e b => F.liesOn e (b.trans l), fun e e' b b' => F.add e e' (b.trans l) (b'.trans l), fun e e' b b' => F.comm e e' (b.trans l) (b'.trans l)⟩

theorem in_self : F.In (T.LiesOn z) := fun _ e b => let ⟨c, n, l⟩ := b; (F.liesOn e b).of_le c (fun p _ => le_of_abs_le (l p)) n

def signed (u : P → ℝ) : (T.Ob → ℝ) →ₗ[ℝ] ℝ := F.res (u ⊔ 0) - F.res (u ⊔ 0 - u)

namespace In
variable {F} (f : F.In Q) (q : T.IsThick Q)
include f q

theorem signed_congr (a : T.Small z u) (h : ∀ N, Q N → T.LiesOn |u| N → t N = s N) : F.signed u t = F.signed u s := by
  refine congrArg₂ (· - ·) (f.res_congr q a.pos.1 a.pos.2 ?_) (f.res_congr q a.neg.1 a.neg.2 ?_) <;>
    exact fun N m l => h N m (l.mono fun p => by simp only [Pi.sup_apply, Pi.zero_apply, Pi.sub_apply, Pi.abs_apply]; grind)

variable (h : T.Additive Q t)
include h

theorem res_sum {G : ι → P → ℝ} (e : ∀ i, T.Eff (G i) ∧ Below (G i) z) (s : Finset ι) : F.res (∑ i ∈ s, G i) t = ∑ i ∈ s, F.res (G i) t := by
  have z₀ : T.Eff 0 ∧ Below 0 z := ⟨⟨zero_mem _, le_rfl⟩, .zero⟩
  induction s using Finset.cons_induction with
  | empty => simpa using f.res_add q h z₀.1 z₀.1 z₀.2 z₀.2
  | cons i s _ ih =>
    have := s.sum_induction G (fun D => T.Eff D ∧ Below D z) (fun _ _ => eff_below_add) z₀ fun i _ => e i
    rw [Finset.sum_cons, Finset.sum_cons, f.res_add q h (e i).1 this.1 (e i).2 this.2, ih]

theorem signed_eq (m : T.Small z u) (a : T.Eff D ∧ Below D z) (b : T.Eff D' ∧ Below D' z) (e : u = D - D') :
    F.signed u t = F.res D t - F.res D' t := by
  rw [signed, LinearMap.sub_apply, sub_eq_sub_iff_add_eq_add, ← f.res_add q h m.pos.1 b.1 m.pos.2 b.2, ← f.res_add q h a.1 m.neg.1 a.2 m.neg.2]
  congr 2; linear_combination e

theorem signed_nonneg (n : 0 ≤ u) : F.signed u t = F.res u t := by
  simpa [signed, n] using f.res_sum q h (G := Empty.elim) nofun ∅

theorem signed_add (a : T.Small z u) (b : T.Small z v) (c : T.Small z (u + v)) : F.signed (u + v) t = F.signed u t + F.signed v t := by
  rw [f.signed_eq q h c (eff_below_add a.pos b.pos) (eff_below_add a.neg b.neg) (by ring), f.res_add q h a.pos.1 b.pos.1 a.pos.2 b.pos.2,
    f.res_add q h a.neg.1 b.neg.1 a.neg.2 b.neg.2]
  exact add_sub_add_comm ..

theorem signed_X (a : T.Small z u) (b : T.Small z v) : F.signed u (T.op (X v) t) = F.signed v (T.op (X u) t) := by
  have {u v} (a : T.Small z u) (b : T.Small z v) : F.signed u (T.op (X v) t) = F.signed u (T.op (X (v ⊔ 0)) t - T.op (X (v ⊔ 0 - v)) t) :=
    f.signed_congr q a fun N m _ => eq_sub_of_add_eq (by rw [← q.op_X_add h m b.div b.neg.1.1, add_sub_cancel])
  have x {D D'} (a : T.Eff D ∧ Below D z) (b : T.Eff D' ∧ Below D' z) := f.res_X q h a.1 b.1 a.2 b.2
  rw [this a b, this b a]
  simp only [signed, map_sub, LinearMap.sub_apply]
  linear_combination x a.pos b.pos - x a.pos b.neg - x a.neg b.pos + x a.neg b.neg

end In
end Formal
end Sheaves

namespace Space
variable {Y : Space P} {ζ ζ' : Poly P}

theorem mem_small : u ∈ Y.small .univ z ↔ u ∈ Y.Div ∧ Below u z := by simp [small, Below]

theorem eventually_small (h : u ∈ Y.small .univ z) : ∀ᶠ T in Y.rich, T.Small z u := by
  filter_upwards [eventually_div h.1, eventually_div (sup_div h.1 (zero_mem _))] with T a b using ⟨a, b, (mem_small.1 h).2⟩

theorem eventually_signed_congr (d : S ∈ Y.Div) (h : u ∈ Y.small .univ z) : ∀ᶠ T in Y.rich, ∀ F : T.Formal z, F.In (T.LiesOn S) →
    ∀ t s, (∀ N, T.LiesOn (S ⊓ |u|) N → t N = s N) → F.signed u t = F.signed u s := by
  filter_upwards [eventually_small h, eventually_inf d (sup_div h.1 (neg_mem h.1))] with T a i F f t s e
  exact f.signed_congr (thick_liesOn _) a fun N m l => e N (i N m l)

theorem eventually_signed_sum {G : ι → P → ℝ} (s : Finset ι) (g : ∀ i ∈ s, G i ∈ Y.small .univ z) (h : u ∈ Y.small .univ z) :
    ∀ᶠ T in Y.rich, ∀ F : T.Formal z, F.In (T.LiesOn S) → ∀ t, T.Additive (T.LiesOn S) t →
      F.signed (∑ i ∈ s, G i + u) t = ∑ i ∈ s, F.signed (G i) t + F.signed u t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at g
    have m := add_mem (sum_mem g.2) h
    filter_upwards [ih g.2, eventually_small g.1, eventually_small m, eventually_small (add_mem g.1 m)] with T e a b c F f t k
    rw [Finset.sum_cons, Finset.sum_cons, add_assoc, f.signed_add (thick_liesOn _) k a b c, e F f t k, add_assoc]

def evalSum (F : T.Formal z) (t : T.Ob → ℝ) : ((P → ℝ) →₀ Poly P) →+ ℝ :=
  Finsupp.liftAddHom fun u => .mk' (fun ζ => F.signed u (T.op ζ t)) (by simp)

@[simp] theorem evalSum_single {F : T.Formal z} : evalSum F t (.single u ζ) = F.signed u (T.op ζ t) := Finsupp.liftAddHom_apply_single ..

variable (Y z S)

def relations : Submodule (Poly P) ((P → ℝ) →₀ Poly P) where
  carrier := {x | ∀ᶠ T : Sheaves P in Y.rich, ∀ F : T.Formal z, F.In (T.LiesOn S) → ∀ c t, T.IsTest (T.LiesOn S) c t → evalSum F t x = 0}
  zero_mem' := by simp
  add_mem' a b := by
    rw [Set.mem_ofPred_eq] at a b ⊢
    filter_upwards [a, b] with T a b F f c t k
    simp [a F f c t k, b F f c t k]
  smul_mem' ξ x a := by
    rw [Set.mem_ofPred_eq] at a ⊢
    filter_upwards [a] with T h F f c t k
    rw [← h F f _ _ ((thick_liesOn S).exists_op k ξ).choose_spec]
    clear a h
    induction x using Finsupp.induction_linear <;> simp_all [mul_comm ξ]

def rel (u : P → ℝ) : _ ⧸ Y.relations z S := Submodule.Quotient.mk (.single u 1)

variable {Y z S}

theorem smul_rel : ζ • Y.rel z S u = Submodule.Quotient.mk (.single u ζ) := by simp [rel, ← Submodule.Quotient.mk_smul]

theorem smul_rel_eq : ζ • Y.rel z S u = ζ' • Y.rel z S v ↔ ∀ᶠ T in Y.rich, ∀ F : T.Formal z, F.In (T.LiesOn S) →
    ∀ c t, T.IsTest (T.LiesOn S) c t → F.signed u (T.op ζ t) = F.signed v (T.op ζ' t) := by
  rw [smul_rel, smul_rel, Submodule.Quotient.eq]; simp [relations, sub_eq_zero]

theorem isRel (d : S ∈ Y.Div) : Y.IsRel S (Y.small .univ z) (Y.rel z S) where
  add a b := (Submodule.Quotient.eq _).2 <| by
    filter_upwards [eventually_small a, eventually_small b, eventually_small (add_mem a b)] with T a b c F f _ t k
    simp [f.signed_add (thick_liesOn _) k.additive a b c]
  swap a b := smul_rel_eq.2 <| by
    filter_upwards [eventually_small a, eventually_small b] with T a b F f _ t k using f.signed_X (thick_liesOn _) k.additive b a
  null {u ζ} a n := by
    rw [← zero_smul (Poly P) (Y.rel z S u), smul_rel_eq]
    filter_upwards [eventually_signed_congr d a, eventually_null n (inf_div d (sup_div a.1 (neg_mem a.1)))] with T e n F f c t k
    exact e F f _ _ fun N l => by simpa using n (k.mono fun _ l => l.mono fun _ _ => inf_le_left) l

end Space
end FormsAsCovers.Tests
