import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section
namespace QuaternionForms.Square
open scoped Pointwise ENNReal

class Stage (R : Type) [CommMonoid R] where
  (Λ N : Type)
  [ring : Ring Λ] [group : AddCommGroup N] [module : Module Λ N] [action : DistribMulAction R N] [comm : SMulCommClass R Λ N]
  smul_mem {L : Submodule Λ N} (r : R) {u : N} : u ∈ L → r • u ∈ L
  gauge : Gauge Λ

attribute [reducible, instance] Stage.ring Stage.group Stage.module Stage.action
attribute [instance] Stage.comm

variable {R : Type} [CommMonoid R] [Stage R] {ι : Type*}

variable (R) in
abbrev Sub := Submodule (Stage.Λ R) (Stage.N R)

def im (r : R) : Sub R := r • ⊤

@[inherit_doc] scoped notation "⟪" r "⟫" => im r

def col (L : Sub R) (r : R) : Sub R := L.comap (DistribSMul.toLinearMap _ _ r)

variable {A A' L L' T : Sub R} {f g h r s w : R} {u : Stage.N R} {a b c i j k m n B : ℕ}

theorem mem_smul : u ∈ r • L ↔ ∃ x ∈ L, r • x = u := .rfl
theorem mem_im : u ∈ ⟪r⟫ ↔ ∃ x, r • x = u := by simp [im, mem_smul]
@[simp] theorem smul_mem_im : r • u ∈ ⟪r⟫ := mem_im.2 ⟨u, rfl⟩
@[simp] theorem mem_col : u ∈ col L r ↔ r • u ∈ L := .rfl
theorem smul_le_iff : r • A ≤ L ↔ A ≤ col L r := Submodule.map_le_iff_le_comap
theorem smul_le_self : r • L ≤ L := smul_le_iff.2 fun _ => Stage.smul_mem (L := L) r
theorem le_col : L ≤ col L r := smul_le_iff.1 smul_le_self
@[gcongr] theorem smul_mono (l : A ≤ L) : r • A ≤ r • L := Submodule.map_mono l
@[gcongr] theorem col_mono (l : A ≤ L) : col A r ≤ col L r := Submodule.comap_mono l
theorem smul_le_im : r • L ≤ ⟪r⟫ := smul_mono le_top
theorem smul_sup : r • (A ⊔ L) = r • A ⊔ r • L := Submodule.map_sup ..
theorem smul_iSup {ι : Sort*} {A : ι → Sub R} : r • ⨆ i, A i = ⨆ i, r • A i := Submodule.map_iSup ..
@[simp] theorem smul_im : r • ⟪s⟫ = ⟪r * s⟫ := (mul_smul ..).symm
@[simp] theorem im_one : ⟪(1 : R)⟫ = ⊤ := one_smul ..
@[simp] theorem col_one : col L 1 = L := by ext; simp
theorem col_col : col (col L r) s = col L (r * s) := by ext; simp [mul_smul]
theorem im_le_col : ⟪s⟫ ≤ col L r ↔ ⟪r * s⟫ ≤ L := by rw [← smul_le_iff, smul_im]
theorem col_eq_top : col L r = ⊤ ↔ ⟪r⟫ ≤ L := by rw [eq_top_iff, ← smul_le_iff, im]
theorem im_mul_le_left : ⟪r * s⟫ ≤ ⟪r⟫ := smul_im (r := r) ▸ smul_le_im
theorem im_mul_le_right : ⟪r * s⟫ ≤ ⟪s⟫ := mul_comm s r ▸ im_mul_le_left
theorem im_le_of_dvd (d : r ∣ s) : ⟪s⟫ ≤ ⟪r⟫ := let ⟨_, e⟩ := d; e ▸ im_mul_le_left
theorem im_pow_le (l : a ≤ b) : ⟪r ^ b⟫ ≤ ⟪r ^ a⟫ := im_le_of_dvd (pow_dvd_pow _ l)
theorem im_pow_le_self (l : 0 < b) : ⟪r ^ b⟫ ≤ ⟪r⟫ := im_le_of_dvd (dvd_pow_self _ l.ne')

theorem im_mul_pow_le (l : a ≤ b) (o : m ≤ n) : ⟪r ^ b * s ^ n⟫ ≤ ⟪r ^ a * s ^ m⟫ :=
  im_le_of_dvd (mul_dvd_mul (pow_dvd_pow _ l) (pow_dvd_pow _ o))

theorem inf_im : L ⊓ ⟪r⟫ = r • col L r := by
  ext u; simp only [Submodule.mem_inf, mem_im, mem_smul, mem_col]; grind

theorem mem_sup_smul : u ∈ L ⊔ r • A ↔ ∃ x ∈ A, u - r • x ∈ L := by
  rw [Submodule.mem_sup]
  exact ⟨fun ⟨l, p, _, ⟨x, q, e⟩, o⟩ => ⟨x, q, by simpa [← o, ← e]⟩, fun ⟨x, p, q⟩ => ⟨_, q, _, ⟨x, p, rfl⟩, by simp⟩⟩

theorem mem_sup_im : u ∈ L ⊔ ⟪r⟫ ↔ ∃ x, u - r • x ∈ L := by simp [im, mem_sup_smul]

theorem le_sup_smul_col (l : A ≤ L ⊔ ⟪r⟫) : A ≤ L ⊔ r • col (L ⊔ A) r := fun u p => by
  obtain ⟨x, q⟩ := mem_sup_im.1 (l p)
  exact mem_sup_smul.2 ⟨x, by simpa using (L ⊔ A).sub_mem (Submodule.mem_sup_right p) (Submodule.mem_sup_left q), q⟩

scoped syntax "sups_close" : tactic
macro_rules | `(tactic| sups_close) => `(tactic| first
  | with_reducible exact le_rfl | with_reducible assumption | ((with_reducible apply im_pow_le); omega)
  | ((with_reducible apply im_pow_le_self); omega)
  | with_reducible exact smul_le_self | with_reducible exact im_mul_le_left | with_reducible exact im_mul_le_right
  | ((with_reducible apply le_sup_of_le_left); sups_close) | ((with_reducible apply le_sup_of_le_right); sups_close))

scoped macro "sups" : tactic => `(tactic| focus ((repeat' with_reducible apply sup_le) <;> try sups_close))

theorem mul_le_sup (p : ⟪f⟫ ≤ L ⊔ ⟪r⟫) (q : ⟪g⟫ ≤ L ⊔ ⟪s⟫) : ⟪f * g⟫ ≤ L ⊔ ⟪r * s⟫ := by
  grw [← smul_im, q, smul_sup, smul_im, mul_comm, ← smul_im, p, smul_sup, smul_im, mul_comm s]; sups

theorem prod_le_sup {t : Finset ι} {f g : ι → R} (p : ∀ i ∈ t, ⟪f i⟫ ≤ L ⊔ ⟪g i⟫) : ⟪∏ i ∈ t, f i⟫ ≤ L ⊔ ⟪∏ i ∈ t, g i⟫ := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t _ q => simp only [Finset.prod_cons, Finset.forall_mem_cons] at p ⊢; exact mul_le_sup p.1 (q p.2)

def Reg (L : Sub R) (r : R) : Prop := col L r ≤ L

namespace Reg

theorem one : Reg L 1 := col_one.le
theorem mul (p : Reg L r) (q : Reg L s) : Reg L (r * s) := by rw [Reg, ← col_col]; exact (col_mono p).trans q
theorem pow (p : Reg L r) (n : ℕ) : Reg L (r ^ n) := by induction n <;> simp [pow_succ, one, mul, *]
theorem prod {t : Finset ι} {f : ι → R} (p : ∀ i ∈ t, Reg L (f i)) : Reg L (∏ i ∈ t, f i) := Finset.prod_induction f _ (fun _ _ => mul) one p

theorem col_smul (p : Reg L r) : col (L ⊔ r • A) r = L ⊔ A := by
  refine le_antisymm (fun u q => ?_) (smul_le_iff.1 (by rw [smul_sup]; sups))
  obtain ⟨x, m, q⟩ := mem_sup_smul.1 (mem_col.1 q)
  simpa using Submodule.add_mem_sup (p (x := u - x) (by simpa [smul_sub])) m

theorem col_pow (p : Reg L r) (a b : ℕ) : col (L ⊔ ⟪r ^ (a + b)⟫) (r ^ a) = L ⊔ ⟪r ^ b⟫ := by rw [pow_add, ← smul_im, (p.pow a).col_smul]

theorem inf_le (p : Reg (L ⊔ ⟪s⟫) r) : (L ⊔ ⟪r⟫) ⊓ (L ⊔ ⟪s⟫) ≤ L ⊔ ⟪r * s⟫ := by
  have : col (L ⊔ (L ⊔ ⟪r⟫) ⊓ (L ⊔ ⟪s⟫)) r ≤ L ⊔ ⟪s⟫ := (col_mono (by order)).trans p
  refine (le_sup_smul_col inf_le_left).trans ?_
  grw [this, smul_sup, smul_im]; sups

end Reg

def Lat (L : Sub R) (w : R) : Prop := ∀ ⦃g : R⦄ ⦃t : ℕ⦄, ⟪w ^ t⟫ ≤ L ⊔ ⟪g⟫ → Reg L g

theorem Lat.reg (p : Lat L w) : Reg L w := p (t := 1) (by simp)

theorem Lat.of_le (p : Lat L w) (l : ⟪w ^ m⟫ ≤ L ⊔ ⟪r⟫) : Lat L r := fun g t o => p (t := m * t) <| by
  have : ⟪w ^ (m * t)⟫ ≤ L ⊔ ⟪r ^ t⟫ := by simpa [pow_mul] using prod_le_sup (t := .range t) fun _ _ => l
  order

theorem Lat.pow (p : Lat L w) (m : ℕ) : Lat L (w ^ m) := p.of_le le_sup_right

theorem le_of_chains {J P : ℕ → Sub R} (aJ : Antitone J) (mP : Monotone P) (z : A ≤ J 0) (l : ∀ j < n, A ≤ J (j + 1) ⊔ P j)
    (t : ∀ j < n, J j ⊓ P j ≤ T) : A ≤ J n ⊔ T := by
  suffices A ≤ J n ⊔ T ⊓ P n by order
  induction n with
  | zero => order
  | succ n q =>
    intro u m
    obtain ⟨x, mx, y, my, rfl⟩ := Submodule.mem_sup.1 (q (by grind) (by grind) m)
    obtain ⟨x', mx', y', my', e⟩ := Submodule.mem_sup.1 (l n n.lt_succ_self m)
    have : y' - y = x - x' := by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm]
    have := t n n.lt_succ_self ⟨this ▸ (J n).sub_mem mx (aJ n.le_succ mx'), (P n).sub_mem my' my.2⟩
    exact e ▸ Submodule.add_mem_sup mx' ⟨by simpa using T.add_mem this my.1, mP n.le_succ my'⟩

theorem split_chain {J : ℕ → Sub R} {s : ℕ → ℕ} (aJ : Antitone J) (as : Antitone s) (p : ∀ j, Reg (J j) w) (z : A ≤ J 0)
    (l : ∀ j < n, A ≤ J (j + 1) ⊔ ⟪w ^ s j⟫) (t : ∀ j < n, w ^ s j • J j ≤ T) : A ≤ J n ⊔ T :=
  le_of_chains aJ (fun _ _ o => im_pow_le (as o)) z l fun j o => inf_im.trans_le ((smul_mono ((p j).pow _)).trans (t j o))

def pw (f w : R) (i c : ℕ) : Sub R := ⨆ j : ℕ, ⟪f ^ j * w ^ (c - j * i)⟫

theorem monomial_le_weightedPow (l : c ≤ j * i + m) : ⟪f ^ j * w ^ m⟫ ≤ pw f w i c := le_iSup_of_le j (im_mul_pow_le le_rfl (by omega))
theorem le_weightedPow_left (l : c ≤ j * i) : ⟪f ^ j⟫ ≤ pw f w i c := by simpa using monomial_le_weightedPow (f := f) (w := w) (m := 0) l
theorem le_weightedPow_right (l : c ≤ m) : ⟪w ^ m⟫ ≤ pw f w i c := by simpa using monomial_le_weightedPow (f := f) (w := w) (j := 0) (i := i) (m := m) (c := c) (by omega)
theorem weightedPow_anti (l : a ≤ c) : pw f w i c ≤ pw f w i a := iSup_le fun _ => monomial_le_weightedPow (by omega)

theorem weightedPow_le (l : ∀ a b, a + b = c → ⟪f ^ a * w ^ b⟫ ≤ T) : pw f w 1 c ≤ T :=
  iSup_le fun j => (im_mul_pow_le (min_le_left j c) le_rfl).trans (l _ _ (by omega))

theorem pw_le_pow_sup_pow (j : ℕ) : pw f w i c ≤ ⟪f ^ (j + 1)⟫ ⊔ ⟪w ^ (c - j * i)⟫ := iSup_le fun k => by
  obtain l | l := le_or_gt k j
  · have := Nat.mul_le_mul_right i l; exact im_mul_le_right.trans (by sups)
  · exact im_mul_le_left.trans (by sups)

theorem le_sup_weightedPow (p : ∀ j, Reg (L ⊔ ⟪f ^ j⟫) w) (l : ∀ j < n, A ≤ L ⊔ ⟪f ^ (j + 1)⟫ ⊔ ⟪w ^ (c - j * i)⟫) : A ≤ L ⊔ ⟪f ^ n⟫ ⊔ pw f w i c := by
  refine (split_chain (J := fun j => L ⊔ ⟪f ^ j⟫) (T := L ⊔ pw f w i c) (fun _ _ _ => by dsimp only; sups)
    (fun _ _ _ => by gcongr) p (by simp) l fun j _ => ?_).trans (by sups)
  rw [smul_sup, smul_im, mul_comm (w ^ _)]; exact sup_le_sup smul_le_self (monomial_le_weightedPow (by omega))

theorem monomial_smul_weightedPow (l : a ≤ j * i + m + c) : (f ^ j * w ^ m) • pw f w i c ≤ pw f w i a := by
  rw [pw, smul_iSup]; refine iSup_le fun k => ?_
  rw [smul_im, mul_mul_mul_comm, ← pow_add, ← pow_add]; exact monomial_le_weightedPow (by rw [add_mul]; omega)

theorem smul_le_sup_weightedPow (p : ⟪g⟫ ≤ L ⊔ pw f w i a) (q : A ≤ L ⊔ pw f w i b) (l : c ≤ a + b) : g • A ≤ L ⊔ pw f w i c := by
  grw [q, smul_sup]; sups
  rw [pw, smul_iSup]; refine iSup_le fun k => ?_
  grw [smul_im, mul_comm g, ← smul_im, p, smul_sup]; exact sup_le_sup smul_le_self (monomial_smul_weightedPow (by omega))

theorem prod_le_sup_weightedPow {t : Finset ι} {g : ι → R} {c : ι → ℕ} (p : ∀ k ∈ t, ⟪g k⟫ ≤ L ⊔ pw f w i (c k)) :
    ⟪∏ k ∈ t, g k⟫ ≤ L ⊔ pw f w i (∑ k ∈ t, c k) := by
  induction t using Finset.cons_induction with
  | empty => exact le_sup_of_le_right (by simpa using le_weightedPow_right (f := f) (w := w) (i := i) (le_refl 0))
  | cons k t _ q => simp only [Finset.prod_cons, Finset.sum_cons, Finset.forall_mem_cons, ← smul_im] at p ⊢; exact smul_le_sup_weightedPow p.1 (q p.2) le_rfl

end QuaternionForms.Square
