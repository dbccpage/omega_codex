import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.AlmostExact

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.RegularModule
open CategoryTheory Finset NefGradedModule
universe u
variable {M : Weights} {R : Type u} [Ring R] {P Q : NefGradedModule M R} {n : ℕ} {w : Finset (Fin n) → M.nef} {s : Fin n → M.S} {I : Finset (Fin n)} {i j : Fin n}

def sign (I : Finset (Fin n)) (i : Fin n) : ℤ := (-1) ^ #(I.filter (· < i))

@[simp] theorem sign_mul_self : sign I i * sign I i = 1 := by simp [sign, ← mul_pow]

theorem sign_insert (h : j ∉ I) : sign (insert j I) i = if j < i then -sign I i else sign I i := by
  rw [sign, filter_insert]; split_ifs <;> simp [sign, h, pow_succ]

theorem sign_erase (h : j ∈ I) : sign (I.erase j) i = if j < i then -sign I i else sign I i := by
  have := sign_insert (i := i) (I.notMem_erase j)
  rw [insert_erase h] at this; grind

variable (P w s) in
def kos : Module.End R (∀ I, P.obj (w I)) := .pi fun I => ∑ i ∈ I, sign I i • (P.act (w (I.erase i)) _ (s i) ∘ₗ .proj (I.erase i))

theorem koszul_eq (a μ) : P.koszul a μ s = kos P (fun I => a + #I • μ) s := rfl

theorem kos_apply (x I) : kos P w s x I = ∑ i ∈ I, sign I i • P.act _ _ (s i) (x (I.erase i)) := by simp [kos]

variable (w s) in
def Fits : Prop := ∀ {I : Finset (Fin n)} {i}, i ∈ I → s i ∈ M.sec (w I - w (I.erase i))

theorem fits {μ : M.nef} (h : ∀ i, s i ∈ M.sec μ) (a) : Fits (fun I => a + #I • μ) s := fun m => by
  simpa only [← card_erase_add_one m, succ_nsmul, ← add_assoc, AddSubmonoid.coe_add, add_sub_cancel_left] using h _

theorem Fits.kos_kos (h : Fits w s) (x) : kos P w s (kos P w s x) = 0 := by
  funext I
  let y (r J) := P.act (w J) (w I) r (x J)
  let t (a b) := (sign I a * sign (I.erase a) b) • y (s a * s b) ((I.erase a).erase b)
  have e : kos P w s (kos P w s x) I = ∑ p ∈ I.offDiag, t p.1 p.2 := by
    rw [sum_finset_product I.offDiag I I.erase (by grind)]
    simp only [kos_apply, t, map_sum, map_zsmul, smul_sum, mul_smul]
    exact sum_congr rfl fun a m => sum_congr rfl fun b k => by rw [P.act_act (h m) (h k)]
  refine e.trans (sum_involution (fun p _ => p.swap) (fun ⟨a, b⟩ m => ?_) (by grind) (by grind) (by simp))
  obtain ⟨m, k, o⟩ : a ∈ I ∧ b ∈ I ∧ a ≠ b := mem_offDiag.1 m
  simp only [t, Prod.swap, sign_erase m, sign_erase k, erase_right_comm (a := b), mul_comm (s b)]
  obtain l | l := o.lt_or_gt <;> simp [l, l.not_gt, mul_comm]

theorem Fits.range_le (h : Fits w s) : LinearMap.range (kos P w s) ≤ LinearMap.ker (kos P w s) := by rintro _ ⟨x, rfl⟩; exact h.kos_kos x

variable (w) in
def onPi (u : P ⟶ Q) : (∀ I, P.obj (w I)) →ₗ[R] ∀ I, Q.obj (w I) := .pi fun I => u.app _ ∘ₗ .proj I

@[simp] theorem onPi_apply (u : P ⟶ Q) (x I) : onPi w u x I = u.app _ (x I) := rfl

theorem ker_onPi (u : P ⟶ Q) : LinearMap.ker (onPi w u) = .pi .univ fun I => u.ker.obj (w I) := by ext; simp [funext_iff]

theorem range_onPi (u : P ⟶ Q) : LinearMap.range (onPi w u) = .pi .univ fun I => u.range.obj (w I) := by ext; simp [funext_iff, Classical.skolem]

theorem Fits.comm (h : Fits w s) (u : P ⟶ Q) : onPi w u ∘ₗ kos P w s = kos Q w s ∘ₗ onPi w u :=
  LinearMap.ext fun x => funext fun I => by simpa [kos_apply] using sum_congr rfl fun i m => by rw [u.comm (h m)]

variable [Length R]

theorem short (f : ∀ a, P.length a ≠ ⊤) (a) : Short R (P.obj a) := ⟨f a⟩

theorem Fits.exact_iff (h : Fits w s) (f : ∀ a, P.length a ≠ ⊤) :
    LinearMap.ker (kos P w s) ⊑ LinearMap.range (kos P w s) ↔ 2 * rlen (LinearMap.range (kos P w s)) = ∑ I, P.hilbert (w I) := by
  have := short f
  have e : _ = ∑ I, P.hilbert (w I) := (length_ker_add_range (kos P w s)).trans (realLength_pi _)
  have := realLength_mono (h.range_le (P := P))
  rw [Almost, lenMod_eq_zero, sup_of_le_left h.range_le]; constructor <;> intro <;> linarith

variable (P w) in
def part (p : ℕ → Prop) : Submodule R (∀ I, P.obj (w I)) := .pi {I | ¬p #I} fun _ => ⊥

omit [Length R] in
@[simp] theorem mem_part {p x} : x ∈ part P w p ↔ ∀ I, ¬p #I → x I = 0 := Iff.rfl

omit [Length R] in
theorem map_part {p q : ℕ → Prop} (e : ∀ k, p k ↔ q (k + 1)) : (part P w p).map (kos P w s) = part P w q ⊓ LinearMap.range (kos P w s) := by
  classical
  have e {I : Finset (Fin n)} {i} (m : i ∈ I) : p #(I.erase i) ↔ q #I := by rw [e, card_erase_add_one m]
  have k {x} (m : x ∈ part P w p) (I) (o : ¬q #I) : kos P w s x I = 0 :=
    (kos_apply ..).trans (sum_eq_zero fun i k => by simp [mem_part.1 m _ (mt (e k).1 o)])
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x m => ⟨k m, _, rfl⟩) ?_
  rintro _ ⟨m, x, rfl⟩
  have y : (fun I => if p #I then x I else 0) ∈ part P w p := fun I o => if_neg o
  refine ⟨_, y, funext fun I => ?_⟩
  by_cases o : q #I
  · rw [kos_apply, kos_apply]; exact sum_congr rfl fun i k => by rw [if_pos ((e k).2 o)]
  · exact (k y I o).trans (m I o).symm

theorem relLength_part (f : ∀ a, P.length a ≠ ⊤) (p) [DecidablePred p] : rlen (part P w p) = ∑ I, if p #I then P.hilbert (w I) else 0 := by
  have := short f
  have e := len_top_congr (LinearMap.iInfKerProjEquiv R (fun I => P.obj (w I)) (I := {I | p #I}) disjoint_compl_right (by simp))
  rw [len_top_coe] at e
  rw [← sum_filter, sum_subtype (p := (· ∈ {I | p #I})) _ (by simp)]
  refine .trans ?_ ((congrArg ENNReal.toReal e).trans (realLength_pi _))
  exact congrArg rlen (by ext; simp)

theorem Fits.euler (h : Fits w s) (f : ∀ a, P.length a ≠ ⊤) (x : LinearMap.ker (kos P w s) ⊑ LinearMap.range (kos P w s)) :
    ∑ I, (-1) ^ (n - #I) * P.hilbert (w I) = 0 := by
  have := short f
  let C (k) := part P w fun m => (n + m) % 2 = k
  have e (k l) (o : k + l = 1) : rlen (C k) = rlen (C k ⊓ LinearMap.range (kos P w s)) + rlen (C l ⊓ LinearMap.range (kos P w s)) := by
    rw [← length_inf_ker_add_map (kos P w s) (C k), map_part (q := fun m => (n + m) % 2 = l) (by omega)]
    exact congrArg (ENNReal.toReal · + _) ((x.inf_left _).len_le.antisymm (len_mono (inf_le_inf_left _ h.range_le)))
  rw [← show rlen (C 0) - rlen (C 1) = 0 by linarith [e 0 1 rfl, e 1 0 rfl], relLength_part f, relLength_part f, ← sum_sub_distrib]
  refine sum_congr rfl fun I _ => ?_
  have := card_finset_fin_le I
  rw [neg_one_pow_eq_pow_mod_two, show (n - #I) % 2 = (n + #I) % 2 by omega]
  obtain k | k := (n + #I).mod_two_eq_zero_or_one <;> simp [k]

end SteinbergRankThree.Bundles.Curves.RegularModule
