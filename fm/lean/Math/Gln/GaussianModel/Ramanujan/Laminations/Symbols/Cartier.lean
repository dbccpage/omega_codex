import Gln.GaussianModel.Ramanujan.Laminations.Germs.Basic
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius

noncomputable section

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {p : ℕ} [hp : Fact p.Prime] [CharP k p] {e : ℕ}
  {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] {J J' : Ideal X.A} {y : X.Point}

variable (p) in
theorem exists_width (h : J.FG) : ∃ r, ∀ e, J ^ (p ^ e * r) ≤ J.map (frob X.A p e) := by
  induction J, h using Submodule.fg_induction with
  | singleton a => exact ⟨1, fun e => by simp [Ideal.span_singleton_pow, Ideal.map_span]⟩
  | sup I J _ _ a b =>
    obtain ⟨r, a⟩ := a
    obtain ⟨s, b⟩ := b
    exact ⟨r + s, fun e => by rw [mul_add, Ideal.map_sup]; exact Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup (a e) (b e))⟩

variable (X) in
def IsRoot (Q : ℕ) (κ : M →+ N) : Prop := ∀ (a : X.A) m, κ (a ^ Q • m) = a • κ m

theorem IsRoot.mem {κ : M →+ N} (h : IsRoot X (p ^ e) κ) (l : J' ≤ J.map (frob X.A p e)) {m} (hm : m ∈ (J' • ⊤ : Submodule X.A M)) :
    κ m ∈ (J • ⊤ : Submodule X.A N) := by
  refine Submodule.smul_induction_on hm ?_ fun _ _ a b => by rw [map_add]; exact add_mem a b
  rintro a ha m -
  replace ha := l ha
  induction ha using Submodule.span_induction generalizing m with
  | mem _ ha => obtain ⟨a, ha, rfl⟩ := ha; rw [frob_apply, h]; exact Submodule.smul_mem_smul ha trivial
  | zero => simp
  | add _ _ _ _ a b => rw [add_smul, map_add]; exact add_mem (a m) (b m)
  | smul c _ _ a => rw [smul_eq_mul, mul_comm, mul_smul]; exact a _

omit [CharP k p] in
variable (p e) in
theorem pow_pred_mul (a : X.A) : a ^ (p ^ e - 1) * a = a ^ p ^ e := pow_sub_one_mul (pow_ne_zero _ hp.out.ne_zero) a

omit [CharP k p] in
variable (p e) in
theorem pred_smul_add (g : X.G) : (p ^ e - 1) • g + g = p ^ e • g := (add_comm ..).trans (sub_one_nsmul_add (pow_ne_zero _ hp.out.ne_zero) g)

omit [CharP k p] in
variable (p e) in
theorem exists_pow_fraction (z : y.Germ J ⊗[X.A] M) : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ m, s.val ^ p ^ e • z = 1 ⊗ₜ m := by
  obtain ⟨s, hs, m, h⟩ := Point.exists_fraction z
  exact ⟨s, hs, s.val ^ (p ^ e - 1) • m, by rw [tmul_smul, ← h, smul_smul, pow_pred_mul]⟩

variable (y) in
theorem IsRoot.exists_germ {κ : M →+ N} (h : IsRoot X (p ^ e) κ) (l : J' ≤ J.map (frob X.A p e)) :
    ∃ f : y.Germ J' ⊗[X.A] M →+ y.Germ J ⊗[X.A] N, IsRoot X (p ^ e) f ∧ ∀ m, f (1 ⊗ₜ m) = 1 ⊗ₜ κ m := by
  have same {m n : M} (z : (1 : y.Germ J') ⊗ₜ[X.A] m = 1 ⊗ₜ n) : (1 : y.Germ J) ⊗ₜ[X.A] κ m = 1 ⊗ₜ κ n := by
    rw [← sub_eq_zero, ← tmul_sub, Point.one_tmul_eq_zero] at z ⊢
    obtain ⟨s, hs, z⟩ := z
    exact ⟨s, hs, by rw [← map_sub, ← h, ← pow_pred_mul, mul_smul]; exact h.mem l (Submodule.smul_mem _ _ z)⟩
  have (z : y.Germ J' ⊗[X.A] M) : ∃ w : y.Germ J ⊗[X.A] N, ∀ (a : X.A) m, a ^ p ^ e • z = 1 ⊗ₜ m → a • w = 1 ⊗ₜ κ m := by
    obtain ⟨s, hs, n, hn⟩ := exists_pow_fraction p e z
    obtain ⟨w, hw⟩ := ((Point.isUnit_germ (J := J) hs).smul_bijective).2 ((1 : y.Germ J) ⊗ₜ[X.A] κ n)
    simp only [algebraMap_smul] at hw
    refine ⟨w, fun a m hm => (Point.germ_cancel hs).1 ?_⟩
    rw [smul_comm, hw, ← tmul_smul, ← tmul_smul, ← h, ← h]
    exact same (by rw [tmul_smul, tmul_smul, ← hn, ← hm, smul_comm])
  choose f hf using this
  refine ⟨.mk' f fun z w => ?_, fun a z => ?_, fun m => by simpa using hf (1 ⊗ₜ m) 1 m⟩ <;> obtain ⟨s, hs, m, hm⟩ := exists_pow_fraction p e z
  · obtain ⟨t, ht, n, hn⟩ := exists_pow_fraction p e w
    have a : (s.val * t.val) ^ p ^ e • z = 1 ⊗ₜ (t.val ^ p ^ e • m) := by rw [tmul_smul, ← hm, smul_smul, mul_comm, mul_pow]
    have b : (s.val * t.val) ^ p ^ e • w = 1 ⊗ₜ (s.val ^ p ^ e • n) := by rw [tmul_smul, ← hn, smul_smul, mul_pow]
    rw [← Point.germ_cancel (s := s * t) (y.isPrime.mul_notMem hs ht), Form.val_mul, smul_add, hf _ _ _ a, hf _ _ _ b, ← tmul_add, ← map_add]
    exact hf _ _ _ (by rw [smul_add, a, b, tmul_add])
  · rw [← Point.germ_cancel hs, AddMonoidHom.mk'_apply, smul_comm, hf _ _ _ hm, ← tmul_smul, ← h]
    exact hf _ _ _ (by rw [smul_comm, hm, tmul_smul])

omit [CharP k p] in
theorem exists_pow_agree {M : X.Mod} {g φ} (h : φ ∈ C.formal M (p ^ e • g)) (y : X.Point) (n γ) :
    ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ m ∈ M.deg (p ^ e • (g + s.deg)), C.Agree y n γ (s.val ^ p ^ e • φ) (C.toGerms m) := by
  obtain ⟨s, hs, m, hm, a⟩ := h y n γ
  refine ⟨s, hs, s.val ^ (p ^ e - 1) • m, M.smul_mem' (X.pow_mem s.mem _) hm (by rw [smul_add, ← pred_smul_add p e s.deg]; abel),
    fun x z l i o δ d => ?_⟩
  simp only [map_smul, Pi.smul_apply, ← a x z l i o δ d, smul_smul, pow_pred_mul]

variable [IsNoetherianRing X.A]

variable (p) in
def width (J : Ideal X.A) : ℕ := (exists_width p (IsNoetherian.noetherian J)).choose

variable (p e) in
theorem pow_width_le (J : Ideal X.A) (n : ℕ) : J ^ (p ^ e * (width p J * n)) ≤ (J ^ n).map (frob X.A p e) := by
  rw [← mul_assoc, pow_mul, Ideal.map_pow]
  exact Ideal.pow_right_mono ((exists_width p (IsNoetherian.noetherian J)).choose_spec e) n

namespace IsRoot

variable {κ : M →+ N} (h : IsRoot X (p ^ e) κ)

variable (C) in
def germ (y : X.Point) (n : ℕ) : y.Germ (C.I ^ (p ^ e * (width p C.I * n))) ⊗[X.A] M →+ y.Germ (C.I ^ n) ⊗[X.A] N :=
  (h.exists_germ y (pow_width_le p e C.I n)).choose

theorem isRoot_germ (y : X.Point) (n : ℕ) : IsRoot X (p ^ e) (h.germ C y n) := (h.exists_germ y (pow_width_le p e C.I n)).choose_spec.1

variable (C) in
def germs : C.Germs M →+ C.Germs N := .mk' (fun φ y n γ => h.germ C y n (φ y _ γ)) fun _ _ => funext₃ fun _ _ _ => map_add ..

theorem isRoot_germs : IsRoot X (p ^ e) (h.germs C) := fun a _ => funext₃ fun y n _ => h.isRoot_germ y n a _

theorem shift_germs (γ φ) : C.shift γ (h.germs C φ) = h.germs C (C.shift γ φ) := rfl

theorem smul_germs {φ : C.Germs M} {n γ m} {a : X.A} (H : a ^ p ^ e • φ y (p ^ e * (width p C.I * n)) γ = 1 ⊗ₜ m) :
    a • h.germs C φ y n γ = 1 ⊗ₜ κ m :=
  (h.isRoot_germ y n a _).symm.trans ((congrArg _ H).trans ((h.exists_germ y (pow_width_le p e C.I n)).choose_spec.2 m))

theorem germs_toGerms (m : M) : h.germs C (C.toGerms m) = C.toGerms (κ m) :=
  funext₃ fun _ _ _ => (one_smul X.A _).symm.trans (h.smul_germs (by simp))

theorem mapGerms_germs {l : M →ₗ[X.A] M} {l' : N →ₗ[X.A] N} (H : ∀ m, κ (l m) = l' (κ m)) (φ) :
    h.germs C (C.mapGerms l φ) = C.mapGerms l' (h.germs C φ) := funext₃ fun y n γ => by
  obtain ⟨s, hs, m, hm⟩ := exists_pow_fraction p e (φ y (p ^ e * (width p C.I * n)) γ)
  rw [← Point.germ_cancel hs, mapGerms_apply, ← map_smul, h.smul_germs hm, LinearMap.lTensor_tmul, ← H]
  exact h.smul_germs (by rw [mapGerms_apply, ← map_smul, hm, LinearMap.lTensor_tmul])

theorem germs_mem {M N : X.Mod} {κ : M →+ N} (h : IsRoot X (p ^ e) κ) {b g φ} (H : ∀ g, ∀ m ∈ M.deg (p ^ e • g), κ m ∈ N.deg (g + b))
    (hφ : φ ∈ C.formal M (p ^ e • g)) : h.germs C φ ∈ C.formal N (g + b) := fun y n γ => by
  obtain ⟨s, hs, m, hm, a⟩ := exists_pow_agree hφ y (p ^ e * (width p C.I * n)) γ
  exact ⟨s, hs, κ m, add_right_comm g s.deg b ▸ H _ m hm, fun x z l i o δ d => h.smul_germs (a x z l _ (by gcongr) δ d)⟩

end IsRoot

end RamanujanBound.Symbols
