import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.Inertia
import Gln.GaussianModel.QuaternionForms.Ramification.Herbrand

noncomputable section
namespace QuaternionForms.Local.Fields
open WeilGroup Polynomial MulAction Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {x y t π : PadicAlgCl p} {f n : ℕ} {v w θ : WeilGroup p} {H J K : Subgroup (WeilGroup p)}

theorem exists_separation (S : Finset 𝕂) : ∃ r > 0, ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ r → x = y := by
  refine Filter.Eventually.exists_gt (S.eventually_all.2 fun x _ => S.eventually_all.2 fun y _ => ?_)
  by_cases e : x = y
  exacts [by simp [e], (gt_mem_nhds (norm_sub_pos_iff.2 e)).mono fun r a b => absurd b a.not_ge]

def conj (J : Subgroup 𝕎) (x : 𝕂) : Finset 𝕂 := ((finite_conjugates x).subset (t := orbit J x) fun _ ⟨w, e⟩ => ⟨gal w.1, e⟩).toFinset

theorem mem_conj : y ∈ conj J x ↔ ∃ w ∈ J, w • x = y :=
  (Set.Finite.mem_toFinset _).trans ⟨fun ⟨w, e⟩ => ⟨w, w.2, e⟩, fun ⟨w, m, e⟩ => ⟨⟨w, m⟩, e⟩⟩

theorem forall_conj {P : 𝕂 → Prop} : (∀ y ∈ conj J x, P y) ↔ ∀ w ∈ J, P (w • x) := by simp only [mem_conj]; exact Set.forall_mem_image
theorem self_mem_conj : x ∈ conj J x := mem_conj.2 ⟨1, J.one_mem, one_smul _ _⟩

theorem smul_mem_conj (m : w ∈ J) : ∀ y ∈ conj J x, w • y ∈ conj J x :=
  forall_conj.2 fun _ k => mem_conj.2 ⟨_, J.mul_mem m k, mul_smul _ _ _⟩

theorem card_conj : (conj J x).card = (stabilizer 𝕎 x).relIndex J := (Set.ncard_eq_toFinset_card _ _).symm.trans (index_stabilizer J x).symm

theorem prod_conj {A : Type*} [CommMonoid A] (m : w ∈ J) (g : 𝕂 → A) : ∏ y ∈ conj J x, g (w • y) = ∏ y ∈ conj J x, g y :=
  Finset.prod_nbij' _ _ (smul_mem_conj m) (smul_mem_conj (J.inv_mem m)) (fun _ _ => inv_smul_smul _ _) (fun _ _ => smul_inv_smul _ _) fun _ _ => rfl

def minimal (J : Subgroup 𝕎) (x : 𝕂) : Polynomial 𝕂 := ∏ y ∈ conj J x, (X - C y)

theorem minimal_mem (n) : (minimal J x).coeff n ∈ fixed J := mem_fixed.2 fun w m => by
  rw [← coeff_smul, minimal, Finset.smul_prod']
  simp only [smul_sub, smul_X, smul_C]; rw [prod_conj m (X - C ·)]

theorem minimal_le (l : ‖x‖ ≤ 1) (n) : ‖(minimal J x).coeff n‖ ≤ 1 := by
  obtain ⟨P, e⟩ : minimal J x ∈ (mapRingHom (integers p).subtype).range :=
    Subring.prod_mem _ (forall_conj.2 fun w _ => ⟨X - C ⟨w • x, (norm_act w x).trans_le l⟩, by simp⟩)
  rw [← e, coe_mapRingHom, coeff_map]; exact (P.coeff n).2

theorem norm_minimal : ‖(minimal J x).coeff 0‖ = ‖x‖ ^ (conj J x).card := by
  rw [minimal, coeff_zero_prod, norm_prod]; exact Finset.prod_eq_pow_card (forall_conj.2 fun w _ => by simp)

structure Inertial (J : Subgroup 𝕎) : Prop where
  isOpen : IsOpen (J : Set 𝕎)
  le : J ≤ 𝕀

theorem inertial_top : Inertial 𝕀 := ⟨isOpen_inertia, le_rfl⟩
theorem inertial (M : IntermediateField ℚ_[p] 𝕂) [FiniteDimensional ℚ_[p] M] : Inertial (inertiaOf M) := ⟨isOpen_inertiaOf, inf_le_right⟩

namespace Inertial
variable (j : Inertial J)
include j

theorem inf (o : IsOpen (H : Set 𝕎)) : Inertial (H ⊓ J) := ⟨o.inter j.isOpen, inf_le_right.trans j.le⟩
theorem adjoin (x : 𝕂) : Inertial (stabilizer 𝕎 x ⊓ J) := j.inf (isOpen_stabilizer x)
theorem compact : IsCompact (J : Set 𝕎) := isCompact_inertia.of_isClosed_subset (J.isClosed_of_isOpen j.isOpen) j.le
theorem index_ne : J.relIndex 𝕀 ≠ 0 := relIndex_ne_zero_of_isOpen j.isOpen isCompact_inertia

theorem mem_of_fixed (h : ∀ x ∈ fixed J, ‖x‖ ≤ 1 → w • x = x) : w ∈ J := by
  refine (mem_map_iff_mem gal_injective).1 <|
    (InfiniteGalois.fixingSubgroup_fixedField ⟨J.map gal, (j.compact.image continuous_gal).isClosed⟩).le fun x => ?_
  obtain l | l := le_total ‖x.1‖ 1
  · exact h _ x.2 l
  · simpa [smul_def] using h _ ((fixed J).inv_mem x.2) (by simpa using inv_le_one_of_one_le₀ l)

theorem exists_order (m : x ∈ fixed J) (l : ‖x‖ < 1) (z : x ≠ 0) : ∃ n : ℕ, ‖x‖ ^ J.relIndex 𝕀 = ‖(p : 𝕂)‖ ^ (n + 1) := by
  obtain ⟨a, e⟩ := relIndex_dvd_of_le_left 𝕀 (show J ≤ stabilizer 𝕎 x from mem_fixed.1 m)
  obtain ⟨b, h⟩ := uniformiser_p.exists_pow (minimal_mem (x := x) 0) (minimal_le l.le 0) (by rw [← norm_pos_iff, norm_minimal]; positivity)
  have h : ‖x‖ ^ J.relIndex 𝕀 = ‖(p : 𝕂)‖ ^ (b * a) := by rw [e, pow_mul, pow_mul, ← h, norm_minimal, card_conj]
  generalize b * a = n at h
  cases n
  exacts [absurd h (pow_lt_one₀ (norm_nonneg _) l j.index_ne).ne, ⟨_, h⟩]

theorem exists_uniformiser : ∃ π, Uniformiser (fixed J) π := by
  classical
  have h : ∃ n : ℕ, ∃ x ∈ fixed J, ‖x‖ < 1 ∧ ‖x‖ ^ J.relIndex 𝕀 = ‖(p : 𝕂)‖ ^ (n + 1) :=
    (j.exists_order (natCast_mem _ p) norm_p_lt (norm_pos_iff.1 norm_p_pos)).imp fun n e => ⟨_, natCast_mem _ p, norm_p_lt, e⟩
  obtain ⟨π, m, l, e⟩ := Nat.find_spec h
  refine ⟨π, m, l, fun x m l => ?_⟩
  by_cases z : x = 0
  · simp [z]
  obtain ⟨n, k⟩ := j.exists_order m l z
  refine le_of_pow_le_pow_left₀ j.index_ne (norm_nonneg _) ?_
  rw [e, k]; exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le (Nat.succ_le_succ (Nat.find_min' h ⟨x, m, l, k⟩))

variable (u : Uniformiser (fixed J) π)
include u

theorem move_le (i : w ∈ 𝕀) (m : x ∈ fixed J) (l : ‖x‖ ≤ 1) : ‖w • x - x‖ ≤ ‖w • π - π‖ :=
  have _ := j; u.move_le (fun _ _ h => h.inertia i) m l

theorem smul_eq_iff (i : w ∈ 𝕀) : w • π = π ↔ w ∈ J :=
  ⟨fun e => j.mem_of_fixed fun x m l => by simpa [e, sub_eq_zero] using j.move_le u i m l, mem_fixed.1 u.mem w⟩

theorem card_conj (l : H ≤ 𝕀) : (conj H π).card = J.relIndex H := by
  rw [Fields.card_conj]; exact congrArg index (Subgroup.ext fun w => j.smul_eq_iff u (l w.2))

theorem pow_index : ‖π‖ ^ J.relIndex 𝕀 = ‖(p : 𝕂)‖ := by
  classical
  obtain ⟨n, k⟩ := j.exists_order u.mem u.lt u.ne
  refine (k.trans_le (pow_le_of_le_one (norm_nonneg _) norm_p_lt.le n.succ_ne_zero)).antisymm ?_
  obtain ⟨e, h⟩ := u.exists_pow (natCast_mem _ p) norm_p_lt.le (norm_pos_iff.1 norm_p_pos)
  have pos : 0 < e := Nat.pos_of_ne_zero fun z => (norm_p_lt (p := p)).ne (by rw [h, z, pow_zero])
  have near (n : ℕ) : ∃ P : Polynomial 𝕂, P.IsMonicOfDegree e ∧ (∀ w ∈ 𝕀, P.eval (w • π) = w • P.eval π) ∧ ‖P.eval π‖ ≤ ‖π‖ ^ n := by
    induction n with
    | zero => exact ⟨X ^ e, isMonicOfDegree_X_pow _ _, fun w _ => by simp, by simpa using pow_le u.lt.le e⟩
    | succ n ih =>
      obtain ⟨P, a, b, c⟩ := ih
      by_cases z : P.eval π = 0
      · exact ⟨P, a, b, by simp [z]⟩
      have m : P.eval π ∈ fixed J := mem_fixed.2 fun w m => by rw [← b w (j.le m), mem_fixed.1 u.mem w m]
      obtain ⟨k, l⟩ := u.exists_pow m (c.trans (pow_le_one₀ u.pos.le u.lt.le)) z
      have ny : ‖(p : 𝕂) ^ (k / e) * π ^ (k % e)‖ = ‖P.eval π‖ := by rw [l, norm_mul, norm_pow, norm_pow, h, ← pow_mul, ← pow_add, Nat.div_add_mod]
      have zy := norm_pos_iff.1 (ny ▸ norm_pos_iff.2 z)
      obtain ⟨t, r, s⟩ := exists_teich (x := P.eval π / ((p : 𝕂) ^ (k / e) * π ^ (k % e))) (by rw [norm_div, ny]; exact div_self_le_one _)
      refine ⟨P - monomial (k % e) (t * p ^ (k / e)), a.sub ((natDegree_monomial_le _).trans_lt (Nat.mod_lt _ pos)), fun w m => ?_, ?_⟩
      · simp [b w m, smul_sub, r.inertia m, show w • (p : 𝕂) = p from map_natCast (gal w) p]
      rw [eval_sub, eval_monomial, mul_assoc, pow_succ']
      refine (u.le_mul (sub_mem m (mul_mem (r.mem_fixed j.le) (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem u.mem _)))) m ?_).trans (by gcongr)
      rwa [div_sub' zy, norm_div, ny, div_lt_one (norm_pos_iff.2 z), mul_comm] at s
  obtain ⟨r, pos', sep⟩ := exists_separation (conj 𝕀 π)
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (pow_pos pos' e) u.lt
  obtain ⟨P, a, b, c⟩ := near n
  choose! g root close using (forall_conj (P := fun x => ∃ y, P.eval y = 0 ∧ ‖x - y‖ < r)).2 fun w m =>
    exists_root_near (x := w • π) a.monic pos'.le (by rw [b w m, norm_act, a.natDegree_eq]; exact c.trans_lt l)
  rw [h, ← j.card_conj u le_rfl, ← a.natDegree_eq]
  refine pow_le_pow_of_le_one u.pos.le u.lt.le (le_trans ?_ ((Multiset.toFinset_card_le _).trans P.card_roots'))
  exact Finset.card_le_card_of_injOn g (fun x m => by simp [a.ne_zero, root x m]) fun x m y k e =>
    sep x m y k (near_lt (close x m) (e ▸ rev_lt (close y k))).le

theorem pow_relIndex (k : Inertial K) (l : K ≤ J) (v : Uniformiser (fixed K) x) : ‖x‖ ^ K.relIndex J = ‖π‖ := by
  rw [← pow_left_inj₀ (by positivity) (norm_nonneg _) j.index_ne, ← pow_mul, relIndex_mul_relIndex _ _ _ l j.le, j.pow_index u, k.pow_index v]

theorem eisenstein {P : Polynomial 𝕂} (d : P.IsMonicOfDegree n) (root : ∀ w ∈ J, P.eval (w • x) = 0)
    (m : y ∈ fixed (stabilizer 𝕎 x ⊓ J)) (e : ‖y‖ ^ n = ‖π‖) :
    Uniformiser (fixed (stabilizer 𝕎 x ⊓ J)) y ∧ (stabilizer 𝕎 x ⊓ J).relIndex J = n ∧ ∀ z, P.eval z = 0 → ∃ w ∈ J, w • x = z := by
  classical
  obtain ⟨z, v⟩ := (j.adjoin x).exists_uniformiser
  have h := j.pow_relIndex u (j.adjoin x) inf_le_right v
  rw [inf_relIndex_right, ← Fields.card_conj] at h ⊢
  have sub : conj J x ⊆ P.roots.toFinset := fun y => (forall_conj (P := (· ∈ P.roots.toFinset))).2 (fun w m => by simp [d.ne_zero, root w m]) y
  have few := (Multiset.toFinset_card_le _).trans (P.card_roots'.trans d.natDegree_eq.le)
  have l : ‖y‖ < 1 := lt_of_pow_lt_pow_left₀ n zero_le_one (by simpa [e] using u.lt)
  have c : (conj J x).card = n := ((Finset.card_le_card sub).trans few).antisymm <|
    (pow_le_pow_iff_right_of_lt_one₀ v.pos v.lt).1 (by rw [h, ← e]; gcongr; exact v.max y m l)
  refine ⟨v.of_norm m ((pow_left_inj₀ (n := n) (norm_nonneg _) (norm_nonneg _) (c ▸ Finset.card_ne_zero_of_mem self_mem_conj)).1
    (by rw [e, ← h, c])), c, fun z r => mem_conj.1 ?_⟩
  simp [Finset.eq_of_subset_of_card_le sub (c ▸ few), d.ne_zero, r]

omit u

theorem exists_uniformiser_fixed (n : θ ∈ normalizer (J : Set 𝕎)) (d : deg θ = f) (pos : 0 < f) : ∃ π, Uniformiser (fixed J) π ∧ θ • π = π := by
  obtain ⟨π, u⟩ := j.exists_uniformiser
  obtain ⟨k, kp, -, e, -⟩ := exists_pow_mem_of_relIndex_ne_zero (H := stabilizer 𝕎 π) (K := ⊤)
    (Fields.card_conj (p := p) ▸ Finset.card_ne_zero_of_mem self_mem_conj) (mem_top θ)
  have q := one_lt_q (p := p) (Nat.mul_pos kp pos)
  obtain ⟨t, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕂 (p ^ (k * f) + 1)
  have h := teich_iff.2 (.inr ⟨_, by rw [Nat.dvd_add_right (dvd_pow_self _ (Nat.mul_pos kp pos).ne')]; exact hp.1.not_dvd_one, r.1⟩)
  have act (i : ℕ) : θ ^ i • t = t ^ p ^ (i * f) := h.smul (by simp [d])
  have inv : θ ^ k • t = t⁻¹ := by rw [act]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, r.1])
  have even (a : ℤ) : (θ ^ k) ^ a • t = t ∨ (θ ^ k) ^ a • t = t⁻¹ := by
    have inv' : (θ ^ k)⁻¹ • t = t⁻¹ := by rw [inv_smul_eq_iff, smul_inv'', inv, inv_inv]
    induction a using Int.induction_on with
    | zero => simp
    | succ a ih => rwa [zpow_add_one, mul_smul, inv, smul_inv'', inv_inj, inv_eq_iff_eq_inv, or_comm]
    | pred a ih => rwa [zpow_sub_one, mul_smul, inv', smul_inv'', inv_inj, inv_eq_iff_eq_inv, or_comm]
  obtain ⟨y, m, e⟩ := exists_trace (x := π) ((zpowers θ ⊔ J).map gal) h (by
    rintro - ⟨w, hw, rfl⟩ (c : w • t = t)
    obtain ⟨-, ⟨a, rfl⟩, b, m, rfl⟩ := (mem_sup_iff' (zpowers_le.2 n)).1 hw
    change (θ ^ a * b) • π = π
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (a.emod_nonneg (b := k) (by omega))
    have small := Nat.pow_lt_pow_right hp.1.one_lt (Nat.mul_lt_mul_of_pos_right (show i < k by have := a.emod_lt_of_pos (b := k); omega) pos)
    have split : θ ^ a = θ ^ i * (θ ^ k) ^ (a / k) := by rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hi, Int.emod_add_mul_ediv]
    simp only [split, mul_smul, h.inertia (j.le m)] at c
    obtain rfl : i = 0 := by
      obtain s | s := even (a / k)
      · rw [s, act] at c
        simpa [hp.1.ne_one, pos.ne'] using r.pow_inj (i := p ^ (i * f)) (j := 1) (by omega) (by omega) (by rw [c, pow_one])
      · rw [s, smul_inv'', inv_eq_iff_eq_inv, ← inv, act, act] at c
        exact absurd (r.pow_inj (by omega) (by omega) c) small.ne
    rw [split, mul_smul, mem_fixed.1 u.mem b m, pow_zero, one_mul]; exact (stabilizer 𝕎 π).zpow_mem e _)
  exact ⟨y, u.of_norm (fixed_anti le_sup_right m) e, mem_fixed.1 m θ (mem_sup_left (mem_zpowers θ))⟩

end Inertial

theorem exists_uniformiser (M : IntermediateField ℚ_[p] 𝕂) [FiniteDimensional ℚ_[p] M] :
    ∃ π, Uniformiser M π ∧ Uniformiser (fixed (inertiaOf M)) π := by
  obtain ⟨π, u⟩ := (inertial M).exists_uniformiser
  obtain ⟨y, m, e⟩ := exists_norm_eq u.mem
  have v := u.of_norm (le_fixed m) e
  exact ⟨y, ⟨m, v.lt, fun x m => v.max x (le_fixed m)⟩, v⟩

end QuaternionForms.Local.Fields
