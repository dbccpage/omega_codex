import Mathlib

namespace SteinbergForms.Legs.Congr
open Submodule Filter

variable {S : Type} [CommRing S] {π Δ : S} {A B N T U : Submodule ℤ S} {k D : ℕ}

def mults (π : S) (k : ℕ) : Submodule ℤ S := (Ideal.span {π ^ k}).restrictScalars ℤ

theorem mem_mults {x} : x ∈ mults π k ↔ π ^ k ∣ x := Ideal.mem_span_singleton
theorem mults_mul : mults π k * A ≤ mults π k := Submodule.mul_le.2 fun _ a _ _ => mem_mults.2 ((mem_mults.1 a).mul_right _)

theorem mul_le_mod (h : N ≤ A ⊔ mults π k) (h' : T ≤ B ⊔ mults π k) : N * T ≤ A * B ⊔ mults π k := by
  grw [h, h', Submodule.sup_mul, Submodule.mul_sup, mults_mul, mul_comm A (mults π k), mults_mul, sup_assoc, sup_idem]

theorem pow_le_mod (h : N ≤ A ⊔ mults π k) : ∀ m : ℕ, N ^ m ≤ A ^ m ⊔ mults π k
  | 0 => le_sup_left
  | m + 1 => mul_le_mod (pow_le_mod h m) h

theorem mul_le_succ (h : N ≤ A ⊔ mults π k) (h' : B ≤ mults π 1) : N * B ≤ A * B ⊔ mults π (k + 1) := by
  grw [h, Submodule.sup_mul]
  exact sup_le_sup_left (Submodule.mul_le.2 fun _ a _ b => mem_mults.2 (pow_add π k 1 ▸ mul_dvd_mul (mem_mults.1 a) (mem_mults.1 (h' b)))) _

theorem newton_unit (o : 1 ≤ U) (t : 1 ≤ T) (p : π ∈ U) (n : N ≤ mults π 1) (h : N ≤ (U ⊔ N) ^ D * (ℤ ∙ π ⊔ N * N)) (m k : ℕ) :
    (T ⊔ N) ^ m ≤ T ^ m * (U ^ (2 * D + 1)) ^ k ⊔ mults π k := by
  set P := ℤ ∙ π with hP
  obtain ⟨R, hR⟩ : ∃ R, R = ⨆ j : ℕ, (U ^ (2 * D) * P) ^ j := ⟨_, rfl⟩
  have le (j : ℕ) : (U ^ (2 * D) * P) ^ j ≤ R := hR ▸ le_iSup (fun j : ℕ => (U ^ (2 * D) * P) ^ j) j
  have r1 : 1 ≤ R := le 0
  have rw : U ^ (2 * D) * P ≤ R := by simpa using le 1
  have rr : R * R ≤ R := by conv_lhs => rw [hR]
                            simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, ← pow_add, le, implies_true]
  have rp (m : ℕ) : R ^ m ≤ R := by induction m with | zero => exact r1 | succ m ih => grw [pow_succ, ih, rr]
  have p1 : P ≤ mults π 1 := (span_singleton_le_iff_mem ..).2 (mem_mults.2 (by simp))
  have er : P * (U ^ D * R) ≤ R := by grw [← mul_assoc, mul_comm P, pow_le_pow_right' o (show D ≤ 2 * D by omega), rw, rr]
  have big {k} (e : N ≤ P * (U ^ D * R) ⊔ mults π k) {T} (t : 1 ≤ T) (m : ℕ) : (T ⊔ N) ^ m ≤ T ^ m * R ⊔ mults π k := by
    grw [pow_le_mod (A := T * R) (sup_le (le_sup_of_le_left (le_mul_of_one_le_right' r1))
      (e.trans (sup_le_sup_right (er.trans (le_mul_of_one_le_left' t)) _))) m, mul_pow, rp]
  have key (k) : N ≤ P * (U ^ D * R) ⊔ mults π k := by
    induction k with
    | zero => exact le_sup_of_le_right fun _ _ => mem_mults.2 (by simp)
    | succ k e =>
      have nn : N * N ≤ P * (U ^ D * R) * (P * (U ^ D * R)) ⊔ mults π (k + 1) :=
        (mul_le_succ e n).trans (sup_le ((mul_comm ..).trans_le (mul_le_succ e (by grw [p1, mults_mul]))) le_sup_right)
      refine h.trans ((mul_le_succ (big e o D) (sup_le p1 ((mul_le_mul' n le_rfl).trans mults_mul))).trans (sup_le ?_ le_sup_right))
      rw [Submodule.mul_sup]
      refine sup_le (le_sup_of_le_left (mul_comm ..).le) ((mul_le_mod le_sup_left nn).trans (sup_le_sup_right ?_ _))
      calc _ = P * (U ^ D * (U ^ (2 * D) * P * R ^ 3)) := by ring
        _ ≤ _ := by grw [rw, rp, rr]
  refine (big (key k) t m).trans (sup_le (mul_le_mod le_sup_left (hR ▸ iSup_le fun j => ?_)) le_sup_right)
  obtain l | l := le_total j k
  · exact le_sup_of_le_left ((pow_le_pow_left' (mul_le_mul' le_rfl ((span_singleton_le_iff_mem ..).2 p)) j).trans
      (pow_le_pow_right' (one_le_pow_of_one_le' o (2 * D + 1)) l))
  · rw [mul_pow, mul_comm, hP, span_pow, Set.singleton_pow]
    exact le_sup_of_le_right ((mul_le_mul' ((span_singleton_le_iff_mem ..).2 (mem_mults.2 (pow_dvd_pow _ l))) le_rfl).trans mults_mul)

theorem newton (o : 1 ∈ U) (t : 1 ∈ T) (p : π ∈ U) (d : Δ ∈ U) (n : N ≤ mults π 1) (h : ∀ x ∈ N, Δ * x ∈ (U ⊔ N) ^ D * (ℤ ∙ π ⊔ N * N))
    (c : ∀ x, π ^ k ∣ Δ * x → π ^ k ∣ x) {m : ℕ} {f} (hf : f ∈ (T ⊔ N) ^ m) :
    ∃ g ∈ T ^ m * ((U * U) ^ (2 * D + 3)) ^ k, π ^ k ∣ (Δ ^ (2 * D + 3)) ^ k * f - g := by
  obtain ⟨S', _, _, _⟩ : ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), IsLocalization.Away Δ S' := ⟨Localization.Away Δ, _, _, inferInstance⟩
  let j := (algebraMap S S').toIntAlgHom
  obtain ⟨β, e⟩ : ∃ β, β * j Δ = 1 := (IsLocalization.Away.algebraMap_isUnit Δ).exists_left_inv
  have mem {x y} (a : x ∈ U) (b : y ∈ U) : β * (j x * j y) ∈ (ℤ ∙ β) * (U * U).map j.toLinearMap :=
    mul_mem_mul (mem_span_singleton_self _) ⟨_, mul_mem_mul a b, _root_.map_mul j ..⟩
  have ul {x} (a : x ∈ U) : j x ∈ (ℤ ∙ β) * (U * U).map j.toLinearMap := by simpa only [← mul_assoc, e, one_mul] using mem d a
  have := newton_unit (π := j π) (D := D + 1) (N := N.map j.toLinearMap) (T := T.map j.toLinearMap) (one_le.2 (_root_.map_one j ▸ ul o))
    (one_le.2 ⟨1, t, _root_.map_one j⟩) (ul p) (map_le_iff_le_comap.2 fun x a => mem_mults.2 (_root_.map_pow j .. ▸ map_dvd j (mem_mults.1 (n a)))) ?_ m k
  · rw [← Submodule.map_sup, mul_pow, mul_pow, mul_left_comm, span_pow, span_pow, Set.singleton_pow, Set.singleton_pow] at this
    simp only [← Submodule.map_pow, ← Submodule.map_mul] at this
    obtain ⟨_, a, z, b, s⟩ := mem_sup.1 (this ⟨f, hf, rfl⟩)
    obtain ⟨_, ⟨g, G, rfl⟩, rfl⟩ := mem_span_singleton_mul.1 a
    refine ⟨g, G, ?_⟩
    have : j ((Δ ^ (2 * D + 3)) ^ k * f - g) = (j Δ ^ (2 * D + 3)) ^ k * z := by
      simp only [AlgHom.toLinearMap_apply] at s
      simp only [map_sub, _root_.map_mul, _root_.map_pow, ← s, mul_add, ← mul_assoc, ← mul_pow, mul_comm (j Δ), e, one_pow, one_mul, add_sub_cancel_left]
    obtain ⟨_, ⟨l, rfl⟩, H⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers Δ) S' (.span {π ^ k}) ((Δ ^ (2 * D + 3)) ^ k * f - g)).1 (by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, _root_.map_pow]; exact ((mem_mults.1 b).mul_left _).trans this.symm.dvd)
    rw [Ideal.mem_span_singleton] at H
    induction l with
    | zero => simpa using H
    | succ l ih => exact ih (c _ (by simpa only [pow_succ' Δ l, mul_assoc] using H))
  · rintro _ ⟨x, a, rfl⟩
    have := mem_map_of_mem (f := j.toLinearMap) (h x a)
    simp only [Submodule.map_mul _ _ j, Submodule.map_pow _ j, Submodule.map_sup, map_span, Set.image_singleton, AlgHom.toLinearMap_apply, _root_.map_mul] at this
    rw [pow_succ', mul_assoc, AlgHom.toLinearMap_apply, ← one_mul (j x), ← e, mul_assoc β]
    exact mul_mem_mul (mem_sup_left (by simpa using mem o o)) (mul_le_mul' (pow_le_pow_left' (sup_le_sup_right (show U.map j.toLinearMap ≤ _ from Submodule.map_le_iff_le_comap.2 fun _ => ul) _) D) le_rfl this)

open Polynomial in
theorem taylor_mem {P : S[X]} {x z : S} (o : 1 ∈ U) (hx : x ∈ U) (hz : z ∈ U) (c : ∀ j, P.coeff j ∈ U) (d : P.natDegree ≤ D) :
    ∃ u ∈ U ^ (D + 1), P.eval z - P.eval x - P.derivative.eval x * (z - x) = u * ((z - x) * (z - x)) := by
  have up {a b} (l : a ≤ b) : U ^ a ≤ U ^ b := pow_le_pow_right' (one_le.2 o) l
  have H (j : ℕ) : ∃ u ∈ U ^ j, z ^ j - x ^ j - j * x ^ (j - 1) * (z - x) = u * ((z - x) * (z - x)) := by
    induction j with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨u, m, e⟩ := ih
      refine ⟨u * z + j • x ^ (j - 1), add_mem (mul_mem_mul m hz) (nsmul_mem (up (by omega) (pow_mem_pow _ hx _)) _), ?_⟩
      have : j * x ^ (j - 1) * x = j * x ^ j := by cases j <;> simp [pow_succ, mul_assoc]
      rw [nsmul_eq_mul]; push_cast
      linear_combination z * e + (z - x) * this
  choose u m e using H
  refine ⟨∑ j ∈ P.support, u j * P.coeff j, sum_mem fun j s => mul_mem_mul (up ((le_natDegree_of_mem_supp j s).trans d) (m j)) (c j), ?_⟩
  rw [derivative_eval]
  simp only [eval_eq_sum, Polynomial.sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination P.coeff j * e j

variable {β : Type} {l : Filter β} {F G : β → Submodule ℤ S}

def Reach (l : Filter β) (F : β → Submodule ℤ S) (A : Submodule ℤ S) : Prop := ∀ x ∈ A, ∀ᶠ b in l, x ∈ F b

theorem Reach.const : Reach l (fun _ => A) A := fun _ h => .of_forall fun _ => h

theorem Reach.sup (h : Reach l F A) (h' : Reach l G B) : Reach l (fun b => F b ⊔ G b) (A ⊔ B) := fun _ m =>
  let ⟨x, a, y, b, e⟩ := mem_sup.1 m; ((h x a).and (h' y b)).mono fun _ k => mem_sup.2 ⟨x, k.1, y, k.2, e⟩

theorem Reach.mul (h : Reach l F A) (h' : Reach l G B) : Reach l (fun b => F b * G b) (A * B) := fun _ m =>
  Submodule.mul_induction_on m (fun x a y b => ((h x a).and (h' y b)).mono fun _ k => mul_mem_mul k.1 k.2) fun _ _ a b => (a.and b).mono fun _ k => add_mem k.1 k.2

theorem Reach.pow (h : Reach l F A) : ∀ n : ℕ, Reach l (fun b => F b ^ n) (A ^ n)
  | 0 => .const
  | n + 1 => (h.pow n).mul h

end SteinbergForms.Legs.Congr
