import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

namespace SteinbergRankThree.Picard.Local
open Finset

variable {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {n : ℕ} {f : Fin n → A}

def diff (f : Fin n → A) (v : Finset (Fin n) → M) (I : Finset (Fin n)) : M := ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • f c • v (I.erase c)

variable (M) in
def Acyclic (f : Fin n → A) : Prop := ∀ v : Finset (Fin n) → M, diff f v = 0 → ∃ w, diff f w = v

namespace Support

theorem sign_insert {I : Finset (Fin n)} {c} (h : c ∉ I) (e) :
    (-1 : ℤ) ^ #((insert c I).filter (· < e)) = (if c < e then -1 else 1) * (-1) ^ #(I.filter (· < e)) := by
  rw [filter_insert]; split <;> simp [h, pow_succ]

theorem sign_erase {I : Finset (Fin n)} {c} (h : c ∈ I) (e) :
    (-1 : ℤ) ^ #((I.erase c).filter (· < e)) = (if c < e then -1 else 1) * (-1) ^ #(I.filter (· < e)) := by
  conv_rhs => rw [← insert_erase h, sign_insert (notMem_erase c I)]
  split <;> simp

theorem sign_swap {c e : Fin n} (h : e ≠ c) : (if e < c then -1 else 1 : ℤ) = -if c < e then -1 else 1 := by
  split_ifs <;> omega

theorem sum_sum (I : Finset (Fin n)) (u : Fin n → Fin n → M) (h : ∀ c e, u c e = u e c) :
    ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • ∑ e ∈ I.erase c, (-1 : ℤ) ^ #((I.erase c).filter (· < e)) • u c e = 0 := by
  simp only [smul_sum, smul_smul, sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ (by aesop) (by aesop) fun _ _ => rfl
  rintro ⟨c, e⟩ m
  simp only [mem_sigma, mem_erase] at m ⊢
  rw [h e c, ← add_smul, sign_erase m.1, sign_erase m.2.2, sign_swap m.2.1]
  convert zero_smul ℤ (u c e); ring

theorem diff_diff (v : Finset (Fin n) → M) : diff f (diff f v) = 0 := by
  ext I
  simpa only [diff, smul_sum, smul_comm (f _) (_ : ℤ), Pi.zero_apply] using
    sum_sum I (fun c e => f c • f e • v ((I.erase c).erase e)) fun c e => by rw [smul_comm, erase_right_comm]

theorem map_diff (φ : M →ₗ[A] N) (v I) : φ (diff f v I) = diff f (fun J => φ (v J)) I := by simp only [diff, map_sum, map_zsmul, map_smul]

variable (M f) in
def linear : Module.End A (Finset (Fin n) → M) where
  toFun := diff f
  map_add' v w := by ext; simp only [diff, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' a v := funext fun I => (map_diff (a • .id) v I).symm

theorem diff_contract {v : Finset (Fin n) → M} (h : diff f v = 0) (c) :
    diff f (fun I => if c ∈ I then 0 else (-1 : ℤ) ^ #(I.filter (· < c)) • v (insert c I)) = f c • v := by
  ext I
  by_cases m : c ∈ I
  · rw [diff, sum_eq_single_of_mem c m fun e _ k => by simp [m, k.symm]]
    simp [sign_erase m, insert_erase m, smul_comm (f c) (_ : ℤ), smul_smul, ← mul_pow]
  · have z := congrArg ((-1 : ℤ) ^ #(I.filter (· < c)) • ·) (congrFun h (insert c I))
    simp only [diff, sum_insert m, erase_insert m, sign_insert m, lt_irrefl, ite_false, one_mul, smul_add, smul_sum, smul_smul, ← mul_pow,
      neg_mul_neg, one_pow, one_smul, Pi.zero_apply, smul_zero] at z
    rw [Pi.smul_apply, eq_neg_of_add_eq_zero_left z, ← sum_neg_distrib]
    refine sum_congr rfl fun e k => ?_
    have ne : e ≠ c := fun x => m (x ▸ k)
    simp only [mem_erase, m, and_false, ite_false]
    rw [smul_comm (f e), smul_smul, ← neg_smul, erase_insert_of_ne ne.symm, sign_erase k, sign_swap ne]
    congr 1; ring

end Support

open Support

theorem Acyclic.eq_zero (h : Acyclic M f) {v : M} (e : ∀ c, f c • v = 0) : v = 0 := by
  obtain ⟨w, k⟩ := h (fun _ => v) (by ext; simp [diff, e])
  simpa [diff] using (congrFun k ∅).symm

theorem Acyclic.exists_eq (h : Acyclic M f) {w : Fin n → M} (e : ∀ c c', f c • w c' = f c' • w c) : ∃ v, ∀ c, f c • v = w c := by
  obtain ⟨v, k⟩ := h (fun I => ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • w c) <| funext fun I => by
    simpa only [diff, smul_sum, smul_comm (f _) (_ : ℤ), Pi.zero_apply] using sum_sum I _ e
  exact ⟨v ∅, fun c => by simpa [diff, filter_singleton] using congrFun k {c}⟩

namespace Support

theorem mem_of_smul (h : Acyclic M f) {X : Submodule A M} (k : Acyclic X f) {v} (m : ∀ c, f c • v ∈ X) : v ∈ X := by
  obtain ⟨w, e⟩ := k.exists_eq (w := fun c => ⟨_, m c⟩) fun _ _ => Subtype.ext (smul_comm ..)
  have : w.1 = v := sub_eq_zero.1 <| h.eq_zero fun c => by rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val (e c)
  exact this ▸ w.2

theorem acyclic_iff {X : Submodule A M} :
    Acyclic X f ↔ ∀ v : Finset (Fin n) → M, (∀ I, v I ∈ X) → diff f v = 0 → ∃ w, (∀ I, w I ∈ X) ∧ diff f w = v := by
  have e (v w : Finset (Fin n) → X) : diff f v = w ↔ diff f (fun I => (v I).1) = fun I => (w I).1 := by
    simp only [funext_iff, Subtype.ext_iff]; exact forall_congr' fun I => (map_diff X.subtype v I).congr_left
  refine ⟨fun h v m z => ?_, fun h v z => ?_⟩
  · obtain ⟨w, k⟩ := h (fun I => ⟨_, m I⟩) ((e _ _).2 z)
    exact ⟨_, fun I => (w I).2, (e _ _).1 k⟩
  · obtain ⟨w, m, k⟩ := h _ (fun I => (v I).2) ((e _ _).1 z)
    exact ⟨fun I => ⟨_, m I⟩, (e _ _).2 k⟩

theorem acyclic_map {X : Submodule A M} (φ : M →ₗ[A] N) (h : Acyclic X f) (k : Acyclic ↥(X ⊓ LinearMap.ker φ) f) : Acyclic (X.map φ) f := by
  rw [acyclic_iff] at *
  intro v m z
  choose u m e using m
  obtain ⟨t, mt, et⟩ := k (diff f u) (fun I => ⟨sum_mem fun c _ => zsmul_mem (X.smul_mem _ (m _)) _, by simp [map_diff, e, z]⟩) (diff_diff u)
  obtain ⟨w, mw, ew⟩ := h (u - t) (fun I => sub_mem (m I) (mt I).1) ((map_sub (linear M f) u t).trans (sub_eq_zero.2 et.symm))
  refine ⟨fun I => φ (w I), fun I => ⟨_, mw I, rfl⟩, funext fun I => ?_⟩
  rw [← map_diff, ew, Pi.sub_apply, map_sub, e, (mt I).2, sub_zero]

theorem acyclic_pi {ι : Type} (h : Acyclic M f) : Acyclic (ι → M) f := fun v z => by
  have e (v : Finset (Fin n) → ι → M) i I : diff f v I i = diff f (v · i) I := map_diff (LinearMap.proj (φ := fun _ => M) i) v I
  choose w k using fun i => h (v · i) (funext fun I => by rw [← e, z]; rfl)
  exact ⟨fun I i => w i I, by ext I i; rw [e, k]⟩

open Classical in
theorem acyclic_vanish {ι : Type} (s : Set ι) (h : Acyclic M f) : Acyclic (Submodule.pi s fun _ => (⊥ : Submodule A M)) f := by
  refine acyclic_iff.2 fun v m z => ?_
  obtain ⟨w, e⟩ := acyclic_pi h v z
  let r : (ι → M) →ₗ[A] ι → M := .pi fun i => if i ∈ s then 0 else .proj i
  refine ⟨fun I => r (w I), fun I i k => by simp [r, k], ?_⟩
  ext I i
  rw [← map_diff, e]
  by_cases k : i ∈ s
  · simpa [r, k, eq_comm] using m I i k
  · simp [r, k]

theorem exists_prime_of_saturated (P : ∀ m, (Fin m → A) → Prop) {J : Ideal A} (ne : 1 ∉ J) (h : ∀ m g, P m g → ∀ a, (∀ c, g c * a ∈ J) → a ∈ J) :
    ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ J ≤ 𝔭 ∧ ∀ m g, P m g → ∃ c, g c ∉ 𝔭 := by
  obtain ⟨p, l, ⟨one, sat⟩, max⟩ := zorn_le_nonempty₀ {J : Ideal A | 1 ∉ J ∧ ∀ m g, P m g → ∀ a, (∀ c, g c * a ∈ J) → a ∈ J} (fun s sub ch y m => by
    have e {a} := Submodule.mem_sSup_of_directed (z := a) ⟨y, m⟩ ch.directedOn
    refine ⟨sSup s, ⟨fun x => let ⟨_, k, x⟩ := e.1 x; (sub k).1 x, fun _ g hg a x => ?_⟩, fun _ => le_sSup⟩
    choose K k x using fun c => e.1 (x c)
    have : Nonempty s := ⟨⟨y, m⟩⟩
    obtain ⟨z, l⟩ := ch.directedOn.directed_val.finite_le fun c => (⟨_, k c⟩ : s)
    exact e.2 ⟨z, z.2, (sub z.2).2 _ g hg a fun c => l c (x c)⟩) J ⟨ne, h⟩
  refine ⟨p, ⟨p.ne_top_iff_one.2 one, fun {a b} m => or_iff_not_imp_right.2 fun k => ?_⟩, l, fun m g hg => ?_⟩
  · exact max (y := Submodule.comap (LinearMap.mulRight A b) p)
      ⟨by simpa, fun _ g hg a x => sat _ g hg _ fun c => by simpa [mul_assoc] using x c⟩ (fun _ x => p.mul_mem_right b x) m
  · by_contra! k
    exact one (sat m g hg 1 (by simpa))

end Support

theorem exists_prime (h : ¬Acyclic M f) : ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ (∀ c, f c ∈ 𝔭) ∧ ∀ m (g : Fin m → A), Acyclic M g → ∃ c, g c ∉ 𝔭 := by
  by_contra no
  let K (p : ℕ) := Submodule.pi {I : Finset (Fin n) | p ≤ #I} fun _ => (⊥ : Submodule A M)
  let d := linear M f
  have step p (ac : ∀ m (g : Fin m → A), Acyclic M g → Acyclic ↥(K p ⊓ LinearMap.ker d) g) : K (p + 1) ⊓ LinearMap.ker d = (K p).map d := by
    refine le_antisymm (fun v m => by_contra fun ne => no ?_) (Submodule.map_le_iff_le_comap.2 fun v m => ⟨fun I l => ?_, diff_diff v⟩)
    · obtain ⟨q, pr, l, k⟩ := exists_prime_of_saturated (fun _ g => Acyclic M g) (J := ((K p).map d).comap (LinearMap.toSpanSingleton A _ v))
        (by rwa [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, one_smul]) fun _ g hg a x =>
          mem_of_smul (acyclic_pi hg) (acyclic_map d (acyclic_vanish _ hg) (ac _ g hg)) fun c => by rw [← map_smul]; exact x c
      refine ⟨q, pr, fun c => l (?_ : f c • v ∈ (K p).map d), k⟩
      refine ⟨fun I => if c ∈ I then 0 else (-1 : ℤ) ^ #(I.filter (· < c)) • v (insert c I), fun I l => ?_, diff_contract m.2 c⟩
      by_cases x : c ∈ I
      · simp [x]
      · simp [show v (insert c I) = 0 from m.1 _ (by simpa [x] using l)]
    · refine sum_eq_zero fun c x => ?_
      simp [show v (I.erase c) = 0 from m _ (by simpa [x] using Nat.le_sub_one_of_lt l)]
  have ac p : ∀ m (g : Fin m → A), Acyclic M g → Acyclic ↥(K p ⊓ LinearMap.ker d) g := by
    induction p with
    | zero => exact fun _ g _ => acyclic_iff.2 fun v m z => ⟨v, m, z.trans (funext₂ fun J I => Eq.symm ((m J).1 I (Nat.zero_le _)))⟩
    | succ p ih => rw [step p ih]; exact fun _ g hg => acyclic_map d (acyclic_vanish _ hg) (ih _ g hg)
  refine h fun v z => ?_
  obtain ⟨w, -, e⟩ := (step n (ac n)).le (x := v) ⟨fun I l => absurd (le_trans l I.card_le_univ) (by simp), z⟩
  exact ⟨w, e⟩

end SteinbergRankThree.Picard.Local
