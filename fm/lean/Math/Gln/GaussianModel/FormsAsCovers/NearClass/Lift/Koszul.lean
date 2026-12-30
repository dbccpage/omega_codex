import Gln.GaussianModel.AllRanks.Complexes.ExactFunctorLength

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound Finset
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {W : Type} [AddCommGroup W] [Module A W] (f : B →+* A)
variable (𝔸)

def kos : (Finset (Fin (r + 1)) → W) →+ Finset (Fin (r + 1)) → W :=
  .mk' (fun c T => ∑ i ∈ T, Koszul.sign i T • f (𝔸.x i) • c (T.erase i)) fun _ _ => by ext; simp [sum_add_distrib]

theorem kos_apply (c : _ → W) (T) : kos 𝔸 f c T = ∑ i ∈ T, Koszul.sign i T • f (𝔸.x i) • c (T.erase i) := rfl

def Acyclic (V : ℕ → Set W) : Prop := ∀ c, (∀ T, c T ∈ V #T) → kos 𝔸 f c = 0 → ∃ b, (∀ T, b T ∈ V #T) ∧ kos 𝔸 f b = c

def coord (i : Fin (r + 1)) : Subring.center B := ⟨𝔸.x i, Subring.mem_center_iff.2 fun y => (𝔸.central i y).symm⟩

variable {𝔸 f}

@[simp] theorem kos_kos (c : _ → W) : kos 𝔸 f (kos 𝔸 f c) = 0 :=
  let := Module.compHom W (f.comp (Subring.center B).subtype); Koszul.d_d (coord 𝔸) c

theorem kos_smul {y : A} (h : ∀ i, Commute y (f (𝔸.x i))) (c : _ → W) (T) : kos 𝔸 f (y • c ·) T = y • kos 𝔸 f c T := by
  simp only [kos_apply, smul_sum, smul_comm y (_ : ℤ), smul_smul y, smul_smul _ y, (h _).eq]

theorem kos_congr {c c' : _ → W} {T} (h : ∀ U, #U + 1 = #T → c U = c' U) : kos 𝔸 f c T = kos 𝔸 f c' T :=
  sum_congr rfl fun i m => by rw [h _ (card_erase_add_one m)]

variable {σ : Type} [SetLike σ W] [AddSubgroupClass σ W] {V : ℕ → σ}

theorem kos_mem (h : ∀ k i, ∀ v ∈ V k, f (𝔸.x i) • v ∈ V (k + 1)) {c} (m : ∀ T, c T ∈ V #T) (T) : kos 𝔸 f c T ∈ V #T :=
  sum_mem fun _ k => zsmul_mem (card_erase_add_one k ▸ h _ _ _ (m _)) _

theorem Acyclic.image {y : A} (comm : ∀ i, Commute y (f (𝔸.x i))) (step : ∀ k i, ∀ v ∈ V k, f (𝔸.x i) • v ∈ V (k + 1))
    (h : Acyclic 𝔸 f fun k => (V k : Set W)) (ker : Acyclic 𝔸 f fun k => {v | v ∈ V k ∧ y • v = 0}) : Acyclic 𝔸 f fun k => (y • ·) '' (V k : Set W) := fun c m z => by
  choose a m e using m
  obtain rfl : (y • a ·) = c := funext e
  obtain ⟨b, n, e⟩ := ker (kos 𝔸 f a) (fun T => ⟨kos_mem step m T, (kos_smul comm a T).symm.trans (congrFun z T)⟩) (kos_kos a)
  obtain ⟨d, k, e⟩ := h (a - b) (fun T => sub_mem (m T) (n T).1) (by rw [map_sub, e, sub_self])
  exact ⟨(y • d ·), fun T => ⟨_, k T, rfl⟩, funext fun T => by simp [kos_smul comm, e, smul_sub, (n T).2]⟩

variable (𝔸 f) in
structure Folds where
  E : Finset (Fin (r + 1)) → Finset (Fin (r + 1)) → A
  mul (S T U V) : E S T * E U V = if T = U then E S V else 0
  sum : ∑ T, E T T = 1
  comm (S T i) : Commute (E S T) (f (𝔸.x i))

namespace Folds
variable (Q : Folds 𝔸 f)

def d : A := ∑ T, ∑ i ∈ T, Koszul.sign i T • (f (𝔸.x i) * Q.E T (T.erase i))

def e (k : ℕ) : A := ∑ T with #T + 1 = k, Q.E T T

theorem E_smul (S T U V) (v : W) : Q.E S T • Q.E U V • v = if T = U then Q.E S V • v else 0 := by rw [← mul_smul, Q.mul, ite_smul, zero_smul]

theorem E_e (S T k) (v : W) : Q.E S T • Q.e k • v = if #T + 1 = k then Q.E S T • v else 0 := by simp [e, sum_smul, smul_sum, E_smul]

theorem E_d (S T) (v : W) : Q.E S T • Q.d • v = kos 𝔸 f (Q.E S · • v) T := by
  have this U i V : Q.E S T * (f (𝔸.x i) * Q.E U V) = if T = U then f (𝔸.x i) * Q.E S V else 0 := by rw [(Q.comm ..).left_comm, Q.mul, mul_ite, mul_zero]
  rw [← mul_smul, d, mul_sum, Fintype.sum_eq_single T fun U n => by simp only [mul_sum, mul_smul_comm, this, n.symm, ite_false, smul_zero, sum_const_zero]]
  simp only [mul_sum, mul_smul_comm, this, ite_true, sum_smul, smul_assoc, mul_smul, kos_apply]

theorem ext {v w : W} (h : ∀ S T, Q.E S T • v = Q.E S T • w) : v = w := by
  rw [← one_smul A v, ← one_smul A w, ← Q.sum]; simp only [sum_smul, h]

theorem e_mul_e (k) : Q.e k * Q.e k = Q.e k := by
  simpa using Q.ext (v := Q.e k • Q.e k • (1 : A)) (w := Q.e k • 1) fun S T => by simp +contextual only [E_e, ite_true]

theorem d_e (k) (v : W) : Q.d • Q.e k • v = Q.e (k + 1) • Q.d • v := Q.ext fun S T => by
  rw [E_e, E_d, E_d]
  split
  · exact kos_congr fun U _ => by rw [E_e, ite_eq_left (by omega)]
  · exact (kos_congr (c' := 0) fun U _ => by rw [E_e, ite_eq_right (by omega)]; rfl).trans (by simp)

theorem d_d (v : W) : Q.d • Q.d • v = 0 := Q.ext fun S T => by simpa [E_d] using congrFun (kos_kos (𝔸 := 𝔸) (f := f) (Q.E S · • v)) T

@[simp] theorem e_zero : Q.e 0 = 0 := by simp [e]

theorem e_mem {X : σ} (stable : ∀ S T, ∀ v ∈ X, Q.E S T • v ∈ X) (k) {v} (m : v ∈ X) : Q.e k • v ∈ X := by
  rw [e, sum_smul]; exact sum_mem fun _ _ => stable _ _ _ m

theorem d_mem {X Y : σ} (stable : ∀ S T, ∀ v ∈ X, Q.E S T • v ∈ X) (step : ∀ i, ∀ v ∈ X, f (𝔸.x i) • v ∈ Y) {v} (m : v ∈ X) : Q.d • v ∈ Y := by
  simp only [d, sum_smul, smul_assoc, mul_smul]
  exact sum_mem fun _ _ => sum_mem fun _ _ => zsmul_mem (step _ _ (stable _ _ _ m)) _

theorem acyclic_iff (stable : ∀ S T k, ∀ v ∈ V k, Q.E S T • v ∈ V k) :
    (Acyclic 𝔸 f fun k => (V k : Set W)) ↔ ∀ k, ∀ v ∈ V k, Q.d • Q.e (k + 1) • v = 0 → ∃ w ∈ V (k - 1), Q.d • Q.e k • w = Q.e (k + 1) • v := by
  refine ⟨fun h k v m z => ?_, fun h c m z => ?_⟩
  · obtain ⟨b, n, e⟩ := h (Q.E ∅ · • Q.e (k + 1) • v) (fun T => by
      rw [E_e]; split_ifs with e; exacts [Nat.succ_injective e ▸ stable _ _ _ _ m, zero_mem (V _)]) (funext fun T => by rw [← E_d, z, smul_zero]; rfl)
    refine ⟨∑ T with #T + 1 = k, Q.E T ∅ • b T, sum_mem fun T m => stable _ _ _ _ ((show #T = k - 1 by grind) ▸ n T), Q.ext fun S T => ?_⟩
    rw [d_e, E_e, E_e]
    split_ifs with l; swap; rfl
    rw [E_d, kos_congr (c' := (Q.E S ∅ • b ·)) fun U _ => by simp [smul_sum, E_smul]; omega, kos_smul (Q.comm _ _), e, E_smul, E_e]
    simp [l]
  have this k t := h k (∑ T with #T = k, Q.E T t • c T) (sum_mem fun T e => stable _ _ _ _ ((mem_filter.1 e).2 ▸ m T)) <| Q.ext fun S T => by
    rw [d_e, E_e, smul_zero]
    split_ifs with l; swap; rfl
    rw [E_d, kos_congr (c' := (Q.E S t • c ·)) fun U _ => by simp [smul_sum, E_smul]; omega, kos_smul (Q.comm _ _), z]; simp
  choose w n e using this
  refine ⟨∑ t, fun T => Q.E t T • w (#T + 1) t, fun T => ?_, funext fun T => ?_⟩
  · rw [Finset.sum_apply]; exact sum_mem (S := V _) fun t _ => stable _ _ _ _ (n (#T + 1) t)
  rw [map_sum, Finset.sum_apply, ← one_smul A (c T), ← Q.sum, sum_smul]
  refine sum_congr rfl fun t _ => ?_
  rw [kos_congr (c' := (Q.E t · • Q.e #T • w #T t)) fun U k => by rw [E_e, ite_eq_left k, k], ← E_d, e, E_e]
  simp [smul_sum, E_smul]

@[simps] def map {A' : Type} [Ring A'] (φ : A →+* A') : Folds 𝔸 (φ.comp f) :=
  ⟨fun S T => φ (Q.E S T), fun _ _ _ _ => by rw [← map_mul, Q.mul, apply_ite φ, map_zero], by rw [← map_sum, Q.sum, map_one], fun _ _ _ => (Q.comm ..).map φ⟩

theorem map_d {A' : Type} [Ring A'] (φ : A →+* A') : (Q.map φ).d = φ Q.d := by simp [d]

theorem map_e {A' : Type} [Ring A'] (φ : A →+* A') (k) : (Q.map φ).e k = φ (Q.e k) := by simp [e]

end Folds
end FormsAsCovers.Near.Lift
