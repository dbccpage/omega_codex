import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.BigOperators.Fin
section
namespace EichlerShimuraIwahori.FontaineMinimalRelation
variable {G B W ι : Type} [CommRing B] [IsDomain B] [AddCommGroup W] [Module B W]
section
variable (σ : G → B →+* B) (τ : G → W →+ W)
omit [IsDomain B] in
theorem rel (hτ : ∀ g b w, τ g (b • w) = σ g b • τ g w) (tf : ∀ (b : B) (w : W), b • w = 0 → b = 0 ∨ w = 0)
    (frac : ∀ b c : B, c ≠ 0 → (∀ g, σ g b * c = b * σ g c) → ∃ e, (∀ g, σ g e = e) ∧ b = e * c)
    (w : ι → W) (hw : ∀ g i, τ g (w i) = w i) (m : ℕ) :
    ∀ (s : Finset ι) (b : ι → B), s.card ≤ m → ∑ i ∈ s, b i • w i = 0 → (∃ i ∈ s, b i ≠ 0) →
      ∃ l : ι → B, (∀ i g, σ g (l i) = l i) ∧ ∑ i ∈ s, l i • w i = 0 ∧ ∃ i ∈ s, l i ≠ 0 := by
  classical
  induction m with
  | zero =>
    rintro s b hs - ⟨i, hi, -⟩
    simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hs)] at hi
  | succ m ih =>
    rintro s b hs h0 ⟨k, hk, bk⟩
    have hc : ∀ g, ∑ i ∈ s.erase k, (b k * σ g (b i) - σ g (b k) * b i) • w i = 0 := fun g => by
      rw [Finset.sum_erase s (by rw [mul_comm, sub_self, zero_smul])]
      have h1 : ∑ i ∈ s, σ g (b i) • w i = 0 := by
        have := congrArg (τ g) h0
        rw [map_sum, map_zero] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [hτ, hw]
      calc _ = b k • ∑ i ∈ s, σ g (b i) • w i - σ g (b k) • ∑ i ∈ s, b i • w i := by
            simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, sub_smul, mul_smul]
        _ = 0 := by rw [h0, h1]; simp
    by_cases h : ∃ g, ∃ i ∈ s.erase k, b k * σ g (b i) - σ g (b k) * b i ≠ 0
    · obtain ⟨g, hg⟩ := h
      obtain ⟨l, a1, a2, i, hi, a3⟩ := ih (s.erase k) _ (by
        rw [Finset.card_erase_of_mem hk]; omega) (hc g) hg
      refine ⟨fun i => if i = k then 0 else l i, fun i g => ?_, ?_, i, Finset.mem_of_mem_erase hi, ?_⟩
      · by_cases e : i = k <;> simp [e, a1]
      · rw [← Finset.sum_erase s (a := k) (f := fun i => (if i = k then 0 else l i) • w i) (by simp), ← a2]
        exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      · simpa [Finset.ne_of_mem_erase hi] using a3
    · push Not at h
      have : ∀ i, ∃ e, (∀ g, σ g e = e) ∧ (i ∈ s → b i = e * b k) := fun i => by
        by_cases hi : i ∈ s
        · obtain ⟨e, e1, e2⟩ := frac (b i) (b k) bk fun g => by
            by_cases ik : i = k
            · rw [ik, mul_comm]
            · have := h g i (Finset.mem_erase.2 ⟨ik, hi⟩)
              linear_combination this
          exact ⟨e, e1, fun _ => e2⟩
        · exact ⟨0, by simp, fun h => (hi h).elim⟩
      choose e e1 e2 using this
      refine ⟨e, fun i g => e1 i g, ?_, k, hk, fun h => bk ?_⟩
      · refine (tf (b k) _ ?_).resolve_left bk
        rw [Finset.smul_sum, ← h0]
        exact Finset.sum_congr rfl fun i hi => by rw [e2 i hi, smul_smul, mul_comm]
      · rw [e2 k hk, h, zero_mul]
theorem desc (hτ : ∀ g b w, τ g (b • w) = σ g b • τ g w) (tf : ∀ (b : B) (w : W), b • w = 0 → b = 0 ∨ w = 0)
    (frac : ∀ b c : B, c ≠ 0 → (∀ g, σ g b * c = b * σ g c) → ∃ e, (∀ g, σ g e = e) ∧ b = e * c)
    (w : ι → W) (hw : ∀ g i, τ g (w i) = w i) (x : W) (hx : ∀ g, τ g x = x) (m : ℕ) :
    ∀ (s : Finset ι) (b : ι → B), s.card ≤ m → x = ∑ i ∈ s, b i • w i →
      ∃ l : ι → B, (∀ i g, σ g (l i) = l i) ∧ x = ∑ i ∈ s, l i • w i := by
  classical
  have inv : ∀ c : B, c ≠ 0 → (∀ g, σ g c = c) → ∃ e, (∀ g, σ g e = e) ∧ e * c = 1 := fun c c0 hc => by
    obtain ⟨e, e1, e2⟩ := frac 1 c c0 fun g => by rw [map_one, hc]
    exact ⟨e, e1, e2.symm⟩
  induction m with
  | zero =>
    rintro s b hs rfl
    refine ⟨0, by simp, ?_⟩
    simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hs)]
  | succ m ih =>
    rintro s b hs e0
    let w' : Option ι → W := fun o => o.elim x w
    obtain ⟨l, a1, a2, o, ho, a3⟩ := rel σ τ hτ tf frac w' (fun g o => by
      cases o with
      | none => exact hx g
      | some i => exact hw g i) (s.card + 1) (Finset.insertNone s) (fun o => o.elim (-1) b)
      (by simp) (by
        rw [Finset.sum_insertNone]
        simp only [Option.elim, w']
        rw [← e0]; simp) ⟨none, by simp, by simp⟩
    rw [Finset.sum_insertNone] at a2
    simp only [w', Option.elim] at a2
    by_cases l0 : l none = 0
    · have : ∃ k ∈ s, l (some k) ≠ 0 := by
        cases o with
        | none => exact (a3 l0).elim
        | some k => exact ⟨k, by simpa using ho, a3⟩
      obtain ⟨k, hk, lk⟩ := this
      obtain ⟨e, e1, e2⟩ := inv _ lk (a1 _)
      rw [l0, zero_smul, zero_add] at a2
      have a4 : ∑ i ∈ s, (b k * e * l (some i)) • w i = 0 := by
        simp only [mul_smul, ← Finset.smul_sum, a2, smul_zero]
      obtain ⟨c, c1, c2⟩ := ih (s.erase k) (fun i => b i - b k * e * l (some i)) (by
        rw [Finset.card_erase_of_mem hk]; omega) (by
        rw [Finset.sum_erase s (by
          rw [mul_assoc, e2, mul_one, sub_self, zero_smul])]
        simp only [sub_smul, Finset.sum_sub_distrib, a4, sub_zero]
        exact e0)
      refine ⟨fun i => if i = k then 0 else c i, fun i g => ?_, ?_⟩
      · by_cases e : i = k <;> simp [e, c1]
      · rw [← Finset.sum_erase s (a := k) (f := fun i => (if i = k then 0 else c i) • w i) (by simp), c2]
        exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    · obtain ⟨e, e1, e2⟩ := inv _ l0 (a1 _)
      refine ⟨fun i => - (e * l (some i)), fun i g => by simp [e1, a1], ?_⟩
      have := congrArg (e • ·) a2
      simp only [smul_add, smul_smul, e2, one_smul, smul_zero, Finset.smul_sum] at this
      rw [eq_neg_of_add_eq_zero_left this, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [neg_smul]
end
end EichlerShimuraIwahori.FontaineMinimalRelation
end
section
open scoped Matrix
open Matrix
namespace EichlerShimuraIwahori.IterateFixedKilling

theorem iter_mul {R : Type*} [CommRing R] (φ : R →+* R) (k : ℕ) (a b : R) :
    φ^[k] (a * b) = φ^[k] a * φ^[k] b := by
  rw [← RingHom.coe_pow, map_mul]

theorem iter_fix {R : Type*} (φ : R → R) (f e s : ℕ) (a : R) (h : φ^[f] a = a) : φ^[f * e + s] a = φ^[s] a := by
  rw [add_comm, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed h e]

theorem mv_cancel {R : Type*} [CommRing R] [IsDomain R] {s : ℕ} {Z : Matrix (Fin s) (Fin s) R} (hZ : Z.det ≠ 0)
    {v w : Fin s → R} (h : Z *ᵥ v = Z *ᵥ w) : v = w := by
  have := congrArg (Z.adjugate *ᵥ ·) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at this
  funext i
  exact mul_left_cancel₀ hZ (congrFun this i)

variable {R : Type*} [CommRing R] [IsDomain R] {G : Type*} {s : ℕ}

theorem core (σ : G → R →+* R) (ρ : G → Matrix (Fin s) (Fin s) R) (μ : R) (Z : Matrix (Fin s) (Fin s) R)
    (hZ0 : Z.det ≠ 0) (hZ : ∀ g, μ • (ρ g * Z.map (σ g)) = σ g μ • Z) (d : Fin s → R)
    (hd : ∀ g, ρ g *ᵥ (fun l => σ g (d l)) = d) (Fx : R → Prop) (π : R) (hπ : ∀ a, Fx a → Fx (π * a))
    (frac : ∀ a b : R, b ≠ 0 → (∀ g, σ g a * b = a * σ g b) → ∃ (k : ℕ) (c : R), Fx c ∧ π ^ k * a = c * b) :
    ∃ (k : ℕ) (c : Fin s → R), (∀ i, Fx (c i)) ∧ (π ^ k * μ) • d = Z *ᵥ c := by
  set D := Z.det
  set t := Z.adjugate *ᵥ d with ht
  have hZt : Z *ᵥ t = D • d := by rw [ht, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have key : ∀ g i, σ g (μ * t i) * D = μ * t i * σ g D := fun g i => by
    have e1 : Z.map (σ g) *ᵥ (fun l => σ g (t l)) = σ g D • fun l => σ g (d l) := by
      funext l
      have := congrArg (σ g) (congrFun hZt l)
      rw [RingHom.map_mulVec] at this
      simpa [Function.comp_def] using this
    have e2 : σ g μ • (Z *ᵥ fun l => σ g (t l)) = (μ * σ g D) • d := by
      rw [← smul_mulVec, ← hZ g, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, hd, smul_smul]
    have e3 : Z *ᵥ ((D * σ g μ) • fun l => σ g (t l)) = Z *ᵥ ((μ * σ g D) • t) := by
      rw [mulVec_smul, mulVec_smul, hZt, mul_smul, e2]
      simp only [smul_smul]
      congr 1; ring
    have := congrFun (mv_cancel hZ0 e3) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [map_mul]
    linear_combination this
  choose k c hc hkc using fun i => frac (μ * t i) D hZ0 (key · i)
  have hpow : ∀ j a, Fx a → Fx (π ^ j * a) := fun j a h => by
    induction j with
    | zero => simpa using h
    | succ j ih => rw [pow_succ', mul_assoc]; exact hπ _ ih
  set K := ∑ i, k i
  have hk : ∀ i, k i ≤ K := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨K, fun i => π ^ (K - k i) * c i, fun i => hpow _ _ (hc i), ?_⟩
  have e4 : ∀ i, (π ^ K * μ * t i) = (π ^ (K - k i) * c i) * D := fun i => by
    rw [← Nat.sub_add_cancel (hk i), pow_add, Nat.add_sub_cancel, mul_assoc, mul_assoc, hkc i]
    ring
  refine funext fun l => mul_left_cancel₀ hZ0 ?_
  have e6 : (π ^ K * μ) • t = D • (fun i => π ^ (K - k i) * c i) := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [e4]; ring
  have e5 : (π ^ K * μ) • (D • d) = D • Z *ᵥ (fun i => π ^ (K - k i) * c i) := by
    rw [← hZt, ← mulVec_smul, e6, mulVec_smul]
  have := congrFun e5 l
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  linear_combination this

theorem kill {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (φR : R →+* R)
    (φ : M →+ M) (hφ : ∀ (r : R) x, φ (r • x) = φR r • φ x) {J : Type*} [Fintype J] (B : J → M →ₗ[R] M')
    (m : J → ℤ) (e : J → ℕ) (f sh : ℕ) (X : M) (y : Fin s → M) (c : Fin s → R) (μ π : R)
    (hc : ∀ i, φR^[f] (c i) = c i) (hπ : φR^[f] π = π) (hX : (π * μ) • X = μ • ∑ i, c i • y i)
    (hy : ∀ i, ∑ a, m a • B a (φ^[f * e a + sh] (y i)) = 0) :
    ((∏ a, φR^[f * e a + sh] μ) * φR^[sh] π) • ∑ a, m a • B a (φ^[f * e a + sh] X) = 0 := by
  classical
  have hsum : ∀ k (x : Fin s → M), φ^[k] (∑ i, x i) = ∑ i, φ^[k] (x i) := fun k => by
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; simp only [Function.iterate_succ_apply', ih, map_sum]
  have hit : ∀ (k : ℕ) (r : R) x, φ^[k] (r • x) = φR^[k] r • φ^[k] x := fun k => by
    induction k with
    | zero => intro r x; rfl
    | succ k ih => intro r x; simp only [Function.iterate_succ_apply', ih, hφ]
  have ha : ∀ a, (φR^[f * e a + sh] μ * φR^[sh] π) • B a (φ^[f * e a + sh] X) =
      φR^[f * e a + sh] μ • ∑ i, φR^[sh] (c i) • B a (φ^[f * e a + sh] (y i)) := fun a => by
    have := congrArg (fun x => B a (φ^[f * e a + sh] x)) hX
    simp only [hsum, hit, map_smul, iter_mul, map_sum, iter_fix _ _ _ _ _ hπ, iter_fix _ _ _ _ _ (hc _)] at this
    rw [mul_comm]; exact this
  have P : ∀ a, ∏ b, φR^[f * e b + sh] μ = (∏ b ∈ Finset.univ.erase a, φR^[f * e b + sh] μ) * φR^[f * e a + sh] μ :=
    fun a => (Finset.prod_erase_mul _ _ (Finset.mem_univ a)).symm
  calc _ = ∑ a, m a • ((∏ b ∈ Finset.univ.erase a, φR^[f * e b + sh] μ) •
        ((φR^[f * e a + sh] μ * φR^[sh] π) • B a (φ^[f * e a + sh] X))) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [P a, smul_comm _ (m a), mul_assoc, mul_smul]
    _ = ∑ a, m a • ((∏ b ∈ Finset.univ.erase a, φR^[f * e b + sh] μ) •
        (φR^[f * e a + sh] μ • ∑ i, φR^[sh] (c i) • B a (φ^[f * e a + sh] (y i)))) := by simp only [ha]
    _ = ∑ a, (∏ b, φR^[f * e b + sh] μ) • ∑ i, φR^[sh] (c i) • (m a • B a (φ^[f * e a + sh] (y i))) :=
          Finset.sum_congr rfl fun a _ => by
            have sc : ∀ (r : R) (x : M'), m a • r • x = r • m a • x := fun r x => smul_comm _ _ _
            rw [P a, mul_smul]
            simp only [Finset.smul_sum, sc]
    _ = 0 := by
          rw [← Finset.smul_sum, Finset.sum_comm]
          refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (smul_zero _)
          rw [← Finset.smul_sum, hy i, smul_zero]
end EichlerShimuraIwahori.IterateFixedKilling
end
section
open scoped Matrix
open Matrix
noncomputable section
namespace EichlerShimuraIwahori.RelationRegrouping
variable {p : ℕ} [Fact p.Prime]

theorem regroup {A : Type*} [AddCommMonoid A] {J : Type*} [Fintype J] (F : J → ℕ → A) (e : J → ℕ) (E : ℕ)
    (he : ∀ a, e a < E) : ∑ a, F a (e a) = ∑ j ∈ Finset.range E, ∑ a, if e a = j then F a j else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp [he a]

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℤ_[p] R] {G : Type*}

set_option maxHeartbeats 800000 in
theorem final (σ : G → R →+* R) (hσ : ∀ g z, σ g (algebraMap ℤ_[p] R z) = algebraMap ℤ_[p] R z)
    (φR : R →+* R) (hφi : Function.Injective φR) (f : ℕ) (hp0 : (p : R) ≠ 0)
    (frac : ∀ a b : R, b ≠ 0 → (∀ g, σ g a * b = a * σ g b) → ∃ (k : ℕ) (c : R), φR^[f] c = c ∧ (p : R) ^ k * a = c * b)
    {rL r' : ℕ} (ρL : G → Matrix (Fin rL) (Fin rL) ℤ_[p]) (Kx : Matrix (Fin rL) (Fin r') ℤ_[p])
    (ρ' : G → Matrix (Fin r') (Fin r') ℤ_[p]) (hK : ∀ g, Kx * ρ' g = ρL g * Kx)
    (μ : R) (hμ : μ ≠ 0) (Z : Matrix (Fin rL) (Fin rL) R) (hZ0 : Z.det ≠ 0)
    (hZ : ∀ g, μ • ((ρL g).map (algebraMap ℤ_[p] R) * Z.map (σ g)) = σ g μ • Z)
    {M M' : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] [∀ n, AddCommGroup (M' n)] [∀ n, Module R (M' n)]
    (Rel : ∀ n, M n → Prop) (y : Fin rL → ∀ n, M n) (hyR : ∀ i n, Rel n (y i n))
    (V : ∀ n, (Fin r' → R) →ₗ[R] M n)
    (link : ∀ (v : Fin r' → R) (c : Fin rL → R), Kx.map (algebraMap ℤ_[p] R) *ᵥ v = Z *ᵥ c →
      ∃ K : ℕ, ∀ n, (p : R) ^ K • V n v = (p : R) ^ K • ∑ i, c i • μ • y i n)
    (inj : ∀ v, (∀ n, V n v = 0) → v = 0)
    (φ : ∀ n, M n →+ M n) (hφ : ∀ n (r : R) x, φ n (r • x) = φR r • φ n x)
    (hφV : ∀ n v, φ n (V n v) = V n (fun l => φR (v l)))
    {J : Type*} [Fintype J] (B₀ : ∀ n, M n →ₗ[R] M' n) (B : J → ∀ n, M n →ₗ[R] M' n) (m : J → ℤ) (e : J → ℕ)
    (E s : ℕ) (c : R) (hc0 : c ≠ 0) (he : ∀ a, e a < E) (hB₀ : ∀ n y, B₀ n y = 0 → c • y = 0)
    (hrel : ∀ n y, Rel n y → ∑ a, m a • B a n ((φ n)^[f * e a + s] y) = 0)
    (Tz : ℕ → Matrix (Fin r') (Fin r') ℤ_[p]) (N : ℕ)
    (hT : ∀ j < E, ∀ l, ∃ k' : ℕ, ∀ n, (p : R) ^ k' • B₀ n (V n (fun m => algebraMap ℤ_[p] R (Tz j m l))) =
      (p : R) ^ (k' + N) • ∑ a, (if e a = j then m a else 0) • B a n (V n (Pi.single l 1)))
    (d : Fin r' → R) (hd : ∀ g, (ρ' g).map (algebraMap ℤ_[p] R) *ᵥ (fun l => σ g (d l)) = d) :
    ∑ j ∈ Finset.range E, (Tz j).map (algebraMap ℤ_[p] R) *ᵥ (fun l => φR^[f * j + s] (d l)) = 0 := by
  classical
  set al := algebraMap ℤ_[p] R
  have hd' : ∀ g, (ρL g).map al *ᵥ (fun l => σ g ((Kx.map al *ᵥ d) l)) = Kx.map al *ᵥ d := fun g => by
    have e1 : (fun l => σ g ((Kx.map al *ᵥ d) l)) = Kx.map al *ᵥ fun l => σ g (d l) := by
      funext l; rw [RingHom.map_mulVec]; congr 1; ext a b; exact hσ g _
    rw [e1, mulVec_mulVec, ← Matrix.map_mul, ← hK, Matrix.map_mul, ← mulVec_mulVec, hd]
  obtain ⟨K0, cc, hcc, hK0⟩ := IterateFixedKilling.core σ (fun g => (ρL g).map al) μ Z hZ0 hZ (Kx.map al *ᵥ d) hd'
    (fun a => φR^[f] a = a) (p : R) (fun a h => by rw [IterateFixedKilling.iter_mul, h, ← RingHom.coe_pow, map_natCast])
    fun a b hb h => by
      obtain ⟨k, c, h1, h2⟩ := frac a b hb h
      exact ⟨k, c, h1, h2⟩
  have hpf : ∀ k j, φR^[k] ((p : R) ^ j) = (p : R) ^ j := fun k j => by
    rw [← RingHom.coe_pow, map_pow, map_natCast]
  obtain ⟨K1, hK1⟩ := link (((p : R) ^ K0 * μ) • d) cc (by rw [mulVec_smul, hK0])
  set π := (p : R) ^ K1 * (p : R) ^ K0 with hπd
  have hX : ∀ n, (π * μ) • V n d = μ • ∑ i, ((p : R) ^ K1 * cc i) • y i n := fun n => by
    have := hK1 n
    rw [map_smul, smul_smul] at this
    rw [show π * μ = (p : R) ^ K1 * ((p : R) ^ K0 * μ) by ring, this]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => by congr 1; ring
  have hk : ∀ n, ((∏ a, φR^[f * e a + s] μ) * φR^[s] π) • ∑ a, m a • B a n ((φ n)^[f * e a + s] (V n d)) = 0 :=
    fun n => IterateFixedKilling.kill φR (φ n) (hφ n) (fun a => B a n) m e f s (V n d) (fun i => y i n)
      (fun i => (p : R) ^ K1 * cc i) μ π (fun i => by rw [IterateFixedKilling.iter_mul, hcc i, hpf])
      (by rw [hπd, IterateFixedKilling.iter_mul, hpf, hpf]) (hX n) (fun i => hrel n _ (hyR i n))
  have hφVit : ∀ k n v, (φ n)^[k] (V n v) = V n (fun l => φR^[k] (v l)) := fun k => by
    induction k with
    | zero => intro n v; rfl
    | succ k ih =>
      intro n v
      rw [Function.iterate_succ_apply', ih, hφV]
      congr 1; funext l; rw [Function.iterate_succ_apply']
  have hVs : ∀ n v, V n v = ∑ l, v l • V n (Pi.single l 1) := fun n v => by
    conv_lhs => rw [show v = ∑ l, v l • (Pi.single l 1 : Fin r' → R) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  obtain ⟨Sg, hSg⟩ : ∃ Sg : ∀ n, M' n, ∀ n, Sg n = ∑ j ∈ Finset.range E, ∑ l, φR^[f * j + s] (d l) •
      ∑ a, (if e a = j then m a else 0) • B a n (V n (Pi.single l 1)) := ⟨_, fun n => rfl⟩
  have hSum : ∀ n, ∑ a, m a • B a n ((φ n)^[f * e a + s] (V n d)) = Sg n := fun n => by
    have h1 : ∀ a, m a • B a n ((φ n)^[f * e a + s] (V n d)) =
        ∑ l, φR^[f * e a + s] (d l) • (m a • B a n (V n (Pi.single l 1))) := fun a => by
      rw [hφVit, hVs n, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_comm]
    rw [hSg, Finset.sum_congr rfl fun a _ => h1 a,
      regroup (fun a j => ∑ l, φR^[f * j + s] (d l) • (m a • B a n (V n (Pi.single l 1)))) e E he]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  choose! kk hkk using hT
  set KK := ∑ j ∈ Finset.range E, ∑ l, kk j l
  have hKK : ∀ j < E, ∀ l, kk j l ≤ KK := fun j hj l =>
    (Finset.single_le_sum (f := fun l => kk j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun j => ∑ l, kk j l) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj))
  have hT' : ∀ j < E, ∀ l n, (p : R) ^ KK • B₀ n (V n (fun m => al (Tz j m l))) =
      (p : R) ^ (KK + N) • ∑ a, (if e a = j then m a else 0) • B a n (V n (Pi.single l 1)) := fun j hj l n => by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (hKK j hj l)
    rw [ht, show kk j l + t + N = t + (kk j l + N) by ring, pow_add, pow_add _ t, mul_comm ((p : R) ^ kk j l),
      mul_smul, hkk j hj l n, mul_smul]
  set w := ∑ j ∈ Finset.range E, (Tz j).map al *ᵥ (fun l => φR^[f * j + s] (d l)) with hw
  have hVw : ∀ n, V n w = ∑ j ∈ Finset.range E, ∑ l, φR^[f * j + s] (d l) • V n (fun m => al (Tz j m l)) :=
    fun n => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (Tz j).map al *ᵥ (fun l => φR^[f * j + s] (d l)) = ∑ l, φR^[f * j + s] (d l) • (fun m => al (Tz j m l)) := by
        ext m; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [this, map_sum]; simp only [map_smul]
  have hB : ∀ n, B₀ n ((p : R) ^ KK • V n w) = (p : R) ^ (KK + N) • Sg n := fun n => by
    rw [hVw, Finset.smul_sum, map_sum, hSg n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.smul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm, map_smul, map_smul, hT' j (Finset.mem_range.1 hj) l n, smul_comm]
  have hit0 : ∀ k (x : R), x ≠ 0 → φR^[k] x ≠ 0 := fun k x hx h =>
    hx ((hφi.iterate k) (h.trans (Function.iterate_fixed (map_zero φR) k).symm))
  set Cst := (∏ a, φR^[f * e a + s] μ) * φR^[s] π
  have hC0 : Cst ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hit0 _ _ hμ)
    (hit0 _ _ (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)))
  have hw0 : ∀ n, V n ((c * (Cst * (p : R) ^ KK)) • w) = 0 := fun n => by
    have h1 : B₀ n ((Cst * (p : R) ^ KK) • V n w) = 0 := by
      rw [mul_smul, map_smul, hB, smul_comm, ← hSum, hk, smul_zero]
    rw [mul_smul, map_smul, map_smul]
    exact hB₀ n _ h1
  exact (smul_eq_zero.1 (inj _ hw0)).resolve_left (mul_ne_zero hc0 (mul_ne_zero hC0 (pow_ne_zero _ hp0)))
end EichlerShimuraIwahori.RelationRegrouping
end
end
section
namespace EichlerShimuraIwahori.IdempotentPieceDecomposition
variable {A : Type} [CommRing A]
inductive Piece (Q : A → Prop) : A → Prop
  | base {e : A} : IsIdempotentElem e → Q e → Piece Q e
  | split {e : A} (f : A) : IsIdempotentElem e → IsIdempotentElem f →
      Piece Q (e * f) → Piece Q (e * (1 - f)) → Piece Q e
variable {Q R : A → Prop}
theorem Piece.idem {e : A} (h : Piece Q e) : IsIdempotentElem e := by
  cases h <;> assumption
theorem Piece.bind {e : A} (h : Piece Q e) (k : ∀ x, IsIdempotentElem x → Q x → Piece R x) : Piece R e := by
  induction h with
  | base he q => exact k _ he q
  | split f he hf _ _ i1 i2 => exact .split f he hf i1 i2
theorem Piece.mono {e : A} (h : Piece Q e) (k : ∀ x, Q x → R x) : Piece R e :=
  h.bind fun x hx q => .base hx (k x q)
theorem below_aux {z e g : A} (he : IsIdempotentElem e) (h : z * (e * g) = z) : z * e = z := by
  have h' : e * e = e := he
  linear_combination (-(e - 1)) * h + z * g * h'
theorem Piece.sub {e : A} (h : Piece Q e) : Piece (fun z => Q z ∧ z * e = z) e := by
  induction h with
  | base he q => exact .base he ⟨q, he⟩
  | @split e f he hf _ _ i1 i2 =>
    exact .split f he hf (i1.mono fun x q => ⟨q.1, below_aux he q.2⟩)
      (i2.mono fun x q => ⟨q.1, below_aux he q.2⟩)
theorem Piece.all {ι : Type} (T : Finset ι) (Base : A → Prop) (P : ι → A → Prop)
    (hB : ∀ x y, Base x → y * x = y → Base y) (hP : ∀ a x y, P a x → y * x = y → P a y)
    (h : ∀ a x, IsIdempotentElem x → Base x → Piece (P a) x) {e : A} (he : IsIdempotentElem e)
    (b : Base e) : Piece (fun x => Base x ∧ ∀ a ∈ T, P a x) e := by
  classical
  induction T using Finset.induction_on with
  | empty => exact .base he ⟨b, by simp⟩
  | insert a T _ ih =>
    refine ih.bind fun x hx q => ?_
    refine (h a x hx q.1).sub.mono fun z r => ⟨hB x z q.1 r.2, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact r.1
    · exact hP c x z (q.2 c hc) r.2
theorem Piece.list {e : A} (h : Piece Q e) : ∃ L : List A, L.Pairwise (fun x y => x * y = 0) ∧ L.sum = e ∧
    ∀ x ∈ L, IsIdempotentElem x ∧ Q x ∧ x * e = x := by
  induction h with
  | @base e he q => exact ⟨[e], by simp, by simp, by simpa using ⟨he, q, he⟩⟩
  | @split e f he hf _ _ i1 i2 =>
    obtain ⟨L, p, s, m⟩ := i1
    obtain ⟨L', p', s', m'⟩ := i2
    refine ⟨L ++ L', List.pairwise_append.2 ⟨p, p', fun x hx y hy => ?_⟩, ?_, fun x hx => ?_⟩
    · have a := (m x hx).2.2
      have c := (m' y hy).2.2
      have f2 : f * f = f := hf
      calc x * y = (x * (e * f)) * (y * (e * (1 - f))) := by rw [a, c]
        _ = 0 := by linear_combination (-(x * y * e * e)) * f2
    · rw [List.sum_append, s, s']; ring
    · rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(m x hx).1, (m x hx).2.1, below_aux he (m x hx).2.2⟩
      · exact ⟨(m' x hx).1, (m' x hx).2.1, below_aux he (m' x hx).2.2⟩
theorem Piece.exists_completeOrthogonalIdempotents_of_piece (h : Piece Q 1) : ∃ (k : ℕ) (e : Fin k → A), CompleteOrthogonalIdempotents e ∧ ∀ r, Q (e r) := by
  obtain ⟨L, p, s, m⟩ := h.list
  have mem : ∀ r : Fin L.length, L.get r ∈ L := fun r => List.get_mem _ _
  refine ⟨L.length, L.get, ⟨⟨fun r => (m _ (mem r)).1, fun i j hij => ?_⟩, ?_⟩, fun r => (m _ (mem r)).2.1⟩
  · have pg := List.pairwise_iff_get.1 p
    rcases lt_or_gt_of_ne hij with c | c
    · exact pg _ _ c
    · show L.get i * L.get j = 0
      rw [mul_comm]; exact pg _ _ c
  · rw [← s]; simp [Fin.sum_univ_getElem]
end EichlerShimuraIwahori.IdempotentPieceDecomposition
end
