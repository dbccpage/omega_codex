import Mathlib
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

noncomputable section
namespace Classicality
namespace VandermondeDivisibility

def vandermondeDetRange (O : Type) [CommRing O] (m : ℕ) : O := (Matrix.vandermonde fun c : Fin m => (c : O)).det

theorem dvd_vandermonde_mul {O : Type} [CommRing O] (q : O) (m : ℕ) (F : ℕ → O)
    (h : ∀ c < m, q ∣ ∑ n ∈ Finset.range m, F n * (c : O) ^ n) : ∀ n < m, q ∣ vandermondeDetRange O m * F n := by
  intro n hn
  set V := Matrix.vandermonde fun c : Fin m => (c : O)
  set F' : Fin m → O := fun k => F k
  have h1 : ∀ c, q ∣ V.mulVec F' c := by
    intro c
    have := h c c.2
    rw [Finset.sum_range (fun n => F n * (c : O) ^ n)] at this
    convert this using 1
    simp only [V, F', Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : (V.adjugate.mulVec (V.mulVec F')) ⟨n, hn⟩ = vandermondeDetRange O m * F n := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [vandermondeDetRange, V, F', Matrix.smul_mulVec]
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun c _ => dvd_mul_of_dvd_right (h1 c) _

theorem vandermonde_ne_zero {O : Type} [CommRing O] [IsDomain O] [CharZero O] (m : ℕ) : vandermondeDetRange O m ≠ 0 := by
  rw [vandermondeDetRange, Matrix.det_vandermonde_ne_zero_iff]
  exact fun a b h => Fin.ext (Nat.cast_injective h)

theorem kron_inj {n m : ℕ} (f g : Fin n → ℕ) (hf : ∀ k, f k < m) (hg : ∀ k, g k < m)
    (h : ∑ k, f k * m ^ (k : ℕ) = ∑ k, g k * m ^ (k : ℕ)) : f = g := by
  induction n with
  | zero => funext k; exact k.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have e1 : ∀ f : Fin (n + 1) → ℕ, ∑ k : Fin n, f k.succ * m ^ (k.succ : ℕ) =
        m * ∑ k : Fin n, f k.succ * m ^ (k : ℕ) := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [e1, e1] at h
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have h0 : f 0 = g 0 := by
      have := congrArg (· % m) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using this
    have hrest : ∑ k : Fin n, f k.succ * m ^ (k : ℕ) = ∑ k : Fin n, g k.succ * m ^ (k : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
    have := ih (fun k => f k.succ) (fun k => g k.succ) (fun k => hf _) (fun k => hg _) hrest
    funext k
    exact Fin.cases h0 (fun k => congrFun this k) k

theorem dvd_cancel {O : Type} [CommRing O] [IsDomain O] {ϖ Δ z : O} {d A : ℕ} (hΔ : Associated Δ (ϖ ^ d))
    (hϖ : ϖ ≠ 0) (h : ϖ ^ (A + d) ∣ Δ * z) : ϖ ^ A ∣ z := by
  obtain ⟨u, hu⟩ := hΔ
  have h1 : ϖ ^ A * ϖ ^ d ∣ z * ϖ ^ d := by
    rw [← pow_add, ← hu]
    exact (h.mul_right (u : O)).trans (by rw [mul_comm Δ z, mul_assoc])
  exact (mul_dvd_mul_iff_right (pow_ne_zero d hϖ)).1 h1
end VandermondeDivisibility
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace PowerSeriesIdealPow
open VandermondeDivisibility

theorem split_ser {O : Type} [CommRing O] (i : ℕ) (g : PowerSeries O) :
    g = ∑ n ∈ Finset.range i, PowerSeries.C (PowerSeries.coeff n g) * PowerSeries.X ^ n +
      PowerSeries.X ^ i * PowerSeries.mk fun n => PowerSeries.coeff (n + i) g := by
  ext n
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
  rw [Finset.sum_ite_eq]
  by_cases h : n < i
  · rw [if_pos (Finset.mem_range.2 h), if_neg (by omega), add_zero]
  · rw [if_neg (by simpa using h), if_pos (by omega), Nat.sub_add_cancel (by omega), zero_add]

theorem mem_span_pow {O : Type} [CommRing O] {ϖ t : O} {i n : ℕ} (hn : n ≤ i) :
    PowerSeries.C (ϖ ^ (i - n) * t) * PowerSeries.X ^ n ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ i := by
  have e : PowerSeries.C (ϖ ^ (i - n) * t) * PowerSeries.X ^ n =
      PowerSeries.C t * ((PowerSeries.C ϖ) ^ (i - n) * PowerSeries.X ^ n) := by
    rw [map_mul, map_pow]; ring
  rw [e]
  refine Ideal.mul_mem_left _ _ ?_
  have hi : Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ i =
      Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ (i - n) * Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hi]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) _)
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)

theorem mem_span_pow_of_dvd_eval {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ϖ p : O} (hϖ : ϖ ≠ 0) {e dx i : ℕ} (he : 1 ≤ e)
    (hp : Associated p (ϖ ^ e)) (hdx : Associated (vandermondeDetRange O i) (ϖ ^ dx)) (g : PowerSeries O)
    (h : ∀ c < i, ∃ ev : PowerSeries O →ₐ[O] O, ev PowerSeries.X = p ^ (dx + 1) * c ∧
      ϖ ^ (e * (dx + 1) * i) ∣ ev g) : g ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ i := by
  set b := dx + 1
  set P := p ^ b
  have hP : ∀ n, Associated (P ^ n) (ϖ ^ (e * b * n)) := fun n => by
    rw [pow_mul, pow_mul]
    exact (hp.pow_pow (n := b)).pow_pow
  have hv : ∀ c < i, ϖ ^ (e * b * i) ∣ ∑ n ∈ Finset.range i, (PowerSeries.coeff n g * P ^ n) * (c : O) ^ n := by
    intro c hc
    obtain ⟨ev, hX, hd⟩ := h c hc
    have ee := congrArg ev (split_ser i g)
    rw [map_add, map_sum, map_mul, map_pow, hX] at ee
    have hC : ∀ a, ev (PowerSeries.C a) = a := fun a => by
      simpa [PowerSeries.algebraMap_apply] using ev.commutes a
    simp only [map_mul, map_pow, hC, hX] at ee
    have ht : ϖ ^ (e * b * i) ∣ (P * c) ^ i * ev (PowerSeries.mk fun n => PowerSeries.coeff (n + i) g) := by
      refine Dvd.dvd.mul_right ?_ _
      rw [mul_pow]
      exact ((hP i).symm.dvd).mul_right _
    have := dvd_sub hd ht
    rw [ee, add_sub_cancel_right] at this
    convert this using 1
    exact Finset.sum_congr rfl fun n _ => by rw [mul_pow]; ring
  have hcoef : ∀ n < i, ϖ ^ (i - n) ∣ PowerSeries.coeff n g := by
    intro n hn
    have h1 := dvd_vandermonde_mul _ i _ hv n hn
    have h2 : ϖ ^ (e * b * (i - n) + e * b * n) ∣ P ^ n * (vandermondeDetRange O i * PowerSeries.coeff n g) := by
      rw [← mul_add, Nat.sub_add_cancel hn.le]
      exact h1.trans (by rw [mul_comm (P ^ n), mul_assoc])
    have h3 := dvd_cancel (hP n) hϖ h2
    refine dvd_cancel (A := i - n) hdx hϖ ((pow_dvd_pow ϖ ?_).trans h3)
    have hk : 1 ≤ i - n := by omega
    generalize i - n = k at hk ⊢
    have hb : b = dx + 1 := rfl
    have h4 : b * k ≤ e * b * k := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ he
    have h5 : k + dx ≤ b * k := by rw [hb]; nlinarith
    omega
  rw [split_ser i g]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun n hn => ?_) ?_
  · obtain ⟨t, ht⟩ := hcoef n (Finset.mem_range.1 hn)
    rw [ht]
    exact mem_span_pow (Finset.mem_range.1 hn).le
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
end PowerSeriesIdealPow
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace KroneckerSubstitution
open VandermondeDivisibility

theorem kron_lt {n m : ℕ} (f : Fin n → ℕ) (hf : ∀ k, f k < m) : ∑ k, f k * m ^ (k : ℕ) < m ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have e1 : ∑ k : Fin n, f k.succ * m ^ (k.succ : ℕ) = m * ∑ k : Fin n, f k.succ * m ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [e1]
    have h1 := ih (fun k => f k.succ) (fun k => hf _)
    have h0 := hf 0
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [pow_succ]
    generalize ∑ k : Fin n, f k.succ * m ^ (k : ℕ) = s at h1 ⊢
    have : s + 1 ≤ m ^ n := h1
    nlinarith

variable {J : Type} [Fintype J]

def kap (m : ℕ) (l : J →₀ ℕ) : ℕ := l.sum fun x k => k * m ^ (Fintype.equivFin J x : ℕ)

theorem kap_eq (m : ℕ) (l : J →₀ ℕ) :
    kap m l = ∑ k : Fin (Fintype.card J), l ((Fintype.equivFin J).symm k) * m ^ (k : ℕ) := by
  rw [kap, Finsupp.sum_fintype _ _ (fun _ => by simp), ← Equiv.sum_comp (Fintype.equivFin J)]
  simp

theorem kap_lt {m : ℕ} {l : J →₀ ℕ} (hl : ∀ x, l x < m) : kap m l < m ^ Fintype.card J := by
  rw [kap_eq]
  exact kron_lt _ fun k => hl _

theorem kap_inj {m : ℕ} {l l' : J →₀ ℕ} (hl : ∀ x, l x < m) (hl' : ∀ x, l' x < m) (h : kap m l = kap m l') : l = l' := by
  rw [kap_eq, kap_eq] at h
  have := kron_inj _ _ (fun k => hl _) (fun k => hl' _) h
  ext x
  simpa using congrFun this (Fintype.equivFin J x)

theorem prod_pt {O : Type} [CommRing O] (ϖ : O) (a m : ℕ) (t : O) (l : J →₀ ℕ) :
    (l.prod fun x k => (ϖ ^ a * t ^ (m ^ (Fintype.equivFin J x : ℕ))) ^ k) =
      ϖ ^ (a * l.sum fun _ k => k) * t ^ kap m l := by
  simp only [Finsupp.prod, Finsupp.sum, kap, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _
end KroneckerSubstitution
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace DualReversal
variable {K : Type} [CommRing K] {N : ℕ}

theorem rev_sum (f : Fin N → K) : ∑ l : Fin N, f l.rev = ∑ l, f l :=
  Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

def jt (A : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => A j.rev i.rev

theorem antiTranspose_mul₃ (A B : Matrix (Fin N) (Fin N) K) : jt (A * B) = jt B * jt A := by
  ext i j
  simp only [jt, Matrix.of_apply, Matrix.mul_apply]
  rw [← rev_sum]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem antiTranspose_one : jt (1 : Matrix (Fin N) (Fin N) K) = 1 := by
  ext i j
  simp [jt, Matrix.one_apply, Fin.rev_inj, eq_comm]

def dual (g : GL (Fin N) K) : GL (Fin N) K :=
  ⟨jt (g⁻¹).val, jt g.val, by rw [← antiTranspose_mul₃, Units.mul_inv, antiTranspose_one], by rw [← antiTranspose_mul₃, Units.inv_mul, antiTranspose_one]⟩

theorem dual_val (g : GL (Fin N) K) (i j : Fin N) : (dual g).val i j = (g⁻¹).val j.rev i.rev := rfl

theorem dual_inv_val (g : GL (Fin N) K) (i j : Fin N) : ((dual g)⁻¹).val i j = g.val j.rev i.rev := rfl

theorem dual_dual (g : GL (Fin N) K) : dual (dual g) = g := by
  ext i j
  simp [dual_val, dual_inv_val, Fin.rev_rev]

theorem dual_mul (g h : GL (Fin N) K) : dual (g * h) = dual g * dual h := by
  ext i j
  change jt ((g * h)⁻¹).val i j = (jt (g⁻¹).val * jt (h⁻¹).val) i j
  rw [← antiTranspose_mul₃, mul_inv_rev, Units.val_mul]
end DualReversal
end Classicality
end
end
section

open IsLocalRing
open scoped Classical

noncomputable section
namespace Classicality
namespace InvolutionClasses
variable {B₀ B Mo : Type} [CommRing B₀] [CommRing B] (deg : Mo → ℕ) (hfin : ∀ d, {j | deg j ≤ d}.Finite)

def cls (d : ℕ) : Finset Mo := (hfin d).toFinset.filter (fun l => deg l = d)

theorem mem_cls {d : ℕ} {l : Mo} : l ∈ cls deg hfin d ↔ deg l = d := by
  simp only [cls, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

variable (f : B₀ →+* B) (s : Mo → Mo →₀ B₀)

def substitutionLinearMap : (↥(Set.univ : Set Mo) → B) →ₗ[B] (↥(Set.univ : Set Mo) → B) where
  toFun μ j := ∑ l ∈ cls deg hfin (deg j), f (s j l) * μ ⟨l, trivial⟩
  map_add' μ ν := by
    funext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c μ := by
    funext j
    simp [Finset.mul_sum, mul_left_comm]

variable {deg hfin f s}

theorem sum_cls (hs : ∀ j l, s j l ≠ 0 → deg l = deg j) (j : Mo) (g : Mo → B₀ → B) (hg : ∀ l, g l 0 = 0) :
    (s j).sum g = ∑ l ∈ cls deg hfin (deg j), g l (s j l) :=
  Finsupp.sum_of_support_subset _ (fun l hl => (mem_cls deg hfin).2 (hs j l (Finsupp.mem_support_iff.1 hl))) _
    (fun l _ => hg l)

theorem substitutionLinearMap_involutive (hs : ∀ j l, s j l ≠ 0 → deg l = deg j)
    (hinv : ∀ j m, ((s j).sum fun l c => c * s l m) = if j = m then 1 else 0) (μ : ↥(Set.univ : Set Mo) → B) :
    substitutionLinearMap deg hfin f s (substitutionLinearMap deg hfin f s μ) = μ := by
  funext j
  simp only [substitutionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  have e1 : ∀ l ∈ cls deg hfin (deg (j : Mo)), f (s j l) * ∑ m ∈ cls deg hfin (deg l), f (s l m) * μ ⟨m, trivial⟩ =
      ∑ m ∈ cls deg hfin (deg (j : Mo)), f (s j l * s l m) * μ ⟨m, trivial⟩ := by
    intro l hl
    rw [(mem_cls deg hfin).1 hl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, mul_assoc]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ m ∈ cls deg hfin (deg (j : Mo)), ∑ l ∈ cls deg hfin (deg (j : Mo)), f (s j l * s l m) * μ ⟨m, trivial⟩ =
      (if (j : Mo) = m then 1 else 0) * μ ⟨m, trivial⟩ := by
    intro m _
    rw [← Finset.sum_mul, ← map_sum, ← sum_cls hs j (fun l c => c * s l m) (fun l => zero_mul _), hinv]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e2]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos ((mem_cls deg hfin).2 rfl)]

theorem substitutionLinearMap_mem_pow (hs : ∀ j l, s j l ≠ 0 → deg l = deg j) [IsLocalRing B] {C i : ℕ} {μ : ↥(Set.univ : Set Mo) → B}
    (h : ∀ j : ↥(Set.univ : Set Mo), μ j ∈ maximalIdeal B ^ ((i - deg j) / C)) (j : ↥(Set.univ : Set Mo)) :
    substitutionLinearMap deg hfin f s μ j ∈ maximalIdeal B ^ ((i - deg j) / C) := by
  simp only [substitutionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine Ideal.sum_mem _ fun l hl => Ideal.mul_mem_left _ _ ?_
  have := h ⟨l, trivial⟩
  rwa [show deg l = deg (j : Mo) from (mem_cls deg hfin).1 hl] at this
end InvolutionClasses
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
namespace SubstitutedSumCongruence
variable {Mo : Type} {O : Type} [CommRing O]

theorem sum_eq_of {R : Type} [AddCommMonoid R] (P : Mo → Prop) (h : Mo → R) (hz : ∀ l, ¬ P l → h l = 0) (S S' : Finset Mo)
    (hS : ∀ l, P l → l ∈ S) (hS' : ∀ l, P l → l ∈ S') : ∑ l ∈ S, h l = ∑ l ∈ S', h l := by
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := S) (s₂ := S'))
    (fun l hl hn => hz l fun hp => hn (Finset.mem_inter.2 ⟨hl, hS' l hp⟩)),
    Finset.sum_subset (Finset.inter_subset_right (s₁ := S) (s₂ := S'))
    (fun l hl hn => hz l fun hp => hn (Finset.mem_inter.2 ⟨hS l hp, hl⟩))]

theorem dvd_substitution_coordinates_sub (deg : Mo → ℕ) (s : Mo → Mo →₀ O) (hs : ∀ j l, s j l ≠ 0 → deg l = deg j) (A w v : Mo → O)
    (hsv : ∀ l, ((s l).sum fun m c => c * w m) = v l) (ϖ : O) (R D : ℕ) (hA : ∀ l, D < deg l → ϖ ^ R ∣ A l)
    (S₀ : Finset Mo) (h₀ : ∀ l, l ∈ S₀ ↔ deg l ≤ D) (G : Mo → Finset Mo) (hG : ∀ m l, deg l = deg m → l ∈ G m)
    (S : Finset Mo) (hS : S₀ ⊆ S) :
    ϖ ^ R ∣ (∑ m ∈ S, (∑ l ∈ G m, A l * s l m) * w m) - ∑ l ∈ S₀, A l * v l := by
  have hz : ∀ m l, ¬ deg l = deg m → A l * s l m = 0 := fun m l h => by
    by_cases h' : s l m = 0
    · rw [h', mul_zero]
    · exact absurd (hs l m h').symm h
  have e1 : ∑ m ∈ S₀, (∑ l ∈ G m, A l * s l m) * w m = ∑ l ∈ S₀, A l * v l := by
    have e2 : ∀ m ∈ S₀, (∑ l ∈ G m, A l * s l m) * w m = ∑ l ∈ S₀, A l * (s l m * w m) := fun m hm => by
      rw [sum_eq_of (fun l => deg l = deg m) _ (hz m) (G m) S₀ (hG m) (fun l hl => (h₀ l).2 (hl ▸ (h₀ m).1 hm)),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_sum, ← hsv l, Finsupp.sum]
    congr 1
    refine (Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)).symm
    · exact (h₀ m).2 ((hs l m (Finsupp.mem_support_iff.1 hm)).symm ▸ (h₀ l).1 hl)
    · rw [Finsupp.notMem_support_iff.1 hm, zero_mul]
  rw [← e1, ← Finset.sum_sdiff hS, add_sub_cancel_right]
  refine Finset.dvd_sum fun m hm => Dvd.dvd.mul_right (Finset.dvd_sum fun l _ => ?_) _
  have hm' : D < deg m := lt_of_not_ge fun h => (Finset.mem_sdiff.1 hm).2 ((h₀ m).2 h)
  by_cases h' : s l m = 0
  · rw [h', mul_zero]; exact dvd_zero _
  · exact Dvd.dvd.mul_right (hA l ((hs l m h') ▸ hm')) _

theorem dvd_sum_substituted_monomials_sub (s : Mo →₀ O) (B : Mo → Mo → O) (w w' : Mo → O) (U ϖ : O) (R : ℕ) (S : Finset Mo)
    (hB : ∀ l ∈ s.support, ϖ ^ R ∣ ∑ m ∈ S, B l m * w m - U * w' l) :
    ϖ ^ R ∣ (∑ m ∈ S, (s.sum fun l c => c * B l m) * w m) - U * s.sum fun l c => c * w' l := by
  have e : (∑ m ∈ S, (s.sum fun l c => c * B l m) * w m) - U * (s.sum fun l c => c * w' l) =
      ∑ l ∈ s.support, s l * (∑ m ∈ S, B l m * w m - U * w' l) := by
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact Finset.dvd_sum fun l hl => Dvd.dvd.mul_left (hB l hl) _
end SubstitutedSumCongruence
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing Filter MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralKillingStatements
namespace T
def MainCellAnnihilation : Prop := ∀ (p : ℕ) [Fact p.Prime] (B₀ B Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V : Type) [CommRing B₀] [Algebra ℤ_[p] B₀] [CommRing B]
  [IsLocalRing B] [Algebra ℤ_[p] B] [Group Γ] [Group Γ'] [Group 𝒢t] [Group 𝔓] [Group 𝒢] [Fintype V]
  (π : Γ →* Γ') (s : Γ' →* Γ) (Pt : HeckeMonoidDatum Γ 𝒢t σt) (PG : HeckeMonoidDatum Γ' 𝒢 σ) (ϖ : B₀) (deg : Mo → ℕ) (deg' : Mo' → ℕ) (C : ℕ)
  (𝔞 : MonoidActionMatrices B₀ Pt.Δ Mo ϖ deg C) (𝔟 : MonoidActionMatrices B₀ PG.Δ Mo' ϖ deg' C) (a₀ : σt) (r ρ : ℕ)
  (d : ClassicalityData p B₀ Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V π s Pt PG ϖ 𝔞 𝔟 a₀ r ρ) (f : B₀ →ₐ[ℤ_[p]] B) (U : Ultrafilter ℕ) (R : ℕ → Type)
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor B Γ' U R) (M : ProfiniteCoefficientModule B PG.Δ) (γ : ℕ → Γ') (c : ∀ n, R n) (g : ℕ → (d.Q d.c₀).Δ)
  (ε : (V → ℤ) → B₀) (ζ : Fin ρ → ℤ_[p]ˣ),
  Classicality.T.MonomialModuleProperties → Classicality.T.TwLaw → CompleteLocalCoefficient B (f ϖ) → 𝒳.I = maximalIdeal B → (p : B) ∈ 𝒳.I → IsMono 𝔟 (f : B₀ →+* B) Set.univ M →
  (∀ n, (g n : 𝔓) = d.sc (PG.ι (γ n))) → ActsByWeightInLimit 𝔞 U (fun n => d.φ d.c₀ (g n)) (d.wt d.c₀) ε →
  (∀ i, MatrixUltralimit₂ U (fun n => d.Ad i (PG.ι (γ n))) (Matrix.diagonal fun l => (ζ l : ℤ_[p]))) →
  ∀ (Y : Type) [MulAction Γ' Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (θ' : ∀ n, MvPolynomial σ (R n)) (z' : Ideal (∀ n, MvPolynomial σ (R n)))
    (q : ℕ), CentralAdjointLimitData p Y 𝒳 PG γ c → z'.IsPrime → ¬ ZeroAt z' ((((𝒳.tw PG M).cy 𝒜 ℬ).cone θ').L U q) →
    cR σ c - 𝒳.cA σ (f (ε 0 * algebraMap ℤ_[p] B₀ ((∏ l ∈ d.I₀, ζ l)⁻¹ : ℤ_[p]ˣ))) ∈ z'
end T
end CentralKillingStatements
end Classicality
end
end
section

open IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EmbeddingCount

theorem p_assoc (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
    [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] (ϖ : O) (hO : CoefficientRingConditions p O E ϖ) : ∃ (w : O) (e : ℕ), 0 < e ∧ (p : O) = w * ϖ ^ e := by
  have hp0 : (p : O) ≠ 0 := by
    intro h
    have h2 := congrArg (algebraMap O E) h
    rw [map_natCast, map_zero, ← map_natCast (algebraMap ℚ_[p] E)] at h2
    have h3 := (algebraMap ℚ_[p] E).injective (h2.trans (map_zero _).symm)
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h3
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp0 hO.irr
  refine ⟨(u⁻¹ : Oˣ), n, Nat.pos_of_ne_zero fun hn => ?_, ?_⟩
  · subst hn
    rw [pow_zero] at hu
    exact (mem_maximalIdeal _).1 hO.pm (isUnit_of_mul_isUnit_left (by rw [hu]; exact isUnit_one))
  · rw [← hu, mul_comm (p : O), ← mul_assoc, Units.inv_mul, one_mul]

def evC (O : Type) [CommRing O] : PowerSeries O →ₐ[O] O :=
  { PowerSeries.constantCoeff with commutes' := fun r => by simp }

theorem evC_eq_constantCoeff (O : Type) [CommRing O] (κ : PowerSeries O) : evC O κ = PowerSeries.constantCoeff κ := rfl

theorem evC_X (p : ℕ) (O : Type) [CommRing O] : evC O PowerSeries.X = (p : O) * (0 : ℕ) := by
  simp [evC_eq_constantCoeff]

theorem split_X (O : Type) [CommRing O] (κ : PowerSeries O) : ∃ q, κ = PowerSeries.C (evC O κ) + PowerSeries.X * q := by
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.2 (show PowerSeries.constantCoeff (κ - PowerSeries.C (evC O κ)) = 0 by
    simp [evC_eq_constantCoeff])
  exact ⟨q, by rw [← hq]; ring⟩

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)

theorem d_pos (v : L.V) : 0 < L.d v := by
  by_contra h
  have h0 : L.d v = 0 := by omega
  have : (1 : L.K v) = 0 := by
    apply (L.bs v).repr.injective
    ext i
    exact (Fin.cast h0 i).elim0
  exact one_ne_zero this

theorem card_emb (v : L.V) : (Finset.univ.filter (L.pl · = v)).card = L.d v := by
  have h := L.nrm v fun w => algebraMap ℚ_[p] (L.K w) (p : ℚ_[p])
  rw [Algebra.norm_algebraMap_of_basis (L.bs v), Fintype.card_fin] at h
  have h2 : ∀ e ∈ Finset.univ.filter (L.pl · = v), L.τ e (algebraMap ℚ_[p] (L.K (L.pl e)) (p : ℚ_[p])) =
      algebraMap ℚ_[p] E (p : ℚ_[p]) := fun e _ => (L.τ e).commutes _
  rw [Finset.prod_congr rfl h2, Finset.prod_const, ← map_pow] at h
  have h3 := (algebraMap ℚ_[p] E).injective h
  rw [← Nat.cast_pow, ← Nat.cast_pow] at h3
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (Nat.cast_injective h3)).symm
end

end EmbeddingCount
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PositionGapSum

theorem pos_cover (m : ℕ) (o : Bool) (y : Fin (2 * m)) : (∃ a, y = cellBlockPosition m o false a) ∨ (∃ c, y = cellBlockPosition m o true c) := by
  by_cases h : y.val < m
  · cases o
    · right; exact ⟨⟨y.val, h⟩, Fin.ext (by simp [cellBlockPosition, posB])⟩
    · left; exact ⟨⟨y.val, h⟩, Fin.ext (by simp [cellBlockPosition, posB])⟩
  · have h2 : y.val - m < m := by have := y.2; omega
    cases o
    · left; exact ⟨⟨y.val - m, h2⟩, Fin.ext (by simp [cellBlockPosition, posB]; omega)⟩
    · right; exact ⟨⟨y.val - m, h2⟩, Fin.ext (by simp [cellBlockPosition, posB]; omega)⟩

theorem posW_injective (m : ℕ) (o b : Bool) : Function.Injective (cellBlockPosition m o b) := by
  intro a a' h
  have h2 := congrArg Fin.val h
  cases o <;> cases b <;> simp [cellBlockPosition, posB] at h2 <;> exact Fin.ext h2

theorem gap_sum (m : ℕ) (o : Bool) (b : Fin (2 * m) → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (hgap : ∀ a c, b (cellBlockPosition m o false a) + K < b (cellBlockPosition m o true c)) (S : Finset (Fin (2 * m))) (hS : S.card = m)
    (hne : S ≠ Finset.univ.image (cellBlockPosition m o false)) :
    K + 1 ≤ ∑ x ∈ S, b x - ∑ x ∈ Finset.univ.image (cellBlockPosition m o false), b x := by
  set low := Finset.univ.image (cellBlockPosition m o false) with hlow
  have hcl : low.card = m := by
    rw [hlow, Finset.card_image_of_injective _ (posW_injective m o false)]; simp
  have hsd : (S \ low).card = (low \ S).card := Finset.card_sdiff_comm (by rw [hS, hcl])
  have hne' : (S \ low).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hne
    exact Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1 h0) (by rw [hS, hcl])
  set Tv := ((S \ low).image b).min' (hne'.image b) with hT
  obtain ⟨y₀, hy₀, hby₀⟩ := Finset.mem_image.1 (Finset.min'_mem ((S \ low).image b) (hne'.image b))
  have hhigh : ∀ y ∈ S \ low, ∃ c, y = cellBlockPosition m o true c := by
    intro y hy
    rcases pos_cover m o y with ⟨a, rfl⟩ | h
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (Finset.mem_sdiff.1 hy).2
    · exact h
  have hlowle : ∀ x ∈ low \ S, b x ≤ Tv - K - 1 := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hx).1
    obtain ⟨c, hc⟩ := hhigh y₀ hy₀
    have := hgap a c
    rw [← hc, hby₀] at this
    omega
  have hhighle : ∀ y ∈ S \ low, Tv ≤ b y := fun y hy => Finset.min'_le _ _ (Finset.mem_image_of_mem b hy)
  have e := Finset.sum_sdiff_sub_sum_sdiff (s₂ := S) (s₁ := low) (f := b)
  have h1 := Finset.card_nsmul_le_sum (S \ low) b Tv hhighle
  have h2 := Finset.sum_le_card_nsmul (low \ S) b (Tv - K - 1) hlowle
  rw [nsmul_eq_mul] at h1 h2
  rw [← hsd] at h2
  have ht : (1 : ℤ) ≤ ((S \ low).card : ℤ) := by exact_mod_cast hne'.card_pos
  nlinarith

end PositionGapSum
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PadicUnitDigits

theorem p_nonunit (p : ℕ) [Fact p.Prime] : ¬ IsUnit (p : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  intro h
  have h2 := congrArg (fun x : ℝ => x⁻¹) h
  simp only [inv_inv, inv_one] at h2
  linarith

theorem unit_of_one_add (p : ℕ) [Fact p.Prime] (t : ℤ_[p]) : IsUnit (1 + (p : ℤ_[p]) * t) := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (1 + (p : ℤ_[p]) * t) with h | h
  · exact h
  · exfalso
    have : (1 : ℤ_[p]) - (1 + p * t) = (p : ℤ_[p]) * (-t) := by ring
    rw [this] at h
    exact p_nonunit p (isUnit_of_mul_isUnit_left h)

def aU (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ := (unit_of_one_add p 2).unit

theorem coe_aU_eq_one_add_two_mul (p : ℕ) [Fact p.Prime] : (aU p : ℤ_[p]) = ((1 + 2 * p : ℕ) : ℤ_[p]) := by
  simp only [aU, IsUnit.unit_spec]; push_cast; ring

theorem aU_pow_ne_one (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) : aU p ^ n ≠ 1 := by
  intro h
  have h2 := congrArg (fun u : ℤ_[p]ˣ => (u : ℤ_[p])) h
  simp only [Units.val_pow_eq_pow_val, coe_aU_eq_one_add_two_mul, Units.val_one] at h2
  rw [← Nat.cast_pow, ← Nat.cast_one] at h2
  have h3 := Nat.cast_injective h2
  have h4 : 1 < 1 + 2 * p := by have := (Fact.out : p.Prime).pos; omega
  have h5 := Nat.one_lt_pow hn h4
  exact (ne_of_gt h5) h3

theorem aU_zpow_ne_one (p : ℕ) [Fact p.Prime] (N : ℤ) (hN : N ≠ 0) : aU p ^ N ≠ 1 := by
  rcases Int.eq_nat_or_neg N with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact aU_pow_ne_one p n (by omega)
  · rw [zpow_neg, zpow_natCast, inv_ne_one]; exact aU_pow_ne_one p n (by omega)

theorem prime_dvd_aU_pow_sub_one (p : ℕ) [Fact p.Prime] (n : ℕ) : (p : ℤ_[p]) ∣ ((aU p ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  rw [Units.val_pow_eq_pow_val, coe_aU_eq_one_add_two_mul]
  have : ((1 + 2 * p : ℕ) : ℤ_[p]) = 1 + p * 2 := by push_cast; ring
  rw [this]
  have h1 : (p : ℤ_[p]) ∣ (1 + p * 2) - 1 := ⟨2, by ring⟩
  have h2 := sub_dvd_pow_sub_pow (1 + (p : ℤ_[p]) * 2) 1 n
  rw [one_pow] at h2
  exact h1.trans h2

theorem not_mem_of_ne {S : Type} [CommRing S] (p : ℕ) [Fact p.Prime] (φ : ℤ_[p] →+* S) (z : Ideal S) (hz : z.IsPrime)
    (hp : φ p ∉ z) (x : ℤ_[p]) (hx : x ≠ 0) : φ x ∉ z := by
  rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow]
  intro h
  rcases hz.mem_or_mem h with h1 | h1
  · exact hz.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ((PadicInt.unitCoeff hx).isUnit.map φ))
  · exact hp (hz.mem_of_pow_mem _ h1)

theorem zpow_sub_ne (p : ℕ) [Fact p.Prime] (N N' : ℤ) (h : N ≠ N') :
    ((aU p ^ N : ℤ_[p]ˣ) : ℤ_[p]) - ((aU p ^ N' : ℤ_[p]ˣ) : ℤ_[p]) ≠ 0 := by
  intro h0
  have : aU p ^ N = aU p ^ N' := Units.ext (sub_eq_zero.1 h0)
  have h2 : aU p ^ (N - N') = 1 := by rw [zpow_sub, this, mul_inv_cancel]
  exact aU_zpow_ne_one p (N - N') (sub_ne_zero.2 h) h2

theorem digits_zero (G : ℤ) (hG : 0 < G) : ∀ (k : ℕ) (a : ℕ → ℤ), (∀ i, 2 * |a i| < G) →
    ∑ i ∈ Finset.range k, a i * G ^ i = 0 → ∀ i < k, a i = 0 := by
  intro k
  induction k with
  | zero => intro a _ _ i hi; omega
  | succ k ih =>
    intro a ha hs
    rw [Finset.sum_range_succ'] at hs
    have e : ∑ i ∈ Finset.range k, a (i + 1) * G ^ (i + 1) = G * ∑ i ∈ Finset.range k, a (i + 1) * G ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, pow_zero, mul_one] at hs
    have h0 : a 0 = 0 := by
      have hd : G ∣ a 0 := ⟨-(∑ i ∈ Finset.range k, a (i + 1) * G ^ i), by linarith⟩
      have := ha 0
      exact Int.eq_zero_of_abs_lt_dvd hd (by have := abs_nonneg (a 0); linarith)
    rw [h0, add_zero] at hs
    have hs' : ∑ i ∈ Finset.range k, a (i + 1) * G ^ i = 0 := by
      rcases mul_eq_zero.1 hs with h | h
      · omega
      · exact h
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact ih (fun i => a (i + 1)) (fun i => ha _) hs' i (by omega)

end PadicUnitDigits
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PadicUnitPowerDigits

def zeta (p : ℕ) [Fact p.Prime] (V : Type) [Fintype V] (G : ℕ) (v : V) : ℤ_[p]ˣ :=
  PadicUnitDigits.aU p ^ (G ^ ((Fintype.equivFin V v : ℕ)))

theorem zeta_dvd (p : ℕ) [Fact p.Prime] (V : Type) [Fintype V] (G : ℕ) (v : V) :
    (p : ℤ_[p]) ∣ ((zeta p V G v : ℤ_[p]ˣ) : ℤ_[p]) - 1 := PadicUnitDigits.prime_dvd_aU_pow_sub_one p _

theorem zpow_finset_sum₂ {ι G : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

theorem prod_zeta (p : ℕ) [Fact p.Prime] (V : Type) [Fintype V] (G : ℕ) (E : V → ℤ) :
    ∏ v, zeta p V G v ^ E v = PadicUnitDigits.aU p ^ (∑ v, E v * (G : ℤ) ^ ((Fintype.equivFin V v : ℕ))) := by
  rw [zpow_finset_sum₂]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [zeta, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast; ring

theorem digits_ne (V : Type) [Fintype V] (G : ℤ) (hG : 0 < G) (E E' : V → ℤ) (hne : ∃ v, E v ≠ E' v)
    (hb : ∀ v, 2 * |E v - E' v| < G) :
    ∑ v, E v * G ^ ((Fintype.equivFin V v : ℕ)) ≠ ∑ v, E' v * G ^ ((Fintype.equivFin V v : ℕ)) := by
  intro h
  set n := Fintype.card V
  set eq := Fintype.equivFin V
  set a : ℕ → ℤ := fun i => if h : i < n then E (eq.symm ⟨i, h⟩) - E' (eq.symm ⟨i, h⟩) else 0 with ha
  have h0 : ∑ i ∈ Finset.range n, a i * G ^ i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => a i * G ^ i) n]
    have e1 : ∑ v, (E v - E' v) * G ^ ((eq v : ℕ)) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]; rw [h, sub_self]
    rw [← e1]
    refine (Fintype.sum_equiv eq _ _ fun v => ?_).symm
    simp [ha]
  have hall := PadicUnitDigits.digits_zero G hG n a (fun i => by
    simp only [ha]; split_ifs
    · exact hb _
    · simpa using hG) h0
  obtain ⟨v, hv⟩ := hne
  have := hall (eq v) (eq v).2
  simp [ha] at this
  have h2 := this (eq v).2
  exact hv (by linarith)

theorem fac_not_mem (p : ℕ) [Fact p.Prime] {S B₀ B : Type} [CommRing S] [CommRing B₀] [Algebra ℤ_[p] B₀] [CommRing B]
    [Algebra ℤ_[p] B] (al : B →+* S) (f : B₀ →ₐ[ℤ_[p]] B) (z : Ideal S) (hz : z.IsPrime)
    (hp : al (algebraMap ℤ_[p] B p) ∉ z) (cc : S) (ε₀ εx X : B₀) (u₀ uJ : ℤ_[p]) (Y₀ Yx : ℤ_[p]) (hX : al (f X) ∈ z)
    (h₀ : ∃ q, ε₀ = algebraMap ℤ_[p] B₀ Y₀ + X * q) (hx : ∃ q, εx = algebraMap ℤ_[p] B₀ Yx + X * q)
    (hK : cc - al (f (ε₀ * algebraMap ℤ_[p] B₀ u₀)) ∈ z) (hne : Yx * uJ - Y₀ * u₀ ≠ 0) :
    cc - al (f εx * algebraMap ℤ_[p] B uJ) ∉ z := by
  intro hF
  obtain ⟨q₀, rfl⟩ := h₀
  obtain ⟨qx, rfl⟩ := hx
  have e : al (algebraMap ℤ_[p] B (Yx * uJ - Y₀ * u₀)) =
      (cc - al (f ((algebraMap ℤ_[p] B₀ Y₀ + X * q₀) * algebraMap ℤ_[p] B₀ u₀))) -
        (cc - al (f (algebraMap ℤ_[p] B₀ Yx + X * qx) * algebraMap ℤ_[p] B uJ)) -
        al (f X) * al (f qx * algebraMap ℤ_[p] B uJ - f q₀ * algebraMap ℤ_[p] B u₀) := by
    simp only [map_sub, map_mul, map_add, AlgHom.commutes]
    ring
  have hm : al (algebraMap ℤ_[p] B (Yx * uJ - Y₀ * u₀)) ∈ z := by
    rw [e]; exact z.sub_mem (z.sub_mem hK hF) (z.mul_mem_right _ hX)
  exact PadicUnitDigits.not_mem_of_ne p (al.comp (algebraMap ℤ_[p] B)) z hz (by simpa using hp) _ hne (by simpa using hm)

end PadicUnitPowerDigits
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FactorExponentBound

def FactorExponent {V Emb : Type} [Fintype V] [Fintype Emb] {r ρ m : ℕ} (pl : Emb → V) (β : Emb → Fin (2 * m) → ℤ)
    (Ic : Fin r → V → Finset (Fin (2 * m))) (pc : Fin ρ → V) (i : Fin r) (e : Emb → ℤ) (J : Finset (Fin ρ)) (v : V) : ℤ :=
  ∑ τ ∈ Finset.univ.filter (pl · = v), (∑ x ∈ Ic i v, β τ x - e τ) - ((J.filter (pc · = v)).card : ℤ)

theorem card_I0 {V : Type} {ρ : ℕ} (pc : Fin ρ → V) (o : V → Bool) (v : V) :
    (((Finset.univ.filter fun l => o (pc l)).filter (pc · = v)).card : ℤ) =
      if o v then ((Finset.univ.filter (pc · = v)).card : ℤ) else 0 := by
  split_ifs with h
  · congr 2; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨h' ▸ h, h'⟩
  · have : ((Finset.univ.filter fun l => o (pc l)).filter (pc · = v)) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2; exact h (h2 ▸ h1)
    rw [this]; simp

theorem card_filter_le_card_univ_filter {V : Type} {ρ : ℕ} (pc : Fin ρ → V) (J : Finset (Fin ρ)) (v : V) :
    ((J.filter (pc · = v)).card : ℤ) ≤ ((Finset.univ.filter (pc · = v)).card : ℤ) := by
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J))

theorem ex_ne {V Emb : Type} [Fintype V] [Fintype Emb] {r ρ m : ℕ} (pl : Emb → V) (β : Emb → Fin (2 * m) → ℤ)
    (Ic : Fin r → V → Finset (Fin (2 * m))) (pc : Fin ρ → V) (o : V → Bool) (c₀ : Fin r) (k : ℕ) (dv : V → ℕ)
    (hI0 : ∀ v, Ic c₀ v = Finset.univ.image (cellBlockPosition m (o v) false)) (hcard : ∀ i v, (Ic i v).card = m)
    (hinj : Function.Injective Ic)
    (hgap : ∀ τ a b, β τ (cellBlockPosition m (o (pl τ)) false a) + k + m ^ 2 < β τ (cellBlockPosition m (o (pl τ)) true b))
    (exists_place_above₆ : ∀ v, (Finset.univ.filter (pc · = v)).card = m ^ 2 * dv v)
    (hemb : ∀ v, (Finset.univ.filter (pl · = v)).card = dv v) (hpos : ∀ v, 0 < dv v)
    (i : Fin r) (e : Emb → ℤ) (J : Finset (Fin ρ)) (hbox : ∀ τ, e τ ≤ k)
    (hsign : i = c₀ → ∀ τ, if o (pl τ) then e τ ≤ 0 else 0 ≤ e τ)
    (hne : ¬ (i = c₀ ∧ e = 0 ∧ J = Finset.univ.filter fun l => o (pc l))) :
    ∃ v, FactorExponent pl β Ic pc i e J v ≠ FactorExponent pl β Ic pc c₀ 0 (Finset.univ.filter fun l => o (pc l)) v := by
  by_cases hi : i = c₀
  · subst hi
    by_contra hall
    push Not at hall
    have key : ∀ v, (∑ τ ∈ Finset.univ.filter (pl · = v), e τ) + ((J.filter (pc · = v)).card : ℤ) =
        if o v then ((Finset.univ.filter (pc · = v)).card : ℤ) else 0 := by
      intro v
      have h := hall v
      simp only [FactorExponent, Finset.sum_sub_distrib, Pi.zero_apply, sub_zero] at h
      rw [card_I0] at h
      linarith
    have hv : ∀ v, (∀ τ ∈ Finset.univ.filter (pl · = v), e τ = 0) ∧
        J.filter (pc · = v) = if o v then Finset.univ.filter (pc · = v) else ∅ := by
      intro v
      have hk := key v
      have hJ := card_filter_le_card_univ_filter pc J v
      by_cases ho : o v
      · rw [if_pos ho] at hk ⊢
        have hs : ∑ τ ∈ Finset.univ.filter (pl · = v), e τ ≤ 0 := Finset.sum_nonpos fun τ hτ => by
          have := hsign rfl τ; rw [(Finset.mem_filter.1 hτ).2, if_pos ho] at this; exact this
        have hs0 : ∑ τ ∈ Finset.univ.filter (pl · = v), e τ = 0 := by linarith
        refine ⟨(Finset.sum_eq_zero_iff_of_nonpos fun τ hτ => ?_).1 hs0, ?_⟩
        · have := hsign rfl τ; rw [(Finset.mem_filter.1 hτ).2, if_pos ho] at this; exact this
        · refine Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.subset_univ J)) ?_
          have : ((Finset.univ.filter (pc · = v)).card : ℤ) ≤ ((J.filter (pc · = v)).card : ℤ) := by linarith
          exact_mod_cast this
      · rw [if_neg ho] at hk ⊢
        have hs : 0 ≤ ∑ τ ∈ Finset.univ.filter (pl · = v), e τ := Finset.sum_nonneg fun τ hτ => by
          have := hsign rfl τ; rw [(Finset.mem_filter.1 hτ).2, if_neg ho] at this; exact this
        have hc0 : (0 : ℤ) ≤ ((J.filter (pc · = v)).card : ℤ) := by positivity
        have hs0 : ∑ τ ∈ Finset.univ.filter (pl · = v), e τ = 0 := by linarith
        refine ⟨(Finset.sum_eq_zero_iff_of_nonneg fun τ hτ => ?_).1 hs0, ?_⟩
        · have := hsign rfl τ; rw [(Finset.mem_filter.1 hτ).2, if_neg ho] at this; exact this
        · have : ((J.filter (pc · = v)).card : ℤ) = 0 := by linarith
          exact Finset.card_eq_zero.1 (by exact_mod_cast this)
    apply hne
    refine ⟨rfl, funext fun τ => (hv (pl τ)).1 τ (by simp), ?_⟩
    ext l
    have h2 := congrArg (l ∈ ·) (hv (pc l)).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h2 ⊢
    by_cases ho : o (pc l)
    · rw [if_pos ho] at h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2; simp [ho, h2]
    · rw [if_neg ho] at h2; simp only [Finset.notMem_empty] at h2; simp [ho, h2]
  · obtain ⟨v, hv⟩ : ∃ v, Ic i v ≠ Ic c₀ v := by
      by_contra h; push Not at h; exact hi (hinj (funext h))
    refine ⟨v, ne_of_gt ?_⟩
    have hτ : ∀ τ ∈ Finset.univ.filter (pl · = v), ((m : ℤ) ^ 2 + 1) ≤
        (∑ x ∈ Ic i v, β τ x - e τ) - (∑ x ∈ Ic c₀ v, β τ x - (0 : Emb → ℤ) τ) := by
      intro τ hτ'
      have hpl : pl τ = v := (Finset.mem_filter.1 hτ').2
      have hg := PositionGapSum.gap_sum m (o v) (β τ) ((k : ℤ) + (m : ℤ) ^ 2) (by positivity)
        (fun a b => by have := hgap τ a b; rw [hpl] at this; linarith) (Ic i v) (hcard i v) (by rw [← hI0]; exact hv)
      rw [← hI0] at hg
      have := hbox τ
      simp only [Pi.zero_apply, sub_zero]
      linarith
    have hsum := Finset.card_nsmul_le_sum _ _ _ hτ
    rw [nsmul_eq_mul, hemb, Finset.sum_sub_distrib] at hsum
    have hJ := card_filter_le_card_univ_filter pc J v
    have hI := card_I0 pc o v
    rw [exists_place_above₆] at hJ hI
    have hp := hpos v
    have hI' : (0 : ℤ) ≤ (((Finset.univ.filter fun l => o (pc l)).filter (pc · = v)).card : ℤ) := by positivity
    simp only [FactorExponent]
    push_cast at hJ hsum
    have hdv : (1 : ℤ) ≤ (dv v : ℤ) := by exact_mod_cast hp
    nlinarith
theorem ex_bound {V Emb : Type} [Fintype V] [Fintype Emb] {r ρ m : ℕ} (pl : Emb → V) (β : Emb → Fin (2 * m) → ℤ)
    (Ic : Fin r → V → Finset (Fin (2 * m))) (pc : Fin ρ → V) (k : ℕ) (i : Fin r) (e : Emb → ℤ) (J : Finset (Fin ρ))
    (hbox : ∀ τ, |e τ| ≤ k) (v : V) :
    |FactorExponent pl β Ic pc i e J v| ≤ ∑ τ, (∑ x, |β τ x| + k) + ρ := by
  unfold FactorExponent
  have hJ : ((J.filter (pc · = v)).card : ℤ) ≤ ρ := by
    have := Finset.card_le_card (Finset.subset_univ (J.filter (pc · = v)))
    rw [Finset.card_univ, Fintype.card_fin] at this; exact_mod_cast this
  have h1 : |∑ τ ∈ Finset.univ.filter (pl · = v), (∑ x ∈ Ic i v, β τ x - e τ)| ≤ ∑ τ, (∑ x, |β τ x| + k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun τ _ => ?_))
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (hbox τ))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  have h0 : (0 : ℤ) ≤ ((J.filter (pc · = v)).card : ℤ) := by positivity
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]
end FactorExponentBound
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ExponentProduct

def constantsPiHom (R : ℕ → Type) [∀ n, CommRing (R n)] (σ : Type) : (∀ n, R n) →+* ∀ n, MvPolynomial σ (R n) :=
  RingHom.pi fun n => MvPolynomial.C.comp (Pi.evalRingHom R n)

def sA {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) :
    A →+* ∀ n, R n := RingHom.pi fun n => 𝒳.s n

theorem cR_eq_constantsPiHom {R : ℕ → Type} [∀ n, CommRing (R n)] (σ : Type) (x : ∀ n, R n) : cR σ x = constantsPiHom R σ x := rfl

theorem cA_eq_constantsPiHom_sA {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)
    (σ : Type) (a : A) : 𝒳.cA σ a = constantsPiHom R σ (sA 𝒳 a) := rfl

theorem phiC_eq_constantsPiHom_prod {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {p : ℕ}
    [Fact p.Prime] [Algebra ℤ_[p] A] (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) (c : ∀ n, R n) {ρ : ℕ} (ζ : Fin ρ → ℤ_[p]ˣ) (e : A)
    (𝒮 : Finset (Finset (Fin ρ))) :
    centralAnnihilatorProduct 𝒳 σ c ζ e 𝒮 = constantsPiHom R σ (∏ J ∈ 𝒮, (c - sA 𝒳 (e * algebraMap ℤ_[p] A ((∏ i ∈ J, ζ i)⁻¹ : ℤ_[p]ˣ)))) := by
  simp only [centralAnnihilatorProduct, map_prod, map_sub, cR_eq_constantsPiHom, cA_eq_constantsPiHom_sA]

theorem prod_ex {G V Emb : Type} [CommGroup G] [Fintype V] [Fintype Emb] {r ρ m : ℕ} (pl : Emb → V) (β : Emb → Fin (2 * m) → ℤ)
    (Ic : Fin r → V → Finset (Fin (2 * m))) (pc : Fin ρ → V) (ζ : V → G) (i : Fin r) (e : Emb → ℤ) (J : Finset (Fin ρ)) :
    (∏ τ, ζ (pl τ) ^ (∑ x ∈ Ic i (pl τ), β τ x - e τ)) * (∏ l ∈ J, ζ (pc l))⁻¹ =
      ∏ v, ζ v ^ (FactorExponentBound.FactorExponent pl β Ic pc i e J v) := by
  have hR : (∏ v, ζ v ^ (FactorExponentBound.FactorExponent pl β Ic pc i e J v)) =
      (∏ v, ζ v ^ (∑ τ ∈ Finset.univ.filter (pl · = v), (∑ x ∈ Ic i v, β τ x - e τ))) *
        (∏ v, ζ v ^ (J.filter (pc · = v)).card)⁻¹ := by
    simp only [FactorExponentBound.FactorExponent, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, zpow_natCast]
  rw [hR]
  congr 1
  · have h1 : ∀ v, ζ v ^ (∑ τ ∈ Finset.univ.filter (pl · = v), (∑ x ∈ Ic i v, β τ x - e τ)) =
        ∏ τ ∈ Finset.univ.filter (pl · = v), ζ (pl τ) ^ (∑ x ∈ Ic i (pl τ), β τ x - e τ) := by
      intro v
      rw [PadicUnitPowerDigits.zpow_finset_sum₂]
      refine Finset.prod_congr rfl fun τ hτ => ?_
      rw [(Finset.mem_filter.1 hτ).2]
    simp only [h1]
    exact (Finset.prod_fiberwise Finset.univ pl (fun τ => ζ (pl τ) ^ (∑ x ∈ Ic i (pl τ), β τ x - e τ))).symm
  · congr 1
    have h2 : ∀ v, ζ v ^ (J.filter (pc · = v)).card = ∏ l ∈ J.filter (pc · = v), ζ (pc l) := by
      intro v
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [(Finset.mem_filter.1 hl).2]
    simp only [h2]
    exact (Finset.prod_fiberwise J pc (fun l => ζ (pc l))).symm

end ExponentProduct
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FactorGeneric

theorem fac_gen (p : ℕ) [Fact p.Prime] {V Emb : Type} [Fintype V] [Fintype Emb] {r ρ m : ℕ} (pl : Emb → V)
    (β : Emb → Fin (2 * m) → ℤ) (Ic : Fin r → V → Finset (Fin (2 * m))) (pc : Fin ρ → V) (o : V → Bool) (c₀ : Fin r) (k : ℕ)
    (dv : V → ℕ) (hI0 : ∀ v, Ic c₀ v = Finset.univ.image (cellBlockPosition m (o v) false)) (hcard : ∀ i v, (Ic i v).card = m)
    (hinj : Function.Injective Ic)
    (hgap : ∀ τ a b, β τ (cellBlockPosition m (o (pl τ)) false a) + k + m ^ 2 < β τ (cellBlockPosition m (o (pl τ)) true b))
    (exists_place_above₆ : ∀ v, (Finset.univ.filter (pc · = v)).card = m ^ 2 * dv v)
    (hemb : ∀ v, (Finset.univ.filter (pl · = v)).card = dv v) (hpos : ∀ v, 0 < dv v) (G : ℕ)
    (hG : (G : ℤ) = 4 * (∑ τ, (∑ x, |β τ x| + k) + ρ) + 1)
    {S O B : Type} [CommRing S] [CommRing O] [Algebra ℤ_[p] O] [CommRing B] [Algebra ℤ_[p] B] (al : B →+* S)
    (f : PowerSeries O →ₐ[ℤ_[p]] B) (z : Ideal S) (hz : z.IsPrime) (hp : al (algebraMap ℤ_[p] B p) ∉ z) (cc : S)
    (hX : al (f PowerSeries.X) ∈ z) (ε' : Fin r → (Emb → ℤ) → PowerSeries O)
    (hY : ∀ i e, e ∈ weightBox Emb k → ∃ Y : ℤ_[p], (∃ q, ε' i e = algebraMap ℤ_[p] (PowerSeries O) Y + PowerSeries.X * q) ∧
      (Y = 0 ∨ ((i = c₀ → ∀ τ, if o (pl τ) then e τ ≤ 0 else 0 ≤ e τ) ∧
        Y = ((∏ τ, PadicUnitPowerDigits.zeta p V G (pl τ) ^ (∑ x ∈ Ic i (pl τ), β τ x - e τ) : ℤ_[p]ˣ) : ℤ_[p]))))
    (hY0 : ∃ q, ε' c₀ 0 = algebraMap ℤ_[p] (PowerSeries O)
      ((∏ τ, PadicUnitPowerDigits.zeta p V G (pl τ) ^ (∑ x ∈ Ic c₀ (pl τ), β τ x - (0 : Emb → ℤ) τ) : ℤ_[p]ˣ) : ℤ_[p]) + PowerSeries.X * q)
    (hK : cc - al (f (ε' c₀ 0 * algebraMap ℤ_[p] (PowerSeries O)
      ((∏ l ∈ Finset.univ.filter (fun l => o (pc l)), PadicUnitPowerDigits.zeta p V G (pc l))⁻¹ : ℤ_[p]ˣ))) ∈ z)
    (i : Fin r) (e : Emb → ℤ) (J : Finset (Fin ρ)) (hbox : e ∈ weightBox Emb k)
    (hne : ¬ (i = c₀ ∧ e = 0 ∧ J = Finset.univ.filter fun l => o (pc l))) :
    cc - al (f (ε' i e) * algebraMap ℤ_[p] B ((∏ l ∈ J, PadicUnitPowerDigits.zeta p V G (pc l))⁻¹ : ℤ_[p]ˣ)) ∉ z := by
  set ζ := PadicUnitPowerDigits.zeta p V G with hζ
  set I₀ := Finset.univ.filter fun l => o (pc l) with hI₀
  have hb : ∀ τ, |e τ| ≤ k := by
    intro τ
    have := (Fintype.mem_piFinset.1 hbox) τ
    rw [Finset.mem_Icc] at this
    exact abs_le.2 this
  obtain ⟨Y, ⟨q, hq⟩, hY'⟩ := hY i e hbox
  refine PadicUnitPowerDigits.fac_not_mem p al f z hz hp cc (ε' c₀ 0) (ε' i e) PowerSeries.X _ _ _ Y hX hY0 ⟨q, hq⟩ hK ?_
  rw [← Units.val_mul]
  rcases hY' with rfl | ⟨hsg, rfl⟩
  · rw [zero_mul, zero_sub, neg_ne_zero]; exact Units.ne_zero _
  · rw [← Units.val_mul, ExponentProduct.prod_ex pl β Ic pc ζ, ExponentProduct.prod_ex pl β Ic pc ζ, hζ, PadicUnitPowerDigits.prod_zeta,
      PadicUnitPowerDigits.prod_zeta]
    apply PadicUnitDigits.zpow_sub_ne
    have hGp : (0 : ℤ) < G := by
      rw [hG]; have : (0 : ℤ) ≤ ∑ τ, (∑ x, |β τ x| + k) + ρ := by positivity
      linarith
    refine PadicUnitPowerDigits.digits_ne V G hGp _ _ (FactorExponentBound.ex_ne pl β Ic pc o c₀ k dv hI0 hcard hinj hgap exists_place_above₆ hemb hpos i e J
      (fun τ => (abs_le.1 (hb τ)).2) hsg hne) fun v => ?_
    have h1 := FactorExponentBound.ex_bound pl β Ic pc k i e J hb v
    have h2 := FactorExponentBound.ex_bound pl β Ic pc k c₀ 0 I₀ (fun τ => by simp) v
    rw [hG]
    have := abs_sub (FactorExponentBound.FactorExponent pl β Ic pc i e J v) (FactorExponentBound.FactorExponent pl β Ic pc c₀ 0 I₀ v)
    linarith

end FactorGeneric
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing Filter MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FactorConclusion

theorem concreteClassicalityOfInputs_of_centralKilling (hKill : CentralKillingStatements.T.MainCellAnnihilation) : T.ConcreteClassicalityOfInputs := by
  intro hCEA hConcreteClassicalityData hFin hMono hTw
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m ρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm C β η 𝔞 𝔟 k h hS hP1 hP2 hhk hgap
  obtain ⟨r, d, I, pc, hdm, hIinj, hIcard, hI0, hsign, exists_place_above₆, hI₀, hchi, hlim⟩ :=
    hConcreteClassicalityData p O E ϖ L hO m ρ Γ Γ' σt σ π s ιP Pt PG ex a₀ o mm C β η 𝔞 𝔟 hS hP1 hP2
  set Bd : ℤ := ∑ τ, (∑ x, |β τ x| + k) + ρ with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  set G : ℕ := (4 * Bd + 1).toNat with hGdef
  have hG : (G : ℤ) = 4 * Bd + 1 := Int.toNat_of_nonneg (by linarith)
  set ζ := PadicUnitPowerDigits.zeta p L.V G with hζ
  refine ⟨fun a => d.χ (d.Pw.t a), ζ, fun a => (hchi a).2, fun v => PadicUnitPowerDigits.zeta_dvd p L.V G v, ?_, ?_⟩
  · have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin ρ))) (t := Finset.univ) (f := pc)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => exists_place_above₆ v
  intro B _ _ _ f U R _ 𝒳 u Mt M hGB hI hM1 hM2
  obtain ⟨w, e, he, hpw⟩ := EmbeddingCount.p_assoc p O E ϖ hO
  have hpf : (p : B) = f (PowerSeries.C w) * f (PowerSeries.C ϖ) ^ e := by
    have h1 := congrArg (fun x : O => f (PowerSeries.C x)) hpw
    simp only [map_natCast, map_mul, map_pow] at h1
    exact h1
  have hpB : (p : B) ∈ 𝒳.I := by
    rw [hpf, hI]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hGB.mem e he)
  refine ⟨fun Y Y' _ _ 𝒜' ℬ' 𝒜 ℬ D hInf hFA => hFin p _ _ _ _ _ _ _ _ _ _ _ _ _ _ π s Pt PG _ _ _ _ 𝔞 𝔟 a₀ r ρ d U R 𝒳
    𝒜' ℬ' 𝒜 ℬ D hpB hInf hFA, ?_⟩
  intro γ c z hz hSc
  by_cases hmem : ∀ n, PG.ι (γ n) ∈ PG.K
  swap
  · exact ⟨0, fun Y Y' _ _ 𝒜' ℬ' 𝒜 ℬ D _ _ hCen => absurd hCen.mem hmem, fun Y _ 𝒜 ℬ θ' z' q hCen => absurd hCen.mem hmem⟩
  set uu : L.dbl.Emb → Oˣ := fun x => if x.2 then 1 else Units.map (algebraMap ℤ_[p] O : ℤ_[p] →* O) (ζ (L.pl x.1)) with huu
  have huuE : ∀ x, algebraMap O E (uu x) = L.dbl.τ x (z (L.dbl.pl x) : L.dbl.K (L.dbl.pl x)) := by
    rintro ⟨τ, b⟩
    cases b
    · show algebraMap O E (algebraMap ℤ_[p] O (ζ (L.pl τ) : ℤ_[p])) = L.τ τ (z (L.pl τ, false)).val
      rw [(hz (L.pl τ)).1, AlgHom.commutes, hO.cmp]
    · show algebraMap O E ((1 : Oˣ) : O) = L.τ τ (z (L.pl τ, true)).val
      rw [(hz _).2]; simp
  obtain ⟨g, ε, hg, hWt, hItp, -, hζlim⟩ := hlim U γ z uu hmem hSc huuE
  set ζ' : Fin ρ → ℤ_[p]ˣ := fun l => ζ (pc l) with hζ'
  have hζL : ∀ i, MatrixUltralimit₂ U (fun n => d.Ad i (PG.ι (γ n))) (Matrix.diagonal fun l => ((ζ' l : ℤ_[p]ˣ) : ℤ_[p])) :=
    hζlim ζ (fun v => by rw [(hz v).1, (hz v).2, Units.val_one, mul_one])
  set ε' : Fin r → (L.Emb → ℤ) → PowerSeries O := fun i e => if e ∈ Set.range (d.wt i) then ε i e else 0 with hε'
  have hWt' : ∀ i, ActsByWeightInLimit 𝔞 U (fun n => d.φ i (g i n)) (d.wt i) (ε' i) := by
    intro i R'
    filter_upwards [hWt i R'] with n hn j l hjl
    have h1 : ε' i (d.wt i j) = ε i (d.wt i j) := if_pos (Set.mem_range_self j)
    rw [h1]; exact hn j l hjl
  set b : ∀ n, R n := ExponentProduct.sA 𝒳 (f (PowerSeries.C ϖ)) *
    (∏ x ∈ (Finset.univ ×ˢ weightBox L.Emb k).erase (d.c₀, 0), ∏ J ∈ (Finset.univ : Finset (Finset (Fin ρ))),
      (c - ExponentProduct.sA 𝒳 (f (ε' x.1 x.2) * algebraMap ℤ_[p] B ((∏ l ∈ J, ζ' l)⁻¹ : ℤ_[p]ˣ)))) *
    ∏ J ∈ Finset.univ.erase d.I₀, (c - ExponentProduct.sA 𝒳 (f (ε' d.c₀ 0) * algebraMap ℤ_[p] B ((∏ l ∈ J, ζ' l)⁻¹ : ℤ_[p]ˣ))) with hbdef
  have hb : ∀ σ' : Type, cR σ' b = 𝒳.cA σ' (f (PowerSeries.C ϖ)) *
      (∏ x ∈ (Finset.univ ×ˢ weightBox L.Emb k).erase (d.c₀, 0), centralAnnihilatorProduct 𝒳 σ' c ζ' (f (ε' x.1 x.2)) Finset.univ) *
      centralAnnihilatorProduct 𝒳 σ' c ζ' (f (ε' d.c₀ 0)) (Finset.univ.erase d.I₀) := by
    intro σ'
    simp only [hbdef, ExponentProduct.cR_eq_constantsPiHom, ExponentProduct.cA_eq_constantsPiHom_sA, ExponentProduct.phiC_eq_constantsPiHom_prod, map_mul, map_prod]
  refine ⟨b, ?_, ?_⟩
  · intro Y Y' _ _ 𝒜' ℬ' 𝒜 ℬ D hInf hFA hCen
    obtain ⟨-, -, hmain⟩ := hCEA p _ B Γ Γ' _ _ _ σt σ _ _ L.Emb Y Y' π s Pt PG _ _ _ C 𝔞 𝔟 a₀ r ρ d f U R 𝒳 𝒜' ℬ' 𝒜 ℬ D k h
      u Mt M hGB hI hpB hInf hFA hhk hM1 hM2
    have hR := (hmain γ c g ε' hCen hg hWt').2 ζ' hζL
    have hrw : (fun a => f (characterToAlgebra (PowerSeries O) d.χ (d.Pw.t a) * d.χa (d.Pw.t a))) =
        fun a => algebraMap ℤ_[p] B ((d.χ (d.Pw.t a) : ℤ_[p]ˣ) : ℤ_[p]) := funext fun a => by
      rw [(hchi a).1, mul_one]; simp [characterToAlgebra]
    have hcard : d.I₀.card = m ^ 2 * ∑ v ∈ Finset.univ.filter (fun v => o v), L.d v := by
      rw [hI₀, Finset.card_eq_sum_card_fiberwise (f := pc) (t := Finset.univ.filter (fun v => o v))
        (fun l hl => by simpa using hl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← exists_place_above₆ v]
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h' => h'.2
      · intro h'; exact ⟨by rw [h']; exact (Finset.mem_filter.1 hv).2, h'⟩
    dsimp only at hR ⊢
    rw [hrw, hdm, hcard] at hR
    rw [hb]
    exact hR
  · intro Y _ 𝒜 ℬ θ' z' q hCen hzp hX hp hnz
    have := hzp
    have hK := hKill p _ B Γ Γ' _ _ _ σt σ _ _ L.Emb π s Pt PG _ _ _ C 𝔞 𝔟 a₀ r ρ d f U R 𝒳 M γ c (g d.c₀) (ε' d.c₀) ζ'
      hMono hTw hGB hI hpB hM2 (hg d.c₀) (hWt' d.c₀) hζL Y 𝒜 ℬ θ' z' q hCen hzp hnz
    rw [hI₀] at hK
    set al : B →+* (∀ n, MvPolynomial σ (R n)) := (ExponentProduct.constantsPiHom R σ).comp (ExponentProduct.sA 𝒳) with hal
    have hpz : al (algebraMap ℤ_[p] B p) ∉ z' := by rw [map_natCast, map_natCast]; exact hp
    have h0r : (0 : L.Emb → ℤ) ∈ Set.range (d.wt d.c₀) := by
      have h5 : d.ι 0 ∈ {l | d.wt d.c₀ l = 0} := d.rng ▸ Set.mem_range_self 0
      exact ⟨d.ι 0, h5⟩
    have hYc : ∀ i e, ∃ q, ε i e = algebraMap ℤ_[p] (PowerSeries O)
        ((∏ τ, ζ (L.pl τ) ^ (∑ x ∈ I i (L.pl τ), β τ x - e τ) : ℤ_[p]ˣ) : ℤ_[p]) + PowerSeries.X * q := by
      intro i e
      obtain ⟨q, hq⟩ := EmbeddingCount.split_X O (ε i e)
      refine ⟨q, ?_⟩
      have h1 := hItp i e (EmbeddingCount.evC O) 0 (EmbeddingCount.evC_X p O)
      rw [mul_zero, pow_zero, mul_one] at h1
      rw [hq, h1, PowerSeries.algebraMap_apply]
      congr 2
      have h3 : ∀ y : ℤ_[p]ˣ, algebraMap ℤ_[p] O (y : ℤ_[p]) = ((Units.map (algebraMap ℤ_[p] O : ℤ_[p] →* O) y : Oˣ) : O) :=
        fun y => rfl
      rw [h3]
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun τ _ => ?_
      simp [huu, map_zpow]
    have hYall : ∀ i e, e ∈ weightBox L.Emb k → ∃ Y : ℤ_[p], (∃ q, ε' i e = algebraMap ℤ_[p] (PowerSeries O) Y + PowerSeries.X * q) ∧
        (Y = 0 ∨ ((i = d.c₀ → ∀ τ, if o (L.pl τ) then e τ ≤ 0 else 0 ≤ e τ) ∧
          Y = ((∏ τ, ζ (L.pl τ) ^ (∑ x ∈ I i (L.pl τ), β τ x - e τ) : ℤ_[p]ˣ) : ℤ_[p]))) := by
      intro i e _
      by_cases hr : e ∈ Set.range (d.wt i)
      · obtain ⟨q, hq⟩ := hYc i e
        refine ⟨_, ⟨q, by simp only [hε', if_pos hr]; exact hq⟩, Or.inr ⟨fun hi => ?_, rfl⟩⟩
        subst hi
        obtain ⟨j, rfl⟩ := hr
        exact fun τ => hsign j τ
      · refine ⟨0, ⟨0, ?_⟩, Or.inl rfl⟩
        show (if e ∈ Set.range (d.wt i) then ε i e else 0) = _
        rw [if_neg hr]; simp
    have hY0 : ∃ q, ε' d.c₀ 0 = algebraMap ℤ_[p] (PowerSeries O)
        ((∏ τ, ζ (L.pl τ) ^ (∑ x ∈ I d.c₀ (L.pl τ), β τ x - (0 : L.Emb → ℤ) τ) : ℤ_[p]ˣ) : ℤ_[p]) + PowerSeries.X * q := by
      obtain ⟨q, hq⟩ := hYc d.c₀ 0
      exact ⟨q, by simp only [hε', if_pos h0r]; exact hq⟩
    have hfac := fun i e J hbox hne => FactorGeneric.fac_gen p L.pl β I pc o d.c₀ k L.d hI0 hIcard hIinj hgap exists_place_above₆
      (EmbeddingCount.card_emb L) (EmbeddingCount.d_pos L) G hG al f z' hzp hpz (cR σ c) hX ε' hYall hY0 hK i e J hbox hne
    rw [hb σ]
    intro hm
    rcases hzp.mem_or_mem hm with hm1 | hm3
    · rcases hzp.mem_or_mem hm1 with hm0 | hm2
      · apply hp
        have h6 : (p : ∀ n, MvPolynomial σ (R n)) = al (f (PowerSeries.C w)) * (𝒳.cA σ (f (PowerSeries.C ϖ))) ^ e := by
          rw [← map_natCast al, hpf, map_mul, map_pow]; rfl
        rw [h6]
        exact z'.mul_mem_left _ (Ideal.pow_mem_of_mem _ hm0 e he)
      · obtain ⟨x, hx, hxm⟩ := Ideal.IsPrime.prod_mem_iff.1 hm2
        rw [ExponentProduct.phiC_eq_constantsPiHom_prod, map_prod] at hxm
        obtain ⟨J, -, hJ⟩ := Ideal.IsPrime.prod_mem_iff.1 hxm
        rw [map_sub] at hJ
        obtain ⟨-, hx2⟩ := Finset.mem_product.1 (Finset.mem_of_mem_erase hx)
        exact hfac x.1 x.2 J hx2 (fun ⟨h1, h2, _⟩ => Finset.ne_of_mem_erase hx (Prod.ext h1 h2)) hJ
    · rw [ExponentProduct.phiC_eq_constantsPiHom_prod, map_prod] at hm3
      obtain ⟨J, hJ, hJm⟩ := Ideal.IsPrime.prod_mem_iff.1 hm3
      rw [map_sub] at hJm
      have hz0 : (0 : L.Emb → ℤ) ∈ weightBox L.Emb k :=
        Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 ⟨by simp, by simp⟩
      exact hfac d.c₀ 0 J hz0 (fun ⟨_, _, h3⟩ => Finset.ne_of_mem_erase hJ (h3.trans hI₀.symm)) hJm

end FactorConclusion
end Classicality
end
end
section

namespace Classicality

theorem concreteClassicalityOfInputs_holds (hK : CentralKillingStatements.T.MainCellAnnihilation) : T.ConcreteClassicalityOfInputs := FactorConclusion.concreteClassicalityOfInputs_of_centralKilling hK

end Classicality

end
section

noncomputable section
namespace Classicality
namespace AlgebraMembership
variable {l : ℕ} [hl : Fact l.Prime] {K K' : Type} [Field K] [Field K'] [Algebra ℚ_[l] K] [Algebra ℚ_[l] K']

theorem smul_mem {n : ℕ} (A : ValuationSubring K) (bs : Module.Basis (Fin n) ℚ_[l] K)
    (h : ∀ x, x ∈ A ↔ ∀ i, ‖bs.repr x i‖ ≤ 1) (q : ℚ_[l]) (hq : ‖q‖ ≤ 1) (x : K) (hx : x ∈ A) : q • x ∈ A := by
  rw [h] at hx ⊢
  intro i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ hq (norm_nonneg _) (hx i)

theorem alg_mem {n : ℕ} (A : ValuationSubring K) (bs : Module.Basis (Fin n) ℚ_[l] K)
    (h : ∀ x, x ∈ A ↔ ∀ i, ‖bs.repr x i‖ ≤ 1) (q : ℚ_[l]) (hq : ‖q‖ ≤ 1) : algebraMap ℚ_[l] K q ∈ A := by
  rw [Algebra.algebraMap_eq_smul_one]; exact smul_mem A bs h q hq 1 A.one_mem

theorem eq_zero {n : ℕ} (A : ValuationSubring K) (bs : Module.Basis (Fin n) ℚ_[l] K)
    (h : ∀ x, x ∈ A ↔ ∀ i, ‖bs.repr x i‖ ≤ 1) (D : K) (hD : ∀ k : ℕ, ∃ y ∈ A, D = ((l : ℚ_[l]) ^ k) • y) : D = 0 := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  refine bs.repr.injective ?_
  ext i
  rw [map_zero, Finsupp.zero_apply]
  by_contra hc
  have hpos : 0 < ‖bs.repr D i‖ := norm_pos_iff.2 hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hl1)
  obtain ⟨y, hy, rfl⟩ := hD k
  have := (h y).1 hy i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p] at hpos hk
  have h2 : ((l : ℝ)⁻¹) ^ k * ‖bs.repr y i‖ ≤ (l : ℝ)⁻¹ ^ k :=
    mul_le_of_le_one_right (pow_nonneg (inv_nonneg.2 (by positivity)) _) this
  linarith

theorem map_alg {n n' : ℕ} (A : ValuationSubring K) (A' : ValuationSubring K') (bs : Module.Basis (Fin n) ℚ_[l] K)
    (bs' : Module.Basis (Fin n') ℚ_[l] K') (h : ∀ x, x ∈ A ↔ ∀ i, ‖bs.repr x i‖ ≤ 1)
    (h' : ∀ x, x ∈ A' ↔ ∀ i, ‖bs'.repr x i‖ ≤ 1) (φ : K →+* K') (hφ : ∀ x, φ x ∈ A' ↔ x ∈ A) (q : ℚ_[l]) :
    φ (algebraMap ℚ_[l] K q) = algebraMap ℚ_[l] K' q := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  rw [← sub_eq_zero]
  refine eq_zero A' bs' h' _ fun k => ?_
  have hε : (0 : ℝ) < ‖(l : ℚ_[l]) ^ k‖ := norm_pos_iff.2 (pow_ne_zero _ hl0)
  obtain ⟨r, hr⟩ := Padic.rat_dense l q hε
  obtain ⟨t, htn, hq⟩ : ∃ t : ℚ_[l], ‖t‖ ≤ 1 ∧ q = r + (l : ℚ_[l]) ^ k * t := by
    refine ⟨((l : ℚ_[l]) ^ k)⁻¹ * (q - r), ?_, ?_⟩
    · rw [norm_mul, norm_inv, inv_mul_le_iff₀ hε, mul_one]; exact hr.le
    · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl0), one_mul]; ring
  subst hq
  refine ⟨φ (algebraMap ℚ_[l] K t) - algebraMap ℚ_[l] K' t,
    A'.sub_mem ((hφ _).2 (alg_mem A bs h t htn)) (alg_mem A' bs' h' t htn), ?_⟩
  simp only [map_add, map_mul, map_pow, map_natCast, map_ratCast, Algebra.smul_def]
  ring
end AlgebraMembership
end Classicality
end
end
section

open Polynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace EmbeddingMatching
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]

theorem equiv_of_map {α β γ : Type} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : ∃ μ : α ≃ β, ∀ a, g (μ a) = f a := by
  have hc : ∀ z, Fintype.card {a // f a = z} = Fintype.card {b // g b = z} := by
    intro z
    have := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card, Finset.card, Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using this
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun z => Fintype.equivOfCardEq (hc z)).trans
    (Equiv.sigmaFiberEquiv g)), fun a => ((Fintype.equivOfCardEq (hc (f a))) ⟨a, rfl⟩).2⟩

theorem prod_eval (LA : LocalDataAtPrime l O E) (v : LA.V) (x : ∀ u, LA.K u) (t : ℚ_[l]) :
    algebraMap ℚ_[l] E (Algebra.norm ℚ_[l] (x v + algebraMap ℚ_[l] _ t)) =
      (∏ e : {e // LA.pl e = v}, (X + C (LA.τ e.1 (x (LA.pl e.1))))).eval (algebraMap ℚ_[l] E t) := by
  have := LA.nrm v (x + fun u => algebraMap ℚ_[l] (LA.K u) t)
  simp only [Pi.add_apply] at this
  rw [this, Polynomial.eval_prod, Finset.prod_subtype (Finset.univ.filter (LA.pl · = v)) (p := fun e => LA.pl e = v) (by simp)]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp [add_comm]

theorem prod_roots {ι : Type} [Fintype ι] (f : ι → E) :
    (∏ e, (X + C (f e))).roots = Multiset.map (fun e => -f e) Finset.univ.val := by
  have : (∏ e, (X + C (f e))) = ((Multiset.map (fun e => -f e) Finset.univ.val).map fun z => X - C z).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun e _ => ?_
    simp [sub_eq_add_neg]
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem step (LA : LocalDataAtPrime l O E) (e1 e2 : LA.Emb) (c : LA.K (LA.pl e2) ≃ₐ[ℚ_[l]] LA.K (LA.pl e1))
    (pb : PowerBasis ℚ_[l] (LA.K (LA.pl e1))) (h : LA.τ e2 (c.symm pb.gen) = LA.τ e1 pb.gen) (y : ∀ u, LA.K u)
    (hy : y (LA.pl e1) = c (y (LA.pl e2))) : LA.τ e2 (y (LA.pl e2)) = LA.τ e1 (y (LA.pl e1)) := by
  have : (LA.τ e2).comp c.symm.toAlgHom = LA.τ e1 := pb.algHom_ext (by simpa using h)
  rw [hy, ← this]
  simp

theorem emb_match (LA : LocalDataAtPrime l O E) (v v' : LA.V) (hv : v ≠ v') (c : LA.K v' ≃ₐ[ℚ_[l]] LA.K v) :
    ∃ μ : {e // LA.pl e = v} ≃ {e // LA.pl e = v'}, ∀ e (y : ∀ u, LA.K u), y v = c (y v') →
      LA.τ (μ e).1 (y (LA.pl (μ e).1)) = LA.τ e.1 (y (LA.pl e.1)) := by
  have : FiniteDimensional ℚ_[l] (LA.K v) := Module.Finite.of_basis (LA.bs v)
  obtain ⟨pb⟩ : Nonempty (PowerBasis ℚ_[l] (LA.K v)) := ⟨Field.powerBasisOfFiniteOfSeparable ℚ_[l] (LA.K v)⟩
  obtain ⟨x, hx, hx'⟩ : ∃ x : ∀ u, LA.K u, x v = pb.gen ∧ x v' = c.symm pb.gen :=
    ⟨Function.update (Function.update 0 v' (c.symm pb.gen)) v pb.gen, Function.update_self _ _ _, by
      rw [Function.update_of_ne hv.symm, Function.update_self]⟩
  have hpoly : (∏ e : {e // LA.pl e = v}, (X + C (LA.τ e.1 (x (LA.pl e.1))))) =
      ∏ e : {e // LA.pl e = v'}, (X + C (LA.τ e.1 (x (LA.pl e.1)))) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap ℚ_[l] E).injective)
    rintro _ ⟨t, rfl⟩
    show Polynomial.eval _ _ = Polynomial.eval _ _
    rw [← prod_eval, ← prod_eval, hx, hx']
    have : c.symm (pb.gen + algebraMap ℚ_[l] _ t) = c.symm pb.gen + algebraMap ℚ_[l] _ t := by simp
    rw [← this, Algebra.norm_eq_of_algEquiv]
  have hm := congrArg (fun p => Multiset.map Neg.neg (Polynomial.roots p)) hpoly
  simp only [prod_roots, Multiset.map_map, Function.comp_def, neg_neg] at hm
  obtain ⟨μ, hμ⟩ := equiv_of_map _ _ hm
  refine ⟨μ, fun e y hy => ?_⟩
  have h1 := hμ e
  generalize μ e = e2 at h1 ⊢
  obtain ⟨e1, he1⟩ := e
  obtain ⟨e2, he2⟩ := e2
  simp only at h1 ⊢
  subst he1
  subst he2
  rw [hx, hx'] at h1
  exact step LA e1 e2 c pb h1 y hy
end EmbeddingMatching
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
namespace LocalDatumRestriction
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]

def res (LA : LocalDataAtPrime l O E) (S : Set LA.V) : LocalDataAtPrime l O E where
  V := S
  K v := LA.K v.1
  Ov v := LA.Ov v.1
  ϖ v := LA.ϖ v.1
  mem v := LA.mem v.1
  fac v := LA.fac v.1
  d v := LA.d v.1
  bs v := LA.bs v.1
  int v := LA.int v.1
  Emb := {e // LA.pl e ∈ S}
  pl e := ⟨LA.pl e.1, e.2⟩
  τ e := LA.τ e.1
  τint e := LA.τint e.1
  τϖ e := LA.τϖ e.1
  nrm v x := by
    have h := LA.nrm v.1 (fun u => if h : u ∈ S then x ⟨u, h⟩ else 0)
    simp only [dif_pos v.2] at h
    rw [h]
    refine Finset.prod_bij' (fun e he => ⟨e, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he; rw [he]; exact v.2⟩) (fun e he => e.1) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact Subtype.ext he
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact congrArg Subtype.val he
    · intro e he; rfl
    · intro e he; rfl
    · intro e he
      have hm : LA.pl e ∈ S := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he; rw [he]; exact v.2
      simp only [dif_pos hm]

theorem res_V (LA : LocalDataAtPrime l O E) (S : Set LA.V) : (res LA S).V = S := rfl
end LocalDatumRestriction
end Classicality
end
end
section

open scoped TensorProduct
open IsLocalRing

namespace Classicality
namespace TensorMaximalIdeal

theorem mul_tmul_eq {R D B : Type} [CommRing R] [CommRing D] [CommRing B] [Algebra R D] [Algebra R B]
    (d : D) (x : D ⊗[R] B) :
    (d ⊗ₜ[R] (1 : B)) * x = LinearMap.rTensor B (LinearMap.mulLeft R d) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy]

theorem tmul_not_mem {R D B : Type} [CommRing R] [CommRing D] [CommRing B] [Algebra R D] [Algebra R B]
    [IsDomain D] [Module.Flat R B] (p : Ideal (D ⊗[R] B)) (hp : p ∈ minimalPrimes (D ⊗[R] B)) (d : D)
    (hd : d ⊗ₜ[R] (1 : B) ∈ p) : d = 0 := by
  by_contra h0
  have hinj : Function.Injective (LinearMap.mulLeft R d) := fun a b e => mul_left_cancel₀ h0 e
  have hinj' := Module.Flat.rTensor_preserves_injective_linearMap (M := B) _ hinj
  have hnz : d ⊗ₜ[R] (1 : B) ∈ nonZeroDivisors (D ⊗[R] B) := by
    refine mem_nonZeroDivisors_iff.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine hinj' ?_
      rw [map_zero, ← mul_tmul_eq]
      exact hx
    · refine hinj' ?_
      rw [map_zero, ← mul_tmul_eq, mul_comm]
      exact hx
  exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hd hnz

theorem max_le_ker {S K : Type} [CommRing S] [IsLocalRing S] [Field K] (f : S →+* K) (hf : Finite f.range) :
    maximalIdeal S ≤ RingHom.ker f := by
  have hfield : IsField f.range := Finite.isField_of_domain _
  let _ : Field f.range := hfield.toField
  have hmax : (RingHom.ker f.rangeRestrict).IsMaximal := RingHom.ker_isMaximal_of_surjective _ f.rangeRestrict_surjective
  have e : RingHom.ker f.rangeRestrict = RingHom.ker f := RingHom.ker_rangeRestrict f
  rw [e] at hmax
  exact (IsLocalRing.eq_maximalIdeal hmax).ge

end TensorMaximalIdeal
end Classicality
end
