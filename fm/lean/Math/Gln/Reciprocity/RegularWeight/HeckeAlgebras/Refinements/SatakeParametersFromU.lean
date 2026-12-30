import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.AnnihilatorVanishing
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.MatrixGroupComparison
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
section

noncomputable section
namespace EichlerShimuraIwahori
namespace SatakeParameterSwap

section
variable {m : ℕ}

def cc (e : Fin m → ℕ) (k : Fin (m + 1)) : ℕ :=
  if 0 < k.val then (if h : k.val - 1 < m then e ⟨k.val - 1, h⟩ else 0) - (if h : k.val < m then e ⟨k.val, h⟩ else 0)
  else 0

def extendByZero₅ (e : Fin m → ℕ) (k : ℕ) : ℕ := if h : k < m then e ⟨k, h⟩ else 0

theorem extendByZero_antitone {e : Fin m → ℕ} (he : Antitone e) : Antitone (extendByZero₅ e) := by
  intro a b hab
  unfold extendByZero₅
  by_cases hb : b < m
  · rw [dif_pos hb, dif_pos (lt_of_le_of_lt hab hb)]
    exact he (Fin.mk_le_mk.2 hab)
  · rw [dif_neg hb]; exact Nat.zero_le _

theorem antitone_telescoping_sum (E : ℕ → ℕ) (hE : Antitone E) (i n : ℕ) (h : i ≤ n) :
    E i = ∑ k ∈ Finset.range n, (if i ≤ k then E k - E (k + 1) else 0) + E n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero fun k hk => if_neg (by simp at hk; omega), zero_add]
  | succ n hin ih =>
    rw [Finset.sum_range_succ, if_pos hin, ih]
    have : E (n + 1) ≤ E n := hE (Nat.le_succ n)
    omega

theorem sum_cc {e : Fin m → ℕ} (he : Antitone e) (i : Fin m) :
    ∑ k : Fin (m + 1), (if i.val < k.val then cc e k else 0) = e i := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.not_lt_zero, if_false, zero_add, Fin.val_succ]
  have h1 : ∀ k : Fin m, (if i.val < k.val + 1 then cc e k.succ else 0) =
      (fun k : ℕ => if i.val ≤ k then extendByZero₅ e k - extendByZero₅ e (k + 1) else 0) k.val := by
    intro k
    simp only [cc, Fin.val_succ, Nat.add_sub_cancel, extendByZero₅, dif_pos k.isLt, Nat.lt_succ_iff]
    rw [if_pos (Nat.zero_le _)]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    if i.val ≤ k then extendByZero₅ e k - extendByZero₅ e (k + 1) else 0) m]
  have := antitone_telescoping_sum (extendByZero₅ e) (extendByZero_antitone he) i.val m i.isLt.le
  have h0 : extendByZero₅ e m = 0 := by simp [extendByZero₅]
  have hi : extendByZero₅ e i.val = e i := by simp [extendByZero₅, i.isLt]
  omega

theorem prod_pow_eq_telescoping_prod {M : Type} [CommMonoid M] {e : Fin m → ℕ} (he : Antitone e) (g : Fin m → M) :
    ∏ i, g i ^ e i = ∏ k : Fin (m + 1), (∏ i, if i.val < k.val then g i else 1) ^ cc e k := by
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : ∀ k : Fin (m + 1), (if i.val < k.val then g i else 1) ^ cc e k =
      g i ^ (if i.val < k.val then cc e k else 0) := fun k => by split_ifs <;> simp
  rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_pow_eq_pow_sum, sum_cc he]
end

section
variable {F : Type} [Field F] {m : ℕ} (q : F) (Y : ℕ → F)

def th (j : Fin m) : F := q ^ j.val * Y (j.val + 1) / Y j.val

def rhs (φ : Fin m → F) (e : Fin m → ℕ) : F := (∏ j : Fin m, (q⁻¹) ^ (j.val * e j)) * ∏ j, φ j ^ e j

def ind (m k : ℕ) : Fin m → ℕ := fun j => if j.val < k then 1 else 0

theorem rhs_th_eq_prod_div_pow (hq : q ≠ 0) (e : Fin m → ℕ) : rhs q (th q Y) e = ∏ j : Fin m, (Y (j.val + 1) / Y j.val) ^ e j := by
  unfold rhs th
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_mul, ← mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

theorem prod_range_ind (f : ℕ → F) (k : ℕ) (hk : k ≤ m) :
    ∏ i : Fin m, (if i.val < k then f i.val else 1) = ∏ i ∈ Finset.range k, f i := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < k then f i else 1) m, Finset.prod_ite, Finset.prod_const_one,
    mul_one]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem prod_div (hY0 : Y 0 = 1) (hY : ∀ k ≤ m, Y k ≠ 0) (k : ℕ) (hk : k ≤ m) :
    ∏ i ∈ Finset.range k, Y (i + 1) / Y i = Y k := by
  induction k with
  | zero => simp [hY0]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (by omega), mul_div_cancel₀ _ (hY k (by omega))]

theorem eig (hq : q ≠ 0) (hY0 : Y 0 = 1) (hY : ∀ k ≤ m, Y k ≠ 0) {e : Fin m → ℕ} (he : Antitone e) :
    ∏ k : Fin (m + 1), Y k.val ^ cc e k = rhs q (th q Y) e := by
  rw [rhs_th_eq_prod_div_pow q Y hq, prod_pow_eq_telescoping_prod he]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [prod_range_ind (fun i => Y (i + 1) / Y i) k.val (Nat.lt_succ_iff.1 k.isLt),
    prod_div Y hY0 hY k.val (Nat.lt_succ_iff.1 k.isLt)]

theorem rhs_th_ind (hq : q ≠ 0) (hY0 : Y 0 = 1) (hY : ∀ k ≤ m, Y k ≠ 0) (k : ℕ) (hk : k ≤ m) :
    rhs q (th q Y) (ind m k) = Y k := by
  rw [rhs_th_eq_prod_div_pow q Y hq, ← prod_div Y hY0 hY k hk, ← prod_range_ind _ k hk]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold ind; split_ifs <;> simp

theorem rhs_ind_succ (φ : Fin m → F) (k : ℕ) (hk : k < m) :
    rhs q φ (ind m (k + 1)) = rhs q φ (ind m k) * ((q⁻¹) ^ k * φ ⟨k, hk⟩) := by
  unfold rhs
  have h : ∀ (g : Fin m → F) (c : ℕ → ℕ), ∏ j : Fin m, g j ^ (c j.val * ind m (k + 1) j) =
      (∏ j : Fin m, g j ^ (c j.val * ind m k j)) * g ⟨k, hk⟩ ^ c k := by
    intro g c
    rw [← Fintype.prod_ite_eq' (⟨k, hk⟩ : Fin m) (fun j => g j ^ c j.val), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold ind
    by_cases h1 : j = ⟨k, hk⟩
    · subst h1; simp
    · have : j.val ≠ k := fun h => h1 (Fin.ext h)
      rw [if_neg h1]
      by_cases h2 : j.val < k
      · rw [if_pos h2, if_pos (by omega)]; simp
      · rw [if_neg h2, if_neg (by omega)]; simp
  have h1 := h (fun _ => q⁻¹) (fun i => i)
  have h2 := h φ (fun _ => 1)
  simp only [one_mul, pow_one] at h1 h2
  rw [h1, h2]; ring

theorem rhs_swap (φ : Fin m → F) (a : ℕ) (ha : a + 1 < m) (k : ℕ) (hk : k ≠ a + 1) :
    rhs q (fun j => φ (Equiv.swap (⟨a, by omega⟩ : Fin m) ⟨a + 1, ha⟩ j)) (ind m k) = rhs q φ (ind m k) := by
  unfold rhs
  congr 1
  rw [← Equiv.prod_comp (Equiv.swap (⟨a, by omega⟩ : Fin m) ⟨a + 1, ha⟩)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.swap_apply_self]
  congr 1
  unfold ind
  rcases eq_or_ne j ⟨a, by omega⟩ with h | h
  · subst h; rw [Equiv.swap_apply_left]; simp only; split_ifs <;> omega
  rcases eq_or_ne j ⟨a + 1, ha⟩ with h' | h'
  · subst h'; rw [Equiv.swap_apply_right]; simp only; split_ifs <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne h h']
end

section
variable {F : Type} [Field F] {m : ℕ} (q : F) (Y : ℕ → F)

theorem rhs_th_swap_ind_succ (hq : q ≠ 0) (hY0 : Y 0 = 1) (hY : ∀ k ≤ m, Y k ≠ 0) (a : ℕ) (ha : a + 1 < m) :
    rhs q (fun j => th q Y (Equiv.swap (⟨a, by omega⟩ : Fin m) ⟨a + 1, ha⟩ j)) (ind m (a + 1)) =
      Y a * q * Y (a + 2) / Y (a + 1) := by
  rw [rhs_ind_succ q _ a (by omega), rhs_swap q (th q Y) a ha a (by omega), rhs_th_ind q Y hq hY0 hY a (by omega),
    Equiv.swap_apply_left]
  have h1 := hY (a + 1) (by omega)
  simp only [th, inv_pow]
  field_simp
  ring

theorem gen (hq : q ≠ 0) (hY : ∀ k ≤ m, Y k ≠ 0) (a : ℕ) (ha : a + 1 < m)
    (h : ∀ e : ℕ, e ≤ 2 → Y (a + 1) ^ 2 ≠ q ^ e * (Y a * Y (a + 2))) :
    th q Y (⟨a, by omega⟩ : Fin m) ≠ th q Y ⟨a + 1, ha⟩ ∧ th q Y (⟨a, by omega⟩ : Fin m) ≠ q * th q Y ⟨a + 1, ha⟩ ∧
      th q Y (⟨a + 1, ha⟩ : Fin m) ≠ q * th q Y (⟨a, by omega⟩ : Fin m) := by
  have h0 := hY a (by omega)
  have h1 := hY (a + 1) (by omega)
  have hqa := pow_ne_zero a hq
  simp only [th]
  refine ⟨fun H => h 1 (by norm_num) ?_, fun H => h 2 (by norm_num) ?_, fun H => h 0 (by norm_num) ?_⟩
  · rw [div_eq_div_iff h0 h1] at H
    refine mul_left_cancel₀ hqa ?_
    linear_combination H
  · rw [mul_div_assoc', div_eq_div_iff h0 h1] at H
    refine mul_left_cancel₀ hqa ?_
    linear_combination H
  · rw [mul_div_assoc', div_eq_div_iff h1 h0] at H
    refine mul_left_cancel₀ (pow_ne_zero (a + 1) hq) ?_
    linear_combination -H
end

end SatakeParameterSwap
end EichlerShimuraIwahori
end
end
section

namespace EichlerShimuraIwahori
namespace NormaliserTelescoping

theorem prod_prod_pow_eq_telescoping_prod {M ι : Type} [CommMonoid M] [Fintype ι] {m : ℕ} (τ : ι → M) (a : ι → Fin m → ℕ) (P : ι → Prop)
    [DecidablePred P] {e : Fin m → ℕ} (he : Antitone e) :
    ∏ x, ∏ i, τ x ^ (a x i * (if P x then e i else 0)) = ∏ k : Fin (m + 1),
      (∏ x, ∏ i, τ x ^ (a x i * (if P x then (if i.val < k.val then 1 else 0) else 0))) ^ EichlerShimuraIwahori.SatakeParameterSwap.cc e k := by
  let g : Fin m → M := fun i => ∏ x, if P x then τ x ^ a x i else 1
  have hL : ∏ x, ∏ i, τ x ^ (a x i * (if P x then e i else 0)) = ∏ i, g i ^ e i := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs <;> simp [pow_mul]
  have hR : ∀ k : Fin (m + 1), ∏ x, ∏ i, τ x ^ (a x i * (if P x then (if i.val < k.val then 1 else 0) else 0)) =
      ∏ i, if i.val < k.val then g i else 1 := fun k => by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hik : i.val < k.val
    · simp only [hik, if_true, g]
      refine Finset.prod_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · simp [hik]
  rw [hL, EichlerShimuraIwahori.SatakeParameterSwap.prod_pow_eq_telescoping_prod he g]
  exact Finset.prod_congr rfl fun k _ => by rw [hR k]

end NormaliserTelescoping
end EichlerShimuraIwahori
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace DoubleCosetUniqueness

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)

theorem cls_iff (d : LB.IwahoriTorusMonoid) (t : LB.IwahoriDoubleCoset₃) : LB.cls d = t ↔ ∃ k ∈ W.LA.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ W.LA.SemilocalIwahoriSubgroup LB.m,
    (W.D.φ d : W.LA.G LB.m) = k * W.P.t t * k' := by
  have h := W.pat.cls (W.e.symm d) t
  rw [MulEquiv.apply_symm_apply, W.cls, W.kk] at h
  rw [h, ← W.he (W.e.symm d), MulEquiv.apply_symm_apply]

theorem pt_one : (W.P.t 1 : W.LA.G LB.m) = 1 := by
  obtain ⟨a, ha, hta⟩ := W.tor 1
  obtain ⟨k, hk, k', hk', h⟩ := (cls_iff W 1 1).1 rfl
  rw [map_one, Submonoid.coe_one, hta, ← ChangeOfWeight.LocalMatrixDictionary.tor_zero W.LA] at h
  have := ChangeOfWeight.LocalMatrixDictionary.tor_uniq W.LA (fun v => (ha v).1) hk hk' h
  rw [hta, ← this, ChangeOfWeight.LocalMatrixDictionary.tor_zero]

theorem cls_one_iff (d : LB.IwahoriTorusMonoid) : LB.cls d = 1 ↔ (W.D.φ d : W.LA.G LB.m) ∈ W.LA.SemilocalIwahoriSubgroup LB.m := by
  rw [cls_iff W d 1, pt_one W]
  constructor
  · rintro ⟨k, hk, k', hk', h⟩; rw [h, mul_one]; exact mul_mem hk hk'
  · intro h; exact ⟨_, h, 1, one_mem _, by rw [mul_one, mul_one]⟩

include W in
theorem cls_mul_one (d d₀ : LB.IwahoriTorusMonoid) (h₀ : LB.cls d₀ = 1) : LB.cls (d * d₀) = LB.cls d := by
  obtain ⟨k, hk, k', hk', h⟩ := (cls_iff W d _).1 rfl
  refine (cls_iff W _ _).2 ⟨k, hk, k' * W.D.φ d₀, mul_mem hk' ((cls_one_iff W d₀).1 h₀), ?_⟩
  rw [map_mul, Submonoid.coe_mul, h]; group

include W in
theorem cls_one_mul (d d₀ : LB.IwahoriTorusMonoid) (h₀ : LB.cls d₀ = 1) : LB.cls (d₀ * d) = LB.cls d := by
  obtain ⟨k, hk, k', hk', h⟩ := (cls_iff W d _).1 rfl
  refine (cls_iff W _ _).2 ⟨W.D.φ d₀ * k, mul_mem ((cls_one_iff W d₀).1 h₀) hk, k', hk', ?_⟩
  rw [map_mul, Submonoid.coe_mul, h]; group

theorem emb_eq : ∃ g : W.LA.G LB.m ≃* 𝔇.Gp, (∀ d, 𝔇.emb d = g (W.D.φ d)) ∧
    ∀ x, g x ∈ 𝔇.IwG ↔ x ∈ W.LA.SemilocalIwahoriSubgroup LB.m := by
  obtain ⟨g, hg1, hg2, -⟩ := W.pat.grp
  refine ⟨g, fun d => ?_, fun x => by rw [hg2, W.kk]⟩
  have h1 := hg1 (W.e.symm d)
  have h2 := W.he (W.e.symm d)
  rw [MulEquiv.apply_symm_apply] at h1 h2
  rw [h1, h2]
end

theorem eq_sub_uniq {G : Type} [Group G] (K₁ K₂ : Subgroup G) (h : K₁ = K₂) (Q : G → Prop)
    (hu : ∃! x : G ⧸ K₁, Q x.out) : ∃! x : G ⧸ K₂, Q x.out := by subst h; exact hu

section
variable {G H : Type} [Group G] [Group H]
theorem uniq_transfer (g : G ≃* H) (K : Subgroup G) (K' : Subgroup H) (hK : ∀ x, g x ∈ K' ↔ x ∈ K) (Q : G → Prop)
    (hQ : ∀ h k, k ∈ K → Q h → Q (h * k)) (hu : ∃! y : G ⧸ K, Q y.out) : ∃! x : H ⧸ K', Q (g.symm x.out) := by
  obtain ⟨y, hy, hyu⟩ := hu
  refine ⟨(g y.out : H ⧸ K'), ?_, fun x hx => ?_⟩
  · obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul K' (g y.out)
    rw [hk', map_mul, MulEquiv.symm_apply_apply]
    exact hQ _ _ ((hK _).1 (by rw [MulEquiv.apply_symm_apply]; exact k'.2)) hy
  · have hyx : (g.symm x.out : G ⧸ K) = y := hyu _ (by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (g.symm x.out)
      rw [hk]; exact hQ _ _ k.2 hx)
    rw [← QuotientGroup.out_eq' x, QuotientGroup.eq]
    rw [← QuotientGroup.out_eq' y, QuotientGroup.eq] at hyx
    have := (hK _).2 hyx
    rwa [map_mul, map_inv, MulEquiv.apply_symm_apply] at this
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)


set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem doubleCoset_mul_multiplicity_one (hLP : ChangeOfWeight.T.LocPEx) (t t' : LB.IwahoriDoubleCoset₃) : ∃ t'' : LB.IwahoriDoubleCoset₃,
    (∀ d d' : LB.IwahoriTorusMonoid, LB.cls d = t → LB.cls d' = t' → LB.cls (d * d') = t'') ∧
    ∀ d₀ : LB.IwahoriTorusMonoid, LB.cls d₀ = t'' → ∃! y : W.LA.G LB.m ⧸ W.LA.SemilocalIwahoriSubgroup LB.m,
      (∃ d, LB.cls d = t ∧ (W.D.φ d : W.LA.G LB.m) = y.out) ∧
      ∃ d', LB.cls d' = t' ∧ (W.D.φ d' : W.LA.G LB.m) = y.out⁻¹ * W.D.φ d₀ := by
  obtain ⟨P', e', -, hK', he', -, -, -, -, -, -, hm⟩ := hLP l (OE E) E O' LB W.LA W.D _ W.P.ι
  obtain ⟨hprod, huniq⟩ := hm t t'
  refine ⟨LB.cls (e' (P'.t t * P'.t t')), fun d d' hd hd' => ?_, fun d₀ hd₀ => ?_⟩
  · have := hprod (e'.symm d) (e'.symm d') (by rwa [MulEquiv.apply_symm_apply])
      (by rwa [MulEquiv.apply_symm_apply])
    rwa [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at this
  · have hu := huniq (e'.symm d₀) (by rwa [MulEquiv.apply_symm_apply])
    have hu' := eq_sub_uniq _ _ hK' (fun h => (∃ δ : P'.Δ, LB.cls (e' δ) = t ∧ (δ : W.LA.G LB.m) = h) ∧
      ∃ δ' : P'.Δ, LB.cls (e' δ') = t' ∧ (δ' : W.LA.G LB.m) = h⁻¹ * (e'.symm d₀ : P'.Δ)) hu
    refine (existsUnique_congr fun y => ?_).1 hu'
    have hh : ∀ d, ((e'.symm d : P'.Δ) : W.LA.G LB.m) = W.D.φ d := fun d => by
      rw [← he' (e'.symm d), MulEquiv.apply_symm_apply]
    rw [hh d₀]
    constructor
    · rintro ⟨⟨δ, h1, h2⟩, δ', h3, h4⟩
      exact ⟨⟨e' δ, h1, by rw [he', h2]⟩, e' δ', h3, by rw [he', h4]⟩
    · rintro ⟨⟨d, h1, h2⟩, d', h3, h4⟩
      refine ⟨⟨e'.symm d, by rwa [MulEquiv.apply_symm_apply], ?_⟩, e'.symm d', by rwa [MulEquiv.apply_symm_apply], ?_⟩
      · exact (hh d).trans h2
      · exact (hh d').trans h4
end

end DoubleCosetUniqueness
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace DoubleCosetProductUniqueness
open DoubleCosetUniqueness

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)

include W in
theorem emb_inj : Function.Injective 𝔇.emb := by
  obtain ⟨g, hg, -⟩ := emb_eq W
  intro d d' h
  rw [hg, hg] at h
  exact ChangeOfWeight.LocalMatrixDictionary.phi_inj W.D (g.injective h)

theorem right_inv (t t' : LB.IwahoriDoubleCoset₃) (d₀ : LB.IwahoriTorusMonoid) (h : W.LA.G LB.m) (k : W.LA.G LB.m) (hk : k ∈ W.LA.SemilocalIwahoriSubgroup LB.m)
    (hQ : (∃ d, LB.cls d = t ∧ (W.D.φ d : W.LA.G LB.m) = h) ∧
      ∃ d', LB.cls d' = t' ∧ (W.D.φ d' : W.LA.G LB.m) = h⁻¹ * W.D.φ d₀) :
    (∃ d, LB.cls d = t ∧ (W.D.φ d : W.LA.G LB.m) = h * k) ∧
      ∃ d', LB.cls d' = t' ∧ (W.D.φ d' : W.LA.G LB.m) = (h * k)⁻¹ * W.D.φ d₀ := by
  obtain ⟨⟨d, h1, h2⟩, d', h3, h4⟩ := hQ
  obtain ⟨k₀, -, hk₀⟩ := ChangeOfWeight.LocalMatrixDictionary.exists_preimage_of_mem_iwahori W.D hk
  obtain ⟨k₁, -, hk₁⟩ := ChangeOfWeight.LocalMatrixDictionary.exists_preimage_of_mem_iwahori W.D (inv_mem hk)
  have c0 : LB.cls k₀ = 1 := (cls_one_iff W k₀).2 (by rw [hk₀]; exact hk)
  have c1 : LB.cls k₁ = 1 := (cls_one_iff W k₁).2 (by rw [hk₁]; exact inv_mem hk)
  refine ⟨⟨d * k₀, by rw [cls_mul_one W d k₀ c0, h1], by rw [map_mul, Submonoid.coe_mul, h2, hk₀]⟩,
    k₁ * d', by rw [cls_one_mul W d' k₁ c1, h3], ?_⟩
  rw [map_mul, Submonoid.coe_mul, h4, hk₁]; group

set_option maxHeartbeats 1000000 in
include W in
theorem uniq_W (g : W.LA.G LB.m ≃* 𝔇.Gp) (hg : ∀ d, 𝔇.emb d = g (W.D.φ d))
    (hgK : ∀ x, g x ∈ 𝔇.IwG ↔ x ∈ W.LA.SemilocalIwahoriSubgroup LB.m) (t t' : LB.IwahoriDoubleCoset₃) (d₀ : LB.IwahoriTorusMonoid)
    (hu : ∃! y : W.LA.G LB.m ⧸ W.LA.SemilocalIwahoriSubgroup LB.m, (∃ d, LB.cls d = t ∧ (W.D.φ d : W.LA.G LB.m) = y.out) ∧
      ∃ d', LB.cls d' = t' ∧ (W.D.φ d' : W.LA.G LB.m) = y.out⁻¹ * W.D.φ d₀) :
    ∃! x : 𝔇.Gp ⧸ 𝔇.IwG, x.out ∈ 𝔇.dc t ∧ x.out⁻¹ * 𝔇.emb d₀ ∈ 𝔇.dc t' := by
  have hu' := uniq_transfer g (W.LA.SemilocalIwahoriSubgroup LB.m) 𝔇.IwG hgK
    (fun h => (∃ d, LB.cls d = t ∧ (W.D.φ d : W.LA.G LB.m) = h) ∧
      ∃ d', LB.cls d' = t' ∧ (W.D.φ d' : W.LA.G LB.m) = h⁻¹ * W.D.φ d₀)
    (fun h k hk hQ => right_inv W t t' d₀ h k hk hQ) hu
  have hmem : ∀ (s : LB.IwahoriDoubleCoset₃) (y : 𝔇.Gp), y ∈ 𝔇.dc s ↔ ∃ d, LB.cls d = s ∧ (W.D.φ d : W.LA.G LB.m) = g.symm y :=
    fun s y => exists_congr fun d => and_congr (by rw [W.cls]) (by rw [hg, MulEquiv.eq_symm_apply])
  refine (existsUnique_congr fun x => ?_).1 hu'
  have e2 : g.symm (x.out⁻¹ * 𝔇.emb d₀) = (g.symm x.out)⁻¹ * W.D.φ d₀ := by
    rw [map_mul, map_inv, hg, MulEquiv.symm_apply_apply]
  rw [hmem, hmem, e2]
end

end DoubleCosetProductUniqueness
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeValueMultiplicativity

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) {R : Type} [CommRing R] {Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃} (C : PlaceComparison W.D Pd)

include C in
theorem tU_zero_eq_one (v : Pd.V) : Pd.tU v 0 = 1 := by
  obtain ⟨δ, h1, h2⟩ := C.tU v 0 (Nat.zero_le _)
  rw [h1, DoubleCosetUniqueness.cls_one_iff W, h2]
  have : (fun (v' : W.LA.V) (a : Fin LB.m) => if v' = C.pv v ∧ a.val < 0 then (1 : ℤ) else 0) = 0 := by
    funext v' a; simp
  rw [this, ChangeOfWeight.LocalMatrixDictionary.tor_zero]
  exact one_mem _

include W in
theorem ut_one_smul₂ (n : ℕ) (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (j : ℕ) (v : (𝔇.D n a).X j) : 𝔇.ut n 1 • v = v :=
  PatchedUnitActsTrivially.heckeOperator_one_smul W.pat (DoubleCosetUniqueness.pt_one W) n a j v

omit [Rank] [IsLocalRing (PS E hA)] in
theorem val_eq (z : 𝔇.Tr l →+* Ql l)
    (hz : ∀ f : ∀ n, 𝔇.H n, (∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (v : (𝔇.D n a).X j), f n • v = 0) →
      z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f) = 0) (f g : ∀ n, 𝔇.H n)
    (h : ∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (v : (𝔇.D n a).X j), f n • v = g n • v) :
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f) = z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) g) := by
  have := hz (f - g) fun n a j v => by rw [Pi.sub_apply, sub_smul, h, sub_self]
  rwa [map_sub, map_sub, sub_eq_zero] at this

include W C in
theorem mulU_of_vanish_on_annihilator (hUM : ChangeOfWeight.T.HeckeOperatorMonomial₂) (z : 𝔇.Tr l →+* Ql l)
    (hz : ∀ f : ∀ n, 𝔇.H n, (∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (v : (𝔇.D n a).X j), f n • v = 0) →
      z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f) = 0) :
    Pd.IsMultiplicativelyDetermined (fun t => z (𝔇.utT l t)) := by
  refine ⟨fun v => ?_, fun t => ?_⟩
  · show z (𝔇.utT l (Pd.tU v 0)) = 1
    rw [tU_zero_eq_one W C v]
    show z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) (fun n => 𝔇.ut n 1)) = 1
    rw [val_eq z hz _ 1 fun n a j y => by rw [ut_one_smul₂ W n a j y, Pi.one_apply, one_smul], map_one, map_one]
  · show z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) (fun n => 𝔇.ut n t)) = _
    rw [val_eq z hz _ (∏ v, ∏ i : Fin (LB.m + 1), (fun n => 𝔇.ut n (Pd.tU v i)) ^ Pd.ex t v i) fun n a j y => by
      refine (hUM l E L q U Λ 𝒬 J hA O' LB 𝔇 W R Pd C t n a j y).trans ?_
      simp only [Finset.prod_apply, Pi.pow_apply]]
    simp only [map_prod, map_pow]
    rfl
end

end HeckeValueMultiplicativity
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace NormalisedUValueAlgebra

section
variable {F : Type} [Field F] {m : ℕ}

theorem sum_ind_const (c : ℤ) (k : ℕ) (hk : k ≤ m) :
    ∑ i : Fin m, (if i.val < k then c else 0) = k * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then c else 0) m, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.range m).filter (fun i => i < k) = Finset.range k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem wDet_le {w : Fin m → ℤ} (hw : Antitone w) (i : Fin m) : ChangeOfWeight.MinorMonomialLattice.wDet w ≤ w i.rev := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold ChangeOfWeight.MinorMonomialLattice.wDet
  rw [dif_pos hm]
  exact hw (Fin.mk_le_mk.2 (by have := i.rev.isLt; omega))

theorem uniformizer_exponent_split (t : F) (ht : t ≠ 0) {w : Fin m → ℤ} (hw : Antitone w) (k : ℕ) (hk : k ≤ m) :
    t ^ (PeriodModule.partialWeightSum (fun a : Fin m => w a.rev) k) = (t ^ ChangeOfWeight.MinorMonomialLattice.wDet w) ^ k *
      ∏ i : Fin m, t ^ ((w i.rev - ChangeOfWeight.MinorMonomialLattice.wDet w).toNat * (if i.val < k then 1 else 0)) := by
  rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht]
  congr 1
  unfold PeriodModule.partialWeightSum
  push_cast
  have h1 : ∀ i : Fin m, (((w i.rev - ChangeOfWeight.MinorMonomialLattice.wDet w).toNat : ℤ) * (if i.val < k then 1 else 0 : ℤ)) =
      (if i.val < k then w i.rev else 0) - (if i.val < k then ChangeOfWeight.MinorMonomialLattice.wDet w else 0) := by
    intro i
    rw [Int.toNat_of_nonneg (sub_nonneg.2 (wDet_le hw i))]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, sum_ind_const _ k hk]
  ring
end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (O' : Subring E)

def cO : O' →+* Ql l where
  toFun y := ((y : E) : Ql l)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cO_ne_zero {y : O'} (hy : y ≠ 0) : cO O' y ≠ 0 := fun h => hy (Subtype.val_injective (Subtype.val_injective h))
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) {R : Type} [CommRing R] {Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃} (C : PlaceComparison W.D Pd)
  (lam : LB.Emb → Fin LB.m → ℤ)

def uniformizerWeightProduct (v : Pd.V) (k : ℕ) : O' := ∏ x : LB.Emb, ∏ i : Fin LB.m, LB.τ x LB.ϖp ^
  ((lam x i.rev - ChangeOfWeight.MinorMonomialLattice.wDet (lam x)).toNat * (if W.LA.pl (W.D.em x) = C.pv v then
    (if i.val < k then 1 else 0) else 0))

def sv (v : Pd.V) : Finset LB.Emb := Finset.univ.filter fun x => W.LA.pl (W.D.em x) = C.pv v

def rho (v : Pd.V) : Ql l := ∏ x ∈ sv W C v, cO O' (LB.τ x LB.ϖp) ^ ChangeOfWeight.MinorMonomialLattice.wDet (lam x)

theorem prod_pi (hτ : ∀ x, LB.τ x LB.ϖp ≠ 0) (hlam : ∀ e, Antitone (lam e)) (v : Pd.V) (k : ℕ) (hk : k ≤ LB.m) :
    ∏ δ ∈ Pd.T v, Pd.π v δ ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (Pd.em v δ) a.rev) k =
      rho W C lam v ^ k * cO O' (uniformizerWeightProduct W C lam v k) := by
  rw [Finset.prod_nbij (Pd.em v) (g := fun x => cO O' (LB.τ x LB.ϖp) ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam x a.rev) k)
    (fun δ hδ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (C.em v).mapsTo hδ⟩) (C.em v).injOn
    (fun x hx => (C.em v).surjOn (Finset.mem_filter.1 hx).2)
    (fun δ hδ => by rw [C.π v δ hδ]; rfl)]
  rw [Finset.prod_congr rfl fun x _ => uniformizer_exponent_split _ (cO_ne_zero O' (hτ x)) (hlam x) k hk, Finset.prod_mul_distrib, rho,
    Finset.prod_pow]
  congr 1
  simp only [uniformizerWeightProduct]
  rw [Finset.prod_filter, map_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [map_prod]
  by_cases hx : W.LA.pl (W.D.em x) = C.pv v
  · simp only [hx, Set.mem_ofPred_eq, if_true, map_pow]
  · simp only [hx, Set.mem_ofPred_eq, if_false, mul_zero, pow_zero, map_one, Finset.prod_const_one]

theorem aU_eq_mul_uniformizerWeightProduct (hτ : ∀ x, LB.τ x LB.ϖp ≠ 0) (hlam : ∀ e, Antitone (lam e)) (v : Pd.V) (u : LB.IwahoriDoubleCoset₃ → Ql l) (k : ℕ)
    (hk : k ≤ LB.m) : Pd.aU lam u v k = ((l : Ql l) ^ Pd.f v) ^ (k * (k - 1) / 2) * rho W C lam v ^ k *
      (cO O' (uniformizerWeightProduct W C lam v k) * u (Pd.tU v k)) := by
  unfold PlacesOverPData.aU
  rw [prod_pi W C lam hτ hlam v k hk]
  ring

variable [Algebra O' (PS E hA)]
theorem z_alg (z : 𝔇.Tr l →+* Ql l) (hO : ∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x)
    (hz : ∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l)) (y : O') :
    z (𝔇.alg l (algebraMap O' (PS E hA) y)) = cO O' y := by
  obtain ⟨x, rfl⟩ := W.D.oe.surjective y
  rw [hO, hz]
  show (x : Ql l) = (((W.D.oe x : O') : E) : Ql l)
  rw [W.D.coe_integerMap_eq_algebraMap]
  rfl
end

end NormalisedUValueAlgebra
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace GenericSatakeTriple

theorem triangular_succ (a : ℕ) : (a + 1) * (a + 1 - 1) / 2 = a * (a - 1) / 2 + a := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right]; ring

theorem triangular_add_two (a : ℕ) : (a + 2) * (a + 2 - 1) / 2 = a * (a - 1) / 2 + a + (a + 1) := by
  have := triangular_succ (a + 1)
  rw [show a + 1 + 1 = a + 2 by ring, triangular_succ a] at this
  rw [this]

section
variable {F : Type} [Field F]

theorem sq_ne_pow_mul_mul_of_normalised (P ρ : F) (hP : P ≠ 0) (A Y : ℕ → F) (a : ℕ)
    (hA : ∀ n ≤ a + 2, A n = P ^ (n * (n - 1) / 2) * ρ ^ n * Y n)
    (h : ∀ e : ℤ, -1 ≤ e → e ≤ 1 → A (a + 1) ^ 2 ≠ P ^ e * (A (a + 1 - 1) * A (a + 1 + 1))) :
    ∀ e : ℕ, e ≤ 2 → Y (a + 1) ^ 2 ≠ P ^ e * (Y a * Y (a + 2)) := by
  intro e he hY
  refine h ((e : ℤ) - 1) (by omega) (by omega) ?_
  have hPe : P ^ ((e : ℤ) - 1) * P = P ^ e := by
    rw [zpow_sub_one₀ hP, zpow_natCast, mul_assoc, inv_mul_cancel₀ hP, mul_one]
  rw [Nat.add_sub_cancel, hA a (by omega), hA (a + 1) (by omega), hA (a + 1 + 1) (by omega), triangular_succ,
    show a + 1 + 1 = a + 2 by ring, triangular_add_two]
  generalize P ^ ((e : ℤ) - 1) = Q at hPe ⊢
  linear_combination (P ^ (a * (a - 1) / 2 + a) * ρ ^ (a + 1)) ^ 2 * hY -
    (P ^ (a * (a - 1) / 2) * P ^ (a * (a - 1) / 2 + a + a) * ρ ^ (2 * a + 2) * Y a * Y (a + 2)) * hPe

theorem fin_mid (P ρ N u' z' : F) (Y : ℕ → F) (a : ℕ) (hP : P ≠ 0) (hρ : ρ ≠ 0) (hN : N ≠ 0)
    (hY : Y (a + 1) ≠ 0)
    (h1 : P ^ ((a + 1) * (a + 1 - 1) / 2) * ρ ^ (a + 1) * (N * u') *
        (P ^ ((a + 1) * (a + 1 - 1) / 2) * ρ ^ (a + 1) * Y (a + 1)) =
      P ^ (a * (a - 1) / 2) * ρ ^ a * Y a * (P ^ ((a + 2) * (a + 2 - 1) / 2) * ρ ^ (a + 2) * Y (a + 2)))
    (h2 : N * z' = Y a * P * Y (a + 2) / Y (a + 1)) : z' = u' := by
  rw [triangular_succ, triangular_add_two] at h1
  have hX : (P ^ (a * (a - 1) / 2 + a) * ρ ^ (a + 1)) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hP)
    (pow_ne_zero _ hρ))
  have h3 : N * u' * Y (a + 1) = P * Y a * Y (a + 2) := by
    refine mul_left_cancel₀ hX ?_
    linear_combination h1
  refine mul_left_cancel₀ hN ?_
  rw [h2, div_eq_iff hY]
  linear_combination -h3
end

end GenericSatakeTriple
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace LocalSettingAtPlace

def IwahoriLocalSetting : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (s : ℕ) (ϖ : OE E) [Algebra O' (PS E hA)] (I : Ideal (PS E hA))
  (R : Type) [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison W.D Pd) (hL : LocalHypotheses₂ LB s (W.D.oe ϖ))
  (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (v : Pd.V),
  IsNoetherianRing (PS E hA) → Finite (PS E hA ⧸ maximalIdeal (PS E hA)) →
  (∃ (e : ℕ) (w : O'ˣ), 0 < e ∧ ((l : ℕ) : O') = W.D.oe ϖ ^ e * w) →
  (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → hL.IsStd lam hlam I V →
  ∃ (K Gp' : Type) (_ : Field K) (_ : Group Gp') (Lc : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData K) (IwG' : Subgroup Gp')
    (ι : 𝔇.Gp ≃* (GL (Fin LB.m) K × Gp')) (expT : (Fin LB.m → ℕ) → LB.IwahoriDoubleCoset₃) (Mo : Submonoid 𝔇.Gp)
    (ρ : Mo →* Module.End (PS E hA) V.X) (nv : LB.IwahoriDoubleCoset₃ → PS E hA),
    𝔇.IwG.map ι.toMonoidHom = (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup Lc LB.m).prod IwG' ∧ 0 < Pd.f v ∧ Lc.q = l ^ Pd.f v ∧
    (∀ e, Antitone e → ∀ g : 𝔇.Gp, (∃ δ', 𝔇.cls δ' = expT e ∧ 𝔇.emb δ' = g) ↔
      ∃ a ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup Lc LB.m, ∃ b ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup Lc LB.m,
        (ι g).1 = a * EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL LB.m (fun j => Lc.ϖ ^ e j) * b ∧ (ι g).2 ∈ IwG') ∧
    (∀ g : 𝔇.Gp, EichlerShimuraIwahori.IwahoriHeckeStatements.hasIntegralEntries₂ Lc LB.m ((ι g).1 : Matrix (Fin LB.m) (Fin LB.m) K) → (ι g).2 ∈ IwG' → g ∈ Mo) ∧
    (∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') ∧ nv 1 = 1 ∧
    (∀ t, ∃ N : ℕ, nv t ∣ (l : PS E hA) ^ N) ∧
    (∃ (c : PS E hA) (N : ℕ), c ∣ (l : PS E hA) ^ N ∧
      ∀ g : Mo, ι g = (EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL LB.m (fun _ => Lc.ϖ), 1) → ∀ x, ρ g x = c • x) ∧
    (∀ (g : Mo) k, ∀ x ∈ V.F k, ρ g x ∈ V.F k) ∧
    Function.Injective 𝔇.emb ∧ (∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') ∧
    (∀ t, {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) ∧
    (∀ t, ∃ e, Antitone e ∧ ∃ t', (∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (x : (𝔇.D n a).X j),
      𝔇.ut n t • x = (𝔇.ut n (expT e) * 𝔇.ut n t') • x) ∧
      ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup Lc LB.m) ∧
    (∀ k ≤ LB.m, expT (fun j => if j.val < k then 1 else 0) = Pd.tU v k) ∧
    (∀ e, Antitone e → ∀ v' (k : Fin (LB.m + 1)), Pd.ex (expT e) v' k =
      if v' = v ∧ 0 < k.val then (if h : k.val - 1 < LB.m then e ⟨k.val - 1, h⟩ else 0) -
        (if h : k.val < LB.m then e ⟨k.val, h⟩ else 0) else 0) ∧
    (∀ e, Antitone e → nv (expT e) = algebraMap O' (PS E hA) (∏ x : LB.Emb, ∏ i : Fin LB.m,
      LB.τ x LB.ϖp ^ ((lam x i.rev - ChangeOfWeight.MinorMonomialLattice.wDet (lam x)).toNat * (if W.LA.pl (W.D.em x) = C.pv v then e i else 0)))) ∧
    ∀ v' (k : ℕ), v' ≠ v → k ≤ LB.m → ∀ δ', 𝔇.cls δ' = Pd.tU v' k →
      (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup Lc LB.m

end LocalSettingAtPlace
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace UEigenvalueFormula

theorem ind_anti (m k : ℕ) : Antitone (fun j : Fin m => if j.val < k then 1 else 0 : Fin m → ℕ) := by
  intro a b hab
  have := Fin.le_def.1 hab
  dsimp only
  split_ifs <;> omega

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) {R : Type} [CommRing R] {Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃} (C : PlaceComparison W.D Pd)
  (lam : LB.Emb → Fin LB.m → ℤ) [Algebra O' (PS E hA)]

theorem eig_z (z : 𝔇.Tr l →+* Ql l) (v : Pd.V) (expT : (Fin LB.m → ℕ) → LB.IwahoriDoubleCoset₃) (nv : LB.IwahoriDoubleCoset₃ → PS E hA) (qq : Ql l)
    (hq : qq ≠ 0) (hMul : Pd.IsMultiplicativelyDetermined (fun t => z (𝔇.utT l t)))
    (hzalg : ∀ y : O', z (𝔇.alg l (algebraMap O' (PS E hA) y)) = NormalisedUValueAlgebra.cO O' y)
    (hex : ∀ e, Antitone e → ∀ v' (k : Fin (LB.m + 1)), Pd.ex (expT e) v' k =
      if v' = v ∧ 0 < k.val then (if h : k.val - 1 < LB.m then e ⟨k.val - 1, h⟩ else 0) -
        (if h : k.val < LB.m then e ⟨k.val, h⟩ else 0) else 0)
    (hnv : ∀ e, Antitone e → nv (expT e) = algebraMap O' (PS E hA) (∏ x : LB.Emb, ∏ i : Fin LB.m,
      LB.τ x LB.ϖp ^ ((lam x i.rev - ChangeOfWeight.MinorMonomialLattice.wDet (lam x)).toNat * (if W.LA.pl (W.D.em x) = C.pv v then e i else 0))))
    (Y : ℕ → Ql l) (hYd : ∀ k, Y k = NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v k) * z (𝔇.utT l (Pd.tU v k)))
    (hY0 : Y 0 = 1) (hYne : ∀ k ≤ LB.m, Y k ≠ 0)
    (e : Fin LB.m → ℕ) (he : Antitone e) :
    z (𝔇.alg l (nv (expT e)) * 𝔇.utT l (expT e)) = SatakeParameterSwap.rhs qq (SatakeParameterSwap.th qq Y) e := by
  rw [← SatakeParameterSwap.eig qq Y hq hY0 hYne he, map_mul]
  simp only [hnv e he, hzalg]
  have h1 := EichlerShimuraIwahori.NormaliserTelescoping.prod_prod_pow_eq_telescoping_prod (fun x => LB.τ x LB.ϖp) (fun x i => (lam x i.rev - ChangeOfWeight.MinorMonomialLattice.wDet (lam x)).toNat)
    (fun x => W.LA.pl (W.D.em x) = C.pv v) he
  simp only [h1, map_prod]
  have h2 : z (𝔇.utT l (expT e)) = ∏ k : Fin (LB.m + 1), z (𝔇.utT l (Pd.tU v k)) ^ SatakeParameterSwap.cc e k := by
    refine (hMul.2 (expT e)).trans ((Fintype.prod_eq_single v fun v' hv' => Finset.prod_eq_one fun k _ => ?_).trans
      (Finset.prod_congr rfl fun k _ => ?_))
    · simp only [hex e he v' k, hv', false_and, if_false, pow_zero]
    · simp only [hex e he v k, true_and, SatakeParameterSwap.cc]
  simp only [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [hYd, map_pow, mul_pow, NormalisedUValueAlgebra.uniformizerWeightProduct]
end

end UEigenvalueFormula
end EichlerShimuraIwahori
end
end
section
open ChangeOfWeight
noncomputable section
namespace EichlerShimuraIwahori.SatakeSwapCore
theorem core (hRA : ChangeOfWeight.T.AdjacentRelabellingPlainFunctor) {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
    (p m : ℕ) [Fact p.Prime] (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (expT : (Fin m → ℕ) → Tp) (V : ProfiniteCoefficientModule A Δ)
    (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X) (nv : Tp → A) (z : 𝔇.Tr p →+* AutomorphyLiftingStatement.Ql p) (a : ℕ) (ha : a + 1 < m) (δ : ℕ)
    (K Gp' : Type) [Field K] [Group Gp'] (L : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData K) (IwG' : Subgroup Gp')
    (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp'))
    (H : ∀ θ : Fin m → AutomorphyLiftingStatement.Ql p, (∀ e, Antitone e → z (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) =
        (∏ j : Fin m, ((L.q : AutomorphyLiftingStatement.Ql p)⁻¹) ^ ((j : ℕ) * e j)) * ∏ j, θ ((1 : Equiv.Perm (Fin m)) j) ^ e j) →
      (θ ((1 : Equiv.Perm (Fin m)) ⟨a, by omega⟩) ≠ θ ((1 : Equiv.Perm (Fin m)) ⟨a + 1, ha⟩) ∧
        θ ((1 : Equiv.Perm (Fin m)) ⟨a, by omega⟩) ≠ (L.q : AutomorphyLiftingStatement.Ql p) * θ ((1 : Equiv.Perm (Fin m)) ⟨a + 1, ha⟩) ∧
        θ ((1 : Equiv.Perm (Fin m)) ⟨a + 1, ha⟩) ≠ (L.q : AutomorphyLiftingStatement.Ql p) * θ ((1 : Equiv.Perm (Fin m)) ⟨a, by omega⟩)) →
      ∃ z' : 𝔇.Tr p →+* AutomorphyLiftingStatement.Ql p, (∀ f ∈ T.PrimeToPHeckeImage 𝔇 p, z' f = z f) ∧
        (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) → z' (𝔇.utT p t') = z (𝔇.utT p t')) ∧
        (∀ e, Antitone e → z' (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) =
          (∏ j : Fin m, ((L.q : AutomorphyLiftingStatement.Ql p)⁻¹) ^ ((j : ℕ) * e j)) *
            ∏ j, θ (((1 : Equiv.Perm (Fin m)) * Equiv.swap (⟨a, by omega⟩ : Fin m) ⟨a + 1, ha⟩) j) ^ e j) ∧
        Good 𝒦 V (RingHom.ker z') δ)
    (Y : ℕ → AutomorphyLiftingStatement.Ql p) (hq : (L.q : AutomorphyLiftingStatement.Ql p) ≠ 0) (hY0 : Y 0 = 1) (hY : ∀ k ≤ m, Y k ≠ 0)
    (heig : ∀ e, Antitone e → z (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) =
      SatakeParameterSwap.rhs (L.q : AutomorphyLiftingStatement.Ql p) (SatakeParameterSwap.th (L.q : AutomorphyLiftingStatement.Ql p) Y) e)
    (hgen : ∀ e : ℕ, e ≤ 2 → Y (a + 1) ^ 2 ≠ (L.q : AutomorphyLiftingStatement.Ql p) ^ e * (Y a * Y (a + 2))) :
    ∃ z' : 𝔇.Tr p →+* AutomorphyLiftingStatement.Ql p, (∀ f ∈ T.PrimeToPHeckeImage 𝔇 p, z' f = z f) ∧ Good 𝒦 V (RingHom.ker z') δ ∧
      (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) → z' (𝔇.utT p t') = z (𝔇.utT p t')) ∧
      (∀ k ≤ m, k ≠ a + 1 → z (𝔇.alg p (nv (expT (SatakeParameterSwap.ind m k)))) * z' (𝔇.utT p (expT (SatakeParameterSwap.ind m k))) = Y k) ∧
      z (𝔇.alg p (nv (expT (SatakeParameterSwap.ind m (a + 1))))) * z' (𝔇.utT p (expT (SatakeParameterSwap.ind m (a + 1)))) =
        Y a * L.q * Y (a + 2) / Y (a + 1) := by
  obtain ⟨z', h0, h1, h2, h3⟩ := H (SatakeParameterSwap.th (L.q : AutomorphyLiftingStatement.Ql p) Y) heig (SatakeParameterSwap.gen _ Y hq hY a ha hgen)
  have al : ∀ x, z' (𝔇.alg p x) = z (𝔇.alg p x) := fun x => h0 _ ⟨fun n => 𝔇.s n x, fun n => 𝔇.s0 n x, rfl⟩
  have e : ∀ k, z (𝔇.alg p (nv (expT (SatakeParameterSwap.ind m k)))) * z' (𝔇.utT p (expT (SatakeParameterSwap.ind m k))) =
      SatakeParameterSwap.rhs (L.q : AutomorphyLiftingStatement.Ql p) (fun j => SatakeParameterSwap.th (L.q : AutomorphyLiftingStatement.Ql p) Y
        (Equiv.swap (⟨a, by omega⟩ : Fin m) ⟨a + 1, ha⟩ j)) (SatakeParameterSwap.ind m k) := fun k => by
    rw [← al, ← map_mul]
    exact h2 _ (UEigenvalueFormula.ind_anti m k)
  refine ⟨z', h0, h3, h1, fun k hk hne => ?_, ?_⟩
  · rw [e, SatakeParameterSwap.rhs_swap _ _ a ha k hne, SatakeParameterSwap.rhs_th_ind _ Y hq hY0 hY k hk]
  · rw [e, SatakeParameterSwap.rhs_th_swap_ind_succ _ Y hq hY0 hY a ha]
end EichlerShimuraIwahori.SatakeSwapCore
end
end
