import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Mathlib
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions NumberField

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace OneUnitsKummerFrobenius

def U1 (P : Ideal Zb) (x : Qb) : Prop :=
  ∃ n d : Zb, n ∈ P ∧ d ∉ P ∧ algebraMap Zb Qb d * (x - 1) = algebraMap Zb Qb n

set_option linter.unusedSectionVars false
variable {P : Ideal Zb} [hP : P.IsMaximal]

theorem U1.mul {x y : Qb} (hx : U1 P x) (hy : U1 P y) : U1 P (x * y) := by
  obtain ⟨n, d, hn, hd, e⟩ := hx
  obtain ⟨n', d', hn', hd', e'⟩ := hy
  refine ⟨n * n' + n * d' + n' * d, d * d', P.add_mem (P.add_mem (P.mul_mem_right _ hn)
    (P.mul_mem_right _ hn)) (P.mul_mem_right _ hn'), fun h => ?_, ?_⟩
  · rcases hP.isPrime.mem_or_mem h with h | h
    · exact hd h
    · exact hd' h
  · simp only [map_add, map_mul]
    linear_combination algebraMap Zb Qb d' * y * e + algebraMap Zb Qb d * e' + algebraMap Zb Qb n * e'

theorem U1.inv {x : Qb} (hx : U1 P x) (h0 : x ≠ 0) : U1 P x⁻¹ := by
  obtain ⟨n, d, hn, hd, e⟩ := hx
  refine ⟨-n, d + n, P.neg_mem hn, fun h => hd ?_, ?_⟩
  · have := P.sub_mem h hn
    rwa [add_sub_cancel_right] at this
  · have h1 : algebraMap Zb Qb d + algebraMap Zb Qb n = algebraMap Zb Qb d * x := by
      linear_combination -e
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ h0
    simp only [map_add, map_neg]
    rw [h1]
    linear_combination algebraMap Zb Qb d * h2 - e

theorem U1.smul {x : Qb} (hx : U1 P x) {g : G} (hD : g ∈ Dec P) : U1 P (g x) := by
  obtain ⟨n, d, hn, hd, e⟩ := hx
  refine ⟨g • n, g • d, (smul_mem_iff_of_Dec hD _).2 hn,
    fun h => hd ((smul_mem_iff_of_Dec hD _).1 h), ?_⟩
  have := congrArg g e
  rw [map_mul, map_sub, map_one] at this
  exact this

theorem U1.of_val {k : Fld} [NumberField k] {x : k} (hc : (placeUnderMaximalIdeal₃ k P).valuation k (x - 1) < 1) :
    U1 P (x : Qb) := by
  obtain ⟨a, b, hab⟩ := (placeUnderMaximalIdeal₃ k P).exists_primeCompl_mul_eq_of_integer (K := k) _ hc.le
  have hb : (b : 𝓞 k) ∉ (placeUnderMaximalIdeal₃ k P).asIdeal := b.2
  have ha : a ∈ (placeUnderMaximalIdeal₃ k P).asIdeal := by
    rw [← (placeUnderMaximalIdeal₃ k P).valuation_lt_one_iff_mem (K := k)]
    have h1 := ((placeUnderMaximalIdeal₃ k P).valuation_eq_one_iff_notMem (K := k)).2 hb
    have h2 := congrArg ((placeUnderMaximalIdeal₃ k P).valuation k) hab
    rw [map_mul] at h2
    change _ * (placeUnderMaximalIdeal₃ k P).valuation k (b : 𝓞 k) = (placeUnderMaximalIdeal₃ k P).valuation k a at h2
    rw [← h2, h1, mul_one]; exact hc
  refine ⟨algebraMap (𝓞 k) Zb a, algebraMap (𝓞 k) Zb b, ha, hb, ?_⟩
  have := congrArg (fun x : k => (x : Qb)) hab
  push_cast at this
  rw [mul_comm]
  exact this

theorem U1.root {r : ℕ} (hr : (r : Zb) ∉ P) {x : Qb} (hx : U1 P (x ^ r)) :
    ∃ e : Zb, e ^ r = 1 ∧ U1 P (x / algebraMap Zb Qb e) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨n, d, hn, hd, h⟩ := hx
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hY : (algebraMap Zb Qb d * x) ^ s.succ = algebraMap Zb Qb (d ^ s.succ + d ^ s * n) := by
    simp only [map_add, map_mul, map_pow, mul_pow]
    have hD : algebraMap Zb Qb d ^ s.succ = algebraMap Zb Qb d ^ s * algebraMap Zb Qb d := pow_succ _ _
    linear_combination (x ^ s.succ - 1) * hD + algebraMap Zb Qb d ^ s * h
  have hint : IsIntegral ℤ (algebraMap Zb Qb d * x) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (hY ▸ (d ^ s.succ + d ^ s * n).2)
  let Y : Zb := ⟨_, hint⟩
  have hYv : algebraMap Zb Qb Y = algebraMap Zb Qb d * x := rfl
  have hY' : Y ^ s.succ = d ^ s.succ + d ^ s * n := NumberField.RingOfIntegers.ext hY
  have : NeZero s.succ := ⟨hr0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb s.succ
  have hζ' := hζ.toInteger_isPrimitiveRoot
  have hp := hζ'.pow_sub_pow_eq_prod_sub_mul Y d (Nat.pos_of_ne_zero hr0)
  have hm : Y ^ s.succ - d ^ s.succ ∈ P := by rw [hY', add_sub_cancel_left]; exact P.mul_mem_left _ hn
  rw [hp, Ideal.IsPrime.prod_mem_iff] at hm
  obtain ⟨e, he, hm⟩ := hm
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hr0)] at he
  refine ⟨e, he, (Y - e * d) * e ^ s, d, P.mul_mem_right _ hm, hd, ?_⟩
  have he1 : algebraMap Zb Qb e * algebraMap Zb Qb e ^ s = 1 := by
    rw [← map_pow, ← map_mul, ← pow_succ', he, map_one]
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right he1]
  simp only [map_mul, map_sub, map_pow]
  rw [hYv]
  linear_combination algebraMap Zb Qb d * he1

theorem U1.eq_one {r : ℕ} (hr : (r : Zb) ∉ P) {x : Qb} (hx : U1 P x) (h1 : x ^ r = 1) : x = 1 := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨n, d, hn, hd, e⟩ := hx
  have hint : IsIntegral ℤ x := IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (h1 ▸ isIntegral_one)
  let X : Zb := ⟨x, hint⟩
  have hXv : algebraMap Zb Qb X = x := rfl
  have hX : X ^ r = 1 ^ r := NumberField.RingOfIntegers.ext (by
    rw [one_pow]; change algebraMap Zb Qb (X ^ r) = algebraMap Zb Qb 1
    rw [map_pow, hXv, h1, map_one])
  have hm : d * (X - 1) ∈ P := by
    have : d * (X - 1) = n := NumberField.RingOfIntegers.ext (by
      change algebraMap Zb Qb _ = algebraMap Zb Qb n
      rw [map_mul, map_sub, map_one, hXv, e])
    rwa [this]
  have hd1 : X - 1 ∈ P := (hP.isPrime.mem_or_mem hm).resolve_left hd
  have h2 := kummer_eq (P := P) hr (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) hX hd1
  rw [← hXv, h2, map_one]

theorem key {k : Fld} [NumberField k] {r : ℕ} (hr : (r : Zb) ∉ P) {A B : k}
    (hA : (placeUnderMaximalIdeal₃ k P).valuation k (A - 1) < 1) (hB : (placeUnderMaximalIdeal₃ k P).valuation k (B - 1) < 1) {α : Qb}
    (hα : α ^ r = A) (h0 : α ≠ 0) {g : G} (hD : g ∈ Dec P) (hμ : ∀ z : Qb, z ^ r = 1 → g z = z)
    (h1 : (g α / α * B) ^ r = 1) : g α / α * B = 1 := by
  refine U1.eq_one hr ?_ h1
  obtain ⟨e, he, hx⟩ := U1.root (x := α) hr (hα ▸ U1.of_val hA)
  have he' : (algebraMap Zb Qb e) ^ r = 1 := by rw [← map_pow, he, map_one]
  have e0 : algebraMap Zb Qb e ≠ 0 := by
    intro h
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    rw [h, zero_pow hr0] at he'
    exact zero_ne_one he'
  have h3 := ((hx.smul hD).mul (hx.inv (div_ne_zero h0 e0))).mul (U1.of_val hB)
  convert h3 using 2
  rw [map_div₀, hμ _ he']
  field_simp

end OneUnitsKummerFrobenius
end FramedDeformation.GreenbergWiles₄
end
end
section

namespace FramedDeformation.ElementaryAbelianNormalSubgroup

variable {Q : Type} [Group Q]

def cenSub (N : Subgroup Q) : Subgroup Q where
  carrier := {v | v ∈ N ∧ ∀ w ∈ N, v * w = w * v}
  one_mem' := ⟨N.one_mem, fun w _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨N.mul_mem ha hb, fun w hw => ?_⟩
    rw [mul_assoc, hb' w hw, ← mul_assoc, ha' w hw, mul_assoc]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨N.inv_mem ha, fun w hw => ?_⟩
    have := ha' w hw
    calc a⁻¹ * w = a⁻¹ * (w * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * w) * a⁻¹ := by rw [this]
      _ = w * a⁻¹ := by group

theorem cenSub_normal (N : Subgroup Q) (hN : N.Normal) : (cenSub N).Normal := by
  constructor
  rintro v ⟨hv, hv'⟩ g
  refine ⟨hN.conj_mem v hv g, fun w hw => ?_⟩
  have hw' : g⁻¹ * w * g ∈ N := by
    have := hN.conj_mem w hw g⁻¹
    simpa using this
  have := hv' _ hw'
  calc g * v * g⁻¹ * w = g * (v * (g⁻¹ * w * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * w * g) * v) * g⁻¹ := by rw [this]
    _ = w * (g * v * g⁻¹) := by group

def expSub (N : Subgroup Q) (p : ℕ) (hc : ∀ v ∈ N, ∀ w ∈ N, v * w = w * v) : Subgroup Q where
  carrier := {v | v ∈ N ∧ v ^ p = 1}
  one_mem' := ⟨N.one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨N.mul_mem ha hb, ?_⟩
    rw [(Commute.mul_pow (hc a ha b hb) p), ha', hb', one_mul]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨N.inv_mem ha, by rw [inv_pow, ha', inv_one]⟩

theorem expSub_normal (N : Subgroup Q) (hN : N.Normal) (p : ℕ) (hc : ∀ v ∈ N, ∀ w ∈ N, v * w = w * v) :
    (expSub N p hc).Normal := by
  constructor
  rintro v ⟨hv, hv'⟩ g
  refine ⟨hN.conj_mem v hv g, ?_⟩
  rw [conj_pow, hv', mul_one, mul_inv_cancel]

theorem elem [Finite Q] (p : ℕ) (N : Subgroup Q) (hp : p.Prime) (hN : N.Normal)
    (hpg : IsPGroup p N) (hmin : ∀ W : Subgroup Q, W.Normal → W ≤ N → W = ⊥ ∨ W = N) :
    (∀ v ∈ N, v ^ p = 1) ∧ ∀ v ∈ N, ∀ w ∈ N, v * w = w * v := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hnt : Nontrivial N
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h1 : ∀ v ∈ N, v = 1 := fun v hv => by
      have := Subsingleton.elim (⟨v, hv⟩ : N) 1
      simpa using congrArg Subtype.val this
    exact ⟨fun v hv => by rw [h1 v hv, one_pow], fun v hv w hw => by rw [h1 v hv, h1 w hw]⟩
  have hcom : ∀ v ∈ N, ∀ w ∈ N, v * w = w * v := by
    have := hpg.center_nontrivial
    obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center N)
    have hzC : (z : Q) ∈ cenSub N := by
      refine ⟨z.2, fun w hw => ?_⟩
      have := (Subgroup.mem_center_iff.mp hz) ⟨w, hw⟩
      exact (congrArg Subtype.val this).symm
    have hz1' : (z : Q) ≠ 1 := by
      intro h; apply hz1; ext; simpa using h
    rcases hmin (cenSub N) (cenSub_normal N hN) (fun v hv => hv.1) with h | h
    · exact absurd ((Subgroup.mem_bot).mp (h ▸ hzC)) hz1'
    · intro v hv w hw
      have hv' : v ∈ cenSub N := by rw [h]; exact hv
      exact hv'.2 w hw
  refine ⟨?_, hcom⟩
  obtain ⟨n, hn0, hcard⟩ := hpg.nontrivial_iff_card.mp hnt
  have hdvd : p ∣ Nat.card N := by rw [hcard]; exact dvd_pow_self p (Nat.pos_iff_ne_zero.mp hn0)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hxE : ((x : N) : Q) ∈ expSub N p hcom := by
    refine ⟨x.2, ?_⟩
    have := pow_orderOf_eq_one x
    rw [hx] at this
    simpa using congrArg Subtype.val this
  have hx1 : ((x : N) : Q) ≠ 1 := by
    intro h
    have : x = 1 := by ext; simpa using h
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  rcases hmin (expSub N p hcom) (expSub_normal N hN p hcom) (fun v hv => hv.1) with h | h
  · exact absurd ((Subgroup.mem_bot).mp (h ▸ hxE)) hx1
  · intro v hv
    have hv' : v ∈ expSub N p hcom := by rw [h]; exact hv
    exact hv'.2

end FramedDeformation.ElementaryAbelianNormalSubgroup
end
section

open scoped Classical
open CharactersWithLocalConditions

noncomputable section
namespace FramedDeformation.CosetRepresentativeConj

variable (H L : Subgroup G)

def rep (q : ↥H ⧸ L.subgroupOf H) : G :=
  if ((Quotient.out q : H) : G) ∈ L then 1 else ((Quotient.out q : H) : G)

variable {H L}

lemma rep_mem (q : ↥H ⧸ L.subgroupOf H) : rep H L q ∈ H := by
  unfold rep; split_ifs
  · exact H.one_mem
  · exact (Quotient.out q).2

lemma mk_rep (q : ↥H ⧸ L.subgroupOf H) :
    (QuotientGroup.mk (⟨rep H L q, rep_mem q⟩ : H) : ↥H ⧸ L.subgroupOf H) = q := by
  conv_rhs => rw [← Quotient.out_eq q]
  change _ = (QuotientGroup.mk (Quotient.out q) : ↥H ⧸ L.subgroupOf H)
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  unfold rep; split_ifs with h
  · simpa using h
  · simp

lemma rep_inv_mul (x : H) : (rep H L (QuotientGroup.mk x))⁻¹ * (x : G) ∈ L := by
  have h := mk_rep (H := H) (L := L) (QuotientGroup.mk x)
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  simpa using h

lemma rep_of_mem (x : H) (hx : (x : G) ∈ L) : rep H L (QuotientGroup.mk x) = 1 := by
  have h := rep_inv_mul (L := L) x
  have h2 : (rep H L (QuotientGroup.mk x))⁻¹ ∈ L := by
    simpa using L.mul_mem h (L.inv_mem hx)
  unfold rep at h2 ⊢
  by_cases h' : ((Quotient.out (QuotientGroup.mk x : ↥H ⧸ L.subgroupOf H) : H) : G) ∈ L
  · rw [if_pos h']
  · rw [if_neg h'] at h2; exact absurd (by simpa using L.inv_mem h2) h'

lemma rep_act (g : H) (q : ↥H ⧸ L.subgroupOf H) :
    (rep H L (g • q))⁻¹ * ((g : G) * rep H L q) ∈ L := by
  have h := rep_inv_mul (L := L) (g * ⟨rep H L q, rep_mem q⟩)
  have e : (QuotientGroup.mk (g * ⟨rep H L q, rep_mem q⟩) : ↥H ⧸ L.subgroupOf H) = g • q := by
    conv_rhs => rw [← mk_rep q]
    rfl
  rw [e] at h
  simpa using h

lemma rep_one : rep H L (QuotientGroup.mk 1) = 1 := rep_of_mem 1 L.one_mem

instance vComm {Γ : Type} [Group Γ] (V : Subgroup Γ) [IsMulCommutative V] : CommGroup V :=
  { (inferInstance : Group V) with mul_comm := isMulCommutative_iff.1 inferInstance }

def cj {Γ : Type} [Group Γ] {V : Subgroup Γ} (hN : V.Normal) (γ : Γ) : V →* V where
  toFun v := ⟨γ * v * γ⁻¹, hN.conj_mem _ v.2 γ⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp only [Subgroup.coe_mul]; group

lemma coe_normalConj {Γ : Type} [Group Γ] {V : Subgroup Γ} (hN : V.Normal) (γ : Γ) (v : V) :
    ((cj hN γ v : V) : Γ) = γ * v * γ⁻¹ := rfl

lemma coe_normalConj_mul {Γ : Type} [Group Γ] {V : Subgroup Γ} (hN : V.Normal) (γ : Γ) (v : V) :
    ((cj hN γ v : V) : Γ) * γ = γ * v := by
  rw [coe_normalConj]; group

end FramedDeformation.CosetRepresentativeConj
end
end
section

open scoped Classical
open CharactersWithLocalConditions FramedDeformation.CosetRepresentativeConj

noncomputable section
namespace FramedDeformation.GaschutzTwist

variable {H L : Subgroup G} [Fintype (↥H ⧸ L.subgroupOf H)]
  {Γ : Type} [Group Γ] {V : Subgroup Γ} [IsMulCommutative V]

def fc (s : G → Γ) (g h : G) : Γ := s g * s h * (s (g * h))⁻¹

def fv (V : Subgroup Γ) (s : G → Γ) (g h : G) : V := if hm : fc s g h ∈ V then ⟨_, hm⟩ else 1

lemma coe_factorSetIn {s : G → Γ} {g h : G} (hm : fc s g h ∈ V) : ((fv V s g h : V) : Γ) = fc s g h := by
  unfold fv; rw [dif_pos hm]

variable (H L V) in
def av (s : G → Γ) (g : G) : V := ∏ q : ↥H ⧸ L.subgroupOf H, fv V s g (rep H L q)

lemma factorSet_mul_right {s ψ : G → Γ} (hs : ∀ x ∈ H, ∀ u ∈ L, s (x * u) = s x * ψ u) {g h u : G}
    (hg : g ∈ H) (hh : h ∈ H) (hu : u ∈ L) : fc s g (h * u) = fc s g h := by
  unfold fc; rw [← mul_assoc, hs _ (H.mul_mem hg hh) _ hu, hs _ hh _ hu]; group

lemma fc_nonabelian_cocycle_identity (s : G → Γ) (g h k : G) :
    s g * fc s h k * (s g)⁻¹ * fc s g (h * k) = fc s g h * fc s (g * h) k := by
  unfold fc; rw [mul_assoc g h k]; group

lemma prod_factorSet_mul_rep_eq_average {s ψ : G → Γ} (hs : ∀ x ∈ H, ∀ u ∈ L, s (x * u) = s x * ψ u) {g h : G}
    (hg : g ∈ H) (hh : h ∈ H) :
    ∏ q : ↥H ⧸ L.subgroupOf H, fv V s g (h * rep H L q) = av H L V s g := by
  have e : ∀ q : ↥H ⧸ L.subgroupOf H,
      fv V s g (h * rep H L q) = fv V s g (rep H L ((⟨h, hh⟩ : H) • q)) := by
    intro q
    have hu := rep_act (L := L) (⟨h, hh⟩ : H) q
    have : h * rep H L q = rep H L ((⟨h, hh⟩ : H) • q) *
        ((rep H L ((⟨h, hh⟩ : H) • q))⁻¹ * (h * rep H L q)) := by group
    unfold fv; rw [this, factorSet_mul_right hs hg (rep_mem _) hu]
  rw [Finset.prod_congr rfl (fun q _ => e q)]
  exact Equiv.prod_comp (MulAction.toPerm (⟨h, hh⟩ : H)) (fun q => fv V s g (rep H L q))

lemma key {s ψ : G → Γ} (hN : V.Normal) (hs : ∀ x ∈ H, ∀ u ∈ L, s (x * u) = s x * ψ u)
    (hf : ∀ g ∈ H, ∀ h ∈ H, fc s g h ∈ V) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    fv V s g h ^ Fintype.card (↥H ⧸ L.subgroupOf H) =
      cj hN (s g) (av H L V s h) * av H L V s g * (av H L V s (g * h))⁻¹ := by
  have e : ∀ q : ↥H ⧸ L.subgroupOf H, cj hN (s g) (fv V s h (rep H L q)) * fv V s g (h * rep H L q)
      = fv V s g h * fv V s (g * h) (rep H L q) := by
    intro q
    have hk := rep_mem (L := L) q
    ext
    simp only [Subgroup.coe_mul, coe_normalConj]
    rw [coe_factorSetIn (hf _ hh _ hk), coe_factorSetIn (hf _ hg _ (H.mul_mem hh hk)), coe_factorSetIn (hf _ hg _ hh),
      coe_factorSetIn (hf _ (H.mul_mem hg hh) _ hk)]
    exact fc_nonabelian_cocycle_identity s g h (rep H L q)
  have := Finset.prod_congr rfl (fun q (_ : q ∈ Finset.univ) => e q)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod, prod_factorSet_mul_rep_eq_average hs hg hh,
    Finset.prod_const, Finset.card_univ] at this
  unfold av at this ⊢
  rw [this, mul_inv_cancel_right]

variable (H L V) in
def tw (m : ℕ) (s : G → Γ) (g : G) : Γ := ((av H L V s g ^ m)⁻¹ : V) * s g

lemma tw_hom {s ψ : G → Γ} {p m : ℕ} (hN : V.Normal) (hs : ∀ x ∈ H, ∀ u ∈ L, s (x * u) = s x * ψ u)
    (hf : ∀ g ∈ H, ∀ h ∈ H, fc s g h ∈ V) (hp : ∀ v ∈ V, v ^ p = 1)
    (hm : Fintype.card (↥H ⧸ L.subgroupOf H) * m % p = 1) : ∀ g ∈ H, ∀ h ∈ H, tw H L V m s (g * h) = tw H L V m s g * tw H L V m s h := by
  intro g hg h hh
  unfold tw; symm
  set F := fv V s g h
  have hp' : F ^ p = 1 := Subtype.ext (by simpa using hp _ F.2)
  have hF : F ^ (Fintype.card (↥H ⧸ L.subgroupOf H) * m) = F := by
    rw [← Nat.div_add_mod (Fintype.card (↥H ⧸ L.subgroupOf H) * m) p, hm, pow_add, pow_mul, hp',
      one_pow, one_mul, pow_one]
  have vid : (av H L V s g ^ m)⁻¹ * cj hN (s g) ((av H L V s h ^ m)⁻¹) * F =
      (av H L V s (g * h) ^ m)⁻¹ := by
    rw [map_inv, map_pow, ← hF, pow_mul, key hN hs hf hg hh, mul_pow, mul_pow, inv_pow]
    group
  have e1 : s g * (((av H L V s h ^ m)⁻¹ : V) : Γ) =
      ((cj hN (s g) ((av H L V s h ^ m)⁻¹) : V) : Γ) * s g := (coe_normalConj_mul hN _ _).symm
  have e2 : s g * s h = (F : Γ) * s (g * h) := by
    rw [coe_factorSetIn (hf _ hg _ hh)]; unfold fc; group
  rw [← vid]
  simp only [Subgroup.coe_mul]
  calc (((av H L V s g ^ m)⁻¹ : V) : Γ) * s g * ((((av H L V s h ^ m)⁻¹ : V) : Γ) * s h)
      = (((av H L V s g ^ m)⁻¹ : V) : Γ) * (s g * (((av H L V s h ^ m)⁻¹ : V) : Γ)) * s h := by
        simp only [mul_assoc]
    _ = _ := by rw [e1]; simp only [mul_assoc]; rw [e2]

end FramedDeformation.GaschutzTwist
end
end
section

open scoped Classical
open CharactersWithLocalConditions FramedDeformation.CosetRepresentativeConj

noncomputable section
namespace FramedDeformation.CorestrictionProduct

variable {H L : Subgroup G} [Fintype (↥H ⧸ L.subgroupOf H)]
  {Γ : Type} [Group Γ] {V : Subgroup Γ} [IsMulCommutative V] {p : ℕ}

def np (nu : V) (a : Multiplicative (ZMod p)) : V := nu ^ (Multiplicative.toAdd a).val

lemma zmodPow_mul [NeZero p] {nu : V} (hnu : nu ^ p = 1) (a b : Multiplicative (ZMod p)) :
    np nu (a * b) = np nu a * np nu b := by
  unfold np
  rw [toAdd_mul, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) p,
    pow_add, pow_mul, hnu, one_pow, one_mul]

lemma zmodPow_one {nu : V} : np nu (1 : Multiplicative (ZMod p)) = 1 := by
  unfold np; simp

lemma normalConj_normalConj (hN : V.Normal) (a b : Γ) (v : V) : cj hN a (cj hN b v) = cj hN (a * b) v := by
  ext; simp only [coe_normalConj]; group

lemma normalConj_mul (hN : V.Normal) (a b : Γ) (v : V) : cj hN (a * b) v = cj hN a (cj hN b v) :=
  (normalConj_normalConj hN a b v).symm

lemma normalConj_zmodPow_of_commute (hN : V.Normal) {a : Γ} {nu : V} (h : a * nu = nu * a) (k : Multiplicative (ZMod p)) :
    cj hN a (np nu k) = np nu k := by
  ext
  have hc : Commute a ((np nu k : V) : Γ) := by
    unfold np; rw [SubmonoidClass.coe_pow]; exact Commute.pow_right h _
  rw [coe_normalConj, hc.eq, mul_inv_cancel_right]

variable (hN : V.Normal) (ψ : G → Γ) (χ : G → Multiplicative (ZMod p)) (nu : V)

variable (H L) in
def term (g : H) (q : ↥H ⧸ L.subgroupOf H) : V :=
  cj hN (ψ (rep H L (g • q))) (np nu (χ ((rep H L (g • q))⁻¹ * ((g : G) * rep H L q))))

variable (H L) in
def xv (g : H) : V := ∏ q : ↥H ⧸ L.subgroupOf H, term H L hN ψ χ nu g q

variable {hN ψ χ nu}

lemma term_mul [NeZero p] (hLH : L ≤ H) (hψ : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b)
    (hχ : ∀ a ∈ L, ∀ b ∈ L, χ (a * b) = χ a * χ b) (hnu : nu ^ p = 1)
    (hc : ∀ a ∈ L, ψ a * nu = nu * ψ a) (g h : H) (q : ↥H ⧸ L.subgroupOf H) :
    term H L hN ψ χ nu (g * h) q =
      term H L hN ψ χ nu g (h • q) * cj hN (ψ g) (term H L hN ψ χ nu h q) := by
  have ug := rep_act (L := L) g (h • q)
  have uh := rep_act (L := L) h q
  have e1 : ψ g * ψ (rep H L (h • q)) = ψ (rep H L (g • h • q)) *
      ψ ((rep H L (g • h • q))⁻¹ * (g * rep H L (h • q))) := by
    rw [← hψ _ g.2 _ (rep_mem _), ← hψ _ (rep_mem _) _ (hLH ug)]; congr 1; group
  have e2 : (rep H L (g • h • q))⁻¹ * (((g * h : H) : G) * rep H L q) =
      (rep H L (g • h • q))⁻¹ * (g * rep H L (h • q)) * ((rep H L (h • q))⁻¹ * (h * rep H L q)) := by
    simp only [Subgroup.coe_mul]; group
  unfold term
  rw [normalConj_normalConj, e1, normalConj_mul, normalConj_zmodPow_of_commute hN (hc _ ug), ← map_mul, ← zmodPow_mul hnu, ← hχ _ ug _ uh, mul_smul, e2]

lemma xv_mul_eq_mul_cj [NeZero p] (hLH : L ≤ H) (hψ : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b)
    (hχ : ∀ a ∈ L, ∀ b ∈ L, χ (a * b) = χ a * χ b) (hnu : nu ^ p = 1)
    (hc : ∀ a ∈ L, ψ a * nu = nu * ψ a) (g h : H) :
    xv H L hN ψ χ nu (g * h) = xv H L hN ψ χ nu g * cj hN (ψ g) (xv H L hN ψ χ nu h) := by
  unfold xv
  rw [Finset.prod_congr rfl (fun q _ => term_mul hLH hψ hχ hnu hc g h q), Finset.prod_mul_distrib,
    map_prod]
  congr 1
  exact Equiv.prod_comp (MulAction.toPerm h) (fun q => term H L hN ψ χ nu g q)

end FramedDeformation.CorestrictionProduct
end
end
section

open scoped Classical
open CharactersWithLocalConditions FramedDeformation.CosetRepresentativeConj FramedDeformation.CorestrictionProduct

noncomputable section
namespace FramedDeformation.CorestrictionFixedTerms

lemma pair_prod {Q A : Type} [Fintype Q] [LinearOrder Q] [CommGroup A] (τ : Q → Q)
    (hτ : ∀ q, τ (τ q) = q) (f : Q → A) (φ : A →* A)
    (h : ∀ q, τ q ≠ q → f q = (φ (f (τ q)))⁻¹) :
    ∏ q, f q = (∏ q, if τ q = q then f q else 1) *
      φ (∏ q, if q < τ q then (f (τ q))⁻¹ else 1) * (∏ q, if q < τ q then (f (τ q))⁻¹ else 1)⁻¹ := by
  have pt : ∀ q, f q = (if τ q = q then f q else 1) *
      ((if q < τ q then f q else 1) * (if τ q < q then f q else 1)) := by
    intro q
    by_cases e : τ q = q
    · rw [if_pos e, if_neg (by rw [e]; exact lt_irrefl q), if_neg (by rw [e]; exact lt_irrefl q)]
      simp
    · rw [if_neg e]
      rcases lt_or_gt_of_ne e with h1 | h1
      · rw [if_neg (not_lt.2 h1.le), if_pos h1]; simp
      · rw [if_pos h1, if_neg (not_lt.2 h1.le)]; simp
  have r1 : ∏ q, (if τ q < q then f q else 1) = ∏ q, (if q < τ q then f (τ q) else 1) := by
    rw [← Equiv.prod_comp (Function.Involutive.toPerm τ hτ)]
    apply Finset.prod_congr rfl
    intro q _
    show (if τ (τ q) < τ q then f (τ q) else 1) = _
    rw [hτ]
  have r2 : ∏ q, (if q < τ q then f q else 1) = φ (∏ q, if q < τ q then (f (τ q))⁻¹ else 1) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro q _
    split_ifs with h1
    · rw [h q (ne_of_gt h1), map_inv]
    · rw [map_one]
  have r3 : ∏ q, (if q < τ q then f (τ q) else 1) =
      (∏ q, if q < τ q then (f (τ q))⁻¹ else 1)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro q _
    split_ifs <;> simp
  conv_lhs => rw [Finset.prod_congr rfl (fun q _ => pt q)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, r1, r2, r3, mul_assoc]

variable {H L : Subgroup G}

lemma smul_fix (g : H) (q : ↥H ⧸ L.subgroupOf H) (h : (rep H L q)⁻¹ * ((g : G) * rep H L q) ∈ L) :
    g • q = q := by
  have e : (QuotientGroup.mk (g * ⟨rep H L q, rep_mem q⟩) : ↥H ⧸ L.subgroupOf H) =
      QuotientGroup.mk ⟨rep H L q, rep_mem q⟩ := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using L.inv_mem h
  calc g • q = g • (QuotientGroup.mk ⟨rep H L q, rep_mem q⟩ : ↥H ⧸ L.subgroupOf H) := by
        rw [mk_rep]
    _ = QuotientGroup.mk (g * ⟨rep H L q, rep_mem q⟩) := rfl
    _ = q := by rw [e, mk_rep]

lemma rep_L (q : ↥H ⧸ L.subgroupOf H) (h : rep H L q ∈ L) : q = QuotientGroup.mk 1 := by
  rw [← mk_rep q, QuotientGroup.eq]
  simpa [Subgroup.mem_subgroupOf] using h

lemma hom_inv {M : Type} [Group M] {K : Subgroup G} {r : G → M}
    (h : ∀ a ∈ K, ∀ b ∈ K, r (a * b) = r a * r b) {g : G} (hg : g ∈ K) : r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := by have := h 1 K.one_mem 1 K.one_mem; simpa using this
  have := h g⁻¹ (K.inv_mem hg) g hg
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

variable [Fintype (↥H ⧸ L.subgroupOf H)] {Γ : Type} [Group Γ] {V : Subgroup Γ} [IsMulCommutative V]
  {p : ℕ} {hN : V.Normal} {ψ : G → Γ} {χ : G → Multiplicative (ZMod p)} {nu : V}

lemma zmodPow_inv [NeZero p] (hnu : nu ^ p = 1) (a : Multiplicative (ZMod p)) :
    np nu a⁻¹ = (np nu a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← zmodPow_mul hnu, inv_mul_cancel, zmodPow_one])

lemma term_inv [NeZero p] (hLH : L ≤ H) (hψ : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b)
    (hχ : ∀ a ∈ L, ∀ b ∈ L, χ (a * b) = χ a * χ b) (hnu : nu ^ p = 1)
    (hc : ∀ a ∈ L, ψ a * nu = nu * ψ a) (c : H) (hcc : (c : G) * c = 1) (q : ↥H ⧸ L.subgroupOf H) :
    term H L hN ψ χ nu c q = (cj hN (ψ c) (term H L hN ψ χ nu c (c • q)))⁻¹ := by
  have hcq : c • c • q = q := by rw [smul_smul, show c * c = 1 from Subtype.ext hcc, one_smul]
  have u := rep_act (L := L) c q
  have e1 : ψ c * ψ (rep H L q) = ψ (rep H L (c • q)) *
      ψ ((rep H L (c • q))⁻¹ * (c * rep H L q)) := by
    rw [← hψ _ c.2 _ (rep_mem _), ← hψ _ (rep_mem _) _ (hLH u)]; congr 1; group
  have e2 : (rep H L q)⁻¹ * ((c : G) * rep H L (c • q)) =
      ((rep H L (c • q))⁻¹ * (c * rep H L q))⁻¹ := by
    have hci : (c : G)⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
    conv_lhs => rw [← hci]
    group
  unfold term
  rw [hcq, normalConj_normalConj, e1, normalConj_mul, normalConj_zmodPow_of_commute hN (hc _ u), e2, hom_inv hχ u, zmodPow_inv hnu, map_inv,
    inv_inv]

lemma term_fixed (c : H) (q : ↥H ⧸ L.subgroupOf H) (hf : c • q = q) :
    term H L hN ψ χ nu c q =
      cj hN (ψ (rep H L q)) (np nu (χ ((rep H L q)⁻¹ * ((c : G) * rep H L q)))) := by
  unfold term; rw [hf]

end FramedDeformation.CorestrictionFixedTerms
end
end
section

namespace FramedDeformation.CongruenceLevelEstimate
variable {K 𝓡 F : Type} [Group K] [Ring 𝓡] [NormedField F] [IsUltrametricDist F]
def Lev (l : ℕ) (A : K →* 𝓡) (n : ℕ) (g : K) : Prop := ∃ y, A g = 1 + (l : 𝓡) ^ n * y
theorem lev_anti {l : ℕ} {A : K →* 𝓡} {n n' : ℕ} (h : n ≤ n') {g : K} (hg : Lev l A n' g) : Lev l A n g := by
  obtain ⟨y, hy⟩ := hg
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(l : 𝓡) ^ d * y, by rw [hy, pow_add, mul_assoc]⟩
theorem pow_exp (c y : 𝓡) (hc : ∀ z, c * z = z * c) (j : ℕ) :
    ∃ w, (1 + c * y) ^ j = 1 + (j : 𝓡) * (c * y) + c * c * w := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + (j : 𝓡) * (y * y) + w * (c * y), ?_⟩
    have e1 : (j : 𝓡) * (c * y) * (c * y) = c * c * ((j : 𝓡) * (y * y)) := by
      have : c * y * (c * y) = c * c * (y * y) := by
        rw [mul_assoc c y, ← mul_assoc y c, ← hc y, mul_assoc c y, ← mul_assoc]
      rw [mul_assoc, this, ← mul_assoc, (Nat.cast_commute j (c * c)).eq, mul_assoc]
    rw [pow_succ, hw, Nat.cast_succ]
    simp only [mul_add, add_mul, mul_one, one_mul, e1, mul_assoc]
    abel
theorem step {l : ℕ} (A : K →* 𝓡) (S : Set 𝓡) (fin : S.Finite) (hS : ∀ x, ∃ s ∈ S, ∃ z, x = s + (l : 𝓡) * z) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ g, Lev l A (n + 1) g → ∃ d g', Lev l A n d ∧ Lev l A (n + 2) g' ∧ g = d ^ l * g' := by
  have cen : ∀ (n : ℕ) z, (l : 𝓡) ^ n * z = z * (l : 𝓡) ^ n := fun n z => ((Nat.cast_commute l z).pow_left n).eq
  let I : ℕ → Set 𝓡 := fun n => {s | s ∈ S ∧ ∃ g z, A g = 1 + (l : 𝓡) ^ (n + 2) * (s + l * z)}
  have pw : ∀ n g y, A g = 1 + (l : 𝓡) ^ (n + 2) * y → ∃ w, A (g ^ l) = 1 + (l : 𝓡) ^ (n + 3) * (y + l * w) :=
    fun n g y h => by
      obtain ⟨w, hw⟩ := pow_exp ((l : 𝓡) ^ (n + 2)) y (cen _) l
      refine ⟨(l : 𝓡) ^ n * w, ?_⟩
      rw [map_pow, h, hw, mul_add, add_assoc, ← mul_assoc (l : 𝓡), ← pow_succ', ← pow_add, ← mul_assoc,
        ← mul_assoc, ← pow_succ, ← pow_add]
      congr 4; omega
  have mono : Monotone I := monotone_nat_of_le_succ fun n s ⟨h1, g, z, h⟩ => by
    obtain ⟨w, hw⟩ := pw n g _ h
    exact ⟨h1, g ^ l, z + w, by rw [hw, mul_add (l : 𝓡) z, add_assoc]⟩
  have bd : ∀ n, (I n).ncard ≤ S.ncard := fun n => Set.ncard_le_ncard (fun _ h => h.1) fin
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, (I n).ncard ≤ (I n₀).ncard := by
    obtain ⟨_, ⟨n₀, rfl⟩, h⟩ := ((Set.finite_Iic S.ncard).subset
      (show (Set.range fun n => (I n).ncard) ⊆ _ by rintro _ ⟨n, rfl⟩; exact bd n)).exists_maximal
      (Set.range_nonempty _)
    exact ⟨n₀, fun n => by by_contra c; exact c (h ⟨n, rfl⟩ (not_le.1 c).le)⟩
  refine ⟨n₀ + 2, fun n hn g ⟨y, hy⟩ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e : I k = I (k + 1) := Set.eq_of_subset_of_ncard_le (mono (Nat.le_succ k))
    ((hn₀ _).trans (Set.ncard_le_ncard (mono (by omega)) (fin.subset fun _ h => h.1)))
    (fin.subset fun _ h => h.1)
  obtain ⟨s, hs, z, rfl⟩ := hS y
  have : s ∈ I k := e ▸ ⟨hs, g, z, hy⟩
  obtain ⟨-, d, z', hd⟩ := this
  obtain ⟨w, hw⟩ := pw k d _ hd
  refine ⟨d, (d ^ l)⁻¹ * g, ⟨_, hd⟩, ⟨A (d ^ l)⁻¹ * (z - z' - w), ?_⟩, by group⟩
  have e2 : A g = A (d ^ l) + (l : 𝓡) ^ (k + 2 + 2) * (z - z' - w) := by
    rw [hy, hw, pow_succ (l : 𝓡) (k + 2 + 1)]
    simp only [mul_add, mul_sub, mul_assoc]
    abel
  rw [map_mul, e2, mul_add, ← map_mul, inv_mul_cancel, map_one, ← mul_assoc, ← cen, mul_assoc]
theorem nrm_pow {l : ℕ} {u : F} {t : ℝ} (h : ‖u - 1‖ ≤ t) (ht : t ≤ ‖(l : F)‖) : ‖u ^ l - 1‖ ≤ ‖(l : F)‖ * t := by
  have t0 : 0 ≤ t := (norm_nonneg _).trans h
  have l1 : ‖(l : F)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one F l
  have u1 : ‖u‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (u - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (h.trans (ht.trans l1)) le_rfl)
  have : ∀ j : ℕ, ‖u ^ j - 1 - j * (u - 1)‖ ≤ ‖(l : F)‖ * t := fun j => by
    induction j with
    | zero => simpa using mul_nonneg (norm_nonneg _) t0
    | succ j ih =>
      have e : u ^ (j + 1) - 1 - ((j + 1 : ℕ) : F) * (u - 1) =
          u * (u ^ j - 1 - j * (u - 1)) + j * ((u - 1) * (u - 1)) := by push_cast; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) u1).trans ih
      · rw [norm_mul, norm_mul]
        exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one F j)).trans
          (mul_le_mul (h.trans ht) h (norm_nonneg _) (norm_nonneg _))
  have e : u ^ l - 1 = (u ^ l - 1 - l * (u - 1)) + l * (u - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this l) ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
theorem est {l : ℕ} (A : K →* 𝓡) (χ : K →* F) (S : Set 𝓡) (fin : S.Finite)
    (hS : ∀ x, ∃ s ∈ S, ∃ z, x = s + (l : 𝓡) * z) (l0 : (l : F) ≠ 0) (hχ : ∀ g, ‖χ g‖ ≤ 1)
    (cpt : ∀ t > (0 : ℝ), ∃ n, ∀ g, Lev l A n g → ‖χ g - 1‖ ≤ t) :
    ∃ n₁, ∀ j g, Lev l A (n₁ + j) g → ‖χ g - 1‖ ≤ ‖(l : F)‖ ^ (j + 1) := by
  have lp : 0 < ‖(l : F)‖ := norm_pos_iff.2 l0
  have l1 : ‖(l : F)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one F l
  obtain ⟨n₀, h₀⟩ := step A S fin hS
  obtain ⟨n₁, h₁⟩ := cpt _ lp
  refine ⟨n₀ + n₁, fun j => ?_⟩
  induction j with
  | zero => intro g hg; simpa using h₁ g (lev_anti (by omega) hg)
  | succ j ih =>
    obtain ⟨n₂, h₂⟩ := cpt (‖(l : F)‖ ^ (j + 1 + 1)) (pow_pos lp _)
    have : ∀ i k, n₂ ≤ k + i → n₀ + n₁ + j ≤ k → ∀ g, Lev l A (k + 1) g → ‖χ g - 1‖ ≤ ‖(l : F)‖ ^ (j + 1 + 1) := by
      intro i
      induction i with
      | zero => intro k hk _ g hg; exact h₂ g (lev_anti (by omega) hg)
      | succ i ih' =>
        intro k hk hk' g hg
        obtain ⟨d, g', hd, hg', rfl⟩ := h₀ k (by omega) g hg
        have a1 := nrm_pow (ih d (lev_anti hk' hd)) (pow_le_of_le_one lp.le l1 (Nat.succ_ne_zero j))
        have a2 := ih' (k + 1) (by omega) (by omega) g' hg'
        have e : χ (d ^ l * g') - 1 = (χ d ^ l - 1) * χ g' + (χ g' - 1) := by rw [map_mul, map_pow]; ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ a2)
        rw [norm_mul, pow_succ' _ (j + 1)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hχ _)).trans a1
    exact fun g hg => this n₂ (n₀ + n₁ + j) (by omega) le_rfl g hg
end FramedDeformation.CongruenceLevelEstimate
end
