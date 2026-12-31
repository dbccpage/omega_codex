import Mathlib

noncomputable section
namespace PeriodRingTheory

variable {G C : Type} [Group G] [NormedField C] [IsUltrametricDist C] [CharZero C]
  [MulSemiringAction G C] [IsIsometricSMul G C] {A B J : Subgroup G} {ι κ : Type} [Fintype ι]
  [Fintype κ] {s : ι → G} {t : κ → G} {z : C}

omit [IsUltrametricDist C] [CharZero C] in
theorem norm_act (g : G) (c : C) : ‖g • c‖ = ‖c‖ := by
  simpa using dist_smul g c 0

def IsTr (s : ι → G) (A B : Subgroup G) : Prop :=
  (∀ i, s i ∈ B) ∧ ∀ g ∈ B, ∃! i, (s i)⁻¹ * g ∈ A

theorem IsTr.norm_sum_sub {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (hs : IsTr s A B) (ht : IsTr t A B) {f : G → E} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ g, ∀ h ∈ A, ‖f (g * h) - f g‖ ≤ ε) : ‖∑ i, f (s i) - ∑ k, f (t k)‖ ≤ ε := by
  choose e he hu using fun i => ht.2 _ (hs.1 i)
  have hb : Function.Bijective e := by
    refine ⟨fun i i' h => (hs.2 _ (ht.1 (e i))).unique ?_ ?_, fun k => ?_⟩
    · simpa using A.inv_mem (he i)
    · simpa [h] using A.inv_mem (he i')
    · obtain ⟨i, hi, -⟩ := hs.2 _ (ht.1 k)
      exact ⟨i, (hu i k (by simpa using A.inv_mem hi)).symm⟩
  rw [← hb.sum_comp, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  simpa using hf (t (e i)) _ (he i)

omit [CharZero C] [IsIsometricSMul G C] in
theorem IsTr.sum_eq (hs : IsTr s A B) (ht : IsTr t A B) (hz : ∀ h ∈ A, h • z = z) :
    ∑ i, s i • z = ∑ k, t k • z := by
  have := hs.norm_sum_sub ht (f := (· • z)) le_rfl fun g h hh => by simp [mul_smul, hz h hh]
  rwa [norm_le_zero_iff, sub_eq_zero] at this

omit [Fintype ι] in
theorem IsTr.mul_left (hs : IsTr s A B) {g : G} (hg : g ∈ B) : IsTr (fun i => g * s i) A B :=
  ⟨fun i => B.mul_mem hg (hs.1 i), fun x hx => by
    simpa [mul_assoc] using hs.2 _ (B.mul_mem (B.inv_mem hg) hx)⟩

omit [Fintype ι] [Fintype κ] in
theorem IsTr.prod (hs : IsTr s A B) (ht : IsTr t B J) (h : A ≤ B) (h' : B ≤ J) :
    IsTr (fun x : κ × ι => t x.1 * s x.2) A J := by
  refine ⟨fun x => J.mul_mem (ht.1 _) (h' (hs.1 _)), fun g hg => ?_⟩
  obtain ⟨k, hk, hk'⟩ := ht.2 g hg
  obtain ⟨i, hi, hi'⟩ := hs.2 _ hk
  refine ⟨(k, i), by simpa [mul_assoc] using hi, fun x hx => ?_⟩
  obtain rfl := hk' x.1 (by simpa [mul_assoc] using B.mul_mem (hs.1 x.2) (h hx))
  obtain rfl := hi' x.2 (by simpa [mul_assoc] using hx)
  rfl

theorem exists_isTr [A.FiniteIndex] (h : A ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → G), IsTr s A B := by
  refine ⟨{q : G ⧸ A // q.out ∈ B}, Fintype.ofFinite _, fun q => q.1.out, fun q => q.2,
    fun g hg => ?_⟩
  have h1 : (g : G ⧸ A).out⁻¹ * g ∈ A := QuotientGroup.eq.1 (by simp)
  refine ⟨⟨g, by simpa using B.mul_mem hg (B.inv_mem (h h1))⟩, h1, fun q hq => Subtype.ext ?_⟩
  simpa using QuotientGroup.eq.2 hq

def TrOne (A B : Subgroup G) (z : C) : Prop :=
  (∀ h ∈ A, h • z = z) ∧ ∀ (ι : Type) [Fintype ι] (s : ι → G), IsTr s A B → ∑ i, s i • z = 1

omit [CharZero C] [IsIsometricSMul G C] in
theorem IsTr.trOne (hs : IsTr s A B) (hz : ∀ h ∈ A, h • z = z) (h : ∑ i, s i • z = 1) :
    TrOne A B z := ⟨hz, fun _ _ _ ht => (ht.sum_eq hs hz).trans h⟩

variable (C) in
def trSize (A B : Subgroup G) : ℝ := sInf (norm '' {z : C | TrOne A B z})

omit [IsUltrametricDist C] [CharZero C] [IsIsometricSMul G C] in
theorem TrOne.trSize_le (h : TrOne A B z) : trSize C A B ≤ ‖z‖ :=
  csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩ ⟨z, h, rfl⟩

omit [IsIsometricSMul G C] in
theorem le_trSize [A.FiniteIndex] (h : A ≤ B) {r : ℝ} (hr : ∀ z : C, TrOne A B z → r ≤ ‖z‖) :
    r ≤ trSize C A B := by
  obtain ⟨ι, _, s, hs⟩ := exists_isTr h
  obtain ⟨i, -⟩ := hs.2 1 B.one_mem
  have : (Fintype.card ι : C) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have hf (g : G) : g • (Fintype.card ι : C)⁻¹ = (Fintype.card ι : C)⁻¹ := by
    rw [smul_inv'', ← MulSemiringAction.toRingHom_apply, map_natCast]
  refine le_csInf ⟨_, _, hs.trOne (fun g _ => hf g) (by simp [hf, this]), rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hr x hx

omit [CharZero C] in
theorem TrOne.one_le [A.FiniteIndex] (hz : TrOne A B z) (h : A ≤ B) : 1 ≤ ‖z‖ := by
  obtain ⟨ι, _, s, hs⟩ := exists_isTr h
  rw [← norm_one (α := C), ← hz.2 _ _ hs]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun i _ => (norm_act _ _).le

theorem one_le_trSize [A.FiniteIndex] (h : A ≤ B) : 1 ≤ trSize C A B :=
  le_trSize h fun _ hz => hz.one_le h

omit [CharZero C] [IsIsometricSMul G C] in
theorem trSize_le_one (h : B ≤ A) : trSize C A B ≤ 1 := by
  have hs : IsTr (fun _ : Unit => (1 : G)) A B :=
    ⟨fun _ => B.one_mem, fun g hg => ⟨(), by simpa using h hg, fun _ _ => rfl⟩⟩
  simpa using (hs.trOne (z := (1 : C)) (by simp) (by simp)).trSize_le

theorem trSize_mul [A.FiniteIndex] (h : A ≤ B) (h' : B ≤ J) :
    trSize C A J = trSize C A B * trSize C B J := by
  have := Subgroup.finiteIndex_of_le h
  obtain ⟨ι, _, s, hs⟩ := exists_isTr h
  obtain ⟨κ, _, t, ht⟩ := exists_isTr h'
  have hsum (z : C) : ∑ x : κ × ι, (t x.1 * s x.2) • z = ∑ k, t k • ∑ i, s i • z := by
    simp [Fintype.sum_prod_type, mul_smul, Finset.smul_sum]
  have hmul {z w : C} (hw : ∀ g ∈ B, g • w = w) : ∑ i, s i • (z * w) = (∑ i, s i • z) * w := by
    simp [Finset.sum_mul, hw _ (hs.1 _)]
  have h1 := one_le_trSize (C := C) h
  apply le_antisymm
  · rw [← div_le_iff₀' (by positivity)]
    refine le_trSize h' fun w hw => ?_
    have := hw.one_le h'
    rw [div_le_iff₀' (by positivity), ← div_le_iff₀ (by positivity)]
    refine le_trSize h fun z hz => ?_
    rw [div_le_iff₀ (by positivity), ← norm_mul]
    refine ((hs.prod ht h h').trOne (fun g hg => ?_) ?_).trSize_le
    · rw [smul_mul', hz.1 g hg, hw.1 g (h hg)]
    · rw [hsum, hmul hw.1, hz.2 _ _ hs, one_mul, hw.2 _ _ ht]
  · refine le_trSize (h.trans h') fun z hz => ?_
    have hw : TrOne B J (∑ i, s i • z) := by
      refine ht.trOne (fun g hg => ?_) (by rw [← hsum, hz.2 _ _ (hs.prod ht h h')])
      simpa [mul_smul, Finset.smul_sum] using (hs.mul_left hg).sum_eq hs hz.1
    have h0 : ∑ i, s i • z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (hw.one_le h'))
    have hinv (g) (hg : g ∈ B) : g • (∑ i, s i • z)⁻¹ = (∑ i, s i • z)⁻¹ := by
      rw [smul_inv'', hw.1 g hg]
    have hu : TrOne A B (z * (∑ i, s i • z)⁻¹) :=
      hs.trOne (fun g hg => by rw [smul_mul', hz.1 g hg, hinv g (h hg)])
        (by rw [hmul hinv, mul_inv_cancel₀ h0])
    calc _ ≤ _ := mul_le_mul hu.trSize_le hw.trSize_le (zero_le_one.trans (one_le_trSize h'))
          (norm_nonneg _)
      _ = ‖z‖ := by rw [← norm_mul, inv_mul_cancel_right₀ h0]

theorem trSize_inf_le [A.FiniteIndex] [B.FiniteIndex] (hA : A ≤ J) (hB : B ≤ J)
    (hn : ∀ g ∈ J, ∀ b ∈ B, g⁻¹ * b * g ∈ B) :
    trSize C (A ⊓ B) J ≤ trSize C A J * trSize C B J := by
  have h1 := one_le_trSize (C := C) hA
  have := Subgroup.finiteIndex_of_le (le_sup_right : B ≤ A ⊔ B)
  have h2 := one_le_trSize (C := C) (sup_le hA hB)
  have h3 := one_le_trSize (C := C) (le_sup_right : B ≤ A ⊔ B)
  obtain ⟨ι, _, s, hs⟩ := exists_isTr (inf_le_left : A ⊓ B ≤ A)
  have hN : A ≤ Subgroup.normalizer B := fun a ha => Subgroup.mem_normalizer_iff.2 fun b =>
    ⟨fun hb => by simpa using hn _ (J.inv_mem (hA ha)) b hb,
      fun hb => by simpa [mul_assoc] using hn _ (hA ha) _ hb⟩
  have hs' : IsTr s B (A ⊔ B) := by
    refine ⟨fun i => Subgroup.mem_sup_left (hs.1 i), fun g hg => ?_⟩
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hN] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    obtain ⟨i, hi, hu⟩ := hs.2 a ha
    refine ⟨i, by simpa [mul_assoc] using B.mul_mem hi.2 hb, fun k hk => hu k
      ⟨A.mul_mem (A.inv_mem (hs.1 k)) ha, ?_⟩⟩
    simpa [mul_assoc] using B.mul_mem hk (B.inv_mem hb)
  have key : trSize C (A ⊓ B) A ≤ trSize C B (A ⊔ B) := le_trSize le_sup_right fun z hz =>
    (hs.trOne (fun g hg => hz.1 g hg.2) (hz.2 _ _ hs')).trSize_le
  rw [trSize_mul inf_le_left hA, trSize_mul le_sup_right (sup_le hA hB), mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

omit [Fintype ι] in
theorem trSize_finsetInf_le [A.FiniteIndex] (hA : A ≤ J) {B : ι → Subgroup G} (h : ∀ i, A ≤ B i)
    (hB : ∀ i, B i ≤ J) (hn : ∀ i, ∀ g ∈ J, ∀ b ∈ B i, g⁻¹ * b * g ∈ B i) {S : ℝ} (h0 : 0 ≤ S)
    (hS : ∀ i, trSize C (B i) J ≤ S) (F : Finset ι) : trSize C (J ⊓ F.inf B) J ≤ S ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using trSize_le_one le_rfl
  | insert i F hi ih =>
    have := Subgroup.finiteIndex_of_le (h i)
    have := Subgroup.finiteIndex_of_le (le_inf hA (Finset.le_inf (s := F) fun i _ => h i))
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hi, pow_succ, inf_comm (B i), ← inf_assoc]
    exact (trSize_inf_le inf_le_left (hB i) (hn i)).trans (mul_le_mul ih (hS i)
      (zero_le_one.trans (one_le_trSize (hB i))) (by positivity))

variable {p : ℕ} [Fact p.Prime] {y : C} {K k : ℕ} {c : ℝ}

local notation "π" => ‖(p : C)‖

omit [CharZero C] in
theorem norm_intCast_eq_one (hp : π < 1) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : ‖(a : C)‖ = 1 := by
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 Fact.out).irreducible.coprime_iff_not_dvd.2 ha
  refine (IsUltrametricDist.norm_intCast_le_one C a).eq_of_not_lt fun h => ?_
  have : ‖((u * p + v * a : ℤ) : C)‖ < 1 := by
    push_cast
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul] <;>
      exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one C _)
        (norm_nonneg _) ‹_›
  simp [huv] at this

theorem norm_intCast_le_iff (hp : π < 1) {m : ℤ} : ‖(m : C)‖ ≤ π ^ k ↔ (p : ℤ) ^ k ∣ m := by
  have h0 : 0 < π := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun h => ?_, ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨a, rfl⟩ := ih (h.trans (pow_le_pow_of_le_one h0.le hp.le k.le_succ))
      rw [pow_succ]
      refine mul_dvd_mul_left _ (by_contra fun hn => ?_)
      rw [Int.cast_mul, norm_mul, Int.cast_pow, Int.cast_natCast, norm_pow, pow_succ,
        mul_le_mul_iff_right₀ (by positivity), norm_intCast_eq_one hp hn] at h
      linarith
  · rintro ⟨a, rfl⟩
    simpa using mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one C a)

omit [CharZero C] in
theorem norm_sub_le_both {a b : C} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by simpa))

omit [CharZero C] in
theorem norm_act_sub_le (g : G) {a : C} {r : ℝ} (ha : ‖a‖ ≤ r) : ‖g • a - a‖ ≤ r :=
  norm_sub_le_both (by rwa [norm_act]) ha

omit [CharZero C] [IsUltrametricDist C] [IsIsometricSMul G C] in
theorem act_intCast (g : G) (a : ℤ) : g • (a : C) = a :=
  map_intCast (MulSemiringAction.toRingHom G C g) a

omit [CharZero C] [IsUltrametricDist C] [IsIsometricSMul G C] [Fact p.Prime] in
theorem act_div (g : G) (a : C) : g • (a / p ^ k) = g • a / p ^ k := by
  simp [← MulSemiringAction.toRingHom_apply]

variable (p) in
def near (J : Subgroup G) (y : C) (k : ℕ) : Subgroup G where
  carrier := {g | g ∈ J ∧ ‖g • y - y‖ ≤ π ^ k}
  one_mem' := ⟨J.one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨J.mul_mem ha.1 hb.1, by
    simpa [mul_smul, smul_sub] using norm_sub_le_both ((norm_act a _).trans_le hb.2)
      ((norm_sub_rev _ _).trans_le ha.2)⟩
  inv_mem' {a} ha := ⟨J.inv_mem ha.1, by
    simpa [smul_sub, norm_sub_rev] using (norm_act a⁻¹ _).trans_le ha.2⟩

omit [CharZero C] [Fact p.Prime] in
theorem near_le : near p J y k ≤ J := fun _ h => h.1

omit [CharZero C] [Fact p.Prime] in
theorem near_anti (hp : π < 1) {l : ℕ} (h : k ≤ l) : near p J y l ≤ near p J y k := fun _ hg =>
  ⟨hg.1, hg.2.trans (pow_le_pow_of_le_one (norm_nonneg _) hp.le h)⟩

variable (hp : ‖(p : C)‖ < 1) (hy : ∀ g ∈ J, ∃ a : ℤ, ‖g • y - y - a‖ ≤ ‖(p : C)‖ ^ K)
include hp hy

omit [CharZero C] [Fact p.Prime] in
theorem near_conj (hk : k ≤ K) : ∀ g ∈ J, ∀ b ∈ near p J y k, g⁻¹ * b * g ∈ near p J y k := by
  refine fun g hg b hb => ⟨J.mul_mem (J.mul_mem (J.inv_mem hg) hb.1) hg, ?_⟩
  obtain ⟨a, ha⟩ := hy g hg
  have := norm_sub_le_both (norm_act_sub_le b
    (ha.trans (pow_le_pow_of_le_one (norm_nonneg _) hp.le hk))) ((norm_sub_rev _ _).trans_le hb.2)
  rw [← norm_act g]
  convert this using 2
  simp [mul_smul, smul_sub, act_intCast]
  ring

theorem isTr_pow (h1 : 1 ≤ K) (hk : k ≤ K) {g : G} (hg : g ∈ J) (hn : g ∉ near p J y 1) :
    ∃ a : ℤ, ‖g • y - y - a‖ ≤ π ^ K ∧ ‖(a : C)‖ = 1 ∧ g ^ p ^ k ∈ near p J y k ∧
      IsTr (fun i : Fin (p ^ k) => g ^ (i : ℕ)) (near p J y k) J := by
  obtain ⟨a, ha⟩ := hy g hg
  have hanti {l} (hl : l ≤ K) : π ^ K ≤ π ^ l := pow_le_pow_of_le_one (norm_nonneg _) hp.le hl
  have hpa : ¬ (p : ℤ) ∣ a := fun h => hn ⟨hg, by
    have := (norm_intCast_le_iff hp (k := 1)).2 (by simpa using h)
    simpa using norm_sub_le_both (ha.trans (hanti h1)) ((norm_neg _).trans_le this)⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) a :=
    ((Nat.prime_iff_prime_int.1 Fact.out).irreducible.coprime_iff_not_dvd.2 hpa).pow_left
  have hpow (i : ℕ) : ‖g ^ i • y - y - (i * a : ℤ)‖ ≤ π ^ K := by
    induction i with
    | zero => simp
    | succ i ih =>
      convert norm_sub_le_both ((norm_act g _).trans_le ih) ((norm_neg _).trans_le ha) using 2
      rw [smul_sub, act_intCast, pow_succ', mul_smul, smul_sub]
      push_cast
      ring
  have hiff {x : G} (hx : x ∈ J) {b : ℤ} (hb : ‖x • y - y - b‖ ≤ π ^ K) (i : ℕ) :
      (g ^ i)⁻¹ * x ∈ near p J y k ↔ (p : ℤ) ^ k ∣ b - i * a := by
    have he := (norm_sub_le_both hb (hpow i)).trans (hanti hk)
    have h2 : ‖((g ^ i)⁻¹ * x) • y - y‖ = ‖x • y - g ^ i • y‖ := by
      rw [← norm_act (g ^ i), smul_sub, mul_smul, smul_inv_smul]
    rw [← norm_intCast_le_iff hp]
    refine ⟨fun h => ?_, fun h => ⟨J.mul_mem (J.inv_mem (J.pow_mem hg i)) hx, h2 ▸ ?_⟩⟩
    · convert norm_sub_le_both (h2 ▸ h.2) he using 2
      push_cast
      ring
    · convert norm_sub_le_both he ((norm_neg _).trans_le h) using 2
      push_cast
      ring
  refine ⟨a, ha, norm_intCast_eq_one hp hpa, ?_, fun i => J.pow_mem hg i, fun x hx => ?_⟩
  · simpa using (near p J y k).inv_mem ((hiff J.one_mem (b := 0) (by simp) (p ^ k)).2 (by simp))
  · obtain ⟨b, hb⟩ := hy x hx
    obtain ⟨u, v, huv⟩ := hcop
    have hP : (0 : ℤ) < p ^ k := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos k
    have h0 := Int.emod_nonneg (b * v) hP.ne'
    have hlt := Int.emod_lt_of_pos (b * v) hP
    have hex : (p : ℤ) ^ k ∣ b - (b * v % p ^ k).toNat * a := by
      rw [Int.toNat_of_nonneg h0, Int.emod_def]
      exact ⟨b * u + b * v / p ^ k * a, by linear_combination (-b) * huv⟩
    refine ⟨⟨(b * v % p ^ k).toNat, by zify; rwa [Int.toNat_of_nonneg h0]⟩,
      (hiff hx hb _).2 hex, fun i hi => Fin.ext ?_⟩
    have hd := dvd_sub hex ((hiff hx hb _).1 hi)
    rw [sub_sub_sub_cancel_left, ← sub_mul] at hd
    have hi : ((i : ℕ) : ℤ) < p ^ k := by exact_mod_cast i.2
    have := Int.eq_zero_of_abs_lt_dvd (IsCoprime.dvd_of_dvd_mul_right ⟨u, v, huv⟩ hd)
      (by rw [Int.toNat_of_nonneg h0, abs_lt]; omega)
    simp only
    omega

theorem trSize_near_le (h1 : 1 ≤ K) (hk : k ≤ K) {g : G} (hg : g ∈ J) (hn : g ∉ near p J y 1)
    {w : C} (hw : ∀ h ∈ near p J y k, h • w = w) {r : ℝ} (hr : 1 ≤ r) (h : ‖y / p ^ k - w‖ ≤ r) :
    trSize C (near p J y k) J ≤ r := by
  obtain ⟨a, ha, ha1, hgk, hs⟩ := isTr_pow hp hy h1 hk hg hn
  have h0 : (p : C) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have ha0 : (a : C) ≠ 0 := norm_pos_iff.1 (by simp [ha1])
  have hact (x : G) : x • ((a / p ^ k - (g • w - w)) * (a : C)⁻¹) =
      (a / p ^ k - (x • g • w - x • w)) * (a : C)⁻¹ := by
    rw [smul_mul', smul_inv'', smul_sub, act_div, act_intCast, smul_sub]
  refine (hs.trOne (z := (a / p ^ k - (g • w - w)) * (a : C)⁻¹) (fun x hx => ?_) ?_).trSize_le.trans
    ?_
  · have := hw _ (near_conj hp hy hk g hg x hx)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    rw [hact, this, hw x hx]
  · simp_rw [hact, ← mul_smul, ← pow_succ]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun i => g ^ (i + 1) • w - g ^ i • w),
      Finset.sum_range_sub (fun i => g ^ i • w), hw _ hgk]
    simp [mul_div_cancel₀, h0, ha0]
  · have he : ‖(g • y - y - a) / p ^ k‖ ≤ r := by
      rw [norm_div, norm_pow]
      exact (div_le_one_of_le₀ (ha.trans (pow_le_pow_of_le_one (norm_nonneg _) hp.le hk))
        (by positivity)).trans hr
    rw [norm_mul, norm_inv, ha1, inv_one, mul_one]
    refine le_of_eq_of_le (congrArg _ ?_) (norm_sub_le_both (norm_act_sub_le g h) he)
    rw [smul_sub, act_div]
    ring

variable (hax : ∀ (A : Subgroup G) (x : C) (r : ℝ), 0 < r → (∀ g ∈ A, ‖g • x - x‖ ≤ r) →
  ∃ w : C, (∀ g ∈ A, g • w = w) ∧ ‖x - w‖ ≤ c * r) (hc : 1 ≤ c)
include hax hc

omit hy in
theorem exists_near_of_trOne {j : ℕ} (hj : c * π ^ j ≤ 1) [(near p J y (k + j)).FiniteIndex]
    (hz : TrOne (near p J y (k + j)) (near p J y k) z) :
    ∃ w : C, (∀ h ∈ near p J y k, h • w = w) ∧ ‖y / p ^ k - w‖ ≤ ‖z‖ := by
  have h0 : 0 < π := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hle : near p J y (k + j) ≤ near p J y k := near_anti hp (Nat.le_add_right k j)
  have hz1 := hz.one_le hle
  obtain ⟨ι, _, s, hs⟩ := exists_isTr hle
  have hu {l} {g} (hg : g ∈ near p J y (k + l)) : ‖g • (y / p ^ k) - y / p ^ k‖ ≤ π ^ l := by
    rw [act_div, ← sub_div, norm_div, norm_pow, div_le_iff₀' (by positivity), ← pow_add]
    exact hg.2
  obtain ⟨w, hw, hw'⟩ := hax (near p J y k) (∑ i, s i • (z * (y / p ^ k))) (‖z‖ * π ^ j)
    (by positivity) fun g hg => by
      simp_rw [Finset.smul_sum, ← mul_smul]
      refine (hs.mul_left hg).norm_sum_sub hs (f := (· • (z * (y / p ^ k)))) (by positivity)
        fun x h hh => ?_
      rw [mul_smul, ← smul_sub, norm_act, smul_mul', hz.1 h hh, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hu hh) (norm_nonneg _)
  have h1 : ‖∑ i, s i • z * (s i • (y / p ^ k) - y / p ^ k)‖ ≤ ‖z‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by
      rw [norm_mul, norm_act]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hu (l := 0) (hs.1 i)).trans_eq (pow_zero _))
  refine ⟨w, hw, le_of_eq_of_le (congrArg _ ?_) (norm_sub_le_both (hw'.trans (by nlinarith)) h1)⟩
  simp_rw [mul_sub, smul_mul']
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2 _ _ hs]
  ring

variable [(near p J y K).FiniteIndex] (h1 : 1 ≤ K)
include h1

theorem trSize_near_one_le : trSize C (near p J y 1) J ≤ c := by
  by_cases hJ : J ≤ near p J y 1
  · exact (trSize_le_one hJ).trans hc
  obtain ⟨g, hg, hn⟩ := SetLike.not_le_iff_exists.1 hJ
  obtain ⟨w, hw, hw'⟩ := hax (near p J y 1) (y / p ^ 1) 1 one_pos fun x hx => by
    rw [act_div, ← sub_div, norm_div, norm_pow]
    exact div_le_one_of_le₀ hx.2 (by positivity)
  exact trSize_near_le hp hy h1 h1 hg hn hw hc (by simpa using hw')

theorem trSize_near_pow {j : ℕ} (hj : c * π ^ j ≤ 1) (m : ℕ) (hm : 1 + m * j ≤ K) :
    trSize C (near p J y 1) J ^ 2 ^ m ≤ trSize C (near p J y (1 + m * j)) J := by
  have hfin {l} (hl : l ≤ K) : (near p J y l).FiniteIndex :=
    Subgroup.finiteIndex_of_le (near_anti hp hl)
  have := hfin h1
  have := hfin hm
  have hone := one_le_trSize (C := C) (near_le : near p J y 1 ≤ J)
  by_cases hJ : J ≤ near p J y 1
  · exact (pow_le_one₀ (by positivity) (trSize_le_one hJ)).trans (one_le_trSize near_le)
  obtain ⟨g, hg, hn⟩ := SetLike.not_le_iff_exists.1 hJ
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, ← add_assoc] at *
    have hk : 1 + m * j ≤ K := by omega
    have hle : near p J y (1 + m * j + j) ≤ near p J y (1 + m * j) := near_anti hp (by omega)
    have ih := ih hk (hfin hk)
    rw [trSize_mul hle near_le, pow_succ, pow_mul, sq]
    refine mul_le_mul (ih.trans (le_trSize hle fun z hz => ?_)) ih (by positivity)
      (zero_le_one.trans (one_le_trSize hle))
    obtain ⟨w, hw, hw'⟩ := exists_near_of_trOne hp hax hc hj hz
    exact trSize_near_le hp hy h1 hk hg hn hw (hz.one_le hle) hw'

omit hax hc in
theorem mem_near_of_trSize_le (h : trSize C (near p J y 1) J ≤ 1) {r : ℝ} (hr : 1 < r)
    (hd : ∀ x : C, (∀ g ∈ near p J y 1, g • x = x) → ‖x‖ < r → ‖x‖ ≤ 1) {g : G} (hg : g ∈ J)
    (hI : ∀ x : C, ‖x‖ ≤ 1 → ‖g • x - x‖ < 1) : g ∈ near p J y 1 := by
  by_contra hn
  have := Subgroup.finiteIndex_of_le (near_anti (J := J) (y := y) hp h1)
  obtain ⟨-, -, -, -, hs⟩ := isTr_pow hp hy h1 h1 hg hn
  refine (hr.trans_le ((le_trSize near_le fun z hz => not_lt.1 fun hlt => ?_).trans h)).false
  have hz1 := hd z hz.1 hlt
  have hpow (i : ℕ) : ‖g ^ i • z - z‖ ≤ ‖g • z - z‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [pow_succ', mul_smul, smul_sub] using
        norm_sub_le_both ((norm_act g _).trans_le ih) (norm_sub_rev z _).le
  have hsum : ‖∑ i : Fin (p ^ 1), (g ^ (i : ℕ) • z - z)‖ ≤ ‖g • z - z‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => hpow i
  rw [Finset.sum_sub_distrib, hz.2 _ _ hs] at hsum
  have hpz : ‖-(p * z)‖ ≤ π := by simpa using mul_le_of_le_one_right (norm_nonneg (p : C)) hz1
  have := norm_sub_le_both (hsum.trans (le_max_left _ π)) (hpz.trans (le_max_right _ _))
  simpa using this.trans_lt (max_lt (hI z hz1) hp)

omit hy h1 [(near p J y K).FiniteIndex] in
theorem sen_tower (Γ : ℕ → Subgroup G) [∀ n, (Γ n).FiniteIndex] (hΓ : ∀ n, Γ (n + 1) ≤ Γ n)
    (hper : ∀ K, ∃ n₀, ∀ n ≥ n₀, ∃ y : ι → C,
      (∀ i, ∀ g ∈ Γ n, ∃ a : ℤ, ‖g • y i - y i - a‖ ≤ π ^ K) ∧
      ∀ k ≤ K, ∀ g ∈ Γ n, g ∈ Γ (n + k) ↔ ∀ i, ‖g • y i - y i‖ ≤ π ^ k)
    (hd : ∀ n, ∃ r > 1, ∀ x : C, (∀ g ∈ Γ n, g • x = x) → ‖x‖ < r → ‖x‖ ≤ 1) :
    ∃ n₀, ∀ n ≥ n₀, ∀ g ∈ Γ n, (∀ x : C, ‖x‖ ≤ 1 → ‖g • x - x‖ < 1) → g ∈ Γ (n + 1) := by
  have hanti := antitone_nat_of_succ_le hΓ
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (one_pos.trans_le hc)) hp
  replace hj : c * π ^ j ≤ 1 := by
    rw [← le_div_iff₀' (by positivity), one_div]
    exact hj.le
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι * (1 + m * j) < 2 ^ m := by
    refine ⟨2 * (Fintype.card ι * (1 + 2 * j) + 1), ?_⟩
    set a := Fintype.card ι * (1 + 2 * j) + 1 with ha
    have := a.lt_two_pow_self
    rw [mul_comm 2 a, pow_mul]
    have : Fintype.card ι * (1 + a * 2 * j) ≤ a * a := by nlinarith [Nat.zero_le (Fintype.card ι)]
    nlinarith
  obtain ⟨n₀, h⟩ := hper (1 + m * j)
  choose y hy hiff using h
  have h1 : 1 ≤ 1 + m * j := le_self_add
  have hle n hn i k (hk : k ≤ 1 + m * j) : Γ (n + k) ≤ near p (Γ n) (y n hn i) k := fun g hg =>
    have := hanti (n.le_add_right k) hg
    ⟨this, (hiff n hn k hk g this).1 hg i⟩
  have hfin n hn i k hk := Subgroup.finiteIndex_of_le (hle n hn i k hk)
  let τ (x : {n // n₀ ≤ n} × ι) := trSize C (near p (Γ x.1) (y x.1 x.1.2 x.2) 1) (Γ x.1)
  have hS x : τ x ≤ ⨆ x, τ x := le_ciSup ⟨c, by
    rintro _ ⟨x, rfl⟩
    have := hfin _ x.1.2 x.2 _ le_rfl
    exact trSize_near_one_le hp (hy _ _ _) hax hc h1⟩ x
  have h0 : 0 ≤ ⨆ x, τ x := Real.iSup_nonneg fun x =>
    have := hfin _ x.1.2 x.2 _ h1
    zero_le_one.trans (one_le_trSize near_le)
  have hstep n (hn : n₀ ≤ n) : trSize C (Γ (n + 1)) (Γ n) ≤ (⨆ x, τ x) ^ Fintype.card ι := by
    have : Γ (n + 1) = Γ n ⊓ Finset.univ.inf fun i => near p (Γ n) (y n hn i) 1 :=
      le_antisymm (le_inf (hΓ n) (Finset.le_inf fun i _ => hle n hn i 1 h1)) fun g hg =>
        (hiff n hn 1 h1 g hg.1).2 fun i => (Finset.inf_le (α := Subgroup G)
          (f := fun i => near p (Γ n) (y n hn i) 1) (Finset.mem_univ i) hg.2).2
    rw [this]
    exact trSize_finsetInf_le (hΓ n) (fun i => hle n hn i 1 h1) (fun i => near_le)
      (fun i => near_conj hp (hy n hn i) h1) h0 (fun i => hS (⟨n, hn⟩, i)) _
  have htower n (hn : n₀ ≤ n) k :
      trSize C (Γ (n + k)) (Γ n) ≤ (⨆ x, τ x) ^ (Fintype.card ι * k) := by
    induction k with
    | zero => simpa using trSize_le_one le_rfl
    | succ k ih =>
      rw [← add_assoc, trSize_mul (hΓ _) (hanti (n.le_add_right k)), mul_add, mul_one, pow_add,
        mul_comm]
      exact mul_le_mul ih (hstep _ (by omega)) (zero_le_one.trans (one_le_trSize (hΓ _)))
        (by positivity)
  have hdouble x : τ x ^ 2 ^ m ≤ (⨆ x, τ x) ^ (Fintype.card ι * (1 + m * j)) := by
    have := hfin _ x.1.2 x.2 _ le_rfl
    refine (trSize_near_pow hp (hy _ x.1.2 x.2) hax hc h1 hj m le_rfl).trans
      (le_trans ?_ (htower _ x.1.2 _))
    rw [trSize_mul (hle _ x.1.2 x.2 _ le_rfl) near_le]
    exact le_mul_of_one_le_left (zero_le_one.trans (one_le_trSize near_le))
      (one_le_trSize (hle _ x.1.2 x.2 _ le_rfl))
  have hone : ⨆ x, τ x ≤ 1 := not_lt.1 fun hlt => by
    refine (pow_lt_pow_right₀ hlt hm).not_ge ?_
    rw [← Real.rpow_inv_natCast_pow (n := 2 ^ m) (pow_nonneg h0 (_ * _)) (by positivity)]
    refine pow_le_pow_left₀ h0 (Real.iSup_le (fun x => le_of_pow_le_pow_left₀ (n := 2 ^ m)
      (by positivity) (by positivity) ?_) (by positivity)) _
    rw [Real.rpow_inv_natCast_pow (by positivity) (by positivity)]
    exact hdouble x
  refine ⟨n₀, fun n hn g hg hI => (hiff n hn 1 h1 g hg).2 fun i => ?_⟩
  obtain ⟨r, hr, hd⟩ := hd (n + 1)
  have := hfin n hn i _ le_rfl
  exact (mem_near_of_trSize_le hp (hy n hn i) h1 ((hS (⟨n, hn⟩, i)).trans hone) hr
    (fun x hx => hd x fun g hg => hx g (hle n hn i 1 h1 hg)) hg hI).2

omit hy h1 [(near p J y K).FiniteIndex] hax hc hp

variable {d : Type} [Fintype d] [DecidableEq d] {X Y : Matrix d d C} {α β : ℝ}

def Bd (X : Matrix d d C) (α : ℝ) : Prop := ∀ a b, ‖X a b‖ ≤ α

omit [CharZero C] [DecidableEq d] in
theorem Bd.mul (hX : Bd X α) (hY : Bd Y β) : Bd (X * Y) (α * β) := fun a b =>
  have h := (norm_nonneg _).trans (hX a a)
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg h ((norm_nonneg _).trans (hY a a))) fun e _ =>
      (norm_mul_le _ _).trans (mul_le_mul (hX a e) (hY e b) (norm_nonneg _) h)

omit [CharZero C] [DecidableEq d] [Fintype d] in
theorem Bd.add (hX : Bd X α) (hY : Bd Y α) : Bd (X + Y) α := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX a b) (hY a b))

omit [CharZero C] [DecidableEq d] [Fintype d] [IsUltrametricDist C] in
theorem Bd.mono (hX : Bd X α) (h : α ≤ β) : Bd X β := fun a b => (hX a b).trans h

omit [CharZero C] in
theorem Bd.mul_sub_one (hX : Bd (X - 1) α) (hY : Bd (Y - 1) α) (h0 : 0 ≤ α) (h : α ≤ 1) :
    Bd (X * Y - 1) α := by
  have : X * Y - 1 = (X - 1) * (Y - 1) + (X - 1) + (Y - 1) := by noncomm_ring
  exact this ▸ (((hX.mul hY).mono (by nlinarith)).add hX).add hY

variable (p) in
def level (hp : π < 1) (ρ : G →* Matrix d d C) (n : ℕ) : Subgroup G where
  carrier := {g | Bd (ρ g - 1) (π ^ n) ∧ Bd (ρ g⁻¹ - 1) (π ^ n)}
  one_mem' := by simp [Bd]
  mul_mem' ha hb := by
    have h := pow_le_one₀ (n := n) (norm_nonneg _) hp.le
    simpa using ⟨ha.1.mul_sub_one hb.1 (by positivity) h, hb.2.mul_sub_one ha.2 (by positivity) h⟩
  inv_mem' ha := by simpa using ha.symm

include hp hax hc in
omit [Fintype κ] in
theorem exists_periods (ρ : G →* Matrix d d C) {M N : Matrix d d C} (hMN : M * N = 1)
    (hM : ∀ g, ρ g * M.map (g • ·) = M) (ℓ : κ → Matrix d d C →+ C)
    (hg : ∀ e (g : G) X, ℓ e (X.map (g • ·)) = g • ℓ e X)
    (hℓ : ∀ e X α, 0 < α → Bd X α → ‖ℓ e X‖ ≤ α)
    (hdet : ∀ g α, 0 < α → (∀ e, ‖ℓ e (ρ g - 1)‖ ≤ α) → Bd (ρ g - 1) α)
    (hρ : ∀ g e n K, ‖ℓ e (ρ g - 1)‖ ≤ π ^ n → ∃ z : ℤ, ‖ℓ e (ρ g - 1) / p ^ n - z‖ ≤ π ^ K)
    (K : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∃ y : κ → C,
      (∀ i, ∀ g ∈ level p hp ρ n, ∃ a : ℤ, ‖g • y i - y i - a‖ ≤ π ^ K) ∧
      ∀ k ≤ K, ∀ g ∈ level p hp ρ n,
        g ∈ level p hp ρ (n + k) ↔ ∀ i, ‖g • y i - y i‖ ≤ π ^ k := by
  have h0 : 0 < π := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨β, hβ, hMβ, hNβ⟩ : ∃ β > 0, Bd M β ∧ Bd N β := by
    obtain ⟨β, h⟩ := (Set.finite_range fun x : d × d => max ‖M x.1 x.2‖ ‖N x.1 x.2‖).bddAbove
    exact ⟨max β 1, by positivity, fun a b => le_max_of_le_left (max_le_iff.1 (h ⟨(a, b), rfl⟩)).1,
      fun a b => le_max_of_le_left (max_le_iff.1 (h ⟨(a, b), rfl⟩)).2⟩
  have hmap (g : G) (X Y : Matrix d d C) : (X * Y).map (g • ·) = X.map (g • ·) * Y.map (g • ·) :=
    Matrix.map_mul (f := MulSemiringAction.toRingHom G C g)
  have hgM (g : G) : M.map (g • ·) = ρ g⁻¹ * M := by
    conv_rhs => rw [← hM g, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hgN (g : G) : N.map (g • ·) = N * ρ g := by
    have : M.map (g • ·) * N.map (g • ·) = 1 := by
      rw [← hmap, hMN, Matrix.map_one _ (smul_zero g) (smul_one g)]
    rw [← mul_one (ρ g), ← this, ← mul_assoc (ρ g), hM, ← mul_assoc, mul_eq_one_comm.1 hMN, one_mul]
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < π ^ K / (c * β * β)) hp
  refine ⟨n₀, fun n hn => ?_⟩
  have hsmall : c * (π ^ n * β) * β ≤ π ^ K := by
    have := (le_div_iff₀ (by positivity)).1 ((pow_le_pow_of_le_one h0.le hp.le hn).trans hn₀.le)
    linarith
  choose M' hM' hMM' using fun a b => hax (level p hp ρ n) (M a b) (π ^ n * β) (by positivity)
    fun g hg => by simpa [sub_mul, ← hgM] using hg.2.mul hMβ a b
  have herr g (hgn : g ∈ level p hp ρ n) (i : κ) : ‖g • (ℓ i (Matrix.of M' * N) / p ^ n) -
      ℓ i (Matrix.of M' * N) / p ^ n - ℓ i (ρ g - 1) / p ^ n‖ ≤ π ^ K := by
    have hb : Bd (M - Matrix.of M') (c * (π ^ n * β)) := hMM'
    have h1 : (Matrix.of M').map (g • ·) = Matrix.of M' := Matrix.ext fun a b => hM' a b g hgn
    have h2 : (M - Matrix.of M') * N * (ρ g - 1) =
        ρ g - 1 - ((Matrix.of M' * N).map (g • ·) - Matrix.of M' * N) := by
      rw [hmap, h1, hgN, sub_mul, hMN]
      noncomm_ring
    rw [act_div, ← sub_div, ← sub_div, norm_div, norm_pow, div_le_iff₀ (by positivity), norm_sub_rev,
      ← hg, ← map_sub, ← map_sub, ← h2]
    exact hℓ _ _ _ (by positivity) (((hb.mul hNβ).mono hsmall).mul hgn.1)
  refine ⟨fun i => ℓ i (Matrix.of M' * N) / p ^ n, fun i g hg => ?_, fun k hk g hg => ?_⟩
  · obtain ⟨z, hz⟩ := hρ g i n K (hℓ _ _ _ (by positivity) hg.1)
    exact ⟨z, by simpa using norm_sub_le_both (herr g hg i) ((norm_sub_rev _ _).trans_le hz)⟩
  have hiff {x : C} : ‖x / p ^ n‖ ≤ π ^ k ↔ ‖x‖ ≤ π ^ (n + k) := by
    rw [norm_div, norm_pow, div_le_iff₀' (by positivity), pow_add]
  have he i := (herr g hg i).trans (pow_le_pow_of_le_one h0.le hp.le hk)
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · simpa using norm_sub_le_both (he i) ((norm_neg _).trans_le 
      (hiff.2 (hℓ i _ _ (by positivity) h.1)))
  · have h1 : Bd (ρ g - 1) (π ^ (n + k)) := hdet _ _ (by positivity) fun i =>
      hiff.1 (by simpa using norm_sub_le_both (h i) (he i))
    have h2 : (ρ g⁻¹ - 1) * (ρ g - 1) + (ρ g - 1) = -(ρ g⁻¹ - 1) := by
      rw [sub_mul, mul_sub, ← map_mul, inv_mul_cancel, map_one]
      noncomm_ring
    have h3 := ((hg.2.mul h1).mono (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ h0.le hp.le))).add h1
    exact ⟨h1, fun a b => (norm_neg _).symm.trans_le ((h2 ▸ h3 : Bd _ _) a b)⟩

end PeriodRingTheory
