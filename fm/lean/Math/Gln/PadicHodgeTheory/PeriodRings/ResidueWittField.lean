import Gln.PadicHodgeTheory.PeriodRings.TiltPeriodRing
import Gln.PadicHodgeTheory.PeriodRings.TateCyclotomicCharacter

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K
local notation "𝐁" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

variable (p O K) in
def kap : Subring (PreTilt 𝒪 p) := FixedPoints.subring (PreTilt 𝒪 p) (inertia O K)

theorem mem_kap {x : PreTilt 𝒪 p} : x ∈ kap p O K ↔ ∀ g ∈ inertia O K, g • x = x :=
  Subtype.forall

theorem exists_kap_near' (c : 𝐂) (h : ‖c‖ ≤ 1) : ∃ y ∈ kap p O K, ‖c - sharp p 𝒪 𝐂 y‖ < 1 := by
  obtain ⟨y, hy, h⟩ := exists_kbar_near (p := p) c h
  exact ⟨y, mem_kap.2 (mem_kbar.1 hy), h⟩

theorem exists_kap_near (x : PreTilt 𝒪 p) : ∃ y ∈ kap p O K, ‖sharp p 𝒪 𝐂 (x - y)‖ < 1 := by
  obtain ⟨y, hy, h⟩ := exists_kap_near' (sharp p 𝒪 𝐂 x) (norm_sharp_le x)
  exact ⟨y, hy, norm_sharp_sub_lt.2 h⟩

theorem norm_kap {y : PreTilt 𝒪 p} (h : y ∈ kap p O K) (h0 : y ≠ 0) : ‖sharp p 𝒪 𝐂 y‖ = 1 :=
  norm_sharp_kbar (mem_kbar.2 (mem_kap.1 h)) h0

instance : PerfectRing (kap p O K) p := .ofSurjective _ _ fun x =>
  ⟨⟨rt 1 x, mem_kap.2 fun g hg => by rw [smul_tiltRoot, mem_kap.1 x.2 g hg]⟩,
    Subtype.ext (by simpa [frobenius_def] using tiltRoot_pow₃ 1 x.1)⟩

abbrev ainfGaloisAction (g : GalK K) : Ainf p 𝒪 →+* Ainf p 𝒪 :=
  WittVector.map (MulSemiringAction.toRingHom (GalK K) (PreTilt 𝒪 p) g)

theorem coeff_mem_kap {a : Ainf p 𝒪} :
    (∀ n, a.coeff n ∈ kap p O K) ↔ ∀ g ∈ inertia O K, ainfGaloisAction g a = a := by
  simp only [mem_kap, WittVector.ext_iff, map_coeff]
  exact ⟨fun h g hg n => h n g hg, fun h n g hg => h g hg n⟩

theorem ιb_injective : Function.Injective (ιb p 𝒪 𝐂) :=
  .of_comp (f := jB p 𝒪 𝐂) (by simpa only [Function.comp_def, toDeRham_apply_Ainf] using iota_injective 𝐂)

variable (p O K) in
def K0 : Subring 𝐁 where
  carrier := {x | ∃ (k : ℕ) (a : Ainf p 𝒪), (∀ n, a.coeff n ∈ kap p O K) ∧
    (p : 𝐁) ^ k * x = ιb p 𝒪 𝐂 a}
  zero_mem' := ⟨0, 0, coeff_mem_kap.2 (by simp), by simp⟩
  one_mem' := ⟨0, 1, coeff_mem_kap.2 (by simp), by simp⟩
  add_mem' := fun ⟨k, a, ha, e⟩ ⟨l, b, hb, e'⟩ => ⟨k + l, p ^ l * a + p ^ k * b,
    coeff_mem_kap.2 fun g hg => by simp [coeff_mem_kap.1 ha g hg, coeff_mem_kap.1 hb g hg], by
      simp only [map_add, map_mul, map_pow, map_natCast, ← e, ← e']
      ring⟩
  neg_mem' := fun ⟨k, a, ha, e⟩ => ⟨k, -a,
    coeff_mem_kap.2 fun g hg => by simp [coeff_mem_kap.1 ha g hg], by simp [← e]⟩
  mul_mem' := fun ⟨k, a, ha, e⟩ ⟨l, b, hb, e'⟩ => ⟨k + l, a * b,
    coeff_mem_kap.2 fun g hg => by simp [coeff_mem_kap.1 ha g hg, coeff_mem_kap.1 hb g hg], by
      rw [map_mul, ← e, ← e']
      ring⟩

theorem ιb_mem_K0 {a : Ainf p 𝒪} (h : ∀ n, a.coeff n ∈ kap p O K) : ιb p 𝒪 𝐂 a ∈ K0 p O K :=
  ⟨0, a, h, by simp⟩

theorem exists_inv_p_K0 : ∃ q ∈ K0 p O K, (p : 𝐁) * q = 1 :=
  have ⟨q, e⟩ := (isUnit_p_gaussCompletion p _ _ : IsUnit (p : 𝐁)).exists_right_inv
  ⟨q, ⟨1, 1, coeff_mem_kap.2 (by simp), by simpa using e⟩, e⟩

theorem exists_unit_K0 {x : 𝐁} (h : x ∈ K0 p O K) (h0 : x ≠ 0) : ∃ (k m : ℕ) (u : (Ainf p 𝒪)ˣ),
    (∀ g ∈ inertia O K, ainfGaloisAction g u.1 = u) ∧ (p : 𝐁) ^ k * x = p ^ m * ιb p 𝒪 𝐂 u := by
  obtain ⟨k, a, ha, e⟩ := h
  have a0 : a ≠ 0 := by
    rintro rfl
    simp [h0, (isUnit_p_gaussCompletion p _ _).ne_zero] at e
  obtain ⟨m, b, hb, rfl⟩ := exists_eq_pow_p_mul a a0
  have fix : ∀ g ∈ inertia O K, ainfGaloisAction g b = b := fun g hg =>
    mul_left_cancel₀ (left_ne_zero_of_mul a0) (by simpa using coeff_mem_kap.1 ha g hg)
  have : IsUnit (b.coeff 0) := isUnit_of_dvd_one (dvd_of_norm_sharp_le (C := CompletedAlgebraicClosure O K)
    (by rw [norm_kap (coeff_mem_kap.2 fix 0) hb, map_one, norm_one]))
  exact ⟨k, m, mkUnit (a := this.unit) (A := b) rfl, fix, e.trans (by rw [map_mul, map_pow, map_natCast]; rfl)⟩

theorem exists_inv_K0 {x : 𝐁} (h : x ∈ K0 p O K) (h0 : x ≠ 0) : ∃ y ∈ K0 p O K, x * y = 1 := by
  obtain ⟨k, m, u, hu, e⟩ := exists_unit_K0 h h0
  obtain ⟨q, hq, e1⟩ := exists_inv_p_K0 (p := p) (O := O) (K := K)
  obtain ⟨v, hv⟩ := u.isUnit.exists_right_inv
  have hi : ιb p 𝒪 𝐂 v ∈ K0 p O K := ιb_mem_K0 (coeff_mem_kap.2 fun g hg =>
    u.isUnit.mul_left_cancel (by rw [hv, ← hu g hg, ← map_mul, hv, map_one]))
  refine ⟨_, mul_mem (mul_mem (pow_mem (natCast_mem _ p) k) (pow_mem hq m)) hi, ?_⟩
  calc _ = (p ^ k * x) * q ^ m * ιb p 𝒪 𝐂 v := by ring
    _ = (p * q) ^ m * ιb p 𝒪 𝐂 (u * v) := by rw [e, map_mul]; ring
    _ = 1 := by rw [e1, hv, map_one, one_pow, one_mul]

theorem isField_K0 : IsField (K0 p O K) :=
  ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} h0 =>
    have ⟨y, hy, e⟩ := exists_inv_K0 x.2 fun e => h0 (Subtype.ext e)
    ⟨⟨y, hy⟩, Subtype.ext e⟩⟩

theorem norm_ιb_unit (u : (Ainf p 𝒪)ˣ) : ‖ιb p 𝒪 𝐂 u‖ = 1 := by
  have e : ‖ιb p 𝒪 𝐂 u‖ * ‖ιb p 𝒪 𝐂 u⁻¹.1‖ = 1 := by
    rw [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one]
  exact (norm_ιb_le _).antisymm
    (e.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_ιb_le _)))

theorem exists_eq_of_norm_le_K0 {x : 𝐁} (h : x ∈ K0 p O K) {n : ℕ} (hn : ‖x‖ ≤ ‖(p : 𝐁)‖ ^ n) :
    ∃ a : Ainf p 𝒪, (∀ g ∈ inertia O K, ainfGaloisAction g a = a) ∧ x = ιb p 𝒪 𝐂 (p ^ n * a) := by
  by_cases h0 : x = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  obtain ⟨k, m, u, hu, e⟩ := exists_unit_K0 h h0
  have e' := congrArg norm e
  rw [norm_mul, norm_mul, norm_ιb_unit, mul_one, norm_pow, norm_pow] at e'
  have : k + n ≤ m := (pow_le_pow_iff_right_of_lt_one₀ norm_p_tiltCompletion_pos norm_p_tiltCompletion_lt_one).1
    (by rw [← e', pow_add]; gcongr)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le this
  refine ⟨p ^ l * u, fun g hg => by simp [hu g hg],
    ((isUnit_p_gaussCompletion p _ _).pow k).mul_left_cancel ?_⟩
  simp only [e, map_mul, map_pow, map_natCast]
  ring

theorem smul_p_pow_mul (g : GalK K) (k : ℕ) (x : 𝐁) : g • ((p : 𝐁) ^ k * x) = p ^ k * g • x := by
  simpa only [map_pow, map_natCast] using! map_mul (MulSemiringAction.toRingHom _ 𝐁 g) ((p : 𝐁) ^ k) x

theorem smul_K0 {g : GalK K} (hg : g ∈ inertia O K) {x : 𝐁} (h : x ∈ K0 p O K) : g • x = x := by
  obtain ⟨k, a, ha, e⟩ := h
  refine ((isUnit_p_gaussCompletion p _ _).pow k).mul_left_cancel ?_
  rw [← smul_p_pow_mul, e, smul_ιb, coeff_mem_kap.1 ha g hg]

theorem exists_lim_Ainf (a : ℕ → Ainf p 𝒪) (h : ∀ n, (p : Ainf p 𝒪) ^ n ∣ a (n + 1) - a n) :
    ∃ b, ∀ n, (p : Ainf p 𝒪) ^ n ∣ b - a n := by
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : Ainf p 𝒪)}) a fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_sub_comm]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih => simpa using ((pow_dvd_pow _ hmn).trans (h n)).add ih
  refine ⟨b, fun n => ?_⟩
  simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_sub_comm]
    using hb n

theorem isClosed_K0 : IsClosed (K0 p O K : Set 𝐁) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  choose y hy hd using fun n : ℕ =>
    Metric.mem_closure_iff.1 hx (‖(p : 𝐁)‖ ^ n) (pow_pos norm_p_tiltCompletion_pos n)
  simp only [dist_eq_norm] at hd
  have near : ∀ m n, m ≤ n → ‖y n - y m‖ ≤ ‖(p : 𝐁)‖ ^ m := fun m n h => by
    rw [← sub_sub_sub_cancel_left _ _ x]
    exact (norm_sub_le_max _ _).trans (max_le (hd m).le ((hd n).le.trans
      (pow_le_pow_of_le_one norm_p_tiltCompletion_pos.le norm_p_tiltCompletion_lt_one.le h)))
  choose a _ ha using fun n =>
    exists_eq_of_norm_le_K0 (sub_mem (hy n) (hy 0)) (near 0 n n.zero_le)
  simp only [pow_zero, one_mul] at ha
  obtain ⟨b, hb⟩ := exists_lim_Ainf a fun n => by
    obtain ⟨c, -, hc⟩ := exists_eq_of_norm_le_K0 (sub_mem (hy _) (hy n)) (near n _ n.le_succ)
    exact ⟨c, ιb_injective (by rw [map_sub, ← ha, ← ha, ← hc, sub_sub_sub_cancel_right])⟩
  have e : x - y 0 = ιb p 𝒪 𝐂 b := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐁))
      norm_p_tiltCompletion_lt_one) fun n => ?_
    obtain ⟨c, hc⟩ := hb n
    rw [show x - y 0 - ιb p 𝒪 𝐂 b = x - y n - ιb p 𝒪 𝐂 (b - a n) by rw [map_sub, ← ha]; ring, hc]
    refine (norm_sub_le_max _ _).trans (max_le (hd n).le ?_)
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_ιb_le _)
  rw [eq_add_of_sub_eq e]
  refine add_mem (ιb_mem_K0 (coeff_mem_kap.2 fun g hg => ιb_injective ?_)) (hy 0)
  have fix : g • x = x := closure_minimal (fun y hy => smul_K0 hg hy)
    (isClosed_eq (continuous_const_smul_tiltCompletion g) continuous_id) hx
  rw [← smul_ιb, ← e, smul_sub, fix, smul_K0 hg (hy 0)]

theorem smul_mem_K0 (g : GalK K) {x : 𝐁} (h : x ∈ K0 p O K) : g • x ∈ K0 p O K := by
  obtain ⟨k, a, ha, e⟩ := h
  refine ⟨k, ainfGaloisAction g a, fun n => mem_kap.2 fun g' hg' => ?_, ?_⟩
  · have := mem_kap.1 (ha n) _ ((inferInstance : (inertia O K).Normal).conj_mem' g' hg' g)
    rw [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at this
    exact this
  · rw [← smul_ιb, ← e, smul_p_pow_mul]

theorem fr_mem_K0 {x : 𝐁} (h : x ∈ K0 p O K) : fr x ∈ K0 p O K := by
  obtain ⟨k, a, ha, e⟩ := h
  refine ⟨k, frobenius a, fun n => ?_, by rw [← fr_ιB, ← e, map_mul, map_pow, map_natCast]⟩
  rw [coeff_frobenius_charP]
  exact pow_mem (ha n) _

theorem exists_fr_eq_K0 {x : 𝐁} (h : x ∈ K0 p O K) : ∃ y ∈ K0 p O K, fr y = x := by
  obtain ⟨k, a, ha, e⟩ := h
  have e1 : frobenius (WittVector.map (rt 1) a) = a := by
    ext n
    simpa [coeff_frobenius_charP] using tiltRoot_pow₃ 1 (a.coeff n)
  obtain ⟨q, hq, e2⟩ := exists_inv_p_K0 (p := p) (O := O) (K := K)
  refine ⟨_, mul_mem (pow_mem hq k) (ιb_mem_K0 (a := WittVector.map (rt 1) a) fun n =>
    mem_kap.2 fun g hg => by rw [map_coeff, smul_tiltRoot, mem_kap.1 (ha n) g hg]), ?_⟩
  refine ((isUnit_p_gaussCompletion p _ _).pow k).mul_left_cancel ?_
  rw [e, ← map_natCast fr, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, e2,
    one_pow, one_mul, fr_ιB, e1]

theorem eventually_norm_smul_sub (s : PreTilt 𝒪 p) (n : ℕ) :
    ∀ᶠ g in 𝓝 (1 : GalK K), ‖sharp p 𝒪 𝐂 (g • s - s)‖ ≤ ‖(p : 𝐂)‖ ^ p ^ n := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n s)
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := K) r.1).mem_nhds (one_mem _)] with g hg
  rw [← coeff_eq_zero_iff, map_sub, sub_eq_zero, ← hr]
  exact (coeff_tiltMap _ hr).trans (congrArg _ (Subtype.ext hg))

theorem norm_teichmuller_pow_sub {x y : PreTilt 𝒪 p} (h : ‖sharp p 𝒪 𝐂 (x - y)‖ ≤ ‖(p : 𝐂)‖)
    (n : ℕ) : ‖ιb p 𝒪 𝐂 (teichmuller p (x ^ p ^ n) - teichmuller p (y ^ p ^ n))‖ ≤ ‖(p : 𝐂)‖ ^ n := by
  let I : ℕ → Ideal (Ainf p 𝒪) := fun n =>
    { carrier := {a | ‖ιb p 𝒪 𝐂 a‖ ≤ ‖(p : 𝐂)‖ ^ n}
      zero_mem' := by simp
      add_mem' := fun ha hb => by
        simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      smul_mem' := fun c a ha => by
        simpa using (mul_le_of_le_one_left (norm_nonneg _) (norm_ιb_le c)).trans ha }
  have pow : ∀ n, I 1 ^ n ≤ I n := fun n => by
    induction n with
    | zero => exact fun a _ => by simpa [I] using norm_ιb_le a
    | succ n ih =>
      rw [pow_succ]
      exact Ideal.mul_le.2 fun a ha b hb => by
        simpa [I, pow_succ] using mul_le_mul (ih ha) hb (norm_nonneg _) (by positivity)
  have hp : (p : Ainf p 𝒪) ∈ I 1 := by simpa [I] using norm_p_tiltCompletion_le
  have h1 : teichmuller p x - teichmuller p y ∈ I 1 := by
    obtain ⟨b, hb⟩ := exists_eq_teichmuller_add (teichmuller p x - teichmuller p y)
    rw [hb, show (teichmuller p x - teichmuller p y).coeff 0 = x - y by
      simpa using map_sub constantCoeff (teichmuller p x) (teichmuller p y)]
    exact add_mem (by simpa [I, norm_ιb_teichmuller] using h) (Ideal.mul_mem_right _ _ hp)
  have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp (SModEq.sub_mem.2 h1) n)
  rw [map_pow, map_pow]
  exact pow n (Ideal.pow_le_pow_right n.le_succ this)

theorem continuous_galois_smul_tiltCompletion (x : 𝐁) : Continuous fun g : GalK K => g • x := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐂)) (IsC.norm_p 𝒪)
  have hA : ∀ n a, ∀ᶠ g in 𝓝 (1 : GalK K), ‖ιb p 𝒪 𝐂 (ainfGaloisAction g a - a)‖ ≤ ‖(p : 𝐂)‖ ^ n := by
    intro n
    induction n with
    | zero => exact fun a => .of_forall fun g => (norm_ιb_le _).trans_eq (pow_zero _).symm
    | succ n ih =>
      intro a
      obtain ⟨b, hb⟩ := exists_eq_teichmuller_add a
      filter_upwards [ih b, eventually_norm_smul_sub (O := O) (rt (n + 1) (a.coeff 0)) 0] with g h1 h2
      have h3 := norm_teichmuller_pow_sub (O := O) (h2.trans_eq (by simp)) (n + 1)
      rw [← smul_pow', tiltRoot_pow₃] at h3
      rw [show ainfGaloisAction g a - a = teichmuller p (g • a.coeff 0) - teichmuller p (a.coeff 0) +
        p * (ainfGaloisAction g b - b) by
          have := congrArg (ainfGaloisAction g) hb
          simp only [map_add, map_mul, map_natCast, map_teichmuller,
            MulSemiringAction.toRingHom_apply] at this
          linear_combination this - hb, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h3 ?_)
      rw [map_mul, map_natCast, norm_mul, pow_succ']
      exact mul_le_mul norm_p_tiltCompletion_le h1 (norm_nonneg _) (norm_nonneg _)
  have one : ∀ x : 𝐁, Tendsto (fun g : GalK K => g • x) (𝓝 1) (𝓝 x) := fun x => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, a, y, e, hy⟩ := exists_near x hε
    obtain ⟨n, hn⟩ := (hp.eventually_lt_const (mul_pos (pow_pos (norm_p_tiltCompletion_pos (p := p)
      (R := AlgClosureIntegers O K) (C := CompletedAlgebraicClosure O K)) k) hε)).exists
    filter_upwards [hA n a] with g hg
    have e' : ιb p 𝒪 𝐂 (ainfGaloisAction g a - a) = p ^ k * (g • y - y) := by
      rw [map_sub, ← smul_ιb, ← e, mul_sub, smul_p_pow_mul]
    rw [e', norm_mul, norm_pow] at hg
    rw [dist_eq_norm, show g • x - x = g • (x - y) - (x - y) + (g • y - y) by rw [smul_sub]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((norm_sub_le_max _ _).trans_lt (by simp [norm_smul_tiltCompletion, hy])) ?_)
    exact lt_of_mul_lt_mul_left (hg.trans_lt hn) (by positivity)
  refine continuous_iff_continuousAt.2 fun g => ?_
  have := (one (g • x)).comp (show Tendsto (· * g⁻¹) (𝓝 g) (𝓝 1) by
    simpa using (continuous_mul_const g⁻¹).tendsto g)
  simpa [ContinuousAt, Function.comp_def, mul_smul] using this

end PeriodRingTheory
