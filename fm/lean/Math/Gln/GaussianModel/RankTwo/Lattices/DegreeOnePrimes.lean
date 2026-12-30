import Gln.GaussianModel.RankTwo.Lattices.AngleTorus

noncomputable section
namespace RankTwoForms
open NumberField IsDedekindDomain Function Filter

private theorem encard_over_le {K ι : Type} [Field K] [NumberField K] {v : ι → HeightOneSpectrum (𝓞 K)} (i : Injective v) (q : ℕ) :
    {p | (v p).asIdeal.absNorm = q}.encard ≤ Module.finrank ℚ K := by
  obtain ⟨s, h⟩ := ((Ideal.finite_setOfPred_absNorm_eq q).preimage (f := fun p => (v p).asIdeal) fun _ _ _ _ h => i (HeightOneSpectrum.ext h)).exists_finset_coe
  have e p (m : p ∈ s) : (v p).asIdeal.absNorm = q := h.le m
  refine (congrArg Set.encard h).ge.trans ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, m⟩
  · simp
  have : ∏ p ∈ s, (v p).asIdeal ∣ Ideal.span {algebraMap ℤ (𝓞 K) q} := Finset.prod_dvd_of_coprime
    (fun p _ r _ n => HeightOneSpectrum.isCoprime_of_ne _ _ (i.ne n)) fun p m => Ideal.dvd_span_singleton.2 (by simpa [← e p m] using (v p).asIdeal.absNorm_mem)
  have := map_dvd Ideal.absNorm this
  rw [map_prod, Finset.prod_eq_pow_card e, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at this
  simpa using (Nat.pow_dvd_pow_iff_le_right (e p m ▸ NumberField.HeightOneSpectrum.one_lt_absNorm (v p))).1 this

private theorem sum_over_le {ι κ : Type} [DecidableEq κ] {g : ι → κ} {n : ℕ} (c : ∀ q, {p | g p = q}.encard ≤ n) (S : Finset ι) {f : κ → ℝ}
    (h : ∀ p ∈ S, 0 ≤ f (g p)) : ∑ p ∈ S, f (g p) ≤ n * ∑ q ∈ S.image g, f q := by
  rw [Finset.sum_comp, Finset.mul_sum]
  refine Finset.sum_le_sum (Finset.forall_mem_image.2 fun p m => (nsmul_eq_mul ..).trans_le (mul_le_mul_of_nonneg_right ?_ (h p m)))
  have := (Set.encard_mono (a := (S.filter (g · = g p) : Set ι)) fun _ m => (Finset.mem_filter.1 m).2).trans (c (g p))
  rw [Set.encard_coe_eq_coe_finsetCard] at this; exact_mod_cast this

structure SplitPrime where
  val : ℕ
  prop : val.Prime
  emb : Fld →+* @Padic val ⟨prop⟩

namespace SplitPrime
attribute [coe] val
instance : CoeOut SplitPrime ℕ := ⟨val⟩
instance instMeasurableSpace : MeasurableSpace SplitPrime := ⊤
variable (p : SplitPrime) {a : FldInt} {k : ℕ}
instance : Fact p.1.Prime := ⟨p.2⟩

def toPadic : Fld →+* ℚ_[p.1] := p.emb
theorem norm_int_le (a : FldInt) : ‖p.toPadic a‖ ≤ 1 := by
  obtain ⟨x, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((a.isIntegral_coe.map p.toPadic.toIntAlgHom).tower_top (A := ℤ_[p.1]))
  exact (congrArg norm e).ge.trans x.2
def toPadicInt : FldInt →+* ℤ_[p.1] := (p.toPadic.comp (algebraMap _ _)).codRestrict (PadicInt.subring p.1) p.norm_int_le
@[simp] theorem coe_toPadicInt (a) : (p.toPadicInt a : ℚ_[p.1]) = p.toPadic a := rfl
def residue : FldInt →+* ZMod p.1 := PadicInt.toZMod.comp p.toPadicInt
def residuePow (k : ℕ) : FldInt →+* ZMod (p.1 ^ k) := (PadicInt.toZModPow k).comp p.toPadicInt
def abv : AbsoluteValue Fld ℝ := (NormedField.toAbsoluteValue _).comp p.toPadic.injective
theorem abv_apply (x) : p.abv x = ‖p.toPadic x‖ := rfl
def ideal : HeightOneSpectrum FldInt := ⟨RingHom.ker p.residue, RingHom.ker_isPrime _, (Submodule.ne_bot_iff _).2 ⟨p.1, by simp, mod_cast p.2.ne_zero⟩⟩

theorem mem_ideal : a ∈ p.ideal.asIdeal ↔ p.residue a = 0 := .rfl
theorem residuePow_eq_zero : p.residuePow k a = 0 ↔ ‖p.toPadic a‖ ≤ (p.1 ^ k : ℝ)⁻¹ := by
  rw [← zpow_natCast, ← zpow_neg]
  exact (SetLike.ext_iff.1 (PadicInt.ker_toZModPow k) _).trans (PadicInt.norm_le_pow_iff_mem_span_pow (p.toPadicInt a) k).symm
theorem residue_eq_zero : p.residue a = 0 ↔ ‖p.toPadic a‖ < 1 := (SetLike.ext_iff.1 PadicInt.ker_toZMod (p.toPadicInt a)).trans PadicInt.mem_nonunits
theorem absNorm_ker {n} (f : FldInt →+* ZMod n) : (RingHom.ker f).absNorm = n :=
  (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)).toEquiv).trans (Nat.card_zmod n)
@[simp] theorem absNorm_ideal : p.ideal.asIdeal.absNorm = p.1 := absNorm_ker _
theorem mem_ideal_pow : a ∈ p.ideal.asIdeal ^ k ↔ p.residuePow k a = 0 := by
  obtain ⟨I, e⟩ : RingHom.ker (p.residuePow k) ∣ p.ideal.asIdeal ^ k := by
    simp only [Ideal.dvd_iff_le, ideal, residue, residuePow, ← RingHom.comap_ker, PadicInt.ker_toZModPow, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, ← Ideal.span_singleton_pow]
    exact Ideal.le_comap_pow ..
  have := congrArg Ideal.absNorm e
  rw [e, show I = ⊤ by simpa [absNorm_ker, p.2.ne_zero] using this]; simp
theorem ideal_injective : Injective ideal := fun p q e => by
  have h k : RingHom.ker (p.residuePow k) = RingHom.ker (q.residuePow k) := by ext; simp [← mem_ideal_pow, e]
  have v : p.1 = q.1 := by rw [← absNorm_ideal, e, absNorm_ideal]
  cases p; cases q; cases v; congr
  exact IsFractionRing.ringHom_ext (A := FldInt) fun a => congrArg Subtype.val <| RingHom.congr_fun
    (PadicInt.toZModPow_eq_iff_ext (hp_prime := ⟨‹_›⟩).1 fun k => ZMod.ringHom_eq_of_ker_eq _ _ (h k)) a
theorem abv_injective : Injective abv := fun p q e => ideal_injective (by ext; simp only [mem_ideal, residue_eq_zero, ← abv_apply, e])
theorem exists_ideal_eq {v : HeightOneSpectrum FldInt} (P : v.asIdeal.absNorm.Prime) (u : (v.asIdeal.absNorm : FldInt) ∉ v.asIdeal ^ 2) :
    ∃ p : SplitPrime, p.ideal = v := by
  obtain ⟨w, e⟩ := Ideal.dvd_span_singleton.2 v.asIdeal.absNorm_mem
  generalize n : v.asIdeal.absNorm = q at *
  have := Fact.mk P
  have key k : ∃ f : FldInt →+* ZMod (q ^ k), ∀ a, f a = 0 ↔ a ∈ v.asIdeal ^ k := by
    have c : Nat.card (FldInt ⧸ v.asIdeal ^ k) = q ^ k := n ▸ map_pow Ideal.absNorm ..
    have := Nat.finite_of_card_ne_zero (c.trans_ne (NeZero.ne _))
    have := Fintype.ofFinite (FldInt ⧸ v.asIdeal ^ k)
    have z (j : ℕ) : q ^ j • (1 : FldInt ⧸ v.asIdeal ^ k) = 0 ↔ v.asIdeal ^ k ∣ v.asIdeal ^ j * w ^ j := by
      rw [← mul_pow, ← e, Ideal.span_singleton_pow, Ideal.dvd_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; simp
    have : CharP (FldInt ⧸ v.asIdeal ^ k) (q ^ k) := (CharP.addOrderOf_one _).congr _ <| by
      cases k with
      | zero => exact Nat.dvd_one.1 (addOrderOf_dvd_of_nsmul_eq_zero ((z 0).2 (dvd_mul_right ..)))
      | succ k =>
        refine addOrderOf_eq_prime_pow (fun h => u ?_) ((z _).2 (dvd_mul_right ..))
        rw [z, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ v.ne_bot)] at h
        rw [← Ideal.dvd_span_singleton, e, sq]; exact mul_dvd_mul_left _ (v.prime.dvd_of_dvd_pow h)
    exact ⟨(ZMod.ringEquiv _ (Fintype.card_eq_nat_card.trans c)).symm.toRingHom.comp (Ideal.Quotient.mk _), by simp [Ideal.Quotient.eq_zero_iff_mem]⟩
  choose f h using key
  have c k l (le : k ≤ l) : (ZMod.castHom (pow_dvd_pow q le) _).comp (f l) = f k := RingHom.ext fun a => by
    have := (h k _).2 (Ideal.pow_le_pow_right le ((h l ((f l a).val - a)).1 (by rw [map_sub, map_natCast]; simp)))
    rw [map_sub, map_natCast] at this; simpa [sub_eq_zero] using this
  have i : Injective (PadicInt.lift c) := (injective_iff_map_eq_zero _).2 fun a z => by simpa [z] using map_dvd (PadicInt.lift c) (dvd_intNorm a)
  let p : SplitPrime := ⟨q, P, IsFractionRing.lift (g := PadicInt.Coe.ringHom.comp (PadicInt.lift c)) (Subtype.val_injective.comp i)⟩
  have t : p.toPadicInt = PadicInt.lift c := RingHom.ext fun a => Subtype.ext
    (IsFractionRing.lift_algebraMap (K := Fld) (g := PadicInt.Coe.ringHom.comp (PadicInt.lift c)) (Subtype.val_injective.comp i) a)
  refine ⟨p, HeightOneSpectrum.ext (v.isMaximal.eq_of_le p.ideal.isPrime.ne_top fun a m => ?_).symm⟩
  rw [← pow_one p.ideal.asIdeal, mem_ideal_pow, residuePow, t]
  exact (RingHom.congr_fun (PadicInt.lift_spec c 1) a).trans ((h 1 a).2 (by simpa))

theorem encard_fibre_le (q : ℕ) : {p : SplitPrime | p.1 = q}.encard ≤ fldDeg := by simpa using encard_over_le ideal_injective q
theorem finite_le (x : ℝ) : {p : SplitPrime | p.1 ≤ x}.Finite :=
  ((Set.finite_Iic ⌊x⌋₊).preimage' fun q _ => Set.finite_of_encard_le_coe (encard_fibre_le q)).subset fun _ (h : _ ≤ x) => Nat.le_floor h
instance : Countable SplitPrime := Set.Countable.of_preimage_singleton (f := val) fun q => (Set.finite_of_encard_le_coe (encard_fibre_le q)).countable
def upTo (x : ℝ) : Finset SplitPrime := (finite_le x).toFinset
@[simp] theorem mem_upTo {p x} : p ∈ upTo x ↔ p.1 ≤ x := Set.Finite.mem_toFinset _
theorem sum_le (S : Finset SplitPrime) {f : ℕ → ℝ} (h : ∀ p ∈ S, 0 ≤ f p.1) : ∑ p ∈ S, f p.1 ≤ fldDeg * ∑ q ∈ S.image val, f q := sum_over_le encard_fibre_le S h
theorem sum_log_le (S : Finset SplitPrime) (n : a ≠ 0) : ∑ p ∈ S, -Real.log ‖p.toPadic a‖ ≤ Real.log (intNorm a) := by
  have e (p : SplitPrime) : ‖p.toPadic a‖ = (p.1 ^ (p.toPadicInt a).valuation : ℝ)⁻¹ :=
    (PadicInt.norm_eq_zpow_neg_valuation (x := p.toPadicInt a) (PadicInt.coe_ne_zero.1 (by rw [coe_toPadicInt]; simpa))).trans (by simp)
  have : ∏ p ∈ S, p.ideal.asIdeal ^ (p.toPadicInt a).valuation ∣ Ideal.span {a} := Finset.prod_dvd_of_coprime
    (fun p _ r _ n => (HeightOneSpectrum.isCoprime_of_ne _ _ (ideal_injective.ne n)).pow)
    fun p _ => by rw [Ideal.dvd_span_singleton, mem_ideal_pow, residuePow_eq_zero, e]
  have := Nat.le_of_dvd (n := intNorm a) (Nat.pos_of_ne_zero (by simpa)) (map_dvd Ideal.absNorm this)
  simp only [map_prod, map_pow, absNorm_ideal] at this
  simp only [e, Real.log_inv, neg_neg]
  rw [← Real.log_prod fun p _ => by simp [p.2.ne_zero]]
  exact Real.log_le_log (Finset.prod_pos fun p _ => pow_pos (mod_cast p.2.pos) _) (mod_cast this)

end SplitPrime

namespace RayPrime
variable (p : RayPrime) {a : FldInt} {k : ℕ}

def auxIdeal : Ideal FldInt := ∏ i, (datum.aux (some i)).asIdeal ^ p.natCls i
theorem span_gen_mul : Ideal.span {p.gen} = p.asIdeal * p.auxIdeal := p.span_gen_eq
theorem coe_auxIdeal : p.auxIdeal = auxPow p.cls := by
  simp only [auxIdeal, auxPow, ← FractionalIdeal.coeIdealHom_apply, map_prod, map_pow, cls_apply, zpow_natCast]
theorem mem_auxIdeal : a ∈ p.auxIdeal ↔ (a : Fld) ∈ auxPow p.cls := by simp [← coe_auxIdeal]
theorem gen_mem_auxIdeal : p.gen ∈ p.auxIdeal := (Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd (Dvd.intro_left _ p.span_gen_mul.symm))
theorem mu_pow_mem : auxMu ^ ∑ i, datum.ord i ∈ p.auxIdeal := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_le_pow_right (p.natCls_lt i).le <| Ideal.pow_mem_pow
    (Ideal.dvd_span_singleton.1 ((Finset.dvd_prod_of_mem _ (Finset.mem_univ (some i))).trans datum.span_mu.symm.dvd)) _
theorem isCoprime_of_notMem {I : Ideal FldInt} (m : a ∈ I) (n : a ∉ p.asIdeal) : IsCoprime p.asIdeal I :=
  Ideal.isCoprime_iff_sup_eq.2 (p.ideal.isMaximal.1.2 _ (left_lt_sup.2 fun l => n (l m)))
theorem isCoprime_auxIdeal : IsCoprime p.asIdeal p.auxIdeal := p.isCoprime_of_notMem p.mu_pow_mem (mt (p.ideal.isPrime.mem_of_pow_mem _) p.mu_notMem)
theorem gen_pow_dvd_iff : p.gen ^ k ∣ a ↔ a ∈ p.asIdeal ^ k ∧ a ∈ p.auxIdeal ^ k := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, span_gen_mul, mul_pow, Ideal.mul_eq_inf_of_isCoprime p.isCoprime_auxIdeal.pow]; rfl
theorem gen_dvd_iff : p.gen ∣ a ↔ a ∈ p.asIdeal ∧ a ∈ p.auxIdeal := by simpa using p.gen_pow_dvd_iff (k := 1)

theorem principal_iff {p : RayPrime} : p.Principal ↔ p.cls = 0 := ⟨(·.1), .mk⟩
instance : Decidable p.Principal := decidable_of_iff _ principal_iff.symm
@[simp] theorem cls_eq_zero [h : p.Principal] : p.cls = 0 := h.1
@[simp] theorem auxIdeal_eq_top [p.Principal] : p.auxIdeal = ⊤ := mul_left_cancel₀ p.ideal.ne_bot (by rw [← span_gen_mul, span_gen, Ideal.mul_top])

theorem exists_toPadic : ∃ e : Fld →+* ℚ_[p.1], ‖e p.gen‖ = (p.1 : ℝ)⁻¹ ∧ SplitPrime.ideal ⟨p.1, p.2, e⟩ = p.ideal := by
  obtain ⟨q, e⟩ := SplitPrime.exists_ideal_eq (v := p.ideal) (by simp [p.2]) (datum.unramified _)
  have a : p.gen ∈ q.ideal.asIdeal ^ 1 := by simpa [e] using p.gen_mem
  have b : p.gen ∉ q.ideal.asIdeal ^ 2 := by
    rw [e, ← Ideal.dvd_span_singleton, span_gen_mul, sq, mul_dvd_mul_iff_left p.ideal.ne_bot]
    exact fun d => p.ideal.irreducible.not_isUnit (p.isCoprime_auxIdeal.isUnit_of_dvd d)
  rw [q.mem_ideal_pow, q.residuePow_eq_zero] at a b
  rw [← zpow_natCast, ← zpow_neg, Padic.norm_le_pow_iff_norm_lt_pow_add_one] at b
  have v : q.1 = p.1 := by rw [← q.absNorm_ideal, e, absNorm_ideal]
  have : ‖q.toPadic p.gen‖ = (q.1 : ℝ)⁻¹ := le_antisymm (by simpa using a) (by simpa using b)
  obtain ⟨_, _, f⟩ := q
  subst v; exact ⟨f, this, e⟩
def toPadic : Fld →+* ℚ_[p.1] := p.exists_toPadic.choose
abbrev split : SplitPrime := ⟨p.1, p.2, p.toPadic⟩
def toPadicInt : FldInt →+* ℤ_[p.1] := p.split.toPadicInt
def residue : FldInt →+* ZMod p.1 := p.split.residue
def residuePow (k : ℕ) : FldInt →+* ZMod (p.1 ^ k) := p.split.residuePow k
def abv : AbsoluteValue Fld ℝ := p.split.abv

@[simp] theorem coe_toPadicInt (a) : (p.toPadicInt a : ℚ_[p.1]) = p.toPadic a := rfl
theorem residue_apply (a) : p.residue a = (p.toPadicInt a).toZMod := rfl
theorem residuePow_apply (k a) : p.residuePow k a = (p.toPadicInt a).toZModPow k := rfl
theorem abv_apply (x) : p.abv x = ‖p.toPadic x‖ := rfl
theorem norm_int_le (a : FldInt) : ‖p.toPadic a‖ ≤ 1 := p.split.norm_int_le a
@[simp] theorem norm_gen : ‖p.toPadic p.gen‖ = (p.1 : ℝ)⁻¹ := p.exists_toPadic.choose_spec.1
@[simp] theorem ideal_split : p.split.ideal = p.ideal := p.exists_toPadic.choose_spec.2
theorem split_eq_iff {p q : RayPrime} : p.split = q.split ↔ p.ideal = q.ideal := by rw [← SplitPrime.ideal_injective.eq_iff, ideal_split, ideal_split]
theorem abv_eq_iff {p q : RayPrime} : p.abv = q.abv ↔ p.ideal = q.ideal := SplitPrime.abv_injective.eq_iff.trans split_eq_iff
theorem split_injective : Injective split := fun _ _ e => ideal_injective (split_eq_iff.1 e)
theorem abv_injective : Injective abv := SplitPrime.abv_injective.comp split_injective
theorem isNonarchimedean_abv : IsNonarchimedean p.abv := fun _ _ => by simpa only [abv_apply, map_add] using Padic.nonarchimedean ..

@[simp] theorem gen_ne_zero : p.gen ≠ 0 := fun e => by simpa [e, p.2.ne_zero] using p.norm_gen.symm
@[simp] theorem toModN_gen : toModN p.gen = 1 := (congrArg Prod.snd p.val_leg).symm
theorem intNorm_gen_eq : intNorm p.gen = p.1 * auxNorm p.cls := by simpa [archNorm_int] using p.leg.archNorm_val
theorem mem_ideal : a ∈ p.asIdeal ↔ p.residue a = 0 := by rw [asIdeal, ← ideal_split]; rfl
theorem mem_ideal_pow : a ∈ p.asIdeal ^ k ↔ p.residuePow k a = 0 := by rw [asIdeal, ← ideal_split, p.split.mem_ideal_pow]; rfl
theorem mem_iff_norm : a ∈ p.asIdeal ↔ ‖p.toPadic a‖ < 1 := p.mem_ideal.trans p.split.residue_eq_zero
theorem mem_pow_iff_norm : a ∈ p.asIdeal ^ k ↔ ‖p.toPadic a‖ ≤ (p.1 ^ k : ℝ)⁻¹ := p.mem_ideal_pow.trans p.split.residuePow_eq_zero
theorem notMem_iff_norm : a ∉ p.asIdeal ↔ ‖p.toPadic a‖ = 1 := p.mem_iff_norm.not.trans (p.norm_int_le a).not_lt_iff_eq
theorem intCast_mem_pow {j : ℤ} : ↑j ∈ p.asIdeal ^ k ↔ (p.1 : ℤ) ^ k ∣ j := by rw [mem_ideal_pow, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
theorem natCast_mem {j : ℕ} : ↑j ∈ p.asIdeal ↔ p.1 ∣ j := by rw [mem_ideal, map_natCast, ZMod.natCast_eq_zero_iff]
@[simp] theorem residue_gen : p.residue p.gen = 0 := p.mem_ideal.1 p.gen_mem
@[simp] theorem residue_mu : p.residue auxMu ≠ 0 := p.mem_ideal.not.1 p.mu_notMem
@[simp] theorem norm_mu : ‖p.toPadic auxMu‖ = 1 := p.notMem_iff_norm.1 p.mu_notMem
theorem isUnit_residuePow (n : a ∉ p.asIdeal) : IsUnit (p.residuePow k a) :=
  (PadicInt.isUnit_iff (z := p.toPadicInt a).2 (p.notMem_iff_norm.1 n)).map (PadicInt.toZModPow k)
theorem mul_mem_pow_iff {b} (n : b ∉ p.asIdeal) : a * b ∈ p.asIdeal ^ k ↔ a ∈ p.asIdeal ^ k := by
  rw [mem_ideal_pow, mem_ideal_pow, map_mul, (p.isUnit_residuePow n).mul_left_eq_zero]
theorem div_gen_mem : (a / p.gen : Fld) ∈ auxPow (-p.cls) ↔ a ∈ p.asIdeal := by
  have n : auxPow p.cls ≠ 0 := fun e => by simpa [mem_auxIdeal, e] using p.gen_mem_auxIdeal
  have e := congrArg (FractionalIdeal.coeIdeal (S := nonZeroDivisors _) (P := Fld)) p.span_gen_mul
  rw [FractionalIdeal.coeIdeal_mul, coe_auxIdeal, ← mul_inv_eq_iff_eq_mul₀ n, show (auxPow p.cls)⁻¹ = auxPow (-p.cls) by simp [auxPow]] at e
  simpa [FractionalIdeal.mem_singleton_mul, ← inv_mul_eq_iff_eq_mul₀, div_eq_inv_mul] using SetLike.ext_iff.1 e (a : Fld)
theorem gen_mem_iff {p q : RayPrime} : q.gen ∈ p.asIdeal ↔ p = q := by
  refine ⟨fun h => ?_, fun e => e ▸ p.gen_mem⟩
  rw [← Ideal.span_singleton_le_iff_mem, span_gen_mul, p.ideal.isPrime.mul_le] at h
  exact ideal_injective (HeightOneSpectrum.ext (q.ideal.isMaximal.eq_of_le p.ideal.isPrime.ne_top
    (h.resolve_right fun l => p.mu_notMem (p.ideal.isPrime.mem_of_pow_mem _ (l q.mu_pow_mem)))).symm)
theorem gen_dvd_gen {p q : RayPrime} : p.gen ∣ q.gen ↔ p.ideal = q.ideal :=
  ⟨fun d => congrArg _ (gen_mem_iff.1 (p.gen_dvd_iff.1 d).1), fun e => ideal_injective e ▸ dvd_rfl⟩
theorem val_eq_of_ideal {p q : RayPrime} (e : p.ideal = q.ideal) : p.1 = q.1 := congrArg _ (ideal_injective e)
theorem exists_nat_mem (k : ℕ) (a : FldInt) : ∃ j < p.1 ^ k, a - (j : ℕ) ∈ p.asIdeal ^ k :=
  ⟨_, (p.residuePow k a).val_lt, by rw [mem_ideal_pow, map_sub, map_natCast]; simp⟩
theorem le_norm_of_mem (n : a ≠ 0) (m : a ∈ p.asIdeal) : p.1 ≤ ‖(a : Adele)‖ ^ fldDeg := le_trans
  (mod_cast p.absNorm_ideal ▸ Nat.le_of_dvd (n := intNorm a) (Nat.pos_of_ne_zero (by simpa)) (map_dvd _ (Ideal.dvd_span_singleton.2 m))) (intNorm_le a)
theorem le_norm_of_dvd (n : a ≠ 0) (d : p.gen ∣ a) : p.1 ≤ ‖(a : Adele)‖ ^ fldDeg := p.le_norm_of_mem n (p.gen_dvd_iff.1 d).1

section
variable [p.Principal]
theorem mem_iff_dvd : a ∈ p.asIdeal ↔ p.gen ∣ a := by simp [gen_dvd_iff]
theorem mem_pow_iff_dvd : a ∈ p.asIdeal ^ k ↔ p.gen ^ k ∣ a := by simp [gen_pow_dvd_iff, Ideal.top_pow]
theorem prime_gen : Prime p.gen := Ideal.prime_span_singleton_iff.1 (p.span_gen ▸ p.ideal.prime)
@[simp] theorem intNorm_gen : intNorm p.gen = p.1 := (congrArg Ideal.absNorm p.span_gen).trans p.absNorm_ideal
theorem residue_eq_zero : p.residue a = 0 ↔ p.gen ∣ a := p.mem_ideal.symm.trans p.mem_iff_dvd
theorem residuePow_eq_zero : p.residuePow k a = 0 ↔ p.gen ^ k ∣ a := p.mem_ideal_pow.symm.trans p.mem_pow_iff_dvd
theorem pow_dvd_iff : p.gen ^ k ∣ a ↔ ‖p.toPadic a‖ ≤ (p.1 ^ k : ℝ)⁻¹ := p.mem_pow_iff_dvd.symm.trans p.mem_pow_iff_norm
theorem norm_eq_one_iff : ‖p.toPadic a‖ = 1 ↔ ¬p.gen ∣ a := p.notMem_iff_norm.symm.trans p.mem_iff_dvd.not
theorem pow_dvd_intCast {j : ℤ} : p.gen ^ k ∣ j ↔ (p.1 : ℤ) ^ k ∣ j := p.mem_pow_iff_dvd.symm.trans p.intCast_mem_pow
theorem dvd_natCast {j : ℕ} : p.gen ∣ j ↔ p.1 ∣ j := p.mem_iff_dvd.symm.trans p.natCast_mem
theorem exists_nat (k : ℕ) (a : FldInt) : ∃ j < p.1 ^ k, p.gen ^ k ∣ a - (j : ℕ) := by simpa only [mem_pow_iff_dvd] using p.exists_nat_mem k a
theorem isCoprime_gen_iff : IsCoprime p.gen a ↔ a ∉ p.asIdeal := ⟨fun h m => p.prime_gen.irreducible.not_isUnit (h.isUnit_of_dvd (p.mem_iff_dvd.1 m)),
  fun n => by rw [← Ideal.isCoprime_span_singleton_iff, span_gen]; exact p.isCoprime_of_notMem (Ideal.mem_span_singleton_self a) n⟩
variable {p} in
theorem isCoprime_gen {q : RayPrime} (n : p.ideal ≠ q.ideal) : IsCoprime p.gen q.gen := p.isCoprime_gen_iff.2 fun m => n (congrArg _ (gen_mem_iff.1 m))
end

theorem exists_nu : ∃ ν ∈ p.auxIdeal, p.residue ν = 1 ∧ toModN ν = 1 ∧ (p.Principal → ν = 1) := by
  by_cases h : p.Principal
  · exact ⟨1, by simp⟩
  obtain ⟨x, m, y, n, e⟩ := p.isCoprime_auxIdeal.exists
  refine ⟨x * p.gen + y, add_mem (Ideal.mul_mem_left _ _ p.gen_mem_auxIdeal) n, ?_⟩
  simp [eq_sub_of_add_eq' e, p.mem_ideal.1 m, h]
irreducible_def nu : FldInt := p.exists_nu.choose
theorem nu_mem : p.nu ∈ p.auxIdeal := p.nu_def ▸ p.exists_nu.choose_spec.1
@[simp] theorem residue_nu : p.residue p.nu = 1 := p.nu_def ▸ p.exists_nu.choose_spec.2.1
@[simp] theorem toModN_nu : toModN p.nu = 1 := p.nu_def ▸ p.exists_nu.choose_spec.2.2.1
@[simp] theorem nu_eq_one [h : p.Principal] : p.nu = 1 := p.nu_def ▸ p.exists_nu.choose_spec.2.2.2 h
theorem nu_pow_notMem : p.nu ^ k ∉ p.asIdeal := by simp [mem_ideal]
theorem nu_notMem : p.nu ∉ p.asIdeal := by simp [mem_ideal]
@[simp] theorem nu_ne_zero : p.nu ≠ 0 := fun e => p.nu_notMem (by simp [e])
@[simp] theorem norm_nu : ‖p.toPadic p.nu‖ = 1 := p.notMem_iff_norm.1 p.nu_notMem
theorem pow_dvd_mul_nu : p.gen ^ k ∣ a * p.nu ^ k ↔ a ∈ p.asIdeal ^ k := by
  rw [gen_pow_dvd_iff, p.mul_mem_pow_iff p.nu_pow_notMem, and_iff_left (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow p.nu_mem k))]
theorem dvd_mul_nu : p.gen ∣ a * p.nu ↔ a ∈ p.asIdeal := by simpa using p.pow_dvd_mul_nu (k := 1)
theorem exists_factor (n : a ≠ 0) : ∃ k, ∃ b ∉ p.asIdeal, a * p.nu ^ k = p.gen ^ k * b := by
  obtain ⟨k, J, d, e⟩ := WfDvdMonoid.max_power_factor (a₀ := Ideal.span {a}) (by simpa) p.ideal.irreducible
  obtain ⟨b, h⟩ := p.pow_dvd_mul_nu.2 (Ideal.dvd_span_singleton.1 ⟨J, e⟩)
  refine ⟨k, b, fun m => d ?_, h⟩
  rw [← mul_dvd_mul_iff_left (pow_ne_zero k p.ideal.ne_bot), ← e, ← pow_succ, Ideal.dvd_span_singleton, ← p.mul_mem_pow_iff p.nu_pow_notMem, h, pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.gen_mem k) m

theorem abv_int_le {w : AbsoluteValue Fld ℝ} (n : IsNonarchimedean w) (a : FldInt) : w a ≤ 1 := not_lt.1 fun h => by
  obtain ⟨k, h⟩ := pow_unbounded_of_one_lt (∑ i, w (intBasis i)) h
  rw [← map_pow, ← map_pow, ← intBasis.sum_repr (a ^ k), map_sum] at h
  exact h.not_ge ((w.sum_le ..).trans (Finset.sum_le_sum fun i _ => by
    simpa using mul_le_of_le_one_left (w.nonneg (intBasis i)) (n.apply_intCast_le_one (by simp) (by simp) (by simp))))
theorem eq_abv_rpow_of_mem {w : AbsoluteValue Fld ℝ} (n : IsNonarchimedean w) (m : ∀ a ∈ p.asIdeal, w a < 1) : ∃ c > (0 : ℝ), ∀ x, w x = p.abv x ^ c := by
  have l := m _ p.gen_mem
  have o := abv_int_le n
  have u (a : FldInt) (h : a ∉ p.asIdeal) : w a = 1 := (o a).antisymm <| by
    obtain ⟨x, y, e⟩ := p.ideal.isMaximal.exists_inv h
    have := n (x * a) y
    grw [show (x * a + y : Fld) = 1 from congrArg (algebraMap _ Fld) e.2, map_mul, o x] at this
    simpa [(m y e.1).not_ge] using this
  have z : 0 < w p.gen := w.pos (by simp)
  have a : (0 : ℝ) < (p.1 : ℝ)⁻¹ := by simp [p.2.pos]
  have b : (p.1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast p.2.one_lt)
  refine ⟨_, Real.logb_pos_of_base_lt_one a b z l, fun x => ?_⟩
  have e := Real.rpow_logb a b.ne z
  generalize Real.logb _ _ = c at e
  have k (x : FldInt) : w x = p.abv x ^ c := by
    rcases eq_or_ne x 0 with rfl | n
    · simp [show c ≠ 0 by rintro rfl; simp [← e] at l]
    obtain ⟨k, y, d, h⟩ := p.exists_factor n
    rw [show (x : Fld) = p.gen ^ k * y / p.nu ^ k from eq_div_of_mul_eq (by simp) (congrArg (algebraMap _ Fld) h)]
    simp [u y d, u _ p.nu_notMem, abv_apply, p.notMem_iff_norm.1 d, ← e, Real.rpow_pow_comm a.le]
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective FldInt x
  rw [map_div₀, map_div₀, Real.div_rpow (by simp) (by simp)]; exact congrArg₂ _ (k x) (k y)
theorem eq_abv_rpow [p.Principal] {w : AbsoluteValue Fld ℝ} (n : IsNonarchimedean w) (l : w p.gen < 1) : ∃ c > (0 : ℝ), ∀ x, w x = p.abv x ^ c :=
  p.eq_abv_rpow_of_mem n fun a m => by
    obtain ⟨b, rfl⟩ := p.mem_iff_dvd.1 m
    simpa using (mul_le_of_le_one_right (w.nonneg _) (abv_int_le n b)).trans_lt l
theorem eq_abv_rpow_of_mu {w : AbsoluteValue Fld ℝ} (n : IsNonarchimedean w) (l : w p.gen < 1) (u : w auxMu = 1) : ∃ c > (0 : ℝ), ∀ x, w x = p.abv x ^ c :=
  p.eq_abv_rpow_of_mem n fun a m => by
    obtain ⟨b, e⟩ := p.gen_dvd_iff.2 ⟨Ideal.mul_mem_right _ _ m, Ideal.mul_mem_left _ a p.mu_pow_mem⟩
    rw [show w a = w p.gen * w b by simpa [u] using congrArg (w ∘ algebraMap _ Fld) e]
    exact (mul_le_of_le_one_right (w.nonneg _) (abv_int_le n b)).trans_lt l

theorem lift_cls : (rayClass p.cls).lift = p.cls := funext fun i =>
  show ((((p.natCls i : ℤ) : ZMod (datum.ord i)).val : ℕ) : ℤ) = p.natCls i by rw [Int.cast_natCast, ZMod.val_cast_of_lt (p.natCls_lt i)]
@[simp] theorem lift_frob : p.frob.lift = p.leg.log := Prod.ext rfl <| Prod.ext (funext fun i =>
  congrArg Subtype.val (AddCircle.equivIco_coe_eq ⟨(datum.turn_mem p.out i).1, (datum.turn_mem p.out i).2.trans_eq (by norm_num)⟩)) p.lift_cls
theorem frob_cls : p.frob.2.2 = rayClass p.cls := rfl
theorem principal_iff_frob {p : RayPrime} : p.Principal ↔ p.frob.2.2 = 0 :=
  ⟨fun _ => by simp [frob_cls], fun e => ⟨by rw [← lift_cls, ← frob_cls, e]; ext; simp [RayClass.lift]⟩⟩
theorem norm_turn_fst_le : ‖p.leg.log.2.1‖ ≤ 2⁻¹ := p.lift_frob ▸ Leg.norm_lift_fst_le _
theorem norm_turn_le : ‖p.leg.log.2‖ ≤ Leg.maxTurn := p.lift_frob ▸ Leg.norm_lift_le _
theorem skew_le : p.leg.skew ≤ Leg.maxSkew := Leg.skew_le_maxSkew p.norm_turn_le
theorem finite_range_cls : (Set.range cls).Finite := (Set.finite_range RayClass.lift).subset (Set.range_subset_iff.2 fun p => ⟨_, p.lift_cls⟩)
theorem one_le_auxNorm : 1 ≤ auxNorm p.cls := Real.one_le_exp (by simp only [cls_apply]; positivity)
theorem norm_gen_le : ‖(p.gen : Adele)‖ ≤ Leg.maxSkew * fldRoot p.1 ^ 2 := by
  grw [← val_leg, Leg.norm_val_le, skew_le, coe_leg, max_eq_right (one_le_pow₀ (one_le_fldRoot (mod_cast p.2.pos)))]

def inv : Adele := p.nu * p.leg⁻¹.val
theorem inv_eq [p.Principal] : p.inv = p.leg⁻¹.val := by simp [inv]
@[simp] theorem inv_snd : p.inv.2 = 1 := by simp [inv]
@[simp] theorem gen_mul_val_inv : p.gen * p.leg⁻¹.val = 1 := p.val_leg ▸ p.leg.val_mul_inv
@[simp] theorem val_inv_mul_gen : p.leg⁻¹.val * p.gen = 1 := p.val_leg ▸ p.leg.val_inv_mul
@[simp] theorem gen_mul_inv_eq : p.gen * p.inv = p.nu := by simp [inv, mul_left_comm (toAdele p.gen)]
@[simp] theorem inv_mul_gen_eq : p.inv * p.gen = p.nu := by simp [inv, mul_assoc]
theorem gen_mul_inv [p.Principal] : p.gen * p.inv = 1 := by simp
theorem inv_mul_gen [p.Principal] : p.inv * p.gen = 1 := by simp
theorem mul_inv_pow_int : (∃ b : FldInt, (b : Adele) = a * p.inv ^ k) ↔ a ∈ p.asIdeal ^ k := by
  refine (exists_congr fun c => ?_).trans p.pow_dvd_mul_nu
  rw [← (p.leg.isUnit_val.pow k).mul_left_inj, mul_assoc, ← mul_pow, val_leg, inv_mul_gen_eq, ← toAdele_inj, eq_comm, mul_comm _ c]; simp only [map_mul, map_pow]
theorem mul_inv_int : (∃ b : FldInt, (b : Adele) = a * p.inv) ↔ a ∈ p.asIdeal := by simpa using p.mul_inv_pow_int (k := 1)
theorem coe_mul_inv_pow_eq {a b : FldInt} : ((a * p.inv ^ k : Adele) : Angle) = (b * p.inv ^ k : Adele) ↔ p.residuePow k a = p.residuePow k b := by
  rw [← sub_eq_zero, ← Angle.coe_sub, ← sub_mul, ← map_sub, Angle.coe_eq_zero_iff, mul_inv_pow_int, mem_ideal_pow, map_sub, sub_eq_zero]
theorem coe_mul_inv_eq {a b : FldInt} : ((a * p.inv : Adele) : Angle) = (b * p.inv : Adele) ↔ p.residue a = p.residue b := by
  rw [← sub_eq_zero, ← Angle.coe_sub, ← sub_mul, ← map_sub, Angle.coe_eq_zero_iff, mul_inv_int, mem_ideal, map_sub, sub_eq_zero]
theorem ideal_pow_smul_eq_zero {z : Angle} : (∀ a ∈ p.asIdeal ^ k, a • z = 0) ↔ ∃ b < p.1 ^ k, (((b : ℕ) * p.inv ^ k : Adele) : Angle) = z := by
  refine ⟨fun h => ?_, fun ⟨b, _, e⟩ a m => ?_⟩
  · obtain ⟨x, rfl⟩ := Angle.coe_surjective z
    obtain ⟨a, e⟩ := (Angle.coe_eq_zero_iff (x := toAdele (p.gen ^ k) * x)).1 (h _ (Ideal.pow_mem_pow p.gen_mem k))
    obtain ⟨c, u⟩ := (ZMod.ringHom_surjective (p.residuePow k)).exists.1 (p.isUnit_residuePow (p.nu_pow_notMem (k := k))).exists_left_inv
    refine (p.exists_nat_mem k (c * a)).imp fun b ⟨l, m⟩ => ⟨l, ?_⟩
    have := h (c * p.nu ^ k - 1) (by rw [mem_ideal_pow, map_sub, map_mul, u, map_one, sub_self])
    rw [sub_smul, one_smul, sub_eq_zero] at this
    rw [mem_ideal_pow, map_sub, sub_eq_zero, ← coe_mul_inv_pow_eq, map_natCast] at m
    rw [← m, ← this, ← Angle.coe_mul]; simp only [map_mul, map_pow, e, ← gen_mul_inv_eq]; ring_nf
  · simpa only [← e, map_mul, map_natCast, mul_assoc, Angle.coe_mul] using Angle.coe_eq_zero_iff.2 (p.mul_inv_pow_int.2 (Ideal.mul_mem_right (b : FldInt) _ m))
theorem exists_short : ∃ C > 0, ∀ (p : RayPrime) j, ∃ a, p.residue a = j ∧ ‖(a : Adele)‖ ≤ C * fldRoot p.1 ^ 2 := by
  have := Leg.one_le_maxSkew; have := Adele.cellSize_pos
  refine ⟨Adele.cellSize * Leg.maxSkew, by positivity, fun p => (ZMod.ringHom_surjective p.residue).forall.2 fun a => ⟨a - Adele.floor (a * p.leg⁻¹.val) * p.gen, by simp, ?_⟩⟩
  rw [mul_assoc]
  exact le_of_eq_of_le (by simp [sub_mul, mul_assoc]) (norm_mul_le_of_le (Adele.norm_sub_floor (a * p.leg⁻¹.val)) p.norm_gen_le)
def angle : ZMod p.1 →+ Angle := .mk' (fun j => (j.val * p.inv : Adele)) fun i j => by
  simpa only [map_add, map_natCast, add_mul, Angle.coe_add] using p.coe_mul_inv_eq (a := (i + j).val) (b := i.val + j.val) |>.2 (by simp only [map_add, map_natCast]; simp)
theorem angle_residue (a : FldInt) : p.angle (p.residue a) = (a * p.inv : Adele) := by
  simpa only [map_natCast] using! p.coe_mul_inv_eq (a := (p.residue a).val) (b := a) |>.2 (by rw [map_natCast]; simp)
theorem angle_natCast (j : ℕ) : p.angle j = (j * p.inv : Adele) := by simpa using p.angle_residue j
theorem smul_angle (a : FldInt) (j) : a • p.angle j = p.angle (p.residue a * j) := by
  obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective p.residue j
  rw [← map_mul, angle_residue, angle_residue, map_mul, mul_assoc]; rfl
theorem angle_injective : Injective p.angle := (ZMod.ringHom_surjective p.residue).forall₂.2 fun a b => by simp only [angle_residue, coe_mul_inv_eq, imp_self]
theorem ideal_smul_eq_zero {z : Angle} : (∀ a ∈ p.asIdeal, a • z = 0) ↔ ∃ j, p.angle j = z := by
  refine ⟨fun h => ?_, fun ⟨j, e⟩ a m => by simp [← e, smul_angle, p.mem_ideal.1 m]⟩
  obtain ⟨b, -, e⟩ := (p.ideal_pow_smul_eq_zero (k := 1) (z := z)).1 (by simpa)
  exact ⟨b, by simpa [angle_natCast] using e⟩
theorem exists_angle_smul {z : Angle} (h : p.gen • z = 0) (m : a ∈ p.auxIdeal) : ∃ j, p.angle j = a • z := p.ideal_smul_eq_zero.1 fun b k => by
  obtain ⟨c, e⟩ := p.gen_dvd_iff.2 ⟨Ideal.mul_mem_right a _ k, Ideal.mul_mem_left _ b m⟩
  rw [smul_smul, e, mul_comm, mul_smul, h, smul_zero]
theorem gen_smul_eq_zero [p.Principal] {z : Angle} : p.gen • z = 0 ↔ ∃ j, p.angle j = z :=
  ⟨fun h => by simpa using p.exists_angle_smul (a := 1) h, fun ⟨j, e⟩ => by simp [← e, smul_angle]⟩
theorem sum_angleCharacter (m : FldInt) : ∑ j, Angle.angleCharacter m (p.angle j) = if p.residue m = 0 then p.1 else 0 := by
  split_ifs with h
  · simp [Angle.torusCharacter_apply₂, smul_angle, h]
  obtain ⟨t, n⟩ : ∃ t, Angle.angleCharacter m (p.angle t) ≠ 1 := by
    contrapose! h
    refine p.mem_ideal.1 (p.dvd_mul_nu.1 (Angle.dvd_iff_char.2 fun z k => ?_))
    obtain ⟨j, e⟩ := p.exists_angle_smul k p.nu_mem
    rw [mul_smul, ← e, ← Angle.angleCharacter_eq_one_iff, h]
  rw [Nat.cast_zero]
  exact eq_zero_of_mul_eq_self_left n (by simpa [Finset.mul_sum, Angle.angleCharacter_apply_add] using Equiv.sum_comp (.addLeft t) fun j => Angle.angleCharacter m (p.angle j))
theorem angle_spaced : ∃ C > 0, ∀ p : RayPrime, (∀ j ≠ 0, (C * fldRoot p.1 ^ 2)⁻¹ ≤ ‖p.angle j‖) ∧ ∀ z, ∃ j, ‖z - p.angle j‖ ≤ C / fldRoot p.1 ^ 2 := by
  obtain ⟨B, h⟩ := isCompact_univ.elim_directed_cover (fun B : ℕ => Angle.ofArch '' Metric.ball 0 B)
    (fun _ => Angle.isOpenQuotientMap_ofArch.isOpenMap _ Metric.isOpen_ball) (by simp [← Set.image_iUnion, Metric.iUnion_ball_nat, Angle.ofArch_surjective.range_eq])
    (Monotone.directed_le fun _ _ l => Set.image_mono (Metric.ball_subset_ball (mod_cast l)))
  have := Leg.one_le_maxSkew
  have n : auxMu ^ ∑ i, datum.ord i ≠ 0 := by simp
  have aux := mu_pow_mem
  generalize auxMu ^ _ = D at n aux
  have o := one_le_norm_toAdele n
  refine ⟨‖toAdele D‖ * Leg.maxSkew * (B + 1), by positivity, fun p => ⟨fun j n => ?_, fun z => ?_⟩⟩
  · obtain ⟨x, k, l⟩ := Angle.exists_norm_eq (p.angle j)
    obtain ⟨a, e⟩ := (Angle.coe_eq_zero_iff (x := p.gen * x)).1 (by simp [Angle.coe_mul, k, smul_angle])
    rw [inv_le_iff_one_le_mul₀' (by positivity), ← l]
    refine (one_le_norm_toAdele (a := a) fun z => n (p.angle_injective ?_)).trans ?_
    · rw [z, map_zero, ← val_leg, eq_comm, p.leg.isUnit_val.mul_right_eq_zero] at e; simp [← k, e]
    · grw [e, norm_mul_le, norm_gen_le, ← B.cast_nonneg, ← o]; simp
  obtain ⟨z, rfl⟩ := Angle.smul_surjective n z
  obtain ⟨x, m, e⟩ := h (Set.mem_univ (p.gen • z))
  obtain ⟨j, k⟩ := p.exists_angle_smul (z := z - Angle.ofArch (p.leg⁻¹.val.1 * x)) (by
    rw [smul_sub, ← Angle.ofArch_mul, ← mul_assoc, show toArch p.gen * p.leg⁻¹.val.1 = 1 from congrArg Prod.fst p.gen_mul_val_inv, one_mul, e, sub_self]) (aux p)
  have i : ‖p.leg⁻¹.val.1‖ ≤ Leg.maxSkew / fldRoot p.1 ^ 2 := ArchOf.norm_le_iff.2 fun v => by
    grw [(Leg.norm_val_apply _ v).2, Leg.skew_inv, skew_le, Leg.coe_inv, coe_leg, fldRoot_inv, inv_pow, div_eq_mul_inv]
  use j
  grw [k, ← smul_sub, Angle.norm_smul_le, sub_sub_cancel, Angle.ofArch_apply, Angle.norm_coe_le, Adele.norm_inf, norm_mul_le, i,
    (mem_ball_zero_iff.1 m).trans (lt_add_one _)]
  apply le_of_eq; ring

theorem encard_fibre_le (q : ℕ) : {p : RayPrime | p.1 = q}.encard ≤ classDeg := by
  simpa only [show ∀ p : RayPrime, _ = p.1 from absNorm_above] using encard_over_le above_injective q
theorem finite_le (x : ℝ) : {p : RayPrime | p.1 ≤ x}.Finite :=
  ((Set.finite_Iic ⌊x⌋₊).preimage' fun q _ => Set.finite_of_encard_le_coe (encard_fibre_le q)).subset fun _ (h : _ ≤ x) => Nat.le_floor h
instance : Countable RayPrime := Set.Countable.of_preimage_singleton (f := val) fun q => (Set.finite_of_encard_le_coe (encard_fibre_le q)).countable
instance instDecidableEq : DecidableEq RayPrime := Classical.decEq _
def upTo (x : ℝ) : Finset RayPrime := (finite_le x).toFinset
@[simp] theorem mem_upTo {p x} : p ∈ upTo x ↔ p.1 ≤ x := Set.Finite.mem_toFinset _
theorem tendsto_val : Tendsto val cofinite atTop := Nat.cofinite_eq_atTop ▸ .cofinite_of_finite_preimage_singleton fun q => Set.finite_of_encard_le_coe (encard_fibre_le q)
theorem eventually_iff {Q : RayPrime → Prop} : (∀ᶠ p in cofinite, Q p) ↔ ∃ P : ℕ, ∀ p : RayPrime, P ≤ p.1 → Q p :=
  ⟨fun h => ((eventually_cofinite.1 h).image val).bddAbove.elim fun P b => ⟨P + 1, fun p l => by_contra fun n => not_lt.2 (b ⟨p, n, rfl⟩) l⟩,
    fun ⟨P, h⟩ => (tendsto_val.eventually_ge_atTop P).mono h⟩
theorem sum_le (S : Finset RayPrime) {f : ℕ → ℝ} (h : ∀ p ∈ S, 0 ≤ f p.1) : ∑ p ∈ S, f p.1 ≤ classDeg * ∑ q ∈ S.image val, f q := sum_over_le encard_fibre_le S h
theorem sum_log_le (S : Finset RayPrime) (n : a ≠ 0) : ∑ p ∈ S, -Real.log ‖p.toPadic a‖ ≤ classDeg * Real.log (intNorm a) := by
  classical
  exact (sum_over_le (g := split) (fun q => (Set.encard_mono fun _ => congrArg SplitPrime.val).trans (encard_fibre_le q.1)) S (f := fun p => -Real.log ‖p.toPadic a‖)
    fun p _ => neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (p.norm_int_le a))).trans (by grw [SplitPrime.sum_log_le _ n])

end RayPrime
end RankTwoForms
