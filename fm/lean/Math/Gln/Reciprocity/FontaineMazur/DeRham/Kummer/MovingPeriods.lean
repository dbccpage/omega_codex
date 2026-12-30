import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.TeichmullerLogarithm
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.VanishingOrder

noncomputable section

open PeriodRingTheory WittVector Filter Topology

namespace FontaineMazurTheory.DeRham.Kummer

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (GalK ℚ_[p])} (F : Family H)

local notation "𝒪" => PadicAlgClosureIntegers₄ p
local notation "𝐂" => CompletedAlgebraicClosure (PadicInt p) (Padic p)
local notation "𝐁" => BB p (PadicAlgClosureIntegers₄ p) (CompletedAlgebraicClosure (PadicInt p) (Padic p))
local notation "ϖ" => pFlat₂ p (PadicInt p) (Padic p)

theorem algebraMap_integers_injective : Function.Injective (algebraMap 𝒪 𝐂) := (toC _ _).injective.comp Subtype.val_injective

theorem mk_eq_coeff {y : PreTilt 𝒪 p} {n : ℕ} {a : 𝒪}
    (h : ‖sharp p 𝒪 𝐂 (rt n y) - algebraMap 𝒪 𝐂 a‖ ≤ ‖(p : 𝐂)‖) : Ideal.Quotient.mk _ a = PreTilt.coeff n y := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
  rw [← hr, mk_eq_mk_iff' (C := 𝐂)]
  exact norm_sub_le_of ((norm_sub_rev _ _).trans_le h) (norm_sharp_sub (hr.trans (coeff_tiltRoot n y).symm))

theorem exists_eq_of_pow_eq {k L : Type} [Field k] [IsAlgClosed k] [Field L] (i : k →+* L) {x : L} {a : k} {n : ℕ}
    (pos : 0 < n) (h : x ^ n = i a) : ∃ b, i b = x :=
  (IsAlgClosed.splits _).mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero pos a) (by simp [h])

theorem exists_algebraic_root {y : PreTilt 𝒪 p} {a : 𝒪} (h : sharp p 𝒪 𝐂 y = algebraMap 𝒪 𝐂 a) (n : ℕ) :
    ∃ b : 𝒪, algebraMap 𝒪 𝐂 b = sharp p 𝒪 𝐂 (rt n y) := by
  obtain ⟨b, hb⟩ := exists_eq_of_pow_eq (toC ℤ_[p] ℚ_[p]) (x := sharp p 𝒪 𝐂 (rt n y)) (a := a.1)
    (pow_pos (Fact.out : p.Prime).pos n) (by rw [← map_pow, tiltRoot_pow₃, h]; rfl)
  exact ⟨⟨b, norm_toCompletion_le_one_iff.1 (hb ▸ norm_sharp_le _)⟩, hb⟩

theorem pow_mul_dvd_pow_sub_pow {S : Type} [CommRing S] {x a b : S} (hx : (p : S) ∣ x) (h : x ∣ a - b) (n : ℕ) :
    (p : S) ^ n * x ∣ a ^ p ^ n - b ^ p ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ p, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ', mul_assoc]
    exact mul_dvd_mul (dvd_geom_sum₂_self ((hx.mul_left _).trans ih)) ih

namespace Family

def value : F.S →+* F.Point → 𝐂 := RingHom.pi fun s => (algebraMap 𝒪 𝐂).comp s.toRingHom

theorem value_apply (f : F.S) (s : F.Point) : F.value f s = algebraMap 𝒪 𝐂 (s f) := rfl

theorem norm_value_le (f : F.S) (s : F.Point) : ‖F.value f s‖ ≤ 1 := IsC.le_one (C := 𝐂) p (s f)

@[simp] theorem value_algebraMap (a : 𝒪) (s : F.Point) : F.value (algebraMap 𝒪 F.S a) s = algebraMap 𝒪 𝐂 a :=
  congrArg (algebraMap 𝒪 𝐂) (s.commutes a)

theorem norm_value_le_of_dvd {f : F.S} {n : ℕ} (h : (p : F.S) ^ n ∣ f) (s : F.Point) :
    ‖F.value f s‖ ≤ ‖(p : 𝐂)‖ ^ n := by
  obtain ⟨g, rfl⟩ := h
  simpa using mul_le_of_le_one_right (a := ‖(p : 𝐂)‖ ^ n) (by positivity) (F.norm_value_le g s)

theorem prime_dvd : (p : F.S) ∣ F.x := (dvd_pow_self _ two_ne_zero).trans F.small

def hol : Subring (F.Point → 𝐂) := hull p F.value.range

theorem value_mem (f : F.S) : F.value f ∈ F.hol := mem_hull ⟨f, rfl⟩ (F.norm_value_le f)

theorem isUniform : IsUniform F.hol := isUniform_hull fun c => ⟨⟨_, fun _ => le_rfl⟩, fun ε pos => by
  obtain ⟨k, hk⟩ := exists_pow_mul_le_one (p := p) c
  have ne : (p : 𝐂) ^ k ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (norm_p_pos p 𝐂))
  obtain ⟨a, ha⟩ := IsC.dense (p := p) (R := 𝒪) _ hk _ (mul_pos (norm_pos_iff.2 ne) pos)
  refine ⟨k, fun _ => algebraMap 𝒪 𝐂 a / p ^ k, ⟨algebraMap 𝒪 F.S a, funext fun s => ?_⟩,
    fun _ => le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ne)⟩
  · exact (F.value_algebraMap a s).trans (mul_div_cancel₀ _ ne).symm
  · rw [← norm_mul, mul_sub, mul_div_cancel₀ _ ne]; exact ha.le⟩

theorem exists_value_near {h : F.Point → 𝐂} (mem : h ∈ F.hol) (le : ∀ s, ‖h s‖ ≤ 1) (n : ℕ) :
    ∃ f : F.S, ∀ s, ‖h s - F.value f s‖ ≤ ‖(p : 𝐂)‖ ^ n := by
  have one (n : ℕ) : ‖(p : 𝐂)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (IsC.norm_p 𝒪).le
  obtain ⟨k, g, ⟨f, hf⟩, near⟩ := mem.2 _ (pow_pos (norm_p_pos p 𝐂) n)
  induction k generalizing f with
  | zero => exact ⟨f, by simpa [hf] using near⟩
  | succ k ih =>
    obtain ⟨f, rfl⟩ := F.dvd_of_forall f fun s => IsC.dvd (p := p) (C := 𝐂) _ _ (by
      rw [← value_apply, hf, map_natCast, pow_succ', mul_assoc]
      simpa using mul_le_of_le_one_right (norm_nonneg (p : 𝐂))
        (mul_le_one₀ (one k) (norm_nonneg _) (norm_le_of_near (le s) ((near s).trans (one n)))))
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at hf
    exact ih f (funext fun s => mul_left_cancel₀ (norm_pos_iff.1 (norm_p_pos p 𝐂)) (congrFun hf s))

theorem exists_onTilt (s : F.Point) : ∃ σ : PreTilt 𝒪 p →+* PreTilt 𝒪 p, ∀ {y n a f},
    Ideal.Quotient.mk _ a = PreTilt.coeff n y → Ideal.Quotient.mk _ f = F.ι a →
      Ideal.Quotient.mk _ (s f) = PreTilt.coeff n (σ y) := by
  let q : F.S ⧸ Ideal.span {F.x} →+* ModP 𝒪 p := Ideal.quotientMap _ s.toRingHom fun f hf =>
    Ideal.mem_span_singleton.2 (by simpa using map_dvd s (F.prime_dvd.trans (Ideal.mem_span_singleton.1 hf)))
  let r : ModP 𝒪 p →+* ModP 𝒪 p := Ideal.Quotient.lift _ (q.comp F.ι) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast]
    exact mul_eq_zero_of_left (CharP.cast_eq_zero (ModP 𝒪 p) p) _
  exact ⟨Perfection.map p r, fun ha hf => (congrArg q hf).trans (congrArg r ha)⟩

def onTilt (s : F.Point) : PreTilt 𝒪 p →+* PreTilt 𝒪 p := (F.exists_onTilt s).choose

theorem coeff_onTilt (s : F.Point) {y n a f} (ha : Ideal.Quotient.mk _ a = PreTilt.coeff n y)
    (hf : Ideal.Quotient.mk _ f = F.ι a) : Ideal.Quotient.mk _ (s f) = PreTilt.coeff n (F.onTilt s y) :=
  (F.exists_onTilt s).choose_spec ha hf

theorem norm_onTilt_sub (s : F.Point) {y n a f} (ha : Ideal.Quotient.mk _ a = PreTilt.coeff n y)
    (hf : Ideal.Quotient.mk _ f = F.ι a) : ‖sharp p 𝒪 𝐂 (rt n (F.onTilt s y)) - F.value f s‖ ≤ ‖(p : 𝐂)‖ :=
  norm_sharp_sub ((F.coeff_onTilt s ha hf).trans (coeff_tiltRoot _ _).symm)

theorem onTilt_mem (y : PreTilt 𝒪 p) : (fun s => F.onTilt s y) ∈ tilt p 𝒪 F.hol := fun n => by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (F.ι a)
  exact ⟨_, F.value_mem f, fun s => F.norm_onTilt_sub s ha hf⟩

theorem onTilt_sheet (z : F.Sheet) (y : PreTilt 𝒪 p) : F.onTilt z.point y = z.σ • y := Perfection.ext fun n => by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (F.ι a)
  refine (F.coeff_onTilt z.point ha hf).symm.trans ?_
  rw [z.point_eq hf.symm]
  exact (coeff_tiltMap (MulSemiringAction.toRingHom _ 𝒪 z.σ) ha).symm

theorem onTilt_kap (s : F.Point) {y : PreTilt 𝒪 p} (h : y ∈ kap p ℤ_[p] ℚ_[p]) : F.onTilt s y = y := by
  refine Perfection.ext fun n => ?_
  obtain ⟨c, one, ax⟩ := ax p ℤ_[p] ℚ_[p]
  have pos := div_pos (norm_p_pos p 𝐂) (one_pos.trans_le one)
  obtain ⟨a, fix, near⟩ := ax (inertia ℤ_[p] ℚ_[p]) (sharp p 𝒪 𝐂 (rt n y)) _ pos fun g hg => by
    rw [← sharp_smul, smul_tiltRoot, mem_kap.1 h g hg, sub_self, norm_zero]; exact pos.le
  rw [mul_div_cancel₀ _ (by positivity)] at near
  let b : 𝒪 := ⟨a, norm_toCompletion_le_one_iff.1 (norm_le_of_near (norm_sharp_le _) (near.trans (IsC.norm_p 𝒪).le))⟩
  have hb := mk_eq_coeff (a := b) near
  refine (F.coeff_onTilt s hb (F.ι_fixed b fun g hg => Subtype.ext (fix ⟨g, hg.2⟩)).symm).symm.trans ?_
  rw [s.commutes]
  exact hb

theorem exists_sharp_onTilt {y : PreTilt 𝒪 p} {a : 𝒪} (fix : ∀ g ∈ H, g • a = a)
    (hy : sharp p 𝒪 𝐂 y = algebraMap 𝒪 𝐂 a) :
    ∃ h ∈ F.hol, ∀ s, ‖h s‖ ≤ 1 ∧ sharp p 𝒪 𝐂 (F.onTilt s y) = sharp p 𝒪 𝐂 y + F.value F.x s * h s := by
  choose b hb using exists_algebraic_root hy
  choose f hf using fun n => Ideal.Quotient.mk_surjective (F.ι (b n))
  obtain ⟨e₀, h₀⟩ : F.x ∣ f 0 - algebraMap 𝒪 F.S a := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hf, ← F.ι_fixed a fun g hg => fix g hg.1]
    exact congrArg _ (algebraMap_integers_injective (by rw [hb, tiltRoot_zero₃, hy]))
  choose e he using fun n => pow_mul_dvd_pow_sub_pow (a := f (n + 1) ^ p) (b := f n) F.prime_dvd (by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow, hf, hf, ← map_pow]
    exact congrArg _ (algebraMap_integers_injective (by rw [map_pow, hb, hb, ← map_pow, tiltRoot_succ_pow₂]))) n
  have sum (n) : f n ^ p ^ n = algebraMap 𝒪 F.S a + F.x * (e₀ + ∑ i ∈ Finset.range n, p ^ i * e i) := by
    induction n with
    | zero => simp [← h₀]
    | succ n ih => rw [Finset.sum_range_succ, pow_succ', pow_mul]; linear_combination ih + he n
  have geom := summable_geometric_of_lt_one (norm_nonneg (p : 𝐂)) (IsC.norm_p 𝒪)
  have le (n s) := F.norm_value_le_of_dvd (dvd_mul_right ((p : F.S) ^ n) (e n)) s
  refine ⟨_, add_mem (F.value_mem e₀) (F.isUniform.tsum (fun _ => F.value_mem _) geom le), fun s => ⟨?_, ?_⟩⟩
  · exact norm_add_le_of (F.norm_value_le _ _)
      (IsUltrametricDist.norm_tsum_le_of_forall_le fun _ => F.norm_value_le _ _)
  refine tendsto_nhds_unique (l := atTop) (f := fun n => F.value (f n ^ p ^ n) s) ?_ ?_
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      geom.tendsto_atTop_zero)
    rw [norm_sub_rev, ← tiltRoot_pow₃ n (F.onTilt s y), map_pow, map_pow]
    exact norm_pow_sub_pow_le (norm_sharp_le _) (F.norm_onTilt_sub s (mk_eq_coeff (by simp [hb])) (hf n)) n
  · refine ((((geom.of_norm_bounded (le · s)).hasSum.tendsto_sum_nat.const_add _).const_mul _).const_add _).congr
      fun n => ?_
    simp only [sum, map_add, map_mul, map_sum, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, value_algebraMap, hy]

theorem exists_ratio : ∃ η ∈ tilt p 𝒪 F.hol, ∃ h ∈ F.hol, ∀ s, F.onTilt s ϖ = ϖ * η s ∧
    ‖sharp p 𝒪 𝐂 (η s) - 1‖ ≤ ‖(p : 𝐂)‖ ∧ sharp p 𝒪 𝐂 (η s) - 1 = F.value F.x s * h s := by
  obtain ⟨h, mem, e⟩ := F.exists_sharp_onTilt (y := ϖ) (a := p)
    (fun g _ => map_natCast (MulSemiringAction.toRingHom _ 𝒪 g) p) (by rw [sharp_pFlat₂, map_natCast])
  have small (s) : ‖F.value F.x s * h s‖ ≤ ‖(p : 𝐂)‖ * ‖(p : 𝐂)‖ :=
    (norm_mul_le_of_le (F.norm_value_le_of_dvd F.small s) (e s).1).trans_eq (by ring)
  choose η hη using fun s => dvd_of_norm_sharp_le (C := 𝐂) (x := F.onTilt s ϖ) (y := ϖ) (by
    rw [(e s).2, sharp_pFlat₂]
    exact norm_add_le_of le_rfl ((small s).trans (mul_le_of_le_one_right (norm_nonneg _) (IsC.norm_p 𝒪).le)))
  have key (s) : p * (sharp p 𝒪 𝐂 (η s) - 1) = F.value F.x s * h s := by
    have := (e s).2
    rw [hη, map_mul, sharp_pFlat₂] at this
    linear_combination this
  refine ⟨η, F.isUniform.mem_tilt_of_mul pflat_ne_zero (by simpa only [hη] using F.onTilt_mem ϖ), _,
    F.isUniform.const_mul (p : 𝐂)⁻¹ mem, fun s => ⟨hη s, le_of_mul_le_mul_left ?_ (norm_p_pos p 𝐂), ?_⟩⟩
  · rw [← norm_mul, key]; exact small s
  · rw [mul_left_comm, ← key, inv_mul_cancel_left₀ (norm_pos_iff.1 (norm_p_pos p 𝐂))]

theorem norm_onTilt_le (s : F.Point) (y : PreTilt 𝒪 p) : ‖sharp p 𝒪 𝐂 (F.onTilt s y)‖ ≤ ‖sharp p 𝒪 𝐂 y‖ := by
  by_contra! lt
  have pos := (norm_nonneg _).trans_lt lt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_p_pos p 𝐂) ((div_lt_one pos).2 lt)
  rw [div_pow, div_lt_iff₀ (pow_pos pos m)] at hm
  obtain ⟨a, h1, h2⟩ := exists_nat_pow_near_of_lt_one (pow_pos pos m) (pow_le_one₀ pos.le (norm_sharp_le _))
    (norm_p_pos p 𝐂) (IsC.norm_p 𝒪)
  obtain ⟨c, hc⟩ : ϖ ^ (a + 1) ∣ y ^ m := dvd_of_norm_sharp_le (C := 𝐂) <| by
    rw [map_pow, map_pow, sharp_pFlat₂, norm_pow, norm_pow, pow_succ']
    exact hm.le.trans (by gcongr)
  obtain ⟨η, -, h, -, e⟩ := F.exists_ratio
  refine h1.not_ge ?_
  rw [← norm_pow, ← map_pow, ← map_pow, hc, map_mul, map_pow, (e s).1, mul_pow, mul_assoc, map_mul, map_pow,
    sharp_pFlat₂, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_sharp_le _)

theorem exists_onPeriods : ∃ ψ : F.Point → 𝐁 →+* 𝐁,
    (∀ s a, ψ s (ιb p 𝒪 𝐂 a) = ιb p 𝒪 𝐂 (WittVector.map (F.onTilt s) a)) ∧
    (∀ b, (fun s => ψ s b) ∈ periods p 𝒪 F.hol) ∧ (∀ s b, ψ s (fr b) = fr (ψ s b)) ∧
    ∀ z : F.Sheet, ψ z.point = MulSemiringAction.toRingHom _ 𝐁 z.σ := by
  have hv := (exists_tiltValuation p 𝒪 𝐂).choose_spec
  choose ψ hψ le using fun s => exists_gaussCompletion_map (p := p) (hv := hv.1) (ρ := rad p 𝒪 𝐂) hv.1 (F.onTilt s) fun x => by
    rw [hv.2, hv.2]; exact F.norm_onTilt_le s x
  have cont (s) := continuous_of_le (le s)
  refine ⟨ψ, hψ, moving_mem_periods F.onTilt_mem hψ le, fun s => ?_, fun z => ?_⟩
  · refine DFunLike.congr_fun (gaussCompletion_ringHom_ext (f := (ψ s).comp fr) (g := fr.comp (ψ s))
      ((cont s).comp continuous_fr) (continuous_fr.comp (cont s)) fun a => ?_)
    simp only [RingHom.comp_apply, fr_ιB, hψ]
    exact congrArg _ (WittVector.ext fun n => by simp [coeff_frobenius_charP])
  · refine gaussCompletion_ringHom_ext (cont _) (continuous_const_smul_tiltCompletion z.σ) fun a => ?_
    rw [hψ]
    exact Eq.trans (congrArg _ (WittVector.ext fun n => F.onTilt_sheet z _)) (smul_ιb z.σ a).symm

end Family

end FontaineMazurTheory.DeRham.Kummer
