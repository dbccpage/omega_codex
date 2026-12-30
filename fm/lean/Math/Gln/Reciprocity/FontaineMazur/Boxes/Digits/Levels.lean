import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Basic
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.FontaineMazur.Traces.Uniform

noncomputable section

open NumberField Real Function Module FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Boxes.Base

variable (B : Base) {M M' : Type} [AddCommGroup M] [Module B.Adic M] [AddCommGroup M'] [Module B.Adic M']
  {k n N : ℕ} {l : M →ₗ[B.Adic] B.Adic}

theorem not_isUnit_ϖ : ¬IsUnit B.ϖ := fun h => by
  have one := InfinitePlace.prod_eq_abs_norm (B.ϖ : B.E)
  rw [show |Algebra.norm ℚ (B.ϖ : B.E)| = 1 from NumberField.isUnit_iff_norm.1 h, Rat.cast_one] at one
  have := Finset.prod_lt_prod_of_nonempty₀ (f := fun _ : InfinitePlace B.E => (1 : ℝ))
    (g := fun w => w B.ϖ ^ w.mult) (fun _ _ => one_pos)
    (fun w _ => one_lt_pow₀ (one_lt_two.trans_le (B.two_le w)) InfinitePlace.mult_ne_zero) Finset.univ_nonempty
  rw [one] at this
  simp at this

theorem card_quotient_pow (n : ℕ) :
    Nat.card (𝓞 B.E ⧸ Ideal.span {B.ϖ ^ n}) = Ideal.absNorm (Ideal.span {B.ϖ}) ^ n := by
  rw [← map_pow, Ideal.span_singleton_pow]; rfl

theorem card_digits (n : ℕ) : Nat.card (B.Digits n) = Ideal.absNorm (Ideal.span {B.ϖ}) ^ n := by
  let f : 𝓞 B.E →+ B.Digits n := (Submodule.mkQ _).toAddMonoidHom.comp (algebraMap _ B.Adic).toAddMonoidHom
  have zero (x : B.Adic) : (Submodule.Quotient.mk x : B.Digits n) = 0 ↔ B.gen ^ n ∣ x :=
    B.mk_eq_zero.trans (exists_congr fun _ => eq_comm)
  have onto : Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, h⟩ := B.exists_dvd_sub n x
    exact ⟨a, (sub_eq_zero.1 ((Submodule.Quotient.mk_sub _).symm.trans ((zero _).2 h))).symm⟩
  have ker : f.ker = (Ideal.span {B.ϖ ^ n}).toAddSubgroup := AddSubgroup.ext fun a =>
    (zero _).trans (B.gen_pow_dvd_iff.trans Ideal.mem_span_singleton.symm)
  rw [← card_quotient_pow, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f onto).toEquiv, ker]
  rfl

variable (M) in
theorem card_level [Free B.Adic M] [Module.Finite B.Adic M] (n : ℕ) :
    Nat.card (B.Level M n) = Nat.card (B.Digits n) ^ finrank B.Adic M := by
  have e : B.Level M n ≃ₗ[B.Adic] (Fin (finrank B.Adic M) → B.Adic ⧸ Ideal.span {B.gen ^ n}) :=
    QuotSMulTop.equivQuotTensor _ M ≪≫ₗ (finBasis B.Adic M).equivFun.lTensor _ ≪≫ₗ
      TensorProduct.piScalarRight _ _ _ _
  have e' : B.Digits n ≃ₗ[B.Adic] B.Adic ⧸ Ideal.span {B.gen ^ n} :=
    QuotSMulTop.equivQuotTensor _ B.Adic ≪≫ₗ TensorProduct.rid _ _
  rw [Nat.card_congr e.toEquiv, Nat.card_congr e'.toEquiv, Nat.card_fun, Nat.card_fin]

theorem gen_ne_zero : B.gen ≠ 0 := fun h => by
  have : B.ϖ ^ 2 ∣ B.ϖ ^ 1 := B.gen_pow_dvd_iff.1 (by simp [h])
  have := (pow_dvd_pow_iff B.ϖ_ne_zero B.not_isUnit_ϖ).1 this
  omega

theorem not_isUnit_gen : ¬IsUnit B.gen := fun h => B.not_isUnit_ϖ (isUnit_of_dvd_one (by simpa using (B.gen_pow_dvd_iff (a := 1)).1 (h.pow 1).dvd))

theorem log_two_le_unit : log 2 ≤ B.unit := by
  have h0 : Ideal.absNorm (Ideal.span {B.ϖ}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; simp [B.ϖ_ne_zero]
  have h1 : Ideal.absNorm (Ideal.span {B.ϖ}) ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top]; exact B.not_isUnit_ϖ
  exact log_le_log two_pos (Nat.ofNat_le_cast.2 (show 2 ≤ Ideal.absNorm (Ideal.span {B.ϖ}) by omega))

theorem unit_pos : 0 < B.unit := (log_pos one_lt_two).trans_le B.log_two_le_unit

@[simp] theorem gen_pow_smul (f : B.Level M n) : B.gen ^ n • f = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact B.mk_eq_zero.2 ⟨f, rfl⟩

variable (M n) in
theorem log_card_level [Free B.Adic M] [Module.Finite B.Adic M] :
    log (Nat.card (B.Level M n)) = finrank B.Adic M * n * B.unit := by
  rw [card_level, card_digits, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, mul_assoc]; rfl

theorem log_card_digits (n : ℕ) : log (Nat.card (B.Digits n)) = n * B.unit := by simpa using B.log_card_level B.Adic n

def char : ℕ := ringChar (IsLocalRing.ResidueField B.Adic)

theorem prime_char : B.char.Prime := by
  refine (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField B.Adic) (ringChar _)).resolve_right fun h => ?_
  have dvd := map_dvd ((IsLocalRing.residue B.Adic).comp (algebraMap _ B.Adic))
    (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {B.ϖ})))
  rw [map_natCast, RingHom.comp_apply, algebraMap_ϖ, (IsLocalRing.residue_eq_zero_iff _).2 B.not_isUnit_gen,
    zero_dvd_iff, ringChar.spec, h, zero_dvd_iff, Ideal.absNorm_eq_zero_iff] at dvd
  simp [B.ϖ_ne_zero] at dvd

theorem exists_gen_dvd : ∃ e : ℕ, B.gen ∣ (B.char : B.Adic) ^ e := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible B.Adic
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible B.gen_ne_zero hp
  refine ⟨e, he.dvd.trans (pow_dvd_pow_of_dvd ?_ _)⟩
  rw [← Ideal.mem_span_singleton, ← hp.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
  exact ringChar.Nat.cast_ringChar

variable (M n) in
theorem exists_card_level [Module.Finite B.Adic M] : ∃ e, Nat.card (B.Level M n) = B.char ^ e := by
  have := Fact.mk B.prime_char
  obtain ⟨e, c, h⟩ := B.exists_gen_dvd
  refine (IsPGroup.iff_card (G := Multiplicative (B.Level M n))).1 fun f => ⟨e * n, ?_⟩
  change B.char ^ (e * n) • f.toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul B.Adic, Nat.cast_pow, pow_mul, h, mul_pow, mul_smul, gen_pow_smul]

variable (M) in
def levelChange₃ (n N : ℕ) : B.Level M n →ₗ[B.Adic] B.Level M N :=
  Submodule.mapQ _ _ (B.gen ^ (N - n) • .id) (by
    rintro _ ⟨f, -, rfl⟩
    refine ⟨B.gen ^ (n - N) • f, trivial, ?_⟩
    change B.gen ^ N • B.gen ^ (n - N) • f = B.gen ^ (N - n) • B.gen ^ n • f
    rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
    congr 2; omega)

@[simp] theorem levelChange₃_mk (n N : ℕ) (f : M) :
    B.levelChange₃ M n N (Submodule.Quotient.mk f) = Submodule.Quotient.mk (B.gen ^ (N - n) • f) := rfl

theorem levelChange₃_map (g : M →ₗ[B.Adic] M') (f : B.Level M n) :
    B.levelChange₃ M' n N (QuotSMulTop.map _ g f) = QuotSMulTop.map _ g (B.levelChange₃ M n N f) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  simp

theorem levelChange₃_surjective (le : n ≤ N) : Surjective (B.levelChange₃ M N n) := fun f => by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨Submodule.Quotient.mk f, by simp [Nat.sub_eq_zero_of_le le]⟩

theorem mk_pow_smul_eq_zero [Free B.Adic M] (h : k + n = N) {f : M} :
    (Submodule.Quotient.mk (B.gen ^ k • f) : B.Level M N) = 0 ↔ (Submodule.Quotient.mk f : B.Level M n) = 0 := by
  rw [mk_eq_zero, mk_eq_zero, ← h]
  simp only [pow_add, mul_smul, (smul_right_injective M (pow_ne_zero k B.gen_ne_zero)).eq_iff]

theorem levelChange₃_injective [Free B.Adic M] (le : n ≤ N) : Injective (B.levelChange₃ M n N) := (injective_iff_map_eq_zero _).2 fun f h => by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact (B.mk_pow_smul_eq_zero (Nat.sub_add_cancel le)).1 h

theorem levelChange₃_eq_zero_iff (le : n ≤ N) {f : B.Level M N} :
    B.levelChange₃ M N n f = 0 ↔ ∃ f', B.gen ^ n • f' = f := by
  refine ⟨fun h => ?_, by rintro ⟨f, rfl⟩; simp⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  rw [levelChange₃_mk, Nat.sub_eq_zero_of_le le, pow_zero, one_smul, mk_eq_zero] at h
  obtain ⟨f, rfl⟩ := h
  exact ⟨Submodule.Quotient.mk f, rfl⟩

theorem pow_smul_eq_zero_iff [Free B.Adic M] (le : n ≤ N) {f : B.Level M N} :
    B.gen ^ n • f = 0 ↔ ∃ f', B.levelChange₃ M n N f' = f := by
  refine ⟨fun h => ?_, by rintro ⟨f, rfl⟩; rw [← map_smul, gen_pow_smul, map_zero]⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  obtain ⟨f, rfl⟩ := B.mk_eq_zero.1 ((B.mk_pow_smul_eq_zero (Nat.add_sub_cancel' le)).1 h)
  exact ⟨Submodule.Quotient.mk f, rfl⟩

theorem levelChange₃_levelChange₃_add (f : B.Level M n) (g : B.Level M (N - n)) :
    B.levelChange₃ M N (N - n) (B.levelChange₃ M n N f + Submodule.Quotient.mk g.out) = g := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  simp [show N - n - N = 0 by omega]

theorem pow_smul_eq_iff [Free B.Adic M] (le : n ≤ N) {f f' : B.Level M N} :
    B.gen ^ n • f = B.gen ^ n • f' ↔ B.levelChange₃ M N (N - n) f = B.levelChange₃ M N (N - n) f' := by
  rw [← sub_eq_zero, ← smul_sub, ← sub_eq_zero (a := B.levelChange₃ M _ _ f), ← map_sub]
  obtain ⟨g, h⟩ := Submodule.Quotient.mk_surjective _ (f - f')
  rw [← h, levelChange₃_mk, show N - n - N = 0 by omega, pow_zero, one_smul]
  exact B.mk_pow_smul_eq_zero (Nat.add_sub_cancel' le)

variable (M) in
theorem bijective_join [Free B.Adic M] (le : n ≤ N) :
    Bijective fun x : B.Level M n × B.Level M (N - n) =>
      B.levelChange₃ M n N x.1 + Submodule.Quotient.mk x.2.out := by
  refine ⟨fun x y h => ?_, fun f => ?_⟩
  · have snd := congrArg (B.levelChange₃ M N (N - n)) h
    simp only [levelChange₃_levelChange₃_add] at snd
    exact Prod.ext (B.levelChange₃_injective le (by simpa only [snd, add_left_inj] using h)) snd
  · have := B.levelChange₃_levelChange₃_add (0 : B.Level M n) (B.levelChange₃ M N (N - n) f)
    rw [map_zero, zero_add, ← B.pow_smul_eq_iff le, eq_comm, ← sub_eq_zero, ← smul_sub,
      B.pow_smul_eq_zero_iff le] at this
    obtain ⟨g, h⟩ := this
    exact ⟨(g, B.levelChange₃ M N (N - n) f), eq_sub_iff_add_eq.1 h⟩

variable (M) in
def join [Free B.Adic M] (le : n ≤ N) : B.Level M n × B.Level M (N - n) ≃ B.Level M N :=
  .ofBijective _ (B.bijective_join M le)

theorem join_apply [Free B.Adic M] (le : n ≤ N) (x) :
    B.join M le x = B.levelChange₃ M n N x.1 + Submodule.Quotient.mk x.2.out := rfl

@[simp] theorem levelChange₃_join [Free B.Adic M] (le : n ≤ N) (x) :
    B.levelChange₃ M N (N - n) (B.join M le x) = x.2 := B.levelChange₃_levelChange₃_add ..

theorem pow_smul_join_eq_iff [Free B.Adic M] (le : n ≤ N) {x y} :
    B.gen ^ n • B.join M le x = B.gen ^ n • B.join M le y ↔ x.2 = y.2 := by rw [B.pow_smul_eq_iff le, levelChange₃_join, levelChange₃_join]

variable (M k n) in
theorem isUniform_pow_smul [Module.Finite B.Adic M] : IsUniform fun f : B.Level M n => B.gen ^ k • f := isUniform_addMonoidHom (DistribSMul.toAddMonoidHom (B.Level M n) (B.gen ^ k))

variable (M) in
theorem logRange_pow_smul [Free B.Adic M] [Module.Finite B.Adic M] (le : k ≤ n) :
    logRange (fun f : B.Level M n => B.gen ^ k • f) = finrank B.Adic M * (n - k) * B.unit := by
  rw [logRange_congr fun _ _ => B.pow_smul_eq_iff le,
    logRange_of_surjective (B.levelChange₃_surjective (Nat.sub_le ..)), log_card_level, Nat.cast_sub le]

theorem read_smul (a : 𝓞 B.E) (f : B.Level M n) :
    B.read n l (algebraMap _ B.Adic a • f) = a • B.read n l f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  rw [← Submodule.Quotient.mk_smul, read_mk, read_mk, map_smul, smul_eq_mul, frac_mul]

theorem read_pow_smul (k : ℕ) (f : B.Level M n) : B.read n l (B.gen ^ k • f) = B.ϖ ^ k • B.read n l f := by rw [← read_smul, map_pow, algebraMap_ϖ]

@[simp] theorem smul_read (f : B.Level M n) : B.ϖ ^ n • B.read n l f = 0 := by rw [← read_pow_smul, gen_pow_smul, map_zero]

theorem read_map (g : M' →ₗ[B.Adic] M) (f : B.Level M' n) :
    B.read n l (QuotSMulTop.map _ g f) = B.read n (l ∘ₗ g) f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  rfl

theorem read_levelChange₃ (le : n ≤ N) (f : B.Level M n) : B.read N l (B.levelChange₃ M n N f) = B.read n l f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  rw [levelChange₃_mk, read_mk, read_mk, map_smul, ← B.frac_pow_mul (N - n) n, Nat.sub_add_cancel le, smul_eq_mul]

theorem read_levelChange₃_of_ge (le : n ≤ N) (f : B.Level M N) :
    B.read n l (B.levelChange₃ M N n f) = B.ϖ ^ (N - n) • B.read N l f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  rw [← B.read_levelChange₃ le, ← read_pow_smul]
  simp [Nat.sub_eq_zero_of_le le]

theorem exists_read_eq (onto : Surjective l) {a : B.Torus} (h : B.ϖ ^ n • a = 0) : ∃ f, B.read n l f = a := by
  obtain ⟨b, -, rfl⟩ := B.exists_of_len_le h le_rfl
  obtain ⟨f, hf⟩ := onto (algebraMap _ _ b)
  exact ⟨Submodule.Quotient.mk f, by rw [read_mk, hf, frac_algebraMap]⟩

theorem read_injective (n : ℕ) : Injective (B.read n (.id : B.Adic →ₗ[B.Adic] B.Adic)) := (injective_iff_map_eq_zero _).2 fun f h => by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact B.mk_eq_zero.2 ((B.frac_eq_zero.1 h).imp fun _ => Eq.symm)

@[simp] theorem toTorus_seed (z : B.Digits n) : B.toTorus (B.seed z) = B.read n .id z := B.toTorus_lift _

theorem norm_seed_le (z : B.Digits n) : ‖B.seed z‖ ≤ B.radius := B.norm_lift_le _

@[simp] theorem seed_zero : B.seed (0 : B.Digits n) = 0 := by simp [seed]

theorem exists_seed_add (z z' : B.Digits n) :
    ∃ b ∈ B.ball (3 * B.radius), B.seed (z + z') = B.seed z + B.seed z' + B.emb b := by simpa only [seed, map_add, mem_ball] using B.exists_lift_add _ _

theorem exists_seed_smul (a : 𝓞 B.E) (z : B.Digits n) : ∃ b ∈ B.ball ((‖B.emb a‖ + 1) * B.radius),
    B.seed (algebraMap _ B.Adic a • z) = B.emb a * B.seed z + B.emb b := by simpa only [seed, read_smul, mem_ball] using B.exists_lift_smul _ _

def integer (z : B.Digits n) : 𝓞 B.E := B.floor (B.radix ^ n * B.seed z)

theorem emb_integer (z : B.Digits n) : B.emb (B.integer z) = B.radix ^ n * B.seed z := by
  rw [integer, emb_floor, ← emb_ϖ, ← map_pow, ← smul_toTorus]
  simp

@[simp] theorem mk_integer (z : B.Digits n) :
    Submodule.Quotient.mk (algebraMap _ B.Adic (B.integer z)) = z := B.read_injective n (by
  rw [read_mk, LinearMap.id_apply, frac_algebraMap, emb_integer, radix_pow_mul_div_cancel, toTorus_seed])

end FontaineMazurTheory.Boxes.Base
