import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Index

noncomputable section
namespace ShtukaTheory
open Function

namespace Adic
variable (R : Type) [CommRing R] [Adic R]

theorem L_pos : 0 < L R := one_pos.trans one_lt
theorem L_ne_zero : L R ≠ 0 := (L_pos R).ne'
instance neZero_L : NeZero (L R) := ⟨L_ne_zero R⟩
theorem pow_pos (n : ℕ) : 0 < L R ^ n := Nat.pow_pos (L_pos R)
theorem one_lt_real : (1 : ℝ) < L R := by exact_mod_cast one_lt
theorem pos_real : (0 : ℝ) < L R := one_pos.trans (one_lt_real R)
@[simp] theorem L_padicInt (ℓ : ℕ) [Fact ℓ.Prime] : L ℤ_[ℓ] = ℓ := rfl

theorem toZMod_surjective (n : ℕ) : Surjective (toZMod (R := R) n) := ZMod.ringHom_surjective _

variable {R}

theorem toZMod_eq_iff {n : ℕ} {x y : R} : toZMod n x = toZMod n y ↔ (L R : R) ^ n ∣ x - y := by
  rw [← toZMod_eq_zero, map_sub, sub_eq_zero]

theorem dvd_sub_val (n : ℕ) (x : R) : (L R : R) ^ n ∣ x - (toZMod n x).val :=
  toZMod_eq_iff.1 (by rw [map_natCast, ZMod.natCast_zmod_val])

theorem dvd_intCast {n : ℕ} {m : ℤ} : (L R : R) ^ n ∣ m ↔ (L R : ℤ) ^ n ∣ m := by
  rw [← toZMod_eq_zero, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

theorem dvd_natCast {n m : ℕ} : (L R : R) ^ n ∣ m ↔ L R ^ n ∣ m := by
  rw [← toZMod_eq_zero, map_natCast, ZMod.natCast_eq_zero_iff]

theorem natCast_val {n t : ℕ} (h : t ≤ n) (x : R) : ((toZMod n x).val : ZMod (L R ^ t)) = toZMod t x := by
  rw [toZMod_eq_iff.2 ((pow_dvd_pow _ h).trans (dvd_sub_val n x)), map_natCast]

theorem val_mod {n t : ℕ} (h : t ≤ n) (x : R) : (toZMod n x).val % L R ^ t = (toZMod t x).val := by
  rw [← natCast_val h, ZMod.val_natCast]

theorem eq_zero_of_dvd {x : R} (h : ∀ n, (L R : R) ^ n ∣ x) : x = 0 :=
  complete.toIsHausdorff.haus x fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h n

instance (priority := 50) charZero : CharZero R := charZero_of_inj_zero fun m h =>
  Nat.eq_zero_of_dvd_of_lt ((dvd_natCast (R := R) (n := m)).1 (h ▸ dvd_zero _)) (Nat.lt_pow_self one_lt)

theorem isRegular_intCast {m : ℤ} (h : m ≠ 0) : IsRegular (m : R) :=
  isLeftRegular_iff_isRegular.1 fun x y e => sub_eq_zero.1 (regular h (by rw [mul_sub]; exact sub_eq_zero.2 e))

theorem isRegular_natCast {m : ℕ} (h : m ≠ 0) : IsRegular (m : R) := by
  simpa using isRegular_intCast (R := R) (Int.natCast_ne_zero.2 h)

variable (R) in
theorem isRegular_pow (n : ℕ) : IsRegular ((L R : R) ^ n) := (isRegular_natCast (L_ne_zero R)).pow n

theorem isUnit_one_add (x : R) : IsUnit (1 + L R * x) := by
  have := complete (R := R)
  rw [add_comm]
  exact Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) x

theorem isUnit_iff {x : R} : IsUnit x ↔ IsUnit (toZMod 1 x) := by
  refine ⟨.map _, fun h => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨y, rfl⟩ := toZMod_surjective R 1 y
  obtain ⟨z, e⟩ := (toZMod_eq_iff (n := 1) (x := x * y) (y := 1)).1 (by simpa using hy)
  exact isUnit_of_mul_isUnit_left (y := y) (by convert isUnit_one_add z using 1; linear_combination e)

theorem isUnit_natCast {m : ℕ} : IsUnit (m : R) ↔ m.Coprime (L R) := by
  rw [isUnit_iff, map_natCast, ZMod.isUnit_iff_coprime, pow_one]

variable (R) {M : Type} [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

include R in
theorem zsmul_injective {m : ℤ} (h : m ≠ 0) : Injective fun x : M => m • x := fun x y e =>
  (isRegular_intCast (R := R) h).isSMulRegular (M := M) (by simpa only [Int.cast_smul_eq_zsmul] using e)

theorem pow_smul_injective (n : ℕ) : Injective fun x : M => (L R : R) ^ n • x := (isRegular_pow R n).isSMulRegular

end Adic

open Adic
variable {R M M' M'' ι : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M''] {n n' t : ℕ}

theorem smul_mem_mults (x : M) : (L R : R) ^ n • x ∈ mults R M n := ⟨x, rfl⟩

theorem mults_antitone : Antitone (mults R M) := by
  rintro t n h _ ⟨y, rfl⟩
  exact ⟨(L R : R) ^ (n - t) • y, by simp [smul_smul, ← pow_add, h]⟩

@[simp] theorem mults_zero : mults R M 0 = ⊤ := eq_top_iff.2 fun x _ => ⟨x, by simp⟩

theorem mem_mults_self {x : R} : x ∈ mults R R n ↔ (L R : R) ^ n ∣ x := exists_congr fun _ => eq_comm

theorem map_mem_mults (f : M →ₗ[R] M') {x : M} (h : x ∈ mults R M n) : f x ∈ mults R M' n := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨f y, by simp⟩

theorem mem_mults_equiv (e : M ≃ₗ[R] M') {x : M} : e x ∈ mults R M' n ↔ x ∈ mults R M n :=
  ⟨fun h => by simpa using map_mem_mults e.symm.toLinearMap h, map_mem_mults e.toLinearMap⟩

theorem mem_mults_prod {x : M × M'} : x ∈ mults R (M × M') n ↔ x.1 ∈ mults R M n ∧ x.2 ∈ mults R M' n := by
  simp [mem_mults, Prod.ext_iff]

theorem mem_mults_pi {M : ι → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] {x : ∀ k, M k} :
    x ∈ mults R (∀ k, M k) n ↔ ∀ k, x k ∈ mults R (M k) n := by
  simp only [mem_mults, funext_iff, Pi.smul_apply, Classical.skolem]

theorem mem_mults_basis [Finite ι] (b : Module.Basis ι R M) {x : M} :
    x ∈ mults R M n ↔ ∀ k, (L R : R) ^ n ∣ b.repr x k := by
  simp [← mem_mults_equiv b.equivFun, mem_mults_pi, mem_mults_self]

theorem mults_eq_smul_top : mults R M n = Ideal.span {(L R : R)} ^ n • ⊤ := by
  ext x
  simp [mem_mults, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

theorem eq_zero_of_mem_mults [Module.Free R M] {x : M} (h : ∀ n, x ∈ mults R M n) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff R x).1 fun f => eq_zero_of_dvd fun n => mem_mults_self.1 (map_mem_mults f (h n))

theorem pow_smul_mem_mults [Module.IsTorsionFree R M] {x : M} :
    (L R : R) ^ t • x ∈ mults R M n ↔ x ∈ mults R M (n - t) := by
  rcases le_total n t with h | h
  · simpa [Nat.sub_eq_zero_of_le h] using mults_antitone h (smul_mem_mults x)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [mem_mults, pow_add, mul_smul, (pow_smul_injective R t).eq_iff, Nat.add_sub_cancel_left]

namespace Res

variable (R) in
abbrev mk (n : ℕ) (x : M) : Res R M n := Submodule.Quotient.mk x

theorem mk_surjective : Surjective (mk R n : M → _) := Submodule.Quotient.mk_surjective _
theorem mk_eq_zero {x : M} : mk R n x = 0 ↔ ∃ y, (L R : R) ^ n • y = x := Submodule.Quotient.mk_eq_zero _
theorem mk_eq_mk {x x' : M} : mk R n x = mk R n x' ↔ ∃ y, (L R : R) ^ n • y = x - x' := Submodule.Quotient.eq _

theorem hom_ext {X : Type*} [AddZeroClass X] {f g : Res R M n →+ X} (h : ∀ x, f (mk R n x) = g (mk R n x)) : f = g :=
  AddMonoidHom.ext (mk_surjective.forall.2 h)

theorem pow_smul_eq_zero (x : Res R M n) : (L R : R) ^ n • x = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact mk_eq_zero.2 ⟨x, rfl⟩

theorem pow_nsmul (t : ℕ) (x : M) : L R ^ t • x = (L R : R) ^ t • x := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
theorem pow_nsmul_eq_zero (x : Res R M n) : L R ^ n • x = 0 := by rw [pow_nsmul, pow_smul_eq_zero]

theorem smul_eq_nsmul (r : R) (x : Res R M n) (h : n ≤ n' := by rfl) : r • x = (toZMod n' r).val • x := by
  obtain ⟨c, e⟩ := (pow_dvd_pow _ h).trans (dvd_sub_val n' r)
  rw [← Nat.cast_smul_eq_nsmul R, ← sub_eq_zero, ← sub_smul, e, mul_smul, pow_smul_eq_zero]

theorem hom_smul (f : Res R M n →+ Res R M' n') (r : R) (x : Res R M n) : f (r • x) = r • f x := by
  rw [smul_eq_nsmul r x (le_max_left n n'), smul_eq_nsmul r (f x) (le_max_right n n'), map_nsmul]

theorem smul_mem {D : AddSubgroup (Res R M n)} (r : R) {x : Res R M n} (h : x ∈ D) : r • x ∈ D :=
  smul_eq_nsmul r x ▸ D.nsmul_mem h _

instance subsingleton_zero : Subsingleton (Res R M 0) := Submodule.Quotient.subsingleton_iff.2 mults_zero

@[simp] theorem map_mk (f : M →ₗ[R] M') (x : M) : map n f (mk R n x) = mk R n (f x) := rfl
@[simp] theorem map_id : map n (.id : M →ₗ[R] M) = .id _ := hom_ext fun _ => rfl
@[simp] theorem map_one : map n (1 : M →ₗ[R] M) = .id _ := map_id
theorem map_comp (g : M' →ₗ[R] M'') (f : M →ₗ[R] M') : map n (g ∘ₗ f) = (map n g).comp (map n f) := hom_ext fun _ => rfl
theorem map_map (g : M' →ₗ[R] M'') (f : M →ₗ[R] M') (x) : map n g (map n f x) = map n (g ∘ₗ f) x := by rw [map_comp]; rfl
@[simp] protected theorem map_zero : map n (0 : M →ₗ[R] M') = 0 := hom_ext fun _ => rfl
protected theorem map_add (f g : M →ₗ[R] M') : map n (f + g) = map n f + map n g := hom_ext fun _ => rfl
protected theorem map_neg (f : M →ₗ[R] M') : map n (-f) = -map n f := hom_ext fun _ => rfl
protected theorem map_sub (f g : M →ₗ[R] M') : map n (f - g) = map n f - map n g := hom_ext fun _ => rfl
protected theorem map_zsmul (m : ℤ) (f : M →ₗ[R] M') : map n (m • f) = m • map n f := hom_ext fun _ => rfl
protected theorem map_nsmul (m : ℕ) (f : M →ₗ[R] M') : map n (m • f) = m • map n f := hom_ext fun _ => rfl
protected theorem map_smul (r : R) (f : M →ₗ[R] M') : map n (r • f) = r • map n f := hom_ext fun _ => rfl
protected theorem map_sum {κ : Type*} (s : Finset κ) (f : κ → M →ₗ[R] M') : map n (∑ k ∈ s, f k) = ∑ k ∈ s, map n (f k) :=
  map_sum (AddMonoidHom.mk' (map n) Res.map_add) f s

theorem map_eq_map {f g : M →ₗ[R] M'} : map n f = map n g ↔ ∀ x, f x - g x ∈ mults R M' n :=
  ⟨fun h x => mk_eq_mk.1 congr($h (mk R n x)), fun h => hom_ext fun x => mk_eq_mk.2 (h x)⟩

theorem map_eq_zero {f : M →ₗ[R] M'} : map n f = 0 ↔ ∀ x, f x ∈ mults R M' n := by
  simpa using map_eq_map (n := n) (f := f) (g := 0)

theorem map_surjective {f : M →ₗ[R] M'} (h : Surjective f) : Surjective (map n f) :=
  .of_comp (g := mk R n) (mk_surjective.comp h)

theorem exists_map [Module.Projective R M] (g : Res R M n →+ Res R M' n) : ∃ f : M →ₗ[R] M', map n f = g := by
  obtain ⟨f, h⟩ := Module.projective_lifting_property (mults R M' n).mkQ
    (({ g with map_smul' := hom_smul g } : Res R M n →ₗ[R] Res R M' n) ∘ₗ (mults R M n).mkQ) mk_surjective
  exact ⟨f, hom_ext fun x => congr($h x)⟩

def congr (n : ℕ) (e : M ≃ₗ[R] M') : Res R M n ≃+ Res R M' n :=
  (map n e.toLinearMap).toAddEquiv (map n e.symm.toLinearMap) (hom_ext (by simp)) (hom_ext (by simp))

@[simp] theorem congr_apply (e : M ≃ₗ[R] M') (x) : congr n e x = map n e.toLinearMap x := rfl
@[simp] theorem congr_symm (e : M ≃ₗ[R] M') : (congr n e).symm = congr n e.symm := rfl

@[simp] theorem down_mk (h : t ≤ n) (x : M) : down R M n t (mk R n x) = mk R t x := by
  simp only [down, h, ↓reduceDIte]; rfl
@[simp] theorem down_self : down R M n n = .id _ := hom_ext (down_mk le_rfl)

theorem down_down (h : n' ≤ n) (k : t ≤ n') (x) : down R M n' t (down R M n n' x) = down R M n t x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [down_mk h, down_mk k, down_mk (k.trans h)]

theorem down_comp (h : n' ≤ n) (k : t ≤ n') : (down R M n' t).comp (down R M n n') = down R M n t :=
  AddMonoidHom.ext (down_down h k)

theorem down_map (f : M →ₗ[R] M') (x) : down R M' n t (map n f x) = map t f (down R M n t x) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  by_cases h : t ≤ n
  · simp [h]
  · simp [down, h]

theorem down_comp_map (f : M →ₗ[R] M') : (down R M' n t).comp (map n f) = (map t f).comp (down R M n t) :=
  AddMonoidHom.ext (down_map f)

theorem down_surjective (h : t ≤ n) : Surjective (down R M n t) := mk_surjective.forall.2 fun x => ⟨_, down_mk h x⟩

theorem down_eq_zero (h : t ≤ n) {x : Res R M n} : down R M n t x = 0 ↔ ∃ y, L R ^ t • y = x := by
  constructor
  · obtain ⟨x, rfl⟩ := mk_surjective x
    rw [down_mk h, mk_eq_zero]
    rintro ⟨y, rfl⟩
    exact ⟨mk R n y, pow_nsmul t _⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, pow_nsmul_eq_zero]

theorem ker_down (h : t ≤ n) : (down R M n t).ker = (L R ^ t • AddMonoidHom.id (Res R M n)).range :=
  AddSubgroup.ext fun _ => down_eq_zero h

theorem ker_down_le (h : n' ≤ n) (k : t ≤ n') : (down R M n n').ker ≤ (down R M n t).ker := fun x (e : _ = _) => by
  rw [AddMonoidHom.mem_ker, ← down_down h k, e, map_zero]

theorem pow_nsmul_eq_zero_iff [Module.IsTorsionFree R M] {x : Res R M n} : L R ^ t • x = 0 ↔ down R M n (n - t) x = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [pow_nsmul, down_mk (Nat.sub_le _ _)]
  exact mk_eq_zero.trans (pow_smul_mem_mults.trans mk_eq_zero.symm)

variable (R) in
def zmod (n : ℕ) : Res R R n ≃+ ZMod (L R ^ n) :=
  .ofBijective (QuotientAddGroup.lift (mults R R n).toAddSubgroup (toZMod n).toAddMonoidHom
    fun _ h => (toZMod_eq_zero _ _).2 (mem_mults_self.1 h) : Res R R n →+ _)
    ⟨mk_surjective.forall₂.2 fun _ _ h => mk_eq_mk.2 (mem_mults_self.2 (toZMod_eq_iff.1 h)),
      .of_comp (g := mk R n) (toZMod_surjective R n)⟩

@[simp] theorem zmod_mk (x : R) : zmod R n (mk R n x) = toZMod n x := rfl
@[simp] theorem zmod_mk' (x : R) : zmod R n (Ideal.Quotient.mk (mults R R n) x) = toZMod n x := rfl

theorem zmod_smul (r : R) (x : Res R R n) : zmod R n (r • x) = toZMod n r * zmod R n x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact map_mul (toZMod n) r x

theorem val_eq (x : Res R R n) : val x = (zmod R n x).val := by
  conv_rhs => rw [← Quotient.out_eq x]
  rfl

theorem val_mk (x : R) : val (mk R n x) = (toZMod n x).val := val_eq _
theorem val_lt (x : Res R R n) : val x < L R ^ n := ZMod.val_lt _
theorem natCast_val (x : Res R R n) : (val x : ZMod (L R ^ n)) = zmod R n x := by rw [val_eq, ZMod.natCast_zmod_val]
theorem mk_val (x : Res R R n) : mk R n (val x : R) = x := (zmod R n).injective (by rw [zmod_mk, map_natCast, natCast_val])
theorem val_injective : Injective (val : Res R R n → ℕ) := LeftInverse.injective (g := fun m : ℕ => mk R n (m : R)) mk_val
theorem val_natCast (m : ℕ) : val (mk R n (m : R)) = m % L R ^ n := by rw [val_mk, map_natCast, ZMod.val_natCast]
@[simp] theorem val_zero : val (0 : Res R R n) = 0 := by rw [val_eq, map_zero, ZMod.val_zero]
theorem val_add (x y : Res R R n) : val (x + y) = (val x + val y) % L R ^ n := by simp only [val_eq, map_add, ZMod.val_add]

theorem val_nsmul (m : ℕ) (x : Res R R n) : val (m • x) = m * val x % L R ^ n := by
  rw [← ZMod.val_natCast, Nat.cast_mul, natCast_val, val_eq, map_nsmul, nsmul_eq_mul]

theorem val_zsmul (m : ℤ) (x : Res R R n) : (val (m • x) : ℤ) = m * val x % L R ^ n := by
  rw [← Nat.cast_pow, ← ZMod.val_intCast, Int.cast_mul, Int.cast_natCast, natCast_val, val_eq, map_zsmul, zsmul_eq_mul]

theorem val_down (h : t ≤ n) (x : Res R R n) : val (down R R n t x) = val x % L R ^ t := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [down_mk h, val_mk, val_mk, val_mod h]

variable (R) in
@[simps] def fin (n : ℕ) : Res R R n ≃ Fin (L R ^ n) where
  toFun x := ⟨val x, val_lt x⟩
  invFun m := mk R n (m.1 : R)
  left_inv := mk_val
  right_inv m := Fin.ext ((val_natCast _).trans (Nat.mod_eq_of_lt m.2))

theorem map_toSpanSingleton (x : M) (b : Res R R n) : map n (.toSpanSingleton R M x) b = val b • mk R n x := by
  obtain ⟨b, rfl⟩ := mk_surjective b
  rw [val_mk, ← smul_eq_nsmul b]; rfl

variable (R M M') in
def prod (n : ℕ) : Res R (M × M') n ≃+ Res R M n × Res R M' n :=
  .ofBijective ((map n (.fst R M M')).prod (map n (.snd R M M')))
    ⟨mk_surjective.forall₂.2 fun _ _ h => mk_eq_mk.2 (mem_mults_prod.2 ⟨mk_eq_mk.1 congr($h.1), mk_eq_mk.1 congr($h.2)⟩),
      .of_comp (g := mk R n) (mk_surjective.prodMap mk_surjective)⟩

theorem prod_apply (x) : prod R M M' n x = (map n (.fst R M M') x, map n (.snd R M M') x) := rfl
@[simp] theorem prod_mk (x : M × M') : prod R M M' n (mk R n x) = (mk R n x.1, mk R n x.2) := rfl
@[simp] theorem prod_symm_mk (x : M) (y : M') : (prod R M M' n).symm (mk R n x, mk R n y) = mk R n (x, y) :=
  (AddEquiv.symm_apply_eq _).2 rfl

section
variable (R) (N : ι → Type) [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)]

def pi (n : ℕ) : Res R (∀ k, N k) n ≃+ ∀ k, Res R (N k) n :=
  .ofBijective (AddMonoidHom.pi fun k => map n (LinearMap.proj (R := R) (φ := N) k))
    ⟨mk_surjective.forall₂.2 fun _ _ h => mk_eq_mk.2 (mem_mults_pi.2 fun k => mk_eq_mk.1 (congrFun h k)),
      fun y => ⟨mk R n fun k => (y k).out, funext fun k => (y k).out_eq⟩⟩

variable {R N}
theorem pi_apply (x k) : pi R N n x k = map n (.proj k) x := rfl
@[simp] theorem pi_mk (x : ∀ k, N k) : pi R N n (mk R n x) = fun k => mk R n (x k) := rfl
@[simp] theorem pi_symm_mk (x : ∀ k, N k) : (pi R N n).symm (fun k => mk R n (x k)) = mk R n x :=
  (AddEquiv.symm_apply_eq _).2 rfl
end

def basis [Finite ι] (b : Module.Basis ι R M) (n : ℕ) : Res R M n ≃+ (ι → Res R R n) :=
  (congr n b.equivFun).trans (pi R _ n)

@[simp] theorem basis_mk [Finite ι] (b : Module.Basis ι R M) (x : M) (k : ι) :
    basis b n (mk R n x) k = mk R n (b.repr x k) := rfl

theorem basis_apply [Finite ι] (b : Module.Basis ι R M) (x) (k : ι) : basis b n x k = map n (b.coord k) x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rfl

def coords [Finite ι] (b : Module.Basis ι R M) (n : ℕ) : Res R M n ≃+ (ι → ZMod (L R ^ n)) :=
  (basis b n).trans (.piCongrRight fun _ => zmod R n)

@[simp] theorem coords_mk [Finite ι] (b : Module.Basis ι R M) (x : M) (k : ι) :
    coords b n (mk R n x) k = toZMod n (b.repr x k) := rfl

theorem sum_coords [Fintype ι] (b : Module.Basis ι R M) (x : Res R M n) : ∑ k, (coords b n x k).val • mk R n (b k) = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  refine .trans ?_ ((map_sum (mults R M n).mkQ _ _).symm.trans (congrArg (mk R n) (b.sum_repr x)))
  exact Finset.sum_congr rfl fun k _ => (smul_eq_nsmul (b.repr x k) (mk R n (b k))).symm

instance finite [Module.Finite R M] : Finite (Res R M n) := by
  obtain ⟨k, f, h⟩ := Module.Finite.exists_fin' R M
  exact .of_surjective _ ((map_surjective h).comp (coords (Pi.basisFun R (Fin k)) n).symm.surjective)

variable (R M) [Module.Free R M] [Module.Finite R M]

theorem card (n : ℕ) : Nat.card (Res R M n) = L R ^ (n * Module.finrank R M) := by
  rw [Nat.card_congr (coords (Module.finBasis R M) n).toEquiv]
  simp [pow_mul]

theorem card_self (n : ℕ) : Nat.card (Res R R n) = L R ^ n := by rw [card, Module.finrank_self, mul_one]

theorem index_ker_down (h : t ≤ n) : (down R M n t).ker.index = L R ^ (t * Module.finrank R M) := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (down_surjective h), AddSubgroup.card_top, card]

theorem card_ker_down (h : t ≤ n) : Nat.card (down R M n t).ker = L R ^ ((n - t) * Module.finrank R M) := by
  apply Nat.eq_of_mul_eq_mul_right (Adic.pow_pos R (t * Module.finrank R M))
  rw [← pow_add, ← add_mul, Nat.sub_add_cancel h, ← index_ker_down R M h, AddSubgroup.card_mul_index, card]

end Res
end ShtukaTheory
