import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic

noncomputable section
namespace ShtukaTheory.Adic
open Function
variable {R R' : Type} [CommRing R] [Adic R] [CommRing R'] [Adic R']

theorem smodEq_iff {A : Type} [CommRing A] {a x y : A} {n : ℕ} :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Ideal A)] ↔ a ^ n ∣ x - y := by
  simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem exists_limit {x : ℕ → R} (h : ∀ m n, m ≤ n → (L R : R) ^ m ∣ x m - x n) : ∃ y, ∀ n, (L R : R) ^ n ∣ x n - y := by
  simpa only [smodEq_iff] using complete.toIsPrecomplete.prec (f := x) fun le => smodEq_iff.2 (h _ _ le)

theorem mul_pow_dvd {m n : ℕ} (h : (L R).Coprime m) {x : R} : ((L R * m : ℕ) : R) ^ n ∣ x ↔ (L R : R) ^ n ∣ x := by
  rw [Nat.cast_mul, mul_pow, ((isUnit_natCast.2 h.symm).pow n).mul_right_dvd]

theorem prod_dvd (h : (L R).Coprime (L R')) {n : ℕ} {x : R × R'} :
    ((L R * L R' : ℕ) : R × R') ^ n ∣ x ↔ (L R : R) ^ n ∣ x.1 ∧ (L R' : R') ^ n ∣ x.2 := by
  rw [prod_dvd_iff, ← mul_pow_dvd h, ← mul_pow_dvd h.symm, mul_comm (L R')]; rfl

@[instance_reducible] def prod (h : (L R).Coprime (L R')) : Adic (R × R') where
  L := L R * L R'
  one_lt := one_lt_mul'' one_lt one_lt
  squarefree := (Nat.squarefree_mul h).2 ⟨squarefree, squarefree⟩
  toZMod n := (((ZMod.ringEquivCongr (mul_pow _ _ n)).trans (ZMod.chineseRemainder (h.pow n n))).symm.toRingHom).comp
    ((toZMod n).prodMap (toZMod n))
  toZMod_eq_zero n x := by
    rw [prod_dvd h, ← toZMod_eq_zero, ← toZMod_eq_zero]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.map_eq_zero_iff]
    exact Prod.ext_iff
  complete :=
    { haus' := fun x e => by
        simp only [smodEq_iff, prod_dvd h, sub_zero] at e
        exact Prod.ext (eq_zero_of_dvd fun n => (e n).1) (eq_zero_of_dvd fun n => (e n).2)
      prec' := fun x e => by
        simp only [smodEq_iff, prod_dvd h] at e ⊢
        obtain ⟨y, hy⟩ := exists_limit (x := fun n => (x n).1) fun _ _ le => (e le).1
        obtain ⟨z, hz⟩ := exists_limit (x := fun n => (x n).2) fun _ _ le => (e le).2
        exact ⟨(y, z), fun n => ⟨hy n, hz n⟩⟩ }
  regular hm e := Prod.ext (regular hm congr($e.1)) (regular hm congr($e.2))

instance padicProd (ℓ q : ℕ) [a : Fact ℓ.Prime] [b : Fact q.Prime] [h : Fact (ℓ ≠ q)] : Adic (ℤ_[ℓ] × ℤ_[q]) :=
  prod ((Nat.coprime_primes a.out b.out).2 h.out)

@[simp] theorem L_padicProd (ℓ q : ℕ) [Fact ℓ.Prime] [Fact q.Prime] [Fact (ℓ ≠ q)] : L (ℤ_[ℓ] × ℤ_[q]) = ℓ * q := rfl

section
variable (R) {ℓ : ℕ} [Fact ℓ.Prime] (h : ℓ ∣ L R)

omit [Fact ℓ.Prime] in
theorem castHom_comp_toZMod_compatible (m n : ℕ) (le : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow ℓ le) (ZMod (ℓ ^ m))).comp ((ZMod.castHom (pow_dvd_pow_of_dvd h n) _).comp (toZMod n)) =
      (ZMod.castHom (pow_dvd_pow_of_dvd h m) _).comp (toZMod m) := by
  ext x
  simp only [RingHom.comp_apply]
  rw [← natCast_val le, ← ZMod.natCast_zmod_val (toZMod n x), map_natCast, map_natCast, map_natCast, ZMod.natCast_zmod_val]

def proj : R →+* ℤ_[ℓ] := PadicInt.lift (f := fun n => (ZMod.castHom (pow_dvd_pow_of_dvd h n) _).comp (toZMod n)) (castHom_comp_toZMod_compatible R h)

variable {R} in
theorem pow_dvd_map {A : Type} [CommRing A] (f : R →+* A) {ℓ n : ℕ} (h : ℓ ∣ L R) {x : R} (e : (L R : R) ^ n ∣ x) :
    (ℓ : A) ^ n ∣ f x := (pow_dvd_pow_of_dvd (Nat.cast_dvd_cast h) n).trans (by simpa using map_dvd f e)

theorem proj_unique (f : R →+* ℤ_[ℓ]) : f = proj R h := RingHom.ext fun x => sub_eq_zero.1 <| eq_zero_of_dvd fun n => by
  simpa only [map_sub, map_natCast, sub_sub_sub_cancel_right, L_padicInt] using
    (pow_dvd_map f h (dvd_sub_val n x)).sub (pow_dvd_map (proj R h) h (dvd_sub_val n x))
end

variable (R) in
def Factor : Type := (L R).primeFactors

instance Factor.fintype : Fintype (Factor R) := inferInstanceAs (Fintype (L R).primeFactors)
def Factor.p (ℓ : Factor R) : ℕ := ℓ.1
theorem Factor.prime (ℓ : Factor R) : ℓ.p.Prime := Nat.prime_of_mem_primeFactors ℓ.2
theorem Factor.dvd (ℓ : Factor R) : ℓ.p ∣ L R := Nat.dvd_of_mem_primeFactors ℓ.2
instance Factor.fact (ℓ : Factor R) : Fact ℓ.p.Prime := ⟨ℓ.prime⟩

theorem Factor.coprime {ℓ q : Factor R} (h : ℓ ≠ q) : ℓ.p.Coprime q.p :=
  (Nat.coprime_primes ℓ.prime q.prime).2 fun e => h (Subtype.ext e)

theorem Factor.prod_eq : ∏ ℓ : Factor R, ℓ.p = L R :=
  (Finset.prod_coe_sort (L R).primeFactors fun p => p).trans (Nat.prod_primeFactors_of_squarefree squarefree)

theorem pow_dvd_iff_proj {n : ℕ} {x : R} : (L R : R) ^ n ∣ x ↔ ∀ ℓ : Factor R, (ℓ.p : ℤ_[ℓ.p]) ^ n ∣ proj R ℓ.dvd x := by
  refine ⟨fun h ℓ => pow_dvd_map _ ℓ.dvd h, fun h => ?_⟩
  rw [dvd_iff_dvd_of_dvd_sub (dvd_sub_val n x), dvd_natCast]
  have e (ℓ : Factor R) : ℓ.p ^ n ∣ (toZMod n x).val := (dvd_natCast (R := ℤ_[ℓ.p])).1 <| by
    simpa only [map_sub, map_natCast, sub_sub_cancel, L_padicInt] using (h ℓ).sub (pow_dvd_map (proj R ℓ.dvd) ℓ.dvd (dvd_sub_val n x))
  have := Fintype.prod_dvd_of_isRelPrime (fun _ _ h => Nat.coprime_iff_isRelPrime.1 ((Factor.coprime h).pow n n)) e
  rwa [Finset.prod_pow, show ∏ ℓ : Factor R, ℓ.p = L R from Factor.prod_eq] at this

theorem exists_proj_eq (y : ∀ ℓ : Factor R, ℤ_[ℓ.p]) : ∃ x, ∀ ℓ, proj R ℓ.dvd x = y ℓ := by
  have (n : ℕ) : ∃ m : ℕ, ∀ ℓ, (ℓ.p : ℤ_[ℓ.p]) ^ n ∣ m - y ℓ := by
    obtain ⟨m, h⟩ := Nat.chineseRemainderOfFinset (fun ℓ => (toZMod n (y ℓ)).val) (fun ℓ => ℓ.p ^ n) .univ
      (fun ℓ _ => pow_ne_zero _ ℓ.prime.ne_zero) fun _ _ _ _ h => (Factor.coprime h).pow n n
    refine ⟨m, fun ℓ => (toZMod_eq_iff (R := ℤ_[ℓ.p])).1 ?_⟩
    rw [map_natCast, ← ZMod.natCast_zmod_val (toZMod n (y ℓ)), ZMod.natCast_eq_natCast_iff]
    exact h ℓ (Finset.mem_univ _)
  choose m hm using this
  obtain ⟨x, hx⟩ := exists_limit (x := fun n => (m n : R)) fun a b le => pow_dvd_iff_proj.2 fun ℓ => by
    simpa using (hm a ℓ).sub ((pow_dvd_pow _ le).trans (hm b ℓ))
  refine ⟨x, fun ℓ => sub_eq_zero.1 (eq_zero_of_dvd fun n => ?_)⟩
  simpa using (hm n ℓ).sub (pow_dvd_map (proj R ℓ.dvd) ℓ.dvd (hx n))

variable (R) in
def factors : R ≃+* ∀ ℓ : Factor R, ℤ_[ℓ.p] :=
  .ofBijective (RingHom.pi fun ℓ => proj R ℓ.dvd)
    ⟨(injective_iff_map_eq_zero _).2 fun _ h => eq_zero_of_dvd fun _ => pow_dvd_iff_proj.2 fun ℓ =>
      ⟨0, (congrFun h ℓ).trans (mul_zero _).symm⟩, fun y => (exists_proj_eq y).imp fun _ => funext⟩

@[simp] theorem factors_apply (x : R) (ℓ : Factor R) : factors R x ℓ = proj R ℓ.dvd x := rfl

theorem ext_proj {x y : R} (h : ∀ ℓ : Factor R, proj R ℓ.dvd x = proj R ℓ.dvd y) : x = y := (factors R).injective (funext h)

instance (priority := 50) isPrincipalIdealRing : IsPrincipalIdealRing R := .of_surjective (factors R).symm (factors R).symm.surjective

end ShtukaTheory.Adic
