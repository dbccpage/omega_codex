import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.Main

noncomputable section
namespace SteinbergForms.Actual.Patch
open NumberField Hasse Statement
open GaussianFoundations.Ideles hiding ord
open scoped IsMulCommutative

def span (P : Finset ℕ) (q : ℕ) : Subgroup (ZMod q)ˣ := .closure {u | ∃ p ∈ P, u.1 = p}

theorem coprime_of_ne {N p : ℕ} {ω : DirichletCharacter ℂ N} (h : ω p ≠ 0) : p.Coprime N := (ZMod.isUnit_iff_coprime ..).1 (not_imp_comm.1 ω.map_nonunit h)

theorem exists_values {P : Finset ℕ} {k : ℕ} {c : ℕ → ℂ} (prime : ∀ p ∈ P, p.Prime) (z : k ≠ 0) (h : ∀ p ∈ P, c p ^ k = 1) :
    ∃ q ≠ 0, ∃ η : DirichletCharacter ℂ q, ∀ p ∈ P, η p = c p := by
  have : NeZero (k * 2) := ⟨by omega⟩
  have card : Nat.card (rootsOfUnity (k * 2) ℂ) = k * 2 := HasEnoughRootsOfUnity.natCard_rootsOfUnity ..
  obtain ⟨E, _, _, -, ζ, _, r, -⟩ := exists_cyclotomic ℚ (k * 2)
  obtain ⟨q, q0, η, val⟩ := exists_character (card.symm ▸ r) (a := fun p : P => p) (fun p => by simpa using (prime _ p.2).ne_zero)
      (fun p => rootsOfUnity.mkOfPowEq (n := k * 2) (c p) (by rw [pow_mul, h p p.2, one_pow])) fun e x r => Finset.prod_eq_one fun p _ => by
    have := dvd_two_mul (A := ∏ p : P, p ^ e p) (x := x) (NeZero.ne (k * 2)) (by rw [card] at r; simpa using r) (prime p p.2)
    rw [Nat.factorization_prod_apply fun p _ => pow_ne_zero _ (prime _ p.2).ne_zero, mul_comm k, Nat.mul_dvd_mul_iff_left two_pos] at this
    obtain ⟨j, d⟩ : k ∣ e p := by simpa [fun p : P => (prime _ p.2).factorization, Finsupp.single_apply] using this
    ext; simp [d, pow_mul, h p p.2]
  refine ⟨q, q0, .ofUnitHom ((Subgroup.subtype _).comp η), fun p m => ?_⟩
  obtain ⟨u, e, k⟩ := val ⟨p, m⟩
  rw [← Int.cast_natCast, ← e, MulChar.ofUnitHom_coe]; simp [k]

theorem exists_roots (q : ℕ) [NeZero q] : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ζ : E) (r : IsPrimitiveRoot ζ q),
    IsCyclotomicExtension {q} ℚ E ∧ IsAbelianGalois ℚ E ∧ Function.Injective (r.autToPow ℚ) ∧ ∀ p, p.Coprime q → NoInertia E p := by
  obtain ⟨E, _, _, _⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsCyclotomicExtension {q} ℚ E :=
    ⟨CyclotomicField q ℚ, inferInstance, inferInstance, CyclotomicField.isCyclotomicExtension q ℚ⟩
  have r := IsCyclotomicExtension.zeta_spec q ℚ E
  refine ⟨E, _, ‹_›, _, r, ‹_›, IsCyclotomicExtension.isAbelianGalois {q} ℚ E, r.autToPow_injective ℚ, fun p c P _ m g k => ?_⟩
  have e := r.toInteger_isPrimitiveRoot.pow_eq_one
  have := eq_of_roots (notMem_of_coprime c m) (by rw [← smul_pow', e, smul_one]) e (k _)
  exact AlgEquiv.coe_toAlgHom_injective ((r.powerBasis ℚ).algHom_ext (by rw [r.powerBasis_gen ℚ]; exact congrArg (algebraMap (𝓞 E) E) this))

variable {n ℓ N : ℕ} {P : Finset ℕ} [NeZero N] (ω : DirichletCharacter ℂ N)

theorem exists_field [prime : Fact ℓ.Prime] (pos : 0 < n) (pr : ∀ p ∈ P, p.Prime) (ml : ℓ ∈ P) (one : ∀ p ∈ P, ω p = 1) :
    ∃ (q : ℕ) (F : Type) (_ : Field F) (_ : NumberField F), (∀ p ∈ P, p.Coprime q) ∧ IsAbelianGalois ℚ F ∧ (∃ (x : F) (d : ℕ), d ≠ 0 ∧ x ^ 2 = -d) ∧
      2 < Module.finrank ℚ F ∧ Nonempty (InertField F ℓ n) ∧ (∀ p : ℕ, p.Prime → ∀ u ∈ span P q, u.1 = p → IsFrobenius p (1 : Gal(F/F))) ∧
        (∀ v : Place F, (N : 𝓞 F) ∉ v.asIdeal → ω (pnorm v) = 1) := by
  obtain ⟨s, ps, ns⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finset (insert 2 (P ∪ N.divisors))
  obtain ⟨odd, ns⟩ := not_or.1 (mt Finset.mem_insert.2 ns)
  obtain ⟨ns, sN⟩ := Finset.notMem_union.1 ns
  have cN := (P.forall_mem_insert s (·.Coprime N)).2 ⟨(Nat.Prime.coprime_iff_not_dvd ps).2 fun d => sN (Nat.mem_divisors.2 ⟨d, NeZero.ne N⟩),
    fun p m => coprime_of_ne (ne_zero_of_eq_one (one p m))⟩
  have pr' := (P.forall_mem_insert s Nat.Prime).2 ⟨ps, pr⟩
  have primes := ((insert s P).forall_mem_insert 2 Nat.Prime).2 ⟨Nat.prime_two, pr'⟩
  have more {p} (m : p ∈ insert s P) := Finset.mem_insert_of_mem (b := 2) m
  have : NeZero (2 * (3 * n)) := ⟨by omega⟩
  obtain ⟨C, _, _, _, card⟩ : ∃ (C : Type) (_ : CommGroup C), Finite C ∧ IsCyclic C ∧ Nat.card C = 2 * (3 * n) :=
    ⟨Multiplicative (ZMod (2 * (3 * n))), inferInstance, inferInstance, inferInstance, Nat.card_zmod _⟩
  obtain ⟨γ, o⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  obtain ⟨q, q0, ψ, val⟩ : ∃ q ≠ 0, ∃ ψ : (ZMod q)ˣ →* C, ∀ p : ↥(insert 2 (insert s P)),
      ∃ u : (ZMod q)ˣ, u.1 = (p : ℤ) ∧ ψ u = (γ ^ 2) ^ if p = s then 1 else 3 := by
    obtain ⟨E, _, _, -, ζ, _, r, -⟩ := exists_cyclotomic ℚ (2 * (3 * n))
    generalize insert 2 (insert s P) = T at primes
    refine exists_character (card ▸ r) (fun p => by simpa using (primes _ p.2).ne_zero) _ fun e x r => Finset.prod_eq_one fun p _ => ?_
    have := dvd_two_mul (A := ∏ p : T, p ^ e p) (x := x) (Nat.card_pos (α := C)).ne' (by simpa using r) (primes p p.2)
    rw [Nat.factorization_prod_apply fun p _ => pow_ne_zero _ (primes _ p.2).ne_zero] at this
    rw [pow_right_comm, ← pow_mul γ, orderOf_dvd_iff_pow_eq_one.1 (o.dvd.trans (?_ : _ ∣ 2 * e p)), one_pow]
    simpa [fun p : T => (primes _ p.2).factorization, Finsupp.single_apply] using this
  replace o : orderOf (γ ^ 2) = 3 * n := by rw [orderOf_pow_of_dvd] <;> simp [o, card]
  generalize γ ^ 2 = γ at o val
  have o' : orderOf (γ ^ 3) = n := by rw [orderOf_pow_of_dvd] <;> simp [o]
  obtain ⟨r, r0, η, sign⟩ := exists_character (C := ℤˣ) (ζ := (-1 : ℚ)) (by simpa using IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide))
      (a := fun p : Option ↥(insert 2 (insert s P)) => p.elim (-1) (·)) (by rintro (_ | p); exacts [by simp, by simpa using (primes _ p.2).ne_zero]) (·.elim (-1) 1) fun e x h => by
    have p : 0 < ∏ p : ↥(insert 2 (insert s P)), (p : ℚ) ^ e p := Finset.prod_pos fun p _ => pow_pos (by simpa using (primes _ p.2).pos) _
    obtain k | k := (e none).even_or_odd
    · simpa using k.neg_one_pow
    · simp [k.neg_one_pow, -Finset.univ_eq_attach] at h; nlinarith
  have := NeZero.mk q0; have := NeZero.mk r0
  obtain ⟨E, _, _, ζ, whole, _, _, inj, no⟩ := exists_roots (q * r * N)
  have rN := whole.pow (NeZero.pos _) rfl
  have root := whole.pow (NeZero.pos _) (mul_comm _ N)
  let χ := ω.toMonoidHom.comp ((Units.coeHom _).comp (rN.autToPow ℚ))
  have value {g : Gal(E/ℚ)} {k : ℕ} (e : g (ζ ^ (q * r)) = (ζ ^ (q * r)) ^ k) : χ g = ω k := congrArg ω (by simpa using val_autToPow rN (g := g) (a := k) (by simpa using e))
  have rq := root.pow (NeZero.pos _) (mul_comm q r)
  have rr := root.pow (NeZero.pos _) rfl
  let θ := ψ.comp (rq.autToPow ℚ)
  have unit {q p : ℕ} {u : (ZMod q)ˣ} (e : u.1 = (p : ℤ)) : p.Coprime q := (ZMod.isUnit_iff_coprime ..).1 ⟨u, by simpa using e⟩
  have cop (p) (m : p ∈ insert s P) : p.Coprime q := unit (val ⟨p, more m⟩).choose_spec.1
  let ε := η.comp (rr.autToPow ℚ)
  have frob {p : ℕ} [Fact p.Prime] (c : p.Coprime (q * r * N)) : ∃ g : Gal(E/ℚ), IsFrobenius p g ∧ ∀ u : (ZMod _)ˣ, u.1 = p → whole.autToPow ℚ g = u :=
    ((no p c).exists_isFrobenius exists_rat.choose_spec).imp fun g f => ⟨f, fun u e => autToPow_eq whole (a := p) (by simpa) (by simpa using f.root c whole.pow_eq_one)⟩
  have (p) (m : p ∈ insert s P) : p.Coprime (q * r * N) ∧ ∃ g : Gal(E/ℚ), IsFrobenius p g ∧ ε g = 1 ∧ χ g = ω p ∧ ∀ u : (ZMod _)ˣ, u.1 = p → whole.autToPow ℚ g = u := by
    have := Fact.mk (pr' p m)
    obtain ⟨u, e, k⟩ := sign (some ⟨p, more m⟩)
    have c : p.Coprime r := (ZMod.isUnit_iff_coprime ..).1 ⟨u, by simpa using e⟩
    have all := ((cop p m).mul_right c).mul_right (cN p m)
    obtain ⟨g, f, same⟩ := frob all
    exact ⟨all, g, f, (congrArg η (autToPow_eq rr e (by simpa using f.root c rr.pow_eq_one))).trans k, value (f.root (cN p m) rN.pow_eq_one), same⟩
  choose! all φ fr even char same using this
  replace val (p) (m : p ∈ insert s P) : θ (φ p) = γ ^ if p = s then 1 else 3 :=
    have := Fact.mk (pr' p m)
    have ⟨u, e, k⟩ := val ⟨p, more m⟩
    (congrArg ψ (autToPow_eq rq e (by simpa using (fr p m).root (cop p m) rq.pow_eq_one))).trans k
  let H := (Subgroup.zpowers (γ ^ 3)).comap θ ⊓ (ε.ker ⊓ χ.ker)
  obtain ⟨F, _, _, _, d, res, ext, fix⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F E), Module.finrank ℚ F = H.index ∧
      (∀ g : Gal(E/F), g.restrictScalars ℚ ∈ H) ∧ (∀ g ∈ H, ∃ h : Gal(E/F), h.restrictScalars ℚ = g) ∧ ∀ x, (∀ g ∈ H, g x = x) → ∃ y, algebraMap F E y = x := by
    let F := IntermediateField.fixedField H
    have e := IntermediateField.fixingSubgroup_fixedField H
    exact ⟨F, inferInstance, inferInstance, inferInstance, F.finrank_eq_fixingSubgroup_index.trans (congrArg _ e), fun g => e.le g.commutes,
      fun g m => ⟨⟨g.toEquiv, map_mul g, map_add g, fun x => x.2 ⟨g, m⟩⟩, rfl⟩, fun x h => ⟨⟨x, fun g => h g g.2⟩, rfl⟩⟩
  have three (p) (m : p ∈ P) : θ (φ p) = γ ^ 3 := by simpa [ne_of_mem_of_not_mem m ns] using val p (P.mem_insert_of_mem m)
  have mem (p) (m : p ∈ P) : φ p ∈ H := have k := P.mem_insert_of_mem (b := s) m; ⟨⟨1, by simp [three p m]⟩, even p k, (char p k).trans (one p m)⟩
  refine ⟨_, F, _, ‹_›, fun p m => all p (P.mem_insert_of_mem m), .tower_bot ℚ F E, ?_, ?_, ?_, fun p prime u m e => ?_, fun v n => ?_⟩
  · obtain ⟨u, e, k⟩ := sign none
    obtain ⟨x, d, z, e, f⟩ := exists_imaginary rr r0 ε fun g h => (congrArg η (autToPow_eq rr e (h.trans (zpow_neg_one _).symm))).trans k
    obtain ⟨y, rfl⟩ := fix x fun g m => f g m.2.1
    exact ⟨y, d, z, (algebraMap F E).injective (by simpa)⟩
  · have := o' ▸ orderOf_dvd_of_mem_zpowers (H.pow_index_mem (φ s)).1
    rw [orderOf_dvd_iff_pow_eq_one, map_pow, val s (by simp), ← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at this
    exact Nat.le_of_dvd Module.finrank_pos (Nat.dvd_of_mul_dvd_mul_right pos (by simpa [o, d] using this))
  · obtain ⟨g, e⟩ := ext _ (mem ℓ ml)
    have f : IsFrobenius ℓ (g.restrictScalars ℚ) := e ▸ fr ℓ (P.mem_insert_of_mem ml)
    replace e := (congrArg θ e).trans (three ℓ ml)
    exact (exists_inertField (σ := g) (θ.comp (.mk' (fun g : Gal(E/F) => g.restrictScalars ℚ) fun _ _ => rfl)) f ((congrArg _ e).trans o') fun g =>
      (congrArg Subgroup.zpowers e).ge (res g).1).nonempty
  · have := Fact.mk prime
    obtain ⟨g, f, k⟩ := frob ((ZMod.isUnit_iff_coprime ..).1 ⟨u, e⟩)
    replace m : u ∈ H.map (whole.autToPow ℚ) := (Subgroup.closure_le _).2 (by rintro u ⟨p, m, e⟩; exact ⟨φ p, mem p m, same p (P.mem_insert_of_mem m) u e⟩) m
    obtain ⟨g, rfl⟩ := ext g ((Subgroup.mem_map_iff_mem inj).1 (k u e ▸ m))
    exact IsFrobenius.base (σ := g) f
  · have := IsGalois.tower_top_of_isGalois ℚ F E
    obtain ⟨Q, _, o⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E)
    obtain ⟨g, k⟩ := GaussianFoundations.Artin.exists_frob F Q
    rw [pnorm, o.1]
    exact (value (g := g.restrictScalars ℚ) (congrArg (algebraMap (𝓞 E) E) (k.apply_of_pow_eq_one rN.toInteger_isPrimitiveRoot.pow_eq_one
      (by simpa [o.1] using n) :))).symm.trans (res g).2.2

theorem exists_algebra (h : 3 ≤ n) (pr : ∀ p ∈ P, p.Prime) (ml : ℓ ∈ P) (one : ∀ p ∈ P, ω p = 1) :
    ∃ (q : ℕ) (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsCMField F) (D : Type) (_ : DivisionRing D) (_ : Algebra F D),
      Admissible n F D ∧ Nonempty (Presentation n ℓ F D) ∧ (∀ᶠ v : Place F in .cofinite, ω (pnorm v) = 1) ∧ (∀ p ∈ P, p.Coprime q) ∧
        ∀ p : ℕ, p.Prime → ∀ u ∈ span P q, u.1 = p → ∀ v : Place F, (p : 𝓞 F) ∈ v.asIdeal → pnorm v = p := by
  have := Fact.mk (pr ℓ ml)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, F, _, _, cop, ab, imag, deg, ⟨I⟩, split, char⟩ := exists_field ω m.succ_pos pr ml one
  have : IsTotallyComplex F := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
    obtain ⟨x, d, z, e⟩ := imag
    simpa [← map_pow, e, z] using sq_nonneg (InfinitePlace.embedding_of_isReal r x)⟩
  obtain ⟨D, _, a, c, d, P⟩ := @exists_presentation (I.base (by omega) imag (exists_over F ℓ).choose_spec)
  have A : Admissible (m + 1) F D := ⟨h, c, d, inferInstance, ab, imag, deg, ℓ, P⟩
  exact ⟨q, F, _, _, inferInstance, D, _, a, A, P, (finite_over F (NeZero.ne N)).eventually_cofinite_notMem.mono char, cop,
    fun p prime u m e _ => have := Fact.mk prime; (split p prime u m e).pnorm_eq⟩

end SteinbergForms.Actual.Patch
