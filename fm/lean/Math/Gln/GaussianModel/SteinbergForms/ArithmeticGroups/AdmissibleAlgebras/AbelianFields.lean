import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.Frobenius
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.DirichletCharacters

noncomputable section
namespace SteinbergForms.Hasse
open NumberField
open GaussianFoundations.Ideles hiding ord
open scoped IsMulCommutative ComplexConjugate
set_option linter.unusedSectionVars false

variable {F E C : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [CommGroup C] [Finite C] [IsCyclic C] {p q n ℓ A : ℕ} {ζ x : E}

theorem val_autToPow [NeZero q] (h : IsPrimitiveRoot ζ q) {g : Gal(E/F)} {a : ℤ} (k : g ζ = ζ ^ a) : (h.autToPow F g).1 = a := by
  have z := h.ne_zero (NeZero.ne q)
  have := (h.zpow_eq_one_iff_dvd (a - (h.autToPow F g).1.val)).1 (by rw [zpow_sub₀ z, zpow_natCast, h.autToPow_spec F, k, div_self (zpow_ne_zero _ z)])
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 this

theorem autToPow_eq [NeZero q] (h : IsPrimitiveRoot ζ q) {g : Gal(E/F)} {a : ℤ} {u : (ZMod q)ˣ} (e : u.1 = a) (k : g ζ = ζ ^ a) : h.autToPow F g = u :=
  Units.ext ((val_autToPow h k).trans e.symm)

def HasValues (q : ℕ) (P : Finset ℕ) (c : ℕ → C) : Prop := q ≠ 0 ∧ (∀ p ∈ P, p.Coprime q) ∧
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {ζ : E}, IsPrimitiveRoot ζ q →
    ∃ θ : Gal(E/F) →* C, ∀ p ∈ P, ∀ g : Gal(E/F), IsFrobenius p g → θ g = c p

theorem exists_hasValues (h : IsPrimitiveRoot ζ (Nat.card C)) {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime) (c : ℕ → C)
    (k : ∀ (A : ℕ) (x : E), x ^ Nat.card C = A → ∀ p ∈ P, c p ^ A.factorization p = 1) : ∃ q, HasValues q P c := by
  obtain ⟨q, z, η, h⟩ := exists_character h (a := fun p : P => p) (fun p => by simpa using (prime _ p.2).ne_zero) (c ·) fun e x r =>
    Finset.prod_eq_one fun p _ => by
      have := k (∏ p : P, p ^ e p) x (by simpa using r) p p.2
      rw [Nat.factorization_prod_apply fun p _ => pow_ne_zero _ (prime _ p.2).ne_zero] at this
      simpa [fun p : P => (prime _ p.2).factorization, Finsupp.single_apply] using this
  have := NeZero.mk z
  have cop (p) (m : p ∈ P) : p.Coprime q := have ⟨u, e, _⟩ := h ⟨p, m⟩; (ZMod.isUnit_iff_coprime ..).1 ⟨u, by simpa using e⟩
  refine ⟨q, z, cop, fun F E _ _ _ _ _ ζ r => ⟨η.comp (r.autToPow F), fun p m g f => ?_⟩⟩
  have := Fact.mk (prime p m)
  obtain ⟨u, e, k⟩ := h ⟨p, m⟩
  exact (congrArg η (autToPow_eq r e (by simpa using f.root (cop p m) r.pow_eq_one))).trans k

theorem noInertia_rat : NoInertia ℚ p := fun _ _ _ _ _ => AlgEquiv.ext fun x => eq_ratCast _ x

theorem IsFrobenius.dvd_factorization [prime : Fact p.Prime] {σ : Gal(E/F)} (h : IsFrobenius p σ) (e : x ^ n = A) : n ∣ A.factorization p := by
  obtain rfl | z := eq_or_ne A 0
  · simp
  obtain ⟨v, m⟩ := exists_over E p
  have val {a k : ℕ} (z : a ≠ 0) (m : (a : 𝓞 E) ∈ v.asIdeal ^ k) (n : (a : 𝓞 E) ∉ v.asIdeal ^ (k + 1)) : ord v a = k :=
    (ord_int (a := a) (by simpa)).trans (congrArg _ (multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.2 m) (mt Ideal.dvd_span_singleton.1 n)))
  have c := (Nat.ordCompl_pos p z).ne'
  rw [← Nat.ordProj_mul_ordCompl_eq_self A p, Nat.cast_mul] at e
  replace e := congrArg (ord v) e
  rw [ord_mul (by simp [prime.1.ne_zero]) (Nat.cast_ne_zero.2 c), Nat.cast_pow, ord_pow, ord_pow, val (k := 1) prime.1.ne_zero (by simpa) (h.notMem_sq _),
    val (k := 0) c (by simp) (by simpa using notMem_of_coprime (Nat.coprime_ordCompl prime.1 z) m)] at e
  exact Int.natCast_dvd_natCast.1 ⟨_, by simpa using e.symm⟩

theorem InertField.exists_split [prime : Fact ℓ.Prime] (I : InertField F ℓ n) : ∃ N, ∀ T : Finset (Place F), (∀ v ∈ T, (pnorm v).Prime ∧ N < pnorm v) →
    ∃ J : InertField F ℓ n, ∀ v ∈ T, IsFrobenius (pnorm v) (1 : Gal(J.M/J.M)) := by
  have g := I.generates
  have := g.isGalois; have := g.isCyclic; have := NeZero.of_pos g.pos
  obtain ⟨N, un⟩ := exists_noInertia I.M
  refine ⟨N + n + ℓ, fun T h => ?_⟩
  have (p) (m : p ∈ T.image pnorm) : p.Prime ∧ N + n + ℓ < p ∧ ∃ σ : Gal(I.M/F), IsFrobenius p σ := by
    obtain ⟨v, k, rfl⟩ := Finset.mem_image.1 m
    obtain ⟨p, l⟩ := h v k
    have := Fact.mk p
    exact ⟨p, l, (un _ (by omega) p).exists_isFrobenius rfl⟩
  choose! pr l σ fr using this
  obtain ⟨E, _, _, _, ζ, _, r, no⟩ := exists_cyclotomic ℚ n
  obtain ⟨q, z, cop, val⟩ := exists_hasValues (g.card ▸ r) (P := insert ℓ (T.image pnorm)) ((Finset.forall_mem_insert ..).2 ⟨prime.1, pr⟩)
      (fun p => if p = ℓ then 1 else (σ p)⁻¹) fun A x e p m => by
    split_ifs with ne
    · simp
    replace m := (Finset.mem_insert.1 m).resolve_left ne
    have := Fact.mk (pr p m)
    obtain ⟨τ, f⟩ := (no p (Nat.coprime_of_lt_prime g.pos.ne' (by have := l p m; omega) this.1) noInertia_rat).exists_isFrobenius exists_rat.choose_spec
    exact orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans (f.dvd_factorization e))
  have := NeZero.mk z
  obtain ⟨E, _, _, _, ζ, _, r, no⟩ := exists_cyclotomic I.M q
  let : Algebra F E := .compHom E (algebraMap F I.M)
  have : IsScalarTower F I.M E := .of_algebraMap_eq' rfl
  obtain ⟨η, val⟩ := val F E r
  let ρ : Gal(E/F) →* Gal(I.M/F) := AlgEquiv.restrictNormalHom I.M
  have lift {p} [Fact p.Prime] (m) {v : Place F} (e : pnorm v = p) {σ : Gal(I.M/F)} (f : IsFrobenius p σ) : ∃ g : Gal(E/F), IsFrobenius p g ∧ ρ g = σ :=
    ((no p (cop p m) f.noInertia).exists_isFrobenius e).imp fun g k => ⟨k, (k.comap (algebraMap I.M E) fun x => (g.restrictNormal_commutes I.M x).symm).unique f⟩
  obtain ⟨v, m⟩ := exists_over F ℓ
  obtain ⟨φ, f, e⟩ := lift (p := ℓ) (Finset.mem_insert_self ..) (I.isFrobenius.pnorm_eq m) I.isFrobenius
  replace e : (ρ * η) φ = I.frob := by simp [e, val ℓ (by simp) φ f]
  obtain ⟨J, k⟩ := exists_inertField (ρ * η) f (e ▸ g.2) fun _ => e ▸ g.mem _
  refine ⟨J, fun v m => ?_⟩
  replace m := Finset.mem_image_of_mem pnorm m
  have := Fact.mk (pr _ m)
  obtain ⟨φ, f, e⟩ := lift (Finset.mem_insert_of_mem m) rfl (fr _ m)
  exact k _ φ f (by simp [e, val _ (Finset.mem_insert_of_mem m) φ f, show pnorm v ≠ ℓ by have := l _ m; omega])

variable [IsAbelianGalois ℚ E]

variable (E) in
theorem exists_conj : ∃ (φ : E →+* ℂ) (c : Gal(E/ℚ)), ∀ x, φ (c x) = conj (φ x) := by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨c, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (ComplexEmbedding.conjugate φ) (Subsingleton.elim ..)
  exact ⟨φ, c.symm, fun x => congr($e x)⟩

theorem dvd_two_mul (z : n ≠ 0) (e : x ^ n = A) (prime : p.Prime) : n ∣ 2 * A.factorization p := by
  obtain ⟨φ, c, k⟩ := exists_conj E
  have abs (g : Gal(E/ℚ)) : ‖φ (g x)‖ = ‖φ x‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) z).1 (by simp only [← norm_pow, ← map_pow, e, map_natCast])
  obtain ⟨r, f⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (x * c x)).2 fun g => φ.injective <| by
    rw [map_mul, ← AlgEquiv.mul_apply, mul_comm g]; simp [k, Complex.mul_conj', abs]
  have := Fact.mk prime
  have : r ^ n = (A : ℚ) ^ 2 := (algebraMap ℚ E).injective (by rw [map_pow, f, mul_pow, ← map_pow, e]; simp [sq])
  exact Int.natCast_dvd_natCast.1 ⟨padicValRat p r, by simpa [Nat.factorization_def _ prime] using congrArg (padicValRat p) this.symm⟩

theorem exists_imaginary (r : IsPrimitiveRoot ζ q) (z : q ≠ 0) (ε : Gal(E/ℚ) →* ℤˣ) (odd : ∀ g, g ζ = ζ⁻¹ → ε g = -1) :
    ∃ (x : E) (d : ℕ), d ≠ 0 ∧ x ^ 2 = -d ∧ ∀ g ∈ ε.ker, g x = x := by
  let b := IsGalois.normalBasis ℚ E
  obtain ⟨x, x0, act⟩ : ∃ x : E, x ≠ 0 ∧ ∀ g, g x = (ε g).1 * x := by
    refine ⟨∑ g, ((ε g).1 : ℚ) • b g, fun e => by simpa using Fintype.linearIndependent_iff.1 b.linearIndependent _ e 1, fun g => ?_⟩
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (.mulLeft g) _ _ fun h => ?_
    rw [map_rat_smul, IsGalois.normalBasis_apply h, IsGalois.normalBasis_apply (Equiv.mulLeft g h)]
    obtain e | e := Int.units_eq_one_or (ε g) <;> simp [e]
  obtain ⟨a, e⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (-x ^ 2)).2 fun g => by obtain e | e := Int.units_eq_one_or (ε g) <;> simp [act, e]
  rw [eq_ratCast] at e
  obtain ⟨φ, c, k⟩ := exists_conj E
  have o := odd c (φ.injective (by rw [k, map_inv₀, Complex.inv_eq_conj ((r.map_of_injective φ.injective).norm'_eq_one z)]))
  have : (a : ℝ) = Complex.normSq (φ x) := Complex.ofReal_injective (by rw [← Complex.mul_conj, ← k, act, o]; simpa [sq] using congrArg φ e)
  have pos : 0 < a.num := Rat.num_pos.2 (Rat.cast_pos.1 (this ▸ Complex.normSq_pos.2 (by simpa)))
  obtain ⟨d, f⟩ := Int.eq_ofNat_of_zero_le pos.le
  refine ⟨x * a.den, d * a.den, mul_ne_zero (by omega) a.den_nz, ?_, fun g (m : ε g = 1) => by simp [act, m]⟩
  have := congrArg (algebraMap ℚ E) a.mul_den_eq_num
  rw [map_mul, f] at this; simp only [eq_ratCast, e] at this; push_cast at this ⊢
  linear_combination -a.den * this

theorem exists_fields (ℓ : ℕ) [prime : Fact ℓ.Prime] (pos : 0 < n) (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (ml : ℓ ∈ P)
    {N : ℕ} [NeZero N] (ω : DirichletCharacter ℂ N) (one : ∀ p ∈ P, ω p = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), IsAbelianGalois ℚ F ∧ (∃ (x : F) (d : ℕ), d ≠ 0 ∧ x ^ 2 = -d) ∧ 2 < Module.finrank ℚ F ∧
      Nonempty (InertField F ℓ n) ∧ (∀ p ∈ P, IsFrobenius p (1 : Gal(F/F))) ∧ ∀ v : Place F, (N : 𝓞 F) ∉ v.asIdeal → ω (pnorm v) = 1 := by
  obtain ⟨s, ps, ns⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finset (P ∪ N.divisors)
  obtain ⟨ns, sN⟩ := Finset.notMem_union.1 ns
  have cN := (P.forall_mem_insert s (·.Coprime N)).2 ⟨(Nat.Prime.coprime_iff_not_dvd ps).2 fun d => sN (Nat.mem_divisors.2 ⟨d, NeZero.ne N⟩),
    fun p m => (ZMod.isUnit_iff_coprime ..).1 (by_contra fun u => one_ne_zero ((one p m).symm.trans (ω.map_nonunit u)))⟩
  have pr' := (P.forall_mem_insert s Nat.Prime).2 ⟨ps, pr⟩
  have : NeZero (2 * (3 * n)) := ⟨by omega⟩
  obtain ⟨C, _, _, _, card⟩ : ∃ (C : Type) (_ : CommGroup C), Finite C ∧ IsCyclic C ∧ Nat.card C = 2 * (3 * n) :=
    ⟨Multiplicative (ZMod (2 * (3 * n))), inferInstance, inferInstance, inferInstance, Nat.card_zmod _⟩
  obtain ⟨γ, o⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  obtain ⟨q, q0, cop, val⟩ : ∃ q, HasValues q (insert s P) fun p => (γ ^ 2) ^ if p = s then 1 else 3 := by
    obtain ⟨E, _, _, -, ζ, _, r, -⟩ := exists_cyclotomic ℚ (2 * (3 * n))
    exact exists_hasValues (card ▸ r) pr' _ fun A x e p m => by
      rw [pow_right_comm, ← pow_mul γ, orderOf_dvd_iff_pow_eq_one.1 (o.dvd.trans (dvd_two_mul Nat.card_pos.ne' e (pr' p m))), one_pow]
  replace o : orderOf (γ ^ 2) = 3 * n := by rw [orderOf_pow_of_dvd] <;> simp [o, card]
  generalize γ ^ 2 = γ at o val
  have o' : orderOf (γ ^ 3) = n := by rw [orderOf_pow_of_dvd] <;> simp [o]
  obtain ⟨r, r0, η, sign⟩ := exists_character (C := ℤˣ) (ζ := (-1 : ℚ)) (by simpa using IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide))
      (a := fun p : Option ↥(insert s P) => p.elim (-1) (·)) (by rintro (_ | p); exacts [by simp, by simpa using (pr' _ p.2).ne_zero]) (·.elim (-1) 1) fun e x h => by
    have p : 0 < ∏ p : ↥(insert s P), (p : ℚ) ^ e p := Finset.prod_pos fun p _ => pow_pos (by simpa using (pr' _ p.2).pos) _
    obtain k | k := (e none).even_or_odd
    · simpa using k.neg_one_pow
    · simp [k.neg_one_pow, -Finset.univ_eq_attach] at h; nlinarith
  have := NeZero.mk q0; have := NeZero.mk r0
  obtain ⟨E, _, _, -, ζ, _, root, no⟩ := exists_cyclotomic ℚ (q * r * N)
  have rN := root.pow (NeZero.pos _) rfl
  replace root := root.pow (NeZero.pos _) (mul_comm _ N)
  let χ := ω.toMonoidHom.comp ((Units.coeHom _).comp (rN.autToPow ℚ))
  have value {g : Gal(E/ℚ)} {k : ℕ} (e : g (ζ ^ (q * r)) = (ζ ^ (q * r)) ^ k) : χ g = ω k := congrArg ω (by simpa using val_autToPow rN (g := g) (a := k) (by simpa using e))
  have rq := root.pow (NeZero.pos _) (mul_comm q r)
  have rr := root.pow (NeZero.pos _) rfl
  obtain ⟨θ, val⟩ := val ℚ E rq
  let ε := η.comp (rr.autToPow ℚ)
  have (p) (m : p ∈ insert s P) : ∃ g : Gal(E/ℚ), IsFrobenius p g ∧ ε g = 1 ∧ χ g = ω p := by
    have := Fact.mk (pr' p m)
    obtain ⟨u, e, k⟩ := sign (some ⟨p, m⟩)
    have c : p.Coprime r := (ZMod.isUnit_iff_coprime ..).1 ⟨u, by simpa using e⟩
    obtain ⟨g, f⟩ := (no p (((cop p m).mul_right c).mul_right (cN p m)) noInertia_rat).exists_isFrobenius exists_rat.choose_spec
    exact ⟨g, f, (congrArg η (autToPow_eq rr e (by simpa using f.root c rr.pow_eq_one))).trans k, value (f.root (cN p m) rN.pow_eq_one)⟩
  choose! φ fr even char using this
  replace val p m := val p m _ (fr p m)
  let H := (Subgroup.zpowers (γ ^ 3)).comap θ ⊓ (ε.ker ⊓ χ.ker)
  obtain ⟨F, _, _, _, d, res, ext, fix⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F E), Module.finrank ℚ F = H.index ∧
      (∀ g : Gal(E/F), g.restrictScalars ℚ ∈ H) ∧ (∀ g ∈ H, ∃ h : Gal(E/F), h.restrictScalars ℚ = g) ∧ ∀ x, (∀ g ∈ H, g x = x) → ∃ y, algebraMap F E y = x := by
    let F := IntermediateField.fixedField H
    have e := IntermediateField.fixingSubgroup_fixedField H
    exact ⟨F, inferInstance, inferInstance, inferInstance, F.finrank_eq_fixingSubgroup_index.trans (congrArg _ e), fun g => e.le g.commutes,
      fun g m => ⟨⟨g.toEquiv, map_mul g, map_add g, fun x => x.2 ⟨g, m⟩⟩, rfl⟩, fun x h => ⟨⟨x, fun g => h g g.2⟩, rfl⟩⟩
  have three (p) (m : p ∈ P) : θ (φ p) = γ ^ 3 := by simpa [ne_of_mem_of_not_mem m ns] using val p (P.mem_insert_of_mem m)
  have (p) (m : p ∈ P) : ∃ g : Gal(E/F), IsFrobenius p g ∧ θ (g.restrictScalars ℚ) = γ ^ 3 :=
    have k := P.mem_insert_of_mem (b := s) m
    have ⟨g, e⟩ := ext (φ p) ⟨⟨1, by simp [three p m]⟩, even p k, (char p k).trans (one p m)⟩
    ⟨g, show IsFrobenius p (g.restrictScalars ℚ) from e ▸ fr p k, e ▸ three p m⟩
  refine ⟨F, _, ‹_›, .tower_bot ℚ F E, ?_, ?_, ?_, fun p m => have ⟨_, f, _⟩ := this p m; have := Fact.mk (pr p m); f.base, fun v n => ?_⟩
  · obtain ⟨u, e, k⟩ := sign none
    obtain ⟨x, d, z, e, f⟩ := exists_imaginary rr r0 ε fun g h => (congrArg η (autToPow_eq rr e (h.trans (zpow_neg_one _).symm))).trans k
    obtain ⟨y, rfl⟩ := fix x fun g m => f g m.2.1
    exact ⟨y, d, z, (algebraMap F E).injective (by simpa)⟩
  · have := o' ▸ orderOf_dvd_of_mem_zpowers (H.pow_index_mem (φ s)).1
    rw [orderOf_dvd_iff_pow_eq_one, map_pow, val s (by simp), ← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at this
    exact Nat.le_of_dvd Module.finrank_pos (Nat.dvd_of_mul_dvd_mul_right pos (by simpa [o, d] using this))
  · obtain ⟨g, f, e⟩ := this ℓ ml
    exact (exists_inertField (θ.comp (.mk' (fun g : Gal(E/F) => g.restrictScalars ℚ) fun _ _ => rfl)) f ((congrArg _ e).trans o') fun g =>
      (congrArg Subgroup.zpowers e).ge (res g).1).nonempty
  · have := IsGalois.tower_top_of_isGalois ℚ F E
    obtain ⟨Q, _, o⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E)
    obtain ⟨g, k⟩ := GaussianFoundations.Artin.exists_frob F Q
    rw [pnorm, o.1]
    exact (value (g := g.restrictScalars ℚ) (congrArg (algebraMap (𝓞 E) E) (k.apply_of_pow_eq_one rN.toInteger_isPrimitiveRoot.pow_eq_one
      (by simpa [o.1] using n) :))).symm.trans (res g).2.2

end SteinbergForms.Hasse
