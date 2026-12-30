import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.FreeInCodimensionOne

namespace RamanujanBound.Formal.Count
open Submodule MvPolynomial Finset
open AddMonoidAlgebra (single single_mul_single)
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {r : ℕ} (B : ℤ → Submodule k A) (e : ℕ) (x : Fin (r + 1) → A)

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T
local notation "P" => MvPolynomial (Fin (r + 1)) k

noncomputable def cone : MvPolynomial (Fin (r + 1)) k →ₐ[k] AddMonoidAlgebra A ℤ := aeval fun i => single e (x i)

def Kills (w : ℤ) (q : A) : Prop := ∀ i j l, l ≠ i → l ≠ j → ∀ (M : ℕ) (n : ℤ), ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n,
  x l ^ M * c = x i ^ M * a + x j ^ M * b → ∃ y ∈ B (w + n - M * e), x j ^ M ∣ q * c - x i ^ M * y

def total [SetLike.GradedMonoid B] : Subalgebra k (AddMonoidAlgebra A ℤ) where
  carrier := {g | ∀ n, g.coeff n ∈ B n}
  add_mem' a b n := add_mem (a n) (b n)
  mul_mem' a b n := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    exact sum_mem fun m _ => by simpa using SetLike.mul_mem_graded (a m) (b (-m + n))
  algebraMap_mem' c n := by by_cases h : n = 0 <;> simp [h, SetLike.algebraMap_mem_graded]

variable {B e x}

theorem cone_monomial (α) (c : k) : cone e x (monomial α c) = single (α.degree * e : ℤ) (c • ∏ i, x i ^ α i) := by
  simp [cone, aeval_monomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, Finsupp.degree_eq_sum, Finsupp.sum_fintype,
    sum_mul, Algebra.smul_def]

theorem coeff_cone (pos : 0 < e) (q : MvPolynomial _ k) (m : ℕ) : (cone e x q).coeff (m * e) = aeval x (homogeneousComponent m q) := by
  induction q using MvPolynomial.induction_on' with
  | add a b => simp_all
  | monomial α c =>
    rw [cone_monomial, homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    by_cases h : m = α.degree <;> simp [h, pos.ne', aeval_monomial, Algebra.smul_def]

theorem cone_regular (pos : 0 < e) (h : ∀ m (q : MvPolynomial _ k), q.IsHomogeneous m → q ≠ 0 → ∀ a, aeval x q * a = 0 → a = 0)
    {q : MvPolynomial _ k} (z : q ≠ 0) : cone e x q ∈ nonZeroDivisors _ := by
  obtain ⟨m, -, z⟩ := exists_ne_zero_of_sum_ne_zero (sum_homogeneousComponent q ▸ z)
  have : cone e x q = Polynomial.toLaurent (aeval (fun i => Polynomial.monomial e (x i)) q) := by
    simpa [cone, Polynomial.toLaurent_C_mul_T, LaurentPolynomial.single_eq_C_mul_T] using
      (comp_aeval_apply (f := fun i => Polynomial.monomial e (x i)) (Polynomial.toLaurentAlg.restrictScalars k) q).symm
  rw [this]
  refine IsLocalization.nonZeroDivisors_le_comap (.powers (Polynomial.X : Polynomial A)) (LaurentPolynomial A)
    (Polynomial.mem_nonZeroDivisors_iff.2 fun a y => h m _ (homogeneousComponent_isHomogeneous m q) z a ?_)
  have y := congrArg (fun f => (Polynomial.toLaurentAlg f).coeff (m * e)) y
  simp only [map_smul] at y
  simpa [← this, coeff_cone pos, mul_comm a] using y

theorem exists_span_cone (pos : 0 < e) (n : ℤ) :
    ∃ s : Finset A, #s ≤ (n + 1).toNat ^ r ∧ ∀ q : MvPolynomial _ k, (cone e x q).coeff n ∈ span k (s : Set A) := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin r => range (n + 1).toNat).image fun β => x 0 ^ (n.toNat / e - ∑ i, β i) * ∏ i, x i.succ ^ β i,
    card_image_le.trans (by simp), fun q => ?_⟩
  induction q using MvPolynomial.induction_on' with
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | monomial α c =>
    rw [cone_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      refine smul_mem _ _ (subset_span (mem_image.2 ⟨fun i => α i.succ, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_, ?_⟩))
      · exact Nat.lt_succ_of_le ((α.le_degree _).trans (Nat.le_mul_of_pos_right _ pos))
      · rw [← Nat.cast_mul, Int.toNat_natCast, Nat.mul_div_cancel _ pos, α.degree_eq_sum, Fin.sum_univ_succ, Fin.prod_univ_succ, Nat.add_sub_cancel]
    · exact zero_mem _

variable [SetLike.GradedMonoid B]

theorem single_mem_total {n : ℤ} {b : A} (h : b ∈ B n) : single n b ∈ total B := fun m => by by_cases d : m = n <;> simp [d, h]

theorem cone_mem_total (h : ∀ i, x i ∈ B e) (q : MvPolynomial _ k) : cone e x q ∈ total B :=
  eval₂_mem (fun _ _ => (total B).algebraMap_mem _) fun i => single_mem_total (h i)

theorem Kills.mul {w m : ℤ} {q g : A} (h : Kills B e x w q) (mg : g ∈ B m) : Kills B e x (m + w) (g * q) := fun i j l a b M n _ u _ v _ c d =>
  let ⟨y, my, s⟩ := h i j l a b M n _ u _ v _ c d
  ⟨g * y, by convert SetLike.mul_mem_graded mg my using 2; ring, by convert s.mul_left g using 1; ring⟩

variable (k B e x) in
structure IsFinite : Prop where
  growth : ∃ C : ℕ, ∀ n : ℤ, ∃ s : Finset A, #s ≤ C * (n + C).toNat ^ r ∧ B n ≤ span k s
  pair : ∃ w > 0, ∃ u v : MvPolynomial _ k, u ≠ 0 ∧ IsRelPrime u v ∧
    ∀ q ∈ [u, v], q.IsHomogeneous w ∧ aeval x q ∈ B (w * e) ∧ Kills B e x (w * e) (aeval x q)

theorem isFinite [Infinite k] (two : 0 < r) (pos : 0 < e) (mem : ∀ i, x i ∈ B e)
    (reg : ∀ m (q : MvPolynomial _ k), q.IsHomogeneous m → q ≠ 0 → ∀ a, aeval x q * a = 0 → a = 0)
    {s : Set (AddMonoidAlgebra A ℤ)} (fin : s.Finite) (int : ∀ g ∈ s, (cone (k := k) e x).toRingHom.IsIntegralElem g)
    (gen : ∀ i n, ∀ b ∈ B n, ∃ M : ℕ, single (e : ℤ) (x i) ^ M * single n b ∈ Algebra.adjoin k s) : IsFinite k B e x := by
  classical
  let _ : Algebra P (AddMonoidAlgebra A ℤ) := (cone e x).toRingHom.toAlgebra
  have sm (q : P) (g : AddMonoidAlgebra A ℤ) : q • g = cone e x q * g := rfl
  have _ : IsScalarTower k P (AddMonoidAlgebra A ℤ) := .of_algHom (cone e x)
  have _ : Module.IsTorsionFree P (AddMonoidAlgebra A ℤ) := .of_smul_eq_zero fun q g z => or_iff_not_imp_left.2 fun n => (cone_regular pos reg n).1 g z
  have _ : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  let T := span P {g : AddMonoidAlgebra A ℤ | ∃ n, ∃ b ∈ B n, single n b = g}
  have mT {n b} (m : b ∈ B n) : single n b ∈ T := subset_span ⟨n, b, m, rfl⟩
  have tot {g} (m : g ∈ T) : g ∈ total B := span_induction (by rintro _ ⟨n, b, m, rfl⟩; exact single_mem_total m) (zero_mem _)
    (fun _ _ _ _ => add_mem) (fun q _ _ => mul_mem (cone_mem_total mem q)) m
  have fg : T.FG := by
    obtain ⟨i, j, d⟩ := exists_pair_ne (Fin (r + 1))
    have (i) {g} (m : g ∈ T) : ∃ M : ℕ, (X i ^ M : P) • g ∈ (Algebra.adjoin P s).toSubmodule := by
      induction m using span_induction with
      | mem _ m =>
        obtain ⟨n, b, m, rfl⟩ := m
        exact (gen i n b m).imp fun M h => by
          rw [sm, map_pow, cone, aeval_X]; exact Algebra.adjoin_le (S := (Algebra.adjoin P s).restrictScalars k) (Algebra.subset_adjoin (R := P)) h
      | zero => simp
      | add _ _ _ _ a b =>
        obtain ⟨⟨M, a⟩, N, b⟩ := And.intro a b
        exact ⟨M + N, by convert add_mem (smul_mem _ (X i ^ N : P) a) (smul_mem _ (X i ^ M : P) b) using 1; module⟩
      | smul q _ _ a => exact a.imp fun M a => by rw [smul_comm]; exact smul_mem _ q a
    exact fg_of_pow_smul (fg_adjoin_of_finite fin int) (X_prime (i := i)) (mt X_dvd_X.1 d) fun g m => ⟨this i m, this j m⟩
  have form {m} {q : P} (h : q.IsHomogeneous m) : aeval x q ∈ B (m * e) := by
    simpa [coeff_cone pos, homogeneousComponent_of_mem h] using cone_mem_total mem q (m * e)
  constructor
  · obtain ⟨t, sub, eq⟩ := (fg_span_iff_fg_span_finset_subset _).1 fg
    choose! m b _ eg using fun g (m : g ∈ t) => sub m
    choose V card h using exists_span_cone (k := k) (x := x) pos
    let C := #t + t.sup fun g => (1 - m g).toNat
    refine ⟨C, fun n => ⟨t.biUnion fun g => (V (n - m g)).image (· * b g), ?_, fun a ma => ?_⟩⟩
    · refine (card_biUnion_le_card_mul _ _ ((n + C).toNat ^ r) fun g i => card_image_le.trans ((card _).trans ?_)).trans (by gcongr; omega)
      have := le_sup (f := fun g => (1 - m g).toNat) i
      exact Nat.pow_le_pow_left (by omega) _
    · obtain ⟨c, -, d⟩ := mem_span_finset.1 (eq.le (mT ma))
      rw [show a = ∑ g ∈ t, (c g • g).coeff n by simpa using congrArg (·.coeff n) d.symm]
      refine sum_mem fun g i => ?_
      rw [sm, ← congrArg (cone e x (c g) * ·) (eg g i), AddMonoidAlgebra.coeff_mul_single_apply]
      refine span_mono ?_ (apply_mem_span_image_of_mem_span (LinearMap.mulRight k (b g)) (h (n - m g) (c g)))
      rintro _ ⟨v, j, rfl⟩
      exact mem_biUnion.2 ⟨g, i, mem_image_of_mem _ j⟩
  · let Q (w : ℕ) : Submodule k P := {
      carrier := {q | q.IsHomogeneous w ∧ Kills B e x (w * e) (aeval x q)}
      zero_mem' := ⟨isHomogeneous_zero .., by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, by simp⟩⟩
      smul_mem' := fun c q h => ⟨(homogeneousSubmodule ..).smul_mem c h.1, by
        simpa [Algebra.smul_def] using h.2.mul (SetLike.algebraMap_mem_graded B c)⟩
      add_mem' := fun f g => ⟨f.1.add g.1, fun i j l a b M n _ u _ v _ c d => by
        obtain ⟨y, my, s⟩ := f.2 i j l a b M n _ u _ v _ c d
        obtain ⟨z, mz, t⟩ := g.2 i j l a b M n _ u _ v _ c d
        exact ⟨_, add_mem my mz, by convert s.add t using 1; rw [map_add]; ring⟩⟩ }
    obtain ⟨w, pw, u, a, v, b, z, c⟩ := exists_coprime Q (fun _ _ h => h.1)
      (fun m n g a q h => ⟨a.mul h.1, by simpa [add_mul] using h.2.mul (form a)⟩) fun π pr => by
        obtain ⟨q, d, h⟩ := exists_captures fg pr
        obtain ⟨w, d⟩ : ∃ w, ¬ π ∣ homogeneousComponent w q := by
          by_contra! a; exact d (sum_homogeneousComponent q ▸ dvd_sum fun _ _ => a _)
        refine ⟨w, _, ⟨homogeneousComponent_isHomogeneous w q, fun i j l li lj M n a ma b mb c mc eq => ?_⟩, d⟩
        have pw (i) : cone e x (X i ^ M : P) = single (M * e : ℤ) (x i ^ M) := by simp [cone, AddMonoidAlgebra.single_pow]
        obtain ⟨y, my, z, -, eq⟩ := h _ _ _ (mem_pair_of_X_pow_mul li lj M) _ (mT ma) _ (mT mb) _ (mT mc)
          (by simp only [sm, pw, single_mul_single, eq, AddMonoidAlgebra.single_add])
        have eq := congrArg (·.coeff (w * e + n)) eq
        simp only [sm, pw, AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_single_mul_apply, add_neg_cancel_right, coeff_cone pos, neg_add_eq_sub] at eq
        exact ⟨_, tot my _, _, sub_eq_of_eq_add' eq⟩
    exact ⟨w, pw, u, v, z, c, by simp [a.1, b.1, a.2, b.2, form]⟩

theorem exists_sum_pow_mul_mem {ι : Type*} [Fintype ι] {S : Subalgebra k A} {g f : ι → A} {b : A} (hg : ∀ a, g a ∈ S) (hf : ∀ a, f a ∈ S)
    (h : ∀ a, ∃ M : ℕ, f a ^ M * b ∈ S) : ∃ M : ℕ, (∑ a, g a * f a) ^ M * b ∈ S := by
  let I : Ideal S := {
    carrier := {c | c.1 * b ∈ S}
    zero_mem' := by simp
    add_mem' := fun a b => by simpa [add_mul] using S.add_mem a b
    smul_mem' := fun c _ a => by simpa [mul_assoc] using S.mul_mem c.2 a }
  obtain ⟨M, z : _ ∈ S⟩ : ∑ a, (⟨_, hg a⟩ * ⟨_, hf a⟩ : S) ∈ I.radical := sum_mem fun a _ => Ideal.mul_mem_left _ _ (h a)
  exact ⟨M, by simpa using z⟩

structure IsPair (u v : A) : Prop where
  left (a : A) : u * a = 0 → a = 0
  right (a : A) : u ∣ v * a → u ∣ a

namespace IsPair
variable {S : Type*} [CommRing S] {u v : A}

theorem map (h : IsPair u v) {f : A →+* S} (fl : f.Flat) : IsPair (f u) (f v) where
  left a z := by simpa using mem_map_of_flat fl (J := ⊥) (K := ⊥) h.left (φ := a) (by simpa)
  right a := by
    simpa [Ideal.map_span, Ideal.mem_span_singleton] using
      mem_map_of_flat fl (J := .span {u}) (K := .span {u}) (a := v) (by simpa [Ideal.mem_span_singleton] using h.right) (φ := a)

theorem unit (h : IsPair u v) {c d : A} (i : IsUnit c) (j : IsUnit d) : IsPair (c * u) (d * v) :=
  ⟨by simpa [mul_assoc, i.mul_right_eq_zero] using h.left, by simpa [mul_assoc, i.mul_left_dvd, j.dvd_mul_left] using h.right⟩

theorem symm (h : IsPair u v) (a : A) : v ∣ u * a → v ∣ a := fun ⟨b, e⟩ =>
  let ⟨c, d⟩ := h.right b ⟨a, e.symm⟩; ⟨c, sub_eq_zero.1 (h.left _ (by linear_combination e + v * d))⟩

theorem pow (h : IsPair u v) (m n : ℕ) : IsPair (u ^ m) (v ^ n) := by
  have r (a) : u ∣ v ^ n * a → u ∣ a := by
    induction n with
    | zero => simp
    | succ n i => exact fun d => i (h.right _ (by rwa [← mul_assoc, ← pow_succ']))
  induction m with
  | zero => exact ⟨by simp, by simp⟩
  | succ m i =>
    refine ⟨fun a z => i.left _ (h.left _ (by linear_combination z)), fun a ⟨b, e⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := r a ⟨u ^ m * b, by linear_combination e⟩
    exact pow_succ' u m ▸ mul_dvd_mul_left u (i.right c ⟨b, sub_eq_zero.1 (h.left _ (by linear_combination e))⟩)

end IsPair

theorem aeval_mul_of_isHomogeneous {σ : Type*} {q : MvPolynomial σ k} {w : ℕ} (h : q.IsHomogeneous w) (c : A) (y : σ → A) :
    aeval (fun i => c * y i) q = c ^ w * aeval y q := by
  simp only [aeval_def, eval₂_eq, mul_sum, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact sum_congr rfl fun α m => by rw [← h.degree_eq_sum_deg_support m, mul_left_comm]

theorem isPair_of_flat {w w' : ℕ} {u v : MvPolynomial (Fin (r + 1)) k} (hu : u.IsHomogeneous w) (hv : v.IsHomogeneous w') (z : u ≠ 0) (co : IsRelPrime u v)
    {i : Fin (r + 1)} (un : IsUnit (x i)) {y : Fin r → A} (fl : (aeval (R := k) y).toRingHom.Flat) (c : Fin r → k)
    (eq : ∀ j, x (i.succAbove j) = x i * (y j + algebraMap k A (c j))) : IsPair (aeval x u) (aeval x v) := by
  let L := Localization.Away (X i : P)
  let d : Fin (r + 1) → MvPolynomial (Fin r) k := i.insertNth 1 fun j => X j + C (c j)
  let t : L := IsLocalization.Away.invSelf (X i : P)
  have one : t * algebraMap P L (X i) = 1 := (mul_comm ..).trans (IsLocalization.Away.mul_invSelf _)
  let φ : L →ₐ[k] MvPolynomial (Fin r) k := IsLocalization.liftAlgHom (M := .powers (X i : P)) (f := aeval d) (by rintro ⟨_, n, rfl⟩; simp [d])
  have al (q : P) : φ (algebraMap P L q) = aeval d q := IsLocalization.lift_eq ..
  have ft : φ t = 1 := by simpa [al, d] using congrArg φ one
  let ψ : MvPolynomial (Fin r) k →ₐ[k] L := aeval fun j => t * algebraMap P L (X (i.succAbove j)) - algebraMap k L (c j)
  have ret (a) : φ (ψ a) = a := AlgHom.congr_fun (algHom_ext (f := φ.comp ψ) (g := .id ..) (by simp [ψ, al, ft, d])) a
  have up {w} {q : P} (h : q.IsHomogeneous w) : t ^ w * algebraMap P L q = ψ (aeval d q) := by
    rw [comp_aeval_apply, ← IsScalarTower.toAlgHom_apply k, aeval_unique (IsScalarTower.toAlgHom k P L), ← aeval_mul_of_isHomogeneous h]
    exact congrArg (aeval · q) (funext (i.succAboveCases (by simp [d, one]) (by simp [d, ψ])))
  have h := ((IsPair.mk (fun a => by simp [z]) fun _ => co.dvd_of_dvd_mul_left).map
    (RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat P L))).unit ((IsUnit.of_mul_eq_one _ one).pow w) ((IsUnit.of_mul_eq_one _ one).pow w')
  rw [up hu, up hv] at h
  have h : IsPair (aeval d u) (aeval d v) := ⟨fun a z => by rw [← ret a, h.left (ψ a) (by rw [← map_mul, z, map_zero]), map_zero],
    fun a z => by simpa only [ret] using map_dvd φ (h.right (ψ a) (map_mul ψ .. ▸ map_dvd ψ z))⟩
  have down {w} {q : P} (h : q.IsHomogeneous w) : aeval x q = x i ^ w * aeval y (aeval d q) := by
    rw [comp_aeval_apply, ← aeval_mul_of_isHomogeneous h]
    exact congrArg (aeval · q) (funext (i.succAboveCases (by simp [d]) (by simp [d, eq])))
  rw [down hu, down hv]
  exact (h.map fl).unit (un.pow w) (un.pow w')

end RamanujanBound.Formal.Count
