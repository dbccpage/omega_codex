import Gln.GaussianModel.Varieties.Transfer.IdealPowers
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial

section
variable {P R ι : Type} [CommRing P] [CommRing R] [Fintype ι] {φ ψ : P →+* R} {T : Ideal R} {k : ℕ}

structure Close (T : Ideal R) (k : ℕ) (φ ψ : P →+* R) : Prop where
  nil : T ^ k = ⊥
  sub (p) : φ p - ψ p ∈ T

namespace Close
variable (c : Close T k φ ψ)
include c

theorem symm : Close T k ψ φ := ⟨c.nil, fun p => by simpa using neg_mem (c.sub p)⟩

theorem pow (J : Ideal P) (n) : (J ^ (n + k)).map φ ≤ (J ^ n).map ψ := by
  have : J.map φ ≤ J.map ψ ⊔ T := Ideal.map_le_iff_le_comap.2 fun p m => Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem ψ m, _, c.sub p, by simp⟩
  simpa [Ideal.map_pow, c.nil] using (Ideal.pow_right_mono this (n + k)).trans Ideal.sup_pow_add_le_pow_sup_pow

theorem power (J : ι → Finset P) (n : ι → ℕ) : (power J (n · + k)).map φ ≤ (power J n).map ψ := by
  simp only [Transfer.power, ← Ideal.mapHom_apply, map_prod]; exact Finset.prod_le_prod fun _ _ => c.pow ..

theorem dvd (x : P) (n) : ψ x ^ n ∣ φ x ^ (n + k) := by
  simpa [Ideal.span_singleton_pow, Ideal.map_span, Ideal.mem_span_singleton] using c.pow (.span {x}) n

theorem conductor {I : Ideal P} {h} (onto : ∀ r, ∃ p, r - φ p ∈ T) (le : I.map φ ≤ T) (ge : .span {φ h} * T ≤ I.map φ ⊔ T ^ 2) (r) : φ h ^ (2 * k) * r ∈ φ.range := by
  suffices ∀ n a b, 2 * k ≤ 2 * a + b + n → ∀ p ∈ I ^ a, ∀ r ∈ T ^ b, φ h ^ n * (φ p * r) ∈ φ.range by simpa using this (2 * k) 0 0 (by simp) 1 (by simp) r
  intro n
  induction n with
  | zero =>
    intro a b l p hp r hr
    have : φ p * r ∈ T ^ (a + b) := pow_add T a b ▸ Ideal.mul_mem_mul (Ideal.pow_right_mono le a (I.map_pow φ a ▸ Ideal.mem_map_of_mem φ hp)) hr
    simp [show φ p * r = 0 from c.nil.le (Ideal.pow_le_pow_right (by omega) this)]
  | succ n ih =>
    rintro a (_ | b) l p hp r hr
    · obtain ⟨q, m⟩ := onto r
      convert add_mem (mul_mem (φ.mem_range_self h) (ih a 1 (by omega) p hp (r - φ q) (by simpa))) (φ.mem_range_self (h ^ (n + 1) * p * q)) using 1; simp; ring
    have : φ h * r ∈ I.map φ * T ^ b ⊔ T ^ (2 + b) := by
      rw [pow_add, ← Ideal.sup_mul]
      exact Ideal.mul_mono_left ge (by rw [mul_assoc, ← pow_succ']; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hr)
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 this
    suffices φ h ^ n * (φ p * x) ∈ φ.range by convert add_mem this (ih a _ (by omega) p hp y hy) using 1; linear_combination -φ h ^ n * φ p * e
    refine Submodule.mul_induction_on hx (fun x m => ?_) fun _ _ x y => by simpa only [mul_add] using add_mem x y
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨q, m, rfl⟩ := m; simpa only [map_mul, mul_assoc] using ih (a + 1) b (by omega) _ (Ideal.mul_mem_mul hp m)
    | zero => simp
    | add _ _ _ _ x y => exact fun r m => by simpa only [mul_add, add_mul] using add_mem (x r m) (y r m)
    | smul s _ _ x => exact fun r m => by convert x _ (Ideal.mul_mem_left _ s m) using 3; rw [smul_eq_mul]; ring

end Close
end

variable {A B σ τ ι : Type} [CommRing A] [CommRing B] [Fintype τ] [DecidableEq τ] [Fintype ι] (ν : τ → σ → ℤ) {I N : Ideal (MvPolynomial σ A)} {g h : MvPolynomial σ A} {k : ℕ}

def taylor : MvPolynomial σ A →ₐ[A] MvPolynomial τ (MvPolynomial σ A) := aeval fun j => C (X j) + ∑ l, ν l j • X l

def deriv (l : τ) : Derivation A (MvPolynomial σ A) (MvPolynomial σ A) := mkDerivation A (ν l ·)

@[simp] theorem taylor_X (j) : taylor (A := A) ν (X j) = C (X j) + ∑ l, ν l j • X l := aeval_X ..

@[simp] theorem taylor_zero : (taylor ν g).coeff 0 = g := by
  change constantCoeff _ = _
  induction g using MvPolynomial.induction_on <;> simp [*]

theorem taylor_deriv (l) : taylor ν (deriv ν l g) = pderiv l (taylor ν g) := by
  induction g using MvPolynomial.induction_on <;> simp_all [deriv, Pi.single_apply]

theorem taylor_map (e : A →+* B) : taylor ν (map e g) = map (map e) (taylor ν g) := by
  induction g using MvPolynomial.induction_on <;> simp [*]

theorem deriv_map (e : A →+* B) (l) : deriv ν l (map e g) = map e (deriv ν l g) := by
  induction g using MvPolynomial.induction_on <;> simp_all [deriv]

variable (τ) in
def jetIdeal (k : ℕ) (N : Ideal B) : Ideal (MvPolynomial τ B) := (idealOfVars τ _ ^ k).comap (map (Ideal.Quotient.mk N))

theorem mem_jetIdeal {N : Ideal B} {F} : F ∈ jetIdeal τ k N ↔ ∀ κ : τ →₀ ℕ, κ.degree < k → F.coeff κ ∈ N := by
  simp [jetIdeal, mem_pow_idealOfVars_iff', coeff_map, Ideal.Quotient.eq_zero_iff_mem]

def thick (k : ℕ) (N : Ideal (MvPolynomial σ A)) : Ideal (MvPolynomial σ A) := RingHom.ker ((Ideal.Quotient.mk (jetIdeal τ k N)).comp (taylor ν).toRingHom)

theorem mem_thick : g ∈ thick ν k N ↔ ∀ κ : τ →₀ ℕ, κ.degree < k → (taylor ν g).coeff κ ∈ N := Ideal.Quotient.eq_zero_iff_mem.trans mem_jetIdeal

omit [Fintype τ] [DecidableEq τ] in
theorem mem_vars {F : MvPolynomial τ B} (h : F.coeff 0 = 0) : F ∈ idealOfVars τ B := by
  rw [← pow_one (idealOfVars ..), mem_pow_idealOfVars_iff']; simpa [Finsupp.degree_eq_zero_iff]

theorem close (k N) : Close ((idealOfVars τ (MvPolynomial σ A)).map (Ideal.Quotient.mk (jetIdeal τ k N))) k
    ((Ideal.Quotient.mk _).comp (taylor ν).toRingHom) ((Ideal.Quotient.mk _).comp C) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le fun F => by simp +contextual [mem_jetIdeal, mem_pow_idealOfVars_iff']
  · exact Ideal.mem_map_of_mem (Ideal.Quotient.mk _) (x := taylor ν p - C p) (mem_vars (by simp))

theorem map_jetIdeal {J N : Ideal B} (l : J ≤ N) : J.map ((Ideal.Quotient.mk (jetIdeal τ k N)).comp C) ≤ ⊥ :=
  Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (by simp [jetIdeal, Ideal.Quotient.eq_zero_iff_mem.2 (l m)])

theorem pow_le_thick (l : I ≤ N) : I ^ k ≤ thick ν k N := by
  have c := close ν k N
  refine Ideal.map_le_iff_le_comap.1 (((Ideal.map_pow ..).trans_le (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun p m => ?_) k)).trans c.nil.le)
  exact (Submodule.sub_mem_iff_left _ ((map_jetIdeal l).trans bot_le (Ideal.mem_map_of_mem _ m))).1 (c.sub p)

theorem power_le_thick {J : ι → _} {n} (l : power J n ≤ N) : power J (n · + k) ≤ thick ν k N :=
  Ideal.map_le_iff_le_comap.1 (((close ν k N).power J n).trans (map_jetIdeal l))

theorem away_thick : away h (thick ν k N) ≤ thick ν k (away h N) := fun g m => by
  obtain ⟨n, m⟩ := mem_away.1 m
  have := mul_dvd_mul_right ((close ν k N).symm.dvd h n) (((Ideal.Quotient.mk _).comp (taylor ν).toRingHom) g)
  rw [← map_pow, ← map_mul, RingHom.mem_ker.1 m, zero_dvd_iff, ← map_pow] at this
  exact (mem_thick ν).2 fun κ l => mem_away.2 ⟨n + k, coeff_C_mul κ _ (taylor ν g) ▸ mem_jetIdeal.1 (Ideal.Quotient.eq_zero_iff_mem.1 this) κ l⟩

def chart (I : Ideal (MvPolynomial σ A)) : Ideal (MvPolynomial σ A) where
  carrier := {h | ∃ f : τ → _, (∀ k, f k ∈ I) ∧ (∀ k l, deriv ν l (f k) - (if l = k then h else 0) ∈ I) ∧ ∀ g ∈ I, h * g - ∑ l, f l * deriv ν l g ∈ I ^ 2}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨f, a, b, c⟩ ⟨f', a', b', c'⟩ => ⟨f + f', fun k => add_mem (a k) (a' k), fun k l => by
    convert add_mem (b k l) (b' k l) using 1; split_ifs <;> simp; ring, fun g m => by
    convert add_mem (c g m) (c' g m) using 1; simp [add_mul, Finset.sum_add_distrib]; ring⟩
  smul_mem' := fun x _ ⟨f, a, b, c⟩ => ⟨x • f, fun k => I.mul_mem_left _ (a k), fun k l => by
    convert add_mem (I.mul_mem_left x (b k l)) (I.mul_mem_right (deriv ν l x) (a k)) using 1; split_ifs <;> simp; ring, fun g m => by
    simpa [mul_sub, Finset.mul_sum, mul_assoc] using Ideal.mul_mem_left _ x (c g m)⟩

variable {ν}

theorem exists_lift (ch : h ∈ chart ν I) (k : ℕ) (κ : τ →₀ ℕ) (a) : ∃ g, taylor ν (h ^ (3 * k) * g) - monomial κ (h ^ (8 * k) * a) ∈ jetIdeal τ k I ∧
    ∀ {ι : Type} [Fintype ι] {J : ι → _} {n x e}, x ^ e * a ∈ power J (n · + k) ⊔ I → x ^ (e + k) * g ∈ power J n ⊔ thick ν k I := by
  have c := close ν k I
  have zero := map_jetIdeal (τ := τ) (k := k) (le_refl I)
  set q := Ideal.Quotient.mk (jetIdeal τ k I)
  set φ := q.comp (taylor ν).toRingHom
  set T := Ideal.map q (idealOfVars τ _)
  have z {p} (m : p ∈ I) : q (C p) = 0 := zero (Ideal.mem_map_of_mem _ m)
  have t (l) : q (X l) ∈ T := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  have cond := c.conductor (I := I) (h := h) (Ideal.Quotient.mk_surjective.forall.2 fun F => ⟨F.coeff 0, Ideal.mem_map_of_mem q (x := F - taylor ν _) (mem_vars (by simp))⟩)
    (Ideal.map_le_iff_le_comap.2 fun p m => by simpa [z m] using c.sub p) (by
      obtain ⟨f, m, d, -⟩ := ch
      nth_rw 1 [show T = _ from Ideal.map_span .., Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, rfl, _, ⟨_, ⟨l, rfl⟩, rfl⟩, rfl⟩
      have : taylor ν (f l) - C (f l) - ∑ l', C (deriv ν l' (f l)) * X l' ∈ idealOfVars τ _ ^ 2 := (mem_pow_idealOfVars_iff' ..).2 fun κ lt => by
        induction κ using steps with
        | zero => simp
        | succ κ i =>
          obtain rfl : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by simpa using lt)
          have := congr(($(taylor_deriv (g := f l) ν i)).coeff 0)
          simp [coeff_pderiv] at this
          simp [this, coeff_C, coeff_X, Finsupp.single_left_inj, eq_comm]
      have : φ (f l) - q (C h) * q (X l) ∈ T ^ 2 := by
        have e (l') : q (C (deriv ν l' (f l))) = if l' = l then q (C h) else 0 := by have := z (d l l'); split_ifs at * <;> simpa [sub_eq_zero] using this
        simpa [Ideal.map_pow, z (m l), e, φ] using Ideal.mem_map_of_mem q this
      exact Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem φ (m l), _, sub_mem (sq T ▸ Ideal.mul_mem_mul (c.sub h) (t l)) this, by simp; ring⟩)
  obtain ⟨r, hr⟩ := c.symm.dvd h (7 * k)
  obtain ⟨g, hg⟩ := cond (r * q (monomial κ 1) * q (C a))
  refine ⟨h ^ (2 * k) * g, Ideal.Quotient.eq.1 (show φ _ = q _ from ?_), fun {ι _ J n x e} m => ?_⟩
  · rw [← mul_one (_ * a), ← C_mul_monomial]
    simp only [map_mul, map_pow, hg]
    rw [RingHom.comp_apply] at hr
    linear_combination -q (C a) * q (monomial κ 1) * hr
  have key {y} (m : y ∈ (power J n).map φ) (r) : ∃ b ∈ power J n, φ b = φ h ^ (2 * k) * r * y := by
    induction m using Submodule.span_induction generalizing r with
    | mem _ m => obtain ⟨b, m, rfl⟩ := m; exact (cond r).elim fun p e => ⟨p * b, Ideal.mul_mem_left _ _ m, by rw [map_mul, e]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ x y => obtain ⟨b, m, e⟩ := x r; obtain ⟨b', m', e'⟩ := y r; exact ⟨_, add_mem m m', by rw [map_add, e, e', mul_add]⟩
    | smul s _ _ x => simpa [mul_assoc] using x (r * s)
  replace m := (Ideal.map_sup ..).trans_le (sup_le (c.symm.power J n) (zero.trans bot_le)) (Ideal.mem_map_of_mem (q.comp C) m)
  rw [map_mul, map_pow] at m
  obtain ⟨b, m, eq⟩ := key (Ideal.mem_of_dvd _ (mul_dvd_mul_right (c.dvd x e) _) m) (φ h ^ (2 * k) * r * q (monomial κ 1))
  exact Submodule.mem_sup.2 ⟨b, m, _, show φ _ = 0 by simp only [map_sub, map_mul, map_pow, eq, hg]; simp only [RingHom.comp_apply]; ring, add_sub_cancel ..⟩

theorem mem_pow_of_thick [Algebra ℚ A] (ch : h ∈ chart ν I) (m : g ∈ thick ν k I) : h ^ (3 * k) * g ∈ I ^ k := by
  obtain ⟨f, hf, -, e⟩ := ch
  have euler {j : ℕ} {g} (m : g ∈ I ^ j) : j * h * g - ∑ l, f l * deriv ν l g ∈ I ^ (j + 1) := by
    induction j generalizing g with
    | zero => simpa using sum_mem fun l _ => I.mul_mem_right _ (hf l)
    | succ j ih =>
      refine Submodule.mul_induction_on m (fun x a y b => ?_) fun x y a b => ?_
      · convert (I ^ (j + 1 + 1)).add_mem (Ideal.mul_mem_mul (ih a) b) ((pow_add I j 2).ge (Ideal.mul_mem_mul a (e y b))) using 1
        simp [mul_add, Finset.sum_add_distrib, mul_left_comm (f _), ← Finset.mul_sum]; ring
      · convert add_mem a b using 1; simp [mul_add, Finset.sum_add_distrib]; ring
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [mem_thick] at m
    obtain rfl | ne := eq_or_ne k 0
    · simpa using I.mul_mem_left (h ^ 3) (m 0 (by simp))
    have a := ih ((mem_thick ν).2 fun κ l => m κ (by omega))
    have b (l) : h ^ (3 * k) * deriv ν l g ∈ I ^ k := ih ((mem_thick ν).2 fun κ lt => by
      rw [taylor_deriv, coeff_pderiv]; exact I.mul_mem_right _ (m _ (by simpa)))
    have := add_mem (euler (Ideal.mul_mem_left _ h a)) (sum_mem (t := .univ) fun l _ => pow_succ' I k ▸ Ideal.mul_mem_mul (hf l)
      (show deriv ν l (h * (h ^ (3 * k) * g)) ∈ I ^ k by
        convert add_mem (Ideal.mul_mem_left _ h (b l)) (Ideal.mul_mem_left _ ((3 * k + 1 : ℕ) * deriv ν l h) a) using 1
        rw [← mul_assoc, ← pow_succ']; simp; ring))
    rw [← Ideal.unit_mul_mem_iff_mem _ ((Nat.cast_ne_zero.2 ne).isUnit.map (algebraMap ℚ _))]
    convert Ideal.mul_mem_left _ h this using 1; simp; ring

variable (ν) in
def jet (j : σ) (κ : τ →₀ ℕ) : MvPolynomial σ A →ₗ[A] MvPolynomial σ A := .mulLeft A (X j ^ κ.degree) ∘ₗ (lcoeff _ κ).restrictScalars A ∘ₗ (taylor ν).toLinearMap

theorem jet_apply {j κ} : jet ν j κ g = X j ^ κ.degree * (taylor ν g).coeff κ := rfl

theorem jet_map {j κ} (e : A →+* B) : jet ν j κ (map e g) = map e (jet ν j κ g) := by simp [jet_apply, taylor_map, coeff_map]

theorem jet_homogeneous {j κ e} (hg : g.IsHomogeneous e) : (jet ν j κ g).IsHomogeneous e := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isHomogeneous_zero ..
  | add _ _ _ _ a b => simpa using a.add b
  | monomial m r eq =>
    subst eq
    induction m using steps generalizing κ with
    | zero => by_cases z : κ = 0 <;> simp [jet_apply, z, eq_comm, coeff_C, isHomogeneous_zero, isHomogeneous_C]
    | succ m i ih =>
      rw [monomial_add_single, jet_apply, map_mul, pow_one, taylor_X, mul_add, Finset.mul_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, mul_add, Finset.mul_sum, map_add,
        Finsupp.weight_single]
      refine .add ?_ (.sum _ _ _ fun l _ => ?_)
      · rw [mul_comm _ (C _), coeff_C_mul, mul_comm (X i), ← mul_assoc]; exact ih.mul (isHomogeneous_X ..)
      rw [mul_smul_comm, coeff_smul, mul_smul_comm, coeff_mul_X']
      refine zsmul_mem (K := homogeneousSubmodule ..) ?_ _
      split_ifs with k
      · obtain ⟨κ, rfl⟩ := le_iff_exists_add'.1 (show .single l 1 ≤ κ by simpa [Nat.one_le_iff_ne_zero] using k)
        simpa [jet_apply, pow_succ, mul_right_comm] using (ih (κ := κ)).mul (isHomogeneous_X A j)
      · simp

theorem jet_component {j κ e} : jet ν j κ (homogeneousComponent e g) = homogeneousComponent e (jet ν j κ g) := by
  induction g using induction_on' with
  | add => simp [*]
  | monomial m r =>
    have := isHomogeneous_monomial (d := m) r rfl
    rw [homogeneousComponent_of_mem this, homogeneousComponent_of_mem (jet_homogeneous this)]; split_ifs <;> simp

end GaussianVarieties.Transfer
