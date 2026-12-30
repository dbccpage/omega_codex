import Mathlib
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Pointwise
variable {P ι σ K : Type} [CommRing P] [Fintype ι] {h f : P} {A B : Ideal P}

def away (h : P) (A : Ideal P) : Ideal P := (A.map (algebraMap P (Localization.Away h))).under P

theorem mem_away : f ∈ away h A ↔ ∃ k : ℕ, h ^ k * f ∈ A :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers h) ..).trans Set.exists_range_iff

theorem le_away : A ≤ away h A := Ideal.le_comap_map
@[gcongr] theorem away_mono (l : A ≤ B) : away h A ≤ away h B := Ideal.comap_mono (Ideal.map_mono l)

theorem exists_exponent [IsNoetherianRing P] (h : P) (A : Ideal P) : ∃ e : ℕ, ∀ f ∈ away h A, h ^ e * f ∈ A := by
  obtain ⟨e, k⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing P› ⟨fun n : ℕ => A.colon {h ^ n}, fun _ _ l _ m =>
    Submodule.mem_colon_singleton.2 (A.mem_of_dvd (mul_dvd_mul_left _ (pow_dvd_pow _ l)) (Submodule.mem_colon_singleton.1 m))⟩
  refine ⟨e, fun f m => (mem_away.1 m).elim fun n m => ?_⟩
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.1 ((k (e + n) le_self_add).ge (Submodule.mem_colon_singleton.2 (A.mem_of_dvd (⟨h ^ e, by simp; ring⟩ : _ ∣ f • h ^ (e + n)) m)))

def regular (A : Ideal P) : Submonoid P where
  carrier := {h | ∀ f, h * f ∈ A → f ∈ A}
  one_mem' := by simp
  mul_mem' a b f m := b f (a _ (mul_assoc _ _ f ▸ m))

def power (J : ι → Finset P) (n : ι → ℕ) : Ideal P := ∏ i, Ideal.span (J i : Set P) ^ n i

variable {J : ι → Finset P} {n n' : ι → ℕ}

theorem power_add : power J (n + n') = power J n * power J n' := by simp [power, pow_add, Finset.prod_mul_distrib]

theorem power_anti (l : ∀ i, n i ≤ n' i) : power J n' ≤ power J n := by
  rw [← add_tsub_cancel_of_le (show n ≤ n' from l), power_add]; exact Ideal.mul_le_inf.trans inf_le_left

theorem power_succ (n : ι →₀ ℕ) (i) : power J ⇑(n + .single i 1) = power J n * .span (J i) := by
  classical rw [Finsupp.coe_add, power_add]; simp [power, Finsupp.single_apply, -Ideal.one_eq_top]

omit [Fintype ι] in
theorem steps {p : (ι →₀ ℕ) → Prop} (zero : p 0) (succ : ∀ n i, p n → p (n + .single i 1)) (n) : p n :=
  n.induction₂ zero fun i k n _ _ h => k.rec (by simpa) fun k h => by simpa [add_assoc] using succ _ i h

theorem exists_linear [IsNoetherianRing P] (J : ι → Finset P) (I : Ideal P) (h : P) :
    ∃ e : ℕ, ∀ n, ∀ f ∈ away h (power J n ⊔ I), h ^ (e * ∑ i, n i) * f ∈ power J n ⊔ I := by
  classical
  let ρ := aeval (R := P) fun y : Σ i, J i => monomial (.single y.1 1) y.2.1
  have onto (n : ι →₀ ℕ) : power J n ≤ ρ.range.toSubmodule.comap (monomial n) := by
    induction n using steps with
    | zero => exact fun f _ => ⟨C f, by simp⟩
    | succ n i ih =>
      rw [power_succ, ← (power J n).span_eq, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨F, e⟩ : ∃ F, ρ F = monomial n a := ih ha
      exact ⟨F * X ⟨i, b, hb⟩, show ρ _ = _ by rw [map_mul, e]; simp [ρ]⟩
  have step (B : Ideal P) : ∃ e : ℕ, ∀ n : ι →₀ ℕ, ∀ f ∈ power J n, f ∈ away h (power J n * B ⊔ I) → h ^ e * f ∈ power J n * B ⊔ I := by
    let N : Ideal (MvPolynomial (Σ i, J i) P) :=
      { carrier := {F | ∀ n : ι →₀ ℕ, (ρ F).coeff n ∈ power J n * B ⊔ I}
        zero_mem' := by simp
        add_mem' a b n := by simpa using add_mem (a n) (b n)
        smul_mem' G F m := by
          induction G using MvPolynomial.induction_on with
          | C a => exact fun n => by simpa using Ideal.mul_mem_left _ a (m n)
          | add _ _ a b => exact fun n => by simpa [add_mul] using add_mem (a n) (b n)
          | mul_X G y ih =>
            intro n
            rw [smul_eq_mul, mul_right_comm, map_mul, aeval_X, coeff_mul_monomial']
            split_ifs with l
            · obtain ⟨n, rfl⟩ := le_iff_exists_add'.1 l
              rw [add_tsub_cancel_right, power_succ, mul_right_comm]
              exact ((Ideal.sup_mul ..).trans_le (sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_left) _)) (Ideal.mul_mem_mul (ih n) (Ideal.subset_span y.2.2))
            · simp }
    refine (exists_exponent (C h) N).imp fun e k n f m a => ?_
    obtain ⟨F, eq⟩ : ∃ F, ρ F = monomial n f := onto n m
    have key (k : ℕ) : C h ^ k * F ∈ N ↔ h ^ k * f ∈ power J n * B ⊔ I := by
      change (∀ _, _) ↔ _
      rw [← C_pow, map_mul, eq, aeval_C, algebraMap_eq, C_mul_monomial]
      exact ⟨fun x => by simpa using x n, fun x n' => by by_cases e : n = n' <;> simp_all⟩
    exact (key e).1 (k F (mem_away.2 ((mem_away.1 a).imp fun k => (key k).2)))
  choose e he using fun i => step (.span (J i))
  refine ⟨∑ i, e i, Finsupp.equivFunOnFinite.surjective.forall.2 fun n => ?_⟩
  change ∀ f ∈ away h (power J n ⊔ I), h ^ (_ * ∑ i, n i) * f ∈ power J n ⊔ I
  induction n using steps with
  | zero => simp [power, Ideal.top_pow]
  | succ n i ih =>
    rw [power_succ]
    intro f m
    obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.1 (ih f (away_mono (sup_le_sup_right (Ideal.mul_le_inf.trans inf_le_left) _) m))
    refine Ideal.mem_of_dvd _ ?_ (add_mem (he i n a ha ?_) (Ideal.mem_sup_right (I.mul_mem_left (h ^ e i) hb)))
    · rw [← mul_add, eq, ← mul_assoc, ← pow_add]
      exact mul_dvd_mul_right (pow_dvd_pow _ (by simpa [Finset.sum_add_distrib, mul_add, add_comm] using Finset.single_le_sum (f := e) (by simp) (Finset.mem_univ i))) _
    · rw [eq_sub_of_add_eq eq]; exact sub_mem (Ideal.mul_mem_left _ _ m) (le_away (Ideal.mem_sup_right hb))

def bracket [DecidableEq P] (n : ℕ) : Finset P →* Ideal P where
  toFun s := .span (powMonoidHom n '' s)
  map_one' := by simp
  map_mul' _ _ := by rw [Finset.coe_mul, Set.image_mul, Ideal.span_mul_span]

theorem bracket_le [DecidableEq P] (s : Finset P) (n : ℕ) : bracket n s ≤ Ideal.span (s : Set P) ^ n :=
  Ideal.span_le.2 (Set.image_subset_iff.2 fun _ m => Ideal.pow_mem_pow (Ideal.subset_span m) _)

theorem bracket_union [DecidableEq P] (s t : Finset P) (n : ℕ) : bracket n (s ∪ t) = bracket n s ⊔ bracket n t := by
  simp [bracket, Set.image_union, Ideal.span_union]

theorem le_bracket [DecidableEq P] (s : Finset P) {n : ℕ} (pos : 0 < n) (m : ℕ) : Ideal.span (s : Set P) ^ ((m + s.card) * n) ≤ bracket n s ^ m := by
  induction s using Finset.induction generalizing m with
  | empty => simpa [bracket] using Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right _ pos)
  | insert f s ne ih =>
    rw [Finset.coe_insert, Ideal.span_insert, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup, Finset.card_insert_of_notMem ne, Finset.insert_eq, bracket_union]
    refine Finset.sup_le fun i _ => (Ideal.mul_le_inf.trans inf_le_left).trans (le_trans ?_ (Ideal.pow_le_pow_right (le_add_tsub (b := i / n))))
    rw [pow_add]
    refine Ideal.mul_mono ((Ideal.pow_le_pow_right (Nat.mul_div_le i n)).trans ?_) ((Ideal.pow_le_pow_right ?_).trans' (?_ : _ ^ ((m + (s.card + 1)) * n - i) ≤ _ ^ (m - i / n)))
    · rw [pow_mul]; exact Ideal.pow_right_mono (le_sup_of_le_left (by simp [bracket, Ideal.span_singleton_pow])) _
    · rfl
    obtain l | l := le_total m (i / n)
    · simp [Nat.sub_eq_zero_of_le l]
    refine (Ideal.pow_le_pow_right (Nat.le_sub_of_add_le ?_)).trans ((ih _).trans (Ideal.pow_right_mono le_sup_right _))
    nlinarith [Nat.sub_add_cancel l, Nat.lt_mul_div_succ i pos]

variable [CommRing K]

variable (σ K) in
def forms : Submonoid (MvPolynomial σ K) where
  carrier := {f | ∃ n, f.IsHomogeneous n}
  one_mem' := ⟨_, isHomogeneous_one ..⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩

attribute [local instance] MvPolynomial.gradedAlgebra

theorem component_mem {s : Set (MvPolynomial σ K)} (hs : s ⊆ forms σ K) {f} (m : f ∈ Ideal.span s) (n : ℕ) : homogeneousComponent n f ∈ Ideal.span s :=
  decomposition.decompose'_apply f n ▸ Ideal.homogeneous_span (homogeneousSubmodule σ K) s hs n m

theorem component_mul {h : MvPolynomial σ K} {m} (hh : h.IsHomogeneous m) (n : ℕ) (f) : homogeneousComponent (m + n) (h * f) = h * homogeneousComponent n f := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule σ K) hh

def sat (A : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) := ⨅ j, away (X j) A

theorem mem_sat {A : Ideal (MvPolynomial σ K)} {f} : f ∈ sat A ↔ ∀ j, ∃ k : ℕ, X j ^ k * f ∈ A := by simp only [sat, Ideal.mem_iInf, mem_away]
theorem le_sat {A : Ideal (MvPolynomial σ K)} : A ≤ sat A := le_iInf fun _ => le_away
@[gcongr] theorem sat_mono {A B : Ideal (MvPolynomial σ K)} (l : A ≤ B) : sat A ≤ sat B := iInf_mono fun _ => away_mono l

end GaussianVarieties.Transfer
