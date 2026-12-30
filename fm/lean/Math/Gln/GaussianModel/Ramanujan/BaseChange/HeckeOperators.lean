import Gln.GaussianModel.Ramanujan.BaseChange.SymmetricFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open MvPolynomial RamanujanBound.Lat
variable {n d j : ℕ} {h h' : Hecke n} {α : Fin n → ℂ} {m m' : ℤ}

section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {f : GL (Fin n) K → ℂ}

theorem Spherical.rep (s : Spherical O f) (g : GL (Fin n) K) : f (g • std O K n).rep = f g := by
  simpa using s (g⁻¹ * (g • std O K n).rep) (by simp [mul_smul]) g

variable [Finite (IsLocalRing.ResidueField O)]

theorem act_smul (f : Lat O K n → ℂ) (g : GL (Fin n) K) (A) : act O h (fun B => f (g • B)) A = act O h f (g • A) := by
  induction h using MvPolynomial.induction_on generalizing f with
  | C r => simp
  | add _ _ p q => simp [p, q]
  | mul_X h j ih =>
    simp only [map_mul, Module.End.mul_apply, act_X, ← ih]
    refine congrArg (act O h · A) (_root_.funext fun B => ?_)
    rw [step_apply, step_apply]
    exact congrArg _ (Finset.sum_equiv (MulAction.toPerm g) (by simp [mem_down]) fun _ _ => rfl)

theorem atOne_apply : atOne O h m f = act O h (fun A => f A.rep) ((std O K n).scale (-m)) := rfl

theorem Spherical.atOne_eq (s : Spherical O f) (g : GL (Fin n) K) :
    atOne O h m (fun x => f (g * x)) = act O h (fun A => f A.rep) ((g • std O K n).scale (-m)) := by
  rw [atOne_apply, ← smul_scale, ← act_smul _ g]
  refine congrArg (act O h · _) (_root_.funext fun A => ?_)
  rw [← s.rep, mul_smul, rep_smul]

theorem Spherical.atOne (s : Spherical O f) : Spherical O fun g => atOne O h m fun x => f (g * x) := fun k e g => by
  simp only [s.atOne_eq, mul_smul, e]

theorem Spherical.atOne_mul (s : Spherical O f) :
    Change.atOne O (h * h') (m + m') f = Change.atOne O h m fun g => Change.atOne O h' m' fun x => f (g * x) := by
  simp only [s.atOne_eq]
  simp only [atOne_apply, rep_smul, map_mul, neg_add, ← scale_scale]
  exact (act_smul ..).symm

theorem Spherical.atOne_one (s : Spherical O f) : Change.atOne O 1 m f = f (.scalar (Fin n) (unifUnit O K ^ (-m))) := by
  rw [atOne_apply, map_one]; exact s.rep _

theorem atOne_shift (k : ℕ) : atOne O (h * gen n n ^ k) (m + k) f = atOne O h m f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, pow_succ', mul_left_comm, atOne_apply, atOne_apply, map_mul, act_gen, Module.End.mul_apply, step_apply, down_top,
      Finset.sum_singleton, scale_scale, show -(m + (k + 1 : ℕ)) + 1 = -(m + k) by omega]
    simp

variable (O K h m) in
theorem exists_sum : ∃ (s : Finset (GL (Fin n) K)) (c : GL (Fin n) K → ℂ), (∀ f, atOne O h m f = ∑ x ∈ s, c x * f x) ∧
    ∀ d, HasDegree d h → ∀ x ∈ s, (x • std O K n).level = n * m - d := by
  classical
  have fin (A : Lat O K n) : ∃ c : GL (Fin n) K →₀ ℂ, ∀ f : GL (Fin n) K → ℂ, act O h (fun A => f A.rep) A = Finsupp.linearCombination ℂ f c := by
    induction h using MvPolynomial.induction_on generalizing A with
    | C r => exact ⟨.single A.rep r, by simp⟩
    | add _ _ p q => obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (p A) (q A); exact ⟨a + b, by simp [p, q]⟩
    | mul_X h j ih =>
      choose c e using ih
      exact ⟨((√(residues O : ℝ) : ℝ) ^ ((j.1 + 1) * (n - (j + 1))) : ℂ)⁻¹ • ∑ B ∈ down (j + 1) A, c B, fun f => by
        rw [mul_comm h]; simp [step_apply, e]⟩
  have lev {d} : HasDegree d h → ∀ f (A : Lat O K n), (∀ B : Lat O K n, B.level = A.level - d → f B = 0) → act O h f A = 0 :=
    degree_induction (Q := fun d h => ∀ f (A : Lat O K n), (∀ B : Lat O K n, B.level = A.level - d → f B = 0) → act O h f A = 0)
      (fun r f A z => by simp [z A (by simp)]) (by simp)
      (fun j f A z => by rw [act_X, step_apply, (down ..).sum_eq_zero fun B m => z B (mem_between.1 m).2.2, mul_zero])
      (fun _ _ _ p q f A z => by simp [p f A z, q f A z])
      fun _ _ _ _ p q f A z => by rw [map_mul]; exact p _ A fun B b => q f B fun C c => z C (by omega)
  obtain ⟨c, e⟩ := fin ((std O K n).scale (-m))
  refine ⟨c.support, c, e, fun d k x s => by_contra fun ne => Finsupp.mem_support_iff.1 s ?_⟩
  have := (e (Pi.single x 1)).symm.trans (lev k _ _ fun B l => Pi.single_eq_of_ne (by rintro rfl; simp [l] at ne) _)
  simpa [Finsupp.linearCombination_apply, Pi.single_apply] using this

variable (O K) in
private def Adjoint (h : Hecke n) (m : ℤ) (h' : Hecke n) (m' : ℤ) : Prop :=
  ∀ f : GL (Fin n) K → ℂ, Spherical O f → (Spherical O fun x => f x⁻¹) → atOne O h' m' f = star (atOne O h m fun x => star (f x⁻¹))

private theorem Adjoint.mul {k k' : Hecke n} {l l'} (p : Adjoint O K h m h' m') (q : Adjoint O K k l k' l') :
    Adjoint O K (h * k) (m + l) (h' * k') (m' + l') := fun f s s' => by
  have t : Spherical O fun x => star (f x⁻¹) := fun k e g => congrArg star (s' k e g)
  rw [s.atOne_mul, p _ s.atOne fun y e g => congrArg _ (_root_.funext fun x => by simpa [mul_assoc] using s' y e (x⁻¹ * g)), mul_comm, add_comm, t.atOne_mul]
  have := q (fun x => star (atOne O h m fun g => star (f (x⁻¹ * g)⁻¹)))
    (fun y e x => by simp only [mul_inv_rev, inv_inv, ← mul_assoc, s y e]) fun y e x => by
      simp only [inv_inv]; exact congrArg star (t.atOne y e x)
  simp only [star_star, inv_inv] at this
  obtain ⟨⟨_, _, a, -⟩, _, _, b, -⟩ := And.intro (exists_sum h m O K) (exists_sum k' l' O K)
  rw [← this]
  simp only [a, b, star_sum, star_mul', star_star, Finset.mul_sum, mul_inv_rev, inv_inv]
  exact Finset.sum_comm.trans (by simp only [mul_left_comm])

private theorem adjoint_gen {i} (e : i + j = n) : Adjoint O K (gen n i) 0 (gen n j) 1 := fun f s s' => by
  simp only [atOne_apply, act_gen, step_apply, star_mul', star_sum, star_star, down_eq_up ((add_comm j i).trans e), scale_scale,
    neg_add_cancel, neg_zero, scale_zero]
  congr 1
  · subst e; simp [mul_comm]
  have σ := Finset.equivOfCardEq (s := up i (std O K n)) (t := down i (std O K n)) (by rw [down_eq_up e, card_up, card_up, subspaces_symm e])
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (down ..)]
  refine Fintype.sum_equiv σ _ _ fun B => ?_
  obtain ⟨g, a, b⟩ := exists_smul_pair B.2 (mem_down.1 (σ B).2)
  have := s'.rep g
  rw [a] at this
  rw [this, ← s.rep g⁻¹, inv_smul_eq_iff.2 b.symm]

theorem Spherical.atOne_adjoint (s : Spherical O f) (s' : Spherical O fun x => f x⁻¹) (e : HasDegree d h) :
    Change.atOne O (adjoint h) (d - m) f = star (Change.atOne O h m fun x => star (f x⁻¹)) := by
  have one (m) : Adjoint O K (1 : Hecke n) m 1 (-m) := fun f s s' => by
    rw [s.atOne_one, Spherical.atOne_one fun k e g => congrArg star (s' k e g)]; simp
  have : Adjoint O K h 0 (adjoint h) d := by
    refine degree_induction (Q := fun d h => Adjoint O K h 0 (adjoint h) d) (fun r f s s' => ?_) (fun _ _ _ _ => by simp [atOne_apply])
      (fun j f s s' => ?_) (fun _ _ _ p q f s s' => ?_) (fun _ _ _ _ p q => by simpa using p.mul q) e
    · simpa [atOne_apply] using congr(star r * $(one 0 f s s'))
    · rw [adjoint_X, Nat.cast_succ, add_comm (j : ℤ), atOne_shift, ← gen_succ]
      exact adjoint_gen (Nat.add_sub_of_le j.2) f s s'
    · simpa [atOne_apply] using congr($(p f s s') + $(q f s s'))
  simpa only [mul_one, zero_add, sub_eq_add_neg] using this.mul (one m) f s s'

end

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp
variable {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA n E → ℂ}

theorem spherical_iff : IsUnramified v φ ↔ ∀ g, Spherical (v.adicCompletionIntegers E) fun x => φ (g * matrixAt v x) :=
  ⟨fun u g k e x => by simp only [map_mul, ← mul_assoc]; exact u k (smul_std_eq.1 e) _, fun s k m g => by simpa using s g k (smul_std_eq.2 m) 1⟩

theorem hecke_matrixAt (g x) : hecke v h m φ (g * matrixAt v x) = atOne (v.adicCompletionIntegers E) h m fun y => φ (g * matrixAt v (x * y)) := by
  simp only [hecke, map_mul, mul_assoc]

theorem unramified_hecke (u : IsUnramified v φ) : IsUnramified v (hecke v h m φ) := spherical_iff.2 fun g => by
  simp only [hecke_matrixAt]; exact (spherical_iff.1 u g).atOne

theorem hecke_mul (u : IsUnramified v φ) : hecke v (h * h') (m + m') φ = hecke v h m (hecke v h' m' φ) := _root_.funext fun g =>
  (spherical_iff.1 u g).atOne_mul.trans (congrArg _ (_root_.funext fun _ => (hecke_matrixAt ..).symm))

theorem hecke_one (u : IsUnramified v φ) : hecke v 1 0 φ = φ := _root_.funext fun g => (spherical_iff.1 u g).atOne_one.trans (by simp)

theorem hecke_pow (u : IsUnramified v φ) (k : ℕ) : hecke v (h ^ k) (m * k) φ = (hecke v h m)^[k] φ := by
  induction k with
  | zero => simpa using hecke_one u
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, ← hecke_mul u, pow_succ', Nat.cast_succ, mul_add_one, add_comm]

theorem hecke_gen (g) : hecke v (gen n j) 0 φ g = ((√(v.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) : ℂ)⁻¹ * heckeOp v j φ g := by
  simp [hecke, atOne_apply, step_apply, residues_eq, heckeOp]

theorem hecke_satake (s : HasSatake v φ α) : hecke v h 0 φ = value α h • φ := by
  induction h using MvPolynomial.induction_on with
  | C r => ext g; simpa [hecke, atOne_apply] using congr(r * $(hecke_one s.1) g)
  | add _ _ p q => ext g; simpa [hecke, atOne_apply, add_mul] using congr($p g + $q g)
  | mul_X h j ih =>
    have : hecke v (X j) 0 φ = esym α (j + 1) • φ := _root_.funext fun g => by
      rw [← gen_succ, hecke_gen, (hasSatake_iff.1 s).2, heckeValue, mul_smul]
      exact inv_mul_cancel_left₀ (pow_ne_zero _ (mod_cast (Real.sqrt_pos.2 (by exact_mod_cast (one_lt_pnorm v).pos)).ne')) _
    rw [← add_zero (0 : ℤ), hecke_mul s.1, this, map_mul, value_X, mul_comm, mul_smul, ← ih]
    exact _root_.funext fun g => (atOne _ h 0).map_smul _ fun x => φ (g * matrixAt v x)

end RamanujanBound.Change
