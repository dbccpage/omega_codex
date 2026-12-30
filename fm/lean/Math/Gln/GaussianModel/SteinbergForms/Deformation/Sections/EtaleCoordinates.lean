import Gln.GaussianModel.SteinbergForms.Deformation.Sections.RegularFunctions

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian Submodule Filter IsLocalRing

theorem pow_le_subalgebra {R O : Type} [CommRing R] [CommRing O] [Algebra R O] {U : Submodule R O} {C : Subalgebra R O} (h : U ≤ C.toSubmodule) (n : ℕ) {x}
    (m : x ∈ U ^ n) : x ∈ C := Submodule.pow_induction_on_left (C := (· ∈ C)) U C.algebraMap_mem (fun _ _ => add_mem) (fun _ m _ => C.mul_mem (h m)) m

section
open MvPolynomial
variable {k κ O : Type} [Field k] [Fintype κ] [CommRing O] [Algebra k O]

theorem exists_relation (z : κ → O) {U : Submodule k O} (o : 1 ∈ U) (m : ∀ i, z i ∈ U) {g c : ℕ} (l : Fintype.card κ = g + 1)
    (h : ∀ n > 0, Module.rank k ↥(U ^ n) ≤ (c * n ^ g : ℕ)) : ∃ P : MvPolynomial κ k, aeval z P = 0 ∧ P ≠ 0 := by
  classical
  by_contra! i
  let n := c * (g + 1) ^ g + 1
  let e (a : κ → Fin n) : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm (a ·)
  have j : Function.Injective e := fun a b h => funext fun i => Fin.ext congr($h i)
  have u (a) : aeval z (monomial (e a) (1 : k)) ∈ U ^ ((g + 1) * n) := by
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_pow]
    exact pow_le_pow_right' (one_le.2 o) ((Finset.sum_le_card_nsmul _ _ n fun i _ => by simp [e]).trans (by simp [l]))
      (SetLike.prod_pow_mem_graded (U ^ ·) (fun _ => 1) z (e a) (F := .univ) (by simpa))
  have := (LinearIndependent.of_comp (v := fun a => (⟨_, u a⟩ : ↥(U ^ ((g + 1) * n)))) (Submodule.subtype _)
    (((basisMonomials κ k).linearIndependent.map' (aeval z).toLinearMap (LinearMap.ker_eq_bot'.2 i)).comp e j)).cardinal_le_rank.trans
    (h _ (by positivity))
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_fun, Fintype.card_fin, l, _root_.pow_succ', mul_pow, ← mul_assoc] at this
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right this (by positivity))

theorem chain_rule (d : Derivation k O O) (z : κ → O) (P : MvPolynomial κ k) : d (aeval z P) = ∑ i, aeval z (pderiv i P) * d (z i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => simp only [map_add, a, b, add_mul, Finset.sum_add_distrib]
  | mul_X P i a => simp [a, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Pi.single_apply, apply_ite]

theorem exists_pderiv_ne [Nontrivial O] [NoZeroDivisors O] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (z : κ → O) (P : MvPolynomial κ k) (e : aeval z P = 0)
    (n : P ≠ 0) : ∃ P : MvPolynomial κ k, aeval z P = 0 ∧ ∃ i, aeval z (pderiv i P) ≠ 0 := by
  obtain ⟨P, ⟨e, n⟩, m⟩ := (measure totalDegree).wf.has_min {P : MvPolynomial κ k | aeval z P = 0 ∧ P ≠ 0} ⟨P, e, n⟩
  refine ⟨P, e, ?_⟩
  by_contra! h
  have o : 0 < P.totalDegree := Nat.pos_of_ne_zero fun d => by
    rw [totalDegree_eq_zero_iff_eq_C.1 d] at e n
    simp_all
  have d (i) : pderiv i P = 0 := by_contra fun n => m _ ⟨h i, n⟩ <| (Finset.sup_lt_iff o).2 fun d s =>
    lt_of_lt_of_le (by simp [Finsupp.sum_add_index']) (le_totalDegree (s := d + .single i 1)
      (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv (i := i) P d ▸ mem_support_iff.1 s))))
  obtain ⟨Q, rfl⟩ : P ∈ (frobenius (MvPolynomial κ k) p).range := by
    rw [P.as_sum]; refine sum_mem fun s m => ?_
    have dv (i : κ) : p ∣ s i := by
      obtain h | h := (s i).eq_zero_or_pos
      · simp [h]
      obtain ⟨t, rfl⟩ := (le_iff_exists_add' (a := Finsupp.single i 1) (b := s)).1 (Finsupp.single_le_iff.2 h)
      exact (CharP.cast_eq_zero_iff k p _).1 (by simpa [d, mem_support_iff.1 m] using (coeff_pderiv (i := i) P t).symm)
    obtain ⟨c, e⟩ := surjective_frobenius k p (P.coeff s)
    exact ⟨monomial (s.mapRange (· / p) (by simp)) c, by
      rw [frobenius_def, monomial_pow, ← e]; congr 2; ext i; exact Nat.mul_div_cancel' (dv i)⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (Fact.out : p.Prime).two_le
  rw [frobenius_def] at e n m o
  have q0 : Q ≠ 0 := by simpa using n
  have t (j) : (Q ^ j).totalDegree = j * Q.totalDegree := by
    induction j with
    | zero => simp
    | succ j h => rw [_root_.pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ q0) q0, h, add_one_mul]
  refine m Q ⟨by simpa using e, q0⟩ (show Q.totalDegree < (Q ^ _).totalDegree from ?_)
  rw [t] at o ⊢; exact lt_mul_left (Nat.pos_of_mul_pos_left o) (by omega)

end

open MvPowerSeries
variable {V ι α R R' : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [CommRing R] [IsLocalRing R] [CommRing R'] {p : ℕ}
  {A : Torus V ι} {Λ : Submodule ℤ V} {H : Matrix ι ι ℂ} {π : R} (X : Scheme A Λ p R)

theorem exists_isUnit_iff (h : A.Ample Λ H) {f} (m : f ∈ X.Θ H) : (∃ a, IsUnit (f a)) ↔ (f 0).map (residue R) ≠ 0 := by
  simp only [isUnit_iff_residue, ← not_forall, Ne, not_iff_not]
  exact ⟨fun z => congr($((X.map (residue R)).eq_zero_of_values h (mem_mapSys _ m) z) 0),
    fun z a => congr(constantCoeff ($((X.map (residue R)).eq_zero_of_jet h (mem_mapSys _ m) z) a))⟩

variable [A.HasCM] [Λ.IsLattice ℚ]

def generic : Filter (tame Λ p) where
  sets := {S | ∃ H, A.Ample Λ H ∧ ∃ f ∈ X.Θ H, (∃ a, IsUnit (f a)) ∧ ∀ a, IsUnit (f a) → a ∈ S}
  univ_sets := let ⟨H, h⟩ := A.exists_ample Λ; let ⟨f, m, u⟩ := X.exists_unit h {0}; ⟨H, h, f, m, ⟨0, by simpa using u⟩, by simp⟩
  sets_of_superset := fun ⟨H, h, f, m, u, l⟩ s => ⟨H, h, f, m, u, fun a i => s (l a i)⟩
  inter_sets := fun ⟨_, h, _, m, u, a⟩ ⟨_, k, _, n, v, b⟩ => ⟨_, h.add k, _, X.mul_mem h k m n,
    (exists_isUnit_iff X (h.add k) (X.mul_mem h k m n)).2 (by simp [(exists_isUnit_iff X h m).1 u, (exists_isUnit_iff X k n).1 v]),
    fun c i => ⟨a c (isUnit_of_mul_isUnit_left i), b c (isUnit_of_mul_isUnit_right i)⟩⟩

instance : (generic X).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, _, _, _, ⟨a, u⟩, l⟩ => ⟨a, l a u⟩

theorem tendsto_generic (c) : Tendsto (c + ·) (generic X) (generic X) := fun _ ⟨_, h, f, m, ⟨a, i⟩, l⟩ =>
  let ⟨_, j, k⟩ := below_translate X h c {a - c}
  ⟨_, h.nsmul two_pos, _, k _ ⟨f, m, rfl⟩, ⟨a - c, (j _ (by simp)).mul (by simpa)⟩, fun b i => l _ (by
    simpa [add_comm] using isUnit_of_mul_isUnit_right i)⟩

variable [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p]

theorem exists_equations (e : maximalIdeal R = .span {π}) (h : A.Ample Λ H) (normal : ∀ n > 0, X.Θ (n • H) = X.Θ H ^ n) :
    ∃ θ ∈ X.Θ H, ∃ v : tame Λ p → MvPowerSeries ι R, (∀ᶠ a in generic X, θ a * v a = 1) ∧ ∃ y : ι → tame Λ p → MvPowerSeries ι R,
      (∀ i, y i ∈ (R ∙ v) * X.Θ H) ∧ ∀ w ∈ (R ∙ v) * X.Θ H, ∃ P : MvPolynomial (Option ι) R, ∃ x ∈ Algebra.adjoin R ((R ∙ v) * X.Θ H : Submodule R _).carrier,
        ∀ᶠ a in generic X, P.aeval (·.elim w y) a = π • x a ∧ IsUnit ((P.pderiv none).aeval (·.elim w y) a) := by
  classical
  obtain ⟨θ, m, u⟩ := X.exists_unit h {0}
  replace u := u 0 (by simp)
  choose f fm f0 f1 using X.exists_coords h 0
  obtain ⟨v, i⟩ : ∃ v : tame Λ p → MvPowerSeries ι R, ∀ a, IsUnit (θ a) → θ a * v a = 1 := ⟨_, fun a => Ring.mul_inverse_cancel (θ a)⟩
  have g : ∀ᶠ a in generic X, IsUnit (θ a) := ⟨H, h, θ, m, ⟨0, u⟩, fun _ => id⟩
  have ym (i) := mul_mem_mul (mem_span_singleton_self (R := R) v) (fm i)
  refine ⟨θ, m, v, g.mono i, (v * f ·), ym, fun w wm => ?_⟩
  set U := (R ∙ v) * X.Θ H
  set z : Option ι → tame Λ p → MvPowerSeries ι R := (·.elim w (v * f ·))
  have zm : ∀ i, z i ∈ U := Option.rec wm ym
  have hom (P : MvPolynomial (Option ι) R) : ∃ n > 0, ∃ F ∈ X.Θ H ^ n, ∀ a, θ a * v a = 1 → P.aeval z a = v a ^ n * F a := by
    induction P using MvPolynomial.induction_on with
    | C r => exact ⟨1, one_pos, r • θ, by simpa using smul_mem _ r m, fun a e => by simp [mul_comm, e, Algebra.algebraMap_eq_smul_one]⟩
    | add P Q a b =>
      obtain ⟨n, o, F, s, a⟩ := a
      obtain ⟨k, -, G, t, b⟩ := b
      refine ⟨n + k, by omega, _, pow_add (X.Θ H) n k ▸ add_mem (mul_mem_mul s (pow_mem_pow _ m k)) (mul_mem_mul (pow_mem_pow _ m n) t), fun c e => ?_⟩
      simp only [map_add, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, a c e, b c e]
      linear_combination -(v c ^ n * F c) * congr($e ^ k) - v c ^ k * G c * congr($e ^ n)
    | mul_X P j a =>
      obtain ⟨n, o, F, s, a⟩ := a
      obtain ⟨G, t, b⟩ := mem_span_singleton_mul.1 (zm j)
      exact ⟨n + 1, by omega, _, mul_mem_mul s t, fun c e => by simp only [map_mul, Pi.mul_apply, a c e, MvPolynomial.aeval_X, ← b]; ring⟩
  let r : (tame Λ p → MvPowerSeries ι R) →+* MvPowerSeries ι (ResidueField R) := (MvPowerSeries.map (residue R)).comp (Pi.evalRingHom _ 0)
  have r1 : r v * r θ = 1 := by simpa [r, mul_comm] using congr($(i 0 u).map (residue R))
  obtain ⟨c, b, -, cv, -⟩ := X.exists_basis h
  let S := (X.map (residue R)).Θ
  let ev := Pi.evalAlgHom (ResidueField R) (fun _ : tame Λ p => MvPowerSeries ι (ResidueField R)) 0
  have su {F} (m : F ∈ X.Θ H) : r v * r F ∈ (ResidueField R ∙ r v) * (S H).map ev.toLinearMap :=
    mul_mem_mul (mem_span_singleton_self _) ⟨_, mem_mapSys _ m, rfl⟩
  obtain ⟨P, a, n⟩ := exists_relation (r ∘ z) (r1 ▸ su m) (fun j => let ⟨G, t, b⟩ := mem_span_singleton_mul.1 (zm j); by simpa [← b] using su t)
    (c := c) Fintype.card_option fun n o => by
      obtain ⟨d, b, -, dv, -⟩ := (X.map (residue R)).exists_basis (h.nsmul o)
      obtain rfl : d = c * n ^ Fintype.card ι := by rw [Torus.vol_nsmul, ← cv, mul_comm] at dv; exact mod_cast dv
      refine (Submodule.rank_mono ?_).trans ((rank_map_le (.mulLeft _ (r v ^ n) ∘ₗ ev.toLinearMap) (S (n • H))).trans (by rw [rank_eq_card_basis b, Fintype.card_fin]))
      rw [mul_pow, span_pow, Set.singleton_pow, ← Submodule.map_pow]
      intro x m
      obtain ⟨_, ⟨F, t, rfl⟩, rfl⟩ := mem_span_singleton_mul.1 m
      exact ⟨F, (X.map _).pow_le h o t, rfl⟩
  obtain ⟨P, a, j, n⟩ := exists_pderiv_ne p _ P a n
  replace n : (P.pderiv none).aeval (r ∘ z) ≠ 0 := fun o => by
    obtain _ | j := j
    · exact n o
    let J : Matrix ι ι _ := .of fun i j => MvPowerSeries.pderiv (R := ResidueField R) j (r (z (some i)))
    have : constantCoeff.mapMatrix J = constantCoeff (r v) • 1 := by
      ext i j
      have : constantCoeff (MvPowerSeries.pderiv (R := ResidueField R) j (r (f i))) = if i = j then 1 else 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]; simp [r, f1]
      simp [J, z, this, Matrix.one_apply, show constantCoeff (r (f i)) = 0 by simp [r, f0]]
    refine n (congrFun (Matrix.eq_zero_of_vecMul_eq_zero (M := J) (v := fun i => (P.pderiv (some i)).aeval (r ∘ z)) (fun d => ?_) (funext fun j => ?_)) j)
    · have e := constantCoeff.map_det J
      rw [this, d, map_zero, Matrix.det_smul, Matrix.det_one, mul_one] at e
      exact pow_ne_zero _ ((IsUnit.of_mul_eq_one _ r1).map constantCoeff).ne_zero e.symm
    · have := chain_rule (MvPowerSeries.pderiv (R := ResidueField R) j) (r ∘ z) P
      rw [a, map_zero, Fintype.sum_option, o, zero_mul, zero_add] at this
      exact this.symm
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective P
  have k (P : MvPolynomial (Option ι) R) : (P.map (residue R)).aeval (r ∘ z) = (P.aeval z 0).map (residue R) := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [MvPowerSeries.algebraMap_apply]
    | add P Q a b => simp only [map_add, a, b, Pi.add_apply]
    | mul_X P j a => simp only [map_mul, a, Pi.mul_apply, MvPolynomial.map_X, MvPolynomial.aeval_X]; rfl
  obtain ⟨d, o, F, s, l⟩ := hom P
  obtain ⟨d', o', F', s', l'⟩ := hom (P.pderiv none)
  rw [k, l 0 (i 0 u), map_mul, map_pow] at a
  rw [MvPolynomial.pderiv_map, k, l' 0 (i 0 u), map_mul] at n
  replace a := ((IsUnit.of_mul_eq_one _ r1).pow d).mul_right_eq_zero.1 a
  obtain ⟨G, t, rfl⟩ := exists_smul_eq (π := π) X (h.nsmul o) (X.pow_le h o s) (a := 0) fun d =>
    Ideal.mem_span_singleton.1 (e ▸ (residue_eq_zero_iff _).1 congr(coeff d $a))
  replace s' := X.pow_le h o' s'
  have g' : ∀ᶠ a in generic X, IsUnit (F' a) := ⟨_, h.nsmul o', F', s', (exists_isUnit_iff X (h.nsmul o') s').2 (right_ne_zero_of_mul n), fun _ => id⟩
  refine ⟨P, v ^ d * G, ?_, (g.and g').mono fun a u => ⟨by simp [l a (i a u.1)], l' a (i a u.1) ▸ ((IsUnit.of_mul_eq_one_right _ (i a u.1)).pow _).mul u.2⟩⟩
  exact pow_le_subalgebra (U := U) (fun _ m => Algebra.subset_adjoin m) d
    (mul_pow (R ∙ v) (X.Θ H) d ▸ mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self v) d) (normal d o ▸ t))

theorem exists_unramified [Finite α] (e : maximalIdeal R = .span {π}) (j : R →+* R') (s : α → tame Λ p) :
    ∃ y : ι → α → MvPowerSeries ι R', (∀ i, y i ∈ reg (X.map j) s) ∧ Unramified (j π) (.range y) (reg (X.map j) s) := by
  obtain ⟨H, h, n⟩ : ∃ H, A.Ample Λ H ∧ ∀ n > 0, X.Θ (n • H) = X.Θ H ^ n :=
    let ⟨H, h⟩ := A.exists_ample Λ; let ⟨k, n, o⟩ := ((eventually_normal X h).and (eventually_gt_atTop 0)).exists; ⟨_, h.nsmul o, n⟩
  obtain ⟨θ, m, v, g, y, ym, q⟩ := exists_equations X e h n
  obtain ⟨w, ws⟩ := (fg_span_singleton v).mul (fg_Θ X h)
  choose P x xm q using fun x : w => q x (ws ▸ subset_span x.2)
  obtain ⟨b, k⟩ := (eventually_all.2 fun a => (tendsto_generic X (s a)).eventually (g.and (eventually_all.2 q))).exists
  rw [← reg_translate _ s b]
  let _ := j.toAlgebra
  let f : (tame Λ p → MvPowerSeries ι R) →ₐ[R] α → MvPowerSeries ι R' :=
    AlgHom.pi fun a => (MvPowerSeries.mapAlgHom (Algebra.ofId R R')).comp (Pi.evalAlgHom R _ (s a + b))
  have fm {F} (m : F ∈ X.Θ H) : f F ∈ sec (X.map j) (s · + b) H := ⟨_, mem_mapSys j m, rfl⟩
  have o : f θ * f v = 1 := by rw [← map_mul]; exact funext fun a => congr(MvPowerSeries.map j $((k a).1)).trans (map_one _)
  have fr {x} (n : x ∈ (R ∙ v) * X.Θ H) : f x ∈ reg (X.map j) (s · + b) := by
    obtain ⟨F, t, rfl⟩ := mem_span_singleton_mul.1 n
    exact ratio_le_reg h (fm m) o (mem_span_singleton_mul.2 ⟨_, fm t, (map_mul ..).symm⟩)
  let C := Algebra.adjoin R' (f '' w)
  have fa : Algebra.adjoin R ((R ∙ v) * X.Θ H : Submodule R _).carrier ≤ (C.restrictScalars R).comap f := by
    rw [← ws]; exact (Algebra.adjoin_span R).trans_le (Algebra.adjoin_le fun x m => Algebra.subset_adjoin (R := R') ⟨x, m, rfl⟩)
  have r : Rigid (j π) (.range (f ∘ y)) (f '' w) := by
    rintro S a c d _ ⟨z, m, rfl⟩
    refine d _ ⟨z, m, rfl⟩ ⟨ι, fun i => f (i.elim z y), (P ⟨z, m⟩).map (algebraMap R R'), rfl, fun i => a ⟨i, rfl⟩, ?_⟩
    simp only [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap, ← MvPolynomial.comp_aeval_apply]
    refine ⟨?_, Pi.isUnit_iff.2 fun a => ((k a).2 ⟨z, m⟩).2.map (MvPowerSeries.map j)⟩
    convert c (f (x ⟨z, m⟩)) (fa (xm _)) using 1
    ext a d; exact congr(j (coeff d $(((k a).2 ⟨z, m⟩).1))).trans (map_mul j _ _)
  have c1 : (R' ∙ f v) * sec (X.map j) (s · + b) H ≤ C.toSubmodule := fun x n => by
    obtain ⟨_, ⟨F, t, rfl⟩, rfl⟩ := mem_span_singleton_mul.1 n
    refine (mapSys_le j (S' := C.toSubmodule.comap (.mulLeft R' (f v) ∘ₗ (restrict (s · + b)).toLinearMap))).2 (fun F m => ?_) t
    exact show f v * f F ∈ C from map_mul f v F ▸ fa (Algebra.subset_adjoin (mul_mem_mul (mem_span_singleton_self v) m))
  have cn {d F} (o : 0 < d) (m : F ∈ sec (X.map j) (s · + b) (d • H)) : f v ^ d * F ∈ C := by
    have : (X.map j).Θ (d • H) = (X.map j).Θ H ^ d := by
      rw [Scheme.map_Θ, n d o]; clear m
      induction d, o using Nat.le_induction <;> simp [_root_.pow_succ, mapSys_mul, *]
    rw [sec, this, Submodule.map_pow] at m
    exact pow_le_subalgebra c1 d
      (mul_pow (R' ∙ f v) _ d ▸ mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) d) m)
  refine ⟨f ∘ y, fun i => fr (ym i), fun x m => ⟨insert x (f '' w), Set.toFinite _,
    Set.insert_subset m (Set.image_subset_iff.2 fun _ m => fr (ws ▸ subset_span m)), .inl rfl, ?_⟩⟩
  obtain ⟨G, g, θ, m, u, n⟩ := m
  obtain ⟨d, l, z⟩ := ((((X.map j).regular g).eventually h).and (eventually_gt_atTop 0)).exists
  obtain ⟨t, i, l⟩ := under_zero.1 (under_of_below l (s · + b))
  exact r.insert (((IsUnit.of_mul_eq_one_right _ o).pow d).mul (i.mul u)) (cn z (l _ m)) (by simpa only [mul_assoc] using cn z (l _ n))

end SteinbergForms.Deform.Sections
