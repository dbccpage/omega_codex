import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Models

noncomputable section

namespace SteinbergForms.Abelian
open MvPowerSeries Module Reduction Filter

set_option linter.unusedSectionVars false

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {A : Torus V ι} {B : Torus W κ}
  [A.Algebraic] [B.Algebraic] {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {H : Matrix ι ι ℂ} {P : QPlace}
  {F : V → MvPowerSeries ι Qbar}

namespace Torus

variable (A Λ) in
theorem exists_model : ∃ K, ∀ P : QPlace, K ⊆ P.K → ∀ (Λ₁ : Submodule ℤ V) [Λ₁.IsLattice ℚ], LeAt P.p Λ Λ₁ → LeAt P.p Λ₁ Λ → Nonempty (Model A Λ₁ P) :=
  (exists_fixed A Λ).imp fun _ h P l _ _ a b =>
    let ⟨X, S⟩ := ((h P fun _ s x m => s.fix x (l m)).congr a b).exists_triv; (S.exists_model (X.sys ·) fun _ => rfl).nonempty

theorem Action.exists_model {M : Type} [Field M] [NumberField M] (α : A.Action M) (pure : ∀ i j, ∃ x, toC (α.type i x) ≠ star (toC (α.type j x))) :
    ∃ K, ∀ P : QPlace, K ⊆ P.K → ∀ (Λ : Submodule ℤ V) [Λ.IsLattice ℚ], (∀ x, IsIntegral ℤ x → ∀ a ∈ Λ, Λ.mkQ (α.act x a) ∈ tame Λ P.p) →
      Nonempty (Model A Λ P) := by
  let := Module.compHom V α.act
  let := Module.compHom V (algebraMap (NumberField.RingOfIntegers M) M)
  have : IsScalarTower (NumberField.RingOfIntegers M) M V := .of_algebraMap_smul fun _ _ => rfl
  have := A.finite
  have : Module.Finite M V := .of_restrictScalars_finite ℚ M V
  let c := finBasis M V
  let L {n} (b : Basis (Fin n) M V) := (Submodule.span (NumberField.RingOfIntegers M) (Set.range b)).restrictScalars ℤ
  have lat {n} (b : Basis (Fin n) M V) : (L b).IsLattice ℚ := by
    refine ⟨(Submodule.fg_span (Set.finite_range b)).restrictScalars, Submodule.eq_top_iff'.2 fun a => ?_⟩
    refine Submodule.span_mono (Set.range_subset_iff.2 fun i => ?_) (((NumberField.integralBasis M).smulTower b).mem_span a)
    rw [Basis.smulTower_apply, NumberField.integralBasis_apply]
    exact Submodule.smul_mem (R := NumberField.RingOfIntegers M) _ _ (Submodule.subset_span ⟨i.2, rfl⟩)
  refine (exists_fixed A (L c)).imp fun K h P l Λ _ st => ?_
  obtain ⟨n, b, up, down⟩ := exists_free (M := M) P.prime fun x => st x x.2
  let g := b.equiv c (b.indexEquiv c)
  have hom (g : V →ₗ[M] V) := α.exists_hom α (fun i j e => let ⟨x, n⟩ := pure i j; n congr($e x)) le_rfl (g.restrictScalars ℚ) g.map_smul
  obtain ⟨φ, e⟩ := hom g
  obtain ⟨ψ, k⟩ := hom g.symm
  obtain ⟨X, S⟩ := (((h P fun _ s x m => s.fix x (l m)).transfer (L := L b) φ ψ (by simp [e, k]) fun a => by
    rw [e, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem,
      show Set.range c = g '' Set.range b by rw [← Set.range_comp, ← (b.indexEquiv c).surjective.range_comp]; exact congrArg _ (funext (by simp [g]))]
    exact (Submodule.apply_mem_span_image_iff_mem_span (f := g.toLinearMap.restrictScalars (NumberField.RingOfIntegers M)) g.injective).symm).congr down up).exists_triv
  exact (S.exists_model (X.sys ·) fun _ => rfl).nonempty

variable (A Λ) in
theorem eventually_model : ∃ N, ∀ P : QPlace, N < P.p → Nonempty (Model A Λ P) :=
  QPlace.exists_bound ((eventually_triv A Λ).mono fun _ ⟨X, S⟩ => (S.exists_model (X.sys ·) fun _ => rfl).nonempty)

theorem Ample.exists_Θ_pow (h : A.Ample Λ H) : ∃ c : ℕ, 0 < c ∧ ∀ k ≥ c, ∀ n > 0, A.Θ Λ (n • k • H) = A.Θ Λ (k • H) ^ n := by
  refine ⟨1, one_pos, fun k l n p => ?_⟩
  replace h := h.nsmul l
  generalize k • H = K at h
  induction n, p using Nat.le_induction with
  | base => simp
  | succ n p ih =>
    rw [pow_succ', ← ih]
    obtain _ | _ | n := n
    · omega
    · rw [zero_add, one_nsmul, h.Θ_sq]
    rw [h.Θ_mul (h.nsmul p) (by rw [succ_nsmul, add_sub_cancel_right]; exact (h.nsmul n.succ_pos).1), succ_nsmul']

theorem Ample.exists_denominator (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) : ∃ N : ℕ, 0 < N ∧ ∀ a, IsIntegral ℤ (N * constantCoeff (F a)) := isIntegral_values h m

theorem Θ_le_mul {r : ℕ} {H : Fin r → Matrix ι ι ℂ} (h : ∀ i, A.Ample Λ (H i)) :
    ∃ c : ℕ, ∀ k : Fin r → ℕ, ∀ j, c ≤ k j → A.Θ Λ (∑ i, k i • H i + H j) ≤ A.Θ Λ (∑ i, k i • H i) * A.Θ Λ (H j) := by
  refine ⟨2, fun k j l => ?_⟩
  rw [add_comm, mul_comm, (h j).Θ_mul (ample_sum h (j := j) (by omega))]
  obtain ⟨d, rfl⟩ := le_iff_exists_add'.1 (show Pi.single j 1 ≤ k from update_le_iff.2 ⟨by omega, by simp⟩)
  simpa [add_nsmul, Finset.sum_add_distrib, Pi.single_apply, -nsmul_eq_mul] using (ample_sum h (k := d) (j := j) (by simp at l; omega)).1

theorem Ample.Θ_separates (h : A.Ample Λ H) {a b : V} (n : a - b ∉ Λ) : ∃ F ∈ A.Θ Λ H, constantCoeff (F a) = 0 ∧ constantCoeff (F b) ≠ 0 := by
  obtain ⟨P, ⟨X, -⟩, s, t⟩ := ((eventually_triv A Λ).and ((eventually_tame Λ a).and (eventually_tame Λ b))).exists
  obtain ⟨F, m, zero, one⟩ := X.unram.separates h s t (by rwa [sub_mem_comm_iff])
  exact ⟨F, m.1, zero, by simp [one]⟩

theorem Ample.Θ_exists_jet (h : A.Ample Λ H) (a : V) (c : ι → Qbar) :
    ∃ F ∈ A.Θ Λ H, constantCoeff (F a) = 0 ∧ ∀ j, coeff (.single j 1) (F a) = c j := by
  classical
  obtain ⟨P, ⟨X, S⟩, t⟩ := ((eventually_triv A Λ).and (eventually_tame Λ a)).exists
  obtain ⟨F, m, z, u, e⟩ := S.exists_jacobian h t
  refine ⟨_, Submodule.sum_smul_mem (t := .univ) _ (Matrix.vecMul c (u.1.1 • jacobian X.log)) fun i _ => (m i).1, by simp [z], fun j => ?_⟩
  refine .trans ?_ (congrFun (show Matrix.vecMul (Matrix.vecMul c (u.1.1 • jacobian X.log)) (jacobian (F · a)) = c by
    rw [Matrix.vecMul_vecMul, mul_eq_one_comm.1 e, Matrix.vecMul_one]) j)
  rw [Finset.sum_apply, map_sum]; rfl

end Torus

namespace Model
variable (X : Model A Λ P)

theorem exists_extends (Y : Model B Λ' P) (φ : A.Hom B) (h : ∀ a ∈ Λ, φ.map a ∈ Λ') : ∃ ψ, X.Extends Y φ ψ := by
  let ρ : tame Λ P.p →+ tame Λ' P.p := ((Λ.mapQ Λ' (φ.map.restrictScalars ℤ) h).toAddMonoidHom.comp (tame Λ P.p).subtype).codRestrict _ fun x => by
    obtain ⟨a, t, rfl⟩ := exists_rep x
    exact tame_map _ h t
  obtain ⟨ψ, log, pull⟩ := Y.smooth_toTriv.exists_hom X.toTriv φ h (ρ := ρ) fun _ _ => rfl
  have lin (x : Germ (ι ⊕ ι) ι P.ring) : logOf Y.log (ψ.comp x) = fun k => ∑ i, φ.mat k i • logOf X.log x i := by
    rw [logOf, Germ.map_comp, ← Germ.comp_assoc, show Y.log.comp _ = _ from log, Germ.comp_assoc]; exact funext (Germ.ofMatrix_comp_apply _ _)
  refine ⟨⟨ρ, ψ, Law.isHom_of fun x y => logOf_injective Y.isUnit_jacobian ?_, fun {K} ak => ?_⟩, fun _ _ => rfl, log, fun {K} ak => ?_⟩
  · rw [logOf_sum Y.logOf_add, lin, lin, lin, logOf_sum X.logOf_add]; ext1; simp [Finset.sum_add_distrib]
  · obtain ⟨u, unit, -, G, a, b, e⟩ := pull K ak
    rw [← X.Θ_eq_sys a, ← X.Θ_eq_sys b, ← Y.Θ_eq_sys ak] at e
    exact ⟨_, b, fun s => let ⟨g, m, k⟩ := X.exists_unit a s; ⟨u * g, fun x i => (unit.apply x).mul (k x i),
      fun f i => mul_right_comm u _ g ▸ e.le (Submodule.mul_mem_mul ⟨f, i, rfl⟩ m)⟩⟩
  obtain ⟨u, unit, le, G, a, b, e⟩ := pull K ak
  rw [← X.Θ_eq_sys a, ← X.Θ_eq_sys b] at e
  rw [← Y.Θ_eq_sys ak] at e le
  exact ⟨u, unit, fun c => (le c).trans (X.Θ_eq_sys c).ge, G, a, b, e⟩

open Classical in
theorem exists_change (η : Germ ι ι P.ring) (u : IsUnit (jacobian η)) (f : ∀ i, OverNumberField ((η i).map P.ring.subtype)) :
    ∃ Y : Model A Λ P, Y.log = X.log.comp (η.map P.ring.subtype) ∧ (∀ H, Y.Θ H = pullSys id η (X.Θ H)) ∧
      ∀ H a, Y.triv H a = (η.map P.ring.subtype).pull (X.triv H a) := by
  let ξ := η.map P.ring.subtype
  have rel {H f F} (r : X.Rel H f F) (a t) : (pullJets id η f ⟨Λ.mkQ a, t⟩).map P.ring.subtype = ξ.pull (X.triv H a) * (X.log.comp ξ).pull (F a) := by
    rw [pullJets_apply, Germ.map_pull, id, r a t, map_mul, Germ.comp_pull]
  let Z : Triv P A Λ := ⟨X.log.comp ξ, by simpa [ξ] using X.isUnit_jacobian.mul (u.map P.ring.subtype.mapMatrix), fun i => over_pull f (X.log_field i),
    fun H a => ξ.pull (X.triv H a), fun a b => by ext1; simp [X.triv_add a b], fun H a => over_pull f (X.triv_field H a), by simpa using X.triv_unit,
    X.toTriv.unram, fun am F m => let ⟨_, _, r⟩ := X.rel_of_rat am m; ⟨_, rel r⟩⟩
  have eq {H} (am : A.Ample Λ H) : pullSys id η (X.Θ H) = Z.sys H := le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun g m => ((X.Θ_eq_sys am).le m).imp fun _ => .imp_right rel)
    fun g ⟨F, m, r⟩ => (X.rel_of_rat am m).imp fun _ => .imp_right fun s => (r.unique (rel s)).symm
  have S : Z.Smooth := by
    refine ⟨fun am a i => ?_, fun am => (X.smooth_toTriv.zero am).imp fun c h k p a g m dp b => ?_⟩
    · choose g m zero lin using X.exists_coords am a
      have e : jacobian η.inv * jacobian ((⟨(g · a), zero⟩ : Germ ι ι P.ring).comp η) = 1 := by
        rw [Germ.jacobian_comp, show jacobian (⟨(g · a), zero⟩ : Germ ι ι P.ring) = 1 from funext₂ lin, one_mul, ← Germ.jacobian_comp, Germ.inv_comp u, Germ.jacobian_id]
      exact ⟨_, (eq am).le ⟨_, Submodule.sum_smul_mem (t := .univ) _ (jacobian η.inv i) fun j _ => m j, rfl⟩, by simp [zero],
        fun j => .trans (by simp [Matrix.mul_apply, Germ.jacobian_apply, -Germ.jacobian_comp]) (congrFun₂ e i j)⟩
    obtain ⟨g, m, rfl⟩ := (eq (am.nsmul p)).ge m
    replace dp := (η.inv.map P.res).pull_deep dp
    rw [← Germ.map_pull, AlgHom.toLinearMap_apply, pullJets_apply, ← Germ.comp_pull, Germ.comp_inv u, Germ.id_pull] at dp
    simpa [isUnit_iff_constantCoeff] using h k p a g ((X.Θ_eq_sys (am.nsmul p)).le ‹_›) dp b
  obtain ⟨Y, a, b, c⟩ := S.exists_model _ eq
  exact ⟨Y, a, congrFun b, congrFun₂ c⟩

theorem exists_rel (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (i : ∀ a, Λ.mkQ a ∈ tame Λ P.p → constantCoeff (F a) ∈ P.ring) : ∃ f ∈ X.Θ H, X.Rel H f F :=
  X.rel_of_rat h ⟨m, i⟩

theorem v_coeff_le (h : A.Ample Λ H) (m : F ∈ A.Θ Λ H) {c} (i : ∀ a, Λ.mkQ a ∈ tame Λ P.p → P.v (constantCoeff (F a)) ≤ c) {a}
    (t : Λ.mkQ a ∈ tame Λ P.p) (d) : P.v (coeff d (X.triv H a * X.log.pull (F a))) ≤ c := by
  obtain ⟨E⟩ := X.toTriv.unram.frame h
  rw [E.eq_sum m, Finset.sum_apply, map_sum, Finset.mul_sum, map_sum]
  refine P.v.map_sum_le fun j _ => ?_
  obtain ⟨f, -, r⟩ := X.rel_of_rat h (E.mem j)
  rw [Pi.smul_apply, map_smul, mul_smul_comm, map_smul, ← r a t, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_right' (P.v_le _)).trans (i _ (E.tame j))

theorem exists_bases (h : A.Ample Λ H) : ∃ (r : ℕ) (f : Basis (Fin r) P.ring (X.Θ H)) (b : Basis (Fin r) Qbar (A.Θ Λ H)), ∀ i, X.Rel H (f i) (b i) :=
  let ⟨r, f, b, rel, _⟩ := X.exists_dual_bases h; ⟨r, f, b, rel⟩

theorem eventually_basis (h : A.Ample Λ H) {ρ : Type} (b : Basis ρ Qbar (A.Θ Λ H)) :
    ∃ N, ∀ P : QPlace, N < P.p → ∀ X : Model A Λ P, ∃ f : Basis ρ P.ring (X.Θ H), ∀ i, X.Rel H (f i) (b i) := QPlace.exists_bound <| by
  have := Torus.finite_Θ h.1 h.even
  have := FiniteDimensional.fintypeBasisIndex b
  filter_upwards [eventually_all.2 fun i => eventually_rat h (b i).2, eventually_all.2 fun i => eventually_dual h (b.coord i)] with P mem int X
  rw [X.Θ_eq_sys h]
  exact X.toTriv.basis_of h b (mem · X.toTriv.unram) fun F m i => int i F m

open Classical in
variable (A Λ) in
theorem eventually_jacobian : ∃ N, ∀ P : QPlace, N < P.p → ∀ X : Model A Λ P, ∃ J : Matrix ι ι P.ring, IsUnit J ∧ J.map P.ring.subtype = jacobian X.log := by
  obtain ⟨H, am⟩ := A.exists_ample Λ
  choose F m zero lin using am.exists_linear
  have two := am.nsmul two_pos
  let φ (i : ι) : Dual Qbar (A.Θ Λ H) := coeff (.single i 1) ∘ₗ .proj (0 : V) ∘ₗ (A.Θ Λ H).subtype
  refine QPlace.exists_bound ?_
  filter_upwards [eventually_all.2 fun i => eventually_rat two (m i), eventually_all.2 fun i => eventually_dual am (φ i)] with P mem int X
  have t : Λ.mkQ 0 ∈ tame Λ P.p := by simp
  obtain ⟨J, e⟩ : ∃ J : Matrix ι ι P.ring, J.map P.ring.subtype = jacobian X.log := by
    choose f r using fun i => X.toTriv.exists_rel two _ (mem i X.toTriv.unram)
    obtain ⟨u, e⟩ := X.toTriv.jacobian_rel (H := 2 • H) (F := F) (f := f) t r zero
    rw [show jacobian (F · 0) = 1 from funext₂ lin, one_mul] at e
    exact ⟨u⁻¹.1 • jacobian (f · ⟨_, t⟩), by rw [Matrix.map_smul' _ _ _ (map_mul _), e, smul_smul]; exact (congrArg (·.1 • jacobian X.log) u.inv_mul).trans (one_smul ..)⟩
  obtain ⟨G, i, -, u, k⟩ := X.smooth_toTriv.exists_jacobian am t
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι P.ring, M.map P.ring.subtype = jacobian (G · 0) := ⟨.of fun a b => ⟨jacobian (G · 0) a b, int b ⟨_, (i a).1⟩ (i a)⟩, rfl⟩
  refine ⟨J, .of_mul_eq_one_right (u.1 • M) (Matrix.map_injective (f := P.ring.subtype) Subtype.val_injective ?_), e⟩
  simp only [Matrix.map_mul, e, Matrix.map_smul' _ _ _ (map_mul P.ring.subtype), Matrix.map_one _ (map_zero P.ring.subtype) (map_one _), hM, ← k, Matrix.smul_mul, Matrix.mul_smul]; rfl

theorem mul_self (h : A.Ample Λ H) (odd : P.p ≠ 2) : X.Θ H * X.Θ H = X.Θ (2 • H) := by
  rw [two_nsmul, X.Θ_eq_sys h, X.Θ_eq_sys (h.add h)]
  exact (Triv.mul_le h h).antisymm (Triv.le_mul h h (X.toTriv.unram.le_mul_self h odd))

theorem overNumberField (h : A.Ample Λ H) {f} (m : f ∈ X.Θ H) (a) : OverNumberField ((f a).map P.ring.subtype) := by
  obtain ⟨a, t, rfl⟩ := exists_rep a
  obtain ⟨F, i, r⟩ := X.exists_generic h f m
  exact r a t ▸ (numberSeries ι).mul_mem (X.triv_field H a) (over_pull X.log_field (Torus.overNumberField h i a))

theorem overNumberField_add (i) : OverNumberField ((X.law.add i).map P.ring.subtype) := by
  have var (p : ι → ι ⊕ ι) (j) : Germ.proj p j ∈ numberSeries _ := over_iff.2 (.of_forall fun _ => ⟨.X (p j), by simp⟩)
  exact over_of_comp (y := X.law.add.map P.ring.subtype) X.log_field X.isUnit_jacobian
    (fun j => Set.mem_of_eq_of_mem (X.log_add j) (add_mem (over_pull (var _) (X.log_field j)) (over_pull (var _) (X.log_field j)))) i

variable {X} in
theorem Extends.overNumberField {Y : Model B Λ' P} {φ ψ} (e : X.Extends Y φ ψ) (i) : OverNumberField ((ψ.germ i).map P.ring.subtype) :=
  over_of_comp (y := ψ.germ.map P.ring.subtype) Y.log_field Y.isUnit_jacobian
    (fun j => by rw [e.log, Germ.ofMatrix_comp_apply]; exact sum_mem fun k _ => (numberSeries ι).smul_mem (X.log_field k) _) i

end Model
end SteinbergForms.Abelian
