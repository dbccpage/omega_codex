import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.EndomorphismsIsogenies
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Defs

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module Function Filter NumberField
open scoped ComplexOrder Pointwise
set_option linter.unusedSectionVars false

variable {V W U ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ]
  {K : Type} [Field K] [Infinite K] {p : ℕ} [Fact p.Prime] [CharP K p] {A : Torus V ι} {B : Torus W ι} {C : Torus U ι} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W}
  {Λ'' : Submodule ℤ U} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] [Λ''.IsLattice ℚ] {H : Matrix ι ι ℂ} {P : QPlace} {σ : Qbar →+* Qbar} {s : ℕ}

def fixing : Filter (Qbar →+* Qbar) := ⨅ x, 𝓟 {σ | σ x = x}

theorem eventually_fix (s : Finset Qbar) : ∀ᶠ σ in fixing, ∀ x ∈ s, σ x = x := s.eventually_all.2 fun x _ => mem_iInf_of_mem x (mem_principal_self _)

theorem OverNumberField.eventually_fixed {F : MvPowerSeries κ Qbar} (h : OverNumberField F) : ∀ᶠ σ in fixing, F.map σ = F :=
  let ⟨s, m⟩ := h; (eventually_fix s).mono fun _ e => MvPowerSeries.ext fun d => RingHom.eqOn_field_closure (g := .id _) e (m d)

theorem QPlace.exists_fixing (P : QPlace) {Q : (Qbar →+* Qbar) → Prop} (h : ∀ᶠ σ in fixing, Q σ) (s : ℕ) : ∃ k > 0, ∃ σ, P.Frobenius (s * k) σ ∧ Q σ := by
  obtain ⟨t, f, l⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  obtain ⟨k, z, σ, a, b⟩ := P.exists_frobenius_fix f.toFinset
  refine ⟨k, z, σ ^ s, ?_, l (Set.mem_iInter₂.2 fun x m => iterate_fixed (b x (by simpa)) s)⟩
  induction s with
  | zero => simp [QPlace.Frobenius]
  | succ s ih => rw [Nat.succ_mul, pow_succ]; exact ih.comp a

theorem QPlace.eventually_fixed (P : QPlace) {ψ : Germ ι κ P.ring} (h : ∀ i, OverNumberField ((ψ i).map P.ring.subtype)) :
    ∀ᶠ σ in fixing, ∀ s, P.Frobenius s σ → (ψ.map P.res).map (iterateFrobenius _ P.p s) = ψ.map P.res :=
  (eventually_all.2 fun i => (h i).eventually_fixed).mono fun σ e s f => by
    ext i d
    have := f _ (P.v_le (coeff d (ψ i)))
    rw [show σ (coeff d (ψ i)).1 = (coeff d (ψ i)).1 from congr(coeff d $(e i))] at this
    exact ((P.res_eq_res (y := coeff d (ψ i) ^ P.p ^ s)).2 this).symm

theorem Germ.pow_comp_eq (ψ : Germ ι κ K) (s : ℕ) : (pow (p ^ s)).comp ψ = (ψ.map (iterateFrobenius K p s)).comp (pow (p ^ s)) := by
  ext1; simp [pow_pull, ← map_expand, map_iterateFrobenius_expand p (NeZero.ne p)]

namespace Scheme.Hom
variable {X : Scheme A Λ p K} {Y : Scheme B Λ' p K} {Z : Scheme C Λ'' p K} [A.HasCM] [B.HasCM] [C.HasCM] {φ : X.Hom Y}

open Classical in
structure Frob (φ : X.Hom Y) (s : ℕ) : Prop where
  germ : ∃ η : Germ ι ι K, IsUnit (jacobian η) ∧ φ.germ = η.comp (.pow (p ^ s))
  divide {U : Type} [AddCommGroup U] [Module ℚ U] {C : Torus U ι} [C.HasCM] {L : Submodule ℤ U} [L.IsLattice ℚ] {Z : Scheme C L p K} (χ : X.Hom Z)
    (ψ : Germ ι ι K) : χ.germ = ψ.comp (.pow (p ^ s)) → ∃ (k : ℕ) (ω : Y.Hom Z), k.Coprime p ∧ ω.comp φ = k • χ

theorem Frob.of_inverse {ψ : Y.Hom X} {k : ℕ} (c : k.Coprime p) (e : ψ.comp φ = k • .id X) : φ.Frob 0 := by
  classical
  refine ⟨⟨φ.germ, isUnit_of_mul_isUnit_right (x := jacobian ψ.germ) ?_, by convert (Germ.comp_id _).symm; ext1; simp⟩,
    fun χ _ _ => ⟨k, χ.comp ψ, c, ext_addr fun a => by simpa using congr(χ.addr (($e).addr a))⟩⟩
  rw [← Germ.jacobian_comp, ← comp_germ, e, nsmul_germ, id_germ, Germ.comp_id]; exact X.law.isUnit_mul_nat c

theorem Frob.comp {ψ : Y.Hom Z} {t : ℕ} (b : ψ.Frob t) (a : φ.Frob s) : (ψ.comp φ).Frob (s + t) := by
  classical
  obtain ⟨η, u, e⟩ := a.germ
  obtain ⟨θ, v, f⟩ := b.germ
  have add : (.pow (p ^ (s + t)) : Germ ι ι K) = (Germ.pow (p ^ t)).comp (.pow (p ^ s)) := by ext1; simp [pow_add, pow_mul]
  refine ⟨⟨θ.comp (η.map (iterateFrobenius K p t)), ?_, ?_⟩, fun {_ _ _ _ _ _ _ T} χ g h => ?_⟩
  · rw [Germ.jacobian_comp, Germ.jacobian_map]; exact v.mul (u.map (iterateFrobenius K p t).mapMatrix)
  · rw [comp_germ, e, f, Germ.comp_assoc, ← Germ.comp_assoc _ η, Germ.pow_comp_eq, add]; simp only [Germ.comp_assoc]
  obtain ⟨k, ω, c, x⟩ := a.divide χ (g.comp (.pow (p ^ t))) (by rw [h, add, Germ.comp_assoc])
  have : ω.germ.comp η = ((T.law.mul k).comp g).comp (.pow (p ^ t)) := by
    have := congrArg Hom.germ x
    simp only [comp_germ, nsmul_germ, e, h, add, ← Germ.comp_assoc] at this
    exact Germ.ext fun i => Germ.pow_injective (p ^ s) congr($this i)
  obtain ⟨l, ω', d, y⟩ := b.divide ω (((T.law.mul k).comp g).comp (η.inv.map (iterateFrobenius K p t)))
    (by rw [Germ.comp_assoc, ← Germ.pow_comp_eq, ← Germ.comp_assoc, ← this, Germ.comp_assoc, Germ.comp_inv u, Germ.comp_id])
  refine ⟨l * k, ω', d.mul_left c, ext_addr fun a => congr(($y).addr (φ.addr a)).trans ?_⟩
  simpa [mul_nsmul'] using congr(l • ($x).addr a)

theorem Frob.pow {φ : X.Hom X} (h : φ.Frob s) (k : ℕ) : (φ ^ k).Frob (s * k) := by
  induction k with
  | zero => rw [pow_zero]; exact .of_inverse (ψ := 1) (k := 1) (by simp) (ext_addr (by simp))
  | succ k ih => rw [pow_succ']; exact h.comp ih

end Scheme.Hom

open Scheme Scheme.Hom
variable [A.Algebraic] [B.Algebraic] {X : Model A Λ P}

theorem Scheme.Hom.Is.eventually_comm {B : Torus W κ} [B.Algebraic] {Y : Model B Λ' P} {u : A.Hom B} {φ : X.fibre.Hom Y.fibre} (h : φ.Is u.map) :
    ∀ᶠ σ in fixing, ∀ s, P.Frobenius s σ → ∀ (f : X.fibre.Hom X.fibre) (g : Y.fibre.Hom Y.fibre), f.germ = .pow (P.p ^ s) → g.germ = .pow (P.p ^ s) →
      g.comp φ = φ.comp f := by
  obtain ⟨k, z, l⟩ := Tame.exists_nsmul_map Λ Λ' u.map
  obtain ⟨ψ, e⟩ := X.exists_extends Y ((Torus.Hom.scalar B k).comp u) (by simpa [Nat.cast_smul_eq_nsmul])
  filter_upwards [P.eventually_fixed e.overNumberField] with σ fix s t f g a b
  have : g.comp (ψ.map P.res) = (ψ.map P.res).comp f := ext_germ (by simp only [comp_germ, a, b, Germ.pow_comp_eq, map_germ, fix s t])
  rw [e.is.unique (φ' := k • φ) (by simp [Is, h.eq, Nat.cast_smul_eq_nsmul])] at this
  exact nsmul_right_injective z.ne' (ext_addr fun a => by simpa using congr(($this).addr a))

namespace Model

theorem Extends.germ_eq_id {L : Submodule ℤ V} {Y : Model A L P} {ψ} (e : X.Extends Y (.id A) ψ) (l : Y.log = X.log) : ψ.germ = .id := by
  classical exact Germ.map_injective P.ring.subtype_injective (Germ.comp_cancel Y.isUnit_jacobian (by rw [e.log]; simp [l]))

theorem IsConj.exists_frob {c : A.Conjugate Λ σ B Λ'} {f : P.Frobenius s σ} {n Y} (h : X.IsConj c f n Y) :
    ∃ φ : X.fibre.Hom Y.fibre, φ.addr = c.tame P.p ∧ φ.germ = .pow (P.p ^ s) ∧ φ.Frob s ∧
      ∀ H, A.Rational H → ∀ d : X.fibre.State, (d.push φ).cls (c.cls H) = P.p ^ s * d.cls H := by
  classical
  obtain ⟨φ, a, g, full, l⟩ := h.exists_hom
  refine ⟨φ, a, g, ⟨⟨.id, by simp, by simpa⟩, fun χ ψ e => ?_⟩, fun H r d => ?_⟩
  · obtain ⟨ω, e, -⟩ := full.divide χ (ψ := ψ) (by rw [a, (AddMonoidHom.ker_eq_bot_iff _).2 (c.tame P.p).injective]; exact bot_le) (by rw [g, e])
    exact ⟨1, ω, by simp, by simpa⟩
  · refine r.eq_of_ample Λ (f := (d.push φ).cls ∘ₗ c.cls.restrictScalars ℚ) (g := (P.p ^ s : ℝ) • d.cls) fun H a => ?_
    exact (d.sys_eq φ (c.ample a)).symm.trans ((d.pulls (l H a) (c.ample a)).trans (by rw [map_nsmul]; simp))

variable (X)

theorem eventually_frobenius : ∀ᶠ σ in fixing, ∀ s, P.Frobenius s σ → ∃ (c : A.Conjugate Λ σ A Λ) (φ : X.fibre.Hom X.fibre),
    (∀ H, A.Rational H → c.cls H = H) ∧ φ.addr = c.tame P.p ∧ φ.germ = .pow (P.p ^ s) ∧ φ.Frob s ∧
      ∀ H, A.Rational H → ∀ d : X.fibre.State, (d.push φ).cls H = P.p ^ s * d.cls H := by
  classical
  obtain ⟨K, k⟩ := A.exists_conjugate_self Λ
  filter_upwards [eventually_fix K, eventually_fix P.K, eventually_all.2 fun i => (X.log_field i).eventually_fixed] with σ a b l s f
  obtain ⟨c, e⟩ := k σ a
  obtain ⟨Y, y⟩ := X.exists_conj c f fun x m => by rwa [b x m]
  obtain ⟨φ, a, g, fr, st⟩ := y.exists_frob
  obtain ⟨ψ, x⟩ := Y.exists_extends X (.id A) fun _ => id
  obtain ⟨χ, i⟩ := X.exists_is Y (.id A) fun _ => id
  refine ⟨c, (ψ.map P.res).comp φ, e, .trans (AddMonoidHom.ext fun _ => (toTame_surjective.forall (p := fun a => ψ.addr a = a)).2 x.is _) a,
    by simp [g, x.germ_eq_id (y.log.trans (Germ.ext l)).symm], (Frob.of_inverse (ψ := χ) (k := 1) (by simp) ?_).comp fr, fun H r d => ?_⟩
  · rw [one_smul]; exact ext_tame (i.comp x.is)
  · rw [← st H r, e H r]
    exact r.eq_of_ample Λ fun H a => by rw [← d.sys_eq _ a, d.comp_sys, x.is.state a]; simp [Torus.Hom.cls]

theorem exists_semilinear (c : A.Conjugate Λ σ A Λ) (f : P.Frobenius s σ) (n : ∀ x ∈ P.K, σ x ∈ P.K) (l : X.log.map σ = X.log) (a : A.Ample Λ H)
    (e : c.cls H = H) : ∃ u, IsUnit u ∧ ∀ g ∈ X.fibre.Θ H, ∃ h ∈ X.fibre.Θ H, h 0 = u * (g 0).map (iterateFrobenius _ P.p s) := by
  classical
  obtain ⟨Y, y⟩ := X.exists_conj c f n
  obtain ⟨ψ, x⟩ := X.exists_extends Y (.id A) fun _ => id
  obtain ⟨u, i, k, -⟩ : ψ.Pulls H H := by simpa [Torus.Hom.cls] using x.pulls a
  refine ⟨_, (i.apply 0).map (MvPowerSeries.map P.res), fun g m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨g, m, rfl⟩ := m
    have m := (y.Θ_eq H).ge (Submodule.mem_map_of_mem (mem_mapSys _ m))
    rw [e] at m
    refine ⟨_, mem_mapSys _ (k a (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.mem_map_of_mem m))), ?_⟩
    simp only [x.germ_eq_id (y.log.trans l), AlgHom.toLinearMap_apply, smul_eq_mul, mapJets_apply, Pi.mul_apply, pullJets_apply, map_zero, Germ.id_pull, map_mul]
    congr 1; ext; exact f.res_restrict n _
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ x y => obtain ⟨_, a, x⟩ := x; obtain ⟨_, b, y⟩ := y; exact ⟨_, add_mem a b, by simp [x, y, mul_add]⟩
  | smul t _ _ x =>
    obtain ⟨_, a, x⟩ := x
    exact ⟨_, Submodule.smul_mem _ (iterateFrobenius _ P.p s t) a, by simp [x, smul_eq_C_mul, mul_left_comm]⟩

variable {M : Type} [Field M] [NumberField M] [IsCMField M] (α : A.Action M)

structure Weil (π : M) (s : ℕ) : Prop where
  pos : 0 < s
  integral : IsIntegral ℤ π
  mul_conj : π * IsCMField.complexConj M π = P.p ^ s
  exists_hom : ∃ φ : X.fibre.Hom X.fibre, φ.Is (α.act π) ∧ φ.germ = .pow (P.p ^ s) ∧ φ.Frob s

theorem exists_weil [Nonempty ι] (pure : α.Pure) : ∃ π s, X.Weil α π s := by
  classical
  obtain ⟨r, e, -, st, cen⟩ := X.exists_central α pure
  choose ε hε using fun i => X.exists_is X (e i) (st i)
  obtain ⟨s, z, σ, f, a, b⟩ := P.exists_fixing (X.eventually_frobenius.and (eventually_all.2 fun i => (hε i).eventually_comm)) 1
  rw [one_mul] at f
  obtain ⟨-, φ, -, -, g, fr, d⟩ := a s f
  obtain ⟨π, int, is⟩ := cen φ fun i ψ h => (hε i).unique h ▸ b i s f φ φ g g
  refine ⟨π, s, z, int, by_contra fun ne => ?_, φ, is, g, fr⟩
  obtain ⟨H, diag, pos, rat⟩ := Torus.HasCM.exists_class (A := A)
  obtain ⟨h, rfl⟩ : ∃ h, Matrix.diagonal h = H := ⟨_, diag.diagonal_diag⟩
  let w : M →+ Matrix ι ι ℂ := .mk' (fun x => .diagonal fun i => toC (α.type i x) * h i) (by simp [add_mul])
  have cls (y x) : (α.toHom y).cls (w x) = w (y * IsCMField.complexConj M y * x) := by
    have this (i) : toC (α.type i (IsCMField.complexConj M y)) = _ := IsCMField.complexEmbedding_complexConj M (toC.comp (α.type i)) y
    simp only [Torus.Hom.cls, Torus.Action.toHom_mat, Matrix.diagonal_map (map_zero toC), Matrix.diagonal_conjTranspose, w, AddMonoidHom.mk'_apply,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [this]; ring
  have one : Matrix.diagonal h = w 1 := by simp [w]
  have rat (y) : A.Rational ((α.toHom y).cls (.diagonal h)) :=
    ⟨Matrix.isHermitian_conjTranspose_mul_mul _ rat.1, fun _ _ => by rw [Torus.Hom.form_cls]; exact rat.2 ..⟩
  obtain ⟨t, l⟩ := X.fibre.exists_state_pos (rat (π * IsCMField.complexConj M π - P.p ^ s)) (pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit <| by
    simp only [Torus.Action.toHom_mat, Matrix.diagonal_map (map_zero toC), Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => ((sub_ne_zero.2 ne).isUnit.map _).map _))
  have k (y) := (Is.cls (u := α.toHom π) is (rat y) t).symm.trans (d _ (rat y) t)
  simp only [one, cls] at k l
  have x := k 1
  have y := k π
  rw [map_sub, map_mul (IsCMField.complexConj M), IsCMField.complexConj_apply_apply, mul_comm _ π, map_pow, map_natCast] at l
  generalize π * IsCMField.complexConj M π = ν at x y l
  rw [show (ν - P.p ^ s) * (ν - P.p ^ s) * 1 = ν * ν - (2 * P.p ^ s) • ν + (P.p ^ s * P.p ^ s) • 1 by simp; ring] at l
  simp only [map_one, mul_one, map_add, map_sub, map_nsmul] at x y l
  simp [x, y] at l; linarith

variable {X α} {π : M}

theorem Weil.pow (h : X.Weil α π s) {k : ℕ} (z : 0 < k) : X.Weil α (π ^ k) (s * k) :=
  let ⟨φ, a, b, c⟩ := h.exists_hom
  ⟨mul_pos h.pos z, h.integral.pow k, by rw [map_pow, ← mul_pow, h.mul_conj, pow_mul], φ ^ k, map_pow α.act π k ▸ a.pow k, pow_germ b k, c.pow k⟩

theorem Weil.ne_zero (h : X.Weil α π s) : π ≠ 0 := left_ne_zero_of_mul (h.mul_conj.trans_ne (pow_ne_zero _ (Nat.cast_ne_zero.2 P.prime.ne_zero)))

theorem Weil.transfer (h : X.Weil α π s) {L : Submodule ℤ V} [L.IsLattice ℚ] (Y : Model A L P) : ∃ k, Y.Weil α (π ^ k) (s * k) := by
  obtain ⟨j, ψ, z, e⟩ := X.exists_nsmul_is Y (.id A)
  have e' : ψ.Is (Torus.Hom.scalar A j).map := by simpa [Is, Nat.cast_smul_eq_nsmul] using e
  obtain ⟨k, w, σ, f, a, b⟩ := P.exists_fixing (Y.eventually_frobenius.and e'.eventually_comm) s
  obtain ⟨-, φ, -, -, g, fr, -⟩ := a _ f
  obtain ⟨pos, int, mul, χ, is, g', -⟩ := h.pow w
  refine ⟨k, pos, int, mul, φ, fun a => ?_, g, fr⟩
  obtain ⟨a, rfl⟩ : ∃ b, j • b = a := ⟨_, Tame.nsmul_div z a⟩
  simpa [e.eq, is.eq] using congr(($(b _ f χ φ g' g)).addr (toTame Λ P.p a))

theorem Weil.isFrobenius {β : A.Power κ M} (h : X.Weil β.toAction π s) (st : ∀ a ∈ Λ, Λ.mkQ (β.act π a) ∈ tame Λ P.p) : β.IsFrobenius X π s := by
  obtain ⟨φ, is, g, -⟩ := h.exists_hom
  obtain ⟨ψ, e⟩ := X.exists_extends X (β.toHom π) fun a m => by
    have := is a
    rw [toTame_of_mem m, map_zero, toTame_eq (st a m)] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val this.symm)
  exact ⟨h.pos, h.integral, h.mul_conj, ψ.germ, e.log, (congrArg germ (e.is.unique is)).trans g⟩

end Model
end SteinbergForms.Abelian
