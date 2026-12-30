import Gln.Results.AllFields.Lifts.Instances
import Gln.Results.AllFields.BlockLifts.IndependenceOfSplitting
import Gln.Results.Clauses.AutomorphicForms.Functoriality.ParameterModel
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicSemisimplicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.FinitePlaceParameters
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open SatakeAux FunctorialOperations.Local

section
variable {n : ℕ} {N N' : Matrix (Fin n) (Fin n) ℂ} {X : GL (Fin n) ℂ}

theorem exp_comm (h : N * X.val = X.val * N') (t : ℂ) : NormedSpace.exp (t • N) * X.val = X.val * NormedSpace.exp (t • N') := by
  rw [← Units.eq_mul_inv_iff_mul_eq] at h ⊢
  rw [← Matrix.exp_units_conj, h, mul_smul_comm, smul_mul_assoc]

theorem of_exp (h : ∀ t : ℂ, NormedSpace.exp (t • N) * X.val = X.val * NormedSpace.exp (t • N')) : N * X.val = X.val * N' :=
  (Units.eq_mul_inv_iff_mul_eq _).1 (eq_of_exp fun t => (Units.mul_left_inj X).1 ((h t).trans (exp_comm (Units.inv_mul_cancel_right _ _) t).symm))

def dg : ℂˣ →* GL (Fin 2) ℂ := MonoidHom.toHomUnits
  ⟨⟨fun z => !![z.val, 0; 0, z.val⁻¹], by simp [Matrix.one_fin_two]⟩, fun a b => by simp [mul_comm]⟩
def un (t : ℂ) : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp)

theorem det_diagonalTorus_eq_one (z) : (dg z).val.det = 1 := show det !![z.val, 0; 0, z.val⁻¹] = 1 by simp
theorem det_unipotent_eq_one₃ (t) : (un t).val.det = 1 := show det !![1, t; 0, 1] = 1 by simp
theorem diagonalTorus_mul_unipotent (z : ℂˣ) (t) : dg z * un t = un (t * (z * z)) * dg z :=
  Units.ext (show !![z.val, 0; 0, z.val⁻¹] * !![1, t; 0, 1] = !![1, t * (z * z); 0, 1] * !![z.val, 0; 0, z.val⁻¹] by simp [mul_assoc, mul_comm t])

theorem alg_conj (Y : GL (Fin n) ℂ) : IsAlgebraic (MulAut.conj Y).toMonoidHom := fun i j => SatoTateMaximalCompact.ZariskiClosure.move Y Y⁻¹ _ (SatoTateMaximalCompact.ZariskiClosure.entry_mem i j)

theorem dense {a b : GL (Fin 2) ℂ →* GL (Fin n) ℂ} (ha : IsAlgebraic a) (hb : IsAlgebraic b) (h : ∀ c, a (su2ToGL2 c) = b (su2ToGL2 c)) {c} (hc : c.val.det = 1) : a c = b c :=
  Units.ext (Matrix.ext fun i j => sub_eq_zero.1 <| st_alg.dense _ (sub_mem (ha i j) (hb i j)) (fun g hg => sub_eq_zero.2 (by
    have e := h ⟨g.val, hg⟩
    rw [show su2ToGL2 ⟨g.val, hg⟩ = g from Units.ext rfl] at e
    exact congrArg (fun u : GL (Fin n) ℂ => u.val i j) e)) c hc)

variable {G G' : Type} [Group G] [Group G'] {τ : G →* GL (Fin n) ℂ}

theorem semisimple_conj (Y : GL (Fin n) ℂ) (h : IsSemisimple τ) : IsSemisimple ((MulAut.conj Y).toMonoidHom.comp τ) :=
  (semisimple_iff _).2 (st_alg.semisimple _ n n _ τ (alg_conj Y) ((semisimple_iff _).1 h))

theorem semisimple_comp {κ : G' →* G} (s : Function.Surjective κ) (h : IsSemisimple τ) : IsSemisimple (τ.comp κ) :=
  fun W st => (h W (s.forall.2 st)).imp fun _ e => ⟨fun g => e.1 (κ g), e.2⟩

def IsJacobsonMorozovForm (h : G → ℂ) (ρ : G → Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin n) (Fin n) ℂ) (μ : G × SU2 → GL (Fin n) ℂ) : Prop :=
  (∃ b : GL (Fin 2) ℂ →* GL (Fin n) ℂ, IsAlgebraic b ∧ ∀ c, b (su2ToGL2 c) = μ (1, c)) ∧
  ∃ X : GL (Fin n) ℂ, ∀ a : GL (Fin 2) ℂ →* GL (Fin n) ℂ, IsAlgebraic a → (∀ c, a (su2ToGL2 c) = μ (1, c)) →
    (∀ w (z : ℂˣ), z = h w → ρ w * X.val = X.val * (a (dg z) * μ (w, 1)).val) ∧ ∀ t : ℂ, NormedSpace.exp (t • N) * X.val = X.val * (a (un t)).val

theorem jm {x : Pt} (V : ComplexWeilDeligne x n) (fss : V.IsFrobeniusSemisimple) (μ : x.W × SU2 →* GL (Fin n) ℂ) (ss' : IsSemisimple μ) (hμ : ∀ g, (μ g).val.trace = character x V.par g.1 g.2.val) :
    IsJacobsonMorozovForm (fun w : x.W => nrm x.k x.P (1 / 2) w.val) V.ρ V.N μ := by
  have par := monodromy_and_kummer_and_steinberg.2.2.2.2.1
  obtain ⟨U, b, fssU, parU, alg, ss, tr, frob, uni⟩ := st_model x V.par n (par.dim x n V)
  obtain ⟨Y, hY⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ n _ μ ss ss' fun g => (tr g.1 (su2ToGL2 g.2)).trans (hμ g).symm
  replace hY (w c) : μ (w, c) = Y * b (w, su2ToGL2 c) * Y⁻¹ := hY (w, c)
  have alg' := st_alg.comp _ _ _ _ _ alg (alg_conj Y)
  obtain ⟨X, hN, hρ⟩ := (par.inj x n U V).2 fssU fss parU
  refine ⟨⟨_, alg', fun c => (hY 1 c).symm⟩, X * Y⁻¹, fun a ha e => ?_⟩
  have one {c : GL (Fin 2) ℂ} (hc : c.val.det = 1) : a c = Y * b (1, c) * Y⁻¹ := dense ha alg' (fun c => (e c).trans (hY 1 c)) hc
  have fin (P : Matrix (Fin n) (Fin n) ℂ) (Q : GL (Fin n) ℂ) (h : P * X.val = X.val * Q.val) : P * (X * Y⁻¹).val = (X * Y⁻¹).val * (Y * Q * Y⁻¹).val := by
    rw [← Units.val_mul, show X * Y⁻¹ * (Y * Q * Y⁻¹) = X * Q * Y⁻¹ by group, Units.val_mul, Units.val_mul, Units.val_mul, ← mul_assoc, h]
  refine ⟨fun w z hz => ?_, fun t => ?_⟩
  · have two : a (dg z) * μ (w, 1) = Y * b (w, dg z) * Y⁻¹ := by
      rw [one (det_diagonalTorus_eq_one z), hY, map_one, show (w, dg z) = (1, dg z) * (w, 1) by simp, map_mul]
      group
    rw [two]
    refine fin _ _ ?_
    rw [frob w (dg z) (show !![z.val, 0; 0, z.val⁻¹] = _ by rw [hz, nrm, nrm, mul_neg, cpow_neg]; rfl), hρ]
  · rw [one (det_unipotent_eq_one₃ t)]
    refine fin _ _ ?_
    rw [uni t (un t) rfl]
    exact exp_comm hN.symm t
end

theorem cocycle {G Γ X A : Type} [Group G] [Group Γ] [Group A] [MulAction Γ X] (π : G →* Γ) (c c' : G → X → A) (Q : X → A → Prop)
    (m : ∀ g h x, c (g * h) x = c g x * c h ((π g)⁻¹ • x)) (m' : ∀ g h x, c' (g * h) x = c' g x * c' h ((π g)⁻¹ • x))
    (H : ∀ x, ∃ a, Q x a ∧ ∀ g, π g • x = x → c' g x = a * c g x * a⁻¹) :
    ∃ a : X → A, (∀ x, ∃ y α, Q ((π y)⁻¹ • x) α ∧ a x = c' y x * α * (c y x)⁻¹) ∧ ∀ g x, c' g x * a ((π g)⁻¹ • x) = a x * c g x := by
  choose α q hα using H
  let R := MulAction.orbitRel π.range X
  let b : X → X := fun x => (Quotient.mk R x).out
  have hb : ∀ x, ∃ y : G, π y • b x = x := fun x => by
    obtain ⟨⟨_, y, rfl⟩, e⟩ := MulAction.orbitRel_apply.1 (R.symm (Quotient.mk_out (s := R) x))
    exact ⟨y, e⟩
  have eb : ∀ (g : G) x, b ((π g)⁻¹ • x) = b x := fun g x =>
    congrArg Quotient.out (Quotient.sound (s := R) (MulAction.orbitRel_apply.2 ⟨⟨(π g)⁻¹, g⁻¹, map_inv π g⟩, rfl⟩))
  choose y hy using hb
  have e0 (x) : (π (y x))⁻¹ • x = b x := inv_smul_eq_iff.2 (hy x).symm
  refine ⟨fun x => c' (y x) x * α (b x) * (c (y x) x)⁻¹, fun x => ⟨y x, α (b x), by rw [e0]; exact q _, rfl⟩, fun g x => ?_⟩
  have e1 : g * y ((π g)⁻¹ • x) = y x * ((y x)⁻¹ * (g * y ((π g)⁻¹ • x))) := (mul_inv_cancel_left _ _).symm
  have e2 := (m g _ x).symm.trans ((congrArg (c · x) e1).trans (m _ _ x))
  have e3 := (m' g _ x).symm.trans ((congrArg (c' · x) e1).trans (m' _ _ x))
  have e4 := hα (b x) ((y x)⁻¹ * (g * y ((π g)⁻¹ • x))) (by
    have := hy ((π g)⁻¹ • x)
    rw [eb] at this
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, this, smul_inv_smul, e0])
  rw [e0 x] at e2 e3
  rw [e4] at e3
  show _ * (_ * α (b _) * _) = _
  rw [eb, eq_mul_inv_of_mul_eq e2, eq_mul_inv_of_mul_eq e3]
  group

theorem carry {n : ℕ} {c c' α : GL (Fin n) ℂ} {N N' M M' : Matrix (Fin n) (Fin n) ℂ} {ν : ℂ} (ne : ν ≠ 0) (h : c.val * M = ν • (N * c.val)) (h' : c'.val * M' = ν • (N' * c'.val))
    (e : M' * α.val = α.val * M) : N' * (c' * α * c⁻¹).val = (c' * α * c⁻¹).val * N := by
  refine smul_right_injective _ ne ((Units.mul_left_inj c).1 ?_)
  show ν • (N' * (c' * α * c⁻¹).val) * c.val = ν • ((c' * α * c⁻¹).val * N) * c.val
  rw [smul_mul_assoc, smul_mul_assoc, mul_assoc _ N, ← mul_smul_comm _ (c' * α * c⁻¹).val, ← h, mul_assoc N', ← mul_assoc _ c.val, ← Units.val_mul, inv_mul_cancel_right,
    Units.val_mul, ← mul_assoc, ← smul_mul_assoc, ← h', mul_assoc, e, mul_assoc]

variable {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {A : ∀ i, Isob (E i)} {n : Fin s → ℕ} (S : BlockLifts.Splitting k A n) (l : Lift.Parameters k S.f)

theorem right_twist (v g) : ((S.β (normTwistFinite S.x l v g)).right : GQ) = g.1 :=
  (congrArg Subtype.val ((S.isBlockEmbedding.right _).trans (mul_one _))).trans (l.isFin v g).1

theorem entry_model (par : BlockLifts.IsParameter S l) (v i) (u : Gal k) (w) (o : WeilDeligneTheory.Ov (ptV k v) (ptV (E i) w) (u : GQ)⁻¹) :
    ∃ μ : (ptV (E i) w).W × SU2 →* GL (Fin (n i)) ℂ, IsSemisimple μ ∧ (∀ g, (μ g).val.trace = character (ptV (E i) w) (finiteParameter (ptV (E i) w) (A i)) g.1 g.2.val) ∧
      ∀ (w' : (ptV (E i) w).W) (g : WW k (ptV k v).P) c, (w' : GQ) = (u : GQ)⁻¹ * g * (u : GQ)⁻¹⁻¹ → μ (w', c) = (S.β (normTwistFinite S.x l v (g, c))).left i u := by
  let π := SemidirectProduct.rightHom.comp (l.fin v)
  have hπ (g) : (π g : GQ) = g.1 := (l.isFin v g).1
  have h (g) : (S.β.comp (BlockLifts.twisted S l v) g).right = π g := (S.isBlockEmbedding.right _).trans (mul_one _)
  have fix (g) : g ∈ (MulAction.stabilizer (Gal k) (u : Emb k (E i))).comap π ↔ (u : GQ)⁻¹ * g.1 * u ∈ Gal (E i) :=
    hπ g ▸ (eq_comm.trans inv_smul_eq_iff.symm).trans (FunctorialityConsequences.fix_iff (π g) u u)
  have back (t g : GQ) : t⁻¹⁻¹ * (t⁻¹ * g * t) * t⁻¹ = g := by group
  have forth (t g : GQ) : t⁻¹ * (t⁻¹⁻¹ * g * t⁻¹) * t = g := by group
  let κ : (ptV (E i) w).W × SU2 →* (MulAction.stabilizer (Gal k) (u : Emb k (E i))).comap π := .mk'
    (fun g => ⟨(⟨_, (o.memW weil).1 (o.leW weil g.1.2)⟩, g.2), (fix _).2 ((congrArg (· ∈ Gal (E i)) (forth u g.1)).mpr ((weil.le _).2 g.1.2).2)⟩)
    fun a b => Subtype.ext (Prod.ext (Subtype.ext (show (u : GQ)⁻¹⁻¹ * (a.1.1 * b.1.1) * (u : GQ)⁻¹ = (u : GQ)⁻¹⁻¹ * a.1.1 * (u : GQ)⁻¹ * ((u : GQ)⁻¹⁻¹ * b.1.1 * (u : GQ)⁻¹) by group)) rfl)
  refine ⟨_, semisimple_comp (κ := κ) (fun g => ⟨(⟨_, (o.eqW weil).ge ⟨(o.memW weil).2 ((congrArg (· ∈ (ptV k v).W) (back u g.1.1)).mpr g.1.1.2), (fix _).1 g.2⟩⟩, g.1.2),
    Subtype.ext (Prod.ext (Subtype.ext (back u g.1.1)) rfl)⟩) (BlockLifts.semisimple S l v π h i u), fun g => ?_, fun w' g c e => ?_⟩
  · refine (par.fin v (κ g) i u ((fix _).1 (κ g).2)).trans ?_
    rw [← o.eq, ← characterAt_ptV]
    exact congrArg (characterAt _ _ · _) (forth u g.1)
  · refine congrArg (fun y => (S.β (normTwistFinite S.x l v (y, c))).left i u) (Subtype.ext ?_)
    show (u : GQ)⁻¹⁻¹ * w'.1 * (u : GQ)⁻¹ = g
    rw [e]
    group

theorem inertia (h : ∀ i, k ≤ E i) : ∀ᶠ v in cofinite, ∀ g : Gal k, (g : GQ) ∈ LocalInertiaGroup k (ptV k v).P → ∀ i (y : Emb k (E i)), g⁻¹ • y = y := by
  filter_upwards [eventually_all.2 fun i => (BaseChangeAndInduction.ev_ov' (h := h i)).1 (SolubleTowers.LocalFactorInductivity₂.ram_ae (h i))] with v ram g m i y
  obtain ⟨u, w, rfl, e, o⟩ := exists_rep (h i) v y
  have m' : (u : GQ)⁻¹ * g * u ∈ LocalInertiaGroup (E i) (ptV (E i) w).P := Subgroup.relIndex_eq_one.1 (ram i w e) (o.memI.2 (by
    rw [show (u : GQ)⁻¹⁻¹ * ((u : GQ)⁻¹ * g * u) * (u : GQ)⁻¹ = g by group]; exact m))
  exact (FunctorialityConsequences.fix_iff g u u).2 m'.2

end SectionsAndComplements.Close.FunctorialLifts.FinitePlaceParameters
