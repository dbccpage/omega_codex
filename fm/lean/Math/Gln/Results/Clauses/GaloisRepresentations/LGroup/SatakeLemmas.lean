import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.FormalProperties
import Gln.Results.Clauses.AutomorphicForms.Functoriality.HolomorphicRepresentations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CharactersToWeilDeligne
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ShapiroLemma

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
namespace SatakeAux

section
variable {G : Type} [Group G] {n : ℕ} {τ : G →* GL (Fin n) ℂ}

theorem semisimple_cyclic (a : G) (h : Module.End.IsSemisimple (τ a).val.mulVecLin) (p : ∀ g, ∃ d : ℤ, τ g = τ a ^ d) : IsSemisimple τ := fun W st => by
  obtain ⟨U, hU, c⟩ := Module.End.isSemisimple_iff.1 h W (st a)
  replace hU : ∀ v ∈ U, (τ a).val.mulVecLin v ∈ U := hU
  have inv (v) (m : v ∈ U) : (τ a)⁻¹.val *ᵥ v ∈ U := by
    obtain ⟨y, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((τ a).val.mulVecLin.restrict hU) from fun y z e =>
      Subtype.ext (mulVec_injective_iff_isUnit.2 (τ a).isUnit (congrArg Subtype.val e))) ⟨v, m⟩
    rw [← show (τ a).val *ᵥ y.val = v from congrArg Subtype.val e, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact y.2
  refine ⟨U, fun g => ?_, c⟩
  obtain ⟨d, e⟩ := p g
  rw [e]
  clear e
  induction d using Int.induction_on with
  | zero => exact fun v m => by rwa [zpow_zero, Units.val_one, one_mulVec]
  | succ d ih => exact fun v m => by rw [_root_.zpow_add_one, Units.val_mul, ← mulVec_mulVec]; exact ih _ (hU v m)
  | pred d ih => exact fun v m => by rw [_root_.zpow_sub_one, Units.val_mul, ← mulVec_mulVec]; exact ih _ (inv v m)

theorem semisimple_adjoint (h : ∀ g, ∃ z : ℂ, (τ g).valᴴ = z • (τ g⁻¹).val) : IsSemisimple τ := fun W st => by
  let e : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ _
  obtain ⟨K, rfl⟩ := (Submodule.orderIsoMapComap e).surjective W
  refine ⟨_, ?_, (Submodule.orderIsoMapComap e).isCompl K.isCompl_orthogonal⟩
  rintro g _ ⟨v, m, rfl⟩
  refine ⟨e.symm ((τ g).val *ᵥ e v), fun u hu => ?_, e.apply_symm_apply _⟩
  obtain ⟨z, hz⟩ := h g
  obtain ⟨y, hy, ey⟩ := Submodule.smul_mem _ z (st g⁻¹ (e u) ⟨u, hu, rfl⟩)
  have := m y hy
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this ⊢
  rw [← smul_mulVec, ← hz] at ey
  rw [show y.ofLp = _ from ey, star_mulVec, conjTranspose_conjTranspose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm] at this
  exact this
end

theorem character_eq {x : Pt} {n : ℕ} (V : ComplexWeilDeligne x n) (h : V.N = 0) (w : x.W) (c : LocalLanglandsTheory.Mat 2) : character x V.par w c = (V.ρ w).trace := by
  have s : (TotallyRealAndCMFunctoriality.symPowerMatrix 0 c).trace = 1 := by simp [TotallyRealAndCMFunctoriality.symPowerMatrix, Matrix.trace]
  have := congrFun (character_decomposition.ex x n _ ⟨V.ρ, V.smooth, rfl⟩) w
  rw [show WeilDeligneTheory.ch V.ρ w = (V.ρ w).trace from dif_pos w.2] at this
  rw [← this, character, P.par_N0 V h, WeilDeligneTheory.parameterOfCharacter, Multiset.map_map, Pi.multiset_sum_apply, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp [s])

structure Good {F : Fld} [NumberField F] {n : ℕ} (R : Gal F →* GL (Fin n) ℂ) (A : Isob F) (w : AutomorphicTensorProduct.Pl F) : Prop where
  inertia : ∀ g : Gal F, (g : GQ) ∈ LocalInertiaGroup F (ptV F w).P → R g = 1
  frobenius : ∃ a : Gal F, (a : GQ) ∈ (ptV F w).W ∧ Module.End.IsSemisimple (R a).val.mulVecLin ∧ ∀ g : Gal F, (g : GQ) ∈ (ptV F w).W → ∃ d : ℤ, R g = R a ^ d
  char : ∀ (g : Gal F) c, (g : GQ) ∈ (ptV F w).W → (R g).val.trace = characterAt A (ptV F w).P g c

theorem good {F : Fld} [NumberField F] {j : Qb ≃ₐ[F] AlgebraicClosure F} {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : Rep F ℓ n} {A : Isob F} (h : Corresponds j σ τ A)
    {R : Gal F →* GL (Fin n) ℂ} (e : ∀ g, (R (gal j g)).val = (τ g).val.map σ) : ∀ᶠ w in cofinite, Good R A w := by
  have away : ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, (ℓ : 𝓞 F) ∉ v.asIdeal := by
    have ne : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
    exact (Ideal.finite_factors ne).subset fun v hv => Ideal.dvd_span_singleton.2 (not_not.1 hv)
  filter_upwards [away, Loc.sph_ae compatibilityPrerequisites_holds A] with w no s
  obtain ⟨⟨V, hV⟩, k⟩ := h.weilDeligne w
  obtain ⟨fss, par⟩ := k V hV
  have u := (System.unramified_iff compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ par).1 s
  have val (g : Gal F) (m : (g : GQ) ∈ (ptV F w).W) : (R g).val = V.ρ ⟨g, m⟩ := by
    obtain ⟨V, hV, rfl⟩ := hV
    obtain ⟨g, rfl⟩ := (gal j).surjective g
    obtain ⟨g, rfl⟩ := j.autCongr.surjective g
    have eg : (gal j (j.autCongr g) : GQ) = g.restrictScalars ℚ := by
      rw [gal, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      rfl
    have := AutomorphicRepresentationsGL.Wf.eq_N0 (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := ptV F w) (hV.resolve_right fun k => no k.1).2) (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_map.1 u).1 ⟨_, m⟩
    rw [e]
    exact congrArg (·.map σ) (((congrArg _ eg).trans (ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict g)).symm.trans this)
  have ph := weil.phi (ptV F w)
  refine ⟨fun g m => Units.ext ((val g ((weil.le (ptV F w)).1 m)).trans (u.2 _ m)), ⟨⟨_, ((weil.le (ptV F w)).2 ph.1).2⟩, ph.1, ?_, fun g m => ⟨-deg F (ptV F w).P g, Units.ext ?_⟩⟩,
    fun g c m => ?_⟩
  · rw [val _ ph.1]
    exact fss _ fun i => by simpa using ph.2.1.symm.trans ((weil.ker _ _ ph.1).1.2 i)
  · rw [val _ m]
    exact (AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (x := ptV F w) V.ρ u.2 _).trans (congrArg (fun a : GL (Fin n) ℂ => (a ^ (-deg F (ptV F w).P g)).val) (Units.ext (val ⟨_, _⟩ ph.1).symm))
  · rw [val _ m, characterAt_ptV, ← par]
    exact (character_eq V u.1 ⟨g, m⟩ _).symm

variable {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

def entry {G : Type} [Group G] (l : G →* ComplexLGroup k E n) (π : G →* Gal k) (h : ∀ g, (l g).right = π g) (i) (t : Emb k (E i)) :
    (MulAction.stabilizer (Gal k) t).comap π →* GL (Fin (n i)) ℂ := .mk' (fun g => (l g).left i t) fun a b => by
  show (l (a * b)).left i t = _
  rw [map_mul]
  exact congrArg (fun y => (l a).left i t * (l b).left i y) ((congrArg (·⁻¹ • t) (h a)).trans (inv_smul_eq_iff.2 (Eq.symm a.2)))

theorem shapiro {G : Type} [Group G] (l l' : G →* ComplexLGroup k E n) (π : G →* Gal k) (h : ∀ g, (l g).right = π g) (h' : ∀ g, (l' g).right = π g)
    (H : ∀ i t, ∃ a, ∀ g, entry l' π h' i t g = a * entry l π h i t g * a⁻¹) : ∃ a : ComplexLGroup k E n, a.right = 1 ∧ ∀ g, l' g = a * l g * a⁻¹ := by
  choose a ha using fun i => Lift.cocycle π (fun g x => (l g).left i x) (fun g x => (l' g).left i x) (fun g g' x => by rw [map_mul, ← h]; rfl)
    (fun g g' x => by rw [map_mul, ← h']; rfl) fun x => (H i x).imp fun a e g m => e ⟨g, m⟩
  refine ⟨⟨a, 1⟩, rfl, fun g => eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext fun i => funext fun x => ?_) ?_)⟩
  · have := ha i g x
    rw [← h'] at this
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, map_one]
    exact this
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, mul_one, one_mul, h, h']

theorem left_conj (l : Gal k →* ComplexLGroup k E n) (h : ∀ g, (l g).right = g) (i) (t g : Gal k) (m : (t : GQ)⁻¹ * g * t ∈ Gal (E i)) :
    (l g).left i t = (l t).left i t * (l (t⁻¹ * g * t)).left i (1 : Gal k) * ((l t).left i t)⁻¹ := by
  have mul (a b : Gal k) (y) : (l (a * b)).left i y = (l a).left i y * (l b).left i (a⁻¹ • y) := by rw [map_mul, ← congrArg (·⁻¹ • y) (h a)]; rfl
  have a := mul g t t
  have b := mul t (t⁻¹ * g * t) t
  rw [(FunctorialityConsequences.fix_iff g t t).2 m] at a
  rw [(FunctorialityConsequences.fix_iff t t 1).2 (by simp), show t * (t⁻¹ * g * t) = g * t by group, a] at b
  exact eq_mul_inv_of_mul_eq b

theorem exists_rep [NumberField k] {K : Fld} [NumberField K] (h : k ≤ K) (v) (y : Emb k K) :
    ∃ (t : Gal k) (w : _), y = t ∧ AutomorphicTensorProduct.und h w = v ∧ WeilDeligneTheory.Ov (ptV k v) (ptV K w) (t : GQ)⁻¹ := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨w, u, m, e⟩ := AutomorphicRepresentationsGL.CM.exists_pt K (WeilDeligneTheory.max_smul (t : GQ)⁻¹ (ptV k v).max)
  have m' : u ∈ Gal k := k.fixingSubgroup_le h m
  have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := h) (w := w) (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
  refine ⟨t * ⟨u, m'⟩, w, QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using m), AutomorphicRepresentationsGL.CM.pt_inj (mul_mem t.2 (mul_mem m' O.mem)) ?_, h, inv_mem (Subtype.prop _), ?_⟩
  · rw [mul_smul, mul_smul, ← O.eq, ← e, smul_inv_smul]
  · show _ = ((t : GQ) * u)⁻¹ • _
    rw [_root_.mul_inv_rev, mul_smul, e, inv_smul_smul]

end SatakeAux
end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
