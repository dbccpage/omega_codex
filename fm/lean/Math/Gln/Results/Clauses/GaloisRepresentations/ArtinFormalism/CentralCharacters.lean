import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.FrobeniusClasses
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.FiniteOrderCharacters
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.HeckeCentralCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology
open Matrix.GeneralLinearGroup (det)

noncomputable section
namespace MainClauses.ArithmeticGeometry.Formal
open AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI satI)

variable {k : Fld} [NumberField k] {n : ℕ} {ρ : Rep k n} {A B : Isob k}

attribute [local instance] units_group units_separated

variable (ρ) in
def line : Rep k 1 := (GeneralLinearGroup.scalar (Fin 1)).comp (det.comp ρ)

theorem central (c : CF k → Hecke k) (h : ∀ π ∈ A, π.f.IsCC (c π)) :
    ∃ η : Hecke k, η.χ = (A.map fun π => (c π).χ).prod ∧ ∀ᶠ v in cofinite, satI (isobaricOfHecke η) v = {(satI A v).prod} := by
  induction A using Multiset.induction_on with
  | empty =>
    refine ⟨Hecke.one k, rfl, .of_forall fun v => ?_⟩
    have l : BaseChangeAndInduction.lch (Hecke.one k) v = 1 := MonoidHom.ext fun y => (Hecke.loc_apply (Hecke.one k) v y).trans rfl
    rw [(Chars.satake_isobaricOfHecke compatibilityPrerequisites_holds.inn.glob _ v (z := 0) (l.trans BaseChangeAndInduction.nu_zero.symm)).2]
    simp [satI]
  | cons π A ih =>
    obtain ⟨η, e, s⟩ := ih fun a m => h a (Multiset.mem_cons_of_mem m)
    refine ⟨(c π).mul η, by rw [Multiset.map_cons, Multiset.prod_cons, ← e]; rfl, ?_⟩
    filter_upwards [s, Chars.weakTensor_heckeTwist₂ compatibilityPrerequisites_holds.inn.glob η (isobaricOfHecke (c π)), Loc.sph_ae compatibilityPrerequisites_holds {π}] with v s w u
    rw [twI, Multiset.map_singleton, Chars.cusp_tw, s, Param.Chars.sat_cc compatibilityPrerequisites_holds (h π (Multiset.mem_cons_self _ _)) u] at w
    refine w.trans ?_
    simp [AutomorphicTensorProduct.tens, satI]

theorem continuous_det (c : Continuous ρ) (i) : Continuous ((det.comp ρ).comp (transport i)) := by
  obtain ⟨N, fd, l⟩ := exists_level i c
  refine continuous_of_near (mem_of_superset (((CharactersWithLocalConditions.isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (Gal N).one_mem) fun g m => ?_)
  exact (congrArg GeneralLinearGroup.det (l g m)).trans (map_one _)

variable (fin : Inputs) (W : WeilDeligneTheory.T.Hecke)
include fin W

theorem corresponds_line_of_isArt_det (c : Continuous ρ) {i} {ω : Hecke k} (a : IsArt ((det.comp ρ).comp (transport i)) ω) : Corresponds (line ρ) (isobaricOfHecke ω) := by
  obtain ⟨B, r, h, b, e, d⟩ := exists_form (ρ := line ρ) i fin (continuous_of_near (mem_of_superset ((fin.1 k _ n ρ c).1.mem_nhds ρ.ker.one_mem) fun g z => by simp [line, MonoidHom.mem_ker.1 z]))
  obtain rfl : B = isobaricOfHecke ω := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k _ _ (by
    filter_upwards [Transfer.Finite.unr_ae B, Transfer.Finite.unr_ae (isobaricOfHecke ω)] with v x y
    rw [← x.2, ← y.2, d.finite, Param.Chars.par_hecke compatibilityPrerequisites_holds (WeilDeligneTheory.ptV k v) ω, WeilDeligneTheory.P.par_N0 (x := WeilDeligneTheory.ptV k v) _ rfl]
    refine congrArg (fun θ => SymmetricPowerDeduction.Loc.sat (WeilDeligneTheory.parameterOfCharacter (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.subgroupExtendByZero₃ θ))) (funext fun w => ?_)
    obtain ⟨g, p, q⟩ := Artin.res_apply h _ w
    refine (congrArg Matrix.trace (q.trans (e g))).trans (.trans ?_ (congrArg Units.val ((ω.loc_apply v _).trans ((a _).trans
      ((W.spec k ℂˣ _ (continuous_det c i)).2.2.2 v _ (WeilDeligneTheory.ptV k v).max (WeilDeligneTheory.ptV k v).ov w g _ p (isConcentratedAt_localIdeleInclusion _ _))))).symm)
    rw [Units.val_mul, Units.val_mul, trace_units_conj]
    exact trace_fin_one _)
  exact ⟨r, h, ⟨i, b, e⟩, d⟩

theorem determinant (P : FunctorialOperations.Products) (O : ForPairs Operations) : ForPairs Determinant := fun k _ n ρ A c => by
  have ex (i) : ∃ ω : Hecke k, IsArt ((det.comp ρ).comp (transport i)) ω :=
    have s := W.spec k ℂˣ _ (continuous_det c.continuous i)
    ⟨⟨_, s.1, s.2.1⟩, fun _ => rfl⟩
  obtain ⟨i⟩ := nonempty_move k
  obtain ⟨ω, a⟩ := ex i
  have d := corresponds_line_of_isArt_det fin W c.continuous a
  have one (f : CF k → Hecke k) (h : ∀ π ∈ A, π.f.IsCC (f π)) : ω.χ = (A.map fun π => (f π).χ).prod := by
    obtain ⟨η, e, s⟩ := central f h
    refine (congrArg Hecke.χ (Param.Chars.one1_injective (d.weak.unique ?_))).trans e
    filter_upwards [s, c.weak] with v s w 𝔓 p q g z
    rw [s, ← w 𝔓 p q g z, ← det_eq_prod_roots_charpoly, show (line ρ g⁻¹).val = diagonal fun _ => (ρ g⁻¹).val.det from rfl, charpoly_diagonal]
    simp [-map_inv]
  refine ⟨ω, fun η => ⟨fun ⟨f, h, e⟩ => Hecke.ext' fun x => by rw [e, one f h], ?_⟩, fun j => ?_, ?_, ?_, fun m τ B b => ?_⟩
  · rintro rfl
    choose f h using fun π : CF k => π.f.exists_cc
    exact ⟨f, fun π _ => h π, one f fun π _ => h π⟩
  · obtain ⟨η, b⟩ := ex j
    exact Param.Chars.one1_injective ((corresponds_line_of_isArt_det fin W c.continuous b).weak.unique d.weak) ▸ b
  · have : Finite ρ.range := (fin.1 k _ n ρ c.continuous).2.1
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card ρ.range, Nat.card_pos, MonoidHom.ext fun x => ?_⟩
    obtain ⟨g, e⟩ := QuotientGroup.mk_surjective (WeilDeligneTheory.globalArtinMap₂ k x)
    have z : ρ (transport i g) ^ Nat.card ρ.range = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, transport i g, rfl⟩ : ρ.range)))
    rw [MonoidHom.pow_apply, a, (W.spec k ℂˣ _ (continuous_det c.continuous i)).2.2.1 x g e.symm, inv_pow, MonoidHom.one_apply, inv_eq_one]
    exact (map_pow GeneralLinearGroup.det (ρ (transport i g)) _).symm.trans ((congrArg GeneralLinearGroup.det z).trans (map_one _))
  · rintro rfl
    have : line ρ = ρ := MonoidHom.ext fun g => Units.ext (Matrix.ext fun x y => by
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      exact det_fin_one _)
    exact c.weak.unique (this ▸ d.weak)
  · obtain ⟨T, t, -, all⟩ := (O k m τ B b).tensor 1 _ _ d
    obtain ⟨s, val⟩ : ∃ s : Rep k m, ∀ g, (s g).val = (ρ g).val.det • (τ g).val :=
      ⟨MonoidHom.toHomUnits ⟨⟨fun g => (ρ g).val.det • (τ g).val, by simp⟩, fun a b => by simp only [map_mul, Units.val_mul, det_mul, smul_mul_smul_comm]⟩, fun _ => rfl⟩
    have char (g) : (s g).val.charpoly = (T g).val.charpoly := by
      rw [t, charpoly_reindex, ← charpoly_reindex (Equiv.prodUnique (Fin m) (Fin 1)), val]
      exact congrArg charpoly (Matrix.ext fun _ _ => mul_comm _ _)
    refine ⟨s, val, (iff_weak fin (continuous_of_near ((c.near.and b.near).mono fun g e => Units.ext (by simp [val, e.1, e.2])))).2 ?_⟩
    simpa only [Weak, Eigenvalues, char] using ((all _).2 ((P k B).2.1 ω)).weak

theorem existence (D : ForPairs Determinant) : Existence := fun k _ => by
  refine ⟨nonempty_move k, fun n ρ => ⟨fun c => (exists_sum fin c).imp fun A a => ⟨a, fun B b => b.weak.unique a.weak⟩, fun ⟨_, a, _⟩ => a.continuous⟩,
    fun A => ⟨fun h => exists_rep h.1 h.2, fun ⟨_, c⟩ => ⟨c.type.1, c.type.2.1⟩⟩, fun η => ⟨fun o => ?_, fun ⟨χ, c⟩ => ?_⟩⟩
  · obtain ⟨i⟩ := nonempty_move k
    obtain ⟨χ, N, fd, l, z⟩ := W.surj k ℂˣ η.χ (kernel_of_order η.cont o).1 (kernel_of_order η.cont o).2 η.triv
    refine ⟨_, corresponds_line_of_isArt_det (ρ := (GeneralLinearGroup.scalar (Fin 1)).comp (χ.comp (move i).symm.toMonoidHom)) (i := i) fin W
      (continuous_of_near ((near_level i N).mono fun g m => (congrArg (GeneralLinearGroup.scalar (Fin 1)) (l _ m)).trans (map_one _))) fun x => ?_⟩
    rw [← z]
    exact congrArg (WeilDeligneTheory.hecke k · x) (MonoidHom.ext fun g => Units.ext ((det_fin_one _).trans (congrArg (fun y => (χ y).val) ((move i).symm_apply_apply g))).symm)
  · obtain ⟨ω, -, -, o, e, -⟩ := D k 1 χ _ c
    exact Param.Chars.one1_injective (e rfl) ▸ o

end MainClauses.ArithmeticGeometry.Formal
