import Gln.Results.AllFields.Covers.Steps
import Gln.Results.AllFields.Covers.DirectSums
import Gln.Results.AllFields.Covers.UnitaryUpToTwist
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
namespace Chars
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob cf twI)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (Iso det_eq)

variable {D : Datum} {pos : D.Z → ℝ} {k K : Fld} [NumberField k] [NumberField K] {n : ℕ} {X : Isob k →+ (D.Z → ℂ)}

omit [NumberField k] in
theorem mat_coe (ρ : Rep D k n) (z : Grp D k) : mat ρ z = (ρ z).val := dite_eq_left z.2

theorem ext_iff (c : IsCharacter D pos k X) {A B : Isob k} : A = B ↔ ∀ z ∈ (Gal k).comap D.gal, X A z = X B z :=
  ⟨fun e _ _ => e ▸ rfl, fun h => c.inj (funext fun z => (em _).elim (h z) fun m => (c.off A z m).trans (c.off B z m).symm)⟩

theorem eq_iff (g : Given D pos) (c : IsCharacter D pos k X) {Y Y₀ : Isob k} {r : Rep D k n} (y : IsParameter Y r) {κ : Type} [Fintype κ] [DecidableEq κ] {F : D.Z → Matrix κ κ ℂ}
    (p : Polar ((Gal k).comap D.gal) pos F) (t : ∀ z, X Y₀ z = (F z).trace) : Y = Y₀ ↔ Iso (mat r) F :=
  (ext_iff c).trans (.trans (forall₂_congr fun z _ => by rw [((c.iff n Y r).1 y).2, t]) ((g.1.1 _ _ κ _ _ _ g.2.2.2.1.add (c.polar n r y.1)).iso F p).symm)

theorem exists_rep (b : Bijection D k n) {A : Isob k} (h : AutomorphicTensorProduct.rank A = n) : ∃ ρ : Rep D k n, IsParameter A ρ :=
  let ⟨e, he⟩ := b.sums
  let ⟨ρ, a⟩ := Quot.exists_rep (e ⟨A, h⟩)
  ⟨ρ.1, (he _ ρ).1 a.symm⟩

theorem conj_twAbs {σ : k ≃+* K} {π : Cusp k (Fin n)} {π' : Cusp K (Fin n)} (c : AutomorphicRepresentationsGL.IsConj σ π π') (z : ℂ) : AutomorphicRepresentationsGL.IsConj σ (π.twAbs z) (π'.twAbs z) := by
  rw [AutomorphicRepresentationsGL.isConj_iff] at c ⊢
  rw [Cusp.twAbs_val, Cusp.twAbs_val, c, ← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun φ => funext fun g => ?_)
  show (abI (adelicDet g) : ℂ) ^ z * φ (cjG σ g) = (abI (adelicDet (cjG σ g)) : ℂ) ^ z * φ (cjG σ g)
  rw [adelicDet_adelicTransport, idelicNorm_ideleTransport]

theorem conjugates (g : Given D pos) : Conjugates D k := fun K _ σ x e n hn π π' ρ τ a b => by
  obtain ⟨⟨X, c⟩, -⟩ := g.2.2.2.2 k
  obtain ⟨⟨X', c'⟩, -⟩ := g.2.2.2.2 K
  have O := globalCorrespondence.2.2 D g.2.2.1
  have add := g.2.2.2.1.add
  have s (z) : z ∈ (Gal K).comap D.gal ↔ x⁻¹ * z * x ∈ (Gal k).comap D.gal := by
    have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of σ e ((D.gal x)⁻¹ * D.gal z * D.gal x)
    simpa [mul_assoc] using this.symm
  have p (z) : pos (x⁻¹ * z * x) = pos z := by
    have := add x (x⁻¹ * z)
    rw [mul_inv_cancel_left] at this
    rw [add, this, add_comm]
  have ex {L : Fld} [NumberField L] (ω : Cusp L (Fin n)) (u : ω.Unitary) : ∃ r : Param.Rep D L n, Param.IsParameter {cf ω hn} r := by
    obtain ⟨f, hf⟩ := ((O L).bijection n).cuspidal hn
    obtain ⟨r, hr⟩ := Quot.exists_rep (f ⟨ω, u⟩).1
    exact ⟨r, (hf _ r).1 hr.symm⟩
  have i (π'') (j : AutomorphicRepresentationsGL.IsConj σ π π'') := eq_iff g c' b (Y₀ := {cf π'' hn}) ((g.1.1 _ _ Unit _ _ _ add (c.polar n ρ a.1)).conj _ x s) fun z => by
    obtain ⟨π₀, y, u, rfl⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary hn π
    have j' := conj_twAbs j (-(y : ℂ))
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero] at j'
    obtain ⟨r, hr⟩ := ex _ u
    obtain ⟨r', hr'⟩ := ex _ (Transfer.Cosets.unitary j' u)
    have t := ((((O k).conjugates K σ).2 x e n hn _ _ r r' hr hr').1 j').character z
    have v := c.twist {cf π₀ hn} y (x⁻¹ * z * x)
    have v' := c'.twist {normTwist (-(y : ℂ)) (cf π'' hn)} y z
    rw [Multiset.map_singleton, LFunctionPoles.twist_twist, neg_add_cancel, LFunctionPoles.twist_zero] at v'
    rw [Multiset.map_singleton, p, c.unitary n _ r hr] at v
    exact v'.trans ((congrArg (_ * ·) ((c'.unitary n _ r' hr' z).trans t)).trans (v.symm.trans (((c.iff n _ ρ).1 a).2 _)))
  refine ⟨fun j => (i π' j).1 rfl, fun j => ?_⟩
  obtain ⟨π'', j'⟩ := Transfer.Cosets.exists_conj σ π
  obtain rfl : π' = π'' := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 ((i π'' j').2 j)))).2
  exact j'

theorem semisimple_one {G : Type} [Group G] (τ : G →* GL (Fin 1) ℂ) : IsSemisimple τ := fun W _ => W.exists_isCompl.imp fun W' c => ⟨fun g v m => by
  have : (τ g).val *ᵥ v = (τ g).val 0 0 • v := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [mulVec, dotProduct]
  rw [this]
  exact W'.smul_mem _ m, c⟩

theorem unit_ext {a b : GL (Fin 1) ℂ} (h : a.val.det = b.val.det) : a = b := Units.ext (Matrix.ext fun i j => by
  rw [det_fin_one, det_fin_one] at h
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h])

theorem exists_hecke {A : Isob k} (h : AutomorphicTensorProduct.rank A = 1) : ∃ χ, A = isobaricOfHecke χ := by
  induction A using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.rank] at h
  | cons π A _ =>
    obtain ⟨⟨m, π⟩, p⟩ := π
    rw [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at h
    change 0 < m at p
    change m + _ = 1 at h
    obtain rfl : m = 1 := by omega
    obtain rfl : A = 0 := Multiset.eq_zero_of_forall_notMem fun τ t => by
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem CF.rk t)
      have : 0 < τ.rk := τ.2
      omega
    obtain ⟨χ, c, -⟩ := LocalCoefficients.gl1.2 k π
    obtain rfl : π = χ.cusp := Subtype.ext c
    exact ⟨χ, rfl⟩

theorem character_hecke (x : Pt) (χ : Hecke x.k) (σ : x.W) (c : SU2) : FunctorialOperations.character x (finiteParameter x (isobaricOfHecke χ)) σ c.val = χ.loc x.v (weilReciprocityMap x σ) := by
  rw [Param.Chars.par_hecke compatibilityPrerequisites_holds]
  have s (c : SU2) : (TotallyRealAndCMFunctoriality.symPowerMatrix 0 c.val).trace = 1 := by simp [TotallyRealAndCMFunctoriality.symPowerMatrix, Matrix.trace]
  have d : Diag 1 (1 : ℂˣ) := by
    rw [Diag, Units.val_one, map_one]
    exact Matrix.one_fin_two
  rw [← Z_parQ LocalCoefficients.wlf x (χ.loc_cont _) 1 σ, ← FunctorialOperations.character_eq x _ (by simp) d, FunctorialOperations.character, FunctorialOperations.character, parameterOfQuasicharacter, WeilDeligneTheory.parameterOfCharacter, Multiset.map_map, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => congrArg (_ * ·) ((s c).trans (s 1).symm))

theorem unr_det (B : Base D) {ρ : Rep D k n} {v a} (u : D.Unr (inc k) (mat ρ) v a) {r : Rep D k 1} (e : ∀ z, (r z).val.det = (ρ z).val.det) :
    D.Unr (inc k) (mat r) v {a.prod} := fun p x σ j c w => by
  have pw (m : ℕ) : D.Weil (inc k) v p x (σ ^ m) (-(j * m : ℕ)) := by
    induction m with
    | zero => exact ⟨w.1, fun a => rfl, by simpa using WeilAux.deg_one⟩
    | succ m ih =>
      refine ⟨w.1, fun a => by rw [pow_succ, AlgEquiv.mul_apply, w.2.1, ih.2.1], ?_⟩
      have := WeilAux.deg_mul ih.2.2 w.2.2
      rwa [← pow_succ, ← neg_add, ← Nat.cast_add] at this
  have b := B.weil.inW k _ v p x _ _ w
  let z : Grp D k := ⟨_, (Transfer.Global.mem B _).1 (b.2 c)⟩
  have zp (m : ℕ) : D.loc p x (σ ^ m) (c ^ m) = (z ^ m : Grp D k) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, pow_zero, B.weil.one]; rfl
    | succ m ih => rw [pow_succ, pow_succ, pow_succ, B.weil.mul p x _ _ _ _ (B.weil.inW k _ v p x _ _ (pw m)).1 b.1, ih]; rfl
  refine (congrArg _ (mat_coe r z)).trans ?_
  rw [← det_eq, e, det_eq_prod_roots_charpoly, ← Artin.roots_unique _ _ (a.map (· ^ j)) fun m => ?_]
  · simp [Multiset.prod_map_pow]
  rw [Multiset.map_map]
  refine .trans ?_ ((u p x _ _ (c ^ m) (pw m)).trans (congrArg _ (Multiset.map_congr rfl fun y _ => pow_mul y j m)))
  rw [zp, mat_coe, map_pow, Units.val_pow_eq_pow_val]

omit [NumberField k] in
theorem exists_det (ρ : Rep D k n) : ∃ r : Rep D k 1, ∀ z, (r z).val.det = (ρ z).val.det :=
  ⟨⟨((Matrix.scalar (Fin 1)).toMonoidHom.comp (detMonoidHom.comp ((Units.coeHom _).comp ρ.toMonoidHom))).toHomUnits,
    continuous_of_val (continuous_det (Units.continuous_val.comp ρ.continuous))⟩, fun _ => det_fin_one _⟩

theorem characters (g : Given D pos) (O : Operations D k) : Characters D k := by
  obtain ⟨⟨X, c⟩, b⟩ := g.2.2.2.2 k
  have B := Pairs.base g.2.2.1
  choose f hf using fun χ : Hecke k => exists_rep (b 1) (A := isobaricOfHecke χ) (by simp [AutomorphicTensorProduct.rank])
  have val {η : Hecke k} {r : Rep D k 1} (a : IsParameter (isobaricOfHecke η) r) (z) : X (isobaricOfHecke η) z = (mat r z).det := (((c.iff 1 _ r).1 a).2 z).trans (det_eq _).symm
  have inj' (χ η : Hecke k) : χ = η ↔ ∀ z : Grp D k, (f χ z).val.det = X (isobaricOfHecke η) z :=
    .trans ⟨congrArg isobaricOfHecke, Param.Chars.one1_injective⟩ ((ext_iff c).trans (Subtype.forall'.trans (forall_congr' fun z => by rw [val (hf χ), mat_coe])))
  have inj (χ) {η : Hecke k} {r : Rep D k 1} (a : IsParameter (isobaricOfHecke η) r) : χ = η ↔ ∀ z : Grp D k, (f χ z).val.det = (r z).val.det :=
    (inj' χ η).trans (forall_congr' fun z => by rw [val a, mat_coe])
  have tw (χ) {n A} {ρ : Rep D k n} (a : IsParameter A ρ) (z) : X (twI χ A) z = ((mat (f χ) z).det • mat ρ z).trace := by
    obtain ⟨r, y⟩ := exists_rep (b _) (A := twI χ A) rfl
    rw [((c.iff _ _ r).1 y).2, ((O _ _ _ _ _ _ _ _ _ a (hf χ) y).2.2.1.1 (LocalLanglandsTheory.Chars.weakTensor_heckeTwist₂ compatibilityPrerequisites_holds.inn.glob χ A)).character, trace_kronecker, trace_smul, det_eq, smul_eq_mul, mul_comm]
  have bij : Function.Bijective f := by
    refine ⟨fun χ η e => (inj χ (hf η)).2 fun z => by rw [e], fun r => ?_⟩
    obtain ⟨e, he⟩ := (b 1).sums
    obtain ⟨⟨A, rk⟩, a⟩ := e.surjective (Quot.mk _ ⟨r, semisimple_one _⟩)
    obtain ⟨χ, rfl⟩ := exists_hecke rk
    exact ⟨χ, ContinuousMonoidHom.ext fun z => unit_ext ((inj χ ((he _ _).1 a)).1 rfl z)⟩
  refine ⟨Equiv.ofBijective f bij, fun χ => ⟨hf χ, fun η ξ => ?_, fun p x hP σ s => ?_, fun n ρ => ⟨fun A Y r a y => ?_, fun π a => ?_⟩⟩⟩
  · have m : twI η (isobaricOfHecke χ) = isobaricOfHecke (χ.mul η) := (Multiset.map_singleton _ _).trans (congrArg (fun π => ({cf π one_pos} : Isob k)) (LocalLanglandsTheory.Chars.cusp_tw η χ))
    have e : ξ.χ = χ.χ * η.χ ↔ ξ = χ.mul η := ⟨fun h => by
      obtain ⟨_, _, _⟩ := ξ
      obtain rfl := h
      rfl, fun h => congrArg Hecke.χ h⟩
    refine e.trans ((inj' ξ _).trans (forall_congr' fun z => ?_))
    rw [← m, tw η (hf χ), trace_smul, ← det_eq, mat_coe, mat_coe, smul_eq_mul, mul_comm, ← det_mul, ← Units.val_mul]
    exact ⟨unit_ext, congrArg fun a : GL (Fin 1) ℂ => a.val.det⟩
  · exact (det_eq _).trans ((g.2.1 D k 1 _ _ (hf χ) p x s hP σ σ.2).trans ((dite_eq_left hP).trans (character_hecke (ptP k inferInstance (D.prime p x) hP) χ σ s)))
  · exact eq_iff g c y ((g.1.1 _ _ Unit _ _ _ g.2.2.2.1.add (c.polar n ρ a.1)).twist _ (c.polar 1 _ (hf χ).1)) (tw χ a)
  · obtain ⟨ω, o⟩ := π.f.exists_cc
    obtain ⟨r, e⟩ := exists_det ρ
    have y : IsParameter (isobaricOfHecke ω) r := ((b 1).frobenius _ r).2 ⟨semisimple_one _,
      ((((b n).frobenius _ ρ).1 a).2.and (Loc.sph_ae B.prerequisites₃ {π})).mono fun v h => Param.Chars.sat_cc B.prerequisites₃ o h.2 ▸ unr_det B h.1 e⟩
    refine .trans ⟨fun h => π.f.cc_unique h o, fun h => h ▸ o⟩ ((inj χ y).trans (forall_congr' fun z => ?_))
    rw [e]
    exact eq_comm

end Chars

theorem s_characters : St_characters := fun _ _ g _ _ O => ⟨Chars.conjugates g, Chars.characters g O⟩

end MainClauses.ArithmeticGeometry.AllSums
