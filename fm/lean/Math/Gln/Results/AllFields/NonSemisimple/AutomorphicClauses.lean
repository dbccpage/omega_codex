import Gln.Results.AllFields.NonSemisimple.LocalParameter
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter

namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (lf LocalFieldModel)
open LocalCorrespondence.LF (deg)
open AutomorphicRepresentation (Fam Rep)
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry.Model (Geometric Isobaric Matching)
open SymmetricPowerDeduction.Loc (Unlinked)

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {φ ψ : Fam F r}

theorem fam_symm (h : φ.Iso ψ) : ψ.Iso φ := ⟨fun v => iso_symm (h.1 v), fun τ => (h.2 τ).map fun e => e.symm⟩

theorem zero_ae (geo : Geometric ρ) : ∀ᶠ v in cofinite, ∀ V, IsWeilDeligneAt ρ v V → V.N = 0 := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
  have unr : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ g ∈ (WeilDeligneTheory.ptV k v).P.inertia Gal(CharactersWithLocalConditions.Qb/k), ρ.comp θ.toMonoidHom g = 1 := by
    refine (((PureGeometricRepresentations.st_geo k c ℓ r _).1.1 ((Field.geometric_iff Field.st_galois t c).1 geo)).2.1.preimage (f := HeightOneSpectrum.asIdeal)
      fun _ _ _ _ => HeightOneSpectrum.ext).subset fun v hv => ?_
    refine ⟨_, (WeilDeligneTheory.ptV k v).max, ⟨(WeilDeligneTheory.ptV k v).ov.symm⟩, ?_⟩
    by_contra z
    exact hv fun g hg => not_not.1 fun ne => z ⟨g, hg, ne⟩
  refine ((Model.eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).2 (unr.and (PureGeometricRepresentations.eventually_away k ℓ))).mono fun v h V hV => ?_
  obtain ⟨ex, all⟩ := (((Place.result.1 F).2.2 ℓ).2 r ρ geo.continuous).models k σ θ v t
  obtain ⟨U, hU⟩ := ex.1 ⟨V, hV⟩
  obtain ⟨M, e, o⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
  obtain ⟨X, p, -⟩ := all M V U e o hV hU
  rw [((ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff h.2 (hU.resolve_right fun z => h.2 z.1).2 (WeilDeligneTheory.ptV k _).max ⟨(WeilDeligneTheory.ptV k _).ov.symm⟩).2 h.1).1, zero_mul] at p
  exact X.isUnit.mul_right_eq_zero.1 p.symm

variable {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

theorem isobaric_congr (i : ψ.Iso φ) (h : Isobaric rec ψ .univ) : Isobaric rec φ .univ := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  have f := Field.forms Field.inputs L σ
  exact (f.isobaric _ _).2.1.2 (((f.isobaric _ _).2.1.1 h).imp fun A h => ((f.unique _ _ A h).2.1 φ).2 i)

theorem unlinked {w : ℤ} (h : Isobaric rec ψ {-(w : ℝ) / 2, -(w + 1 : ℝ) / 2}) (v) : ∃ M : LocalFieldModel (lf v), Unlinked (M.par (ψ.fin v)) := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨A, has, unit⟩ := (((Field.forms Field.inputs L σ).isobaric _ _).1 _).2.1 h
  obtain ⟨M, e, o⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
  have ex : ∀ c ∈ LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) A, c.2 = -(w : ℝ) / 2 ∨ c.2 = -(w + 1 : ℝ) / 2 := fun c m => by
    obtain ⟨π, mem, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨y, hy, u⟩ := unit π mem
    have zero : c.2 + -y = 0 := (LocalLanglandsTheory.Small.at_pt (WeilDeligneTheory.ptV k _) {AutomorphicTensorProduct.cf _ π.2}).2.2
      (words.2.2.2.2.2.2.2 k _ fun _ p => Multiset.mem_singleton.1 p ▸ u).1 (c.1, c.2 + -y) (Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _,
        Multiset.mem_of_le (ReciprocityAllWeights.LocalGlobalCompatibility.par_twAbs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π.2 _ _).ge (Multiset.mem_map_of_mem _ m)⟩)
    exact hy.imp (fun z => by linarith) fun z : y = _ => by linarith
  have move {y : WeilDeligneTheory.Pt} (e : M.pt = y) {p : WeilDeligneTheory.Par y} (q : e ▸ M.par (ψ.fin v) = p) : Unlinked p → Unlinked (M.par (ψ.fin v)) := by
    subst e q
    exact id
  refine ⟨M, move e (has.1 v M e o) fun ⟨⟨b, j⟩, s⟩ p ⟨⟨b', j'⟩, s'⟩ p' link => ?_⟩
  obtain ⟨-, m, m₁, -, m₂, m₃⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.segmentPrecedes_iff_exponents.1 link
  have m₁ : (1 : ℝ) ≤ m := by exact_mod_cast m₁
  have m₃ : (j : ℝ) + 1 ≤ m + j' := by exact_mod_cast m₃
  rcases ex _ p with z | z <;> rcases ex _ p' with z' | z' <;> simp only at z z' <;> linarith

theorem isSum {s : ℕ} {d : Fin s → ℕ} {τ : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (d i)) (PadicAlgCl ℓ)} {χ : ∀ i, Fam F (d i)}
    (poly : ∀ g, (ρ g).val.charpoly = ∏ i, (τ i g).val.charpoly) (iso : Isobaric rec ψ .univ) (mat : Matching ι ρ ψ)
    (h : ∀ i, Isobaric rec (χ i) .univ ∧ Matching ι (τ i) (χ i)) (v) : LocalCorrespondence.WD.IsSum (fun i => (χ i).fin v) 0 (ψ.fin v) := by
  classical
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨θ, t⟩ := Model.exists_transport σ
  have f := Field.forms Field.inputs L σ
  obtain ⟨B, has⟩ := (f.isobaric _ _).2.1.1 iso
  choose A hA using fun i => (f.isobaric _ _).2.1.1 (h i).1
  have bind {β : Type} (p : AutomorphicTensorProduct.CF k → Multiset β) : (∑ i, A i).bind p = ∑ i, (A i).bind p :=
    map_sum (⟨⟨fun A => A.bind p, Multiset.zero_bind p⟩, fun _ _ => Multiset.add_bind _ _ _⟩ : Multiset _ →+ Multiset β) _ _
  obtain rfl := (isobaricReciprocity.2 k c ℓ ι).form_unique r _ B (∑ i, A i) ((Model.matching_iff t has).1 mat) (by
    refine (eventually_all.2 fun i => (Model.matching_iff t (hA i)).1 (h i).2).mono fun u all => ⟨fun π m => ?_, fun 𝔓 p q g z => ?_⟩
    · obtain ⟨i, -, m⟩ := Multiset.mem_sum.1 m
      exact (all i).1 π m
    · rw [MonoidHom.comp_apply, poly, Polynomial.map_prod, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.2 fun i _ => ((charpoly_monic _).map _).ne_zero), AutomorphicTensorProduct.satI, bind]
      exact Finset.sum_congr rfl fun i _ => (all i).2 𝔓 p q g z)
  exact ((Model.inputs.auxiliaryHypotheses₂.df.3 k F σ v).1 _ d _ 0 _ r (ψ.fin v) fun i => (hA i).1 v).1 fun M e o =>
    (has.1 v M e o).trans ((bind _).trans (Finset.sum_congr rfl fun i _ => (ReciprocityAllWeights.LocalGlobalCompatibility.shift_zero _).symm))

theorem isAutomorphic (order : St_order) (cut : St_cut) (real : St_realise) (supp : St_support) (exact : St_exact)
    (geo : Geometric ρ) (iso : Isobaric rec ψ .univ) (mat : Matching ι ρ ψ) : IsAutomorphic rec ι ρ ψ := by
  have words := Place.result.1 F
  have W := (words.2.2 ℓ).2 r ρ geo.continuous
  have comp := (Place.result.2 a ε rec L F).1 ℓ
  have C := comp r ι ρ ψ geo iso mat
  have one := (FlathDecomposition.result.2 F).2 a ε rec L r
  have adic n := Field.inputs.adic.2 a ε rec L F ℓ n ι
  have G := Field.geometric F Field.inputs Field.st_galois L ℓ
  have S := (WeilDeligneDictionary.main_of_supercuspidalCorrespondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2 a ε rec L
  obtain ⟨⟨s, d, e, τ, pieces, irr⟩, all⟩ := exact F ℓ r ρ
  obtain ⟨poly, h⟩ := all s d e τ pieces
  obtain ⟨geo', filt⟩ := h geo
  choose χ hχ using fun i => (adic _).automorphic (τ i) (geo' i) (irr i).2
  have low (v V) (hV : IsWeilDeligneAt ρ v V) (M : LocalFieldModel (lf v)) : Below (M.par (ψ.fin v)) (par ι.toRingHom M V) :=
    let ⟨_, u, f⟩ := filt v V hV
    let ⟨_, dg⟩ := words.1 v
    below _ M cut f (fun i => of_isoAfter _ ((comp _ ι _ _ (geo' i) (hχ i).1 (hχ i).2).semisimple (irr i).2 v _ (u i)) dg) (isSum L poly iso mat hχ v)
  obtain ⟨Q, hQ⟩ := exists_rep iso
  have same {P : Rep F r} {φ} (h : P.Rec rec φ) (P' : Rep F r) (φ') (h' : P'.Rec rec φ') : φ.Iso φ' ↔ P'.IsoTo P.W P.V :=
    ⟨fun i => (((one P).2 φ h).2.2 P').1 ((((one P').2 φ' h').1 φ).2 (fam_symm i)),
      fun i => fam_symm ((((one P').2 φ' h').1 φ).1 ((((one P).2 φ h).2.2 P').2 i))⟩
  have cons (P : Rep F r) (φ) (h : P.Rec rec φ) : (Matching ι ρ φ → ∀ v, (φ.fin v).tr = (ψ.fin v).tr) ∧
      (Matching ι ρ φ ↔ ∃ (s : ℕ) (m : Fin s → ℕ) (σ : ∀ i, Rep F (m i)) (h : r = ∑ i, m i), ψ.Sum rec σ ∧ (h ▸ P).Constituent σ) := by
    have go (m' : Matching ι ρ φ) : (∀ v, (φ.fin v).tr = (ψ.fin v).tr) ∧
        ∃ (s : ℕ) (m : Fin s → ℕ) (σ : ∀ i, Rep F (m i)) (h : r = ∑ i, m i), ψ.Sum rec σ ∧ (h ▸ P).Constituent σ := by
      obtain ⟨s, m, σ, rfl, cusp, con⟩ := AutomorphicRepComparison.langlandsConv F r P
      obtain ⟨ψ', sum⟩ := (supp a ε rec L F s m σ).1 cusp
      obtain ⟨iso', move, loc⟩ := (supp a ε rec L F s m σ).2 ψ' sum
      obtain ⟨tr, ae⟩ := loc P φ con h
      have i := fam_symm (((adic _).form_unique ρ ψ ψ' iso iso' mat).1 (matching_congr ae m'))
      exact ⟨fun v => (tr v).trans (iso_tr (i.1 v)), s, m, σ, rfl, move ψ i, con⟩
    refine ⟨fun m => (go m).1, fun m => (go m).2, ?_⟩
    rintro ⟨s, m, σ, rfl, sum, con⟩
    exact matching_congr ((((supp a ε rec L F s m σ).2 ψ sum).2.2 P φ con h).2.mono fun _ => iso_symm) mat
  have mono (v V) (hV : IsWeilDeligneAt ρ v V) (M : LocalFieldModel (lf v)) := compare _ M order cut (low v V hV M)
  refine ⟨?_, ⟨Q, hQ, fun P' ψ' h => .trans ⟨fun z => ((adic r).form_unique ρ ψ ψ' iso z.1 mat).1 z.2,
      fun i => ⟨isobaric_congr L i iso, matching_congr (.of_forall i.1) mat⟩⟩ (same hQ P' ψ' h)⟩, cons,
    ⟨s, d, e, τ, pieces, fun i => ⟨(irr i).1, (irr i).2, (G _ ι _ (geo' i)).2 (irr i).1, ?_⟩⟩,
    fun s d e τ p => ⟨((all s d e τ p).2 geo).1, ((all s d e τ p).2 geo).2, fun χ h => isSum L (all s d e τ p).1 iso mat h⟩,
    fun v V hV => ?_, fun o => ⟨fun v V hV => ?_, fun _ => ⟨.refl _⟩⟩, fun P φ v R π h m res loc => ?_⟩
  · choose V hV using fun v => (C.character v).1
    choose T hT using fun v => exists_frobenius_semisimplification ι.toRingHom (V v)
    have ae : ∀ᶠ v in cofinite, (ψ.fin v).Iso (T v) := ((unr_ae L hQ).and (zero_ae geo)).mono fun v h => by
      obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf v)
      refine iso_symm ((frobeniusSemisimple_iff _ (hT v) (W.unique v _ _ (hV v) (hV v))).1 ((mono v _ (hV v) M).2.1.2 fun k => ?_))
      rw [h.1.1, h.2 _ (hV v)]
      cases k <;> simp
    obtain ⟨P, hP⟩ := real a ε rec L F r ψ ⟨T, ψ.inf⟩ iso (fun _ => ⟨.refl _⟩) ae fun v M => (semisimplifies_iff _ M).1 (hT v) ▸ low v _ (hV v) M
    have own (φ' : Fam F r) : IsFamilyOfRep ι ρ ψ φ' ↔ Fam.Iso ⟨T, ψ.inf⟩ φ' := and_congr_left' (forall_congr' fun v =>
      ⟨fun z => (frobeniusSemisimple_iff _ (hT v) (W.unique v _ _ (hV v) (hV v))).1 (z _ (hV v)), fun i V' h => (frobeniusSemisimple_iff _ (hT v) (W.unique v _ _ (hV v) h)).2 i⟩)
    exact ⟨_, P, hP, matching_congr ae mat, own, fun P' φ' h => (own φ').trans (same hP P' φ' h)⟩
  · obtain ⟨π, p, q⟩ := ((adic _).cuspidal _ _ (geo' i) (irr i).2 (hχ i).1 (hχ i).2).2.1 (irr i).1
    exact ⟨π, _, p, q, (hχ i).2, comp _ ι _ _ (geo' i) (hχ i).1 (hχ i).2⟩
  · obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf v)
    exact ⟨(mono v V hV M).1, (mono v V hV M).2.1, fun π i g => (mono v V hV M).2.2
      (((WeilDeligneDictionary.pIso _ M r).1 _ _).1 i ▸ (WeilDeligneDictionary.pReg WeilDeligneDictionary.flat _ M r _).1 ((S.2.1 _ r π).1 g))⟩
  · rcases o with o | ⟨w, o⟩
    · exact (words.1 v).elim fun _ => of_isoAfter _ (C.semisimple o v V hV)
    · exact (unlinked L o v).elim fun M => (mono v V hV M).2.2
  have i := rec_loc L h loc
  have tr := (iso_tr i).trans ((cons P φ h).1 m v)
  have st : (rec _ _ π).inv = ⊤ ↔ IsSemistable R := .trans ⟨inv_congr tr, inv_congr tr.symm⟩ (C.places v R res).1.symm
  have sph : AutomorphicRepresentationsGL.Fixes π.rp (RamanujanSelberg.KO v r) ↔ (rec _ _ π).Unr := (S.1 _ r π).1
  obtain ⟨V, hV⟩ : ∃ V, IsWeilDeligne R V := by
    obtain ⟨V, R', res', h⟩ := (C.character v).1
    obtain ⟨T, t⟩ := ((W.restriction v).2 R' res').2 R res
    by_cases o : (ℓ : 𝓞 F) ∈ v.asIdeal
    · exact (st_conj st_congr _ ℓ r R' R T V t (fun b K R₁ z => ((W.above v R' res' o).2 b K R₁ z).1) h).imp fun _ z => z.1
    · exact (W.away v R res o).imp fun _ z => .inl ⟨o, z⟩
  have cry := (W.places v R V res hV).2
  refine ⟨(st_iwahori a ε rec L _ r π).trans st, fun own => sph.trans (.trans (and_comm.trans (and_congr st ?_)) cry.symm), fun iso' u => sph.2 ⟨?_, st.2 (cry.1 u).1⟩,
    fun b V Φ hV dg => ?_⟩
  · obtain ⟨_, _, -, -, -, z⟩ := (frobeniusSemisimple_iff _ (own.1 v V ⟨R, res, hV⟩) (W.unique v _ _ ⟨R, res, hV⟩ ⟨R, res, hV⟩)).2 (iso_symm i)
    exact (Join.zero_iff _ z).symm
  · obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf v)
    have le := (mono v V ⟨R, res, hV⟩ M).1 1
    rw [(cry.1 u).2, pow_one, pow_one, rank_zero, Nat.le_zero, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at le
    exact ((iso_unr (iso_trans i (iso_symm ((((adic r).form_unique ρ ψ φ iso iso' mat).1 m).1 v)))).2
      ⟨toLin'.map_eq_zero_iff.1 le, (C.places v R res).1.1 (cry.1 u).1⟩).1
  have roots : ((rec _ _ π).ρ Φ).charpoly.roots = ((V.ρ Φ).charpoly.map ι.toRingHom).roots := by
    rw [← charpoly_map]
    exact roots_congr (b := ι.toRingHom.mapMatrix.toMonoidHom.comp V.ρ) (fun g => (congrFun tr g).trans
      (((C.character v).2 V ⟨R, res, hV⟩ g).symm.trans (AddMonoidHom.map_trace ι _))) Φ
  rw [← roots]
  refine ⟨fun z => ⟨z.2.imp fun _ y => ⟨y.1, y.2.1⟩, (S.1 _ r π).2.2 b z Φ dg⟩, fun z => ?_⟩
  obtain ⟨b', z'⟩ := (S.1 _ r π).2.1 (sph.1 z.1)
  exact z.2 ▸ (S.1 _ r π).2.2 b' z' Φ dg ▸ z'

end SectionsAndComplements.Close.Gs
