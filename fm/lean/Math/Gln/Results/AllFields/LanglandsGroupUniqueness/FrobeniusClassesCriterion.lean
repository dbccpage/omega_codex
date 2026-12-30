import Gln.Results.AllFields.LanglandsGroupUniqueness.Steps
import Gln.Results.AllFields.LanglandsGroupUniqueness.InducedCharacterSeparation
import Gln.Results.AllFields.LanglandsGroupUniqueness.IdeleClassCriterion
import Gln.Results.AllFields.SatoTateIndependence.PairOfSystems
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Function
open GeneralLinearForms.Unique (Cpt IsUnitaryRepCharacter IsCharacterOn₂ Generic tr incl isCh_tr_rep isUnitaryCharacter_trace)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open scoped Classical Pointwise

namespace SectionsAndComplements.Close.Gr.Two.Tied
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open Lift (U)
open Transfer (Grp)
open Transfer.Global (mem)
open WeilForm (Weil IsTied inputs)

variable {𝒲 : Candidate} {D₀ D : Datum} {k K : Fld} [NumberField k] [NumberField K]

abbrev system {Γ : Cpt} (β : Gal k →ₜ* Γ) (D : Datum) : Sys (RamanujanSelberg.Pl k) Γ :=
  ⟨D, k, Joint.IsFrobenius, β.comp ⟨D.gal.subgroupComap (Gal k), ((WeilAux.gal_cont D).comp continuous_subtype_val).subtype_mk _⟩⟩

variable (k) in
theorem exists_pairs : ∃ (Γ : Cpt) (β : Gal k →ₜ* Γ), Generic Γ ∧ Injective β ∧ ∀ D D' : Datum, D.IsLanglands → D'.IsLanglands → IsPair (system β D) (system β D') := by
  obtain ⟨_, _, _, gen, -⟩ := s_generic k
  obtain ⟨J, lies⟩ := FunctorialLifts.exists_lies (RingEquiv.refl k)
  let β : Gal k →ₜ* AuxiliaryCompactGroup k := ⟨(FunctorialLifts.galOf lies).toMonoidHom, FunctorialLifts.continuous_galOf lies⟩
  have t (D) : Along (.refl k) (k.fixingSubgroupEquiv.symm.trans (FunctorialLifts.galOf lies)) (system β D).γ :=
    ⟨⟨J, lies, fun g z => FunctorialLifts.galOf_apply lies _ z⟩, fun z => congrArg (FunctorialLifts.galOf lies) (k.fixingSubgroupEquiv.symm_apply_apply _).symm⟩
  exact ⟨AuxiliaryCompactGroup k, β, gen, (FunctorialLifts.galOf lies).injective, fun D D' l l' => (s_system k D D' k k _ _ _ _ _ _ l l' (t D) (t D')).1⟩

theorem char_eq (l : D.IsLanglands) {f f' : Grp D k → ℂ} (c : IsUnitaryRepCharacter f) (c' : IsUnitaryRepCharacter f') (e : ∀ᶠ v in cofinite, ∀ z, Joint.IsFrobenius v z → f z = f' z) (z) : f z = f' z := by
  obtain ⟨Γ, β, -, -, P⟩ := exists_pairs k
  obtain ⟨d, r, rfl⟩ := c
  obtain ⟨d', r', rfl⟩ := c'
  let φ : (system β D).Z →ₜ* (CompactUnitaryGroup₂ d).prod (CompactUnitaryGroup₂ d') := r.prod r'
  exact eq_of_ae (φ := φ) (P D D l l).left (isCh_tr_rep ((ContinuousMonoidHom.fst (U d) (U d')).comp (incl _))) (isCh_tr_rep ((ContinuousMonoidHom.snd (U d) (U d')).comp (incl _))) e (Joint.toImage φ z)

omit [NumberField k] in
theorem exists_lin (W : 𝒲.IsWeil) (ξ : IdeleClass K →ₜ* Circle) : ∃ X : Weil 𝒲 k → ℂ, Lin ((Gal K).comap (𝒲.gal.toMonoidHom.comp (Subgroup.subtype _))) X ∧
    ∀ a : Weil 𝒲 k, 𝒲.gal a ∈ Gal K → X a = ξ (𝒲.artin (inc K) a)⁻¹ := by
  have A := W.abelian K (inc K)
  let H : Subgroup (Weil 𝒲 k) := (Gal K).comap (𝒲.gal.toMonoidHom.comp (Subgroup.subtype _))
  let f : H →* Circle := .mk' (fun a => ξ (𝒲.artin (inc K) a.1)⁻¹) fun a b => by
    rw [← map_mul, ← mul_inv]
    exact congrArg (fun c => ξ c⁻¹) (A.mul _ (WeilForm.Same.mem_sub a.2) _ (WeilForm.Same.mem_sub b.2))
  have c : Continuous f := ξ.continuous.comp (A.proper.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun a : H => WeilForm.Same.mem_sub a.2)).inv
  have := isUnitaryCharacter_trace ((Matrix.scalar (Fin 1)).toMonoidHom.comp (Circle.coeHom.comp f)) (continuous_matrix fun i j => (continuous_subtype_val.comp c).congr fun a => by
    rw [Subsingleton.elim i j]; exact (Matrix.diagonal_apply_eq (fun _ => (f a : ℂ)) j).symm) fun a => Matrix.ext fun i j => by
      rw [Subsingleton.elim i j]
      simpa using (Circle.coe_inv_eq_conj (f a)).symm
  refine ⟨_, lin_of (H := H) (e := fun a : Weil 𝒲 k => ξ (𝒲.artin (inc K) a.1)⁻¹) (K.fixingSubgroup_isOpen.preimage (𝒲.gal.continuous.comp continuous_subtype_val)) ?_ (congrArg Subtype.val (map_one f)),
    fun a m => ite_eq_left m⟩
  exact this.imp fun _ h => h.imp fun _ e => e.trans (funext fun a => Matrix.trace_fin_one _)

variable {w₀ : Grp D₀ k →* Weil 𝒲 k} {w : Grp D k →* Weil 𝒲 k}

theorem tied_value (t : IsTied D₀ w₀) (up : k ≤ K) {ξ : IdeleClass K →ₜ* Circle} {χ} (a : WeilForm.Agree ξ χ) {p x σ c} {z : Grp D₀ k} (m : σ ∈ WW K (D₀.prime p x)) (e : z = D₀.loc p x σ c) :
    (ξ (𝒲.artin (inc K) (w₀ z))⁻¹ : ℂ) = finiteParameterCharacter (isobaricOfHecke χ) (D₀.prime p x) σ c := by
  have mx := (WeilAux.prime_max D₀ p x).1
  obtain ⟨ι, i, q⟩ := t.fin p x
  rw [q ⟨σ, ((Ind.mem_sub up mx σ).1 m).1⟩ c z e]
  exact (congrArg (fun b => (ξ b : ℂ)) (i.artin (ptP K inferInstance _ mx) _ ⟨σ, m⟩ up rfl rfl)).trans ((WeilForm.s_values inputs).1 (ptP K inferInstance _ mx) ξ χ a ⟨σ, m⟩ c)

theorem value (W : 𝒲.IsWeil) (l₀ : D₀.IsLanglands) (l : D.IsLanglands) (t : IsTied D₀ w₀) (cw : Continuous w) (gal : ∀ z, 𝒲.gal (w z) = D.gal z)
    (h : ∀ f, IsUnitaryRepCharacter f → ∀ᶠ v in cofinite, ∀ z₀ z, Joint.IsFrobenius v z₀ → Joint.IsFrobenius v z → f (w₀ z₀) = f (w z))
    (up : k ≤ K) {ξ : IdeleClass K →ₜ* Circle} {χ} (a : WeilForm.Agree ξ χ) {R : D.Z → LocalLanglandsTheory.Mat 1} (r : D.IsRep (inc K) R) (cp : Compatible (isobaricOfHecke χ) D R) {z : Grp D k} (m : D.gal z ∈ Gal K) :
    (ξ (𝒲.artin (inc K) (w z))⁻¹ : ℂ) = (R z).trace := by
  have B := Pairs.base l
  have B₀ := Pairs.base l₀
  obtain ⟨X, lX, eX⟩ := exists_lin (k := k) W ξ
  let γ : Grp D k →* GQ := D.gal.comp (Subgroup.subtype _)
  have cγ : Continuous γ := B.weil.galCont.comp continuous_subtype_val
  have o : IsOpen (Gal K : Set GQ) := K.fixingSubgroup_isOpen
  have sub : Gal K ≤ Gal k := IntermediateField.fixingSubgroup_le up
  obtain ⟨ρ, cρ, eρ⟩ := Transfer.Global.exists_hom B r
  have lR := lin_of (H := (Gal K).comap γ) (e := fun z => (R z).trace) (o.preimage cγ)
    ⟨1, ⟨ρ.comp (.mk' (fun z => ⟨z.1.1, z.2⟩) fun _ _ => rfl), cρ.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩,
      funext fun z => congrArg Matrix.trace (eρ ⟨z.1.1, z.2⟩).symm⟩ ((congrArg Matrix.trace r.one).trans (Matrix.trace_fin_one _))
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ k.fixingSubgroup_isOpen).isCompact
  have : Finite (Emb k K) := Subgroup.quotient_finite_of_isOpen _ (o.preimage continuous_subtype_val)
  have := Fintype.ofFinite (Emb k K)
  have cos (g : Gal k) : ∃! s : Emb k K, (s.out : GQ)⁻¹ * g ∈ Gal K := by
    have i (s : Emb k K) : (s.out : GQ)⁻¹ * g ∈ Gal K ↔ s = QuotientGroup.mk g := by
      conv_rhs => rw [← s.out_eq']
      exact (QuotientGroup.eq (s := (Gal K).subgroupOf (Gal k)) (a := s.out) (b := g)).symm
    exact ⟨_, (i _).2 rfl, fun s => (i s).1⟩
  have lift (D : Datum) (g : Gal k) : ∃ z : Grp D k, D.gal z = g := (D.gal.subgroupComap_surjective _ D.onto g).imp fun _ => congrArg Subtype.val
  choose y hy using fun s : Emb k K => lift D s.out
  choose y₀ hy₀ using fun s : Emb k K => lift D₀ s.out
  have hy' (g) : ∃! s, (y s)⁻¹ * g ∈ (Gal K).comap γ := (existsUnique_congr fun s => by
    rw [Subgroup.mem_comap, map_mul, map_inv, show γ (y s) = _ from hy s]; rfl).2 (cos ⟨_, g.2⟩)
  let δ : Weil 𝒲 k →* GQ := 𝒲.gal.toMonoidHom.comp (Subgroup.subtype _)
  have hw (g) : ∃! s, (w (y s))⁻¹ * g ∈ (Gal K).comap δ := (existsUnique_congr fun s => by
    rw [Subgroup.mem_comap, map_mul, map_inv, show δ (w (y s)) = _ from (gal _).trans (hy s)]; rfl).2 (cos ⟨_, g.2⟩)
  refine (eX _ (gal z ▸ m)).symm.trans (Eq.trans (Lin.separate (Γ := ⟨GaussianFoundations.Motives.GalQ⟩) (GeneralLinearForms.Unique.t_generic _ GeneralLinearForms.Unique.t_kummer) γ cγ o (fun u n => lift D ⟨u, sub n⟩)
    (lX.comp w cw fun z => Iff.of_eq (congrArg (· ∈ Gal K) (gal z).symm)) lR hy' (fun ψ lψ g => ?_) m) (ite_eq_left m))
  have lY := lX.times (lψ.comp δ (𝒲.gal.continuous.comp continuous_subtype_val) fun _ => Iff.rfl)
  have I := lY.induce hw
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (char_eq l (I.comp ⟨w, cw⟩) ((lR.times (lψ.comp γ cγ fun _ => Iff.rfl)).induce hy') ((h _ I).mono fun v e z f => ?_) g)
  · rw [← show δ (w _) = γ _ from gal _, map_mul w, map_mul w, map_inv w]
    rfl
  obtain ⟨p, x, σ, c, wl, ez⟩ := id f
  have mx := (B.weil.max p x).1
  obtain ⟨p₀, x₀, P⟩ := B₀.weil.onto _ mx
  have mσ := ((((B.bridge k).2 D).2 p x mx _ σ _).1 wl).2.1
  have lg := Ind.loc_gal B₀ (P ▸ mσ : σ ∈ WW k (D₀.prime p₀ x₀)) c
  let z₀ : Grp D₀ k := ⟨_, (mem B₀ _).1 lg.2⟩
  refine (e z₀ z ⟨p₀, x₀, σ, c, ⟨P ▸ wl.1, wl.2.1, P ▸ wl.2.2⟩, rfl⟩ f).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
  have g₀ : δ (w₀ ((y₀ s)⁻¹ * z₀ * y₀ s)) = (D₀.gal (y₀ s))⁻¹ * σ * D₀.gal (y₀ s) := by
    rw [← lg.1, ← map_inv, ← map_mul, ← map_mul]
    exact t.gal _
  have g₁ : γ ((y s)⁻¹ * z * y s) = (D.gal (y s))⁻¹ * σ * D.gal (y s) := by
    rw [← (Ind.loc_gal B mσ c).1, ← ez, ← map_inv, ← map_mul, ← map_mul]
    rfl
  have yy : D₀.gal (y₀ s) = D.gal (y s) := (hy₀ s).trans (hy s).symm
  have cj := lY.conj (a := (w₀ (y₀ s))⁻¹ * w (y s)) (by
    rw [Subgroup.mem_comap, map_mul, map_inv, show δ (w (y s)) = _ from gal _, show δ (w₀ (y₀ s)) = _ from t.gal _, yy, inv_mul_cancel]
    exact one_mem _) (w₀ ((y₀ s)⁻¹ * z₀ * y₀ s))
  refine Eq.trans (congrArg (fun b => X b * ψ (δ b)) (by rw [map_mul w₀, map_mul w₀, map_inv w₀]; group)) (cj.trans ?_)
  have gg : δ (w₀ ((y₀ s)⁻¹ * z₀ * y₀ s)) = γ ((y s)⁻¹ * z * y s) := by rw [g₀, g₁, yy]
  rw [gg]
  by_cases n : γ ((y s)⁻¹ * z * y s) ∈ Gal K
  swap
  · rw [lψ.off _ n, mul_zero, mul_zero]
  have PP : D₀.prime p₀ (x₀ * y₀ s) = D.prime p (x * y s) := by rw [B₀.weil.move, B.weil.move, P, yy]
  have mK : (D.gal (y s))⁻¹ * σ * D.gal (y s) ∈ WW K (D.prime p (x * y s)) := by
    rw [B.weil.move]
    exact (Ind.mackey up mx (Ind.max_smul B.weil _ mx) (y s).2 σ).1.2 ⟨mσ, g₁ ▸ n⟩
  refine congrArg (· * _) ((eX _ (show δ _ ∈ _ from gg ▸ n)).trans ((tied_value t up a (by rw [PP, yy]; exact mK) (B₀.weil.conjugation₂ p₀ x₀ (y₀ s) σ c).symm).trans (.trans ?_ (ite_eq_left n).symm)))
  rw [PP, yy, ← cp.fin p _ c _ mK, B.weil.conjugation₂, ← ez]
  rfl

theorem isTied_of_frobenius_traces_eq (W : 𝒲.IsWeil) (l₀ : D₀.IsLanglands) (l : D.IsLanglands) (t : IsTied D₀ w₀) (cw : Continuous w) (gal : ∀ z, 𝒲.gal (w z) = D.gal z)
    (h : ∀ f, IsUnitaryRepCharacter f → ∀ᶠ v in cofinite, ∀ z₀ z, Joint.IsFrobenius v z₀ → Joint.IsFrobenius v z → f (w₀ z₀) = f (w z)) : IsTied D w := by
  have B := Pairs.base l
  have M := (inputs.global.2.2 D l k).localMaps
  have cl (K : Fld) [NumberField K] (z : Grp D k) (c : IdeleClass K) (up : k ≤ K) (m : D.H (inc K) z) (val : WeilForm.Values D z c) : (𝒲.artin (inc K) (w z))⁻¹ = c := by
    have sep {c c' : IdeleClass K} (h : ∀ ξ : IdeleClass K →ₜ* Circle, (ξ c : ℂ) = ξ c') : c = c' := GeneralLinearForms.WeilForms.WeilFormLifts.sep GeneralLinearForms.WeilForms.s_hecke h
    refine sep fun ξ => ?_
    obtain ⟨χ, -, a, -⟩ := WeilForm.exists_agree inputs ξ
    obtain ⟨R, r, cp⟩ : ∃ R : D.Z → LocalLanglandsTheory.Mat 1, D.IsRep (inc K) R ∧ Compatible (isobaricOfHecke χ) D R := ((localGlobal.2 D l).2.1 K).1 _ (Chars.unit_isobaricOfHecke a.1)
    exact (value W l₀ l t cw gal h up a r cp ((mem B _).1 m)).trans (val ξ χ _ R a cp)
  exact ⟨cw, gal, tied_fin (WeilForm.s_values inputs) B M cw gal cl (WeilForm.Same.eq W), tied_inf (WeilForm.s_values inputs) B M cw gal cl⟩

theorem _root_.SectionsAndComplements.Close.Gr.Two.frobeniusClasses_criterion : FrobeniusClassesCriterion := fun _ W _ _ l₀ l _ _ _ _ t cw gal h => isTied_of_frobenius_traces_eq W l₀ l t cw gal fun _ ⟨d, r, e⟩ => (h d r).mono fun _ q z₀ z f₀ f =>
  e ▸ (trace_eig _).trans ((congrArg Multiset.sum (q z₀ z f₀ f)).trans (trace_eig _).symm)

end SectionsAndComplements.Close.Gr.Two.Tied
