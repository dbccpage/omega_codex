import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisRepresentations
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.NumberFieldComparison
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Main
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.WeightMonodromy
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure

set_option autoImplicit false

open NumberField IsDedekindDomain ComplexEmbedding

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence (LF lf LocalFieldModel)
open LocalCorrespondence.LF (deg)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)

namespace Words

theorem iso_trans {x : LF} {E : Type} [Field E] {n : ℕ} {U V W : WeilDeligne x E n} :
    U.IsoOver (.id _) V (.id _) → V.IsoOver (.id _) W (.id _) → U.IsoOver (.id _) W (.id _) := fun ⟨X, a, b⟩ ⟨Y, c, d⟩ =>
  ⟨Y * X, by rw [Units.val_mul, ← mul_assoc, c, mul_assoc, a, mul_assoc], fun w => by rw [Units.val_mul, ← mul_assoc, d, mul_assoc, b, mul_assoc]⟩

theorem exists_model (F : Type) [Field F] [NumberField F] : ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* F) :=
  have e := (IsAlgClosed.lift : F →ₐ[ℚ] Qb).equivFieldRange.toRingEquiv
  ⟨_, .of_ringEquiv _ _ e, ⟨e.symm⟩⟩

theorem deRham_move {K F : Type} [Field K] [Field F] {σ : K ≃+* F} {θ} {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    (t : Model.IsTransport σ θ) (h : FontaineMazurTheory.IsDeRham ρ) : FontaineMazurTheory.IsDeRham (ρ.comp θ.toMonoidHom) := fun e => by
  obtain ⟨J, -, c⟩ := t
  refine top_unique ((h (e.comp J.symm.toRingHom)).ge.trans (Submodule.span_mono fun d hd g s φ a b => hd g (θ s) φ (fun x => ?_) b))
  obtain ⟨x, rfl⟩ := J.surjective x
  show e (J.symm _) = g (e (J.symm _))
  rw [c, J.symm_apply_apply, J.symm_apply_apply, a]

variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {ℓ r : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} {v : HeightOneSpectrum (𝓞 F)}
  {R : Gal((lf v).Kb/(lf v).K) →* GL (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligne (lf v) (PadicAlgCl ℓ) r}

theorem continuous_chart (t : Field.IsChart σ θ) (cont : Continuous ρ) : Continuous (ρ.comp θ.toMonoidHom) :=
  (((Field.st_galois F k σ).2.2.2.2 θ t).2.2 ℓ r ρ).1.1 cont

theorem deRham_chart (t : Field.IsChart σ θ) (cont : Continuous ρ) :
    FontaineMazurTheory.IsDeRham ρ ↔ ∀ e, Ring.IsDeRham (Ring.completion k e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep (ρ.comp θ.toMonoidHom) e) := by
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have t' := ((Field.st_galois F k σ).2.2.2.2 θ t).1 c
  refine Iff.trans ⟨deRham_move t', fun h => ?_⟩ ((Ring.wordsAgree k ℓ r _ (continuous_chart t cont)).1 c)
  exact Model.comp_symm (θ := c.autCongr.symm.trans θ) (ρ := ρ) ▸ deRham_move t'.symm h

theorem flat (fl : St_flat) {M : LocalFieldModel (lf v)} {y : WeilDeligneTheory.Pt} (hM : M.pt = y) :
    (∀ V : WeilDeligne (lf v) (PadicAlgCl ℓ) r, ∃ U, AgreesOnModel (y := y) M V U) ∧ ∀ U, ∃ V : WeilDeligne (lf v) (PadicAlgCl ℓ) r, AgreesOnModel (y := y) M V U :=
  (Etale.nonempty_ringEquiv ℓ).elim fun ι => (fl _ M y hM).2.2.2.2 _ ι.toRingHom r

theorem frame (fr : St_frame) (h : IsRestriction ρ v R) : ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F) (θ : _) (M : LocalFieldModel (lf v)),
    Field.IsChart σ θ ∧ M.pt = WeilDeligneTheory.ptV k (plE σ v) ∧ Along M R (ρ.comp θ.toMonoidHom) := by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F
  obtain ⟨⟨M, hM, e⟩, all⟩ := (fr F ℓ r ρ v).2.2 k σ
  obtain ⟨θ, t, al⟩ := (all M hM e).1 R h
  exact ⟨k, inferInstance, σ, θ, M, t, hM, al⟩

variable (fl : St_flat) (gr : St_grothendieck) (rd : ReadingExistence) (cg : St_congr) (fo : St_fontaine)
include fl gr rd cg fo

theorem weilDeligne_agrees_on_model {M : LocalFieldModel (lf v)} (hM : M.pt = WeilDeligneTheory.ptV k (plE σ v)) {S : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (al : Along M R S) (cont : Continuous S) {U}
    (e : AgreesOnModel (y := WeilDeligneTheory.ptV k (plE σ v)) M V U) : IsWeilDeligne R V ↔ ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne S (plE σ v) U := by
  have mem := Field.Galois.natCast_mem_plE σ v ℓ
  have f (b K R' h) := (fo fl rd cg _ M k _ hM ℓ r R S al cont b K R' h).2.2.1 V U e
  refine or_congr (and_congr mem.not.symm ((gr _ M k _ hM ℓ r R S al).1 V U e)) ⟨fun ⟨m, b, K, R', h, g⟩ => ⟨mem.2 m, (f b K R' h).1 g⟩, fun ⟨m, g⟩ => ?_⟩
  obtain ⟨b, K, R', h⟩ := (rd _ ℓ r R).1 (mem.1 m)
  exact ⟨mem.1 m, b, K, R', h, (f b K R' h).2 g⟩

variable (fr : St_frame) (cont : Continuous ρ) (res : IsRestriction ρ v R)
include fr cont res

omit fl rd cg fo in
theorem away (n : (ℓ : 𝓞 F) ∉ v.asIdeal) : (∃ V, IsGrothendieck R V) ∧ ∀ V V', IsGrothendieck R V → IsGrothendieck R V' → V.IsoOver (.id _) V' (.id _) := by
  obtain ⟨k, _, σ, θ, M, t, hM, al⟩ := frame fr res
  exact (gr _ M k _ hM ℓ r R _ al).2 (continuous_chart t cont) (mt (Field.Galois.natCast_mem_plE σ v ℓ).1 n)

omit gr in
theorem above {b K R'} (h : IsLocalGaloisReading R b K R') : Ring.IsRep K R' ∧ (FontaineMazurTheory.IsDeRham ρ → Ring.IsDeRham K R') ∧ (Ring.IsDeRham K R' ↔ ∃ V, IsFontaine R V) ∧
    (∀ V, IsFontaine R V ↔ IsFontaineAlong V b K R') ∧ ∀ V, IsFontaine R V → (∀ V', IsFontaine R V' → V.IsoOver (.id _) V' (.id _)) ∧
      (Ring.IsSemistable K R' ↔ ∀ s, deg s = 0 → V.ρ s = 1) ∧ (Ring.IsCrystalline K R' ↔ Ring.IsSemistable K R' ∧ V.N = 0) := by
  obtain ⟨k, _, σ, θ, M, t, hM, al⟩ := frame fr res
  have f := fo fl rd cg _ M k _ hM ℓ r R _ al (continuous_chart t cont)
  obtain ⟨rep, eq, iff, dR, all⟩ := f b K R' h
  have same (V) : IsFontaine R V ↔ IsFontaineAlong V b K R' := ⟨fun ⟨b₁, K₁, R₁, h₁, g⟩ =>
    ((flat fl hM).1 V).elim fun U e => (iff V U e).2 (((f b₁ K₁ R₁ h₁).2.2.1 V U e).1 g), fun g => ⟨b, K, R', h, g⟩⟩
  refine ⟨rep, fun d => ?_, dR.trans (exists_congr fun V => (same V).symm), same, fun V g => ?_⟩
  · obtain rfl := (((rd _ ℓ r R).2 b K R' h).2.2 M _ hM).2
    rw [Ring.IsDeRham, ((cg ℓ r _ _ R').1 eq).2.1]
    exact (deRham_chart t cont).1 d _
  · exact (all V ((same V).1 g)).imp_left fun u V' g' => u V' ((same V').1 g')

omit gr in
theorem move (cj : St_conj) : IsWeilDeligneAt ρ v V → ∃ V₁, IsWeilDeligne R V₁ ∧ V.IsoOver (.id _) V₁ (.id _) := fun ⟨R₀, h, wd⟩ =>
  (((fr F ℓ r ρ v).2.1.2 R₀ h).2 R res).elim fun T e => cj cg _ ℓ r R₀ R T V e (fun _ _ _ k => (above fl rd cg fo fr cont h k).1) wd

omit res in
theorem unique (cj : St_conj) {V'} (h : IsWeilDeligneAt ρ v V) : IsWeilDeligneAt ρ v V' → V.IsoOver (.id _) V' (.id _) := fun ⟨R, res, wd⟩ => by
  obtain ⟨V₁, wd₁, i⟩ := move fl rd cg fo fr cont res cj h
  refine iso_trans i ?_
  obtain ⟨n, g⟩ | ⟨m, b, K, R', h, g⟩ := wd
  · exact (away gr fr cont res n).2 _ _ (wd₁.resolve_right fun k => n k.1).2 g
  · exact ((above fl rd cg fo fr cont res h).2.2.2.2 _ (wd₁.resolve_left fun k => k.1 m).2).1 _ ⟨b, K, R', h, g⟩

omit gr in
theorem places (ia : St_inertia) (wd : IsWeilDeligne R V) :
    (IsSemistable R ↔ ∀ s, deg s = 0 → V.ρ s = 1) ∧ (IsUnramifiedOrCrystalline R ↔ IsSemistable R ∧ V.N = 0) := by
  obtain ⟨n, g⟩ | ⟨m, g⟩ := wd
  · obtain ⟨a, b⟩ := (ia fl _).2.2 ℓ r R V g
    have s : IsSemistable R ↔ ∀ s, deg s = 0 → V.ρ s = 1 := ⟨fun h => a.1 (h.1 n), fun h => ⟨fun _ => a.2 h, fun m => absurd m n⟩⟩
    exact ⟨s, fun h => (b.1 (h.1 n)).imp_left s.2, fun h => ⟨fun _ => b.2 (h.imp_left s.1), fun m => absurd m n⟩⟩
  · have f (b K R' h) := ((above fl rd cg fo fr cont res (b := b) (K := K) (R' := R') h).2.2.2.2 V g).2
    obtain ⟨b, K, R', h, -⟩ := g
    have s : IsSemistable R ↔ ∀ s, deg s = 0 → V.ρ s = 1 :=
      ⟨fun k => (f b K R' h).1.1 (k.2 m b K R' h), fun k => ⟨fun n => absurd m n, fun _ b K R' h => (f b K R' h).1.2 k⟩⟩
    exact ⟨s, fun k => ((f b K R' h).2.1 (k.2 m b K R' h)).imp_left fun a => s.2 ((f b K R' h).1.1 a),
      fun k => ⟨fun n => absurd m n, fun _ b K R' h => (f b K R' h).2.2 ⟨k.1.2 m b K R' h, k.2⟩⟩⟩

omit res in
theorem models (cj : St_conj) (t : Field.IsChart σ θ) :
    ((∃ V, IsWeilDeligneAt ρ v V) ↔ ∃ U, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp θ.toMonoidHom) (plE σ v) U) ∧
    ∀ (M : LocalFieldModel (lf v)) V U, M.pt = WeilDeligneTheory.ptV k (plE σ v) → WeilDeligneDictionary.Ext' σ M → IsWeilDeligneAt ρ v V → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp θ.toMonoidHom) (plE σ v) U →
      ∃ X : GL (Fin r) (PadicAlgCl ℓ), U.N * X.val = X.val * V.N ∧ ∀ w w', w'.val = (M.θ w).val → U.ρ w' * X.val = X.val * V.ρ w := by
  obtain ⟨⟨M, hM, x⟩, all⟩ := (fr F ℓ r ρ v).2.2 k σ
  have back (M hM x U) (h : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp θ.toMonoidHom) (plE σ v) U) : ∃ V, IsWeilDeligneAt ρ v V ∧ AgreesOnModel (y := WeilDeligneTheory.ptV k (plE σ v)) M V U :=
    ((all M hM x).2 θ t).elim fun R ⟨res, al⟩ => ((flat fl hM).2 U).imp fun V e => ⟨⟨R, res, (weilDeligne_agrees_on_model fl gr rd cg fo hM al (continuous_chart t cont) e).2 h⟩, e⟩
  refine ⟨⟨fun ⟨V, h⟩ => ?_, fun ⟨U, h⟩ => (back M hM x U h).imp fun _ => And.left⟩, fun M V U hM x h k => ?_⟩
  · obtain ⟨R, res, al⟩ := (all M hM x).2 θ t
    obtain ⟨V₁, wd, -⟩ := move fl rd cg fo fr cont res cj h
    exact ((flat fl hM).1 V₁).imp fun U e => (weilDeligne_agrees_on_model fl gr rd cg fo hM al (continuous_chart t cont) e).1 wd
  · obtain ⟨V₁, h₁, a, b⟩ := back M hM x U k
    obtain ⟨X, c, d⟩ := unique fl gr rd cg fo fr cont cj h h₁
    exact ⟨X, a ▸ c, fun w w' e => b w w' e ▸ d w⟩

omit res in
theorem deRham (cj : St_conj) : FontaineMazurTheory.IsDeRham ρ ↔ ∀ v, ∃ V, IsWeilDeligneAt ρ v V := by
  refine ⟨fun d v => ?_, fun h => ?_⟩
  · obtain ⟨R, res⟩ := (fr F ℓ r ρ v).2.1.1
    by_cases m : (ℓ : 𝓞 F) ∈ v.asIdeal
    · obtain ⟨b, K, R', k⟩ := (rd _ ℓ r R).1 m
      obtain ⟨-, a, b, -⟩ := above fl rd cg fo fr cont res k
      exact (b.1 (a d)).imp fun V g => ⟨R, res, .inr ⟨m, g⟩⟩
    · exact (away gr fr cont res m).1.imp fun V g => ⟨R, res, .inl ⟨m, g⟩⟩
  · obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F
    obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
    exact (deRham_chart t cont).2 fun e => ((Ring.Weight.along Ring.rings Ring.functors Ring.wordsAgree (continuous_chart t cont) (C := fun _ _ _ => True)
      (fun _ _ _ _ => id) ((plE σ).surjective.forall.2 fun v => ⟨(models fl gr rd cg fo fr cont cj t).1.1 (h v), fun _ _ _ _ => trivial⟩)).2 e).2.1

end Words

open _root_.MainClauses.ArithmeticGeometry.Place.Words in
theorem st_words : St_words := fun fl gr fr rd cg cj fo ia F _ _ => by
  refine ⟨fun v => ?_, fun τ h => ?_, fun ℓ _ => ⟨fun ι τ => ⟨ι.symm.toRingHom.comp (lift _ τ), RingHom.ext fun a =>
    (ι.apply_symm_apply _).trans (lift_algebraMap_apply _ τ a)⟩, fun r ρ cont => ?_⟩⟩
  · obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F
    obtain ⟨M, hM, -⟩ := ((fr F 2 0 1 v).2.2 k σ).1
    obtain ⟨weil, d, -⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV k (plE σ v))
    obtain ⟨onto, -, deg, -⟩ := fl _ M _ hM
    exact (onto ⟨_, weil⟩).imp fun w e => (deg w).1.symm.trans ((congrArg _ e.symm).trans d)
  · obtain ⟨c, e⟩ := exists_comp_symm_eq_of_comp_eq (k := F) (lift (AlgebraicClosure F) τ) (conjugate (lift _ τ))
      (by rw [conjugate_comp, lift_comp_algebraMap, isReal_iff.1 h])
    exact ⟨_, c.symm, ⟨_, ArchimedeanWeilGroup.WeilGroupStructure.j_mem τ h⟩, lift_comp_algebraMap _ τ, e.symm, rfl⟩
  · exact {
      restriction v := (fr F ℓ r ρ v).2.1.imp_right fun a R h => (a R h).imp_left (· cont)
      away v R res n := (away gr fr cont res n).1
      above v R res m := ⟨(rd _ ℓ r R).1 m, fun b K R' h => (above fl rd cg fo fr cont res h).imp_right fun a => a.2.imp_right And.left⟩
      deRham := deRham fl gr rd cg fo fr cont cj
      unique v V V' := unique fl gr rd cg fo fr cont cj
      places v R V res := places fl rd cg fo fr cont res ia
      weights e K R' h d := ((Ring.everyField Ring.base Ring.st_basis Ring.periodRingsComparison_holds Ring.functors F ℓ r ρ cont).2.2.2.2.2 e K R' h d).1
      models k _ σ θ v := models fl gr rd cg fo fr cont cj }

end MainClauses.ArithmeticGeometry.Place
