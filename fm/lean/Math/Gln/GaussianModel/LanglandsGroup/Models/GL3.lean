import Gln.GaussianModel.LanglandsGroup.Models.Isogeny
import Gln.GaussianModel.SteinbergRankThree.Congruence.SteinbergForms

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter SteinbergRankThree

variable {L : Lin} [World L]

def HasCongruence (Θ : Integers.Theta L) {F : Type} [Field F] [NumberField F] (α : Ideles.Place F → Fin 3 → ℂ) : Prop :=
  ∃ (_ : Sheaves L) (_ : Places L) (_ : Motives.HasReadings L) (div : Ideles.Place F → L.Div),
    RayClassTheory.HasNumberFields Θ ∧ (∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) ∧ CongruenceIn Θ div α

end LanglandsGroupTheory

namespace SteinbergRankThree.Join
open GaussianFoundations GaussianFoundations.Galois

open GaussianFoundations.Integers Maass Filter Constants.Small in
theorem _root_.LanglandsGroupTheory.Worlds.exists_start [Datum] {O : Origin} (theta : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) {k : SubField O.L} (l : k ≤ constants O.L)
    (p : RankTwoForms.IsPart k) : ∃ X : Start O, k ≤ X.𝔽.field := by
  obtain ⟨S⟩ : Nonempty O.Stretch := inferInstance
  obtain ⟨N, readers, arithmetic⟩ := ((O.hasLabels.eventually_nonempty_rational_readers S Nat.hyperfilter_le_atTop).and <| eventually_all.2 fun i : E →+* Motives.Qbar =>
    Constants.eventually_arithmetic (O.codes.factors i) O.codes.hasNumberFields fun _ => O.codes.ideleCode i).exists
  obtain ⟨𝔽, ⟨flat, lifts⟩, readers, readings, strong, le⟩ := ((frequently_lifts (RayClassTheory.primeDiv O.W (F := E)) theta).and_eventually <|
    readers.and <| (eventually_extensionsHaveReadings _).and <| (O.eventually_strong _).and (SmallField.eventually_ge p (l.trans N.2.act.constants_le))).exists
  obtain ⟨𝔊, r, -, readers⟩ := readers ∅ Set.countable_empty
  exact ⟨⟨S, _, _, 𝔽, 𝔊, r, readers _, flat, lifts (arithmetic _ _ (r.isTrue _)) (r.isTrue _) r.isEuler, readings, strong⟩, le⟩

open Frobenius Gauss.Primes in
theorem _root_.LanglandsGroupTheory.Worlds.congruence [Datum] {O} (X : Start O) {𝓜 : Model X.r.W X.𝔽.action} (fibred : 𝓜.Fibred) {f} (d : 𝓜.Descended f) :
    LanglandsGroupTheory.HasCopy (X.𝔽.field ⊓ Integers.constants O.L) d.L ∧ LanglandsGroupTheory.HasCongruence d.Θ f.α := by
  replace fibred := d.change.fibred d.act_base fibred
  have neutral {ι : Type} [Finite ι] {Y : X.𝔽.field.lin.Sub ι} (m : X.𝔽.marks Y) : Neutral (d.emb (d.base Y)) :=
    Full.neutral_of_act (d.mem _) fun z => by rw [d.act_emb, d.act_base, X.𝔽.action_of_marks _ m]
  let j := Constants.push X.𝔽.field.toLin (d.emb.comp d.base)
  have copy {ι : Type} [Finite ι] {Y : O.L.Sub ι} (m : X.𝔽.field Y) (n : Neutral Y) : Neutral (j Y) :=
    neutral (SubField.preimage_apply.2 ((SubField.incl_toLin m).symm ▸ ⟨m, n⟩))
  have readings := X.readings j copy
  have := (charZero_iff_part j).1 (charZero_of_wide O.W.rat)
  have all := Gauss.exhausts d.emb (fun _ _ => d.mem) (fun ι _ _ => have ⟨_, p, m⟩ := X.𝔽.marks_rich.packings ι; ⟨_, p.hom d.base.toHom, neutral m⟩)
    (fun z Y => (d.act_emb z Y).symm) d.euler.isLocal (d.arithmetic.isTrue (index_artin ..))
  refine ⟨⟨j.restrict inf_le_left, fun _ _ _ m => copy m.1 m.2⟩, _, _, readings, d.div, d.arithmetic.hasNumberFields, d.arithmetic.nonempty_code,
    congruenceIn d.arithmetic all d.algebraic.pos d.algebraic.τ fun _ p => ?_⟩
  exact (d.algebraic.eventually_near (Gauss.hasReductions fibred.ideals fibred.separated fibred.modelHasUniformTests₂ fun _ 𝓢 => ⟨(𝓢.v.whole 𝓢.field_eq).multiplicity⟩)
    all.large (Prime.tendsto_v all.large) p).mono fun x k z e => (Subtype.ext e : z = x.frob) ▸ k

open Isogeny in
theorem _root_.LanglandsGroupTheory.Worlds.reaches_congruence [Datum] {L : Lin} [World L] [Integers.Large L] (h : LanglandsGroupTheory.Equipped L) (f : SteinbergForm) :
    LanglandsGroupTheory.Reaches L fun _ _ Θ => LanglandsGroupTheory.HasCongruence Θ f.α := by
  obtain ⟨_⟩ := Tate.nonempty
  obtain ⟨O, inherits, theta, ⟨isogeny⟩⟩ := h.exists_isogeny Tate.parameter_eq
  refine inherits.reaches fun k l p => ?_
  obtain ⟨X, le⟩ := LanglandsGroupTheory.Worlds.exists_start theta l p
  obtain ⟨_, standard⟩ := (Isogeny.Over.nonempty_ground X.𝔊 isogeny).some.exists_standard fun _ => divisible_groundConstants
  obtain ⟨𝓜, fibred, ⟨laminated⟩⟩ := X.exists_model
  obtain ⟨d⟩ := 𝓜.descended X.flat X.strong X.lifts laminated standard f
  obtain ⟨copy, c⟩ := LanglandsGroupTheory.Worlds.congruence X fibred d
  exact ⟨d.L, _, d.large, d.Θ, copy.mono (le_inf le l), c⟩

end SteinbergRankThree.Join

namespace LanglandsGroupTheory
open GaussianFoundations NumberField

theorem Equipped.reaches_congruence {L : Lin} [World L] [Integers.Large L] (h : Equipped L) {E D : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [IsGalois ℚ E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] (nine : Module.finrank E D = 9) {f : SteinbergRankThree.Statement.Eigenform E D} {v}
    (r : SteinbergRankThree.Statement.IsRational v) (st : f.Steinberg v) : Reaches L fun _ _ Θ => HasCongruence Θ f.α := by
  obtain ⟨ℓ, _, e, m, a, b⟩ := SteinbergRankThree.exists_datum nine r st.choose
  let : SteinbergRankThree.Datum := { E, D, finrank_D := nine, ℓ, lam := v, embL := e, norm_embL := a, matL := m, matL_algebraMap := b }
  obtain ⟨F, t, e⟩ := SteinbergRankThree.Statement.Eigenform.exists_form f st
  rw [funext₂ e]
  exact (Worlds.reaches_congruence h F).mono fun _ _ _ _ ⟨_, _, readings, div, fields, codes, c⟩ => ⟨_, _, readings, div, fields, codes, c.twist t⟩

end LanglandsGroupTheory
