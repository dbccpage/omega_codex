import Gln.GaussianModel.SteinbergForms.Model.GenericLimit
import Gln.GaussianModel.SteinbergForms.Model.FaithfulPatterns
import Gln.GaussianModel.SteinbergForms.Model.ConstantExtension
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.Main
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Existence
import Gln.GaussianModel.SteinbergForms.ConstantLabels.Main
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.Main

noncomputable section

namespace SteinbergForms
open NumberField GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM Model
open RankTwoForms (IsPart)
open SteinbergRankThree (RankTest KeepsRanks)

variable [Datum]

def Model.embeddingAtChosenPlace : F →+* SteinbergRankThree.Half.Cl := (algebraMap ℚ_[ℓ] _).comp (embL 0)

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {T : O.Stretch} {𝒱 : Ultrafilter ℕ}

theorem TrueCover.Separates.mono {J J' : Set (NeutralPattern O)} (h : C.Separates J) (l : J ⊆ J') : C.Separates J' :=
  ⟨h.moves.imp fun _ => .imp_left (l ·), fun g r s k => h.global g r s fun p m => k p (l m)⟩

structure Model.IsLimitOfLamination (𝓜 : Model 𝔰) (𝔊 : GroundField T 𝒱) (X : Variety 𝔊.K 𝔾 Lam.Point) where
  Λ : Tower X
  obeys : Λ.Obeys
  γ : C.Z
  const : SitedFieldEmbedding E (FieldUltrapower (hyperfilter ℕ) 𝔊.K)
  reduces : 𝔰.Reduces 𝔊 γ const
  α : realFactor.R ≃ₜ* realFactor.R
  keeps : KeepsCosets realFactor.U α
  small : Λ.S.nhd ⊆ (𝔾c.twisted keeps).range
  emb : SitedFieldEmbedding 𝔰.Far Λ.Ω
  emb_const : emb.comp 𝔰.const = Λ.ext.emb.comp const
  comes : 𝓜.ComesFrom ((𝔾c.twisted keeps).var small Λ.v) emb

namespace Model.IsLimitOfLamination
variable {𝓜 : Model 𝔰} {𝔊 : GroundField T 𝒱} {X : Variety 𝔊.K 𝔾 Lam.Point} (τ : IsLimitOfLamination 𝓜 𝔊 X)

abbrev hom : OpenHom 𝔾c 𝔾 := 𝔾c.twisted τ.keeps

theorem subset : X.nhd ⊆ τ.hom.range := τ.Λ.like.nhd_eq ▸ τ.small
theorem like : 𝓜.S.Like (τ.hom.variety X τ.subset) := τ.comes.like.trans (τ.hom.variety_like _ _ τ.Λ.like)
theorem rules : (τ.hom.var τ.small τ.Λ.v).HasRules (Lam.rate / (m + 1)) := τ.obeys.rules _ _ (𝔾c.range_twisted _)

theorem hom_finite {g : LeafGroup} (h : realFactor.proj g = 1) : τ.hom g = LeafGroup.toTranslationGroup g := congrArg LeafGroup.toTranslationGroup (realFactor.extend_eq_self _ h)

end Model.IsLimitOfLamination

namespace Scope

theorem Placed.hasCoordinates {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction 𝔾 P] {S : Variety Ω 𝔾 P} {v : S.Var} (𝔓 : 𝔰.Placed v)
    {α : realFactor.R ≃ₜ* realFactor.R} {keeps : KeepsCosets realFactor.U α} (e : 𝔰.functions.Embedding (𝔓.var keeps) (.refl _))
    (h : ∀ i s, s.Pos → e.emb (𝔰.plain i s) = 𝔓.B i s) : 𝔰.functions.HasCoordinates (𝔓.var keeps) e.emb fun p h => 𝔰.plain (p, h) 1 := by
  have flow {t : Width} (p : t.Pos) (i) : 𝔰.functions.act (𝔰.functions.flow t) (𝔰.plain i 1) = 𝔰.plain i t := by simpa using 𝔰.flow_plain Width.pos_one p i
  refine ⟨fun p => ((𝔓.coordinates p).restrict _ _).congr fun i t q => by rw [flow q, h _ _ q],
    fun φ p i => (𝔰.exists_act_plain φ (p, i)).imp fun g => .imp fun h e => e.symm.trans (congrArg _ (flow φ.1.scale_pos _).symm),
    top_unique <| 𝔰.generates.ge.trans <| SubField.adjoin_le_adjoin fun q => ?_, fun p _ _ _ => 𝔓.generates keeps e h p _⟩
  obtain ⟨g, h, e⟩ := 𝔰.exists_plain q
  obtain ⟨φ, k, -⟩ := 𝔰.functions.exists_translate g
  rw [← e, ← flow (t := ![Real.exp q.2.2, Real.exp q.2.2 * modulus q.2.1.1])
    (Fin.forall_fin_two.2 ⟨Real.exp_pos q.2.2, mul_pos (Real.exp_pos q.2.2) (modulus_pos q.2.1.1)⟩), ← functions_translate, ← k, ← Action.mul_apply]
  exact SubField.sup_right (SubField.mem_iSup (_, q.1, h) (SubField.single_self _))

variable (𝔰 T 𝒱) in
theorem exists_model_tie (part : IsPart 𝔰.incl.range) (countable : 𝔰.patterns.Countable) (sep : C.Separates 𝔰.patterns) :
    ∃ s : Set (RankTest T.L), s.Countable ∧ ∀ 𝔊 : GroundField T 𝒱, KeepsRanks (fun X => 𝔊.point X) s → 𝔊.deep.num.comp baseFieldEmbedding₂ = embeddingAtChosenPlace →
      ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ X : Variety 𝔊.K 𝔾 Lam.Point, X.toFrames = ⟨Lam.frames 𝔊.K, b, V⟩ →
        ∃ 𝓜 : Model 𝔰, Nonempty (IsLimitOfLamination 𝓜 𝔊 X) := by
  obtain ⟨γ, -, -, mixed⟩ := C.exists_mixed
  obtain ⟨s, c, consts⟩ := 𝔰.exists_reduces T 𝒱 part γ
  choose t d values using SteinbergForms.exists_reduces T 𝒱 C
  refine ⟨s ∪ ⋃ p ∈ 𝔰.patterns, t p, c.union (countable.biUnion fun p _ => d p), fun 𝔊 kept num =>
    (eventually_obeys 𝔊.K).mono fun V h => h.mono fun b obeys X frames => ?_⟩
  obtain ⟨c, reduces⟩ := consts 𝔊 fun t m => kept t (.inl m)
  obtain ⟨z, vertex, -, u, -, -, 𝒟⟩ := Deform.exists_hasDeformations 𝔊.deep.num (RingHom.congr_fun num)
  obtain ⟨ζ, rel⟩ := (C.W.artin CM.Special.std.emb).surjective (u⁻¹ : Ideles.Idele _)
  obtain ⟨Λ⟩ : Nonempty (Tower X) := inferInstance
  replace obeys := obeys X frames Λ
  obtain ⟨𝔓, const⟩ := Λ.exists_placed congr(($frames).frames) (Λ.like.nhd_eq ▸ obeys.small) obeys.forms sep (𝒟 𝔊.K) vertex (CM.Special.idele_mem_fits _ u)
      (c.comp (𝔰.base (1, ζ))) fun i s pos g fit => by
    have f (s) : CM.Special.std.idele u * g * (label i.2 s).1 ∈ fits {column} := mul_mem (mul_mem (CM.Special.idele_mem_fits _ u) fit) ((i.2.2.1.dilate _).fits _)
    have e (j : ℕ) : CM.mixed O.W (dilate (.log (j + 1))) (CM.Special.std.idele u * g * (label i.2 s).1, (label i.2 s).2) =
        CM.family O.W {column} (CM.Special.std.idele u * g * (label i.2 (ratio j * s)).1) 1 1 (label i.2 (ratio j * s)).2 := by
      rw [CM.mixed, Commute.left_comm (Model.dilate_comm ..)]
      simp [label, ratio, Real.log_mul (Nat.cast_add_one_ne_zero j) (pos 1).ne', add_sub_assoc, Model.dilate_add, mul_assoc]
    have l := (mixed i.1 (_, (label i.2 s).2) (f s)).comp tendsto_log
    simp only [Function.comp_def, e] at l
    obtain ⟨R, r, on⟩ := i.1.1.exists_on
    have := HasLim.of_on r fun j : ℕ => on_val on (CM.family O.W {column} (CM.Special.std.idele u * g * (label i.2 (ratio j * s)).1) 1 1 (label i.2 (ratio j * s)).2)
    rw [show C.cmValue .std i.1 _ = 𝔰.incl (𝔰.base (1, ζ) (𝔰.value i.1 (g * (label i.2 s).1, (label i.2 s).2))) by
      simpa [mul_assoc] using (C.act_cmValue .std i.1 rel 0 (g * (label i.2 s).1) (label i.2 s).2).symm] at l
    exact (reduces _ _ (fun _ => (C.act_val _ (.inr ⟨rfl, rfl⟩) (f _) ..).1) l).trans (congrArg _ (funext fun j =>
      values i.1 𝔊 (fun t m => kept t (.inr (Set.mem_biUnion i.1.2 m))) _ (.inr rfl) _ (f _) _))
  obtain ⟨α, keeps, e, a, b⟩ := 𝔓.exists_embedding
  obtain ⟨𝓜, ⟨comes⟩⟩ := e.exists_framed (fun _ => rfl) (obeys.rules _ _ (𝔾c.range_twisted keeps)) (𝔓.hasCoordinates e b)
  exact ⟨𝓜, ⟨⟨Λ, obeys, _, _, Reduces.twist reduces ζ, α, keeps, _, e.emb, a.trans const, comes⟩⟩⟩

end Scope

variable (C) in
theorem TrueCover.exists_scope {K : SubField (LegField C.N)} (part : IsPart K) {J : Set (NeutralPattern O)} (c : J.Countable)
    (h : ∀ p ∈ J, p.AtLevel ∧ ∃ S : Set Site, S.Finite ∧ p.In (On S)) : ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (_ : IsRich E) (𝔰 : Scope C E),
      IsPart 𝔰.incl.range ∧ 𝔰.patterns.Countable ∧ C.Separates 𝔰.patterns ∧ (∀ p ∈ 𝔰.patterns, ∃ S : Set Site, S.Finite ∧ p.In (On S)) ∧
        K ≤ 𝔰.incl.range ∧ J ⊆ 𝔰.patterns := by
  obtain ⟨I, d, k, sep⟩ := C.exists_separates
  have all (p) (m : p ∈ J ∪ I) := m.elim (h p) (k p)
  obtain ⟨E, _, _, _, 𝔰, e, a, b⟩ := Scope.exists_small C (fun p m => (all p m).1) (c.union d) (fun p m => (all p m).2) part
  exact ⟨E, _, _, ‹_›, 𝔰, a, e ▸ ⟨c.union d, sep.mono Set.subset_union_right, fun p m => (all p m).2, b, Set.subset_union_left⟩⟩

variable (T) in
theorem Scope.exists_model (part : IsPart 𝔰.incl.range) (countable : 𝔰.patterns.Countable) (sep : C.Separates 𝔰.patterns) (free : (𝒱 : Filter ℕ) ≤ atTop)
    {s : Set (RankTest T.L)} (c : s.Countable) {Q : ∀ 𝔊 : GroundField T 𝒱, Frames 𝔊.K 𝔾 Lam.Point → Prop}
    (h : ∀ 𝔊 : GroundField T 𝒱, ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, Q 𝔊 ⟨Lam.frames 𝔊.K, b, V⟩) :
    ∃ (𝔊 : GroundField T 𝒱) (X : Variety 𝔊.K 𝔾 Lam.Point) (𝓜 : Model 𝔰), 𝔊.AbsoluteConstantsInExtension ∧ KeepsRanks (fun X => 𝔊.point X) s ∧ X.frames = Lam.frames 𝔊.K ∧
      X.Generates ∧ Q 𝔊 X.toFrames ∧ Nonempty (IsLimitOfLamination 𝓜 𝔊 X) := by
  obtain ⟨t, d, k⟩ := 𝔰.exists_model_tie T 𝒱 part countable sep
  obtain ⟨𝔊, join, kept, num⟩ := exists_joinable T free baseFieldEmbedding₂ embeddingAtChosenPlace (c.union d)
  obtain ⟨X, frames, -, gen, q, e⟩ := Lam.exists_variety 𝔊.K (Q := fun R => Q 𝔊 R ∧ ∀ X, X.toFrames = R → ∃ 𝓜 : Model 𝔰, Nonempty (IsLimitOfLamination 𝓜 𝔊 X))
    (((h 𝔊).and (k 𝔊 (fun t m => kept t (.inr m)) num)).mono fun _ h => h.1.and h.2)
  obtain ⟨𝓜, τ⟩ := e X rfl
  exact ⟨𝔊, X, 𝓜, join, fun t m => kept t (.inl m), frames, gen, q, τ⟩

variable (C) in
theorem TrueCover.exists_model : ∃ J h, C.Separates J ∧ Nonempty (Model (Scope.full C (J := J) h)) := by
  obtain ⟨E, _, _, _, 𝔰, part, c, sep, -⟩ := C.exists_scope (.single (ι := Unit) (Class.top _)) Set.countable_empty nofun
  obtain ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => O.L) (fun n => n.succPNat) Nat.hyperfilter_le_atTop fun _ => by positivity
  let T : O.Stretch := ⟨_, Nat.succPNat, (tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop, L, Λ⟩
  obtain ⟨_, _, 𝓜, -⟩ := 𝔰.exists_model T part c sep Nat.hyperfilter_le_atTop Set.countable_empty (Q := fun _ _ => True) (by simp)
  exact ⟨_, fun _ => 𝔰.level, sep, (Scope.IsConstantExtension₃.exists_model (𝔰 := 𝔰) (𝔱 := .full C fun _ => 𝔰.level)
    ⟨fun _ _ X _ => SitedFieldEmbedding.range_self (.id _) X, rfl⟩ 𝓜).nonempty⟩

end SteinbergForms
