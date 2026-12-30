import Gln.GaussianModel.SteinbergForms.Model.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Model.CoordinateTranslation
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.Main

noncomputable section

namespace SteinbergForms.Definite.Wang

open NumberField GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM Model
open RankTwoForms (IsPart)
open SteinbergRankThree (RankTest KeepsRanks)

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {T : O.Stretch} {𝒱 : Ultrafilter ℕ} {I : Type} [Finite I] {k : I → (Full D)ˣ}

def Respects {𝓜 : Model 𝔰} {𝔊 : GroundField T 𝒱} {X : Variety 𝔊.K 𝔾 Lam.Point} (τ : IsLimitOfLamination 𝓜 𝔊 X) (h : (Full D)ˣ) : Prop :=
  ∀ (φ : 𝔰.Sym) (u : ExtendedGroup), φ.1 = (1, h) → u.1 = Full.toAddr h → ∀ {ι : Type} [Finite ι] (A : 𝔰.Far.Sub ι), τ.emb (𝔰.act φ A) = τ.Λ.v.act (Gd.mk u) (τ.emb A)

theorem Coordinates.emb_act {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction 𝔾 P] {S : Variety Ω 𝔾 P} {v : S.Var} (𝔓 : 𝔰.Placed v)
    {α : realFactor.R ≃ₜ* realFactor.R} {keeps : KeepsCosets realFactor.U α} (e : 𝔰.functions.Embedding (𝔓.var keeps) (.refl _))
    (plain : ∀ i s, s.Pos → e.emb (𝔰.plain i s) = 𝔓.B i s) {κ} (turn : IsTurn κ)
    (turned : ∀ p (h h' : {h // Plain h ∧ modulus h = 1}) (s : Width), s.Pos → h'.1 = κ⁻¹ * h → v.act (address κ⁻¹)⁻¹ (𝔓.B (p, h) s) = 𝔓.B (p, h') s)
    (φ : 𝔰.Sym) (u : ExtendedGroup) (eq : φ.1 = (1, κ)) (val : u.1 = Full.toAddr κ) {ι : Type} [Finite ι] (A : 𝔰.Far.Sub ι) :
    e.emb (𝔰.act φ A) = v.act (Gd.mk u) (e.emb A) := by
  let f := 𝔾c.twisted keeps
  have mem ⦃ι : Type⦄ [Finite ι] (X : 𝔰.Far.Sub ι) : v.field (e.emb X) := (f.var_field _ v).le (e.mem X)
  have act (g : LeafGroup) (X : 𝔰.Far.Sub Unit) : e.emb (𝔰.translate g X) = v.act (LeafGroup.toTranslationGroup (realFactor.extend α g)) (e.emb X) :=
    (e.emb_translate g X).trans (f.var_act _ v g (mem X))
  refine 𝔰.ext (e.emb.comp (𝔰.act φ)) ((v.act (Gd.mk u)).after e.emb mem)
    (fun X => .trans (by simp [eq, Action.one_apply]) (v.act_const (Gd.mk u) (e.const_mem X)).symm) (fun q => ?_) A
  obtain ⟨g, h, s, pos, coord⟩ : ∃ (g : LeafGroup) (h : _) (s : Width), s.Pos ∧ 𝔰.translate g (𝔰.plain (q.1, h) s) = 𝔰.coord q :=
    let ⟨g, h, e⟩ := 𝔰.exists_plain q
    ⟨g, h, _, Fin.forall_fin_two.2 ⟨Real.exp_pos q.2.2, mul_pos (Real.exp_pos q.2.2) (modulus_pos q.2.1.1)⟩, e⟩
  have p := turn_plain (turn_inv turn)
  let h' : {h // Plain h ∧ modulus h = 1} := ⟨κ⁻¹ * h, ⟨mul_mem p.1 h.2.1.1, fun w =>
    let ⟨a, x⟩ := p.2 w; let ⟨b, y⟩ := h.2.1.2 w; ⟨a * b, by rw [Units.val_mul, map_mul, Pi.mul_apply, x, y, map_mul]⟩⟩,
    by rw [map_mul, turn_modulus (turn_inv turn), h.2.2, mul_one]⟩
  have step : 𝔰.act φ (𝔰.plain (q.1, h) s) = 𝔰.plain (q.1, h') s := 𝔰.emb.eq_iff.1 (by simp [Scope.plain, label, eq, h', Model.dilate_comm, mul_assoc])
  have comm (X : 𝔰.Far.Sub Unit) : 𝔰.act φ (𝔰.translate g X) = 𝔰.translate (LeafGroup.conj (Full.toAddr φ.1.2)⁻¹ g) (𝔰.act φ X) := 𝔰.functions.act_translate φ g X
  show e.emb (𝔰.act φ _) = v.act (Gd.mk u) (e.emb _)
  rw [← coord, comm, step, act, act, plain _ _ pos, plain _ _ pos, ← turned _ h h' s pos rfl, ← v.act.mul_apply _ _ (𝔓.mem _ pos),
    ← v.act.mul_apply _ _ (𝔓.mem _ pos), address_eq u⁻¹ (by simp [val]), eq, ← map_inv Full.toAddr, extend_conj p, ← Gd.conj_groupInclusion,
    show Full.toAddr κ⁻¹ = u⁻¹.1 by simp [val], Gd.conj_eq]
  simp [mul_assoc]

variable (𝔰 T 𝒱) in
theorem exists_model_respects (turns : ∀ i, IsTurn (k i)) (part : IsPart 𝔰.incl.range) (countable : 𝔰.patterns.Countable) (sep : C.Separates 𝔰.patterns) :
    ∃ s : Set (RankTest T.L), s.Countable ∧ ∀ 𝔊 : GroundField T 𝒱, KeepsRanks (fun X => 𝔊.point X) s → 𝔊.deep.num.comp baseFieldEmbedding₂ = embeddingAtChosenPlace →
      ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ X : Variety 𝔊.K 𝔾 Lam.Point, X.toFrames = ⟨Lam.frames 𝔊.K, b, V⟩ →
        ∃ (𝓜 : Model 𝔰) (τ : IsLimitOfLamination 𝓜 𝔊 X), ∀ i, Respects τ (k i) := by
  obtain ⟨γ, -, -, mixed⟩ := C.exists_mixed
  obtain ⟨s, c, consts⟩ := 𝔰.exists_reduces T 𝒱 part γ
  choose t d values using SteinbergForms.exists_reduces T 𝒱 C
  refine ⟨s ∪ ⋃ p ∈ 𝔰.patterns, t p, c.union (countable.biUnion fun p _ => d p), fun 𝔊 kept num =>
    (eventually_obeys 𝔊.K).mono fun V h => h.mono fun b obeys X frames => ?_⟩
  obtain ⟨c, reduces⟩ := consts 𝔊 fun t m => kept t (.inl m)
  obtain ⟨z, vertex, -, u, -, -, 𝒟⟩ := exists_hasTurns 𝔊.deep.num (RingHom.congr_fun num)
  obtain ⟨ζ, rel⟩ := (C.W.artin CM.Special.std.emb).surjective (u⁻¹ : Ideles.Idele _)
  obtain ⟨Λ⟩ : Nonempty (Tower X) := inferInstance
  replace obeys := obeys X frames Λ
  obtain ⟨𝔓, const, turned⟩ := Coordinates.exists_placed Λ congr(($frames).frames) (Λ.like.nhd_eq ▸ obeys.small) obeys.forms sep (𝒟 𝔊.K) vertex (CM.Special.idele_mem_fits _ u)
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
  exact ⟨𝓜, ⟨Λ, obeys, _, _, Scope.Reduces.twist reduces ζ, α, keeps, _, e.emb, a.trans const, comes⟩, fun i φ u eq val _ _ =>
    Coordinates.emb_act 𝔓 e b (turns i) (turned _ (Coordinates.turn_inv (turns i))) φ u eq val⟩

variable (𝔰 T) in
theorem exists_model (turns : ∀ i, IsTurn (k i)) (part : IsPart 𝔰.incl.range) (countable : 𝔰.patterns.Countable) (sep : C.Separates 𝔰.patterns)
    (free : (𝒱 : Filter ℕ) ≤ atTop) {s : Set (RankTest T.L)} (c : s.Countable) {Q : ∀ 𝔊 : GroundField T 𝒱, Frames 𝔊.K 𝔾 Lam.Point → Prop}
    (h : ∀ 𝔊 : GroundField T 𝒱, ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, Q 𝔊 ⟨Lam.frames 𝔊.K, b, V⟩) :
    ∃ (𝔊 : GroundField T 𝒱) (X : Variety 𝔊.K 𝔾 Lam.Point) (𝓜 : Model 𝔰), 𝔊.AbsoluteConstantsInExtension ∧ KeepsRanks (fun X => 𝔊.point X) s ∧ X.frames = Lam.frames 𝔊.K ∧
      X.Generates ∧ Q 𝔊 X.toFrames ∧ ∃ τ : IsLimitOfLamination 𝓜 𝔊 X, ∀ i, Respects τ (k i) := by
  obtain ⟨t, d, ties⟩ := exists_model_respects 𝔰 T 𝒱 turns part countable sep
  obtain ⟨𝔊, join, kept, num⟩ := exists_joinable T free baseFieldEmbedding₂ embeddingAtChosenPlace (c.union d)
  obtain ⟨X, frames, -, gen, q, e⟩ := Lam.exists_variety 𝔊.K
    (Q := fun R => Q 𝔊 R ∧ ∀ X, X.toFrames = R → ∃ (𝓜 : Model 𝔰) (τ : IsLimitOfLamination 𝓜 𝔊 X), ∀ i, Respects τ (k i))
    (((h 𝔊).and (ties 𝔊 (fun t m => kept t (.inr m)) num)).mono fun _ h => h.1.and h.2)
  obtain ⟨𝓜, τ⟩ := e X rfl
  exact ⟨𝔊, X, 𝓜, join, fun t m => kept t (.inl m), frames, gen, q, τ⟩

end SteinbergForms.Definite.Wang
