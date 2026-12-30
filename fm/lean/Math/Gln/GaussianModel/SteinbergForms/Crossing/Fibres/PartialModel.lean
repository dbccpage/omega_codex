import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.AnnulusExtension
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.FreeCompositum
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.FieldTower
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.MapToModel.DenseOrbit

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology MeasureTheory Lin.Sub SteinbergForms.Filling Crossing Crossing.Fibres SteinbergForms.Base
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : SteinbergForms.Legs.Tower C.N}
  {q : Quot C} {ι : Type} [Finite ι] {R U : Set Site} {ε : ℝ}

theorem exists_base [𝓜₀.S.Smooth] [𝓜₀.S.Generating] (dense : ∃ᶠ x in 𝓜₀.S.generic, ∃ g : 𝔾c, g • 𝓜₀.v.pt = x) (_ : 𝔰.HasRationalSpecialPoints) (P : T.Part)
    (le : (T.legs.emb.comp 𝔰.incl).range ≤ P.field) : ∃ (Fn : Lin) (_ : Tensor Fn) (_ : Complete Fn) (_ : IsRich Fn) (𝓕 : Functions 𝔾c 𝔰.Sym P.field.lin Fn) (𝓜 : 𝓕.Framed)
      (X : Base 𝓜₀ 𝓜 T), X.L = P.larger le ∧ X.u = P.field.incl := by
  obtain ⟨Fn, _, _, _, 𝓕, 𝓜, ⟨e⟩⟩ := 𝓜₀.exists_extends (P.larger le)
  exact ⟨Fn, _, _, ‹_›, 𝓕, 𝓜, {
    L := _, ext := e, u := P.field.incl, onto := Function.surjective_id, part := P.isPart_top, smooth := e.like.smooth, generating := e.like.generating, dense := e.dense dense
    hasSpecialPoints := ‹_›
    old := P.exists_subfield_top_le_fieldPart
    comm := SitedFieldEmbedding.ext (by simp)
    base s := ⟨T.sym s.1.1, SitedFieldEmbedding.ext fun _ _ => P.incl_action _, SitedFieldEmbedding.ext fun _ _ => T.sym_const _, T.sym_second_embedding_eq_act _⟩ }, rfl, rfl⟩

namespace Base
variable (X : Base 𝓜₀ 𝓜 T)

theorem u_base {s} (one : (X.L.proj s).1.1.1 = 1) (B : E'.Sub ι) : X.u (𝓕.base s B) = T.second.act (X.L.proj s).1.1.2 (X.u B) := by
  obtain ⟨g, e, c, o⟩ := X.base s
  obtain rfl : g = T.second.act _ := emb_ext T.second (fun _ _ B => congr($c B).trans (by simp [one, Action.one_apply])) fun _ _ _ m => (o m).trans (T.second.act_original _ m).symm
  rw [X.ext.base_eq]; exact congr($e B)

theorem act_coord (s c) : 𝓕.act s (X.ext.emb (𝔰.coord c)) = X.ext.emb (𝔰.coord (relabel (X.L.proj s) c)) :=
  (X.ext.emb_act ..).symm.trans (congrArg _ (𝔰.act_coord ..))

theorem adjoin_coord : 𝓕.const.range.adjoin (X.ext.emb <| 𝔰.coord ·) = ⊤ := top_unique <| X.ext.range_sup_range.ge.trans <| sup_le (SubField.le_adjoin ..) <|
  (SitedFieldEmbedding.range_le _).2 fun _ _ _ => (𝔰.generates ▸ SubField.adjoin_le.2 ⟨𝔰.const.range_le.2 fun _ _ B =>
    SubField.le_adjoin 𝓕.const.range _ (𝓕.const.range_apply.2 ⟨_, (X.ext.emb_const B).symm⟩), fun c => SubField.adjoin_self (A := (X.ext.emb <| 𝔰.coord ·)) _ c⟩ :
      ⊤ ≤ (𝓕.const.range.adjoin (X.ext.emb <| 𝔰.coord ·)).preimage X.ext.emb) trivial

theorem exists_mixes (q) {J : Type} [Fintype J] {A : J → Fn.Sub Unit} (u : U.Countable) (r : R.Countable) (clear : ∀ j, On Rᶜ (A j)) (p : 0 < ε) :
    ∃ (α : Type) (_ : Fintype α) (Q : Partition T.K α) (τ : α → C.Z), Q.In (On Uᶜ) ∧ (∀ k, q.f (τ k) = 1 ∧ ((1, τ k), 1) ∈ 𝔰.Sym) ∧
      ∀ {t : α → Φ} {s}, (∀ k, (X.L.proj (t k)).1 = ((1, τ k), 1)) → (X.L.proj s).1.1.1 = 1 → ∀ [SteinbergRankThree.Datum] {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
        {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {b} {φ : ∀ i, (Y i).Pt → SitedFieldEmbedding Fn (K i)}, Link q R 𝒜 b (φ · · <| X.ext.emb <| 𝔰.coord ·) →
          (∀ i y, (φ i y).comp 𝓕.const = (b i).comp X.u) → ∀ j,
            𝒜.Meets (fun i y => (Q.image ((b i).comp (T.second.act (X.L.proj s).1.1.2)).toEmb).mix fun k => φ i y (𝓕.act s (𝓕.act (t k) (A j)))) ε := by
  obtain ⟨α, _, Q, τ, e, off, inert, low, h⟩ := exists_mix q X.adjoin_coord X.u u r clear (half_pos p)
  refine ⟨α, _, Q, τ, off, inert, fun {t s} proj one _ K _ _ Y 𝒜 b φ link const j => ?_⟩
  obtain ⟨m, V, v, d, o⟩ := low j
  replace link := link.twist _ one
  have lim (i k) : HasLim (φ i · (𝓕.act s (𝓕.act (t k) (A j)))) := let ⟨_, c, o⟩ := exists_on (𝓕.act s (𝓕.act (t k) (A j))); .of_on c fun _ => SitedFieldEmbedding.on _ o
  have lim' (i) (Q : Partition (K i) α) : HasLim fun y => Q.mix fun k => φ i y (𝓕.act s (𝓕.act (t k) (A j))) := by unfold Partition.mix; infer_instance
  rw [← add_halves ε]
  refine link.meets m v d o (half_pos p) (fun i => (h (link.generic i)).mono fun y h =>
    h (fun k => (φ i y).comp (.comp (𝓕.act s) (𝓕.act (t k)))) (fun k => SitedFieldEmbedding.ext fun _ _ B => ?_) (fun k c => ?_) j)
  · simp only [SitedFieldEmbedding.comp_apply, 𝓕.act_const]
    refine congr($(const i y) _).trans ?_
    rw [SitedFieldEmbedding.comp_apply, X.u_base one, X.u_base (by rw [proj]), proj]
  · simp [X.act_coord, relabel, proj, show (⟨1, _⟩ : CM.units) = 1 from rfl]

end Base

variable [SteinbergRankThree.Datum] {S : O.Stretch} {𝒲 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒲} {G : AtPrime T q 𝔊} {γ : C.Z} {j : ℕ}

section
variable {P : Sheets.Power 𝔊.K (hyperfilter ℕ)} {F F' : Sheets.Fibre P} {b : (G.below γ).Inner F} {σ : 𝔰.Sym}

variable (𝔰 G j) in
def hecke : 𝔰.Sym := ⟨_, 𝔰.pair_mem (G.artin_conj (one_mem _) j) (inv_mem (pow_mem (gl_mem_units _ _) j))⟩

theorem over_shift (𝓜₀ : Model 𝔰) {i : SitedFieldEmbedding E E'} {a : SitedFieldEmbedding E' Fn} {β u} (free : IsFree i 𝔰.const a β) (gen : a.range ⊔ β.range = ⊤)
    (e : SitedFieldEmbedding.comp u i = T.legs.emb.comp 𝔰.incl) (h : σ.1.1 = (γ⁻¹, γ⁻¹)) (j) :
    𝔰.Over (G.below γ) γ⁻¹ a (β.comp (𝔰.act (hecke 𝔰 G j * σ))) (.comp (T.second.act ((γ * G.z * γ⁻¹) ^ j)) u) :=
  ⟨⟨𝓜₀⟩, top_unique (gen.ge.trans (sup_le_sup_left (le_range_act ..) _)), _, isFree_act free _, SitedFieldEmbedding.ext fun κ _ X => by
    have (X : E.Sub κ) : u (i X) = _ := congr($e X)
    simp only [SitedFieldEmbedding.comp_apply, this, act_legs, AtPrime.below_legs, Legs.actEmb_apply, ← 𝔰.incl_base, ← Action.mul_apply, conj_pow]; simp [h, hecke, mul_assoc]⟩

theorem exists_shifted (e : F'.pt = (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ j • F.pt) (c) : ∃ d, 𝔰.act (hecke 𝔰 G j) (𝔰.coord d) = 𝔰.coord c ∧
    ∀ k z, 𝔰.values k (G.c.fixed P.V 0 F.pt z) d = 𝔰.values k (G.c.fixed P.V 0 F'.pt z) c :=
  ⟨(c.1, ⟨offset G.c.𝔭 j, inv_mem (pow_mem (gl_mem_units _ _) j)⟩ * c.2.1, c.2.2), by simp [hecke], fun _ _ => by simp only [Scope.values, fixed_smul G.c e]; rfl⟩

variable (h : G.Anchor 𝔰 γ b) (e : F'.pt = (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ j • F.pt) (diag : σ.1.1 = (γ⁻¹, γ⁻¹))
include h e diag

theorem Base.ae_takes [IsRich E'] [IsRich Fn] (X : Base 𝓜₀ 𝓜 T) : ∀ᵐ z, ∃ ψ : SitedFieldEmbedding Fn P.V.K, ψ.comp 𝓕.const = (b.emb.comp (T.second.act ((γ * G.z * γ⁻¹) ^ j))).comp X.u ∧
    𝔰.Takes (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (G.c.fixed P.V 0 F'.pt z) (.id _) (ψ.comp (X.ext.emb.comp (𝔰.act σ))) :=
  (h.ae_takes (over_shift 𝓜₀ X.ext.isFree X.ext.range_sup_range X.comm diag j) X.part).mono fun z => .imp fun ψ => .imp id fun t c => by
    obtain ⟨d, a, v⟩ := exists_shifted (G := G) e c
    rw [← a, ← v]; exact (congrArg (ψ <| X.ext.emb ·) (𝔰.act.mul_apply ..).symm).trans (t d)

theorem isGeneric_fixed (𝓜₀ : Model 𝔰) : Fibres.IsGeneric 𝔰 (b.emb.comp (T.second.act ((γ * G.z * γ⁻¹) ^ j))) (ae volume)
    fun z => 𝔰.values (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (G.c.fixed P.V 0 F'.pt z) ∘ relabel σ⁻¹ := fun _ _ _ _ β free gen m p c Y => by
  choose d a v using exists_shifted (𝔰 := 𝔰) (G := G) e
  have k (c) : 𝔰.act (hecke 𝔰 G j * σ) (𝔰.coord (d (relabel σ⁻¹ c))) = 𝔰.coord c := by rw [Action.mul_apply, a, ← 𝔰.act_coord σ⁻¹]; simp [-Scope.act_coord]
  have := h.ae_rk (over_shift (u := .id _) 𝓜₀ free gen rfl diag j) m p (d <| relabel σ⁻¹ <| c ·) Y
  simp only [SitedFieldEmbedding.comp_apply, k, v] at this; exact this

end

theorem transport_low {P P' : Sheets.Power 𝔊.K (hyperfilter ℕ)} {F : Sheets.Fibre P} {F' : Sheets.Fibre P'} (b : (G.below γ).Inner F) (b' : (G.below γ).Inner F') {τ}
    (t : F.IsTransport F' τ) {B : T.K.Sub ι} (m : low T q B) : F.field (b.emb B) ∧ τ (b.emb B) = b'.emb B := by
  have mem : low T q ≤ F.field.preimage b.emb := sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ B => show F.field _ from b.const B ▸ SubField.sup_left (P.diag.range_self _))
    ((PartialFieldEmb.range_le _).2 fun _ _ _ m => (congrArg (F.field ·) (b.old m)).mpr (Sheets.Sheet.mem _ F m))
  refine ⟨mem m, PartialFieldEmb.ext_sup (τ.comp (b.emb.toPartialFieldEmb (low T q)) mem) (b'.emb.toPartialFieldEmb _) ?_ ?_ m⟩
  · rintro _ _ _ ⟨B, -, rfl⟩; exact (congrArg (τ ·) (b.const B)).trans ((t.diag _).trans (b'.const B).symm)
  · rintro _ _ _ ⟨B, m, rfl⟩; exact (congrArg (τ ·) (b.old m)).trans ((Sheets.Sheet.transport _ t m).trans (b'.old m).symm)

namespace FilledFibreOverMultiple
variable {X : Base 𝓜₀ 𝓜 T} {z : (Full D)ˣ} {𝔪 : 𝔰.Marks} (A : FilledFibreOverMultiple X G γ z j 𝔪)

abbrev whole : SitedFieldEmbedding T.K A.P.V.K := A.b.emb.comp (T.second.act ((γ * G.z * γ⁻¹) ^ j))

theorem map_const (y) : (A.map y).comp 𝓕.const = A.whole.comp X.u := (A.input.map_const y).trans A.emb_eq

theorem isGeneric (sym : ((γ⁻¹, γ⁻¹), z) ∈ 𝔰.Sym) : Fibres.IsGeneric 𝔰 A.whole A.Y.gauss.mean.ae (A.map · <| X.ext.emb <| 𝔰.coord ·) := by
  obtain ⟨F', e⟩ := A.F.exists_multiple (c := SteinbergRankThree.Datum.ℓ ^ j) (NeZero.ne _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)
  have coord (c) : 𝔰.act A.σ (𝔰.coord (relabel (⟨_, sym⟩ : 𝔰.Sym)⁻¹ c)) = 𝔰.coord c := by
    simp only [𝔰.act_coord]; congr 1; ext <;> simp [A.σ_eq]
  have fixed : Fibres.IsGeneric 𝔰 A.whole (ae volume) fun w c => A.map (Cover.Points.fixed A.Y w) (X.ext.emb (𝔰.coord c)) := fun _ _ _ _ _ free gen m p c Y => by
    filter_upwards [isGeneric_fixed A.anchor e (σ := ⟨_, sym⟩) rfl 𝓜₀ free gen m p c Y, A.input.fixed] with w h ⟨ψ, t⟩
    have fam : Cover.Points.families A.Y (Cover.Points.fixed A.Y w) = G.c.fixed A.P.V 0 F'.pt w := funext fun l => by
      simp only [Cover.Points.families, Cover.Points.fixed, Equiv.apply_symm_apply, Local.Choice.fixed, Local.Choice.family]
      rw [Cover.Points.family_congr (A.pt_out.mono fun _ => congrArg (w.2 • Leaf.Shtuka.diag 0 ·)), e]; rfl
    have this (c) : ψ (X.ext.emb (𝔰.coord c)) = _ := (congrArg (ψ <| X.ext.emb ·) (coord c).symm).trans (t.takes _)
    simp only [map, A.input.map_eq t, this, fam]; exact h
  intro Ω _ _ a β free gen m p c Y
  have k (ψ : SitedFieldEmbedding Fn A.P.V.K) (Z) : exc (Lin.Sub.pi fun i => perm (p i) (ψ (X.ext.emb (𝔰.coord (c i))))) Z =
      ∑ i, rk (𝔰.coord (c i)) - rk (Lin.Sub.pi (fun i => perm (p i) (ψ (X.ext.emb (𝔰.coord (c i))))) ⊓ Z) := by rw [excess_eq_rank_sub_rank_inf₂]; simp
  refine (Map.isLoeb A.Y).gauss.ae_le ((A.input.ae_quotRank_eq_const p (relabel (⟨_, sym⟩ : 𝔰.Sym)⁻¹ ∘ c) (Z := A.whole Y)
    (r := ∑ i, rk (𝔰.coord (c i)) - rk (Lin.Sub.pi (fun i => perm (p i) (β (𝔰.coord (c i)))) ⊓ a Y)) fun g => ?_).mono fun y h => ?_)
  swap; simpa only [Function.comp, SitedFieldEmbedding.comp_apply, coord, k, sub_right_inj] using h
  obtain ⟨s, eq⟩ := Full.isOpenQuotientMap_toGc.surjective (Map.toModel G.c g)⁻¹
  filter_upwards [fixed.twist (𝔰.ofNormOne s) rfl free gen m p c Y, A.input.fixed] with w h ⟨ψ, t⟩
  have move (c) : 𝓕.translate (Full.toGc s) (X.ext.emb (𝔰.coord c)) = X.ext.emb (𝔰.coord (relabel (𝔰.ofNormOne s) c)) :=
    (X.ext.emb_translate ..).symm.trans (congrArg _ (congr($(𝔰.translate_toGc s) _).trans (𝔰.act_coord ..)))
  simp only [Function.comp, SitedFieldEmbedding.comp_apply, coord, Lax.map_pi, SitedFieldEmbedding.map_perm, k, ← h]
  simp only [map, A.input.map_eq t, A.input.map_eq (t.move A.input.translate g), SitedFieldEmbedding.comp_apply, ← eq, move]
  erw [T.second.act.one_apply]

variable {k : Fin 2 → ℕ} (A : ∀ i, FilledFibreOverMultiple X G γ z (k i) 𝔪)

structure Joins (𝒜 : Annulus (A · |>.Y.toFibre)) (R : Set Site) : Prop where
  packs : Packs 𝒜
  countable : R.Countable
  coord (c) : ∃ U : Set Site, U.Countable ∧ ∀ π : Equiv.Perm Site, Disjoint (π '' U) R → Shares 𝒜 fun i y => perm π ((A i).map y (X.ext.emb (𝔰.act (A i).σ (𝔰.coord c))))
  base : ∃ (F : ∀ i, Sheets.Fibre (A i).P) (τ : _), (∀ i, (F i).pt = (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ k i • (A i).F.pt) ∧ (F 0).IsTransport (F 1) τ ∧
    ∀ {ι : Type} [Fintype ι] {B : Lin.Sub _ ι}, (F 0).field B → On Rᶜ B → ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (f : GaussianFoundations.Mat ι κ) (V : ∀ i, (A i).P.V.K.Sub κ),
      Shares 𝒜 (fun i _ => V i) ∧ dist ((V 0).comap f) B ≤ ε ∧ dist ((V 1).comap f) (τ B) ≤ ε

variable {A} in
theorem Joins.link {𝒜} (h : Joins A 𝒜 R) (sym : ((γ⁻¹, γ⁻¹), z) ∈ 𝔰.Sym) : Link q R 𝒜 (A · |>.whole) fun i y c => (A i).map y (X.ext.emb (𝔰.coord c)) := by
  refine ⟨h.packs, h.countable, (A · |>.isGeneric sym), fun o _ _ => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ o), fun c => ?_, fun m o ε p => ?_⟩
  · have this (i) : 𝔰.act (A i).σ (𝔰.coord (relabel (⟨_, sym⟩ : 𝔰.Sym)⁻¹ c)) = 𝔰.coord c := by simp only [𝔰.act_coord]; congr 1; ext <;> simp [(A i).σ_eq]
    simpa only [this] using h.coord (relabel (⟨_, sym⟩ : 𝔰.Sym)⁻¹ c)
  obtain ⟨F, τ, e, t, base⟩ := h.base
  let b (i) := (A i).b.shift (e i) (z := (γ * G.z * γ⁻¹) ^ k i) (by simp; rfl)
  obtain ⟨mem, eq⟩ := transport_low (b 0) (b 1) t m
  obtain ⟨κ, _, f, V, s, d⟩ := base mem (SitedFieldEmbedding.on _ o) ε p
  exact ⟨κ, _, f, V, s, Fin.forall_fin_two.2 (eq ▸ d :)⟩

end FilledFibreOverMultiple
end SteinbergForms.Canonical
