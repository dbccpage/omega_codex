import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.ActionComparison
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Cover
import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Topology
open Galois (SubField SitedFieldEmbedding)
variable {R R' L L' E F : Type} [OpField R] [OpField R'] [OpField L] [OpField L'] [OpField E] [OpField F]
  {M : Lin} [Tensor M] [Complete M] [Products M] {Δ Δ' : Type} [Group Δ] [TopologicalSpace Δ] [Group Δ'] [TopologicalSpace Δ']
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {φ : R →ₒ L}

namespace OpAction
variable {ρ : OpAction Δ L} {x : L}

theorem Over.comp_right (h : ρ.Over φ) {α : R' →ₒ R} (s : Surjective α) : ρ.Over (φ.comp α) :=
  ⟨by simp [← h.mem_range, s.exists], h.constants.comp (OpHom.sameConstants_of_surjective s)⟩

theorem exists_restrict (ρ : OpAction Δ L) (j : E →ₒ L) (s : ∀ d x, ρ d (j x) ∈ range j) : ∃ ρ' : OpAction Δ E, ∀ d x, j (ρ' d x) = ρ d (j x) := by
  choose σ e using fun d => ((ρ d).comp j).exists_comp_eq j (s d)
  replace e d x : j (σ d x) = ρ d (j x) := congr($(e d) x)
  exact ⟨⟨σ, fun _ => j.injective (by simp [e]), fun _ _ _ => j.injective (by simp [e]),
    fun x => j.isometry.isEmbedding.continuous_iff.2 (by simpa [comp_def, e] using ρ.continuous _)⟩, e⟩

theorem Over.exists_fixedField (h : ρ.Over φ) (H : Subgroup Δ) :
    ∃ (E : Type) (_ : OpField E) (i : R →ₒ E) (j : E →ₒ L), j.comp i = φ ∧ (ρ.comp (subHom H)).Over j := by
  obtain ⟨E, _, i, j, rfl, r⟩ := (IsOpSubfield.iInter fun d : H => .equalizer (ρ d) (.id L)).exists_field h.constants (by simp [h.fixes])
  exact ⟨E, _, i, j, rfl, by simp [r], h.constants.left⟩

theorem Over.exists_core (h : ρ.Over φ) {S : Set L} (s : IsOpSubfield S) {i : F →ₒ R} (c : i.SameConstants) (m : ∀ x, φ x ∈ S ↔ x ∈ range i) :
    ∃ (E : Type) (_ : OpField E) (k : F →ₒ E) (j : E →ₒ L) (ρ' : OpAction Δ E), j.comp k = φ.comp i ∧ ρ'.Over k ∧
      (∀ d x, j (ρ' d x) = ρ d (j x)) ∧ ∀ x, x ∈ range j ↔ ∀ d, ρ d x ∈ S := by
  obtain ⟨E, _, k, j, e, r⟩ := (IsOpSubfield.iInter fun d => s.preimage (ρ d)).exists_field (h.constants.comp c) (by simp [h.fixes, m])
  replace r x : x ∈ range j ↔ ∀ d, ρ d x ∈ S := by simp [r]
  obtain ⟨ρ', q⟩ := ρ.exists_restrict j fun d x => (r _).2 fun e => by simpa using (r _).1 ⟨x, rfl⟩ (e * d)
  have t y : j (k y) = φ (i y) := congr($e y)
  refine ⟨E, _, k, j, ρ', e, ⟨fun {x} => ⟨fun ⟨y, p⟩ d => j.injective (by simp [← p, q, t, h.fixes]), fun f => ?_⟩, .right (e ▸ h.constants.comp c)⟩, q, r⟩
  obtain ⟨y, p⟩ := (h.mem_range (x := j x)).2 fun d => by rw [← q, f]
  obtain ⟨z, rfl⟩ := (m y).1 (by simpa [p] using (r _).1 ⟨x, rfl⟩ 1)
  exact ⟨z, j.injective (by rw [t, p])⟩

variable [CompactSpace Δ]

theorem Over.exists_quotient [T2Space Δ'] (h : ρ.Over φ) (f : Δ →ₜ* Δ') (s : Surjective f) :
    ∃ (E : Type) (_ : OpField E) (i : R →ₒ E) (j : E →ₒ L) (ρ' : OpAction Δ' E), j.comp i = φ ∧ ρ'.Over i ∧
      (∀ d x, j (ρ' (f d) x) = ρ d (j x)) ∧ ∀ x, x ∈ range j ↔ ∀ d, f d = 1 → ρ d x = x := by
  obtain ⟨E, _, i, j, rfl, o⟩ := h.exists_fixedField f.ker
  have r x : x ∈ range j ↔ ∀ d, f d = 1 → ρ d x = x := o.mem_range.trans Subtype.forall
  have k {d e} (q : f d = f e) x : ρ d (j x) = ρ e (j x) := by simpa using congrArg (ρ e) ((r _).1 ⟨x, rfl⟩ (e⁻¹ * d) (by simp [q]))
  obtain ⟨σ, q⟩ := ρ.exists_restrict j fun d x => (r _).2 fun e p => by simpa using k (d := e * d) (by simp [p]) x
  have t d x : σ (surjInv s (f d)) x = σ d x := j.injective (by rw [q, q, k (surjInv_eq ..)])
  refine ⟨E, _, i, j, ⟨fun g => σ (surjInv s g), fun x => by simpa only [map_one, one_apply] using t 1 x, s.forall₂.2 fun d e x => by simp only [← map_mul f, t, mul_apply],
    fun x => (IsQuotientMap.of_surjective_continuous s f.continuous).continuous_iff.2 (by simpa [comp_def, t] using σ.continuous x)⟩,
    rfl, ⟨fun {x} => ?_, h.constants.right⟩, by simp [t, q], r⟩
  simpa [s.forall, t, ← q, j.injective.eq_iff] using h.mem_range (x := j x)

variable [IsTopologicalGroup Δ]

theorem Over.rich (h : ρ.Over φ) : ρ.toAction.fixed.Rich := over_iff.1 h ▸ ((hasProducts_range _).2 inferInstance).rich
theorem Over.isGalois (h : ρ.Over φ) : φ.IsGalois := ⟨Δ, _, _, ‹_›, ‹_›, ρ, h⟩

theorem Over.conjugate (h : ρ.Over φ) (σ τ : L →ₒ E) (e : τ.comp φ = σ.comp φ) : ∃ d, τ = σ.comp (ρ d) := by
  obtain ⟨d, k⟩ := ρ.toAction.conjugate σ.toLin.toPoint τ.toLin.toPoint fun _ _ X m => by
    obtain ⟨X, -, rfl⟩ := over_iff.1 h ▸ m
    simpa [OpHom.toLin_comp_eq] using congr(($e).toLin X)
  exact ⟨d⁻¹, OpHom.ext fun x => (toOp E).injective (by simpa using k (toOp L x).graph)⟩

theorem Over.exists_restriction (h : ρ.Over φ) (f : ρ.Faithful) (τ : L →ₒ E) (ρ' : OpAction Δ' E) (k : ∀ d x, ρ' d (τ (φ x)) = τ (φ x)) :
    ∃ r : Δ' →ₜ* Δ, ∀ d x, ρ' d (τ x) = τ (ρ (r d) x) := by
  choose r e using fun d => h.conjugate τ ((ρ' d).comp τ) (OpHom.ext (k d))
  replace e d x : ρ' d (τ x) = τ (ρ (r d) x) := congr($(e d) x)
  refine ⟨⟨.mk' r fun a b => f.eq fun x => τ.injective (by simp [← e]), ?_⟩, e⟩
  refine ((continuous_pi fun x => τ.continuous.comp (ρ.continuous x)).isClosedEmbedding
    fun _ _ q => f.eq fun x => τ.injective (congrFun q x)).continuous_iff.2 (continuous_pi fun x => (ρ'.continuous _).congr (e · x))

theorem Over.mem_of_fixes (h : ρ.Over φ) (f : ρ.Faithful) {H : Subgroup Δ} (c : IsClosed (H : Set Δ)) {d : Δ}
    (k : ∀ x, (∀ e ∈ H, ρ e x = x) → ρ d x = x) : d ∈ H := by
  obtain ⟨E, _, -, j, -, o⟩ := h.exists_fixedField H
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  rw [← inv_mem_iff, ← ρ.toAction.fixing_fixedBy (faithful_iff.1 f) c]
  intro _ _ X m
  obtain ⟨X, -, rfl⟩ := (over_iff.1 o).le (X := X) (by simpa using m)
  have : (ρ d).comp j = j := OpHom.ext fun x => k _ fun e m => o.fixes ⟨e, m⟩ x
  simpa [OpHom.toLin_comp_eq] using congr(($this).toLin X)

theorem Over.exists_subgroup (h : ρ.Over φ) (j : E →ₒ L) (l : ∀ x, φ x ∈ range j) :
    ∃ H : Subgroup Δ, IsClosed (H : Set Δ) ∧ (∀ d, d ∈ H ↔ ∀ x, ρ d (j x) = j x) ∧ (ρ.comp (subHom H)).Over j := by
  let H : Subgroup Δ := ⟨⟨⟨{d | ∀ x, ρ d (j x) = j x}, by simp +contextual⟩, by simp⟩, fun {d} k x => by simpa using congrArg (ρ d⁻¹) (k x).symm⟩
  obtain ⟨i, rfl⟩ := φ.exists_comp_eq j l
  refine ⟨H, ?_, fun _ => .rfl, fun {x} => ⟨fun ⟨y, e⟩ d => e ▸ d.2 y, fun k => ?_⟩, h.constants.left⟩
  · simpa [H, ofPred_forall] using isClosed_iInter fun x => isClosed_eq (ρ.continuous (j x)) (continuous_const (y := j x))
  obtain ⟨Γ, _, _, _, _, _, ⟨A⟩⟩ := ρ.toAction.isGalois.top.of_le h.rich (F := j.toLin.range)
    (over_iff.1 h ▸ OpHom.range_toLin_le _ fun x => j.range_toLin.2 (l x)) le_top
  refine j.range_toLin.1 (A.fixed_iff.2 ⟨trivial, fun g => ?_⟩)
  obtain ⟨σ, e⟩ := OpHom.exists_toLin (A g).total
  simp only [OpHom.toLin_eq_iff, Galois.PartialFieldEmb.total_apply] at e
  have t y : σ (j y) = j y := (toOp L).injective (by simpa [e] using A.fixes g (j.range_toLin.2 ⟨y, rfl⟩))
  obtain ⟨d, rfl⟩ := h.conjugate (.id L) σ (OpHom.ext fun _ => t _)
  rw [e]; congr 2; exact k ⟨d, t⟩

theorem Over.exists_label (h : ρ.Over φ) (t : ρ.Faithful) (f : Δ →ₜ* G) : ∃ u, ρ.Moves u f := by
  have : IsClosed ((f : Δ →* G).range : Set G) := (isCompact_range f.continuous).isClosed
  let p : Δ →ₜ* (f : Δ →* G).range := ⟨MonoidHom.rangeRestrict _, f.continuous.subtype_mk _⟩
  have s : Surjective p := f.rangeRestrict_surjective
  obtain ⟨E, _, i, j, σ, -, o, q, r⟩ := h.exists_quotient p s
  have k : σ.Faithful := s.forall.2 fun d e => h.mem_of_fixes t (H := p.ker) (isClosed_singleton.preimage p.continuous) fun x m => by
    obtain ⟨x, rfl⟩ := (r x).2 m; rw [← q, e]
  obtain ⟨w, n⟩ := σ.toAction.exists_normal (faithful_iff.1 k) o.rich
  obtain ⟨w, rfl⟩ := Label.events_surjective w
  obtain ⟨a, -, l⟩ := (Apart.one (R := R) (z := w)).symm.exists_frame
  obtain ⟨u, rfl⟩ := a.exists_hom (x := w) fun g e => l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))
  refine ⟨Label.mapOn (Label.imageOn u (j.comp (ofOp E))) Subtype.val, fun d b => Label.ext fun B m => ?_⟩
  obtain ⟨g, rfl⟩ := a.exists_smul_eq b
  have e : (u a).image (.ofFEmb (σ.toAction (p d)⁻¹)) = (u a).map (· * p d) := Label.events_inj.1 <| by
    ext1 V v; simpa [v] using n (p d)⁻¹ V v
  have e := congr(g • j (ofOp E ($e (Subtype.val ⁻¹' B))))
  simp [measurable_subtype_coe m, OpHom.toLin, q] at e
  simp [m, measurable_mul_const (f d) m]
  exact e

end OpAction

theorem algClosed_op : AlgClosed (Op M) ↔ Galois.IsClosure (⊤ : SubField M) ⊤ := by
  rw [isClosure_iff_covers]; exact ⟨fun h G _ _ _ _ (Y : Cover (Op M) G) => h.1 Y, fun h => ⟨fun Y => h _ Y⟩⟩

theorem OpHom.exists_inverse (φ : R →ₒ L) (s : Surjective φ) : ∃ ψ : L →ₒ R, φ.comp ψ = .id L ∧ ψ.comp φ = .id R :=
  ((OpHom.id L).exists_comp_eq φ s).imp fun _ e => ⟨e, OpHom.ext fun x => φ.injective congr($e (φ x))⟩

theorem AlgClosed.of_surjective [h : AlgClosed R] (s : Surjective φ) : AlgClosed L :=
  let ⟨ψ, e, _⟩ := φ.exists_inverse s; ⟨fun Y => by simpa [e] using (h.1 (Y.image ψ)).image φ⟩

structure AlgClosure.Model (R : Type) [OpField R] where
  (L Δ : Type)
  [field : OpField L] [group : Group Δ] [top : TopologicalSpace Δ] [cont : IsTopologicalGroup Δ] [compact : CompactSpace Δ] [t2 : T2Space Δ]
  emb : R →ₒ L
  act : OpAction Δ L
  galois : act.Over emb
  faithful : act.Faithful
  closed : AlgClosed L

variable (R) in
def AlgClosure.model : Model R := Classical.choice <| by
  have r := (Products.out (L := lin R)).rich
  obtain ⟨M, _, _, σ, c⟩ := Galois.isGalois_top.exists_closure r
  have : Products M := ⟨((hasProducts_range σ).2 inferInstance).of_galois c.1 le_top le_rfl⟩
  obtain ⟨Δ, _, _, _, _, _, ⟨A⟩⟩ := c.1
  let ρ : Galois.Action Δ M := ⟨fun d => (A d).total, fun _ => A.one_apply trivial, fun _ _ _ => A.mul_apply _ _ trivial, fun _ => A.continuous trivial⟩
  refine ⟨Op M, Δ, _, .ofAction ρ, ((OpAction.over_ofAction (σ := σ)).2 ?_).comp_right toOp_surjective,
    OpAction.faithful_ofAction.2 fun d h => A.faithful d fun _ _ _ _ => h .., algClosed_op.2 ((Galois.isClosure_iff (r.image σ) ?_).2 c)⟩
  · ext; exact ρ.fixed_apply.trans (A.fixed_iff.trans (and_iff_right trivial)).symm
  · exact ⟨le_top, M, _, ‹_›, .id M, _, c.1.image _, le_rfl⟩

def AlgClosure (R : Type) [OpField R] : Type := (AlgClosure.model R).L

def AbsGal (R : Type) [OpField R] : Type := (AlgClosure.model R).Δ

namespace AlgClosure
variable (R)

instance : OpField (AlgClosure R) := (model R).field
instance instAlgClosed : AlgClosed (AlgClosure R) := (model R).closed
instance : Group (AbsGal R) := (model R).group
instance : TopologicalSpace (AbsGal R) := (model R).top
instance : IsTopologicalGroup (AbsGal R) := (model R).cont
instance : CompactSpace (AbsGal R) := (model R).compact
instance : T2Space (AbsGal R) := (model R).t2

def emb : R →ₒ AlgClosure R := (model R).emb
def action : OpAction (AbsGal R) (AlgClosure R) := (model R).act
theorem galois : (action R).Over (emb R) := (model R).galois
theorem faithful : (action R).Faithful := (model R).faithful

end AlgClosure

namespace OpHom.IsGalois
variable (h : φ.IsGalois)
include h

theorem constants : φ.SameConstants := let ⟨_, _, _, _, _, _, o⟩ := h; o.constants

theorem exists_lift [AlgClosed F] (ψ : R →ₒ F) : ∃ τ : L →ₒ F, τ.comp φ = ψ := by
  obtain ⟨_, _, _, _, _, ρ, o⟩ := h
  obtain ⟨r, i⟩ := φ.toLin.exists_inverse
  obtain ⟨σ, -, e⟩ := (algClosed_op.1 (.of_surjective (toOp_surjective (R := F)))).embeds (OpAction.over_iff.1 o ▸ ρ.toAction.isGalois).top
    (OpAction.over_iff.1 o ▸ o.rich) (ψ.toLin.compPartialFieldEmb r) le_top
  refine (exists_toLin σ.total).imp fun τ q => OpHom.ext fun x => (toOp F).injective ?_
  have := e (φ.toLin.range_self (toOp R x).graph)
  rw [SitedFieldEmbedding.compPartialFieldEmb_apply, i, ← σ.total_apply, ← q] at this; simpa using this

theorem surjective [AlgClosed R] : Surjective φ := let ⟨τ, e⟩ := h.exists_lift (.id R); fun x => ⟨τ x, τ.injective congr($e (τ x))⟩

end OpHom.IsGalois

theorem OpAction.Over.mem_of_conjugates [IsTopologicalGroup Δ] [CompactSpace Δ] [AlgClosed F] {ρ : OpAction Δ L} (h : ρ.Over φ) {S : Set L}
    (s : IsOpSubfield S) {i : F →ₒ R} (c : i.SameConstants) (m : ∀ x, φ x ∈ S ↔ x ∈ range i) {x} (k : ∀ d, ρ d x ∈ S) : x ∈ range (φ.comp i) := by
  obtain ⟨E, _, _, j, _, e, o, -, r⟩ := h.exists_core s c m
  exact e ▸ o.isGalois.surjective.exists.1 ((r x).2 k)

end GaussianFoundations.Laurent
