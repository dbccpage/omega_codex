import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.OperatorField

noncomputable section
namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois Set Function
variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Integers.Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L]
  {φ : OpsIn L Λ} {α : Translations L Z} {F : SubField Λ}

namespace OpsIn

variable (φ) in
def toSitedFieldEmbedding : SitedFieldEmbedding (lin L) Λ := (φ.toOpHom.comp (ofOp L)).toSitedFieldEmbedding

@[simp] theorem toFEmb_graph (a) : φ.toSitedFieldEmbedding (toOp L a).graph = (φ a).graph := by simp [toSitedFieldEmbedding]

theorem Presents.range_eq (p : φ.Presents F) (h : Integers.constants Λ ≤ F) : φ.toSitedFieldEmbedding.range = F := by
  refine le_antisymm ?_ ((Global.hasProducts_large h).le_of_graphs fun _ m => let ⟨a, e⟩ := p.mem_range.2 m; ⟨_, trivial, e ▸ toFEmb_graph a⟩)
  rintro _ _ _ ⟨X, -, rfl⟩
  exact mem_of_graphs (P := (F.preimage φ.toSitedFieldEmbedding).toClass) (toOp_surjective.forall.2 fun a => show F (φ.toSitedFieldEmbedding _) by simpa using p.mem_range.1 ⟨a, rfl⟩) X

end OpsIn

variable (N) in
theorem exists_presentsCover : ∃ (L : Type) (_ : CField L) (α : Translations L Z) (φ : OpsIn L Λ), φ.PresentsCover N α := by
  have := (Global.hasProducts_large N.act.constants_le).lin
  let K := Global.ops N.field N.act.constants_le
  have m a : N.field (K.incl a).graph := K.incl_mem a
  obtain ⟨i, e⟩ := OpHom.exists_comp_eq K.incl (.ofFEmb N.field.incl) fun a =>
    (range_graph_iff _).1 ((N.field.exists_incl (m a)).imp fun _ => .intro trivial)
  have ex σ : ∃ f : K.Field →ₒ K.Field, ∀ a, (K.incl (f a)).graph = N.act σ (K.incl a).graph :=
    (OpHom.exists_comp_eq ((OpHom.ofFEmb (N.act σ).toSitedFieldEmbedding).comp i) K.incl fun a => K.exists_incl (by simp [K, N.act.mem])).imp fun f h a => by
      rw [← OpHom.comp_apply, h, ← e]; simp
  choose f h using ex
  have ext {a b} (e : (K.incl a).graph = (K.incl b).graph) : a = b := K.incl.injective (Op.graph_inj.1 e)
  have p : (OpsIn.of K.incl).Presents N.field := ⟨Set.ext_iff.1 K.range_incl _, K.incl_mem_consts.symm⟩
  refine ⟨K.Field, _, ⟨f, fun a => ext (by rw [h, N.act.one_apply (m a)]), fun σ τ a => ext (by rw [h, h, h, N.act.mul_apply _ _ (m a)]),
    fun σ _ c => ext (by rw [h]; exact N.act.const σ (p.mem_consts.1 c)), fun a => ?_, fun σ k => ?_⟩, .of K.incl, p, h⟩
  · rw [(Op.isUniformEmbedding_graph.isEmbedding.comp K.incl.isometry.isEmbedding).continuous_iff]
    simpa [comp_def, h] using N.act.continuous (m a)
  have eq : (N.act σ).toSitedFieldEmbedding = N.field.incl := fEmb_ext fun x => by
    obtain ⟨a, e⟩ := K.exists_incl (a := OpHom.ofFEmb N.field.incl x) (by simp [K])
    simpa [k, e] using (h σ a).symm
  have fix (ι : Type) [Finite ι] (X : Λ.Sub ι) (m : N.field X) : N.act σ X = X := by
    obtain ⟨X, rfl⟩ := N.field.exists_incl m
    exact congrArg (fun f : SitedFieldEmbedding _ _ => f X) eq
  refine N.faithful σ (by_contra fun z => ?_) fix
  have e := (N.act_theta σ 0).symm.trans (fix _ _ (N.le (Integers.fieldOf_self _ _)))
  exact z (by simpa using N.injective_theta e)

theorem OpsIn.PresentsCover.exists_lift {K : Type} [CField K] {ψ : OpsIn K Λ} {β : Translations K Flow.line} (p : ψ.PresentsCover Θ.cover β)
    (i : K →ₒ L) (const : ∀ c, c ∈ consts L ↔ ∃ a ∈ consts K, i a = c) (act : ∀ σ a, α σ (i a) = i (β (Z.toLine σ) a))
    (fixed : ∀ a, (∀ σ ∈ Z.ker, α σ a = a) → a ∈ Set.range i) :
    ∃ (N : Integers.Cover Θ Z) (φ : OpsIn L Λ), φ.PresentsCover N α ∧ ∀ a, φ (i a) = ψ a := by
  let ρ : OpAction Z L := ⟨(α ·⁻¹), by simp, by simp [α.mul_apply], fun a => (α.continuous a).comp continuous_inv⟩
  have gal : (ρ.comp (subHom Z.ker)).Over i := ⟨fun {a} => ⟨by
    rintro ⟨a, rfl⟩ σ
    exact (act _ a).trans (by rw [show Z.toLine (subHom Z.ker σ)⁻¹ = 1 from congrArg Flow.line.real σ⁻¹.2, β.one_apply]),
    fun h => fixed a fun σ m => by simpa [ρ] using h ⟨σ, m⟩⁻¹⟩, fun g S x c f => by
      obtain ⟨θ, m, u, l, e⟩ := CField.swaps_const g S x c f
      obtain ⟨θ, -, rfl⟩ := (const θ).1 m
      exact ⟨θ, (SubAux.isUnit_map i).1 u, i.lies_iff.1 l, e⟩⟩
  obtain ⟨Ω, cl⟩ := (Integers.theorem2 Θ).embeds
  have low := Θ.cover.act.constants_le
  have le : Θ.field ≤ Ω := let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := cl.1; E.le
  have := (Global.hasProducts_large (low.trans le)).lin
  have top := Global.World.image_incl Ω
  have : AlgClosed (Op Ω.lin) := algClosed_op.2 (.of_image Ω.incl (by
    rw [top]; exact (isClosure_iff (Integers.rich low) ⟨le, Λ, _, inferInstance, .id Λ, _, cl.1.image _, le_rfl⟩).2 cl) Products.out.rich)
  obtain ⟨χ, e⟩ := OpHom.exists_comp_eq ψ.toOpHom (.ofFEmb Ω.incl) fun a => (range_graph_iff _).1 (top.ge (le (p.mem_range.1 ⟨a, rfl⟩)))
  obtain ⟨τ, rfl⟩ := gal.isGalois.exists_lift χ
  obtain ⟨φ, e⟩ : ∃ φ : OpsIn L Λ, ∀ a, φ (i a) = ψ a := ⟨.of ((OpHom.ofFEmb Ω.incl).comp τ), DFunLike.congr_fun e⟩
  set j := φ.toSitedFieldEmbedding
  have ext {f g : SitedFieldEmbedding (lin K) Λ} (h : ∀ a, f (toOp K a).graph = g (toOp K a).graph) {ι : Type} [Finite ι] (X : (lin K).Sub ι) : f X = g X := by
    rw [fEmb_ext (toOp_surjective.forall.2 h)]
  have base {ι : Type} [Finite ι] (X : (lin K).Sub ι) : j (i.toLin X) = ψ.toSitedFieldEmbedding X := ext (f := j.comp i.toLin) (by simp [j, e]) X
  have range := p.range_eq low
  have up : Θ.field ≤ j.range := by intro _ _ _ m; obtain ⟨X, -, e⟩ := range.ge m; exact ⟨_, trivial, (base X).trans e⟩
  have pres : φ.Presents j.range := ⟨by intro x; rw [range_graph_iff]; simp [j, OpsIn.toSitedFieldEmbedding, toOp_surjective.exists], fun {a} => (const a).trans
    ⟨by rintro ⟨a, m, rfl⟩; exact e a ▸ p.mem_consts.1 m, fun m =>
      let ⟨b, h⟩ := p.mem_range.2 (low m); ⟨b, p.mem_consts.2 (h ▸ m), φ.toOpHom.injective ((e b).trans h)⟩⟩⟩
  have := (Global.hasProducts_large (low.trans up)).lin
  obtain ⟨r, s⟩ := pres.exists_iso
  let inv := ((toOp L).comp r).toSitedFieldEmbedding
  have right : j.comp inv = j.range.incl := fEmb_ext fun x => by simpa [inv, j] using congrArg Op.graph (DFunLike.congr_fun s x)
  let f σ := (j.comp ((ρ.toAction σ).comp inv)).compPartialFieldEmb j.range.toLin
  have key σ {ι : Type} [Finite ι] (X : (lin L).Sub ι) : f σ (j X) = j (ρ.toAction σ X) := congrArg (fun X => j (ρ.toAction σ X)) <|
    j.eq_iff.1 ((congrArg (fun f : SitedFieldEmbedding _ _ => f (j.range.toLin (j X))) right).trans (j.range.incl_toLin ⟨X, trivial, rfl⟩))
  clear_value f
  have same σ {ι : Type} [Finite ι] {X : Λ.Sub ι} (m : Θ.field X) : f σ X = Θ.cover.act (Z.toLine σ) X := by
    obtain ⟨X, -, rfl⟩ := range.ge m
    refine ((congrArg (f σ ·) (base X)).symm.trans (key ..)).trans (ext (f := j.comp ((ρ.toAction σ).comp i.toLin))
      (g := ((Θ.cover.act (Z.toLine σ)).comp (ψ.toSitedFieldEmbedding.toPartialFieldEmb ⊤) fun _ _ X _ => range.le ⟨X, trivial, rfl⟩).total) (fun a => ?_) X)
    simp [j, ρ, act, e, p.act]
  have graph σ a : (φ (α σ a)).graph = f σ (φ a).graph := by simpa [j, ρ] using (key σ (toOp L a).graph).symm
  refine ⟨⟨⟨j.range, ⟨f, low.trans up, ?_, ?_, ?_, ?_, fun σ _ m => (same σ (low m)).trans (Θ.cover.act.const _ m)⟩, up,
    fun σ t => (same σ (Integers.fieldOf_self _ t)).trans (Θ.cover.act_theta ..)⟩, fun σ _ h => α.faithful σ fun a => ?_, ?_⟩, φ, ⟨pres, graph⟩, e⟩
  · rintro _ _ σ _ ⟨X, -, rfl⟩; exact ⟨_, trivial, (key σ X).symm⟩
  · rintro _ _ _ ⟨X, -, rfl⟩; exact (key 1 X).trans (by rw [ρ.toAction.one_apply])
  · rintro _ _ σ τ _ ⟨X, -, rfl⟩; exact (key _ X).trans (by rw [ρ.toAction.mul_apply, ← key, ← key])
  · rintro _ _ _ ⟨X, -, rfl⟩; exact (j.isometry.continuous.comp (ρ.toAction.continuous X)).congr fun σ => (key σ X).symm
  · exact φ.toOpHom.injective (Op.graph_inj.1 ((graph σ a).trans (h _ _ (pres.mem_range.1 ⟨a, rfl⟩))))
  rintro _ _ _ ⟨X, -, rfl⟩ h
  obtain ⟨Y, -, rfl⟩ := (OpAction.over_iff.1 gal).le ((Action.fixed_apply _).2 fun σ => j.eq_iff.1 ((key σ.1 X).symm.trans (h σ σ.2)))
  exact range.le ⟨Y, trivial, (base Y).symm⟩

end QuaternionForms
