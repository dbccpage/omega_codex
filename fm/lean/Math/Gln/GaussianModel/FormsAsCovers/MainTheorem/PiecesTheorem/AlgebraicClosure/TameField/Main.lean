import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TameField.ShallowSubmodules
import Gln.GaussianModel.LanglandsGroup.Lattice.Cover

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels FormsAsCovers.Powers FormsAsCovers.Summit.Prime Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding PartialFieldEmb SubField Action IsClosure GalExt)
open Maass (FieldUltrapower ulim)
open Grand (Arith)
open Grand.Volume (Exact)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I J ι : Type} [Countable I] [Countable J] [Finite ι]
  {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} [Unbounded (𝒰 : Filter I)] [Unbounded (𝒮 : Filter J)] {F : CoverField L}

structure IsConjugation (k : SubField Ω) (σ : SitedFieldEmbedding F.Sq Ω) (τ : SitedFieldEmbedding Ω Ω) : Prop where
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X → τ X = X
  leg (b) : ∃ (Z : GaussianFoundations.Flow) (N : Integers.Cover (Grand.thetaCode L) Z) (z : Z), F.field ≤ N.field ∧ Z.pos z = 0 ∧
    ∀ ⦃ι : Type⦄ [Finite ι] (A : F.lin.Sub ι), ∃ B, N.act z (F.incl A) = F.incl B ∧ τ (σ (leg F b A)) = σ (leg F b B)

theorem IsConjugation.exists_ground {σ : SitedFieldEmbedding F.Sq Ω} {τ} (c : IsConjugation k σ τ) (h : IsGeneric k σ) : ∃ γ, KeepsHeights F γ ∧ σ.comp γ = τ.comp σ := by
  choose Z N z le pos all using c.leg
  have sub : (τ.comp σ).range ≤ σ.range := range_le_of_legs fun b _ _ A => (all b A).elim fun _ e => σ.range_apply.2 ⟨_, e.2.symm⟩
  obtain ⟨γ, e⟩ := σ.exists_lift (τ.comp σ) fun _ _ A => sub (SitedFieldEmbedding.range_self _ A)
  have eq {ι : Type} [Finite ι] (A : F.Sq.Sub ι) : σ (γ A) = τ (σ A) := e A
  refine ⟨γ, ⟨?_, fun b A => (all b A).imp fun B ⟨p, q⟩ => ⟨σ.eq_iff.1 ((eq _).trans q), fun bdl => ?_⟩⟩, SitedFieldEmbedding.ext fun _ _ => eq⟩
  · rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, σ.eq_iff.1 ((eq _).trans (c.const (h.const C))).symm⟩
  · exact p ▸ (LanglandsGroupTheory.ht_act (N b) (le b (F.field.incl_mem A)) bdl (z b)).imp_right fun e => e.trans_le (by simp [GaussianFoundations.Flow.exp, pos])

open scoped Grand.Volume in
theorem IsGeneric.seqs_conj [IsCover F] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) {π : I → J} (t : Tendsto π 𝒰 𝒮) {τ : I → SitedFieldEmbedding Ω Ω} (c : ∀ i, IsConjugation k σ (τ i))
    {X : J → Ω.Sub ι} (m : h.seqs 𝒮 (ulim 𝒮 X)) : h.seqs 𝒰 (ulim 𝒰 fun i => τ i (X (π i))) := by
  have b := isBounded 𝒮 (fun _ => h) fun _ => one_pos; have b' := isBounded 𝒰 (fun _ => h) fun _ => one_pos
  let u := (SitedFieldEmbedding.uprod 𝒰 τ).comp (Maass.FieldUltraproduct.reindex (fun _ => Ω) t)
  have eq {ι : Type} [Finite ι] (X : J → Ω.Sub ι) : (h.seqs 𝒰).preimage u (ulim 𝒮 X) ↔ h.seqs 𝒰 (ulim 𝒰 fun i => τ i (X (π i))) := by simp [u]
  refine (eq X).1 (Sum.le_of_unit Exact.packings b.const_le ?_ (fun X x => ?_) m)
  · rintro _ _ _ ⟨X, _, x, rfl⟩; exact (eq X).2 (b'.const_le ⟨_, inferInstance, (x <| π ·), by simp [(c _).const (x _)]⟩)
  refine (((h.seqs 𝒰).preimage u).closed _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨X, -, rfl⟩ := Maass.exists_ultralimit_eq X
  obtain ⟨C, e⟩ := b.range x _ (half_pos p)
  obtain ⟨a, e⟩ := skolem.1 e
  refine ⟨ulim 𝒮 (a · |>.range), ?_, by
    rw [dist_comm]; exact (le_of_tendsto (Maass.tendsto_dist_ultralimit 𝒮 _ X) (e.mono fun _ => And.right)).trans_lt (half_lt_self p)⟩
  simp only [Op.range, Maass.ultralimit_map₂]
  refine Class.map ((h.seqs 𝒰).preimage u).toClass ((eq _).2 ?_)
  simp only [← graph_ofFEmb]
  refine b'.mem fun δ q => ?_
  obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop q).eventually_ge_atTop C)).exists
  refine ⟨D, D0, (t.eventually e).mono fun i ⟨⟨Y, S, ⟨_, size⟩, _, r, one, m⟩, _⟩ => ?_⟩
  obtain ⟨γ, keeps, comm⟩ := (c i).exists_ground h
  obtain ⟨f, const⟩ := exists_constHom (k₀ := k) (k := k) (σ := τ i) fun x => ((c i).const x).symm ▸ x
  refine ⟨_, _, ((size keeps).le (by positivity)).trans (by simpa using big), rep_emb keeps.const r, Finset.mem_image.2 ⟨1, one, map_one _⟩, up (τ i) (a (π i)),
    Submodule.span_mono ?_ (Grand.Variety.map_mem_span f (up (τ i)).toRingHom.toAddMonoidHom (by simp [const]) (m 0)), by simpa using q.le⟩
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ m, Op.graph_inj.1 (by simpa using congr($comm s.graph))⟩

variable {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {B : Ground}

structure Grounds (B : Ground) (k : SubField Ω) (σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω) where
  generic : IsGeneric k σ
  gen : k ⊔ σ.range = ⊤
  closed : IsClosure k k
  e : Op Ω →ₒ B.E
  consts {u} : u ∈ B.consts → ∃ x, k x.graph ∧ e x = u
  ρ : Action B.G Ω
  act (g x) : B.act g (e x) = e (up (ρ g⁻¹) x)
  conj (g) : IsConjugation k σ (ρ g)

structure Grounds.Tames (G : Grounds B k σ) (A : B.Tame 𝒮) where
  emb : SitedFieldEmbedding A.L (FieldUltrapower 𝒮 Ω)
  range : emb.range = G.generic.whole 𝒮
  ι_eq {x a} : ultraproductOpHom 𝒮 a = up emb x → A.ι x = UltraPower.mk 𝒮 (G.e <| a ·)

namespace Grounds.Tames

variable {G : Grounds B k σ} {A : B.Tame 𝒮} (T : G.Tames A)

theorem ι_move {A' : B.Tame 𝒰} (T' : G.Tames A') {π} (h : 𝒰.map π = 𝒮) {γ : I → B.G} {x y a} (p : ultraproductOpHom 𝒮 a = up T.emb x)
    (q : T'.emb (Op.graph y) = ulim 𝒰 fun i => G.ρ (γ i)⁻¹ (a (π i)).graph) : A'.ι y = B.move h γ (A.ι x) := by
  rw [T.ι_eq p, Ground.move_mk, T'.ι_eq (a := fun i => up (G.ρ (γ i)⁻¹) (a (π i))) (Op.graph_inj.1 (by simp [graph_ultraproductOpHom, q]))]; simp only [G.act]

include T in
theorem contains {A' : B.Tame 𝒰} (T' : G.Tames A') : A'.Contains A := fun {π} h γ x => by
  obtain ⟨a, p⟩ := ultraproductOpHom_surjective 𝒮 (up T.emb x)
  have m := G.generic.seqs_conj (𝒰 := 𝒰) (𝒮 := 𝒮) (π := π) (h ▸ tendsto_map) (fun i => G.conj (γ i)⁻¹) (X := (a · |>.graph))
    (by rw [← graph_ultraproductOpHom, p, graph_ofFEmb]; exact T.range.le (T.emb.range_self _))
  simp only [← graph_ofFEmb, ← graph_ultraproductOpHom] at m
  exact ((range_graph_iff _).1 (T'.range.ge m)).imp fun y q => T.ι_move T' h p (by simp only [← graph_ofFEmb, q, graph_ultraproductOpHom])

include T in
theorem isNormal : A.IsNormal := ⟨T.contains T⟩

def lift {E : SubField (FieldUltrapower 𝒮 Ω)} (l : E ≤ G.generic.whole 𝒮) : SitedFieldEmbedding E.lin A.L := (T.emb.exists_lift E.incl fun _ _ X => T.range.ge (l (E.incl_mem X))).choose

@[simp] theorem emb_lift {E : SubField (FieldUltrapower 𝒮 Ω)} (l : E ≤ G.generic.whole 𝒮) (X : E.lin.Sub ι) : T.emb (T.lift l X) = E.incl X :=
  (T.emb.exists_lift E.incl fun _ _ X => T.range.ge (l (E.incl_mem X))).choose_spec X

structure Over (V : Tuple A) (F : CoverField L) [IsCover F] where
  closed : IsClosed (V.group : Set B.G)
  fixed : G.ρ.fixedBy V.group = square F k σ
  mem {a} : a ∈ V.ops → G.generic.inner F 𝒮 (T.emb a.graph)
  row : Bool → Op A.L
  row_mem (i) : row i ∈ V.ops ∧ Lies B.rows (row i) ∧ row i * row i = row i
  l : ℝ
  l_mem : l ∈ Set.Icc 0 4

namespace Over

variable {T} {V : Tuple A} [IsCover F] (O : T.Over V F)

abbrev frame : Frame V :=
  let j := T.lift (G.generic.inner_le F 𝒮)
  have e {a} (m : a ∈ V.ops) : up j (Function.invFun (up j) a) = a := Function.invFun_eq <| (range_graph_iff j).1 <| j.range_apply.2 <|
    (SubField.exists_incl _ (O.mem m)).imp fun _ e => T.emb.eq_iff.1 ((T.emb_lift ..).trans e)
  ⟨⟨(G.generic.inner F 𝒮).lin⟩, j, Function.invFun (up j), e, O.row,
    fun i => (O.row_mem i).imp_right (.imp_right fun h => (up j).injective (by rw [map_mul, e (O.row_mem i).1, h])), O.l, O.l_mem⟩

abbrev closure : Frame V := widen O.frame (SubField.inclusion (G.generic.isClosure_algebraic F 𝒮 G.closed).1.le) (T.lift (G.generic.algebraic_le F 𝒮 G.closed)) <|
  SitedFieldEmbedding.ext fun _ _ X => T.emb.eq_iff.1 (((T.emb_lift ..).trans (SubField.incl_inclusion _ X)).trans (T.emb_lift (G.generic.inner_le F 𝒮) X).symm)

def consts : SitedFieldEmbedding k.lin O.closure.L := ((Maass.udiag 𝒮 Ω).comp k.incl).codRestrict _ fun _ _ X =>
  (G.generic.isClosure_algebraic F 𝒮 G.closed).1.le ((G.generic.isBounded_inner F 𝒮).const_le (SubField.subfieldUltrapower_udiag_iff.2 (k.incl_mem X)))

theorem isPure {C γ : ℝ} (C0 : 0 ≤ C) (top : O.frame.excess ⊤ ≤ γ) (h : ∀ Y, V.IsSub (O.frame.j Y) →
    -γ ≤ O.frame.excess (O.frame.j Y) ∧ V.irr (O.frame.j Y) ≤ C * (O.frame.excess (O.frame.j Y) + γ)) : O.closure.IsPure C γ := by
  refine ⟨G.generic.separablyClosed_algebraic F 𝒮 G.closed, fun u m => ?_, ?_, pure_widen _ _ _ C0 h⟩
  · obtain ⟨x, c, rfl⟩ := G.consts m
    obtain ⟨y, e⟩ := (range_graph_iff (G.generic.algebraic F 𝒮 G.closed).incl (y := ultraproductOpHom 𝒮 fun _ => x)).1 ((SubField.range_incl _).ge
      ((G.generic.isClosure_algebraic F 𝒮 G.closed).1.le ((G.generic.isBounded_inner F 𝒮).const_le ⟨_, inferInstance, fun _ => c, (graph_ultraproductOpHom ..).symm⟩)))
    exact ⟨y, T.ι_eq (e.symm.trans (Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact (T.emb_lift ..).symm)))⟩
  · refine le_of_eq_of_le ((tilt_eq_rise O.closure.kron (.id _) (X := ⊤)).trans ?_) top
    rw [rise_withLetters, Lax.map_top]; rfl

theorem exists_galois : ∃ D : O.closure.Galois, ∀ ⦃X : O.closure.L.Sub Unit⦄, (∀ γ, D.ρ (D.a γ) X = X) → ∃ Y, O.frame.j Y = O.closure.j X := by
  have : CompactSpace V.group := isCompact_iff_compactSpace.1 O.closed.isCompact
  let τ : Action V.group Ω := ⟨(G.ρ ·), G.ρ.one_apply, fun _ _ => G.ρ.mul_apply _ _, fun X => (G.ρ.continuous X).comp continuous_subtype_val⟩
  obtain ⟨H, _, _, _, _, _, π, ρ, -, onto, faithful, (eq : ∀ g, ρ (π g) = G.ρ g.1)⟩ := τ.exists_faithful
  have all {ι : Type} [Finite ι] (X : Ω.Sub ι) : (k ⊔ σ.range) X := G.gen.ge trivial
  obtain ⟨Γ, _, _, _, _, _, D, a, dense, act⟩ := G.generic.exists_group (F := F) le_rfl 𝒮 G.closed (U := H)
    ⟨fun g => (ρ g).toPartialFieldEmb _, fun _ _ _ => all _, fun _ => ρ.one_apply _, fun _ _ _ _ => ρ.mul_apply .., fun _ => ρ.continuous _,
      fun g h => faithful g fun ι _ X => h ι X (all X), by simp [← O.fixed, all, onto.forall, eq]⟩
  replace dense : DenseRange fun γ : J → V.group => a fun j => π (γ j)⁻¹ :=
    dense.mono ((Function.Surjective.piMap fun _ : J => onto.comp inv_surjective).range_comp a).ge
  have sub := G.generic.algebraic_le F 𝒮 G.closed
  refine ⟨⟨Γ, O.closed, D.action, _, dense, fun γ x => ?_, fun E l => ?_⟩, fun X h => ?_⟩
  · obtain ⟨b, p⟩ := ultraproductOpHom_surjective 𝒮 (up T.emb (up O.closure.j x))
    have e : SubField.incl _ x.graph = ulim 𝒮 (b · |>.graph) := by rw [← graph_ultraproductOpHom, p, graph_ofFEmb, graph_ofFEmb]; exact (T.emb_lift sub _).symm
    refine T.ι_move T _ p ?_
    rw [graph_ofFEmb, graph_ofFEmb]
    exact ((T.emb_lift sub _).trans (D.incl_action ..)).trans <| (congrArg (D _ ·) e).trans <| (act _ _ (fun _ => all _) (e ▸ SubField.incl_mem ..)).trans <|
      congrArg _ (funext fun j => congr($(eq (γ j)⁻¹) (b j).graph))
  · have low : G.generic.inner F 𝒮 ≤ G.generic.algebraic F 𝒮 G.closed := (G.generic.isClosure_algebraic F 𝒮 G.closed).1.le
    have const := (G.generic.isBounded_inner F 𝒮).const_le
    have := exact_preimage (const.trans low)
    exact (Exact.hasProducts ((SubField.uprod 𝒮 fun _ => k).preimage (G.generic.algebraic F 𝒮 G.closed).incl)
      fun _ _ _ x => l (D.fixed_action.ge ⟨low (const x), const x⟩)).lin
  have m := D.fixed_action.le (D.action.fixed_apply.2 fun g => dense.induction_on g (isClosed_eq (D.action.continuous X) continuous_const) h)
  exact ((G.generic.inner F 𝒮).exists_incl m.2).imp fun Y e => T.emb.eq_iff.1 (((T.emb_lift (G.generic.inner_le F 𝒮) _).trans e).trans (T.emb_lift sub _).symm)

theorem galois : Nonempty O.closure.Galois := O.exists_galois.nonempty

theorem of_fixes [A.IsNormal] {X} (h : A.Fixes V.group (O.closure.j X)) : ∃ Y, O.frame.j Y = O.closure.j X :=
  let ⟨D, H⟩ := O.exists_galois; H fun γ => O.closure.j.eq_iff.1 ((D.conj γ X).trans (h _ (γ · |>.2)))

end Grounds.Tames.Over
end FormsAsCovers.Summit.Closed
