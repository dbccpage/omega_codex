import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.ThinCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Density
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CompositumFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.Subcurve

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal
open OpHom (ofFEmb)
open scoped Grand.Volume

theorem mem_of_generates {K F ι : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {x : ι → F} (h : Laurent.Generates (Sum.elim (emb K F) x)) {A : Subring F}
    (const : ∀ c, emb K F c ∈ A) (mem : ∀ i (g : 𝔖), g • x i ∈ A) (inv : ∀ u : Fˣ, u.1 ∈ A → u⁻¹.1 ∈ A) (closed : IsClosed (A : Set F)) (s) : s ∈ A := by
  let _ := Blur.Skoda.withConsts K F
  let E := ConstSubfield.adjoin (.range (Sum.elim (emb K F) x))
  obtain ⟨s, rfl⟩ : ∃ x, E.incl x = s := h.mem_range (.id _) E.incl (fun i => E.exists_incl (ConstSubfield.subset_adjoin ⟨i, rfl⟩)) s
  refine ConstSubfield.adjoin_induction (P := (· ∈ A)) ?_ (Set.forall_mem_range.2 const) (fun _ _ => add_mem) (fun _ _ => mul_mem) ?_ closed (E.incl_mem s)
  · rintro _ ⟨y | y, rfl⟩ g; exacts [by simpa using const (g • y), mem y g]
  · rintro _ ⟨u, rfl⟩ m; rw [Ring.inverse_unit]; exact inv u m

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Z} (𝓣 : (CoverField.of M).Two)

local notation "𝔽" => CoverField.of M

variable (M) in
theorem exists_spaces : ∃ A : ℕ → (𝔽).lin.Sub Unit, ∀ K : SubField (𝔽).lin, (𝔽).consts ≤ K → (∀ n, K (A n)) → ∀ {ι : Type} [Finite ι] (X : (𝔽).lin.Sub ι), K X := by
  obtain ⟨⟨A, m, -, -, gen⟩, z, dense⟩ := And.intro (FormsAsCovers.Cover.Link.exists_generator M) (TopologicalSpace.exists_dense_seq Z)
  choose B e using fun n => (𝔽).field.exists_incl (M.act.mem (z n) m)
  refine ⟨B, fun K const mem ι _ X => ?_⟩
  have le : M.field ≤ K.image (𝔽).incl := gen.trans <| Integers.fieldOf_le.2 <| .intro (fun _ _ X n => by
      obtain ⟨X, rfl⟩ := (𝔽).field.exists_incl ((𝔽).constants_le n); exact ⟨X, const ((𝔽).consts_iff.2 n), rfl⟩)
    fun u => dense.induction_on (p := fun u => K.image (𝔽).incl (M.act u A)) u (((K.image (𝔽).incl).closed Unit).preimage (M.act.continuous m)) fun n => ⟨_, mem n, e n⟩
  obtain ⟨Y, k, e⟩ := le ((𝔽).field.incl_mem X)
  exact (𝔽).incl.isometry.injective e ▸ k

theorem eventually_fixes_all : ∀ᶠ B in large 𝓣, ∀ s, Fixes B.2 s := by
  obtain ⟨A, gen⟩ := exists_spaces M
  choose y _ e _ using fun n => Op.exists_proj (exists_isCompl (A n)).choose_spec
  let x (i : Bool × ℕ) := ofFEmb (Closed.leg 𝔽 i.1) (y i.2)
  have gen : Laurent.Generates (Sum.elim (emb (Op (𝔽).sqConsts.lin) (Op (𝔽).Sq)) x) := fun φ K h => by
    have key (b) (s : Op (𝔽).lin) : K (φ (ofFEmb (Closed.leg 𝔽 b) s)).graph ↔ (K.preimage φ.toSitedFieldEmbedding).preimage (Closed.leg 𝔽 b) s.graph := by
      rw [← OpHom.toFEmb_graph, graph_ofFEmb]; rfl
    have leg (b s) := (key b s).2 <| gen _ (fun _ _ X m => by
      obtain ⟨C, e⟩ := (𝔽).sqConsts.exists_incl (X := Closed.leg 𝔽 b X) (by cases b; exacts [const_leg₂ m, const_leg₁ m])
      have : φ.toSitedFieldEmbedding.comp (𝔽).sqConsts.incl = (φ.comp (emb _ _)).toSitedFieldEmbedding := ((OpHom.toFEmb_comp ..).trans (congrArg _ (OpHom.toFEmb_ofFEmb _))).symm
      exact Yoneda.range_le (φ.comp (emb _ _)) (h <| .inl ·) (this ▸ (SitedFieldEmbedding.range_apply _).2 ⟨C, congrArg (φ.toSitedFieldEmbedding ·) e⟩))
      (fun n => e n ▸ Class.map _ ((key b _).1 (h (.inr (b, n))))) _
    exact generates_legs φ K (Sum.forall.2 ⟨leg true, leg false⟩)
  filter_upwards [eventually_countable_forall.2 fun i => eventually_fixes 𝓣 (x i)] with B h s K R _ _ _ _ c A Z sub
  exact mem_of_generates gen (A := (A.exchange.fixedElements Z).comap c.hom.toRingHom) (fun a => show c.hom _ ∈ _ from c.const a ▸ Exchange.const_mem_fixedElements sub _)
    (fun i g => Set.mem_of_eq_of_mem (s := (A.exchange.fixedElements Z : Set R)) (c.hom.map_smul' g _) (Exchange.smul_mem_fixedElements g (h i c A sub)))
    (fun u => Exchange.inv_mem_fixedElements (x := u.map c.hom.toMonoidHom) sub) (Exchange.isClosed_fixedElements.preimage (AddMonoidHomClass.isometry_of_norm _ c.hom.rank_map).continuous) s

theorem eventually_base (R : Integers.Realisation M L') {𝓑} (m : 𝓑 ∈ large 𝓣) : ∃ (I : Type) (J : Jets L' I), J.IsLevel ∧ J.In R.curve.C.toClass R.curve.Alg ∧
    ∀ᶠ p : Copy L' L in R.ext.copies, ∃ B ∈ 𝓑, (∀ v, (𝔽).incl (B.2.P₂.J.V v) = p (J.V v)) ∧ ∀ i, (𝔽).incl (B.2.P₂.J.K i 0) = p (J.K i 0) := by
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 m
  have := c.to_subtype
  choose y e using fun s : S => sub s.2
  have t := Set.countable_range (y · |>.2)
  have holds (σ) := exists_holds (Y := withPowers 𝓣 (.range (y · |>.1))) σ ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨σ, d⟩ := exists_siteDoubling_disjoint t
  obtain ⟨X, x, h⟩ := holds σ
  obtain ⟨P⟩ := nonempty_polys M 𝓣 σ x
  obtain ⟨O⟩ := (P.valid_on (a := CoverField.leg₁ _)).nonempty (const_leg₁ <| P.const.V ·)
  obtain ⟨σ', d'⟩ := exists_siteDoubling_disjoint (t.union (countable_both O.cells))
  obtain ⟨X', x, h'⟩ := holds σ'
  obtain ⟨J, level, mem, most⟩ := eventually_polys R 𝓣 σ' x
  refine ⟨_, J, level, mem, most.mono fun p ⟨P', same⟩ => ?_⟩
  obtain ⟨O'⟩ := (P'.valid_on (a := CoverField.leg₂ _)).nonempty (const_leg₂ <| P'.const.V ·)
  rw [Set.disjoint_union_left] at d'
  refine ⟨⟨_, O, O', d'.2, h, h'⟩, l fun s m => (e ⟨s, m⟩).subset ⟨⟨_, rfl⟩, Disjoint.subset_compl_right (s := .range (y · |>.2)) ?_ ⟨_, rfl⟩⟩, same⟩
  rw [both, image_prod (A := O.cells) (B := O'.cells) d'.2, Set.union_union_union_comm]; exact d.union_right d'.1

end FormsAsCovers.Summit.Prime.Yoneda
