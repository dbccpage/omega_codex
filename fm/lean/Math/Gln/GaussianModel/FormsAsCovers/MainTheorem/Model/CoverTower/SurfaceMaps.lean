import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ShtukaField
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.Square

noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand Grand.Count FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Powers.Cover
open Grand.Variety (late)
open FormsAsCovers.Cover.ClassField (sqMap)
open Over (Wide)

variable {L : Lin} [World L] [Arith L] {ι : Type} [Finite ι] {F F' : CoverField L} (le : F.field ≤ F'.field)

theorem sqMap_const (C : (Far.Const L).Sub ι) : sqMap le (F.sqConst C) = F'.sqConst C := by rw [← F.leg₁_const, FormsAsCovers.Cover.ClassField.sqMap_leg₁]; simp

theorem sqMap_swap (A : F.Sq.Sub ι) : F'.swap (sqMap le A) = sqMap le (F.swap A) :=
  CoverField.ext_legs (F'.swap.comp (sqMap le)) ((sqMap le).comp F.swap) (by simp) (by simp) A

theorem sqMap_flows (s t) : (F'.flows s t).comp (sqMap le) = (sqMap le).comp (F.flows s t) := SitedFieldEmbedding.ext fun _ _ => CoverField.ext_legs _ _ (by simp) (by simp)

theorem sight_sqMap (A : F.Sq.Sub ι) : F'.sight (sqMap le A) = F.sight A := CoverField.ext_legs (F'.sight.comp (sqMap le)) _ (by simp)
  (fun _ _ X => by simpa using (F'.to_frozen (SubField.inclusion le X)).unique (by simpa using F.to_frozen X)) A

theorem toField_sqMap (B : Shtuka.Base) (A : F.Sq.Sub ι) : Over.toField F' B (sqMap le A) = Over.toField F B A := by
  have e {ι : Type} [Finite ι] (X : F.lin.Sub ι) : Cover.Model.toClosure F' (SubField.inclusion le X) = Cover.Model.toClosure F X :=
    (Shtuka.Kbar L).incl.isometry.injective (by simp)
  exact CoverField.ext_legs ((Over.toField F' B).comp (sqMap le)) _ (fun _ _ _ => by simp only [SitedFieldEmbedding.comp_apply, FormsAsCovers.Cover.ClassField.sqMap_leg₁, Cover.Model.toField_leg₁, e])
    (fun _ _ _ => by simp only [SitedFieldEmbedding.comp_apply, FormsAsCovers.Cover.ClassField.sqMap_leg₂, Cover.Model.toField_leg₂, e]) A

theorem over_sqMap {X : Sys F.Sq} (h : X.Over F.sqConsts ⊤) : (sysMap (sqMap le) X).Over F'.sqConsts ⊤ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨⟨C, -, rfl⟩, -, p⟩ := Sys.over_sys.1 h
  rw [sysMap_sys, Sys.over_sys, Emb.excess_hom_eq]; exact ⟨⟨C, trivial, (sqMap_const le C).symm⟩, trivial, p⟩

theorem forall_heights {p : Height F'.sqConsts ⊤ → Prop}
    (h : ∀ (e : SitedFieldEmbedding F'.Sq (ConstantUltralimit L)) a b, (⟨ConstantUltralimit L, (e.comp (sqMap le)).toPartialFieldEmb ⊤, le_top, @a⟩ : Height F.sqConsts ⊤) ∈ F.sqSizes → p ⟨ConstantUltralimit L, e.toPartialFieldEmb ⊤, le_top, @b⟩) :
    ∀ h ∈ F'.sqSizes, p h := by
  have k (e : SitedFieldEmbedding F'.Sq (ConstantUltralimit L)) (f : SitedFieldEmbedding F.Sq (ConstantUltralimit L)) (q : e.comp (sqMap le) = f) : ∀ a b,
      (⟨ConstantUltralimit L, f.toPartialFieldEmb ⊤, le_top, @a⟩ : Height F.sqConsts ⊤) ∈ F.sqSizes → p ⟨ConstantUltralimit L, e.toPartialFieldEmb ⊤, le_top, @b⟩ := q ▸ h e
  have m := F.forall_sqSizes.1 fun _ => id
  exact F'.forall_sqSizes.2 ⟨k F'.sight F.sight (SitedFieldEmbedding.ext fun _ _ => sight_sqMap le) _ _ m.1,
    k (F'.sight.comp F'.swap) (F.sight.comp F.swap) (SitedFieldEmbedding.ext fun _ _ _ => by simp [sqMap_swap, sight_sqMap]) _ _ m.2⟩

theorem exists_height : ∀ h ∈ F'.sqSizes, ∃ k ∈ F.sqSizes, (∀ X s δ, k.matrixSizes X s δ → h.matrixSizes (InvertibleMatrixClass.emb (sqMap le) X) s δ) ∧
    (∀ X T, h.tilt (sysMap (sqMap le) X) T = k.tilt X T) ∧ ∀ (A : F.Sq.Sub (Unit ⊕ Unit)) T, tiltHt T (h.emb (sqMap le A)) = tiltHt T (k.emb A) :=
  forall_heights le fun e _ _ m => ⟨_, m, fun X s δ h => ⟨InvertibleMatrixClass.over_top, by simpa only [InvertibleMatrixClass.map_toPartialFieldEmb, InvertibleMatrixClass.emb_comp] using h.2⟩,
    fun X T => by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [Height.tilt_sys], by simp⟩

variable {I : Type} {l : Filter I} {X Y : I → InvertibleMatrixClass F.Sq} {h : Height F'.sqConsts ⊤}

theorem within_sqMap {s} (k : ∀ h ∈ F.sqSizes, h.matrixSizes.Within l X s) (m : h ∈ F'.sqSizes) : h.matrixSizes.Within l (InvertibleMatrixClass.emb (sqMap le) <| X ·) s :=
  let ⟨_, n, e, _⟩ := exists_height le h m; fun ε p => (k _ n ε p).mono fun _ => e _ _ _

theorem agree_sqMap (k : ∀ h ∈ F.sqSizes, h.matrixSizes.Agree l X Y) (m : h ∈ F'.sqSizes) :
    h.matrixSizes.Agree l (InvertibleMatrixClass.emb (sqMap le) <| X ·) (InvertibleMatrixClass.emb (sqMap le) <| Y ·) :=
  let ⟨_, n, e, _⟩ := exists_height le h m; fun ε p => (k _ n ε p).mono fun _ x => by simpa only [emb_div] using e _ _ _ x

theorem agree_sqUnits (𝓣 : F.Two) (𝓤 : F'.Two) (ψ) (m : h ∈ F'.sqSizes) : h.matrixSizes.Agree late (InvertibleMatrixClass.emb (sqMap le) <| 𝓣.sqUnits ψ ·) (𝓤.sqUnits ψ) := by
  let 𝓥 : F'.Two := ⟨fun i => InvertibleMatrixClass.emb (SubField.inclusion le) (𝓣.x i), fun t => (𝓣.tendsto t).congr fun i => by
    simp only [← InvertibleMatrixClass.emb_comp]; congr 3; exact SitedFieldEmbedding.ext fun _ _ _ => by simp⟩
  have e i : InvertibleMatrixClass.emb (sqMap le) (𝓣.sqUnits ψ i) = 𝓥.sqUnits ψ i := by
    have k t j : InvertibleMatrixClass.emb (sqMap le) (InvertibleMatrixClass.emb (F.sqScaling.emb t) (𝓣.legs j i)) = InvertibleMatrixClass.emb (F'.sqScaling.emb t) (𝓥.legs j i) := by
      simp only [CoverField.Two.legs, 𝓥, ← InvertibleMatrixClass.emb_comp]; congr 2; exact SitedFieldEmbedding.ext fun _ _ _ => by fin_cases j <;> simp
    simp only [Powers.Cover.units, map_prod, emb_div, k]
  have a : Powers.Cover.seen F'.height₁ = InvertibleMatrixClass.emb F'.sight := rfl
  have b : Powers.Cover.seen F'.height₂ = InvertibleMatrixClass.emb (F'.sight.comp F'.swap) := rfl
  have key {σ : SitedFieldEmbedding F'.lin (ConstantUltralimit L)} {α : SitedFieldEmbedding F'.Sq (ConstantUltralimit L)} {β : SitedFieldEmbedding F'.Sq F'.Sq} {γ : SitedFieldEmbedding F'.lin F'.Sq} {X}
      (h : ∀ (ι : Type) [Finite ι] (A : F'.lin.Sub ι), σ A = α (β (γ A))) : InvertibleMatrixClass.emb σ X = InvertibleMatrixClass.emb α (InvertibleMatrixClass.emb β (InvertibleMatrixClass.emb γ X)) := by
    rw [show σ = α.comp (β.comp γ) from SitedFieldEmbedding.ext h, InvertibleMatrixClass.emb_comp, InvertibleMatrixClass.emb_comp]
  have one : ∀ h ∈ F'.sqSizes, ∀ j t, ∃ Z, ∀ 𝓤 : F'.Two, Sees h (fun i => InvertibleMatrixClass.emb (F'.sqScaling.emb t) (𝓤.legs j i)) Z := by
    refine F'.forall_sqSizes.2 ⟨Fin.forall_fin_two.2 ⟨fun t => ⟨_, fun 𝓤 => (𝓤.tendsto_leg₁ t.log).congr fun _ => congrArg (disc · _) ?_⟩,
      fun t => ⟨_, fun 𝓤 => (𝓤.tendsto_leg₂ t.log).congr fun _ => congrArg (disc · _) ?_⟩⟩,
      Fin.forall_fin_two.2 ⟨fun t => ⟨_, fun 𝓤 => (𝓤.tendsto_leg₂ t.log).congr fun _ => congrArg (disc · _) ?_⟩,
      fun t => ⟨_, fun 𝓤 => (𝓤.tendsto_leg₁ t.log).congr fun _ => congrArg (disc · _) ?_⟩⟩⟩
    all_goals
      first | refine .trans ?_ (DFunLike.congr_fun a _).symm | refine .trans ?_ (DFunLike.congr_fun b _).symm
      exact key fun _ _ _ => by simp
  choose Z k using one h m
  have all (𝓤 : F'.Two) : Sees h (𝓤.sqUnits ψ) _ := .prod (fun j => (k j (ψ j + (|(ψ j : ℝ)| + 1)) 𝓤).div (k j (|(ψ j : ℝ)| + 1) 𝓤)) .univ
  simpa only [e] using (all 𝓥).agree (all 𝓤)

variable {n : ℕ} [HasField n] [NeZero n]

structure Surface.Hom (S₀ S : Surface L n) where
  le : S₀.F.field ≤ S.F.field
  index : ℕ ↪ ℕ
  agrees (χ) : ∀ h ∈ S.F.sqSizes, h.matrixSizes.Agree late (InvertibleMatrixClass.emb (sqMap le) <| S₀.unit χ ·) (S.unit (χ.mapDomain index))

namespace Surface.Hom
variable {S₀ S : Surface L n} (f : S₀.Hom S)

def wide : Wide n →+ Wide n := .prodMap (.id _) (Finsupp.mapDomain.addMonoidHom f.index)

abbrev place (q : Pair n × (ℕ → ℝ)) : Pair n × (ℕ → ℝ) := (q.1, q.2 ∘ f.index)

theorem extra_comp (y χ) : Over.extra (y ∘ f.index) χ = Over.extra y (χ.mapDomain f.index) := (Finsupp.linearCombination_mapDomain ..).symm

theorem val_place (q) : Over.val (f.place q) = (Over.val q).comp f.wide := AddMonoidHom.ext fun φ => congrArg (q.1.val φ.1 + ·) (f.extra_comp q.2 φ.2)

theorem maps : S₀.factor.Maps S.factor (sqMap f.le) (.map id (Finsupp.mapDomain f.index)) where
  negligible {Z} z δ p := by
    obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p S.F.sqSizes.card
    refine Eventually.mono (z ε e) fun i h => ⟨over_sqMap f.le h.1,
      (Finset.sum_le_card_nsmul _ _ ε fun k m => ?_).trans (by simpa using small.le)⟩
    obtain ⟨_, m, -, e, -⟩ := exists_height f.le k m
    exact (e ..).trans_le ((Count.Sizes.le_tilt _ m _ zero_le_one).trans h.2)
  agrees {ψ a} k h m := by
    have := agree_sqMap f.le k m
    simp only [InvertibleMatrixClass.emb_matrixClass, map_mul] at this
    exact this.trans ((agree_sqUnits f.le S₀.two S.two ψ.1 m).mul (f.agrees ψ.2 h m))

theorem _root_.FormsAsCovers.Summit.Total.sqMap_comp {G : CoverField L} (le : F.field ≤ F'.field) (l : F'.field ≤ G.field) : (sqMap l).comp (sqMap le) = sqMap (le.trans l) :=
  have e {ι : Type} [Finite ι] (X : F.lin.Sub ι) : SubField.inclusion l (SubField.inclusion le X) = SubField.inclusion (le.trans l) X := G.incl.isometry.injective (by simp)
  SitedFieldEmbedding.ext fun _ _ => CoverField.ext_legs _ _ (by simp [e]) (by simp [e])

def trans {S' : Surface L n} (g : S.Hom S') : S₀.Hom S' := ⟨f.le.trans g.le, f.index.trans g.index, fun χ h m => by
  simpa only [← InvertibleMatrixClass.emb_comp, sqMap_comp, ← Finsupp.mapDomain_comp] using! (agree_sqMap g.le (f.agrees χ) m).trans (g.agrees _ h m)⟩

end Surface.Hom

theorem Surface.within (S : Surface L n) (i : ℕ) : ∃ s ≥ 0, ∀ t, |t| ≤ 1 → ∀ h ∈ S.F.sqSizes, h.matrixSizes.Within late (S.unit (.single i t)) s :=
  (S.steady i).imp fun _ => .imp_right fun w t l h m => Sizes.Agree.within (by simpa using ((S.two.isUnits_sq.agrees_one h m).mul (S.isUnits.agrees_rep _ h m))) (w t l h m)

theorem Surface.exists_join (S : ℕ → Surface L n) (𝓜 : F.Moderate) (le : ∀ j, (S j).F.field ≤ F.field) :
    ∃ (T : Surface L n) (f : ∀ j, (S j).Hom T), T.F = F ∧ ∀ i, ∃ j k, (f j).index k = i := by
  classical
  let 𝓣 : F.Two := ⟨fun i => InvertibleMatrixClass.emb (SubField.inclusion (le 0)) ((S 0).two.x i), fun t => ((S 0).two.tendsto t).congr fun i => by
    simp only [← InvertibleMatrixClass.emb_comp]; congr 3; exact SitedFieldEmbedding.ext fun _ _ _ => by simp⟩
  obtain ⟨c, single⟩ : ∃ c : (ℕ →₀ ℝ) →ₗ[ℚ] ℕ →₀ ℕ →₀ ℝ, ∀ j χ, c (χ.mapDomain (Nat.pair j)) = .single j χ :=
    ⟨Finsupp.lsum ℕ fun i => Finsupp.lsingle i.unpair.1 ∘ₗ Finsupp.lsingle i.unpair.2, fun j χ => by
      induction χ using Finsupp.induction_linear with
      | zero => simp
      | add a b p q => simp only [Finsupp.mapDomain_add, map_add, p, q, Finsupp.single_add]
      | single i t => simp⟩
  let v (j χ i) := InvertibleMatrixClass.emb (sqMap (le j)) ((S j).unit χ i)
  let u (χ i) := ∏ j ∈ (c χ).support, v j (c χ j) i
  have prod {I : Type} {l : Filter I} {h : Height F.sqConsts ⊤} {X Y : ℕ → I → InvertibleMatrixClass F.Sq} (k : ∀ j, h.matrixSizes.Agree l (X j) (Y j)) (s : Finset ℕ) :
      h.matrixSizes.Agree l (∏ j ∈ s, X j ·) (∏ j ∈ s, Y j ·) := by
    induction s using Finset.cons_induction with
    | empty => exact fun ε p => .of_forall fun _ => by simpa using h.matrixSizes.mono h.matrixSizes.one p.le p.le
    | cons j s _ ih => simpa only [Finset.prod_cons] using (k j).mul ih
  have self {h} (m : h ∈ F.sqSizes) j χ : h.matrixSizes.Agree late (v j χ) (v j χ) := agree_sqMap _ (fun h m => by simpa using (S j).isUnits.agrees_rep χ h m) m
  have wide {h} (m : h ∈ F.sqSizes) {χ s} (l : (c χ).support ⊆ s) : h.matrixSizes.Agree late (u χ) (∏ j ∈ s, v j (c χ j) ·) := by
    simpa only [Finset.prod_ite_mem, Finset.inter_eq_right.2 l] using prod (h := h) (l := late) (X := fun j i => if j ∈ (c χ).support then v j (c χ j) i else 1)
      (Y := fun j => v j (c χ j)) (fun j => by
        split_ifs with k
        exacts [self m _ _, by simpa [Finsupp.notMem_support_iff.1 k] using agree_sqMap (le j) (S j).isUnits.agrees_one m]) s
  have one {h} (m : h ∈ F.sqSizes) j χ : h.matrixSizes.Agree late (u (χ.mapDomain (Nat.pair j))) (v j χ) := by
    simpa [single] using wide m (χ := χ.mapDomain (Nat.pair j)) (s := {j}) (single j χ ▸ Finsupp.support_single_subset)
  have U : Volume.IsUnits F.sqScaling F.sqSizes late u := by
    refine ⟨fun {h} m χ => ?_, fun m a b => ((wide m (map_add c a b ▸ Finsupp.support_add)).trans ?_).trans
      ((wide m (Finset.subset_union_left (s₂ := (c b).support))).mul (wide m (Finset.subset_union_right (s₁ := (c a).support)))).symm, fun m χ t p =>
        (wide m (s := (c χ).support) (map_smul c t χ ▸ Finsupp.support_smul)).trans ?_⟩
    · unfold u
      induction (c χ).support using Finset.cons_induction with
      | empty => exact ⟨0, by simpa using Sizes.Within.const h.matrixSizes.one⟩
      | cons j s _ ih =>
        obtain ⟨k, n, e, -⟩ := exists_height (le j) h m
        simpa only [Finset.prod_cons] using Sizes.Bounded.mul (((S j).isUnits.bounded n (c χ j)).imp fun _ w ε p => (w ε p).mono fun _ => e _ _ _) ih
    · simpa only [map_mul, Finset.prod_mul_distrib, map_add, Finsupp.add_apply] using
        prod (fun j => agree_sqMap (le j) (fun _ m => (S j).isUnits.add m (c a j) (c b j)) m) ((c a).support ∪ (c b).support)
    · simpa only [u, v, map_prod, map_smul, Finsupp.smul_apply, ← InvertibleMatrixClass.emb_comp, CoverField.sqScaling_emb, sqMap_flows] using
        prod (fun j => agree_sqMap (le j) (fun _ m => (S j).isUnits.flow m (c χ j) t p) m) (c χ).support
  refine ⟨⟨F, 𝓜, 𝓣, ?_, u, U, fun h m χ => prod (fun j => agree_sqMap (le j) (fun h m => (S j).cauchy h m _) m) _, fun i => ?_⟩,
    fun j => ⟨le j, ⟨Nat.pair j, fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun χ h m => (one m j χ).symm⟩, rfl, fun i => ⟨_, _, i.pair_unpair⟩⟩
  · convert (S 0).imitates using 2
    rw [← InvertibleMatrixClass.emb_comp]; congr 2; exact SitedFieldEmbedding.ext fun _ _ _ => by simp
  · refine ((S i.unpair.1).within i.unpair.2).imp fun s => .imp_right fun w t l h m => Sizes.Agree.within ?_ (within_sqMap (le _) (w t l) m)
    simpa using (𝓣.isUnits_sq.agrees_one h m).symm.mul (one m i.unpair.1 (.single i.unpair.2 t))

end FormsAsCovers.Summit.Total
