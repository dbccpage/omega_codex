import Gln.GaussianModel.Varieties.Rounding.Ranks
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound Filter Topology
open scoped Freyd
variable {P : Type} [SmallCategory P] [Preadditive P] {C : Type*} [Category C] [Abelian C] [SemiLength C] {ρ ρ' : Ranks P}

variable (P) in
def realised : Set (Ranks P) := {ρ | ∃ (D : LenCat ℚ) (M : P ⥤ D), M.Additive ∧ ranks M = ρ}

def embeddingIso (M : P ⥤ C) [M.Additive] : Mat_.embedding P ⋙ Freyd.matLift M ≅ M :=
  NatIso.ofComponents (fun X => biproductUniqueIso fun _ : Unit => M.obj X) fun f =>
    show biproduct.matrix (fun _ _ : Unit => M.map f) ≫ _ = _ from biproduct.hom_ext' _ _ (by simp [biproduct.lift_desc])

variable [Linear ℚ P]

theorem mem_realised [Linear ℚ C] (M : P ⥤ C) [M.Additive] : ranks M ∈ realised P := by
  have := Freyd.essentiallySmall_mat (P := P)
  have : (Freyd.matLift M).Additive := {}
  obtain ⟨D, G, _, _, h⟩ := exists_shrink ℚ (Freyd.matLift M)
  refine ⟨D, Mat_.embedding P ⋙ G, inferInstance, .trans (funext fun m => ?_) (ranks_congr (M := Mat_.embedding P ⋙ Freyd.matLift M) (embeddingIso M))⟩
  exact ((m.map (Mat_.embedding P)).rank_map G).symm.trans ((h _).trans (Mat.rank_map ..))

def Mat.formula (m : Mat P) : Formula (Mat_ P) := image (m.map (Mat_.embedding P ⋙ Formula.of _)).hom

theorem realised_iff : ρ ∈ realised P ↔ ∃ ν : SemiLength (Formula (Mat_ P)), ∀ m, ν.len m.formula = ρ m := by
  constructor
  · rintro ⟨D, M, _, rfl⟩
    have : (Freyd.matLift M).Additive := {}
    refine ⟨.comap (Formula.lift (Freyd.matLift M)), fun m => (rank_map_eq_len (Formula.lift (Freyd.matLift M)) _).symm.trans ((Mat.rank_map ..).trans ?_)⟩
    exact congrFun (ranks_congr ((Mat_.embedding P).isoWhiskerLeft (Formula.liftIso _) ≪≫ embeddingIso M)) m
  · rintro ⟨ν, h⟩
    exact (funext h : ranks (Mat_.embedding P ⋙ Formula.of _) = ρ) ▸ mem_realised _

theorem combine_realised (h : ρ ∈ realised P) (h' : ρ' ∈ realised P) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : a • ρ + b • ρ' ∈ realised P := by
  obtain ⟨ν, h⟩ := realised_iff.1 h; obtain ⟨ν', h'⟩ := realised_iff.1 h'
  exact realised_iff.2 ⟨⟨fun X => a * ν.len X + b * ν'.len X, fun X => add_nonneg (mul_nonneg p (ν.len_nonneg X)) (mul_nonneg q (ν'.len_nonneg X)),
    (IsAdditive.const_mul ν.len_add a).add (IsAdditive.const_mul ν'.len_add b)⟩, by simp [h, h']⟩

theorem isClosed_realised : IsClosed (realised P) := isClosed_iff_ultrafilter.2 fun ρ U t mem => by
  have : Nonempty (SemiLength (Formula (Mat_ P))) := ⟨⟨0, by simp, by simp⟩⟩
  choose! ν h using fun ρ : Ranks P => (realised_iff (ρ := ρ)).1
  have lim (m) : Tendsto (fun x => (ν x).len m.formula) U (𝓝 (ρ m)) := (tendsto_pi_nhds.1 (tendsto_id.mono_left t) m).congr' (eventually_of_mem mem fun x k => (h x k m).symm)
  have (X : Formula (Mat_ P)) : ∃ y ≥ 0, Tendsto (fun x => (ν x).len X) U (𝓝 y) := by
    classical
    obtain ⟨K, Q, p, i, _, _, _⟩ := Formula.exists_subquotient X
    have le (ν : SemiLength (Formula (Mat_ P))) : len X ≤ ∑ j, ranks (Mat_.embedding P ⋙ Formula.of _) (.of (𝟙 (Q.X j))) := by
      grw [len_le_of_epi p, len_le_of_mono i, len_congr ((Formula.of _).mapIso Q.isoBiproductEmbedding ≪≫ (Formula.of _).mapBiproduct _)]
      simp only [ranks_of, CategoryTheory.Functor.map_id, rank_id, len_biproduct]; rfl
    obtain ⟨c, l⟩ := (tendsto_finsetSum .univ fun j _ => lim (.of (𝟙 (Q.X j)))).isBoundedUnder_le
    obtain ⟨y, m, k⟩ := (isCompact_Icc (a := 0) (b := c)).ultrafilter_le_nhds (U.map fun x => (ν x).len X)
      (le_principal_iff.2 ((eventually_map.1 l).mono fun x l => ⟨(ν x).len_nonneg X, (le _).trans l⟩))
    exact ⟨y, m.1, k⟩
  choose y pos hy using this
  exact realised_iff.2 ⟨⟨y, pos, fun S e => tendsto_nhds_unique (hy _) (((hy _).add (hy _)).congr fun x => ((ν x).len_add S e).symm)⟩,
    fun m => tendsto_nhds_unique (hy _) (lim m)⟩

variable (P) in
structure Chain where
  i : Fin 3
  X : P

namespace Chain

def maps (X Y : Chain P) : Submodule ℚ (X.X ⟶ Y.X) where
  carrier := {f | Y.i < X.i → f = 0}
  zero_mem' _ := rfl
  add_mem' a b l := by simp [a l, b l]
  smul_mem' _ _ a l := by simp [a l]

instance : SmallCategory (Chain P) where
  Hom X Y := maps X Y
  id X := ⟨𝟙 _, fun l => l.false.elim⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, fun l => (l.gt_or_lt Y.i).elim (by simp [g.2 ·]) (by simp [f.2 ·])⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)

instance instPreadditive : Preadditive (Chain P) where
  homGroup X Y := inferInstanceAs (AddCommGroup (maps X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp (C := P) ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add (C := P) ..)

instance : Linear ℚ (Chain P) where
  homModule X Y := inferInstanceAs (Module ℚ (maps X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp (C := P) (R := ℚ) ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul (C := P) (R := ℚ) ..)

abbrev term (i : Fin 3) : P ⥤ Chain P := { obj X := ⟨i, X⟩, map f := ⟨f, fun l => l.false.elim⟩ }
instance (i) : (term (P := P) i).Additive where

def step (i j : Fin 3) (l : i ≤ j := by decide) : term (P := P) i ⟶ term j :=
  ⟨fun X => ⟨𝟙 X, fun k => (k.not_ge l).elim⟩, fun _ _ f => Subtype.ext ((Category.comp_id f).trans (Category.id_comp f).symm)⟩

abbrev lift (F : ComposableArrows (P ⥤ C) 2) [∀ i, (F.obj i).Additive] : Chain P ⥤ C where
  obj X := (F.obj X.i).obj X.X
  map {X Y} f := if l : X.i ≤ Y.i then (F.obj X.i).map f.1 ≫ (F.map (homOfLE l)).app Y.X else 0
  map_id X := by simp [show (𝟙 X : X ⟶ X).1 = 𝟙 _ from rfl]
  map_comp {X Y Z} f g := by
    rw [show (f ≫ g).1 = f.1 ≫ g.1 from rfl]
    obtain a | a := lt_or_ge Y.i X.i; · simp [f.2 a]
    obtain b | b := lt_or_ge Z.i Y.i; · simp [g.2 b]
    simp only [a, b, a.trans b, dite_true, ← homOfLE_comp a b, Functor.map_comp]; simp

instance (F : ComposableArrows (P ⥤ C) 2) [∀ i, (F.obj i).Additive] : (lift F).Additive :=
  ⟨fun {X Y f g} => by dsimp only; split_ifs <;> simp [show (f + g).1 = f.1 + g.1 from rfl]⟩

def part (i : Fin 3) : Ranks (Chain P) →L[ℝ] Ranks P := .pi fun m => .proj (m.map (term i))

end Chain

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {K : Set E} {s : E →L[ℝ] ℝ}

structure IsCone (K : Set E) (s : E →L[ℝ] ℝ) : Prop where
  combine {x y : E} {a b : ℝ} : x ∈ K → y ∈ K → 0 ≤ a → 0 ≤ b → a • x + b • y ∈ K
  nonneg : ∀ x ∈ K, 0 ≤ s x
  compact : IsCompact (K ∩ {x | s x ≤ 1})

namespace IsCone
variable (h : IsCone K s)
include h

theorem inter {ι : Sort*} (f : ι → E →L[ℝ] ℝ) : IsCone (K ∩ {x | ∀ i, f i x = 0}) s :=
  ⟨fun x y p q => ⟨h.combine x.1 y.1 p q, fun i => by simp [x.2 i, y.2 i]⟩, fun x m => h.nonneg x m.1, Set.inter_right_comm .. ▸
    h.compact.inter_right (Set.ofPred_forall _ ▸ isClosed_iInter fun i => isClosed_eq (f i).continuous continuous_const)⟩

theorem convex : Convex ℝ (K ∩ {x | s x ≤ 1}) := .inter (fun _ x _ y _ _ p q _ => h.combine x y p q) (convex_halfSpace_le s.toLinearMap.isLinear 1)

theorem abs_le {f c : E →L[ℝ] ℝ} {ε : ℝ} (l : ∀ x ∈ K ∩ {x | s x ≤ 1}, |f x| ≤ c x + ε) {x} (m : x ∈ K) : |f x| ≤ c x + ε * s x := by
  refine ge_of_tendsto (x := 𝓝[>] s x) (((tendsto_id.const_mul ε).const_add (c x)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t (k : s x < t) => ?_)
  have p := (h.nonneg x m).trans_lt k
  have := l (t⁻¹ • x) ⟨by simpa using h.combine m m (inv_pos.2 p).le le_rfl, by simpa [inv_mul_le_iff₀ p] using k.le⟩
  simpa [abs_of_pos p, inv_mul_le_iff₀ p, mul_add, p.ne', mul_comm ε] using this

theorem exists_bound {f c : E →L[ℝ] ℝ} (nn : ∀ x ∈ K, 0 ≤ c x) (z : ∀ x ∈ K, c x = 0 → f x = 0) {ε : ℝ} (pos : 0 < ε) : ∃ k ≥ 0, ∀ x ∈ K, |f x| ≤ k * c x + ε * s x := by
  have o (x) (m : x ∈ K ∩ {x | s x ≤ 1} ∩ {x | ε ≤ |f x|}) : 0 < c x := (nn x m.1.1).lt_of_ne' fun e => pos.not_ge (by simpa [z x m.1.1 e] using m.2)
  obtain ⟨k, k0, l⟩ := ((h.compact.inter_right (isClosed_le continuous_const f.continuous.abs)).bddAbove_image
    (f.continuous.abs.continuousOn.div c.continuous.continuousOn fun x m => (o x m).ne')).exists_ge 0
  refine ⟨k, k0, fun _ => h.abs_le (c := k • c) fun x m => ?_⟩
  obtain a | a := le_total |f x| ε
  · exact le_add_of_nonneg_of_le (mul_nonneg k0 (nn x m.1)) a
  · exact le_add_of_le_of_nonneg ((div_le_iff₀ (o x ⟨m, a⟩)).1 (l _ ⟨x, ⟨m, a⟩, rfl⟩)) pos.le

end IsCone

theorem exists_factor [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (compact : IsCompact K) (convex : Convex ℝ K) (zero : 0 ∈ K) (D : E →L[ℝ] F) (y c : E →L[ℝ] ℝ)
    (h : ∀ u ∈ K, ∀ v ∈ K, D u = D v → y u - y v ≤ c u + c v) {ε : ℝ} (pos : 0 < ε) : ∃ χ : F →L[ℝ] ℝ, ∀ u ∈ K, |χ (D u) - y u| ≤ c u + ε := by
  let Z : E × E →L[ℝ] F × ℝ := (D.prod (y - c)).coprod (-D.prod (y + c))
  obtain ⟨f, a, l, k⟩ := geometric_hahn_banach_closed_point (x := (0, ε)) ((convex.prod convex).linear_image Z.toLinearMap) ((compact.prod compact).image Z.continuous).isClosed
    fun ⟨⟨u, v⟩, m, e⟩ => by
      obtain ⟨a, b⟩ : D u + -D v = 0 ∧ y u - c u + -(y v + c v) = ε := Prod.ext_iff.1 e
      linarith [h u m.1 v m.2 (add_neg_eq_zero.1 a)]
  have e (x : F) (t : ℝ) : f (x, t) = (f ∘L .inl ℝ F ℝ) x + t * f (0, 1) := by rw [← smul_eq_mul, ← map_smul]; exact (congrArg f (by simp)).trans (map_add ..)
  have l (u v) (m : u ∈ K) (m' : v ∈ K) : f (D u + -D v, y u - c u + -(y v + c v)) < f (0, ε) := (l _ ⟨(u, v), ⟨m, m'⟩, rfl⟩).trans k
  generalize f ∘L .inl ℝ F ℝ = g, f (0, 1) = α at e
  have p : 0 < α := by simpa [e, pos] using l 0 0 zero zero
  refine ⟨-α⁻¹ • g, fun u m => ?_⟩
  have a := l u 0 m zero; have b := l 0 u zero m
  simp only [e, map_zero, map_add, map_neg] at a b
  refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ p <;> simp only [smul_apply, smul_eq_mul, mul_sub, neg_mul, mul_neg, mul_inv_cancel_left₀ p.ne'] <;> linarith

end GaussianVarieties.Round
