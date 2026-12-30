import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Algebraic
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Existence
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Leaves
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Galois
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Main
import Gln.GaussianModel.RankTwo.Leaf.Heights.NormalBasisApproximation

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Series Leaf Orbits.Galois
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L Ω K K' : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K']
  {ι κ : Type} [Finite ι] [Finite κ]

theorem rkMod_reindex_eq (θ) (e : ι ≃ κ) (M : K.Mod ι) : rkMod θ (M.reindex e) = rkMod θ M := by
  simpa [rkMod, Lin.Sub.reindex_inf] using congrArg (· / θ) (len_reindex e (M ⊓ ball 0) (ball θ))

theorem algebraic_mono {𝒜 : Line τ Ω} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} {X r D D'} (h : V.Algebraic X r D) (l : ∀ m, D m ≤ D' m) : V.Algebraic X r D' :=
  fun m p t z 𝒰 u => (h m p t z 𝒰 u).mono fun _ h δ d => (h δ d).mono fun _ ⟨E, d, β, s, k⟩ => ⟨E, d, β, s.mono fun _ s => ⟨{ s.1 with le := s.1.le.trans (l m) }, s.2⟩, k⟩

theorem typical_tendsto_test {E : SubField Ω} (p : IsPart E) {good : Set (PrimePlace L)} {K : good → Lin} [∀ x, Tensor (K x)] [∀ x, ValuedField (K x)] (σ : ∀ x, PartialFieldEmb E (K x))
    (h : ∀ {n m} (f : Mat (Fin n) (Fin m)) {X θ ε}, E X → 0 < θ → 0 < ε →
      ∀ᶠ x in likely W.primes, ∀ h, rk (X.map f) ≤ test θ f (σ ⟨x, h⟩ X) + ε) :
    ∀ᶠ F in typicalFar W, ∀ x : F.I → good, (∀ᶠ i in F.𝒰, (x i).1 = (F.p i, F.v i)) → ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X}, E X →
      ∀ s > 0, Tendsto (fun i => test s f (σ (x i) X)) F.𝒰 (𝓝 (rk (X.map f))) := by
  obtain ⟨D, c, le, -, near⟩ := p.exists_dense
  have : ∀ᶠ F in typicalFar W, ∀ (n m k : ℕ) (f : Mat (Fin n) (Fin m)), ∀ X ∈ {X | D X}, ∀ᶠ i in F.𝒰, ∀ h,
      rk (X.map f) ≤ test (1 / (k + 1)) f (σ ⟨(F.p i, F.v i), h⟩ X) + 1 / (k + 1) := by
    simp only [eventually_countable_forall]
    exact fun n m k f => (eventually_countable_ball (c _)).2 fun X d =>
      typicalFar_of_most (most_le_likely (h f (le d) Nat.one_div_pos_of_nat Nat.one_div_pos_of_nat))
  refine this.mono fun F h x e ι κ _ _ f X m s s0 => tendsto_order.2 ⟨fun a l => ?_, fun a l => .of_forall fun _ => (test_le_rk_map ..).trans_lt (by rwa [← PHom.map_map _ _ m, PartialRankEmbedding.rk_eq _ (E.map m)])⟩
  have δ : 0 < (rk (X.map f) - a) / 3 := by linarith
  obtain ⟨g, Z, z, d⟩ := near m _ δ
  obtain ⟨k, small⟩ := exists_nat_one_div_lt (lt_min s0 δ)
  rw [lt_min_iff] at small
  obtain ⟨f', r⟩ : ∃ f', ∀ {K : Lin} (Z : K.Sub ι), (Z.reindex (Finite.equivFin ι)).map f' = (Z.map f).reindex (Finite.equivFin κ) :=
    ⟨(Mat.pull (Finite.equivFin κ).symm).comp (f.comp (.pull (Finite.equivFin ι))), fun Z => by
      rw [← Lin.Sub.map_map, ← Lin.Sub.map_map, ← Lin.Sub.reindex_eq_map, ← (Finite.equivFin ι).symm_symm, ← Lin.Sub.reindex_eq_map]; simp⟩
  filter_upwards [h _ _ k f' (Z.reindex (Finite.equivFin ι)) (D.comap z), e] with i h e
  generalize x i = x at e
  obtain ⟨_, x⟩ := x; subst e
  have h := h x
  rw [r, PHom.map_reindex _ _ (le z), test_eq_rkMod, lat_reindex, r, rkMod_reindex_eq, ← test_eq_rkMod, rk_reindex] at h
  have b := (abs_le.1 ((abs_test_sub_le (θ := s) f (σ ⟨_, x⟩ X) (σ ⟨_, x⟩ (perm g Z))).trans (distMod_le_dist ..))).1
  rw [(σ _).dist_eq m (E.perm_mem g (le z)), (σ _).map_perm g (le z), test_perm] at b
  have := (abs_le.1 ((abs_rk_sub_le (X.map f) ((perm g Z).map f)).trans (dist_map_le ..))).2
  rw [← Hom.map_map, Emb.rk_eq] at this
  linarith [test_mono f (σ ⟨_, x⟩ Z) small.1.le]

theorem graph_inv_unit {K : Lin} (u : (K.Map ι ι)ˣ) : u⁻¹.1.graph = u.1.graph.relSymm := Lin.Sub.rel_ext fun x y => by
  suffices u⁻¹.1 x = y ↔ u.1 y = x by simpa
  exact ⟨fun e => e ▸ congr($u.mul_inv x), fun e => e ▸ congr($u.inv_mul y)⟩

theorem exists_part_units {J : Type*} [Countable J] {E : SubField K} (p : IsPart E) (u : J → (K.Map Unit Unit)ˣ) (f : ∀ j, finitary (u j).1.graph) :
    ∃ N, IsPart N ∧ E ≤ N ∧ ∀ j, N.HasMap (u j).1 ∧ N.HasMap (u j)⁻¹.1 := by
  have := (Set.countable_range u).to_subtype
  refine ⟨_, p.sup (.gen (A := fun a : Set.range u => a.1.1.graph) (Set.forall_subtype_range_iff.2 f)), le_sup_left, fun j => ?_⟩
  have := SubField.gen_le.1 (le_sup_right (a := E) (b := .gen fun a : Set.range u => a.1.1.graph)) ⟨_, j, rfl⟩
  exact ⟨this, by rw [Class.HasMap, graph_inv_unit]; exact Class.relSymm _ this⟩

structure Series.Shape.Within (D : Shape W) (O : SubField L) : Prop where
  step (a) : O (D.step a)
  C (s) : O (D.C.polys Unit s)
  P (s) : O (D.P.polys Unit s)

theorem Series.Derivatives.nonempty_map {F : Far W} [F.Principal] [Countable F.I] {P : F.Polys} {B c} {emb : PartialFieldEmb (ground P B c) K} {x p D k} (h : Derivatives emb x p D k)
    {N : SubField K} {θ : PartialFieldEmb N K'} (v : θ.IsValued) (mem) (u : ∀ a, N.HasMap (h.U a).1 ∧ N.HasMap (h.U a)⁻¹.1) {O} (w : D.Within O) {x' : Galois.Point L K'}
    (e : ∀ {X : L.Sub Unit}, O X → N (x X) ∧ x' X = θ (x X)) : Nonempty (Derivatives (compose θ emb mem) x' p D k) := by
  have mul {a b : K.Map Unit Unit} (m : N.HasMap a) (n : N.HasMap b) (e : a.comp b = 1) : (θ.onMap a).comp (θ.onMap b) = 1 := Lin.Map.graph_injective <| by
    rw [show 1 = θ.onMap (1 : K.Map Unit Unit) by simp, ← e, θ.graph_onMap (m.comp n), Lin.Map.graph_comp, Lin.Map.graph_comp, θ.map_relComp m n, θ.graph_onMap m, θ.graph_onMap n]
  have fix (a) {X} (o : O X) (i : (h.U a).1.image (x X) = x X) : (θ.onMap (h.U a).1).image (x' X) = x' X := by rw [(e o).2, ← θ.map_image (u a).1 (e o).1, i]
  refine ⟨fun a => ⟨θ.onMap (h.U a).1, θ.onMap (h.U a)⁻¹.1, mul (u a).1 (u a).2 (h.U a).mul_inv, mul (u a).2 (u a).1 (h.U a).inv_mul⟩,
    fun a => θ.graph_onMap (u a).1 ▸ (h.finitary a).imp fun _ => .imp_right (θ.on (u a).1), fun a => θ.graph_onMap (u a).1 ▸ θ.on (u a).1 (h.off a), fun a => ?_,
    fun a => fix a (w.step a) (h.image_step a), fun a _ z => fix a (w.C _) (h.image_polys a z), fun s J J' t _ j a b c => le_of_eq_of_le ?_ (h.bound s j a b c)⟩
  · have := congrArg (v.mod ·) (h.act_ball a)
    simp only [act_eq_relImage, θ.graph_onMap (u a).1] at this ⊢
    rwa [PHom.map_relImage _ (Class.submoduleClass_sub (u a).1) (by simp), v.mod_sub (u a).1, v.mod_ball] at this
  have m (a) (i : a ∈ s) := N.sup (e (w.step a)).1 (mem (j a i).2.2.2.1)
  rw [← θ.exc_apply_apply (e (w.P t)).1 (Class.finsetInf _ fun a i => (u a).1.preimage (m a i)), PHom.map_finsetInf _ fun a i => (u a).1.preimage (m a i), (e (w.P t)).2]
  exact congrArg _ (Finset.inf_congr rfl fun a i => by rw [θ.map_preimage (u a).1 (m a i), θ.map_sup (e (w.step a)).1 (mem (j a i).2.2.2.1), (e (w.step a)).2]; rfl)

variable [HasCopies L] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {F₀ : Far W} [F₀.Principal] {f₀ : SitedFieldEmbedding S.const.lin F₀.K} {Θ : Theta L}
  {Q : Square Θ} [Q.Taylor] [Q.HasMembers Y] {Λ : Link R F₀ f₀} (γ : Λ.Good Q) {j : SitedFieldEmbedding L F₀.K.Res} {shapes : Set (Shape W)} (𝒱 : Λ.Valuations Q j shapes)
  (j_eq : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), j X = red (F₀.limit.lim fun _ => X))

variable (shapes) in
def HasJensenShapes (Ψ : Frame W (.N τ)) (O : SubField L) : Prop := (∀ D ∈ shapes, D.Within O) ∧ ∃ g T, Jensen.Far.ShapesDefinedOverSubfield Ψ ((Grid.levels W).move g) T shapes O ∧
  Disjoint Ψ.sites ((Grid.levels W).move g).sites ∧ Disjoint (Ψ.sites ∪ ((Grid.levels W).move g).sites) T ∧ T.Countable ∧ T.Infinite

include j_eq in
theorem Link.field_eq : (toLeaves γ).field = Λ.field.fibres ⊔ j.range :=
  le_antisymm (sInf_le fun _ _ => ⟨fun Z => SubField.sup_left (SubField.incl_mem _ Z), fun X => j_eq X ▸ SubField.sup_right (j.range_self X)⟩) <|
    sup_le (fun _ _ _ m => let ⟨Z, e⟩ := Λ.field.fibres.exists_incl m; e ▸ (toLeaves γ).up_mem Z)
      fun _ _ _ m => let ⟨X, e⟩ := (SitedFieldEmbedding.range_apply _).1 m; e ▸ j_eq X ▸ (toLeaves γ).red_lim_const_mem_field X

namespace Link.Valuations

def good : Set (PrimePlace L) :=
  {x | x ∈ 𝒱.valued.good ∧ Total.Suffices W j x Λ.field.fibres 𝒱.H ∧ 𝒱.valued.least ≤ x.1 ∧ 0 < ord (power W x.1 1) x.2 ∧ 0 < Q.unit x}

variable (lines : HasLines R Λ.F) (rigged : HasJensenShapes shapes Λ.P.frame Λ.known)
include j_eq lines rigged

theorem exists_at (x : 𝒱.good) : ∃ A : (toLeaves γ).At (fun _ => 20) x, ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Z θ}, Λ.ground Z →
    test θ f (A.place.emb (Λ.leaves.field.toLin Z)) = test θ f ((𝒱.valued.point x x.2.1).emb Z) := by
  obtain ⟨x, good, enough, least, pos, unit⟩ := x
  obtain ⟨within, g, T, named, d, off, t, big⟩ := rigged
  rw [Λ.P.sites_frame] at d off
  generalize 𝒱.valued.point x good = U
  have D (a : shapes × ℕ+) := (U.derivatives least unit a.1 (𝒱.shapes_eq.ge a.1.2) a.2 a.2.pos).some
  have := (𝒱.names.countableShapes.mono 𝒱.shapes_eq.ge).to_subtype
  obtain ⟨N, part, le⟩ := exists_part_units (J := (shapes × ℕ+) × Fld) (Gauss.isPart_range 𝒱.valued.part U.emb) (fun a => (D a.1).U a.2) fun a => (D a.1).finitary a.2
  rw [PartialFieldEmb.range_le] at le
  obtain ⟨w⟩ := enough (compose U.emb 𝒱.emb 𝒱.mem) U.world 𝒱.le
    (fun _ _ _ h => ⟨(𝒱.emb_compatibility h).1, (congrArg (U.emb ·) (𝒱.emb_compatibility h).2).trans (U.emb_compatibility (𝒱.leBaseSubfield h))⟩) (fun _ _ _ _ f X _ => U.test_eq_testAt f X) part
    fun _ _ _ h => le.1 (𝒱.mem (𝒱.le h))
  let y := w.point.after j fun _ _ X => SubField.sup_right (j.range_self X)
  have eq {ι : Type} [Finite ι] {Z : F₀.K.Res.Sub ι} (z : Λ.field.fibres Z) : w.point Z = w.emb (U.emb (Λ.valued.res Z)) :=
    (w.point_eq z).trans (congrArg (w.emb <| U.emb ·) (𝒱.emb_eq z))
  have old {ι : Type} [Finite ι] {X : L.Sub ι} (k : Λ.known X) {Z} (e : (fibre Λ.F fun _ => X) = Z) : Λ.ground Z ∧ w.emb (U.emb Z) = y X := by
    have m := SubField.fibres_red (Λ.emb_compatibility k).1
    rw [← e, fibre, Series.value, ← (Λ.emb_compatibility k).2, ← Λ.valued.res_red (Λ.emb_compatibility k).1]
    exact ⟨Λ.res_mem m, (eq m).symm.trans (congrArg (w.point ·) (j_eq X).symm)⟩
  have zeros (n α ε) := old (Λ.isKnown.zeros n α ε) (Λ.P.carries_line.kernel (κ := Fin n) n α ε)
  have polys (n v) := old (Λ.isKnown.steps n v) (Λ.P.carries_line.polys (κ := Fin n) v)
  have mulBy (n m α ε) := old (Λ.isKnown.mulBy n m α ε) (Λ.P.graph_oper_line (κ := Fin n) (κ' := Fin m) (.mul (.root (Q := .N τ) (t := ε) (.adm α)))).symm
  have isPlace : IsPlace W x.1 x.2 y := fun _ _ _ _ _ f X => w.test_compatible f X
  obtain ⟨E, V, prime, abs, carries, ext⟩ := exists_place Λ.leaves.galois Λ.rich isPlace pos (𝒜 := Orbits.Cover.lineOf Λ.P.line)
    ⟨(zeros · · · |>.1), (polys · · |>.1), (mulBy · · · · |>.1)⟩ Λ.leaves.leaf.toFunctions (compose w.emb U.emb le.1) Λ.P.frame Λ.P.sites_frame
    (zeros · · · |>.2) (polys · · |>.2) (mulBy · · · · |>.2)
  let θ := compose (E.emb.toPartialFieldEmb ⊤) w.emb fun _ _ _ _ => trivial
  have valued : θ.IsValued := w.isValued.comp (τ := (E.emb.toPartialFieldEmb ⊤).toPartialRankEmbedding) (.of_test (.of_scalar fun _ => trivial) fun _ _ _ _ f X _ _ => E.test_eq f X) fun _ _ _ _ => trivial
  have ext' {ι : Type} [Finite ι] {Z : Λ.F.K.Res.Sub ι} (z : Λ.ground Z) : V.emb (Λ.leaves.field.toLin Z) = θ (U.emb Z) := ext z
  have up {ι : Type} [Finite ι] (Z : Λ.field.fibres.lin.Sub ι) : E.emb (w.point (Λ.field.fibres.incl Z)) = V.emb (Λ.down Z) := by
    rw [eq (SubField.incl_mem _ Z), ← Λ.leaves.field.toLin_incl (Λ.down Z), incl_down]; exact (ext (Λ.res_mem (SubField.incl_mem _ Z))).symm
  refine ⟨{ K := E.Ω, place := V, p_eq := prime, point := (w.point.push E.emb).restrict (field_eq γ j_eq).le, world := E.emb.toPoint.comp y, point_up := up
            point_old X := congrArg (E.emb <| w.point ·) (j_eq X).symm, test_compatible f X _ := isPlace.valuedExt E f X, point_act a := (carries a).symm
            share_le h _ := (h.hasPencils γ.long).share_le V.emb _ fun _ Z => ⟨(toLeaves γ).up_mem Z, up Z⟩, algebraic {_ _ _ α β} h p a b η q := ?_ },
    fun f Z t z => (congrArg (test t f) (ext' z)).trans (valued.test_eq (le.1 z) t f)⟩
  have (a) (m : a ∈ shapes) (k) (p : 0 < k) : Nonempty (Derivatives (compose θ U.emb le.1) (E.emb.toPoint.comp y) x.1 a k) :=
    (D (⟨a, m⟩, ⟨k, p⟩)).nonempty_map valued le.1 (fun b => le.2 (_, b)) (within a m) fun k => by
      rw [← U.emb_compatibility (𝒱.known_le k)]; exact ⟨le.1 (old k rfl).1, congrArg (E.emb ·) (old k rfl).2.symm⟩
  have through : Jensen.Far.Through (𝓛 := Λ.leaves.leaf) V (E.emb.toPoint.comp y) Λ.P.frame :=
    ⟨fun Ψ => prime ▸ abs ▸ (isPlace.valuedExt E).exists_acts pos Ψ, V.models.sites.trans Λ.P.sites_frame.symm, carries⟩
  refine algebraic_mono (D := fun m => α + 2 * β + 20 * m) ?_ fun m => by
    nlinarith [(Height.tilt_nonneg _ _ le_rfl).trans (a 0 le_rfl), (Height.tilt_nonneg _ _ le_rfl).trans (b 0 le_rfl)]
  exact Has.algebraic (h := h) (emb := compose θ U.emb le.1) lines through
    named d off t (by rwa [prime]) (fun k => congrArg (E.emb ·) (old k rfl).2) ext big p a b

include 𝒱 in
theorem exists_model (same : ∀ p, Θ.primes.div p = W.primes.div p) : ∃ 𝓜 : Model S Y F₀, 𝓜.toLeaves = toLeaves γ := by
  choose A e using 𝒱.exists_at γ j_eq lines rigged
  refine ⟨⟨toLeaves γ, Has.rank γ, field_eq γ j_eq ▸ 𝒱.rich, _, 𝒱.good, ?_, A, ?_⟩, rfl⟩
  · filter_upwards [typicalFar_of_ae (.of_forall fun p => (𝒱.valued.ae_good p).and (𝒱.enough p)), typical_hasUnit Q same] with F a ⟨c, u⟩
    filter_upwards [a, F.tendsto.eventually_ge_atTop 𝒱.valued.least, Grid.Action.ord_pos F, u.tendsto.eventually_const_lt u.pos] with i a l o u
    exact ⟨a.1, a.2, l, o, (div_pos_iff_of_pos_right o).1 u⟩
  refine (typical_tendsto_test (W := W) 𝒱.valued.part (fun x : 𝒱.good => (𝒱.valued.point x x.2.1).emb) fun f _ _ _ z p q => ?_).mono fun F h x l =>
    liouville_of_ground Λ.leaves.galois Λ.rich _ fun f _ z s p => (h x l f z s p).congr fun _ => (e _ f z).symm
  exact (likely_iff (Q := fun x => ∀ h, _ ≤ test _ f ((𝒱.valued.point x h).emb _) + _) |>.2 (by simpa using 𝒱.valued.liouville f z p q)).mono fun _ h k => h k.1

end RankTwoForms.Integers.Link.Valuations
