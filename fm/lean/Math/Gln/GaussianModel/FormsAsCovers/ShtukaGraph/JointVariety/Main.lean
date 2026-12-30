import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Compositum
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.CubeEdges
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Points
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.LowerBound
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main
import Gln.GaussianModel.AllRanks.Variety.Shtukas
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection

noncomputable section
namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand Grand.Far Grand.Volume Grand.Toric FarHeightComposite
open Grand.Variety (late)
open Grand.Lower (push cube)
open FormsAsCovers.Powers (Factor Compositum)
open scoped Grand.Volume

theorem comap_comap {E E' E'' : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup E''] {d} (Y : Numbers E d) (f : E' →+ E) (g : E'' →+ E') :
    (Y.comap f).comap g = Y.comap (f.comp g) := by simp only [Numbers.comap, Chow.map_comp]; rfl

open GaussianFoundations.Laurent in
@[instance_reducible] def ratAlgebra {F : Type} [OpField F] (f : ℚ →+* F) : Algebra ℚ F :=
  have := (f.charZero_iff f.injective).1 inferInstance
  have := (algebraMap (Scalar F) F).charZero
  .compHom _ (Rat.castHom (Scalar F))

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

variable (L n) in
theorem exists_points (m : ℕ) [HasField m] [NeZero m] : ∃ B : Powers.Shtuka.Base, Nonempty (B.Point L n × B.Point L m) := by
  let x (i : ℕ × _) : FarPoint n := ⟨shrink n (i.1 ^ m), intDir i.2⟩
  let y (i : ℕ × _) : FarPoint m := ⟨shrink m (i.1 ^ n), intDir i.2⟩
  have far (k : ℕ) [NeZero k] : Tendsto (fun i : ℕ => (i : ℝ) ^ k) atTop atTop := (tendsto_pow_atTop (NeZero.ne k)).comp tendsto_natCast_atTop_atTop
  have : NeBot (Filter.comap (fun i : ℕ × _ × _ => (i.1, x (i.1, i.2.1), y (i.1, i.2.2))) (atTop ×ˢ generic (matrices L) n ×ˢ generic (matrices L) m)) :=
    (((basis_sets _).prod ((basis_sets _).prod (basis_sets _))).comap _).neBot_iff.2 fun ⟨a, b, c⟩ =>
      let ⟨i, a, ⟨α, b⟩, β, c⟩ := (Eventually.and a (((tendsto_shrink_stableRecedingFilter.comp (far m)).eventually (eventually_exists_int _ b)).and
        ((tendsto_shrink_stableRecedingFilter.comp (far n)).eventually (eventually_exists_int _ c)))).exists
      ⟨(i, α, β), a, b, c⟩
  have seq {D : Type} [Countable D] (l : Filter D) (h : l.NeBot) : ∃ (e : ℕ → D) (𝒰 : Ultrafilter ℕ), Tendsto e 𝒰 l :=
    have := l.nonempty_of_neBot
    (exists_surjective_nat D).imp fun e s => have := h.comap_of_surj s; ⟨.of (l.comap e), tendsto_iff_comap.2 (Ultrafilter.of_le _)⟩
  have count (K : Type) [Field K] [NumberField K] : Countable (NumberField.RingOfIntegers K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  obtain ⟨e, 𝒰, t⟩ := seq _ this
  rw [tendsto_comap_iff] at t
  have pos := t.fst.eventually_gt_atTop 0
  refine ⟨⟨𝒰, fun i => (((e i).1 : ℝ) ^ (m * n)).log, Real.tendsto_log_atTop.comp ((far _).comp t.fst)⟩,
    ⟨_, t.snd.fst, tendsto_nhds_of_eventually_eq (pos.mono fun i (p : 0 < (e i).1) => ?_)⟩,
    ⟨_, t.snd.snd, tendsto_nhds_of_eventually_eq (pos.mono fun i (p : 0 < (e i).1) => ?_)⟩⟩
  all_goals dsimp [x, y]; rw [density_shrink (by positivity), sub_eq_zero]; congr 1; ring

variable (𝓖 : Setting L n) (𝓗 : Setting L (base n)) {B : Powers.Shtuka.Base} (x : B.Point L n) (y : B.Point L (base n))

abbrev factors : Bool → Factor | true => 𝓖.factor | false => 𝓗.factor

def compositum : Compositum (factors 𝓖 𝓗) (B.flow L) where
  emb | true => x.emb | false => y.emb
  const := by rintro (_ | _) _ _ _ ⟨C, -, rfl⟩; exacts [⟨C, trivial, (y.emb_const C).symm⟩, ⟨C, trivial, (x.emb_const C).symm⟩]
  flow := by rintro (_ | _) _ _ t _ X; exacts [y.emb_flow X t, x.emb_flow X t]

theorem exists_const (j) {ι : Type} [Finite ι] (A : (B.Field L).Sub ι) : B.consts L A → ∃ C, (factors 𝓖 𝓗 j).k C ∧ (compositum 𝓖 𝓗 x y).emb j C = A := by
  rintro ⟨C, -, rfl⟩
  cases j; exacts [⟨_, ⟨C, trivial, rfl⟩, y.emb_const C⟩, ⟨_, ⟨C, trivial, rfl⟩, x.emb_const C⟩]

theorem same_legs {ι : Type} [Finite ι] {Z : L.Sub ι} (z : legField L n Z) :
    x.emb (Sht.leg₁ L n Z) = y.emb (Sht.leg₁ L (base n) Z) ∧ x.emb (Sht.leg₂ L n Z) = y.emb (Sht.leg₂ L (base n) Z) := by
  obtain ⟨Z, -, rfl⟩ := (SubField.range_incl (Powers.Shtuka.Kbar L).field).ge (legField_le_closure L n z)
  have w : legField L (base n) ((Powers.Shtuka.Kbar L).incl Z) := by rwa [Base.legField_base]
  exact ⟨(x.emb_leg₁ z).trans (y.emb_leg₁ w).symm, (x.emb_leg₂ z).trans (y.emb_leg₂ w).symm⟩

def exponents : Joint n ≃+ ∀ j, (factors 𝓖 𝓗 j).E where
  toFun φ | true => -φ.1 | false => -φ.2
  invFun φ := (-φ true, -φ false)
  left_inv _ := by simp
  right_inv _ := funext fun j => by cases j <;> exact neg_neg _
  map_add' _ _ := funext fun j => by cases j <;> exact neg_add ..

theorem le_dim {R} (𝓢 : (compositum 𝓖 𝓗 x y).smallness.Stable late ((compositum 𝓖 𝓗 x y).ruler R)) : (2 * frank n : ℕ) ≤ 𝓢.D :=
  Powers.Shtuka.le_dim (𝓕 := factors 𝓖 𝓗) (Bool.rec 𝓗.isSharp 𝓖.isSharp) 𝓢 true (exists_const 𝓖 𝓗 x y true)

theorem exists_stable [Subsingleton (NumberField.InfinitePlace (Fld n))] :
    ∃ (R : _) (𝓢 : (compositum 𝓖 𝓗 x y).smallness.Stable late ((compositum 𝓖 𝓗 x y).ruler R)) (e : 𝓢.D = (2 * frank n : ℕ)),
      ∃ c > (0 : ℝ), ((Compositum.numbers _ 𝓢 e).comap (.single _ true)).num = c • 𝓖.numbers.num := by
  obtain ⟨e, a, b, pos⟩ := exists_cube 𝓖
  obtain ⟨f, edges, pos'⟩ := exists_square 𝓗 rfl
  have h := shares_anomaly 𝓖 𝓗 (σ := x.emb) (τ := y.emb) (fun _ z => same_legs x y z) (two n)
  have share (j) : ∃ i a b, 𝓖.isUnits.Agrees (e i) a ∧ 𝓗.isUnits.Agrees (f j) b ∧ ∀ k, x.emb (a k).1.graph = y.emb (b k).1.graph := by
    obtain k | k := edges j
    exacts [(Set.mem_range.1 a).imp fun i l => by rw [k, l]; exact h.1, (Set.mem_range.1 b).imp fun i l => by rw [k, l]; exact h.2]
  obtain ⟨R, big⟩ := exists_rulers_of_shared (compositum 𝓖 𝓗 x y) pos pos' share
  obtain ⟨𝓢⟩ := ((compositum 𝓖 𝓗 x y).isRuler R).nonempty_stable
  obtain ⟨m, eq⟩ := Compositum.exists_nat _ 𝓢
  obtain rfl := (le_of_vol_pos (big 𝓢 eq)).antisymm (Nat.cast_le.1 ((le_dim 𝓖 𝓗 x y 𝓢).trans_eq eq))
  obtain ⟨c, h⟩ := Compositum.exists_num_eq (m := 0) (T := Fin.elim0) _ 𝓢 eq true (Nat.mul_pos two_pos (fieldRank_pos n)) rfl (·.elim0)
  simp only [Fin.prod_univ_zero, mul_one] at h
  replace h : ((Compositum.numbers _ 𝓢 eq).comap (.single _ true)).num = c • 𝓖.numbers.num := LinearMap.ext h
  exact ⟨R, 𝓢, eq, c, pos_of_mul_pos_left ((big 𝓢 eq).trans_eq (Lower.vol_of_num h _)) pos.le, h⟩

def joined {R} (𝓢 : (compositum 𝓖 𝓗 x y).smallness.Stable late ((compositum 𝓖 𝓗 x y).ruler R)) (e : 𝓢.D = (2 * frank n : ℕ))
    (degree : ∃ c > (0 : ℝ), ((Compositum.numbers _ 𝓢 e).comap (.single _ true)).num = c • 𝓖.numbers.num) : Joined L n :=
  let Q := ∑ j, Powers.lift j (R j).Q
  let f := (exponents 𝓖 𝓗).toAddMonoidHom
  have q : IsPolytope Q := .sum fun j _ => Powers.isPolytope_lift (R j).polytope
  have z : 0 ≤ Q := Finset.sum_nonneg fun j _ _ => (R j).nonneg _
  have back : push f (push (exponents 𝓖 𝓗).symm.toAddMonoidHom Q) = Q := funext fun G => congrArg Q (AddMonoidHom.ext fun _ => by simp [f])
  have big := one_pos.trans_eq (Compositum.vol_ruler _ 𝓢 e).symm
  have hold (j) := Holds.comap (f := f) (q.comp (exponents 𝓖 𝓗).symm.toAddMonoidHom) <|
    (congrArg (Holds _ · _ _) back).mpr (holds (compositum 𝓖 𝓗 x y) 𝓢 e j (exists_const 𝓖 𝓗 x y j) q z big)
  have inl (ψ) : f (-ψ, 0) = Pi.single true ψ := funext fun j => by cases j; exacts [neg_zero, neg_neg ψ]
  { 𝓖, 𝓗, Ω := B.Field L, k := B.consts L, left := x.emb, right := y.emb
    algebra := ratAlgebra ((Powers.exists_constHom ((compositum 𝓖 𝓗 x y).const true)).choose.comp (algebraMap ℚ (Sht.Ground L n)))
    hard := .map (((Powers.Shtuka.Kbar L).powConst B.𝒰).codRestrict (B.consts L) fun _ _ X => SitedFieldEmbedding.range_self _ X).toEmb
    leg₁ z := (same_legs x y z).1
    leg₂ z := (same_legs x y z).2
    counter := 𝓢.counter
    monos := comap (Compositum.monos _ 𝓢) f
    mono_left {ψ a} h := show (Compositum.monos _ 𝓢).Mono (f _) _ by
      rw [inl]
      exact Compositum.mono_op _ 𝓢 (j := true) ⟨a, h, rfl⟩
    mono_right {ψ a} h := show (Compositum.monos _ 𝓢).Mono (f _) _ by
      rw [show f (0, -ψ) = Pi.single false ψ from funext fun j => by cases j; exacts [neg_neg ψ, neg_zero]]
      exact Compositum.mono_op _ 𝓢 (j := false) ⟨a, h, rfl⟩
    numbers := (Compositum.numbers _ 𝓢 e).comap f
    counts := (counts _ 𝓢 e).comap f
    Q := push (exponents 𝓖 𝓗).symm.toAddMonoidHom Q
    polytope := q.comp _
    nonneg _ := z _
    big := (div_pos_iff_of_pos_right (by positivity)).1 (big.trans_eq ((Lower.vol_comap _ f (q.comp _)).trans (congrArg _ back)).symm)
    holds_left := hold true
    holds_right := hold false
    restrict := by rwa [comap_comap, show f.comp (-.inl ..) = .single (fun j => (factors 𝓖 𝓗 j).E) true from AddMonoidHom.ext fun ψ => (congrArg f (by simp)).trans (inl ψ)]
    variety s := by
      classical
      let _ := ratAlgebra (((Laurent.OpHom.ofFEmb x.emb).comp (Variety.emb (Sht.Ground L n) _)).toRingHom.comp (algebraMap ℚ _))
      obtain ⟨M, sub⟩ := Compositum.exists_model _ 𝓢 e (Nat.mul_pos two_pos (fieldRank_pos n)) (s.image f)
      have back : f.comp ((exponents 𝓖 𝓗).symm.toAddMonoidHom.comp M.f) = M.f := AddMonoidHom.ext fun ψ => (exponents 𝓖 𝓗).apply_symm_apply (M.f ψ)
      refine ⟨M.E, _, M.module, (exponents 𝓖 𝓗).symm.toAddMonoidHom.comp M.f, M.X, M.consts, _, fun φ m => ?_, by rw [comap_comap, back, M.numbers], M.covers, fun ψ => ?_⟩
      · exact (Set.mem_range.1 (sub (Finset.mem_image_of_mem f m))).imp fun _ => (AddEquiv.symm_apply_eq _).2
      exact (congrArg ((Compositum.monos _ 𝓢).Mono · _) (DFunLike.congr_fun back ψ)).mpr (Compositum.mono_unit _ 𝓢 _) }

theorem _root_.FormsAsCovers.Graph.exists_joined [Subsingleton (NumberField.InfinitePlace (Fld n))] : ∃ J : Joined L n, J.𝓖 = 𝓖 ∧ J.𝓗 = 𝓗 :=
  let ⟨_, ⟨x, y⟩⟩ := exists_points L n (base n)
  let ⟨_, 𝓢, e, h⟩ := exists_stable 𝓖 𝓗 x y
  ⟨joined 𝓖 𝓗 x y 𝓢 e h, rfl, rfl⟩

instance [Subsingleton (NumberField.InfinitePlace (Fld n))] : Nonempty (Joined L n) := (exists_joined (Classical.arbitrary _) (Classical.arbitrary _)).nonempty

end FormsAsCovers.Graph.JointVariety
