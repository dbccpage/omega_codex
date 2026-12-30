import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Variety
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.TrivialUnits
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Main

namespace FormsAsCovers.Period.Over

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand Grand.Far Grand.Volume Grand.Toric FarHeightComposite FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety
open Grand.Variety (late)
open Grand.Lower (push cube)
open FormsAsCovers.Powers (Factor Compositum)
open scoped Grand.Volume

noncomputable section

theorem exists_rulers {Ω : Lin} [Tensor Ω] [Complete Ω] [Laurent.Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor}
    {φ : Powers.Flow k} (𝓚 : Compositum 𝓕 φ) (i) {d} (e : Fin d → (𝓕 i).E) (h : ∀ j, ∃ (c : ℕ) (g : Fin c → (𝓕 j).E), 0 < vol (𝓕 j).numbers (cube g) ∧ ∀ l,
      ∃ ψ ∈ Set.range e, ∃ a b, (𝓕 i).isUnits.Agrees ψ a ∧ (𝓕 j).isUnits.Agrees (g l) b ∧ ∀ n, 𝓚.emb i (a n).1.graph = 𝓚.emb j (b n).1.graph) :
    ∃ R, ∀ 𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R), ∀ {m : ℕ} (eq : 𝓢.D = m), 0 < vol ((𝓚.numbers 𝓢 eq).comap (.single _ i)) (cube e) := by
  simp only [Set.exists_range_iff] at h
  choose c g pos l a b x y same using h
  have rulers (j : J) : ∃ R : (𝓕 j).Ruler, R.Q = cube (g j) :=
    let ⟨X, fill, bd⟩ := (𝓕 j).isUnits.exists_fills (𝓕 j).stable (Lower.isPolytope_cube (g j)) (Lower.cube_nonneg _)
    ⟨⟨_, Lower.isPolytope_cube _, Lower.cube_nonneg _, pos j, X, fill, bd⟩, rfl⟩
  choose R r using rulers
  refine ⟨R, fun 𝓢 m eq => ?_⟩
  let s := (Fintype.equivFin (Σ j, Fin (c j))).symm
  rw [Lower.vol_comap _ _ (Lower.isPolytope_cube e), Lower.push_cube]
  refine pos_of_shared (Y := 𝓚.numbers 𝓢 eq) (e := fun j => Pi.single i (e j)) (f := fun j => Pi.single (s j).1 (g _ (s j).2)) (fun j => l _ (s j).2)
    (fun j _ => vol_add_shared 𝓚 𝓢 eq (x _ _) (y _ _) (same _ _)) ((one_pos.trans_eq ((𝓚.vol_ruler 𝓢 eq).symm.trans (congrArg _ ?_))).trans_le
      (Volume.vol_mono _ (Lower.isPolytope_cube _) ((Lower.isPolytope_cube _).add (Lower.isPolytope_cube _)) (le_add_of_nonneg_left (Lower.cube_nonneg _))))
  rw [cube, s.sum_comp fun j => seg (Pi.single (M := fun j => (𝓕 j).E) j.1 (g _ j.2)), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => r j ▸ Lower.push_cube ..

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) (𝓗 : Setting L (base n)) (𝓒 : Factor) (f : (ℕ →₀ ℝ) →+ 𝓒.E)
  {B : Powers.Shtuka.Base} (x : B.Point L n) (y : B.Point L (base n))

structure Third where
  emb : SitedFieldEmbedding 𝓒.F (B.Field L)
  const {ι : Type} [Finite ι] (A : (B.Field L).Sub ι) : B.consts L A ↔ ∃ C, 𝓒.k C ∧ emb C = A
  flow {ι : Type} [Finite ι] (t) (X : 𝓒.F.Sub ι) : emb (𝓒.φ.emb t X) = (B.flow L).emb t (emb X)
  sharp : 𝓒.IsSharp
  edge : Fin 2 → 𝓒.E
  big : 0 < vol 𝓒.numbers (cube edge)
  share (j) : ∃ a b, 𝓖.isUnits.Agrees (![anomalyExponent (two n), (anomalyExponent (two n)).exponentFieldMirror] j) a ∧ 𝓒.isUnits.Agrees (edge j) b ∧
    ∀ k, x.emb (a k).1.graph = emb (b k).1.graph
  injective : Function.Injective f
  span (ψ) : ∃ (q : Fin 2 → ℚ) (χ : _), ∑ j, q j • edge j + f χ = ψ

abbrev factors : Option Bool → Factor | some true => 𝓖.factor | some false => 𝓗.factor | none => 𝓒

def exponents : Wide n →+ ∀ j, (factors 𝓖 𝓗 𝓒 j).E := .mk' (fun φ => fun | some true => -φ.1.1 | some false => -φ.1.2 | none => -f φ.2)
  fun _ _ => funext <| by rintro (_ | _ | _); exacts [map_add (-f) .., neg_add .., neg_add ..]

theorem exponents_left (ψ) : exponents 𝓖 𝓗 𝓒 f ((-ψ, 0), 0) = Pi.single (some true) ψ :=
  funext <| by rintro (_ | _ | _); exacts [map_zero (-f), neg_zero, neg_neg ψ]

theorem exponents_right (ψ) : exponents 𝓖 𝓗 𝓒 f ((0, -ψ), 0) = Pi.single (some false) ψ :=
  funext <| by rintro (_ | _ | _); exacts [map_zero (-f), neg_neg ψ, neg_zero]

theorem exponents_third (χ) : exponents 𝓖 𝓗 𝓒 f (0, χ) = Pi.single none (-f χ) :=
  funext <| by rintro (_ | _ | _); exacts [rfl, neg_zero, neg_zero]

namespace Third

variable {𝓖 𝓒 f x} (T : Third 𝓖 𝓒 f x)

def compositum : Compositum (factors 𝓖 𝓗 𝓒) (B.flow L) where
  emb | some true => x.emb | some false => y.emb | none => T.emb
  const := by
    rintro (_ | _ | _) _ _ _ m
    exacts [(T.const _).2 ⟨_, m, rfl⟩, (JointVariety.compositum 𝓖 𝓗 x y).const false m, (JointVariety.compositum 𝓖 𝓗 x y).const true m]
  flow := by rintro (_ | _ | _) _ _ t _ X; exacts [T.flow t X, y.emb_flow X t, x.emb_flow X t]

theorem exists_const (j) {ι : Type} [Finite ι] (A : (B.Field L).Sub ι) : B.consts L A → ∃ C, (factors 𝓖 𝓗 𝓒 j).k C ∧ (T.compositum 𝓗 y).emb j C = A := by
  rcases j with _ | _ | _
  exacts [(T.const A).1, JointVariety.exists_const 𝓖 𝓗 x y false A, JointVariety.exists_const 𝓖 𝓗 x y true A]

theorem exists_stable [Subsingleton (NumberField.InfinitePlace (Fld n))] :
    ∃ (R : _) (𝓢 : (T.compositum 𝓗 y).smallness.Stable late ((T.compositum 𝓗 y).ruler R)) (e : 𝓢.D = (2 * frank n : ℕ)),
      ∃ c > (0 : ℝ), ((Compositum.numbers _ 𝓢 e).comap (.single _ (some true))).num = c • 𝓖.numbers.num := by
  obtain ⟨e, a, b, pos⟩ := exists_cube 𝓖
  obtain ⟨g, edges, pos'⟩ := exists_square 𝓗 rfl
  have h := shares_anomaly 𝓖 𝓗 (σ := x.emb) (τ := y.emb) (fun _ z => same_legs x y z) (two n)
  obtain ⟨R, big⟩ := exists_rulers (T.compositum 𝓗 y) (some true) e <| by
    rintro (_ | _ | _)
    · exact ⟨_, _, T.big, fun j => ⟨_, by fin_cases j; exacts [a, b], T.share j⟩⟩
    · exact ⟨_, g, pos', fun j => by obtain k | k := edges j <;> rw [k]; exacts [⟨_, a, h.1⟩, ⟨_, b, h.2⟩]⟩
    · exact ⟨_, e, pos, fun j => ⟨_, ⟨j, rfl⟩, _, _, 𝓖.isUnits.agrees_rep _, 𝓖.isUnits.agrees_rep _, fun _ => rfl⟩⟩
  obtain ⟨𝓢⟩ := ((T.compositum 𝓗 y).isRuler R).nonempty_stable
  obtain ⟨m, eq⟩ := Compositum.exists_nat _ 𝓢
  replace big := big 𝓢 eq
  obtain rfl : m = 2 * frank n := (le_of_vol_pos big).antisymm (Nat.cast_le.1 ((Powers.Shtuka.le_dim (𝓕 := factors 𝓖 𝓗 𝓒)
    (Option.rec T.sharp (Bool.rec 𝓗.isSharp 𝓖.isSharp)) 𝓢 (some true) (T.exists_const 𝓗 y _)).trans_eq eq))
  obtain ⟨c, h⟩ := Compositum.exists_num_eq (m := 0) (T := Fin.elim0) _ 𝓢 eq (some true) (Nat.mul_pos two_pos (fieldRank_pos n)) rfl (·.elim0)
  simp only [Fin.prod_univ_zero, mul_one] at h
  replace h : ((Compositum.numbers _ 𝓢 eq).comap (.single _ (some true))).num = c • 𝓖.numbers.num := LinearMap.ext h
  exact ⟨R, 𝓢, eq, c, pos_of_mul_pos_left (big.trans_eq (Lower.vol_of_num h _)) pos.le, h⟩

variable {R} (𝓢 : (T.compositum 𝓗 y).smallness.Stable late ((T.compositum 𝓗 y).ruler R)) (e : 𝓢.D = (2 * frank n : ℕ))

theorem exists_sub_mem (v) : ∃ φ, v - exponents 𝓖 𝓗 𝓒 f φ ∈ trivialUnits (Compositum.numbers _ 𝓢 e) := by
  obtain ⟨q, χ, eq⟩ := T.span (v none)
  choose a b p r same using T.share
  refine ⟨((-(v (some true) + ∑ j, q j • ![anomalyExponent (two n), (anomalyExponent (two n)).exponentFieldMirror] j), -v (some false)), -χ), ?_⟩
  convert sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (q j) <| mem_trivialUnits fun _ =>
    vol_add_shared _ 𝓢 e (i := some true) (j := none) (p j) (r j) (same j) using 1
  generalize ![anomalyExponent (two n), (anomalyExponent (two n)).exponentFieldMirror] = w
  refine funext ?_
  rintro (_ | _ | _) <;> simp [exponents, ← eq, -Fin.sum_univ_two]

theorem variety (s : Finset (Wide n)) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (g : E →+ Wide n) (X : Variety (Laurent.Op (B.consts L).lin) E (2 * frank n)),
    ↑s ⊆ Set.range g ∧ X.numbers = ((Compositum.numbers _ 𝓢 e).comap (exponents 𝓖 𝓗 𝓒 f)).comap g := by
  classical
  let _ := ratAlgebra (((Laurent.OpHom.ofFEmb x.emb).comp (Variety.emb (Sht.Ground L n) _)).toRingHom.comp (algebraMap ℚ _))
  obtain ⟨M, sub⟩ := Compositum.exists_model _ 𝓢 e (Nat.mul_pos two_pos (fieldRank_pos n)) (s.image (exponents 𝓖 𝓗 𝓒 f))
  obtain ⟨r, back, same⟩ := exists_retraction (g := exponents 𝓖 𝓗 𝓒 f) (fun _ _ e => Prod.ext (Prod.ext (neg_injective (congrFun e (some true)))
    (neg_injective (congrFun e (some false)))) (T.injective (neg_injective (congrFun e none)))) (T.exists_sub_mem 𝓗 y 𝓢 e)
  exact ⟨M.E, _, M.module, r.comp M.f, M.X, fun φ m => (Set.mem_range.1 (sub (Finset.mem_image_of_mem _ m))).imp fun _ e => (congrArg r e).trans (back φ),
    by rw [← JointVariety.comap_comap, same, M.numbers]⟩

theorem exists_total [Subsingleton (NumberField.InfinitePlace (Fld n))] (y : B.Point L (base n)) : ∃ J : Total 𝓖 𝓗 𝓒 f,
    ∀ ⦃ι : Type⦄ [Finite ι] (X : Lin.Sub _ ι) (Y), x.emb X = T.emb Y → J.left X = J.third Y := by
  obtain ⟨R, 𝓢, e, c, c0, degree⟩ := T.exists_stable 𝓗 y
  obtain ⟨u, -, -, pos⟩ := exists_cube 𝓖
  let g := exponents 𝓖 𝓗 𝓒 f
  let i : Exponent n →+ Wide n := -(AddMonoidHom.inl (Joint n) (ℕ →₀ ℝ)).comp (.inl ..)
  replace degree : (((Compositum.numbers _ 𝓢 e).comap g).comap i).num = c • 𝓖.numbers.num := by
    rwa [JointVariety.comap_comap, show g.comp i = .single (fun j => (factors 𝓖 𝓗 𝓒 j).E) (some true) from
      AddMonoidHom.ext fun ψ => (congrArg g (by simp [i])).trans (exponents_left 𝓖 𝓗 𝓒 f ψ)]
  have q : IsPolytope (push i (cube u)) := (Lower.isPolytope_cube u).comp i
  have big := (mul_pos c0 pos).trans_eq ((Lower.vol_of_num degree _).symm.trans (Lower.vol_comap _ i (Lower.isPolytope_cube u)))
  have hold (j) := Holds.comap (f := g) q <|
    holds _ 𝓢 e j (T.exists_const 𝓗 y j) (q.comp g) (fun _ => Lower.cube_nonneg u _) (big.trans_eq (Lower.vol_comap _ g q))
  refine ⟨{
    Ω := B.Field L, k := B.consts L, left := x.emb, right := y.emb, third := T.emb
    algebra := ratAlgebra ((Powers.exists_constHom ((JointVariety.compositum 𝓖 𝓗 x y).const true)).choose.comp (algebraMap ℚ (Sht.Ground L n)))
    legs z := same_legs x y z
    counter := 𝓢.counter
    monos := JointVariety.comap (Compositum.monos _ 𝓢) g
    mono_left {ψ a} h := show (Compositum.monos _ 𝓢).Mono (exponents 𝓖 𝓗 𝓒 f _) _ by
      rw [exponents_left]; exact Compositum.mono_op _ 𝓢 (j := some true) ⟨a, h, rfl⟩
    mono_right {ψ a} h := show (Compositum.monos _ 𝓢).Mono (exponents 𝓖 𝓗 𝓒 f _) _ by
      rw [exponents_right]; exact Compositum.mono_op _ 𝓢 (j := some false) ⟨a, h, rfl⟩
    mono_third {χ a} h := show (Compositum.monos _ 𝓢).Mono (exponents 𝓖 𝓗 𝓒 f _) _ by
      rw [exponents_third, map_neg, neg_neg]; exact Compositum.mono_op _ 𝓢 (j := none) ⟨a, h, rfl⟩
    numbers := (Compositum.numbers _ 𝓢 e).comap g
    counts := (counts _ 𝓢 e).comap g
    Q := push i (cube u)
    polytope := q
    nonneg _ := Lower.cube_nonneg u _
    big := (div_pos_iff_of_pos_right (by positivity)).1 big
    holds_left := hold (some true)
    holds_right := hold (some false)
    holds_third := hold none
    restrict := ⟨c, c0, degree⟩
    null {D} a p z := ⟨a.comp _, fun _ => p _, fun w => ?_⟩
    variety := T.variety 𝓗 y 𝓢 e }, fun _ _ _ _ => id⟩
  rw [Numbers.comap_num, map_mul, Chow.map_of _ (a.comp _)]
  convert Compositum.num_lift_eq_zero _ 𝓢 e (j := none) z.1 z.2 (fun _ _ => (z.3 _).le) (Chow.map g w) using 4
  exact funext fun G => congrArg D (AddMonoidHom.ext fun χ => congrArg G (exponents_third 𝓖 𝓗 𝓒 f χ))

end Third

end

end FormsAsCovers.Period.Over
