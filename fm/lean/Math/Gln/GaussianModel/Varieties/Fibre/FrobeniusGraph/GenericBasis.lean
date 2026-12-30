import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.Ideal
import Gln.GaussianModel.Cohomology.Weil.FrobeniusDegree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Finset Module
open scoped CategoryTheory

variable {k R : Type} [Field k] [OpField R] [Algebra k R] {X : Variety k} {S : Blocks} {N : X.Mod} {r d : ℕ}

section
variable [X.Projective] [X.IsSmooth]

omit [X.IsSmooth] in
theorem exists_component (x : X.Point) : ∃ c : X.Component, c.1 ≤ x :=
  have : WellFoundedLT X.Point := StrictMono.wellFoundedLT (f := fun x => X.dim - x.dim) fun x _ l => Nat.sub_lt_sub_left ((Point.dim_lt l).trans_le x.dim_le) (Point.dim_lt l)
  have ⟨c, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun _ => True) x trivial; ⟨⟨c, fun _ => m.2 trivial⟩, l⟩

omit [X.IsSmooth] in
theorem dim_le_of_pure (p : X.PureDim d) : X.dim ≤ d := ciSup_le' p.dim_le

theorem isField_ring (c : X.Component) : IsField c.1.Ring := IsLocalRing.isField_iff_maximalIdeal_eq.2 <| Localization.AtPrime.map_eq_maximalIdeal.symm.trans <|
  (Ideal.map_eq_bot_iff_le_ker _).2 fun _ m => have ⟨b, n, z⟩ := (Point.mem_isMin_iff c.2 le_rfl).1 m; (IsLocalization.map_eq_zero_iff c.1.ideal.primeCompl ..).2 ⟨⟨b, n⟩, z⟩

omit [X.Projective] [X.IsSmooth] in
theorem finite_stalk (h : X.Coherent N) (x : X.Point) : Module.Finite x.Ring (x.Stalk N) :=
  have ⟨_, _, f, i⟩ := h.exists_finite; .of_surjective (x.stalkMap f.hom) (i x trivial).2

theorem mult_eq_freeRank (c : X.Component) (h : X.Coherent N) : c.1.mult N = c.1.freeRank N := have := finite_stalk h c
  letI := (isField_ring c).toField; (congrArg ENat.toNat (length_eq_finrank c.1.Ring (c.1.Stalk N))).trans (ENat.toNat_natCast _)

theorem exists_glue {g} (good : N.Good g) (w : X.Component → N.deg g) : ∃ v : N.deg g, ∀ c, ∃ a ∉ c.1.ideal, a • (v - w c).1 = 0 := by
  let u : N ⟶ .pi fun c : X.Component => N.modIdeal c.1.ideal := Mod.piLift fun _ => N.toQuot _
  have zero {x} (c : X.Component) (l : c.1 ≤ x) {m : N} (z : u m c = 0) : ∃ a ∉ x.ideal, a • m = 0 := Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero _).1 z)
    (fun a h m _ => ((Point.mem_isMin_iff c.2 l).1 h).imp (by simp +contextual [smul_smul]))
    fun _ _ ⟨a, p, e⟩ ⟨b, q, f⟩ => ⟨_, x.isPrime.mul_notMem p q, by rw [smul_add, mul_smul, mul_smul, f, smul_comm, e]; simp⟩
  have min := exists_component (X := X)
  have iso : X.IsoOn .univ u.hom := .mk (injOn_iff.2 fun x _ m z => have ⟨c, l⟩ := min x; zero c l congr($z c)) <| surjOn_iff.2 fun x _ f => by
    classical
    obtain ⟨c, l⟩ := min x
    obtain ⟨s, m, n⟩ := Set.not_subset.1 fun le : (univ.erase c).inf (·.1.ideal) ≤ x.ideal =>
      have ⟨y, n, le⟩ := x.isPrime.inf_le'.1 le; ne_of_mem_erase n (Subtype.ext (Point.isMin_unique y.2 c.2 le l))
    choose v e using fun y => Submodule.Quotient.mk_surjective _ (f y)
    refine ⟨s, n, s • v c, funext fun y => .trans ((Submodule.Quotient.eq _).2 ?_) (congrArg (s • ·) (e y))⟩
    obtain rfl | n := eq_or_ne y c
    exacts [by simp, sub_mem (Submodule.smul_mem_smul (Submodule.mem_finsetInf.1 m y (by simpa)) trivial) (Submodule.smul_mem_smul (Submodule.mem_finsetInf.1 m y (by simpa)) trivial)]
  obtain ⟨s, m, e⟩ := Mod.exists_preimage (Mod.mapH u 0) ((Mod.toH _).map_mem (Mod.mem_pi.2 fun c => (N.toQuot (c.1.ideal • ⊤)).map_mem (w c).2)) ((Mod.mapH_bijective iso 0).2 _)
  obtain ⟨v, m, rfl⟩ := good.exists m
  refine ⟨⟨v, ‹_›⟩, fun c => ?_⟩
  obtain ⟨s, n, z⟩ := mem_torsion_iff_forms.1 (toH_eq_zero.1 ((map_sub ..).trans (sub_eq_zero.2 ((mapH_toH ..).symm.trans e)))) c
  obtain ⟨a, p, z⟩ := zero c le_rfl (m := s.val • (v - w c)) congr($z c)
  exact ⟨_, c.1.isPrime.mul_notMem p n, (mul_smul ..).trans z⟩

omit [X.Projective] [X.IsSmooth] in
theorem null_of_cover {g h} (π : (Mod.pi fun _ : Fin r => X.O.twist h) ⟶ N) (e : g + h = 0) (s : X.SurjOn .univ π.hom) : X.Null (N ⧸ N.spanDeg {g}) :=
  (Submodule.mkQ_surjective _).forall.2 <| Mod.apply_mem_torsion (N.toQuot _) fun x m => (surjOn_iff.1 s x trivial m).imp fun a => And.imp_right fun ⟨(c : _ → X.A), z⟩ => by
    refine (Submodule.Quotient.mk_eq_zero _ (x := a • m)).2 ?_
    rw [← z, pi_eq_sum_univ' c, map_sum]
    exact sum_mem fun i _ => π.hom.map_smul .. ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl, (Mod.piIncl _ i ≫ π).map_mem (X.O.mem_of_eq X.one_mem e.symm)⟩)

omit [X.Projective] [X.IsSmooth] in
theorem mem_of_locally {J : Ideal X.A} [X.Homog J] {g f} (o : X.O.Good g) (j : (X.O.sub J).Good g) (m : f ∈ X.deg g) (h : ∀ x : X.Point, ∃ a ∉ x.ideal, a * f ∈ J) : f ∈ J :=
  mul_one f ▸ Ideal.Quotient.eq_zero_iff_mem.1 ((Mod.good₃ (f := X.O.incl J) (g := X.O.toQuot J) Subtype.val_injective (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective j o).eq_zero
    ⟨f * 1, by simpa, rfl⟩ <| Mod.apply_mem_torsion (X.O.mul ⟨g, f, m⟩ ≫ Mod.twistMap (X.O.toQuot J) g)
      (fun x b => (h x).imp fun a => And.imp_right fun m => Ideal.Quotient.eq_zero_iff_mem.2 (Set.mem_of_eq_of_mem (s := J) (mul_assoc a f b).symm (J.mul_mem_right b m))) 1)

theorem exists_independent (coh : X.Coherent N) {g} (good : N.Good g) (gen : X.Null (N ⧸ N.spanDeg {g})) (rank : ∀ c : X.Component, c.1.freeRank N = r) :
    ∃ v : Fin r → N.deg g, ∀ f : Fin r → X.A, ∑ i, f i • (v i).1 = 0 → ∀ i h, X.O.Good h → f i ∈ X.deg h → f i = 0 := by
  let φ (c : X.Component) := LocalizedModule.mkLinearMap c.1.ideal.primeCompl N
  have (c : X.Component) : ∃ v : Fin r → N.deg g, LinearIndependent c.1.Ring (φ c <| v ·) := by
    let := (isField_ring c).toField
    have := finite_stalk coh c
    have top : Submodule.span c.1.Ring (.range fun v : N.deg g => φ c v) = ⊤ := top_unique <| (span_eq_top_of_isLocalizedModule c.1.Ring c.1.ideal.primeCompl (φ c) Submodule.span_univ).ge.trans <|
      Submodule.span_le.2 <| Set.image_subset_iff.2 fun m _ => by
        obtain ⟨s, n, z⟩ := mem_torsion_iff_forms (M := N.quot _).1 (gen (Submodule.mkQ _ m)) c
        refine (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units (M := c.1.ideal.primeCompl) c.1.Ring ⟨_, n⟩)).1 ?_
        rw [algebraMap_smul, ← map_smul]
        exact (Submodule.span_le (p := .comap (φ c) (.restrictScalars X.A (.span c.1.Ring (.range fun v : N.deg g => φ c v))))).2
          (by rintro v ⟨_, rfl, h⟩; exact Submodule.subset_span ⟨⟨v, h⟩, rfl⟩)
          ((Submodule.Quotient.mk_eq_zero _).1 z)
    have := Submodule.exists_fun_fin_finrank_span_eq c.1.Ring (.range fun v : N.deg g => φ c v)
    rw [top, finrank_top, show finrank _ _ = r from rank c] at this
    obtain ⟨f, m, -, ind⟩ := this
    choose v e using m
    exact ⟨v, by simpa only [e]⟩
  choose w ind using this
  choose v eq using fun i => exists_glue good (w · i)
  refine ⟨v, fun f z i h good m => good.eq_zero m <| mul_one (f i) ▸ Mod.apply_mem_torsion (X.O.mul ⟨h, _, m⟩) (fun x b => ?_) 1⟩
  suffices ∃ a ∉ x.ideal, a * f i = 0 from this.imp fun a => .imp_right fun z => (mul_assoc a (f i) b).symm.trans (by rw [z, zero_mul])
  obtain ⟨c, l⟩ := exists_component x
  have (i : Fin r) : φ c (w c i) = φ c (v i) := have ⟨a, n, z⟩ := eq i c; .symm (LinearMap.sub_mem_ker_iff.1 ((IsLocalizedModule.eq_zero_iff c.1.ideal.primeCompl _).2 ⟨⟨a, n⟩, z⟩))
  obtain ⟨a, z⟩ := (IsLocalization.map_eq_zero_iff c.1.ideal.primeCompl ..).1 <| Fintype.linearIndependent_iff.1 (ind c) (algebraMap _ _ <| f ·)
    (by simpa only [this, algebraMap_smul, map_sum, map_smul, map_zero] using congr(φ c $z)) i
  exact (Point.mem_isMin_iff c.2 l).1 ((Point.mem_isMin_iff c.2 le_rfl).2 ⟨a, a.2, z⟩)

theorem freeRank_eq (p : X.PureDim d) (coh : X.Coherent N) (h : ∀ y : X.Point, IsMax y → (ord R N - (r : ℝ) • 1) ⬝ ord R y.sheaf = 0) (c : X.Component) : c.1.freeRank N = r := by
  let z := (chern X.pol ^ d : ClassSpace X R →L[ℝ] _) (ord R c.1.sheaf)
  have zero : z ∈ zeroCycles X R := chern_pow_mem_zeroCycles (dim_le_of_pure p) _ .of_finite
  have (V : X.Mod) (coh : X.Coherent V) : ord R V ⬝ z = (c.1.mult V : ℤ) • (ord R c.1.sheaf ⬝ z) := ((isAdditive_ord R).map (dot.flip z)).eq
    ((c.1.isAdditive_mult fun _ _ => c.2.not_lt).map (zmultiplesHom ℝ (ord R c.1.sheaf ⬝ z))) ⟨coh, le_top⟩ fun x _ g => by
      change ord R _ ⬝ z = (c.1.mult x.sheaf : ℤ) • _
      rw [← twist_ord, dot_def, twist_mul, ← mul_twist, twist_zeroCycle zero, ← dot_def]
      obtain rfl | n := eq_or_ne x c
      · rw [c.1.mult_sheaf]; simp
      rw [c.1.mult_of_notMem fun m => n (c.2.eq_of_le (supp_quot_ring.le m)), Nat.cast_zero, zero_smul, dot_def, show z = _ from chern_pow_eq_mul ..]
      by_cases l : c.1 ≤ x
      · rw [← mul_assoc, mul_comm (ord R _), ← chern_pow_eq_mul, ← push_cutMap_one, FunLike.coe_pow_eq_iterate, ← (Semiconj.iterate_right (push_chern X.pol (X.cutMap x.ideal)) d).eq,
          ← FunLike.coe_pow_eq_iterate, chern_pow (X := X.cut x.ideal) (R := R) (n := d) _ (((dim_le_of_pure x.pureDim_cut).trans_lt (Point.dim_lt (l.lt_of_ne' n))).trans_le (p.dim_le _))]; simp
      suffices ∀ i, ord R (x.sheaf.tor c.1.sheaf i) = 0 by rw [mul_left_comm, ord_mul_ord .of_finite .of_finite]; simp [Variety.altSum, this]
      refine fun i => (isAdditive_ord R).null <| (Mod.null_iff _).2 <| Set.eq_empty_of_forall_notMem fun y m => ?_
      obtain ⟨a, le⟩ := exists_component x
      exact l (Point.isMin_unique a.2 c.2 (le.trans (supp_quot_ring.le (Mod.supp_tor _ _ i m).1)) (supp_quot_ring.le (Mod.supp_tor _ _ i m).2) ▸ le)
  have e : (ord R N - (r : ℝ) • 1) ⬝ z = 0 := zeroCycles_le (A := (dot _).ker) h zero
  have one := this X.O .of_finite
  rw [ord_O, mult_eq_freeRank c .of_finite, show c.1.freeRank X.O = 1 from finrank_self c.1.Ring, Nat.cast_one, one_smul] at one
  have pos : chi z ≠ 0 := (chi_chern_pow_pos p X.ample_pol c).ne'
  simpa [this N coh, ← one, dot_def 1, mult_eq_freeRank c coh, sub_eq_zero, pos] using e

theorem nilpotent_dot (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] [Algebra K R] [IsScalarTower k K R] {y : ClassSpace X R} (nil : IsNilpotent y) (o : N.IsCoherentSupportedIn (X.pointsOfDimLT 1)) :
    y ⬝ ord R N = 0 := by
  have g := ground_extend K X
  have s : ∀ a, OpHom.id R (algebraMap k R a) = algebraMap K R (algebraMap k K a) := IsScalarTower.algebraMap_apply k K R
  have c : (X.extendMap K).Changes (OpHom.id R).toRingHom := g.changes _ s
  let T : ClassSpace X R →+* ClassSpace (X.extend K) R := .mk' ⟨⟨change (X.extendMap K) (OpHom.id R).toRingHom, change_one c⟩, change_mul c⟩ (map_add (change _ _))
  rw [← change_dot g s, change_ord c o.1, dot_def]
  exact (congrArg _ ((RankZero.of_nilpotent (nil.map T)).mul_zeroCycle (ord_mem_zeroCycles
    ⟨o.1.pull _, fun x m => (X.dim_le_pt_extend K x).trans_lt (o.2 (Map.supp_pull_subset _ N m))⟩))).trans (map_zero _)

end

variable {p : ℕ} [Fact p.Prime] {X : Variety (ZMod p)} (e : Embedded X S)

theorem frob_apply (n : ℕ) (f : X.A) : (e.frob p n).ring f = f ^ p ^ n := by
  obtain ⟨f, rfl⟩ := e.surjective f
  induction f using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.algHom_C, Map.Linear.commutes, ← map_pow, ZMod.pow_card_pow]; rfl
  | add f g a b => rw [← map_pow, add_pow_char_pow]; simp only [map_add, map_pow, a, b]
  | mul_X f v a => simp only [map_mul, a, mul_pow]; simp [Embedded.system]

theorem isFrobenius {n : ℕ} (pos : n ≠ 0) : (e.frob p n).IsFrobenius (p ^ n) where
  linear := inferInstance
  primePow := (Nat.Prime.isPrimePow Fact.out).pow pos
  cast_eq := by simp [pos]
  deg_eq := e.degree.surjective.forall.2 fun g => (e.lift_degree ..).trans <| by
    conv_rhs => rw [pi_eq_sum_univ' g]
    simp only [map_sum, map_zsmul, smul_sum, Embedded.powers_deg, Embedded.system, smul_comm (p ^ n)]
  le_span _ f m := Submodule.subset_span ⟨m, frob_apply e n f⟩

end GaussianVarieties.Fibre
