import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.ScalarSections
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.FiniteGradedRing
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.RegularSequence

namespace RamanujanBound.Formal.Count
open TopologicalSpace Filter Topology Space
open AddMonoidAlgebra (single single_mul_single)
open MvPolynomial (aeval)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p}
attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

variable (𝔛) in
def Red := ∀ y : 𝔛.Z, 𝔛.Series ⧸ 𝔛.idealAt y

noncomputable instance : CommRing (Red 𝔛) := Pi.commRing
noncomputable instance : Algebra k (Red 𝔛) := Pi.algebra ..

noncomputable def Red.stalk (y : 𝔛.Z) : Red 𝔛 →ₐ[k] 𝔛.Series ⧸ 𝔛.idealAt y := Pi.evalAlgHom k (fun y => 𝔛.Series ⧸ 𝔛.idealAt y) y

noncomputable def red : Fn 𝔛 →ₐ[k] Red 𝔛 := AlgHom.pi fun y => (Ideal.Quotient.mkₐ k (𝔛.idealAt y)).comp (Pi.evalAlgHom k _ y)

variable {f g : Fn 𝔛} {n : ℤ} {e : ℕ} {x : Fin (𝔛.r + 1) → ∀ U, 𝔛.O U}

@[simp] theorem stalk_red (y : 𝔛.Z) : (red f).stalk y = Ideal.Quotient.mk _ (f y) := rfl

theorem red_surjective : Function.Surjective (red (𝔛 := 𝔛)) := fun a => ⟨fun y => (a y).out, funext fun y => Ideal.Quotient.mk_out (a y)⟩

theorem Red.eq_zero {a : Red 𝔛} (h : ∀ y, a.stalk y = 0) : a = 0 := funext h

theorem red_eq : red f = red g ↔ ∀ y, (f - g) y ∈ 𝔛.idealAt y := funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq)

attribute [irreducible] red Red.stalk Red

variable (𝔛) in
noncomputable def onZ (n : ℤ) : Submodule k (Red 𝔛) := (sec 𝔛.idealAt n).map red.toLinearMap

instance : SetLike.GradedMonoid (onZ 𝔛) where
  one_mem := ⟨1, fun _ => SetLike.GradedOne.one_mem, map_one red⟩
  mul_mem := by rintro _ _ _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact Submodule.mem_map.2 ⟨f * g, sec_mul a b, by simp⟩

theorem isPair_forms (h : 𝔛.IsFiniteMap e x) {w w' : ℕ} {u v : MvPolynomial _ k} (hu : u.IsHomogeneous w) (hv : v.IsHomogeneous w') (z : u ≠ 0)
    (co : IsRelPrime u v) (y : 𝔛.Z) : IsPair ((aeval (red <| taylorSeriesFamily 𝔛 <| x ·) u).stalk y) ((aeval (red <| taylorSeriesFamily 𝔛 <| x ·) v).stalk y) := by
  obtain ⟨i, n⟩ := h.covers y
  have fl := (h.isParameters (𝔛.isChart_chart y) (𝔛.mem_chart y) n).flat_quotient Sum.inr_injective (s := .range .inl) (by simp)
  rw [← Set.range_comp, Sum.elim_comp_inl] at fl
  simp only [MvPolynomial.comp_aeval_apply, stalk_red]
  rw [← constantCoeff_taylorSeriesFamily] at n
  refine isPair_of_flat hu hv z co (i := i) ((isUnit_iff.2 n).map (Ideal.Quotient.mk _)) fl (fun j => 𝔛.value y (x (i.succAbove j)) / 𝔛.value y (x i))
    fun j => congrArg (Ideal.Quotient.mk _) (?_ : taylorSeriesFamily 𝔛 _ y = taylorSeriesFamily 𝔛 _ y * (taylorSeriesFamily 𝔛 _ y * (taylorSeriesFamily 𝔛 _ y)⁻¹ - .C _ + .C _))
  rw [sub_add_cancel, mul_left_comm, MvPowerSeries.mul_inv_cancel _ n, mul_one]

theorem isIntegral_section (h : 𝔛.IsFiniteMap e x) (pos : 0 < n) (m : f ∈ sec 𝔛.idealAt n) :
    (cone (k := k) e (red <| taylorSeriesFamily 𝔛 <| x ·)).toRingHom.IsIntegralElem (single n (red f)) := by
  lift n to ℕ using pos.le
  have := h.integral n (by omega) _ (regular_of_mem m)
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨F, mon, z⟩ := this
  obtain ⟨F, rfl, -, mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (AlgHom.rangeRestrict _).toRingHom (AlgHom.rangeRestrict_surjective _) F) mon
  set G := F.eval₂ (cone e (red <| taylorSeriesFamily 𝔛 <| x ·)).toRingHom (single n (red f)) with eG
  suffices IsNilpotent G from let ⟨N, z⟩ := this; ⟨F ^ N, mon.pow N, by rwa [Polynomial.eval₂_pow]⟩
  have tot : G ∈ total (onZ 𝔛) := by
    rw [eG, Polynomial.eval₂_eq_sum]
    exact sum_mem fun _ _ => mul_mem (cone_mem_total (B := onZ 𝔛) (fun i => ⟨_, taylorSeriesFamily_mem (h.family i), rfl⟩) _)
      (pow_mem (single_mem_total (B := onZ 𝔛) ⟨f, m, rfl⟩) _)
  rw [← G.sum_coeff_single]
  refine isNilpotent_sum fun l _ => ?_
  obtain ⟨g, m, eq : red g = _⟩ := tot l
  suffices ∀ y, (g y).constantCoeff = 0 from (eventually_pow_mem m this).exists.imp fun N z => by
    rw [AddMonoidAlgebra.single_pow, ← eq, ← map_pow, (red_eq (g := 0)).2 (by simpa using z)]; simp
  intro y
  let v : Red 𝔛 →+* k := (Ideal.Quotient.lift (𝔛.idealAt y) MvPowerSeries.constantCoeff fun φ m =>
    constantCoeff_eq (ψ := 0) ((sub_zero φ).symm ▸ m)).comp (Red.stalk y).toRingHom
  have ev (f) : v (red f) = (f y).constantCoeff := by rw [RingHom.comp_apply]; exact congrArg _ (stalk_red y)
  have ec (c) : v (algebraMap k _ c) = c := red.commutes (A := Fn 𝔛) c ▸ (ev _).trans (by simp [MvPowerSeries.algebraMap_apply])
  suffices AddMonoidAlgebra.mapRingHom ℤ v G = 0 by simpa [← eq, ev] using congrArg (·.coeff l) this
  have z := congrArg ((Polynomial.toLaurent.comp (Pi.evalRingHom (fun _ => Polynomial k) y)).comp (algebraMap _ _)) z
  rw [Polynomial.eval₂_map, map_zero, Polynomial.hom_eval₂] at z
  rw [← z, eG, Polynomial.hom_eval₂]
  congr 1
  · exact MvPolynomial.ringHom_ext (by simp [ec, ← LaurentPolynomial.single_eq_C]) (by simp [cone, ev, onCone, ← LaurentPolynomial.single_eq_C_mul_T])
  · simp [ev, onCone, LaurentPolynomial.single_eq_C_mul_T (f y).constantCoeff]

section
variable (S : Subalgebra k (AddMonoidAlgebra (Red 𝔛) ℤ)) (e : ℕ) (g : Fn 𝔛) {U : Opens 𝔛.Z}

def Good (n : ℤ) (a : 𝔛.O U) (M : ℕ) : Prop := ∃ f ∈ sec 𝔛.idealAt (M * e + n), single (M * e + n) (red f) ∈ S ∧
  ∀ y (h : y ∈ U), Ideal.Quotient.mk (𝔛.idealAt y) (f y) = Ideal.Quotient.mk _ (g y) ^ M * Ideal.Quotient.mk _ (𝔛.series h a)

variable {S e g} {n' l : ℤ} {a a' : 𝔛.O U} {M M' : ℕ}

theorem Good.mul (d : n + n' = l) : Good S e g n a M → Good S e g n' a' M' → Good S e g l (a * a') (M + M') := fun ⟨f, m, i, z⟩ ⟨f', m', i', z'⟩ => by
  subst d
  exact ⟨f * f', sec_mul m m', by convert mul_mem i i' using 1; rw [single_mul_single, map_mul]; congr 1; push_cast; ring,
    fun y h => by simp only [map_mul, Pi.mul_apply, z y h, z' y h]; ring⟩

theorem Good.add : Good S e g n a M → Good S e g n a' M → Good S e g n (a + a') M := fun ⟨_, m, i, z⟩ ⟨_, m', i', z'⟩ =>
  ⟨_, add_mem m m', by simpa using add_mem i i', fun y h => by simp [z y h, z' y h, mul_add]⟩

def fractions (one : Good S e g 0 (1 : 𝔛.O U) 1) : Subalgebra k (𝔛.O U) where
  carrier := {a | ∃ M, Good S e g 0 a M}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul (add_zero 0) b⟩
  add_mem' := fun ⟨M, a⟩ ⟨N, b⟩ => by
    have up {a : 𝔛.O U} {M} (h : Good S e g 0 a M) (N) : Good S e g 0 a (M + N) := by
      induction N with
      | zero => exact h
      | succ N i => simpa only [mul_one, add_assoc] using i.mul (add_zero 0) one
    exact ⟨_, (up a N).add (add_comm N M ▸ up b M)⟩
  algebraMap_mem' r := ⟨0, algebraMap k _ r, fun y => by simpa using SetLike.algebraMap_mem_graded (mod _ y) r, by simpa using S.algebraMap_mem r, by simp⟩

theorem good_zero (c : 𝔛.IsChart U) (one : Good S e g 0 (1 : 𝔛.O U) 1) {t : Set (𝔛.deg U 0 ⧸ 𝔛.ideal₀ U)} (top : Algebra.adjoin k t = ⊤)
    (h : ∀ q ∈ t, ∃ M, Good S e g 0 q.out.1 M) (m : a ∈ 𝔛.deg U 0) : ∃ M, Good S e g 0 a M := by
  have : ⊤ ≤ ((fractions one).comap (IsScalarTower.toAlgHom k (𝔛.deg U 0) _)).map (Ideal.Quotient.mkₐ k (𝔛.ideal₀ U)) :=
    top ▸ Algebra.adjoin_le fun q m => ⟨q.out, h q m, Ideal.Quotient.mk_out q⟩
  obtain ⟨a', ⟨M, f, m, i, z⟩, d⟩ := @this (Ideal.Quotient.mk _ ⟨a, m⟩) trivial
  refine ⟨M, f, m, i, fun y h => (z y h).trans (congrArg _ (Ideal.Quotient.eq.2 ?_))⟩
  rw [← map_sub, ← 𝔛.map_ideal_series c h]; exact Ideal.mem_map_of_mem _ ((Ideal.Quotient.eq (I := 𝔛.ideal₀ U)).1 d :)

end

variable {J : Set (AddMonoidAlgebra (Red 𝔛) ℤ)} (hJ : ∀ n > 0, ∀ f ∈ sec 𝔛.idealAt n, single n (red f) ∈ J)
include hJ

theorem eventually_mem_adjoin (pos : 0 < n) (m : f ∈ sec 𝔛.idealAt n) : ∀ᶠ s : Finset J in atTop, single n (red f) ∈ Algebra.adjoin k (Subtype.val '' (s : Set J)) :=
  (eventually_ge_atTop {⟨_, hJ n pos f m⟩}).mono fun _ h => Algebra.subset_adjoin ⟨_, Finset.singleton_subset_iff.1 h, rfl⟩

theorem eventually_generates {b : ∀ U, 𝔛.O U} (fam : 𝔛.IsFamily e b) (pos : 0 < e) (c : 𝔛.IsChart (𝔛.support b)) :
    ∀ᶠ s : Finset J in atTop, ∀ n, ∀ f ∈ sec 𝔛.idealAt n, ∃ M : ℕ,
      single (e : ℤ) (red (taylorSeriesFamily 𝔛 b)) ^ M * single n (red f) ∈ Algebra.adjoin k (Subtype.val '' (s : Set J)) := by
  set U := 𝔛.support b
  let Good (s : Finset J) := Good (U := U) (Algebra.adjoin k (Subtype.val '' (s : Set J))) e (taylorSeriesFamily 𝔛 b)
  have base {n a} (m : a ∈ 𝔛.deg U n) : ∀ᶠ s in atTop, ∃ M, Good s n a M := by
    obtain ⟨M, l, g, hg, z⟩ := ((eventually_gt_atTop n.natAbs).and (𝔛.eventually_extend fam c m)).exists
    have := Nat.le_mul_of_pos_right M pos
    refine (eventually_mem_adjoin hJ (by omega) (taylorSeriesFamily_mem hg)).mono fun s i => ⟨M, _, taylorSeriesFamily_mem hg, i, fun y h => ?_⟩
    simp only [← Ideal.Quotient.eq.2 (series_sub_taylorSeriesFamily hg c h), ← Ideal.Quotient.eq.2 (series_sub_taylorSeriesFamily fam c h), ← map_pow, ← map_mul]
    exact (Ideal.Quotient.eq.2 (by rw [← map_sub, ← 𝔛.map_ideal_series c h]; exact Ideal.mem_map_of_mem _ z)).symm
  obtain ⟨t : Finset (𝔛.deg U 0 ⧸ 𝔛.ideal₀ U), top⟩ := 𝔛.finiteType c
  obtain ⟨u, mu, v, mv, uv⟩ := 𝔛.exists_units c 1
  filter_upwards [base mu, base mv, t.eventually_all.2 fun q _ => base q.out.2, eventually_mem_adjoin hJ (by omega) (taylorSeriesFamily_mem fam)] with s gu gv gt gb
  have all (n) : ∀ a ∈ 𝔛.deg U n, ∃ M, Good s n a M := by
    induction n with
    | zero => exact fun _ => good_zero c ⟨taylorSeriesFamily 𝔛 b, by simpa using taylorSeriesFamily_mem fam, by simpa using gb, by simp⟩ top gt
    | succ n i =>
      intro a m
      obtain ⟨⟨_, h⟩, _, h'⟩ := And.intro (i _ (by simpa using SetLike.mul_mem_graded m mv)) gu
      exact ⟨_, by simpa only [mul_assoc, mul_comm v, uv, mul_one] using h.mul rfl h'⟩
    | pred n i =>
      intro a m
      obtain ⟨⟨_, h⟩, _, h'⟩ := And.intro (i _ (by simpa using SetLike.mul_mem_graded m mu)) gv
      exact ⟨_, by simpa only [mul_assoc, uv, mul_one] using h.mul (sub_eq_add_neg ..).symm h'⟩
  intro n f m
  obtain ⟨a, ma, sa⟩ := 𝔛.exists_of_isGermMod c (N := 1) (n := n) (F := f) fun y _ => ((pow_one 𝔛.idealAt).symm ▸ m y : f ∈ mod (𝔛.idealAt ^ 1) y n)
  obtain ⟨M, g, mg, i, z⟩ := all n a ma
  obtain ⟨N, z⟩ := (eventually_vanish (taylorSeriesFamily_mem fam) (sub_mem (sec_mul (sec_pow (taylorSeriesFamily_mem fam) M rfl) m rfl) mg) fun y u => by
    have h := (isUnit_taylorSeriesFamily fam).1 u
    refine Ideal.Quotient.eq.1 (Eq.trans ?_ (z y h).symm)
    rw [Ideal.Quotient.eq.2 ((pow_one (𝔛.idealAt y)).le (sa y h))]; simp).exists
  refine ⟨N + M, ?_⟩
  convert mul_mem (pow_mem gb N) i using 1
  simp only [AddMonoidAlgebra.single_pow, single_mul_single, ← map_pow red, ← map_mul red]
  exact congrArg₂ _ (by simp; ring) (red_eq.2 fun y => by convert z y using 1; simp; ring)

omit hJ in
theorem isFinite_onZ (h : 𝔛.IsFiniteMap e x) : IsFinite k (onZ 𝔛) e (red <| taylorSeriesFamily 𝔛 <| x ·) := by
  let J := {g | (cone (k := k) e (red <| taylorSeriesFamily 𝔛 <| x ·)).toRingHom.IsIntegralElem g}
  have hJ : ∀ n > 0, ∀ f ∈ sec 𝔛.idealAt n, single n (red f) ∈ J := fun _ pos _ => isIntegral_section h pos
  obtain ⟨w, m, b, pos, fam, c, -, cov⟩ := 𝔛.exists_cover (P := fun _ => True) fun _ => ⟨⊤, trivial, trivial⟩
  have cov : IsCover 𝔛.idealAt w (taylorSeriesFamily 𝔛 <| b ·) := ⟨pos, fun a => taylorSeriesFamily_mem (fam a), fun y => (cov y).imp fun a => (isUnit_taylorSeriesFamily (fam a)).2⟩
  choose K big g mg eq using fun i => ((eventually_gt_atTop w).and (cov.eventually_sum h.pos (taylorSeriesFamily_mem (h.family i)))).exists
  obtain ⟨s, gen, sb, sg⟩ := ((eventually_all.2 fun a => eventually_generates hJ (fam a) pos (c a)).and <|
    (eventually_all.2 fun a => eventually_mem_adjoin hJ (by omega) (cov.mem a)).and <| eventually_all.2 fun i => eventually_all.2 fun a =>
      eventually_mem_adjoin hJ (by have := (big i).trans_le (Nat.le_mul_of_pos_right _ h.pos); omega) (mg i a)).exists
  refine isFinite (two_pos.trans_le 𝔛.two_le) h.pos (fun i => ⟨_, taylorSeriesFamily_mem (h.family i), rfl⟩)
    (fun _ q hq z a d => Red.eq_zero fun y =>
      (isPair_forms h hq (MvPolynomial.isHomogeneous_one ..) z isRelPrime_one_right y).left _ (by rw [← map_mul, d, map_zero]))
    (s.finite_toSet.image Subtype.val) (by rintro _ ⟨g, -, rfl⟩; exact g.2) ?_
  rintro i n _ ⟨f, mf, rfl⟩
  obtain ⟨M, z⟩ := exists_sum_pow_mul_mem (sg i) sb (gen · n f mf)
  refine ⟨K i * M, ?_⟩
  rw [pow_mul, AddMonoidAlgebra.single_pow, ← map_pow red, red_eq.2 (eq i), map_sum, ← AddMonoidAlgebra.singleAddHom_apply (K i • (e : ℤ)), map_sum]
  simpa using z

end RamanujanBound.Formal.Count
