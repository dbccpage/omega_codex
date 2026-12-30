import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.SplitPlaces
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.ThetaSeries
import Gln.GaussianModel.Ramanujan.BaseChange.HeckeOperators

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped Classical
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {u v : Place E} {c : E} (M : Model c v L) {S : Finset (Place E)}
  {φ : Matrix (Fin n) (Fin n) (Loc u) → ℂ} {χ : Matrix (Fin n) (Fin n) (Loc v) → ℂ} {h : Hecke n} {m : ℤ}

theorem ev_turn (g : GA n L) (X) : (turn M g X).map (ev v) = move ((comp M.w g).1.map M.inert.equiv) (X.map (ev v)) := by
  have key (x) : quadMap (ev v) (ev_algebraMap v c) (M.equiv (adeleAt M.w x)) = M.inert.equiv x := by
    rw [M.equiv_adeleAt, quadMap_pair, ev_adeleAt, ev_adeleAt, pair_first]
  have e (x) : adeleAt M.w (ev M.w x) = adeleAt M.w 1 * x := Adele.ext (by simp) fun p => by obtain rfl | ne := eq_or_ne p M.w <;> simp [*]
  rw [turn, map_move _ (ev_algebraMap v c)]
  refine congrArg (move · _) (Matrix.ext fun i j => ?_)
  simp only [Matrix.map_apply, Cusp.comp_apply]
  rw [← key, e, map_mul, map_mul, key, map_one, one_mul]

theorem turn_matrixAt {R : Type} [CommRing R] (f : Adele E →+* R) (z : ∀ x, f (adeleAt v x) = 0) (g : GL (Fin n) _) (X) :
    (turn M (matrixAt M.w g) X).map f = X.map f := by
  conv_rhs => rw [← turn_one M X]
  rw [turn, turn, map_move f rfl, map_move f rfl]
  refine congrArg (move · _) (Matrix.ext fun i j => ?_)
  simp only [Matrix.map_apply, matrixAt_apply, map_add, M.equiv_adeleAt, quadMap_pair, z]
  exact add_eq_left.2 (by ext <;> simp [pair])

def Fixed (χ : Matrix (Fin n) (Fin n) (Loc v) → ℂ) : Prop := ∀ k ∈ maximalCompact n M.w, ∀ X, χ (move (k.1.map M.inert.equiv) X) = χ X

def pushed (h : Hecke n) (m : ℤ) (χ : Matrix (Fin n) (Fin n) (Loc v) → ℂ) (X : Matrix (Fin n) (Fin n) (Loc v)) : ℂ :=
  atOne (M.w.adicCompletionIntegers L) h m fun g : GL (Fin n) (Loc M.w) => χ (move (g.1.map M.inert.equiv) X)

theorem whole_equiv {k : GL (Fin n) (Loc M.w)} (m : k ∈ maximalCompact n M.w) : Whole (GeneralLinearGroup.map M.inert.equiv.toRingHom k).1 := fun i j => by
  have := (M.inert.integral (k i j)).1 (mem_integers.1 (Bounded.mem_maximalCompact.1 m i j).1)
  exact ⟨this.2, by simpa [first] using (norm_sub_le_max _ _).trans (max_le this.1 this.2)⟩

theorem fixed_basic (l : ‖algebraMap E (Loc v) c‖ ≤ 1) : Fixed (n := n) M (basic (algebraMap E _ c)) := fun k m X => by
  have := basic_move (X := X) l (whole_equiv M m) (by rw [← map_inv]; exact whole_equiv M ((maximalCompact n M.w).inv_mem m))
  rwa [show (GeneralLinearGroup.map M.inert.equiv.toRingHom k).1 = k.1.map M.inert.equiv from Matrix.ext fun _ _ => rfl] at this

theorem Fixed.pushed (s : Fixed M χ) : Fixed M (pushed M h m χ) := fun k o X => by
  have e (g k : GL (Fin n) (Loc M.w)) : move ((g * k).1.map M.inert.equiv) X = move (k.1.map M.inert.equiv) (move (g.1.map M.inert.equiv) X) := by
    rw [← move_mul]; exact congrArg (move · X) (Matrix.map_mul (f := M.inert.equiv.toRingHom))
  have : Spherical (M.w.adicCompletionIntegers L) fun g : GL (Fin n) (Loc M.w) => χ (move (g.1.map M.inert.equiv) X) := fun k o g => by
    simp only [e, s k (Lat.smul_std_eq.1 o)]
  have := this.atOne (h := h) (m := m) k (Lat.smul_std_eq.2 o) 1
  simp only [one_mul] at this
  simpa only [e, Compare.pushed] using this

theorem compact_pushed (k : HasCompactSupport χ) : HasCompactSupport (pushed M h m χ) := by
  obtain ⟨s, z, e, -⟩ := exists_sum h m (M.w.adicCompletionIntegers L) (Loc M.w)
  refine .intro (s.isCompact_biUnion fun g _ => k.image (continuous_move_right (g⁻¹.1.map M.inert.equiv))) fun X => not_imp_comm.1 fun ne => ?_
  rw [pushed, e] at ne
  obtain ⟨g, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact Set.mem_biUnion m ⟨_, subset_closure (right_ne_zero_of_mul ne), move_inv_move (GeneralLinearGroup.map M.inert.equiv.toRingHom g)⟩

theorem eventually_away (l : ∀ p : Place E, ‖algebraMap E (Loc p) c‖ ≤ 1) (U) : ∀ᶠ g : GA n L in 𝓝 1, ∀ X, away U c (turn M g X) = away U c X := by
  have w : ∀ᶠ g : GA n L in 𝓝 1, ∀ i j, (M.equiv (g i j)).re ∈ GaussianFoundations.Ideles.integral E ∧ (M.equiv (g i j)).im ∈ GaussianFoundations.Ideles.integral E := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => (((isOpen_integral.preimage (continuous_re M)).inter
      (isOpen_integral.preimage (continuous_im M))).preimage (Units.continuous_val.matrix_elem i j)).mem_nhds ?_
    by_cases e : i = j <;> simp [e, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  filter_upwards [w, (continuous_inv.tendsto' 1 1 inv_one).eventually w] with g a b X
  refine away_congr fun p _ => ?_
  rw [turn, map_move _ (ev_algebraMap p c)]
  exact basic_move (g := GeneralLinearGroup.map ((quadMap _ (ev_algebraMap p c)).comp M.equiv.toRingHom) g) (l p)
    (fun i j => ⟨(a i j).1 p, (a i j).2 p⟩) fun i j => ⟨(b i j).1 p, (b i j).2 p⟩

theorem eventually_step (s : IsStep φ) : ∀ᶠ g : GA n L in 𝓝 1, ∀ X, φ ((turn M g X).map (ev u)) = φ (X.map (ev u)) := by
  let f := GeneralLinearGroup.map (n := Fin n) ((quadMap _ (ev_algebraMap u c)).comp M.equiv.toRingHom)
  have k := (Units.continuous_val.comp (continuous_fst (X := GA n L) (Y := Matrix (Fin n) (Fin n) (Loc u)))).matrix_elem
  refine (step_fixed s (act := fun g => move (f g).1) (continuous_move (fun i j => (continuous_ev u).comp ((continuous_re M).comp (k i j)))
    (fun i j => (continuous_ev u).comp ((continuous_im M).comp (k i j))) continuous_snd) (fun X => by rw [map_one, Units.val_one, move_one])
    fun g X => by rw [map_inv, move_inv_move]).mono fun g e X => ?_
  rw [turn, map_move _ (ev_algebraMap u c)]; exact e _

variable (R : Root S c) {f : GL (Fin n) (Part S) → ℂ}

theorem exists_sides : ∃ s : GA n L → GL (Fin n) (Part S) × GL (Fin n) (Part S), Continuous s ∧ s 1 = 1 ∧
    ∀ f g X, wide f (R.split (turn M g X)) = wide (fun x => f ((s g).1 * x * (s g).2)) (R.split X) := by
  let tr (g : GL (Fin n) (Part S)) : GL (Fin n) (Part S) :=
    ⟨g.1ᵀ, g⁻¹.1ᵀ, by rw [← transpose_mul, g.inv_mul, transpose_one], by rw [← transpose_mul, g.mul_inv, transpose_one]⟩
  have k : Continuous tr := Units.continuous_iff.2 ⟨Units.continuous_val.matrix_transpose, Units.continuous_coe_inv.matrix_transpose⟩
  have root {f g : Adele L → Adele E} (a : Continuous f) (b : Continuous g) : Continuous fun x => toPart S (f x) + toPart S (g x) * R.r :=
    ((continuous_toPart S).comp a).add (((continuous_toPart S).comp b).mul_const _)
  obtain ⟨A, B, a, b, e⟩ : ∃ A B : GA n L →* GL (Fin n) (Part S), Continuous A ∧ Continuous B ∧ ∀ g X, R.split (turn M g X) = (tr (A g)).1 * R.split X * (B g).1 := by
    refine ⟨GeneralLinearGroup.map ((R.hom.comp (starRingEnd _)).comp M.equiv.toRingHom), GeneralLinearGroup.map (R.hom.comp M.equiv.toRingHom),
      .generalLinearGroup_map ?_, .generalLinearGroup_map ?_, fun g X => R.split_move ..⟩
    · exact root ((continuous_re M).add ((continuous_im M).const_mul 1)) (continuous_im M).neg
    · exact root (continuous_re M) (continuous_im M)
  refine ⟨fun g => (long * tr (A g) * long, B g), (((k.comp a).const_mul long).mul_const long).prodMk b,
    by simp [show tr 1 = 1 from Units.ext transpose_one], fun f g X => ?_⟩
  rw [e]
  by_cases u : IsUnit (R.split X)
  · rw [← u.unit_spec, ← Units.val_mul, ← Units.val_mul, wide_coe, wide_coe]; simp only [mul_assoc, long_long_mul]
  · rw [wide_eq_zero u, wide_eq_zero (by rwa [Units.isUnit_mul_units, Units.isUnit_units_mul])]

variable (f φ χ) in
def carried (X : Matrix (Fin n) (Fin n) (Adele E)) : ℂ := glue S c φ χ X * wide f (R.split X)

theorem carried_near (l : ∀ p : Place E, ‖algebraMap E (Loc p) c‖ ≤ 1) (t : IsStep φ) :
    ∃ s : GA n L → GL (Fin n) (Part S) × GL (Fin n) (Part S), Continuous s ∧ s 1 = 1 ∧
    ∀ᶠ g in 𝓝 1, ∀ f χ X, Fixed M χ → carried φ χ R f (turn M g X) = carried φ χ R (fun x => f ((s g).1 * x * (s g).2)) X := by
  obtain ⟨s, k, one, e⟩ := exists_sides (n := n) M R
  refine ⟨s, k, one, ?_⟩
  filter_upwards [eventually_away M l (insert v (insert u S)), eventually_step M t, Bounded.eventually_away M.w] with g a b m f χ X x
  simp only [carried, glue, a, b, e, ev_turn, x _ m]

theorem continuous_carried (l : ∀ p : Place E, ‖algebraMap E (Loc p) c‖ ≤ 1) (t : IsStep φ) (x : Fixed M χ) (k : Continuous f) (X) :
    Continuous fun g => carried φ χ R f (turn M g X) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨s, k', -, e⟩ := carried_near M R l t
  have w (Y) : Continuous fun g => wide (fun x => f ((s g).1 * x * (s g).2)) Y := by
    by_cases u : IsUnit Y
    · obtain ⟨Y, rfl⟩ := u
      simp only [wide_coe]; fun_prop
    · simp only [wide_eq_zero u, continuous_const]
  rw [← mul_one g]
  refine ((Homeomorph.mulLeft g).comp_continuousAt_iff' _ 1).1
    (((w (R.split (turn M g X))).const_mul (glue S c φ χ (turn M g X))).continuousAt.congr (e.mono fun y e => ?_))
  exact (e f χ _ x).symm.trans (congrArg _ (turn_mul M g y X).symm)

variable (ne : u ≠ v) (o : v ∉ S)
include ne o

theorem carried_matrixAt (g X) :
    carried φ χ R f (turn M (matrixAt M.w g) X) = carried φ (fun X => χ (move (g.1.map M.inert.equiv) X)) R f X := by
  have e {p} (ne : p ≠ v) := turn_matrixAt M (ev p) (ev_adeleAt_ne ne) g X
  have s (i j) := congr($(turn_matrixAt M (toPart S) (toPart_adeleAt o) g X) i j)
  rw [carried, glue, ev_turn, comp_matrixAt, e ne, away_congr (Y := X) fun p m => by rw [e (ne_of_mem_of_not_mem (by simp) m).symm]]
  refine congrArg (_ * wide f ·) (Matrix.ext fun i j => ?_)
  simp only [Matrix.map_apply] at s
  simp only [Root.split, Matrix.map_apply, herm, of_apply, R.hom_pair, s]

theorem unramified_theta (x : Fixed M χ) : IsUnramified M.w (theta M (carried φ χ R f)) := fun k m g => by
  simp only [theta, turn_mul, carried_matrixAt M R ne o, x k m]

theorem hecke_theta (k : HasCompactSupport (carried φ χ R f)) :
    hecke M.w h m (theta M (carried φ χ R f)) = theta M (carried φ (pushed M h m χ) R f) := funext fun g => by
  obtain ⟨s, z, e, -⟩ := exists_sum h m (M.w.adicCompletionIntegers L) (Loc M.w)
  simp only [hecke, e, theta, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun x _ => (summable_terms M k _).mul_left _]
  simp only [turn_mul, carried_matrixAt M R ne o]
  simp only [carried, glue, pushed, e, Finset.sum_mul, mul_assoc]

end RamanujanBound.Change.Compare
