import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.IdealBoxes
import Gln.Reciprocity.FontaineMazur.Windows.Congruence
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AlmostHomomorphismAction
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PlacesOverPrime

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

open FontaineMazurTheory.Fine.Scale

theorem disagreement_ideal_graphOf {p : ℕ} [NeZero p] (prime : p.Prime) (f : Ω → ℤ) :
    Wide X (log p) (fun x : Ω × ZMod p => -1 * f x.1 + x.2.val) ∧ ∀ {a : ℝ} {d : Λ}, 0 < d → d ≤ exp a • P p →
      (G.pairingAt d).dis (ideal W a (log p) fun x : Ω × ZMod p => -1 * f x.1 + x.2.val) (G.points.graphOf fun x => (f x : ZMod p)) = 0 := by
  set F := fun x : Ω × ZMod p => -1 * f x.1 + x.2.val
  set θ := fun x => (f x : ZMod p)
  let Q := Placement.std (Ω × ZMod p) 0
  let R := (Q.map (shearBy θ).symm).snd.map (Equiv.funUnique Unit _).symm
  have get : (fun o (_ : Unit) => (F (Q.get o) : ZMod p)) = R.get := by
    ext o
    change _ = (Q.get o).2 - θ (Q.get o).1
    simp [F, θ, neg_add_eq_sub]
  have coord : (LatticeBox.coordMod (Pi.basisFun ℤ Unit) p ∘ fun o _ => F (Q.get o)) = R.get := by
    rw [← get]
    ext
    simp [LatticeBox.coordMod]
  have uniform : LatticeBox.UniformMod (Pi.basisFun ℤ Unit) p fun o _ => F (Q.get o) :=
    ⟨Q.uniform.isLocal.comp fun x _ => F x, coord ▸ R.uniform, coord ▸ R.uniform.isLocal.independent_unit⟩
  have period (a) : interval a (log p) = .window 1 (exp a) (p * exp a) := by
    rw [interval, Real.exp_add, Real.exp_log (Nat.cast_pos.2 prime.pos), mul_comm]
  have wide : Wide X (log p) F := ⟨Real.log_natCast_nonneg p, alwaysFull_intCast (n := 1) (hi := p * exp 0) prime (Real.exp_pos 0) (by simp)
    (fun _ => period 0 ▸ ModP.DigitProfile.isSupportedIn_window ..) (Z := fun _ => ()) (by rwa [pow_one])⟩
  refine ⟨wide, fun {a d} pos le => ?_⟩
  let y : G.points.Point (Ω × ZMod p) := .relabel (shearBy θ) (.sum 0 (.block G _ 1))
  have same : CongruentMod d (legs W a (log p) F).filt y.filt := by
    have := (W.congruentMod_info (Real.exp_pos a) (Real.exp_pos a).le notMem_ramified_rat uniform prime le_rfl).mono pos.le le
    rw [get, info_get, Placement.block_map] at this
    rwa [← Point.read_std, ← Point.read_std, wide.read_legs W, period, Point.relabel_read, Point.sum_read, Point.zero_read, zero_coneAdd,
      Point.block_read]
  have graph (M : Points) : M.graphOf θ = M.relabel (shearBy θ) (M.sum 0 (M.whole _)) ∔ M.neg _ := by
    rw [← M.info_snd, M.relabel_info]
    rfl
  have norm : ‖legs W a (log p) F‖ = ‖y‖ := same.norm_eq pos
  rw [graph, ideal, Points.Pairing.localDistance_coneAdd_neg, ← (G.pairingAt d).dis_self_eq_zero (legs W a (log p) F)]
  change (G.pairingAt d).dis _ y = _
  rw [Points.Pairing.dis, Points.Pairing.dis, G.pairingAt_pair pos, G.pairingAt_pair pos, same, norm]

variable {I : Type} {S : Scale I} {A : I → Type} {a l : I → ℝ} {n p : I → ℕ} [∀ i, NeZero (p i)] {d : I → Λ}

theorem close_remainder {k : ∀ i, A i → ℕ} {e : I → ℝ} (small : S.Small e) (le : ∀ i x, k i x ≤ exp (e i) * p i) :
    S.Close (fun i x => ((k i x : ZMod (p i)).val : ℤ)) fun i x => k i x := by
  obtain ⟨e', small, nonneg, more⟩ := small.exists_nonneg
  have few : S.HasSmallRange fun i x => k i x / p i := by
    refine fewValues_of_lt (n := fun i => ⌊exp (e' i)⌋₊ + 1) (((S.small_const (log 2)).add small).mono fun i => ?_) fun i x => ?_
    · rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log two_pos, Nat.cast_succ]
      linarith [Nat.floor_le (Real.exp_pos (e' i)).le, Real.one_le_exp (nonneg i)]
    · exact Nat.lt_succ_of_le (Nat.le_floor (Nat.cast_div_le.trans
        (div_le_of_le_mul₀ (by positivity) (by positivity) (by grw [le, more]))))
  refine ⟨(few.map fun i q => (-(p i * q) : ℤ)).of_eq fun i x => ?_⟩
  rw [ZMod.val_natCast, Int.natCast_mod, Int.emod_def, Int.natCast_div]
  ring

variable (S p) in
theorem isAlmostHom_remainder : S.IsAlmostHom fun i (x : ZMod (p i)) => (x.val : ℤ) := by
  refine ⟨(close_remainder (p := p) (k := fun i (x : ZMod (p i) × ZMod (p i)) => x.1.val + x.2.val) (S.small_const (log 2))
    fun i x => ?_).of_sub fun i x => ?_⟩
  · rw [Real.exp_log two_pos, two_mul]
    exact_mod_cast add_le_add x.1.val_le x.2.val_le
  · simp only [Nat.cast_add, ZMod.natCast_zmod_val]

omit [∀ i, NeZero (p i)] in
variable (S p) in
theorem isAlmostHom_residue : S.IsAlmostHom fun i (x : ℤ) => (x : ZMod (p i)) := isAlmostHom_of_add fun _ => Int.cast_add

theorem moderate_of_digits (bounded : S.Bounded fun i => n i) : S.Moderate fun i => Ball (n i) :=
  ⟨inferInstance, (bounded.const_mul (log 2)).mono fun i => by simp [mul_comm]⟩

theorem moderate_of_isOver (above : Poles.IsOver P S p d a l) (bounded : S.Bounded l) : S.Moderate fun i => ZMod (p i) :=
  ⟨inferInstance, (bounded.add above.near.bounded).mono fun i => by rw [Nat.card_zmod]; linarith [le_abs_self (log (p i) - l i)]⟩

theorem le_of_isOver {n p : ℕ} {l : ℝ} (le : l ≤ n * log 2) : p ≤ exp |log p - l| * 2 ^ n := by
  rw [← Real.exp_log (show (0 : ℝ) < 2 ^ n by positivity), Real.log_pow, ← Real.exp_add]
  exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 (by linarith [le_abs_self (log p - l)]))

variable [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [S.Moderate A] {f : ∀ i, A i → ℤ} (E : Elements S fun i => G.pairingAt (d i))

theorem dim_group_ideal (hf : ∀ i, Wide X (l i) (f i)) (hom : S.IsAlmostHom f) (a : I → ℝ) :
    E.dim (E.group fun i => ideal W (a i) (l i) (f i)) = E.entropy A - E.value l := by
  have := isCrudeSubgroup_ideal W hf hom a
  rw [E.dim_group, funext fun i => (hf i).mass_ideal W (a i), E.value_sub, neg_sub]
  rfl

theorem group_ideal_le_ker (hf : ∀ i, Wide X (l i) (f i)) (hom : S.IsAlmostHom f) (bounded : S.Bounded l) (above : Poles.IsOver P S p d a l) :
    (E.group fun i => ideal W (a i) (l i) (f i)) ≤ (E.inducedElementHom fun i x => (f i x : ZMod (p i))).ker := fun x mem => by
  have := moderate_of_isOver above bounded
  obtain ⟨e₀, small, depth⟩ := above.le
  obtain ⟨e, small, nonneg, more⟩ := small.exists_nonneg
  let F (i) (x : A i × ZMod (p i)) : ℤ := -1 * f i x.1 + x.2.val
  have homF : S.IsAlmostHom F := ((hom.comp isAlmostHom_fst).neg.add ((isAlmostHom_remainder S p).comp isAlmostHom_snd)).congr
    (close_of_eq fun _ _ => by simp only [F, neg_one_mul])
  have residue := (isAlmostHom_residue S p).comp hom
  have hF (i) : Wide X (l i) (F i) := ((hf i).const_mul (r := -1) (by simp)).add_right fun y : ZMod (p i) => y.val
  have hF' (i) : Wide X (log (p i)) (F i) := (disagreement_ideal_graphOf W (above.prime i) (f i)).1
  have := isCrudeSubgroup_ideal W hF' homF fun i => a i + e i
  have := (residue.represents_graph (P := fun _ => G.points)).isCrudeSubgroup
  have arrow := arrow_ideal_of_close W (a := a) hf hF homF (fun _ => le_rfl) (fun _ => le_rfl) (θ := fun _ x => (x, 0)) (r := fun _ => -1)
    (by simp) (close_of_eq (by simp [F]))
  have inside := (arrow.near_right (y' := fun i => ideal W (a i + e i) (log (p i)) (F i)) <|
    ((small.add small).add above.near).mono fun i => by
      refine (congrArg (· ^ 2) (G.points.dist_coneAdd_neg ..)).trans_le (((hF i).dist_sq_le W (hF' i) ..).trans ?_)
      have := nonneg i
      grind).map_mem (fun _ => .inl _ _) mem
  rw [E.group_eq_of_short_disagreement _ (fun i => G.points.graphOf fun x => (f i x : ZMod (p i))) ((S.short_const 0).mono
    (fun _ => Points.Pairing.inducedDist_nonneg ..) fun i => ((disagreement_ideal_graphOf W (above.prime i) (f i)).2 (above.pos i)
      ((depth i).trans (smul_le_smul_of_nonneg_right (by grw [more]) (P.nonneg _)))).le), E.group_graphOf residue] at inside
  simpa using inside

theorem group_ideal_eq_ker (bounded : S.Bounded fun i => n i) (mem : ∀ i, l i ∈ Set.Icc 0 (n i * log 2)) (above : Poles.IsOver P S p d a l) :
    (E.group fun i => ideal W (a i) (l i) (value (n i))) = (E.inducedElementHom fun i x => (value (n i) x : ZMod (p i))).ker := by
  have short : S.Bounded l := (bounded.const_mul (log 2)).mono fun i => (mem i).2.trans_eq (mul_comm ..)
  have := moderate_of_digits bounded
  have := moderate_of_isOver above short
  have wide (i) : Wide X (l i) (value (n i)) := wide_value (mem i).1 (mem i).2
  have hom : S.IsAlmostHom fun i => value (n i) := isAlmostHom_remainder S _
  have := isCrudeSubgroup_ideal W wide hom a
  have residue := (isAlmostHom_residue S p).comp hom
  have back := (isAlmostHom_residue S fun i => 2 ^ n i).comp (isAlmostHom_remainder S p)
  have close := (isAlmostHom_residue S p).close (close_remainder (p := fun i => 2 ^ n i) (k := fun i (y : ZMod (p i)) => y.val) above.near
    fun i y => (Nat.cast_le.2 y.val_le).trans (by simpa using le_of_isOver (mem i).2))
  have onto : (E.inducedElementHom fun i x => (value (n i) x : ZMod (p i))).range = ⊤ := AddMonoidHom.range_eq_top.2 fun y =>
    ⟨_, (E.inducedElementHom_comp residue back y).trans <| by
      rw [E.almostHomMap_congr_of_close (θ' := fun _ y => y) (residue.comp back) (close.of_sub fun _ _ => by
        simp only [value, Int.cast_natCast, ZMod.natCast_zmod_val]), E.inducedElementHom_id]⟩
  have rank := E.rank_add_dim_ker (E.inducedElementHom fun i x => (value (n i) x : ZMod (p i)))
  rw [Elements.rank, onto, E.dim_top, show (E.entropy fun i => ZMod (p i)) = E.value l from
    E.value_eq above.near fun i => by rw [Nat.card_zmod]] at rank
  exact E.eq_of_le_of_dim_le (group_ideal_le_ker W E wide hom short above) (by rw [dim_group_ideal W E wide hom]; linarith)

end FontaineMazurTheory.Local.Infinity.Legs
