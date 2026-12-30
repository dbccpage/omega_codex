import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Transfer
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.RootFixingSymmetries
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Vectors
open Filter Theta Matrix Shtuka Reference

variable {ℓ : ℕ} [Fact ℓ.Prime] {W : HeightedPlaceSystem} {I : Index}

theorem nearly_skew {ι : Type} [Fintype ι] [DecidableEq ι] {X : Theta.Family ℓ ι} {x : I → X.Pt} (s : X.Small x) :
    ∀ᶠ ω in I.nearly fun _ => W.above 0, I.Moderate fun i => X.skew (x i) (W.pri (ω i)) := by
  obtain ⟨k, h⟩ := X.mild_skew
  have : ∀ᶠ v in I.nearly fun _ => AlgebraicPrime.lawAt 0, ∀ᶠ i in I.𝒰, ¬ (I.U i * X.h (x i)) ^ k < X.skew (x i) (v i) := by
    refine ⟨fun i => {v | (I.U i * X.h (x i)) ^ k < X.skew (x i) v}, Index.tendsto_ennreal_zero.2 fun ε hε => ?_, fun _ h => h⟩
    filter_upwards [I.eventually_ge 2, I.tendsto.inv_tendsto_atTop.eventually_le_const hε] with i a b
    rw [← AlgebraicPrime.volume_restrict (.inl rfl), MeasureTheory.Measure.restrict_apply' (AlgebraicPrime.measurableSet_p (· = 0)), Set.inter_comm]
    exact (h _ _ a).trans (ENNReal.ofReal_le_ofReal b)
  refine ((W.tendsto_prime_above (p := fun _ => 0) (.of_forall fun _ => .inl rfl)).eventually this).mono fun ω h => ?_
  exact ((I.hasSize_U.moderate.mul (Index.SizeLE.moderate s)).pow k).of_le <| h.mono fun i h =>
    (abs_of_nonneg (zero_le_one.trans (X.one_le_skew _ _))).trans_le (not_lt.1 h)

theorem frequently_mover {H : I → Subgroup GalQ} {v : I → AlgebraicPrime} {n : ℕ} (o : ∀ i, IsOpen (H i : Set GalQ))
    (b : ∀ i, (H i).index ≤ n) :
    ∃ᶠ ω in I.nearly fun i => W.above (v i).p, ∃ σ : I → GalQ, ∀ᶠ i in I.𝒰, σ i ∈ H i ∧ W.pri (ω i) = σ i • v i := by
  have : ∀ i, MeasureTheory.IsProbabilityMeasure (W.anchored (H i) (.of (v i))) :=
    fun i => W.isProbability_anchored (o i) (v i).zero_or_prime
  refine .filter_mono (Eventually.frequently ?_) (W.nearly_anchored_le_above (.of_forall b) fun i => .of (v i))
  exact (W.nearly_anchored (.of_forall o) _).mono fun ω h => ⟨_, h.mono fun i h =>
    ⟨h.2, by rw [Preworld.prime_eq_mover_smul h.1, Spot.prime_of₂]⟩⟩

variable [ElementFunctorNoiseTheory] [StateTheory] [HeightAverageLaws] [Theta.Theorem W] [Theta.Corollary W] [W.HasShtukas] [Chebotarev]
  {M : Moduli ℓ} [M.Germs] {V : WeightOne ℓ} {e : Qbar →+* ℂ} (D : Data M V e) {a : I → D.primes}

def onLift (a : D.primes) (x : D.Tensor) : D.Tensor := up V.O (D.toLift a 1).val * x * up V.O (D.toLift a 1)⁻¹.val

variable (a) in
structure Cut (σ : I → GalQ) where
  J : ℕ
  (s s' : Fin J → I → Matrix (HomologyBasisIndex (8 * D.h)) (HomologyBasisIndex (8 * D.h)) ℤ_[ℓ])
  (t t' : Fin J → I → V.O)
  c : I → ℝ
  moderate : I.Moderate c
  sum_s : ∀ᶠ i in I.𝒰, ∑ j, s j i * s' j i = 1
  sum_t : ∀ᶠ i in I.𝒰, ∑ j, t j i * t' j i = 1
  hom (j) : ∀ᶠ i in I.𝒰, (M.family _).IsHomAt (M.family _) (σ i ∘ D.x₀ (a i)) (D.x₀ (a i)) e (c i)
    ((D.toLift (a i) 1).val * s j i * (D.toLift (a i) (σ i))⁻¹.val)
  hom' (j) : ∀ᶠ i in I.𝒰, (M.family _).IsHomAt (M.family _) (D.x₀ (a i)) (σ i ∘ D.x₀ (a i)) e (c i)
    ((D.toLift (a i) (σ i)).val * s' j i * (D.toLift (a i) 1)⁻¹.val)
  linear : ∀ᶠ i in I.𝒰, ∀ x : D.Tensor, Order.Linear (D.frames.D (D.w (a i))).F (V.rep (D.v (a i)).frob) x → ∀ j k,
    up V.O (s k i) * x * up V.O (s' j i) = x.map (LinearMap.mulLeftRight ℤ_[ℓ] (t' j i, t k i))

theorem toLift_one (a) : (D.toLift a 1).val = (M.family _).betti (D.x₀ a) e * intMat ℤ_[ℓ] (D.f₀ a) := by
  rw [D.toLift_val, (M.basic D.dim_pos).gal_one (D.lift a).on, one_mul]

theorem exists_cut (F : Factors D.frames (M.family _)) (hp : I.HasSize (fun i => (D.v (a i)).p) 1) {σ : I → GalQ}
    (h : ∀ᶠ i in I.𝒰, σ i ∈ plain (D.w (a i)).P) : Nonempty (Cut D a σ) := by
  obtain ⟨J, s, s', u, u', c, m, h⟩ := (F I (fun i => D.w (a i)) _ e _ _ (by simpa only [D.w_p] using hp.moderate)
    fun i => D.lift (a i)).2 σ (h.mono fun i h => (mem_plain (D.w (a i)).ordinary.monic).1 h)
  choose θ one lin using fun i => exists_scalars V.traced D.frames I (D.root (a i))
  refine ⟨J, s, s', fun j i => θ i (s j i), fun j i => θ i (s' j i), c, m, h.mono fun _ h => h.1,
    h.mono fun i h => one i _ _ _ (fun j => ⟨(h.2 j).1, (h.2 j).2.1⟩) h.1, fun j => h.mono fun i h => ?_,
    fun j => h.mono fun i h => ?_, h.mono fun i h x l j k => lin i _ _ _ (h.2 k).1 (h.2 j).2.1 l⟩
  · obtain ⟨-, -, h, eq, -⟩ := h.2 j
    rwa [toLift_one, ← eq, mul_assoc (u j i), ← D.toLift_val, Units.mul_inv_cancel_right]
  · obtain ⟨-, -, -, -, h, eq⟩ := h.2 j
    rwa [D.toLift_val, ← eq, ← toLift_one, Units.mul_inv_cancel_right]

theorem map_sandwich {ι O : Type} [Fintype ι] [DecidableEq ι] [Ring O] [Algebra ℤ_[ℓ] O] (f : O →ₗ[ℤ_[ℓ]] O)
    (u u' : Matrix ι ι ℤ_[ℓ]) (x : Matrix ι ι O) : (up O u * x * up O u').map f = up O u * x.map f * up O u' := by
  ext j k
  rw [map_apply, ← entry_eq, ← entry_eq, map_entry]; rfl

theorem frequently_acts (F : Factors D.frames (M.family _)) (le : M.p₁ D.dim_pos ≤ D.v₁.p)
    (hp : I.HasSize (fun i => (D.v (a i)).p) 1) {l : List (I → D.Tensor)} (h : ∀ x ∈ l, x ∈ D.Λ W a) :
    ∃ᶠ ω in I.nearly fun i => W.above (D.v (a i)).p, Functorial W (M.theta D.dim_pos) (fun i => D.conjLift (a i) 1) ω ∧
      ∃ (J : ℕ) (u u' : Fin J → I → V.O), (∀ᶠ i in I.𝒰, ∑ j, u j i * u' j i = 1) ∧ ∀ x ∈ l, ∀ j k,
        Acts (M.theta D.dim_pos) (fun i => D.conjLift (a i) 1) ω (VirtualLatticeOfVariety W I V)
          fun i b c => u' j i * onLift D (a i) (x i) b c * u k i := by
  have Z := low_virtualLatticeOfVariety (W := W) D hp.moderate
  have s₀ := small_conj D hp fun _ => 1
  have all := l.finite_toSet.eventually_all.2 fun x hx => (h x hx).2.elim fun c v =>
    (map_conj D le hp v).mono fun ω h σ (an : Anchored W _ _ σ ω) => (⟨c, (h σ an).2⟩ : Integral _ _ _ _)
  refine ((frequently_mover (H := fun i => (D.A (a i)).G ⊓ plain (D.w (a i)).P)
    (fun i => (D.A _).isOpen.inter (isOpen_plain _)) fun i => Subgroup.index_inf_le.trans <|
      Nat.mul_le_mul (D.degree _) ((index_plain _).trans_eq (congrArg _ (D.w _).degree))).and_eventually
    (all.and (nearly_lattice (low_tate s₀ Z) _))).mono ?_
  rintro ω ⟨⟨σ, hσ⟩, all, L⟩
  obtain ⟨C⟩ := exists_cut D F hp (hσ.mono fun _ h => h.1.2)
  obtain ⟨b, hb⟩ := C.moderate
  have s := small_conj D hp σ
  have H (j) := (C.hom j).mono fun i => Moduli.theta_isHom (x := D.conjLift (a i) (σ i)) (y := D.conjLift (a i) 1)
  have H' (j) := (C.hom' j).mono fun i => Moduli.theta_isHom (y := D.conjLift (a i) (σ i)) (x := D.conjLift (a i) 1)
  refine ⟨?_, C.J, fun j i => C.t j i * V.base.ρ (σ i)⁻¹, fun j i => V.base.ρ (σ i) * C.t' j i, ?_,
    fun x hx j k => ?_⟩
  · intro N _ _ _ _ B g l L ⟨c, m⟩
    have m := m.tate s l l <| by
      filter_upwards [hσ,
        (tendsto_natCast_atTop_iff.1 (hp.tendsto_atTop one_pos)).eventually_ge_atTop (M.p₁ D.dim_pos)] with i h le
      rw [h.2]
      exact (Family.good _ one_pos
        (cong_ref_smul D (y := ⟨_, (D.lift _).on⟩) (D.isPrime _) le (D.good _) h.1.1 (D.congruent _))).2
    refine (Integral.sum .univ L L fun j => ⟨_, ((map_hom s s₀ l (H j) hb).fibre m.left L).comp <|
      m.comp ((map_hom s₀ s l (H' j) hb).fibre L m.left)⟩).congr (C.sum_s.mono fun i h => TensorProduct.ext' fun t y => ?_)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, toLin'_apply,
      mulVec_mulVec, ← TensorProduct.sum_tmul, ← sum_mulVec, mul_assoc, Units.inv_mul_cancel_left, ← Finset.mul_sum]
    simp only [← mul_assoc (C.s _ i), ← Finset.sum_mul, h, one_mul, Units.mul_inv, one_mulVec]
  · filter_upwards [C.sum_t, hσ] with i h m
    simp only [mul_assoc, ← mul_assoc (V.base.ρ _), V.base.inv_mul ⟨m.1.1.1, trivial⟩, one_mul, h]
  · obtain ⟨c, m⟩ := all x hx σ ⟨good D hp.moderate, .of_forall fun _ => D.frob _, hσ.mono fun _ h => h.1.1,
      hσ.mono fun _ h => h.2⟩
    refine ⟨_, (((map_hom s s₀ Z (H k) hb).fibre m.left L).comp <|
      m.comp ((map_hom s₀ s Z (H' j) hb).fibre L m.left)).congr ?_⟩
    filter_upwards [C.linear, (h x hx).1] with i lin l
    rw [← left_up, ← left_up, ← left_mul, ← left_mul]
    refine congrArg left (.trans (b := ((onLift D (a i) (x i)).map
      (LinearMap.mulLeftRight ℤ_[ℓ] (C.t' j i, C.t k i))).map (V.base.conj (σ i))) ?_ ?_)
    · rw [onLift, map_sandwich, map_sandwich, ← lin _ l, map_sandwich]
      simp only [map_mul, mul_assoc, up_cancel]
    · ext; simp only [map_apply, LinearMap.mulLeftRight_apply, GalRep.conj_apply, mul_assoc]

theorem frequently_entries (F : Factors D.frames (M.family _)) (hp : I.HasSize (fun i => (D.v (a i)).p) 1) :
    ∃ᶠ ω in I.nearly fun _ => W.above 0, ∃ (J : ℕ) (u u' : Fin J → I → V.O), (∀ᶠ i in I.𝒰, ∑ j, u j i * u' j i = 1) ∧
      ∀ x ∈ D.Λ W a, ∀ b c j k, ∃ ζ t, IsCovectorFamily W (M.theta D.dim_pos) (fun i => D.conjLift (a i) 1) ω ζ ∧
        IsVec W (M.theta D.dim_pos) (fun i => D.conjLift (a i) 1) ω t ∧
        ∀ᶠ i in I.𝒰, entry (fun b c => onLift D (a i) (x i) b c) (ζ i) (t i) = u' j i * x i b c * u k i := by
  let v : AlgebraicPrime := ⟨0, (NormedField.toAbsoluteValue _).comp e.injective, .inl ⟨rfl, e, fun _ => rfl⟩⟩
  have B := M.basic D.dim_pos
  obtain ⟨r, hr, len⟩ := (F I (fun i => D.w (a i)) _ e _ _ (by simpa only [D.w_p] using hp.moderate) fun i => D.lift (a i)).1
  refine ((frequently_mover (v := fun _ => v) (H := fun i => plain (D.w (a i)).P) (fun _ => isOpen_plain _)
    fun i => (index_plain _).trans_eq (congrArg _ (D.w _).degree)).and_eventually
    (nearly_skew (small_conj D hp fun _ => 1))).mono ?_
  rintro ω ⟨⟨σ, hσ⟩, sk⟩
  obtain ⟨C⟩ := exists_cut D F hp (hσ.mono fun _ h => inv_mem h.1)
  have key (j) := I.skolem <| (hσ.and <| len.and <| (C.hom j).and (C.hom' j)).mono fun i ⟨h, len, x, y⟩ =>
    integer_matrices (hg := D.dim_pos) (x := D.conjLift (a i) 1) (v := W.pri (ω i)) (by rw [h.2]; rfl)
      (fun _ => by rw [h.2]; rfl) (D.lift (a i)).unit len (toLift_one D _) (by rw [toLift_one]; rfl) x y
  choose N hN using key
  have mod := (sk.mul C.moderate).mul hr
  refine ⟨C.J, C.t, C.t', C.sum_t, fun x hx b c j k => ⟨fun i => (C.s k i * (D.toLift (a i) 1)⁻¹.val) b,
    fun i => ((D.toLift (a i) 1).val * C.s' j i).col c,
    ⟨fun m i => (N k i).1 b m, fun m => mod.of_le ((hN k).mono fun _ h => h.1 _ _), (hN k).mono fun i h => ?_⟩,
    ⟨fun m i => (N j i).2 m c, fun m => mod.of_le ((hN j).mono fun _ h => h.2.1 _ _), (hN j).mono fun i h => ?_⟩, ?_⟩⟩
  · ext n
    simp only [← h.2.2.1, Finset.sum_apply, Pi.smul_apply]
    simp only [mul_apply, zsmul_eq_mul, map_apply]
  · ext n
    simp only [← h.2.2.2, Finset.sum_apply, Pi.smul_apply, col_apply]
    simp only [mul_apply, zsmul_eq_mul', map_apply]
  · filter_upwards [C.linear, hx.1] with i lin l
    rw [entry_eq]
    refine .trans ?_ (congrFun₂ (lin _ l j k) b c)
    simp only [onLift, map_mul, mul_assoc, up_cancel]

set_option maxHeartbeats 1000000 in
theorem traces (F : Factors D.frames (M.family _)) (le : M.p₁ D.dim_pos ≤ D.v₁.p)
    (hp : I.HasSize (fun i => (D.v (a i)).p) 1) : D.Traces W a := by
  intro d ne h
  obtain ⟨l, hl, mem⟩ : ∃ l : List (I → D.Tensor), l.Forall₂ (fun x y => ∃ j k, y = fun i => x i j k) d ∧
      ∀ x ∈ l, x ∈ D.Λ W a := by
    clear ne
    induction d with
    | nil => exact ⟨[], .nil, by simp⟩
    | cons y d ih =>
      obtain ⟨⟨x, m, e⟩, h⟩ := List.forall_mem_cons.1 h
      obtain ⟨l, a, b⟩ := ih h
      exact ⟨x :: l, .cons e a, List.forall_mem_cons.2 ⟨m, b⟩⟩
  have b : Low W fun _ : I => W.β ℤ_[ℓ] := lowLattice_β W _ _
  have FV := facts (D.along a hp.moderate).base.small b
  have base : Base (VirtualLatticeOfVariety W I V) V.tr := ⟨b, low_virtualLatticeOfVariety D hp.moderate, V.isTrace.comm, by
    have := (vec_Z (z := fun _ => (1 : V.O))).2 FV.unit
    rwa [Fibre.Vec, LinearMap.toSpanSingleton_one_eq_algebraLinearMap] at this, covec_Z.2 FV.trace⟩
  have key := trace_integral (l := l.map fun x i b c => onLift D (a i) (x i) b c) (p := fun i => (D.v (a i)).p) base
    (small_conj D hp fun _ => 1) (by cases hl; exacts [(ne rfl).elim, List.cons_ne_nil _ _]) <| by
      refine (frequently_acts D F le hp mem).mono ?_
      rintro ω ⟨f, J, u, u', e, h⟩
      exact ⟨f, J, u, u', e, List.forall_mem_map.2 h⟩
  obtain ⟨ω, ⟨J, u, u', one, ent⟩, h⟩ := ((frequently_entries (W := W) D F hp).and_eventually key).exists
  clear key
  have L : (fib W ω).IsLattice fun _ => W.β ℤ_[ℓ] := Fibre.isLattice_β _
  let G (z : I → V.O) := Integral (fib W ω) (fun _ => W.β ℤ_[ℓ]) (fun _ => W.β ℤ_[ℓ])
    fun i => LinearMap.toSpanSingleton ℤ_[ℓ] ℤ_[ℓ] (V.tr (z i))
  have sum {f : Fin J → I → V.O} {z} (h : ∀ j, G (f j)) (e : ∀ᶠ i in I.𝒰, V.tr (∑ j, f j i) = V.tr (z i)) : G z :=
    (Integral.sum .univ L L h).congr (e.mono fun i e => LinearMap.ext_ring (by simpa using e))
  have cut := cut_prod (R := fun (x : I → HomologyBasisIndex (8 * D.h) → HomologyBasisIndex (8 * D.h) → V.O) (d : I → V.O) => ∃ ζ t,
      IsCovectorFamily W (M.theta D.dim_pos) (fun i => D.conjLift (a i) 1) ω ζ ∧
      IsVec W (M.theta D.dim_pos) (fun i => D.conjLift (a i) 1) ω t ∧ ∀ᶠ i in I.𝒰, entry (x i) (ζ i) (t i) = d i)
    (l := l.map fun x i b c => onLift D (a i) (x i) b c) one (by
      refine List.forall₂_map_left_iff.2 (((List.forall₂_and_left _ _).2 ⟨mem, hl⟩).imp ?_)
      rintro x _ ⟨m, b, c, rfl⟩ j k
      exact ent x m b c j k) ne G
    (fun f z h e => sum h (e.mono fun _ => congrArg _)) fun d k => (h d k).imp fun _ k => ⟨L, L, k⟩
  obtain ⟨c, m⟩ : G d.prod := sum (fun j => cut j j) <| one.mono fun i e => by
    conv_rhs => rw [← one_mul (d.prod i), ← e, Finset.sum_mul]
    simp only [map_sum, V.isTrace.comm _ (u _ i), mul_assoc (u _ i)]
  obtain ⟨n, k, pos, hn, hk, null⟩ := ElementFunctorNoiseTheory.fraction m.bdd
  exact ⟨k, n, ⟨hn.sizeLE.of_le (.of_forall fun _ => le_rfl), .of_forall pos⟩, hk.moderate, null⟩

end ShtukaTheory.Abelian.Vectors
