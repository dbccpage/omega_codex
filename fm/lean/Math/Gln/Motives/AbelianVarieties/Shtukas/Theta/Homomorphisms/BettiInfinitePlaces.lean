import Gln.Motives.AbelianVarieties.Shtukas.Theta.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Homomorphisms.VirtualLatticeIntegralMaps

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Theta
open Filter Topology MeasureTheory Fibre TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {I : Index} {W : HeightedPlaceSystem} {M M' : Type}
  [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup M'] [Module ℤ_[ℓ] M']

variable (M) in
abbrev ins (B : GL ι ℤ_[ℓ]) (k : ι) : M →ₗ[ℤ_[ℓ]] (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M := TensorProduct.mk ℤ_[ℓ] (ι → ℤ_[ℓ]) M (B.val.col k)

variable (M) in
abbrev tensorCoordinate (B : GL ι ℤ_[ℓ]) (k : ι) : (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M →ₗ[ℤ_[ℓ]] M := contract M ((B⁻¹).val k)

theorem sum_ins_crd_eq_self (B : GL ι ℤ_[ℓ]) (z) : ∑ k, ins M B k (tensorCoordinate M B k z) = z := by
  induction z with
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
  | tmul t x =>
    simp only [contract_tmul, mk_apply, ← smul_tmul, ← sum_tmul]
    congr 1
    conv_rhs => rw [← Matrix.one_mulVec t, ← B.mul_inv, ← Matrix.mulVec_mulVec]
    ext j
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem crd_comp_onTate_comp_ins (B : GL ι ℤ_[ℓ]) (B' : GL ι' ℤ_[ℓ]) (f : Matrix ι' ι ℤ_[ℓ]) (j k) :
    tensorCoordinate M B' j ∘ₗ onTate M f ∘ₗ ins M B k = ((B'⁻¹).val * (f * B.val)) j k • .id := rfl

theorem onTate_comp (g : Matrix ι'' ι' ℤ_[ℓ]) (f : Matrix ι' ι ℤ_[ℓ]) : onTate M g ∘ₗ onTate M f = onTate M (g * f) := by
  rw [← LinearMap.rTensor_comp, ← Matrix.toLin'_mul]

theorem onTate_one : onTate M (1 : Matrix ι ι ℤ_[ℓ]) = .id := by simp [onTate]

theorem onTate_sum {κ : Type} [Fintype κ] (f : κ → Matrix ι' ι ℤ_[ℓ]) : ∑ k, onTate M (f k) = onTate M (∑ k, f k) := by
  simp only [onTate, ← LinearMap.coe_rTensorHom, map_sum]

theorem nearly_infinite : ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ᶠ i in I.𝒰, (W.pri (ω i)).p = 0 :=
  Index.nearly_of_ae (p := fun _ ω => (W.pri ω).p = 0) (.of_forall fun _ => by simpa using W.ae_above 0)

theorem Mild.nearly {Pt : Type} {h : Pt → ℝ} {f : Pt → AlgebraicPrime → ℝ} (m : Mild h f) (pos : ∀ x v, 0 ≤ f x v) {x : I → Pt}
    (hx : I.Negligible fun i => h (x i)) : ∀ᶠ ω in I.nearly fun _ => W.above 0, I.Negligible fun i => f (x i) (W.pri (ω i)) := by
  obtain ⟨k, m⟩ := m
  have : ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ᶠ i in I.𝒰, f (x i) (W.pri (ω i)) ≤ (I.U i * h (x i)) ^ k := by
    refine (Index.nearly_eventually_iff_le (p := fun i ω => f (x i) (W.pri ω) ≤ (I.U i * h (x i)) ^ k)).2 fun ε e => ?_
    filter_upwards [I.eventually_ge 2, I.eventually_ge ε⁻¹] with i a b
    refine le_trans ?_ ((m (x i) _ a).trans (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ e b)))
    rw [W.above_apply]
    refine (measure_mono fun ω c => ?_).trans (W.measurePreserving_underlyingPrime.measure_preimage_le _)
    exact ⟨(W.underlyingPrime_p_eq_char ω).trans c.2, not_le.1 c.1⟩
  exact this.mono fun ω e => ((Index.Negligible.mul I.hasSize_U.sizeLE hx).pow k).of_le
    (e.mono fun i e => (abs_of_nonneg (pos _ _)).trans_le e)

variable {X : Family ℓ ι} {X' : Family ℓ ι'} {x : I → X.Pt} {x' : I → X'.Pt} {a : ℝ}

theorem nearly_matrix (hx : X.Small x) (hx' : X'.Small x') {f : I → Matrix ι' ι ℤ_[ℓ]} {c : I → ℝ}
    (h : ∀ᶠ i in I.𝒰, X.IsHom X' (x i) (x' i) (f i) (c i)) (hc : I.SizeLE c a) :
    ∀ᶠ ω in I.nearly fun _ => W.above 0, ∃ A : I → Matrix ι' ι ℤ, (∀ j k, I.SizeLE (fun i => A i j k) a) ∧
      ∀ᶠ i in I.𝒰, X.HasMatrix X' (x i) (x' i) (W.pri (ω i)) (f i) (A i) := by
  filter_upwards [nearly_infinite, X.mild_skew.nearly (fun x v => zero_le_one.trans (X.one_le_skew x v)) hx,
    X'.mild_skew.nearly (fun x v => zero_le_one.trans (X'.one_le_skew x v)) hx'] with ω z s s'
  obtain ⟨A, e⟩ := I.skolem ((h.and z).mono fun i e => e.1 _ e.2)
  exact ⟨A, fun j k => ((hc.mul_negligible s).mul_negligible s').of_le (e.mono fun i e => e.2 j k), e.mono fun _ e => e.1⟩

variable [ElementFunctorNoiseTheory] {φ : W.Fibre I} {Y : I → W.Boxes ℤ_[ℓ] M} {Y' : I → W.Boxes ℤ_[ℓ] M'}

section
variable {Z : I → W.Boxes ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M)} {B : I → GL ι ℤ_[ℓ]}

variable (φ Y Z B) in
def Along : Prop := ∀ k, IsIntegralLatticeMap φ Y Z (fun i => ins M (B i) k) 0 ∧ IsIntegralLatticeMap φ Z Y (fun i => tensorCoordinate M (B i) k) 0

theorem Along.out (s : Along φ Y Z B) {f : I → _ →ₗ[ℤ_[ℓ]] M'} (h : ∀ k, IsIntegralLatticeMap φ Y Y' (fun i => f i ∘ₗ ins M (B i) k) a) :
    IsIntegralLatticeMap φ Z Y' f a :=
  (IsIntegralLatticeMap.sum fun k => (h k).pre (s k).2).of_eq fun i => LinearMap.ext fun z => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum, sum_ins_crd_eq_self]

theorem Along.into (s : Along φ Y Z B) {f : I → M' →ₗ[ℤ_[ℓ]] _} (h : ∀ k, IsIntegralLatticeMap φ Y' Y (fun i => tensorCoordinate M (B i) k ∘ₗ f i) a) :
    IsIntegralLatticeMap φ Y' Z f a :=
  (IsIntegralLatticeMap.sum fun k => (h k).post (s k).1).of_eq fun i => LinearMap.ext fun z => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, sum_ins_crd_eq_self]

theorem Along.matrix [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] {Z'} {B' : I → GL ι' ℤ_[ℓ]} (s : Along φ Y Z B)
    (s' : Along φ Y Z' B') (l : φ.IsLattice Y) {f : I → Matrix ι' ι ℤ_[ℓ]} {A : I → Matrix ι' ι ℤ}
    (hA : ∀ j k, I.SizeLE (fun i => A i j k) a)
    (e : ∀ᶠ i in I.𝒰, f i * (B i).val = (B' i).val * (A i).map (Int.cast : ℤ → ℤ_[ℓ])) :
    IsIntegralLatticeMap φ Z Z' (fun i => onTate M (f i)) a :=
  s.out fun k => s'.into fun j => (IsIntegralLatticeMap.int l (hA j k)).congr <| e.mono fun i e => by
    rw [crd_comp_onTate_comp_ins, e, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact (Int.cast_smul_eq_zsmul ..).symm

end

variable [StateTheory] [HeightAverageLaws] [Theorem W] [X.HasCurves] [X'.HasCurves]
  [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M'] {Δ : I → ℝ}

theorem low_tateBoxes (hx : X.Small x) (h : W.LowLattice Y fun _ => 1) : W.LowLattice (X.tateBoxes W x Y) fun _ => 1 :=
  (Theorem.props hx h).low

theorem nearly_along (hx : X.Small x) (h : W.LowLattice Y fun _ => 1) (hΔ : I.HasSize Δ 0) :
    ∀ᶠ ω in I.nearly fun _ => W.above 0, Along (W.fibre I ω Δ) Y (X.tateBoxes W x Y) fun i => X.betti (x i) (W.pri (ω i)) := by
  filter_upwards [(Theorem.props hx h).betti hΔ.sizeLE, nearly_lattice h hΔ _, nearly_lattice (low_tateBoxes hx h) hΔ _]
    with ω b l l' k using ⟨.of (b k).1 l l', .of (b k).2 l' l⟩

theorem entries_of_bdd (hx : X.Small x) (hx' : X'.Small x') (h : W.LowLattice Y fun _ => 1) (h' : W.LowLattice Y' fun _ => 1)
    (hΔ : I.HasSize Δ 0) {f} (b : (W.generic I).Bdd (X.tateBoxes W x Y) (X'.tateBoxes W x' Y') f a) :
    ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ j k, (W.fibre I ω Δ).Bdd Y Y'
      (fun i => tensorCoordinate M' (X'.betti (x' i) (W.pri (ω i))) j ∘ₗ f i ∘ₗ ins M (X.betti (x i) (W.pri (ω i))) k) a := by
  filter_upwards [nearly_along hx h hΔ, nearly_along hx' h' hΔ, nearly_lattice h hΔ _, nearly_lattice h' hΔ _,
    nearly_lattice (low_tateBoxes hx h) hΔ _, nearly_lattice (low_tateBoxes hx' h') hΔ _] with ω s s' l l' t t' j k
  exact (((IsIntegralLatticeMap.generic b t t').pre (s k).1).post (s' j).2).bdd l l'

theorem bdd_of_entries (hx : X.Small x) (hx' : X'.Small x') (h : W.LowLattice Y fun _ => 1) (h' : W.LowLattice Y' fun _ => 1)
    (hΔ : I.HasSize Δ 0) {f : I → _ →ₗ[ℤ_[ℓ]] _} (e : ∃ᶠ ω in I.nearly fun _ => W.above 0, ∀ j k, (W.fibre I ω Δ).Bdd Y Y'
      (fun i => tensorCoordinate M' (X'.betti (x' i) (W.pri (ω i))) j ∘ₗ f i ∘ₗ ins M (X.betti (x i) (W.pri (ω i))) k) a) :
    (W.generic I).Bdd (X.tateBoxes W x Y) (X'.tateBoxes W x' Y') f a := by
  refine bdd_of_infinite (low_tateBoxes hx h) (low_tateBoxes hx' h') hΔ (e.mp ?_)
  filter_upwards [nearly_along hx h hΔ, nearly_along hx' h' hΔ, nearly_lattice h hΔ _, nearly_lattice h' hΔ _] with ω s s' l l' e
  exact s.out fun k => s'.into fun j => .of (e j k) l l'

theorem bdd_of_matrix (hx : X.Small x) (hx' : X'.Small x') (h : W.LowLattice Y fun _ => 1) {f : I → Matrix ι' ι ℤ_[ℓ]}
    (e : ∃ᶠ ω in I.nearly fun _ => W.above 0, ∃ A : I → Matrix ι' ι ℤ, (∀ j k, I.SizeLE (fun i => A i j k) a) ∧
      ∀ᶠ i in I.𝒰, X.HasMatrix X' (x i) (x' i) (W.pri (ω i)) (f i) (A i)) :
    (W.generic I).Bdd (X.tateBoxes W x Y) (X'.tateBoxes W x' Y) (fun i => onTate M (f i)) a := by
  refine bdd_of_infinite (low_tateBoxes hx h) (low_tateBoxes hx' h) .one (e.mp ?_)
  filter_upwards [nearly_along hx h .one, nearly_along hx' h .one, nearly_lattice h .one _] with ω s s' l ⟨A, hA, e⟩
  exact s.matrix s' l hA e

theorem bdd_of_isHom (hx : X.Small x) (hx' : X'.Small x') (h : W.LowLattice Y fun _ => 1) {f : I → Matrix ι' ι ℤ_[ℓ]} {c : I → ℝ}
    (hf : ∀ᶠ i in I.𝒰, X.IsHom X' (x i) (x' i) (f i) (c i)) (hc : I.SizeLE c a) :
    (W.generic I).Bdd (X.tateBoxes W x Y) (X'.tateBoxes W x' Y) (fun i => onTate M (f i)) a :=
  bdd_of_matrix hx hx' h (nearly_matrix hx hx' hf hc).frequently

theorem bdd_swap (hx : X.Small x) (hx' : X'.Small x') (h : W.LowLattice Y fun _ => 1) :
    (W.generic I).Bdd (X.tateBoxes W x (X'.tateBoxes W x' Y)) (X'.tateBoxes W x' (X.tateBoxes W x Y))
      (fun _ => (leftComm ℤ_[ℓ] (ι → ℤ_[ℓ]) (ι' → ℤ_[ℓ]) M).toLinearMap) 0 := by
  refine bdd_of_infinite (low_tateBoxes hx (low_tateBoxes hx' h)) (low_tateBoxes hx' (low_tateBoxes hx h)) .one (Eventually.frequently ?_)
  filter_upwards [nearly_along hx h .one, nearly_along hx' h .one, nearly_along hx (low_tateBoxes hx' h) .one,
    nearly_along hx' (low_tateBoxes hx h) .one] with ω s s' t t'
  exact t.out fun k => s'.out fun j => ((s k).1.post (t' j).1).of_eq fun i => rfl

theorem low_β {R : Type} [CommRing R] [Adic R] {s : I → ℝ} : W.LowLattice (fun _ => W.β R) s :=
  ⟨isLattice_β R, fun _ _ _ _ => .of_neutral (.of_forall fun _ => W.height_chart _ (Chart.isChart_digits R _ _))⟩

theorem matrix_of_bdd (hx : X.Small x) (hx' : X'.Small x') {f : I → Matrix ι' ι ℤ_[ℓ]}
    (b : (W.generic I).Bdd (X.tateBoxes W x fun _ => W.β ℤ_[ℓ]) (X'.tateBoxes W x' fun _ => W.β ℤ_[ℓ]) (fun i => onTate _ (f i)) a) :
    ∀ᶠ ω in I.nearly fun _ => W.above 0, ∃ (d : I → ℤ) (A : I → Matrix ι' ι ℤ), (∀ i, 0 < d i) ∧ I.Negligible (fun i => d i) ∧
      ∀ j k, I.SizeLE (fun i => A i j k) a ∧ I.Null ℤ_[ℓ] fun i =>
        (d i : ℤ_[ℓ]) * ((X'.betti (x' i) (W.pri (ω i)))⁻¹.val * (f i * (X.betti (x i) (W.pri (ω i))).val)) j k - A i j k := by
  filter_upwards [entries_of_bdd hx hx' low_β low_β .one b] with ω e
  choose d u pos hd hu z using fun q : ι' × ι => ElementFunctorNoiseTheory.fraction (φ := W.fibre I ω fun _ => 1) (a := a)
    (x := fun i => ((X'.betti (x' i) (W.pri (ω i)))⁻¹.val * (f i * (X.betti (x i) (W.pri (ω i))).val)) q.1 q.2) (by
      unfold Vec; convert e q.1 q.2 using 2 with i; rw [crd_comp_onTate_comp_ins]; ext; simp)
  have ng (s : Finset (ι' × ι)) : I.Negligible fun i => ∏ q ∈ s, (d q i : ℝ) := by
    simpa using Index.SizeLE.prod (s := s) fun q _ => (hd q).int_sizeLE
  refine ⟨fun i => ∏ q, d q i, fun i => .of fun j k => (∏ q ∈ Finset.univ.erase (j, k), d q i) * u (j, k) i,
    fun i => Finset.prod_pos fun q _ => pos q i, by simpa using ng _, fun j k => ⟨?_, ?_⟩⟩
  · simpa using (hu (j, k)).negligible_mul (ng (Finset.univ.erase (j, k)))
  · refine ((z (j, k)).zsmul fun i => ∏ q ∈ Finset.univ.erase (j, k), d q i).of_eq fun i => ?_
    dsimp only
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (j, k)), Matrix.of_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_mul]
    ring

theorem count_le {n t : I → ℕ} {τ : ℝ} {J : ℕ}
    {f : Fin J → ∀ i, Res ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] ℤ_[ℓ]) (n i) →+ Res ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) (n i)}
    (hx : X.Small x) (h : W.LowLattice Y fun _ => 1) (hn : I.Modulus n) (le : t ≤ n) (pos : 0 < τ)
    (ht : I.HasSize (fun i => (ℓ : ℝ) ^ t i) τ)
    (m : ∀ j, (W.generic I).Mor (fun i => X.tate W (x i) (W.β ℤ_[ℓ]) (n i) (t i)) (fun i => X.tateBoxes W x Y i (n i) (t i)) (f j))
    (free : ∀ᶠ i in I.𝒰, ∀ b : Fin J → ℤ, (∀ j, |b j| < ℓ ^ t i) → ∑ j, b j • f j i = 0 → b = 0) :
    J ≤ Fintype.card ι ^ 2 * Module.finrank ℤ_[ℓ] M := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := X.two_le; omega)
  have β := low_β (W := W) (R := ℤ_[ℓ]) (s := fun _ : I => 1)
  obtain ⟨ω, s, l₀, l⟩ := (((Theorem.props hx β).betti Index.HasSize.one.sizeLE).and <|
    (nearly_lattice (low_tateBoxes hx β) .one _).and (nearly_lattice (low_tateBoxes hx h) .one _)).exists
  have box := l.box n t hn le
  have key := count_pi box.toState hn le (fun j k => ((W.generic_finer _).mor (m j)).comp
    ((s k).1 n t t hn le le (by simpa [(Fact.out : ℓ.Prime).ne_zero] using Index.SizeLE.const (I := I) 1))
    ((isLattice_β ℤ_[ℓ]).box n t hn le).toState (l₀.box n t hn le).toState box.toState) <| free.mono fun i free b hb z => by
      refine free b hb (Res.hom_ext fun y => ?_)
      rw [← sum_ins_crd_eq_self (X.betti (x i) (W.pri (ω i))) y]
      refine (congrArg _ (map_sum (mults ℤ_[ℓ] _ (n i)).mkQ _ _)).trans ((map_sum ..).trans (Finset.sum_eq_zero fun k _ => ?_))
      rw [← mul_one (tensorCoordinate ℤ_[ℓ] _ k y), ← smul_eq_mul, map_smul, map_smul, Res.hom_smul]
      exact smul_eq_zero_of_right _ ((AddMonoidHom.finsetSum_apply ..).trans (z k))
  have T : Tendsto (fun i => t i * Real.log ℓ / I.U i) I.𝒰 (𝓝 τ) := by simpa using ht.tendsto
  rw [box.rk_id, Adic.L_padicInt, Index.lim_eq T,
    Index.lim_eq ((T.const_mul (Fintype.card ι * Module.finrank ℤ_[ℓ] M : ℝ)).congr fun i => ?_)] at key
  · rw [← mul_assoc, mul_le_mul_iff_left₀ pos, Fintype.card_fin, ← mul_assoc, ← sq] at key
    exact_mod_cast key
  · rw [Res.index_ker_down (R := ℤ_[ℓ]) (M := (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) (h := le i)]; simp; ring

end ShtukaTheory.Theta
