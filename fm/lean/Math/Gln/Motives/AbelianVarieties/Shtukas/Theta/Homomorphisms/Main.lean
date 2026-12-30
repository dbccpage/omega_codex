import Gln.Motives.AbelianVarieties.Shtukas.Theta.Homomorphisms.BettiInfinitePlaces
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Homomorphisms.DirectSumVirtualLattices
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Homomorphisms.ModerateRightInverse

noncomputable section
namespace ShtukaTheory.Theta
open Filter Topology MeasureTheory Fibre TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  {I : Index} {W : HeightedPlaceSystem} {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
  {X : Family ℓ ι} {X' : Family ℓ ι'} {x : I → X.Pt} {x' : I → X'.Pt} {Y : I → W.Boxes ℤ_[ℓ] M} {Δ c : I → ℝ} {a : ℝ}

omit [DecidableEq ι] in
theorem exists_right_size (I : Index) (a : ℝ) : ∃ b ≥ 0, ∀ A : κ → I → Matrix ι' ι ℤ, (∀ q j k, I.SizeLE (fun i => A q i j k) a) →
    (∀ᶠ i in I.𝒰, ∃ B : κ → Matrix ι ι' ℤ, ∑ q, A q i * B q = 1) →
    ∃ B : κ → I → Matrix ι ι' ℤ, (∀ q j k, I.SizeLE (fun i => B q i j k) b) ∧ ∀ᶠ i in I.𝒰, ∑ q, A q i * B q i = 1 := by
  have key : ∃ b : ℕ, ∀ᶠ i in I.𝒰, ∀ A : Matrix ι' (κ × ι) ℤ, (∀ j k, |(A j k : ℝ)| ≤ Real.exp ((a + 1) * I.U i)) →
      (∃ B : Matrix (κ × ι) ι' ℤ, A * B = 1) →
      ∃ B : Matrix (κ × ι) ι' ℤ, A * B = 1 ∧ ∀ j k, |(B j k : ℝ)| ≤ Real.exp (b * I.U i) := by
    by_contra h
    obtain ⟨A, e⟩ := I.saturated (α := fun _ => Matrix ι' (κ × ι) ℤ) (P := fun b i A =>
        (∀ j k, |(A j k : ℝ)| ≤ Real.exp ((a + 1) * I.U i)) ∧ (∃ B : Matrix (κ × ι) ι' ℤ, A * B = 1) ∧
        ¬∃ B : Matrix (κ × ι) ι' ℤ, A * B = 1 ∧ ∀ j k, |(B j k : ℝ)| ≤ Real.exp (b * I.U i)) fun b => by
      obtain ⟨A, e⟩ := I.skolem ((Ultrafilter.eventually_not.2 (not_exists.1 h b)).mono fun _ => not_forall.1)
      refine ⟨A, fun k le => e.mono fun i e => ?_⟩
      rw [Classical.not_imp, Classical.not_imp] at e
      exact ⟨e.1, e.2.1, fun ⟨B, u, v⟩ => e.2.2 ⟨B, u, fun _ _ => (v ..).trans (I.exp_mono (Nat.cast_le.2 le) i)⟩⟩
    have m : ModerateMatrix A := fun j k => ⟨_, (Index.SizeLE.exp (a + 1)).of_le ((e 0).mono fun _ e => e.1 j k)⟩
    obtain ⟨B, mB, inv⟩ := m.exists_right ((e 0).mono fun _ e => e.2.1)
    obtain ⟨c, -, hc⟩ := mB.exists_size
    obtain ⟨b, lt⟩ := exists_nat_gt c
    obtain ⟨i, e, u⟩ := ((e b).and (inv.and (eventually_all.2 fun j => eventually_all.2 fun k => hc j k b lt))).exists
    exact e.2.2 ⟨_, u⟩
  obtain ⟨b, key⟩ := key
  refine ⟨b, b.cast_nonneg, fun A hA e => ?_⟩
  obtain ⟨B, e⟩ := I.skolem <| (key.and <| e.and <| eventually_all.2 fun j => eventually_all.2 fun k : κ × ι =>
    hA k.1 j k.2 _ (lt_add_one a)).mono fun i h => h.1 (.of fun j k => A k.1 i j k.2) h.2.2 <| h.2.1.elim fun B e =>
      ⟨.of fun k j => B k.1 k.2 j, by rw [← e]; ext; simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]⟩
  exact ⟨fun q i => .of fun j k => B i (q, j) k, fun q j k => (Index.SizeLE.exp _).of_le (e.mono fun i e => e.2 _ _),
    e.mono fun i e => by rw [← e.1]; ext; simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]⟩

def ofMatrix (B : GL ι ℤ_[ℓ]) (B' : GL ι' ℤ_[ℓ]) (A : Matrix ι' ι ℤ) : Matrix ι' ι ℤ_[ℓ] :=
  B'.val * A.map (Int.cast : ℤ → ℤ_[ℓ]) * (B⁻¹).val

theorem ofMatrix_mul (B : GL ι ℤ_[ℓ]) (B' : GL ι' ℤ_[ℓ]) (A : Matrix ι' ι ℤ) :
    ofMatrix B B' A * B.val = B'.val * A.map (Int.cast : ℤ → ℤ_[ℓ]) := by
  rw [ofMatrix, Matrix.mul_assoc _ _ B.val, Units.inv_mul, Matrix.mul_one]

theorem eq_ofMatrix {B : GL ι ℤ_[ℓ]} {B' : GL ι' ℤ_[ℓ]} {A : Matrix ι' ι ℤ} {f : Matrix ι' ι ℤ_[ℓ]}
    (h : f * B.val = B'.val * A.map (Int.cast : ℤ → ℤ_[ℓ])) : f = ofMatrix B B' A := by
  rw [ofMatrix, ← h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem sum_ofMatrix (B : GL ι ℤ_[ℓ]) (B' : GL ι' ℤ_[ℓ]) {A : κ → Matrix ι' ι ℤ} {A' : κ → Matrix ι ι' ℤ}
    (h : ∑ q, A q * A' q = 1) : ∑ q, ofMatrix B B' (A q) * ofMatrix B' B (A' q) = 1 := by
  have (q : κ) : ofMatrix B B' (A q) * ofMatrix B' B (A' q) =
      B'.val * (Int.castRingHom ℤ_[ℓ]).mapMatrix (A q * A' q) * (B'⁻¹).val := by
    rw [ofMatrix.eq_1 B', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ofMatrix_mul, RingHom.mapMatrix_apply, Matrix.map_mul,
      Matrix.mul_assoc B'.val]
    rfl
  simp only [this]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, h, map_one, mul_one, Units.mul_inv]

variable [ElementFunctorNoiseTheory] [StateTheory] [HeightAverageLaws] [Theorem W] [X.HasCurves] [X'.HasCurves] {f : κ → I → Matrix ι' ι ℤ_[ℓ]}
  (hx : X.Small x) (hx' : X'.Small x') (h : W.LowLattice Y fun _ => 1)
include hx hx' h

theorem nearly_ofMatrix : ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ (A : I → Matrix ι' ι ℤ) (a),
    (∀ j k, I.SizeLE (fun i => A i j k) a) → IsIntegralLatticeMap (W.fibre I ω fun _ => 1) (X.tateBoxes W x Y) (X'.tateBoxes W x' Y)
      (fun i => onTate M (ofMatrix (X.betti (x i) (W.pri (ω i))) (X'.betti (x' i) (W.pri (ω i))) (A i))) a := by
  filter_upwards [nearly_along hx h .one, nearly_along hx' h .one, nearly_lattice h .one _] with ω s s' l A a hA
  exact s.matrix s' l hA (.of_forall fun _ => ofMatrix_mul ..)

variable (hf : ∀ q, ∀ᶠ i in I.𝒰, X.IsHom X' (x i) (x' i) (f q i) (c i)) (hc : I.SizeLE c a) (hΔ : I.HasSize Δ 0) (p : I → ℕ)
include hf hc hΔ

theorem bdd_of_onto (onto : ∀ᶠ i in I.𝒰, ∀ (v : AlgebraicPrime) (A : κ → _), v.p = 0 → (∀ q, X.HasMatrix X' (x i) (x' i) v (f q i) (A q)) →
      ∃ B : κ → Matrix ι ι' ℤ, ∑ q, A q * B q = 1) :
    ∃ d : ℝ, ∀ᶠ ω in I.nearly fun i => W.above (p i),
      ∀ (M' : Type) [AddCommGroup M'] [Module ℤ_[ℓ] M'] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M']
        (Y' : I → W.Boxes ℤ_[ℓ] M') (u : I → _ →ₗ[ℤ_[ℓ]] M') (b : ℝ), (W.fibre I ω Δ).IsLattice Y' →
        (∀ q, (W.fibre I ω Δ).Bdd (X.tateBoxes W x Y) Y' (fun i => u i ∘ₗ onTate M (f q i)) b) →
        (W.fibre I ω Δ).Bdd (X'.tateBoxes W x' Y) Y' u (b + d) := by
  classical
  have t := low_tateBoxes hx h
  have t' := low_tateBoxes hx' h
  obtain ⟨d, d0, inv⟩ := exists_right_size (κ := κ) (ι := ι) (ι' := ι') I a
  obtain ⟨P, _, _, _, _, Z, u, v, z, hu, hv, δ⟩ := exists_copies t κ
  have b := (IsIntegralLatticeMap.sum fun q => (IsIntegralLatticeMap.of (hv q) z.toIsLattice t.toIsLattice).trans
    (.of (bdd_of_isHom hx hx' h (hf q) hc) t.toIsLattice t'.toIsLattice)).bdd z.toIsLattice t'.toIsLattice
  have key := exact_transfer (π := fun _ => (0 : _ →ₗ[ℤ_[ℓ]] M)) z t' b (by simp) d0 ?_ hΔ p
  · refine ⟨d + 1, ?_⟩
    filter_upwards [key, nearly_lattice z hΔ p, nearly_lattice t hΔ p, nearly_lattice t' hΔ p] with ω key lz l l'
    intro M' _ _ _ _ Y' w e ly hw
    refine IsIntegralLatticeMap.bdd (fun τ y hy => ?_) l' ly
    obtain ⟨y, m, rfl⟩ := key τ y hy (act_zero _)
    rw [add_comm e, ← add_assoc, act_sum, map_sum]
    exact sum_mem fun q _ => by
      simpa only [← Fibre.act_act] using (IsIntegralLatticeMap.of (hw q) l ly).pre (.generic (hv q) lz l) _ _ m
  filter_upwards [eventually_all.2 fun q => nearly_matrix (W := W) hx hx' (hf q) hc, nearly_infinite, nearly_ofMatrix hx' hx h,
    nearly_lattice z .one _, nearly_lattice t .one _] with ω m z0 arr lz l
  choose A hA e using m
  have e := eventually_all.2 e
  obtain ⟨B, hB, one⟩ := inv A hA (by filter_upwards [onto, z0, e] with i o z e using o _ _ z e)
  refine ⟨_, 0, IsIntegralLatticeMap.sum fun q => (arr (B q) d (hB q)).post (.generic (hu q) l lz), ?_⟩
  filter_upwards [e, one] with i e one
  rw [LinearMap.comp_zero, add_zero, ← onTate_one, ← sum_ofMatrix (X.betti (x i) (W.pri (ω i))) (X'.betti (x' i) (W.pri (ω i))) one,
    ← onTate_sum]
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, ← onTate_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum, ← eq_ofMatrix (e q)]
  simp only [δ, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem bdd_of_into (into : ∀ᶠ i in I.𝒰, ∀ (v : AlgebraicPrime) (A : κ → _), v.p = 0 → (∀ q, X.HasMatrix X' (x i) (x' i) v (f q i) (A q)) →
      ∃ B : κ → Matrix ι ι' ℤ, ∑ q, B q * A q = 1) :
    ∃ d : ℝ, ∀ᶠ ω in I.nearly fun i => W.above (p i),
      ∀ (M' : Type) [AddCommGroup M'] [Module ℤ_[ℓ] M'] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M']
        (Y' : I → W.Boxes ℤ_[ℓ] M') (u : I → M' →ₗ[ℤ_[ℓ]] _) (b : ℝ), (W.fibre I ω Δ).IsLattice Y' →
        (∀ q, (W.fibre I ω Δ).Bdd Y' (X'.tateBoxes W x' Y) (fun i => onTate M (f q i) ∘ₗ u i) b) →
        (W.fibre I ω Δ).Bdd Y' (X.tateBoxes W x Y) u (b + d) := by
  classical
  have t := low_tateBoxes hx h
  have t' := low_tateBoxes hx' h
  obtain ⟨d, d0, inv⟩ := exists_right_size (κ := κ) (ι := ι') (ι' := ι) I a
  obtain ⟨P, _, _, _, _, Z, u, v, z, hu, hv, δ⟩ := exists_copies t' κ
  have b := (IsIntegralLatticeMap.sum fun q => (IsIntegralLatticeMap.of (bdd_of_isHom hx hx' h (hf q) hc) t.toIsLattice t'.toIsLattice).trans
    (.of (hu q) t'.toIsLattice z.toIsLattice)).bdd t.toIsLattice z.toIsLattice
  set F := fun i => ∑ q, u q ∘ₗ onTate M (f q i)
  have left : ∀ᶠ ω in I.nearly fun _ => W.above 0, ∃ g, IsIntegralLatticeMap (W.fibre I ω fun _ => 1) Z (X.tateBoxes W x Y) g d ∧
      ∀ᶠ i in I.𝒰, ∀ y, g i (F i y) = y := by
    filter_upwards [eventually_all.2 fun q => nearly_matrix (W := W) hx hx' (hf q) hc, nearly_infinite, nearly_ofMatrix hx' hx h,
      nearly_lattice z .one _, nearly_lattice t' .one _] with ω m z0 arr lz l
    choose A hA e using m
    have e := eventually_all.2 e
    obtain ⟨B, hB, one⟩ := inv (fun q i => (A q i).transpose) (fun q j k => hA q k j) <| by
      filter_upwards [into, z0, e] with i o z e
      obtain ⟨B, e⟩ := o _ _ z e
      exact ⟨fun q => (B q).transpose, by simpa [Matrix.transpose_sum] using congrArg Matrix.transpose e⟩
    refine ⟨_, IsIntegralLatticeMap.sum fun q => (arr (fun i => (B q i).transpose) d fun j k => hB q k j).pre (.generic (hv q) lz l), ?_⟩
    filter_upwards [e, one] with i e one y
    have one : ∑ q, (B q i).transpose * A q i = 1 := by simpa [Matrix.transpose_sum] using congrArg Matrix.transpose one
    refine .trans ?_ (LinearMap.congr_fun onTate_one y)
    rw [← sum_ofMatrix (X'.betti (x' i) (W.pri (ω i))) (X.betti (x i) (W.pri (ω i))) one, ← onTate_sum]
    simp only [F, LinearMap.comp_apply, LinearMap.sum_apply, ← onTate_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum, ← eq_ofMatrix (e q)]
    simp only [δ, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨-, r, -, hr⟩ := left.exists.imp fun _ => Exists.imp fun _ e => And.intro trivial e.2
  have key := exact_transfer (π := fun i => .id - F i ∘ₗ r i) t z b (hr.mono fun i e => LinearMap.ext fun y => by simp [e]) d0
    (left.mono fun ω ⟨g, hg, e⟩ => ⟨g, fun i => .id - F i ∘ₗ g i, hg, e.mono fun i e => LinearMap.ext fun y => by simp [e]⟩) hΔ p
  refine ⟨d + 1, ?_⟩
  filter_upwards [key, nearly_lattice z hΔ p, nearly_lattice t hΔ p, nearly_lattice t' hΔ p] with ω key lz l l'
  intro M' _ _ _ _ Y' w e ly hw
  have retr (y) : (W.fibre I ω Δ).act r ((W.fibre I ω Δ).act F y) = y := by
    rw [Fibre.act_act, act_congr (f' := fun _ => .id) (hr.mono fun i e => LinearMap.ext e), act_id]
  refine IsIntegralLatticeMap.bdd (fun τ y hy => ?_) ly l
  obtain ⟨y', m, q⟩ := key (τ + e) ((W.fibre I ω Δ).act F ((W.fibre I ω Δ).act w y)) (by
    rw [act_sum]
    exact sum_mem fun q _ => by simpa only [← Fibre.act_act] using (IsIntegralLatticeMap.of (hw q) ly l').post (.generic (hu q) l' lz) _ _ hy)
    (by rw [act_sub, act_id, ← Fibre.act_act, retr, sub_self])
  rwa [← add_assoc, ← retr ((W.fibre I ω Δ).act w y), ← q, retr]

omit hx hx' h hf hc hΔ

instance corollary : Corollary W where
  hom hx hx' h hf hc := ⟨bdd_of_isHom hx hx' h hf hc,
    fun {p} _ _ hΔ o => (bdd_of_onto (κ := Unit) hx hx' h (fun _ => hf) hc hΔ p <| o.mono fun _ o v A z m =>
      (o v _ z (m ())).elim fun B e => ⟨fun _ => B, by simpa using e⟩).imp
        fun _ e => e.mono fun _ e M' _ _ _ _ Y' u b l k => e M' Y' u b l fun _ => k,
    fun {p} _ _ hΔ o => (bdd_of_into (κ := Unit) hx hx' h (fun _ => hf) hc hΔ p <| o.mono fun _ o v A z m =>
      (o v _ z (m ())).elim fun B e => ⟨fun _ => B, by simpa using e⟩).imp
        fun _ e => e.mono fun _ e M' _ _ _ _ Y' u b l k => e M' Y' u b l fun _ => k⟩
  count := count_le

end ShtukaTheory.Theta
