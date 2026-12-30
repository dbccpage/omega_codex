import Gln.Motives.AbelianVarieties.Shtukas.Theta.Lattices.CoefficientBox
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Lattices.CongruentPoints
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.CountableMorphismBound
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta.Lattices
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Fibre TensorProduct

variable {W : HeightedPlaceSystem} {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {M M' : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup M'] [Module ℤ_[ℓ] M']

section Algebra
variable {n t : ℕ} (z : Res ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) n)

theorem res_symm (k : ι) : (resEquiv ℤ_[ℓ] ι M n).symm z k = Res.map n (contract M (Pi.single k (1 : ℤ_[ℓ]))) z := rfl

theorem res_map (f : M →ₗ[ℤ_[ℓ]] M') :
    (Res.map n f).compLeft ι ((resEquiv ℤ_[ℓ] ι M n).symm z) = (resEquiv ℤ_[ℓ] ι M' n).symm (Res.map n (f.lTensor _) z) := by
  funext k
  simp only [AddMonoidHom.compLeft_apply, Function.comp_apply, res_symm, Res.map_map]
  congr 2; exact TensorProduct.ext' fun _ _ => by simp

theorem res_down : (Res.down ℤ_[ℓ] M n t).compLeft ι ((resEquiv ℤ_[ℓ] ι M n).symm z) =
    (resEquiv ℤ_[ℓ] ι M t).symm (Res.down ℤ_[ℓ] _ n t z) := funext fun _ => Res.down_map ..

theorem res_contract (r : ι → ℤ_[ℓ]) : ∑ k, r k • (resEquiv ℤ_[ℓ] ι M n).symm z k = Res.map n (contract M r) z := by
  rw [show contract M r = ∑ k, r k • contract M (Pi.single k (1 : ℤ_[ℓ])) from
    TensorProduct.ext' fun t x => by simp [smul_smul, ← Finset.sum_smul]; rfl]
  simp [Res.map_sum, Res.map_smul, res_symm]

theorem res_act (A : Matrix ι ι ℤ_[ℓ]) :
    act _ A ((resEquiv ℤ_[ℓ] ι M n).symm z) = (resEquiv ℤ_[ℓ] ι M n).symm (Res.map n (onTate M A) z) := by
  funext k
  rw [act_apply, res_contract, res_symm, Res.map_map]
  congr 2; exact TensorProduct.ext' fun _ _ => by simp [Matrix.mulVec]

theorem res_mk (r : ι → ℤ_[ℓ]) (y : Res ℤ_[ℓ] M n) (k : ι) :
    (resEquiv ℤ_[ℓ] ι M n).symm (Res.map n (mk ℤ_[ℓ] _ M r) y) k = r k • y := by
  rw [res_symm, Res.map_map, show contract M _ ∘ₗ mk ℤ_[ℓ] _ M r = r k • .id by ext; simp, Res.map_smul, Res.map_id]; rfl

end Algebra

def lift (Φ : I → TensorFlagOperation W ℓ ι) (Y : I → W.Boxes ℤ_[ℓ] M) (i : I) : W.Boxes ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) := fun n t =>
  W.move (resEquiv ℤ_[ℓ] ι M n).toEquiv (Φ i _ (Y i n t))

variable [StateTheory] {X : Family ℓ ι} {𝒞 : X.Curves} {x x' : I → X.Pt} {Φ Φ' : I → TensorFlagOperation W ℓ ι} {ω : I → W.Place} {Δ : I → ℝ}
  {Y : I → W.Boxes ℤ_[ℓ] M} {Y' : I → W.Boxes ℤ_[ℓ] M'} {n t : I → ℕ} {φ : W.Fibre I}

theorem IsFunctor.bdd (F : IsFunctor Φ) (h : (W.generic I).IsLattice Y) (h' : (W.generic I).IsLattice Y') {f a}
    (b : (W.generic I).Bdd Y Y' f a) : (W.generic I).Bdd (lift Φ Y) (lift Φ Y') (fun i => (f i).lTensor _) a :=
  fun n t t' hn le le' s =>
    ((F.arr ⟨(h.box n t hn le).toState, (h'.box n t' hn le').toState, b n t t' hn le le' s⟩).move _ _ fun _ z => res_map z _).mor

variable [HeightAverageLaws] [Module.Finite ℤ_[ℓ] M]

theorem IsFunctor.isLattice (F : IsFunctor Φ) (h : (W.generic I).IsLattice Y)
    (b : ∀ n t, I.Modulus n → t ≤ n →
      φ.Box (fun i => Φ i _ (Y i (n i) (t i))) fun i => .pi .univ fun _ => (Res.down ℤ_[ℓ] M (n i) (t i)).ker) :
    φ.IsLattice (lift Φ Y) where
  box n t hn le := by
    have e (i) : (Res.down ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) (n i) (t i)).ker = (AddSubgroup.pi .univ fun _ =>
        (Res.down ℤ_[ℓ] M (n i) (t i)).ker).comap (resEquiv ℤ_[ℓ] ι M (n i)).symm.toAddMonoidHom := by
      ext z
      rw [AddMonoidHom.mem_ker, ← (resEquiv ℤ_[ℓ] ι M (t i)).symm.map_eq_zero_iff, ← res_down]
      simp [funext_iff, AddSubgroup.mem_pi]
    simp only [e]
    exact (b n t hn le).move _
  smul m a s := by
    have e (i) : (m i • .id : M →ₗ[ℤ_[ℓ]] M).lTensor (ι → ℤ_[ℓ]) = m i • .id := TensorProduct.ext' fun _ _ => by simp
    simpa only [e] using (W.generic_finer φ).bdd (F.bdd h h (h.smul m a s))
  down n n' t hn le le' := (((F.arr ⟨(h.box n t hn (le'.trans le)).toState, (h.box n' t (hn.mono le) le').toState,
    h.down n n' t hn le le'⟩).fibre φ).move _ _ fun _ z => res_down z).mor

variable [Module.Free ℤ_[ℓ] M]

omit [StateTheory] [HeightAverageLaws] in
theorem isCoeff (h : W.LowLattice Y fun _ => 1) (hn : I.Modulus n) (le : t ≤ n) :
    IsCoeff ℓ n (fun i => Y i (n i) (t i)) fun i => (Res.down ℤ_[ℓ] M (n i) (t i)).ker where
  modulus := hn
  coords := ⟨_, fun i => by
    let e : Res ℤ_[ℓ] M (n i) ≃+ (_ → ZMod (ℓ ^ n i)) := Res.coords (Module.finBasis ℤ_[ℓ] M) (n i)
    refine ⟨e, fun _ => t i, fun _ => le i, fun x => (Res.down_eq_zero (le i)).trans ⟨?_, fun k => ?_⟩⟩
    · rintro ⟨y, rfl⟩ k; simp
    · choose c k using k
      exact ⟨e.symm c, e.injective (funext fun j => by simp [k])⟩⟩
  box := h.box n t hn le
  low := h.low n t hn le
  smul m s := by
    simpa only [Res.map_zsmul, Res.map_id] using h.smul m 0 s n t t hn le le
      ((Index.SizeLE.const 1).cast (fun i => (div_self (pow_ne_zero _ (Adic.pos_real _).ne')).symm) neg_zero.ge)

variable [Core W]

theorem IsOp.generic (o : IsOp 𝒞 x Φ) (h : W.LowLattice Y fun _ => 1) : (W.generic I).IsLattice (lift Φ Y) :=
  o.functor.isLattice h.toIsLattice fun _ _ hn le => (isCoeff h hn le).generic o

theorem IsOp.good (o : IsOp 𝒞 x Φ) (h : W.LowLattice Y fun _ => 1) (g : ∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i)))
    (l : (W.fibre I ω Δ).IsLattice Y) : (W.fibre I ω Δ).IsLattice (lift Φ Y) :=
  o.functor.isLattice h.toIsLattice fun n t hn le => (isCoeff h hn le).good o (l.box n t hn le) g

omit [Core W] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] in
theorem IsFunctor.bdd_act (F : IsFunctor Φ') (h : (W.generic I).IsLattice Y) {A : I → Matrix ι ι ℤ_[ℓ]}
    (a : ∀ n t, I.Modulus n → t ≤ n →
      Arr φ (fun i => Φ i _ (Y i (n i) (t i))) (fun i => Φ' i _ (Y i (n i) (t i))) fun i => act _ (A i)) :
    φ.Bdd (lift Φ Y) (lift Φ' Y) (fun i => onTate M (A i)) 0 := fun n t t' hn le le' s => by
  have m := h.smul (fun _ => 1) 0 (.const _) n t t' hn le le' s
  simp only [one_smul, Res.map_id] at m
  exact (((a n t hn le).trans ((F.arr ⟨(h.box n t hn le).toState, (h.box n t' hn le').toState, m⟩).fibre φ)).move _ _
    fun i z => res_act z (A i)).mor

theorem IsOp.cong (o : IsOp 𝒞 x Φ) (o' : IsOp 𝒞 x' Φ') (h : W.LowLattice Y fun _ => 1) (c : X.CongAt W ω Δ x x')
    (l : (W.fibre I ω Δ).IsLattice Y) :
    (W.fibre I ω Δ).Bdd (lift Φ Y) (lift Φ' Y) (fun i => onTate M (X.carry (W.pri (ω i)) (x i) (x' i)).val) 0 ∧
    (W.fibre I ω Δ).Bdd (lift Φ' Y) (lift Φ Y) (fun i => onTate M (X.carry (W.pri (ω i)) (x i) (x' i))⁻¹.val) 0 := by
  refine ⟨o'.functor.bdd_act h.toIsLattice fun n t hn le => ?_, o.functor.bdd_act h.toIsLattice fun n t hn le => ?_⟩
  all_goals
    have e := (isCoeff h hn le).cong o o' (l.box n t hn le) c
    have s := (W.generic_finer (W.fibre I ω Δ)).state (o.functor.state (h.box n t hn le).toState)
  · exact ((Arr.toMove s _).trans (.of_same (s.move _) e)).ext' fun _ _ => rfl
  · exact ((Arr.of_same ((s.move _).congr e) e.symm).trans (.ofMove s _)).ext' fun _ _ => rfl

theorem IsOp.map [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M'] (o : IsOp 𝒞 x Φ) (h : W.LowLattice Y fun _ => 1)
    (h' : W.LowLattice Y' fun _ => 1) (g : ∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) (l : (W.fibre I ω Δ).IsLattice Y)
    (l' : (W.fibre I ω Δ).IsLattice Y') {f a} (b : (W.fibre I ω Δ).Bdd Y Y' f a) :
    (W.fibre I ω Δ).Bdd (lift Φ Y) (lift Φ Y') (fun i => (f i).lTensor _) a := fun n t t' hn le le' s =>
  (((isCoeff h hn le).map (isCoeff h' hn le') o (l.box n t hn le) (l'.box n t' hn le') g
    (b n t t' hn le le' s)).move _ _ fun _ z => res_map z _).mor

variable [ElementFunctorNoiseTheory]

omit [Core W] [HeightAverageLaws] in
theorem bdd_betti (l : φ.IsLattice Y) (l' : φ.IsLattice (lift Φ Y)) (B : I → GL ι ℤ_[ℓ])
    (same : ∀ ν τ : ℚ, (τ : ℝ) ≤ ν → φ.Same (fun i => Φ i _ (Y i (I.digits (Adic.L ℤ_[ℓ]) ν i) (I.digits (Adic.L ℤ_[ℓ]) τ i)))
      fun i => bettiFlag W.toSpaces (B i) (Y i (I.digits (Adic.L ℤ_[ℓ]) ν i) (I.digits (Adic.L ℤ_[ℓ]) τ i))) (k : ι) :
    φ.Bdd Y (lift Φ Y) (fun i => mk ℤ_[ℓ] (ι → ℤ_[ℓ]) M ((B i).val.col k)) 0 ∧
      φ.Bdd (lift Φ Y) Y (fun i => contract M ((B i)⁻¹.val k)) 0 := by
  have one := Adic.one_lt_real ℤ_[ℓ]
  have up {ν τ τ' : ℝ} (p : 0 ≤ τ) (p' : 0 ≤ τ') (le : τ ≤ ν) (le' : τ' ≤ ν) (s : τ + 0 ≤ τ') :
      Arr φ (fun i => Y i (I.digits (Adic.L ℤ_[ℓ]) ν i) (I.digits (Adic.L ℤ_[ℓ]) τ i))
        (fun i => Y i (I.digits (Adic.L ℤ_[ℓ]) ν i) (I.digits (Adic.L ℤ_[ℓ]) τ' i)) fun _ => .id _ := by
    have hn := Index.modulus_digits (I := I) one ν
    have a := Index.digits_mono (I := I) one le; have b := Index.digits_mono (I := I) one le'
    refine ⟨(l.box _ _ hn a).toState, (l.box _ _ hn b).toState, ?_⟩
    simpa only [one_smul, Res.map_id] using l.smul (fun _ => 1) 0 (.const _) _ _ _ hn a b
      (((Index.hasSize_digits (I := I) one p).div (Index.hasSize_digits (I := I) one p')).sizeLE.mono (by linarith))
  refine ⟨Shtuka.Loc.bdd_of_rat l l' fun ν τ τ' p p' le le' s => ?_, Shtuka.Loc.bdd_of_rat l' l fun ν τ τ' p p' le le' s => ?_⟩
  all_goals let E i := actEquiv (Res ℤ_[ℓ] M (I.digits (Adic.L ℤ_[ℓ]) ν i)) (B i)
  · have a := (up p p' le le' s).trans ((isPower_power ι (up p p' le le' s).tgt).single k)
    have b := (a.trans (.toMove a.tgt E)).trans (.of_same (a.tgt.move E) (same ν τ' le').symm)
    have c := (b.trans (.toMove b.tgt fun i => resEquiv ℤ_[ℓ] ι M _)).mor
    refine c.ext fun i y => (resEquiv ℤ_[ℓ] ι M _).eq_symm_apply.1 (funext fun j => ?_)
    rw [res_mk]
    change act _ (B i).val (Pi.single k y) j = _
    simp [Pi.single_apply]
  · have a := ((isPower_power ι (up p p' le le' s).src).eval k).trans (up p p' le le' s)
    have e := same ν τ le
    have b := (Arr.of_same ((a.src.move E).congr e.symm) e).trans ((Arr.ofMove a.src E).trans a)
    have c := ((Arr.ofMove b.src fun i => resEquiv ℤ_[ℓ] ι M _).trans b).mor
    exact c.ext fun i z => res_contract z ((B i)⁻¹.val k)

omit [StateTheory] [HeightAverageLaws] [Core W] [ElementFunctorNoiseTheory] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] in
theorem tateBoxes_eq : X.tateBoxes W x Y = lift (fun i _ _ _ y => X.bettiFlagAverage W (x i) y) Y := rfl

section
variable (𝒞) (sm : X.Small x) (h : W.LowLattice Y fun _ => 1)
include 𝒞 sm h

omit [ElementFunctorNoiseTheory] in
theorem low_tateBoxes : W.LowLattice (X.tateBoxes W x Y) fun _ => 1 := by
  rw [tateBoxes_eq]
  exact ⟨(isOp_ten_of_small W 𝒞 sm).generic h,
    fun n t hn le => (((isCoeff h hn le).low_ten_of_isCoeff_of_small 𝒞 sm).move fun i => (resEquiv ℤ_[ℓ] ι M (n i)).toEquiv :)⟩

theorem nearly_betti (hΔ : I.Negligible Δ) : ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ k,
    (W.fibre I ω Δ).Bdd Y (X.tateBoxes W x Y) (fun i => mk ℤ_[ℓ] (ι → ℤ_[ℓ]) M ((X.betti (x i) (W.pri (ω i))).val.col k)) 0 ∧
    (W.fibre I ω Δ).Bdd (X.tateBoxes W x Y) Y (fun i => contract M ((X.betti (x i) (W.pri (ω i)))⁻¹.val k)) 0 := by
  have L := HeightedPlaceSystem.load_weighted (W := W) (I := I) (w := fun _ => .single 0 (.inl rfl)) (Δ := fun i => max (Δ i) 1)
    (H := fun _ => 1) (.of_forall fun i => ⟨one_pos, fun v => by rw [Weight.single_d]; split_ifs <;> simp⟩)
  rw [W.weighted_single] at L
  have one := Adic.one_lt_real ℤ_[ℓ]
  have b (p : {p : ℚ × ℚ // (p.2 : ℝ) ≤ p.1}) :=
    (isCoeff h (Index.modulus_digits (I := I) one p.1.1) (Index.digits_mono (I := I) one p.2)).betti 𝒞 sm (hΔ.max (.const 1))
  filter_upwards [L.isLattice h, L.isLattice (low_tateBoxes 𝒞 sm h), eventually_countable_forall.2 b] with ω l l' same k
  have F := W.fibre_finer ω (Δ := fun i => max (Δ i) 1) (Δ' := Δ) 1 zero_le_one (by simp)
  rw [tateBoxes_eq] at l' ⊢
  simp only [Subtype.forall, Prod.forall] at same
  have r := bdd_betti l l' (fun i => X.betti (x i) (W.pri (ω i))) same k
  exact ⟨F.bdd r.1, F.bdd r.2⟩

theorem props : Props W X x Y := by
  have o := isOp_ten_of_small W 𝒞 sm
  refine ⟨low_tateBoxes 𝒞 sm h, nearly_betti 𝒞 sm h, fun {x' ω Δ} sm' c l => ?_, fun {ω Δ} g l => ?_,
    fun {M'} _ _ _ _ {Y' f a} h' b => ?_, fun {M'} _ _ _ _ {Y' ω Δ f a} h' g l l' b => ?_⟩
  · rw [tateBoxes_eq, tateBoxes_eq]; exact (o.cong (isOp_ten_of_small W 𝒞 sm') h c l :)
  · rw [tateBoxes_eq]; exact (o.good h g l :)
  · rw [tateBoxes_eq, tateBoxes_eq]; exact (o.functor.bdd h.toIsLattice h'.toIsLattice b :)
  · rw [tateBoxes_eq, tateBoxes_eq]; exact (o.map h h' g l l' b :)

end

omit [ElementFunctorNoiseTheory] in
theorem isTate (N : ∀ i x, Near 𝒞 x (Real.exp (I.U i) * X.h x)) (h : W.LowLattice Y fun _ => 1) :
    X.IsTate W Y fun i x n t => W.move (resEquiv ℤ_[ℓ] ι M n).toEquiv ((N i x).nearbyTensorFlag W (Y i n t)) := by
  have o (x : I → X.Pt) : IsOp (W := W) 𝒞 x fun i _ _ _ y => (N i (x i)).nearbyTensorFlag W y := .inr ⟨fun i => N i (x i), rfl⟩
  refine ⟨fun {x n _} sm hn le => ?_, fun x => ⟨((o x).generic h :), fun n t hn le => ?_⟩,
    fun {x x' _ _} c l => ((o x).cong (o x') h c l :), fun {x _ _} g l => ((o x).good h g l :)⟩
  · exact (((isCoeff h hn le).near_same (fun i => N i (x i)) sm).move fun i => (resEquiv ℤ_[ℓ] ι M (n i)).toEquiv :)
  · exact (((isCoeff h hn le).low_near (x := x) fun i => N i (x i)).move fun i => (resEquiv ℤ_[ℓ] ι M (n i)).toEquiv :)

end Lattices

open Lattices in
theorem theorem_of_core [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] (W : HeightedPlaceSystem) [Core W] : Theorem W where
  props sm h := props Family.HasCurves.out.some sm h
  all X _ _ _ _ _ _ _ _ h := ⟨_, isTate (fun _ x => (nonempty_near (Family.HasCurves.out (X := X)).some x _).some) h⟩

end ShtukaTheory.Theta
