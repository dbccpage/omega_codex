import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Action
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Height
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Vectors
open Filter TensorProduct Theta Matrix Shtuka Reference

variable {ℓ : ℕ} [Fact ℓ.Prime] [ElementFunctorNoiseTheory] [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [Theta.Theorem W] [Theta.Corollary W]
  [W.HasShtukas] {I : Index}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Theta.Family ℓ ι} [X.HasCurves] {x y : I → X.Pt} {ω : I → W.Place}
  {N : Type} [AddCommGroup N] [Module ℤ_[ℓ] N] [Module.Free ℤ_[ℓ] N] [Module.Finite ℤ_[ℓ] N] {Y : I → W.Boxes ℤ_[ℓ] N}
  {O : Type} [Ring O] [Algebra ℤ_[ℓ] O]

theorem map_carry (s : X.Small x) (t : X.Small y) (l : Low W Y) (L : (fib W ω).IsLattice Y)
    (h : ∀ᶠ i in I.𝒰, X.Cong (W.pri (ω i)) 1 (x i) (y i)) :
    Map (fib W ω) (X.tateBoxes W x Y) (X.tateBoxes W y Y) (fun i => onTate N (X.carry (W.pri (ω i)) (x i) (y i)).val) 0 ∧
    Map (fib W ω) (X.tateBoxes W y Y) (X.tateBoxes W x Y) (fun i => onTate N (X.carry (W.pri (ω i)) (x i) (y i))⁻¹.val) 0 := by
  have a := lattice_tate s l (h.mono fun _ h => (X.good one_pos h).1) L
  have b := lattice_tate t l (h.mono fun _ h => (X.good one_pos h).2) L
  refine ((Theorem.props s l).cong t ⟨fun _ => 1, fun _ => 2, .const _, h.mono fun i h => ⟨one_pos, h, ?_⟩⟩ L).imp
    (⟨a, b, ·⟩) (⟨b, a, ·⟩)
  have p := W.underlyingPrime_p_eq_char _ ▸ X.prime (X.good one_pos h).1
  have : Real.log 2 ≤ Real.log (W.char (ω i)) := Real.log_le_log two_pos (by exact_mod_cast p.two_le)
  linarith [Real.log_two_gt_d9]

theorem map_hom {u : I → Matrix ι ι ℤ_[ℓ]} {c : I → ℝ} {a : ℝ}
    (s : X.Small x) (t : X.Small y) (l : Low W Y) (h : ∀ᶠ i in I.𝒰, X.IsHom X (x i) (y i) (u i) (c i))
    (k : I.SizeLE c a) : Map (W.generic I) (X.tateBoxes W x Y) (X.tateBoxes W y Y) (fun i => onTate N (u i)) a :=
  .generic (low_tate s l) (low_tate t l) (Corollary.hom s t l h k).bdd

theorem onTate_mul (u v : Matrix ι ι ℤ_[ℓ]) : onTate N (u * v) = onTate N u ∘ₗ onTate N v := by
  rw [onTate, toLin'_mul, LinearMap.rTensor_comp]

theorem up_cancel (G : GL ι ℤ_[ℓ]) (x : Matrix ι ι O) : up O G⁻¹.val * (up O G.val * x) = x := by
  rw [← mul_assoc, ← map_mul, G.inv_mul, map_one, one_mul]

theorem symm_tmul (o : O) (u : Matrix ι ι ℤ_[ℓ]) : (matrixEquivTensor ι ℤ_[ℓ] O).symm (o ⊗ₜ u) = up O u * scalar ι o := by
  ext; simp [Algebra.commutes]

theorem symm_tmul' (o : O) (u : Matrix ι ι ℤ_[ℓ]) : (matrixEquivTensor ι ℤ_[ℓ] O).symm (o ⊗ₜ u) = scalar ι o * up O u := by
  ext; simp

end

variable [Chebotarev] {M : Moduli ℓ} [M.Germs] {V : WeightOne ℓ} {e : Qbar →+* ℂ} (D : Data M V e) {a : I → D.primes}

def ref (a : D.primes) : (M.theta D.dim_pos).Pt := ⟨(D.A a).x, (D.A a).on⟩

theorem small_reference (hp : I.Moderate fun i => (D.v (a i)).p) : (M.theta D.dim_pos).Small fun i => ref D (a i) := by
  obtain ⟨c, -, h⟩ := hp.exists_log_le
  refine ((I.hasSize_U.sizeLE.const_mul c).const_mul D.C).of_le (h.mono fun i h => ?_)
  rw [abs_of_nonneg (zero_le_one.trans (Family.one_le_h _ _))]
  exact (D.height _).trans (by gcongr)

theorem small_conj (hp : I.HasSize (fun i => (D.v (a i)).p) 1) (σ : I → GalQ) :
    (M.theta D.dim_pos).Small fun i => D.conjLift (a i) (σ i) := by
  refine .of_forall_gt fun ε hε => ((hp.rpow ε).sizeLE.mono (mul_one _).le).of_le ?_
  filter_upwards [(tendsto_natCast_atTop_iff.1 (hp.tendsto_atTop one_pos)).eventually (M.tsimerman (8 * D.h) hε)] with i h
  rw [abs_of_nonneg (zero_le_one.trans (Family.one_le_h _ _))]
  exact (ShtukaTheory.Abelian.Curves.height_conj _ _).trans_le ((D.height₀ _).trans h)

theorem cong_ref_smul {a} {v : AlgebraicPrime} {σ : GalQ} {y : (M.theta D.dim_pos).Pt} (hp : v.p.Prime) (le : M.p₁ D.dim_pos ≤ v.p)
    (n : v.p ∉ (D.A a).S) (m : σ ∈ (D.A a).G) (h : ∀ k, v.abs ((D.A a).x k - y.1 k) ≤ (v.p : ℝ)⁻¹) :
    (M.theta D.dim_pos).Cong (σ • v) 1 (ref D a) ⟨σ ∘ y.1, y.2.gal σ⟩ := by
  have one : (1 : ℝ) ≤ v.p := by exact_mod_cast hp.pos
  have i := (D.A a).integral (σ • v) hp n
  have k (k) : (σ • v).abs ((D.A a).x k - σ (y.1 k)) ≤ (v.p : ℝ)⁻¹ := by
    rw [← congrFun ((D.A a).mem_G.1 m).2 k]; simpa using h k
  refine Moduli.theta_cong.2 ⟨Moduli.theta_good.2 ⟨hp, le, i⟩, Moduli.theta_good.2 ⟨hp, le, fun j => ?_⟩, fun j => ?_⟩
  · have := (AlgebraicPrime.abs_sub_le_max (v := σ • v) hp _ _).trans (max_le (i j) ((k j).trans (inv_le_one_of_one_le₀ one)))
    rwa [sub_sub_cancel] at this
  · rw [one_mul, Real.exp_neg, AlgebraicPrime.smul_p, Real.exp_log (by positivity)]; exact k j

theorem spanning {N : Type} [AddCommGroup N] [Module ℤ_[ℓ] N] [Module.Free ℤ_[ℓ] N] [Module.Finite ℤ_[ℓ] N]
    {Y : I → W.Boxes ℤ_[ℓ] N} (l : Low W Y) (le : M.p₁ D.dim_pos ≤ D.v₁.p) (hp : I.Moderate fun i => (D.v (a i)).p) :
    Spanning W (M.theta D.dim_pos) (fun i => ref D (a i)) (fun i => (D.A (a i)).tateModuleGaloisRep) Y := by
  obtain ⟨n, h⟩ := D.spanning
  choose τ fr h using h
  have B := M.basic D.dim_pos
  have F := AlgebraicPrime.isFrob_frob D.prime₁
  obtain ⟨fix, c, hom⟩ := D.hom₁ _ F
  refine ⟨n, fun j i => τ (a i) j • D.v₁, .of_forall fun _ => fr _, fun j =>
    ⟨⟨.of_forall fun _ => D.prime₁, .of_forall fun _ => D.good₁ _, .const (D.v₁.p : ℝ)⟩, .const (D.v₁.p : ℝ), fun σ ω an L => ?_⟩⟩
  let y i : (M.theta D.dim_pos).Pt := ⟨⇑(σ i * τ (a i) j) ∘ D.x₁, D.on₁.gal _⟩
  have s : (M.theta D.dim_pos).Small y := (Index.SizeLE.const (height D.x₁)).congr (.of_forall fun _ => (ShtukaTheory.Abelian.Curves.height_conj _ _).symm)
  have cong : ∀ᶠ i in I.𝒰, (M.theta D.dim_pos).Cong (W.pri (ω i)) 1 (ref D (a i)) (y i) := by
    filter_upwards [an.pri, an.mem] with i e m
    rw [e]
    exact cong_ref_smul D (v := τ (a i) j • D.v₁) (y := ⟨τ (a i) j ∘ D.x₁, D.on₁.gal _⟩) D.prime₁ le (D.good₁ _) m (h _ j)
  obtain ⟨m, m'⟩ := map_carry (small_reference D hp) s l L cong
  refine ((m'.comp <| ((map_hom s s l (.of_forall fun i => Moduli.theta_isHom (e := e) (x := y i) (y := y i)
    ((hom _).gal B B D.on₁ D.on₁)) (.const c)).fibre m.right m.right).comp m).congr ?_).mono (by simp) |>.bdd
  filter_upwards [an.pri, an.mem, an.frob, cong] with i e m f cong
  rw [← onTate_mul, ← onTate_mul]
  congr 1
  rw [Units.inv_mul_eq_iff_eq_mul, Moduli.theta_carry one_pos cong]
  obtain ⟨ch, mem, -⟩ := (D.A (a i)).tateModuleGaloisRep.anchored_frob (v := τ (a i) j • D.v₁) D.prime₁ (D.good₁ _) m f e
  have pr : (W.char (ω i)).Prime := ch ▸ D.prime₁
  have nS : (W.pri (ω i)).p ∉ (D.A (a i)).tateModuleGaloisRep.S := e ▸ D.good₁ _
  rw [← mul_smul] at e
  have near := Moduli.theta_near one_pos cong
  change Near _ (D.A (a i)).x (⇑(σ i * τ (a i) j) ∘ D.x₁) at near
  change _ * (M.family _).red _ (D.A (a i)).x (⇑(σ i * τ (a i) j) ∘ D.x₁) =
    (M.family _).red _ (D.A (a i)).x (⇑(σ i * τ (a i) j) ∘ D.x₁) * _
  generalize σ i * τ (a i) j = g at e near ⊢
  have F' := e ▸ F.conj g
  have inv : ⇑g⁻¹ ∘ ⇑g ∘ D.x₁ = D.x₁ := funext fun _ => g.symm_apply_apply _
  have P := (W.pri (ω i)).isPrimeOver F'.1
  have := B.red_gal P P F'.abs_apply ((D.A _).large nS).1 (D.A _).on (D.on₁.gal g) near
  rw [((D.A _).mem_G.1 (((D.A _).tateModuleGaloisRep.isFrob_mem nS (place_isFrob W pr) F').1 mem)).2,
    show ⇑(g * D.v₁.frob * g⁻¹) ∘ ⇑g ∘ D.x₁ = ⇑g ∘ ⇑D.v₁.frob ∘ ⇑g⁻¹ ∘ ⇑g ∘ D.x₁ from rfl,
    B.gal_mul (D.on₁.gal g), inv, B.gal_mul D.on₁, fix] at this
  rw [(D.A _).tateModuleGaloisRep.isFrob_eq nS (place_isFrob W pr) F' mem]
  exact this.symm

theorem good (hp : I.Moderate fun i => (D.v (a i)).p) : Good (fun i => (D.A (a i)).rep) fun i => (D.v (a i)).p :=
  ⟨.of_forall fun _ => D.isPrime _, .of_forall fun _ => D.good _, hp⟩

variable (W V I) in
abbrev VirtualLatticeOfVariety : I → W.Boxes ℤ_[ℓ] V.O := Z W (fun _ => V.base) 1

theorem low_virtualLatticeOfVariety (hp : I.Moderate fun i => (D.v (a i)).p) : Low W (VirtualLatticeOfVariety W I V) :=
  (HeightedPlaceSystem.HasShtukas.zFacts (D.along a hp).base.small).low fun _ => one_pos

theorem map_conj (le : M.p₁ D.dim_pos ≤ D.v₁.p) (hp : I.HasSize (fun i => (D.v (a i)).p) 1) {x c} (h : D.IsVector W a x c) :
    D.EventuallyAtAnchoredPlacesOfFamily W a fun σ ω => GoodAt W (M.theta D.dim_pos) (fun i => D.conjLift (a i) (σ i)) ω ∧
      Map (fib W ω) ((M.theta D.dim_pos).tateBoxes W (fun i => D.conjLift (a i) (σ i)) (VirtualLatticeOfVariety W I V))
        ((M.theta D.dim_pos).tateBoxes W (fun i => D.conjLift (a i) (σ i)) (VirtualLatticeOfVariety W I V))
        (fun i => left (up V.O (D.toLift (a i) (σ i)).val * (x i).map (V.base.conj (σ i)) *
          up V.O (D.toLift (a i) (σ i))⁻¹.val)) c := by
  have A := D.along a hp.moderate
  have B := M.basic D.dim_pos
  have l := low_virtualLatticeOfVariety (W := W) D hp.moderate
  have s := small_reference D hp.moderate
  have k := left_map (W := W) A.base.small A.repT.small A.rep.small (trace_tmul _ _)
    (.of_forall fun i g m => ⟨⟨m.1, trivial⟩, m, rfl⟩)
    (fun p g ad => ⟨g.prime, ((tendsto_natCast_atTop_iff.1 (tendsto_of_admissible ad)).eventually_ge_atTop (V.p₀ + 4)).mono
      fun _ h m => (Finset.mem_range.1 m).not_ge h, g.moderate⟩)
    (lowLattice_β W _ _) s ⟨M.p₁ D.dim_pos, fun i v p q n => Moduli.theta_good.2 ⟨p, q, (D.A _).integral v p n⟩⟩
    (spanning D l le hp.moderate) (good D hp.moderate)
  filter_upwards [h, k, nearly_lattice l _] with ω h k L σ an
  have cong : ∀ᶠ i in I.𝒰, (M.theta D.dim_pos).Cong (W.pri (ω i)) 1 (ref D (a i)) (D.conjLift (a i) (σ i)) := by
    filter_upwards [an.pri, an.mem,
      (tendsto_natCast_atTop_iff.1 (hp.tendsto_atTop one_pos)).eventually_ge_atTop (M.p₁ D.dim_pos)] with i e m le
    rw [e]
    exact cong_ref_smul D (y := ⟨_, (D.lift _).on⟩) (D.isPrime _) le (D.good _) m (D.congruent _)
  obtain ⟨m, m'⟩ := map_carry s (small_conj D hp σ) l L cong
  refine ⟨cong.mono fun _ h => (Family.good _ one_pos h).2, ((m.comp <|
    (k (cong.mono fun _ h => (Family.good _ one_pos h).1) _ _ (h σ an)).comp m').congr ?_).mono (by simp)⟩
  filter_upwards [an.pri, an.mem, cong] with i e m cong
  let G : GL (HomologyBasisIndex (8 * D.h)) ℤ_[ℓ] := ⟨_, _, (D.A (a i)).tateModuleGaloisRep.mul_inv m, (D.A (a i)).tateModuleGaloisRep.inv_mul m⟩
  have eq : D.toLift (a i) (σ i) =
      (M.theta D.dim_pos).carry (W.pri (ω i)) (ref D (a i)) (D.conjLift (a i) (σ i)) * (G * D.toTateModule (a i)) := by
    have := B.red_gal (σ := σ i) ((D.v (a i)).isPrimeOver (D.isPrime _)) ((σ i • D.v (a i)).isPrimeOver (D.isPrime _))
      (by simp) ((D.A _).large (D.good _)).1 (D.lift _).on (D.A _).on ((D.near _).symm (AlgebraicPrime.isNonarchimedean (D.isPrime _)))
    rw [((D.A _).mem_G.1 m).2, ← e] at this
    rw [← inv_mul_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, Units.val_mul, D.toLift_val, D.toTateModule_val,
      Moduli.theta_carry_inv one_pos cong, ← mul_assoc, ← mul_assoc G.val]
    exact congrArg (· * _) this
  have mp : (x i).map (V.base.conj (σ i)) = scalar _ (V.rep (σ i)) * x i * scalar _ (V.rep (σ i)⁻¹) := by
    ext j k; simp only [scalar_apply, mul_diagonal, diagonal_mul]; rfl
  rw [← left_up, ← left_up, ← left_mul, ← left_mul, eq, mp]
  congr 1
  change _ * ((matrixEquivTensor _ _ _).symm (V.rep (σ i) ⊗ₜ G.val * D.toTensor (a i) (x i) * V.rep (σ i)⁻¹ ⊗ₜ G⁻¹.val) * _) = _
  simp only [Data.toTensor, map_mul, AlgEquiv.symm_apply_apply, _root_.mul_inv_rev, Units.val_mul]
  rw [symm_tmul' (V.rep (σ i)⁻¹)]
  have comm (o : V.O) (u : Matrix _ _ ℤ_[ℓ]) (y : D.Tensor) : scalar _ o * (up V.O u * y) = up V.O u * (scalar _ o * y) :=
    Commute.left_comm ((symm_tmul' o u).symm.trans (symm_tmul o u)) y
  simp only [symm_tmul, map_one, mul_one, mul_assoc, comm]

theorem coacts (le : M.p₁ D.dim_pos ≤ D.v₁.p) (hp : I.HasSize (fun i => (D.v (a i)).p) 1) : D.Coacts W a := by
  intro x c h
  have l := low_virtualLatticeOfVariety (W := W) D hp.moderate
  have b : Low W fun _ : I => W.β ℤ_[ℓ] := lowLattice_β W _ _
  filter_upwards [map_conj D le hp h, nearly_lattice l _] with ω h L σ an f hf
  obtain ⟨g, m⟩ := h σ an
  have u := ((Map.generic b l (vec_Z.2 (facts (D.along a hp.moderate).base.small b).unit)).fibre
    (Fibre.isLattice_β _) L).tate (small_conj D hp σ) b l g
  refine ((m.comp u).congr (hf.mono fun i hf => ?_)).mono (by simp) |>.bdd
  generalize D.toLift (a i) (σ i) = G at hf ⊢
  refine TensorProduct.ext (LinearMap.ext fun t => ?_)
  rw [← sum_col G t, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul]
  congr 1
  refine LinearMap.ext_ring (.trans ?_ (hf k).symm)
  have : G⁻¹.val *ᵥ G.val.col k = Pi.single k 1 := by rw [← mulVec_single_one, mulVec_mulVec, G.inv_mul, one_mulVec]
  change left _ (G.val.col k ⊗ₜ ((1 : ℤ_[ℓ]) • (1 : V.O))) = _
  rw [left_mul, left_mul, left_up, left_up]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, toLin'_apply, this]
  rw [← sum_contract V.O (left _ _), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [left, mul_assoc]

end ShtukaTheory.Abelian.Vectors
