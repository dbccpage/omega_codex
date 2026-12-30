import Gln.Motives.AbelianVarieties.Shtukas.Abelian.FixedLattice.QuadraticForms
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.TraceForm
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Basic.ChangeOfIndex
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ShtukaTheory.Abelian.Fixed
open Matrix Filter Shtuka Speed

variable {ℓ : ℕ} [Fact ℓ.Prime] {E κ : Type} [Ring E] [Algebra ℤ_[ℓ] E] [Fintype κ] [DecidableEq κ] {I : Index}

section Definitions
variable (W : HeightedPlaceSystem) (U : I → GalRep ℤ_[ℓ] E) (v : I → AlgebraicPrime) (tr : E →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (d : E →ₗ[ℤ_[ℓ]] E)
  (N : I → Submodule ℤ_[ℓ] E)

def EventuallyAtAnchoredPlaces (P : (I → GalQ) → (I → W.Place) → Prop) : Prop :=
  ∀ᶠ ω in I.nearly fun i => W.above (v i).p, ∀ σ, Anchored W U v σ ω → P σ ω

def IsVectorAtAnchoredPlaces (x : I → E) (c : ℝ) : Prop := ∀ ⦃σ ω Δ⦄, Anchored W U v σ ω → I.Negligible Δ →
  (W.fibre I ω Δ).Vec (Z W U 1) (fun i => (U i).conj (σ i) (x i)) c

def Bounded (P : I → Module.End ℤ_[ℓ] E) (c : ℝ) : Prop := EventuallyAtAnchoredPlaces W U v fun σ ω =>
  (W.fibre I ω fun _ => 1).Bdd (Z W U 1) (Z W U 1) (fun i => (U i).conj (σ i) ∘ₗ P i ∘ₗ (U i).conj (σ i)⁻¹) c

structure IsSelfAdjointIntegralMap (P : I → Module.End ℤ_[ℓ] E) (c : ℝ) : Prop where
  mem (i z) : P i z ∈ N i
  symm (i y z) : tr (P i y * z) = tr (y * P i z)
  bdd : Bounded W U v P c

structure Setting (c : ℝ) : Prop where
  weight : HasWeight U tr (fun _ => d) 2
  good : Good U fun i => (v i).p
  frob (i) : (v i).frob ∈ (U i).G
  d_d (z) : d (d z) = z
  conj (i) : ∀ σ ∈ (U i).G, ∀ z, d ((U i).conj σ z) = (U i).conj σ (d z)
  commute (i) : ∀ z ∈ N i, Commute ((U i).ρ (v i).frob) z
  d_mem (i) : ∀ z ∈ N i, d z ∈ N i
  saturated (i) {t : ℤ_[ℓ]} {z} : t ≠ 0 → t • z ∈ N i → z ∈ N i
  still [ElementFunctorNoiseTheory] : EventuallyAtAnchoredPlaces W U v fun _ ω => Still W U ω
  av : ∃ P, IsSelfAdjointIntegralMap W U v tr N P c ∧ ∀ i, ∀ z ∈ N i, ∃ y, P i y = z
  proj : ∃ P m s, IsSelfAdjointIntegralMap W U v tr N P s ∧ I.IntSize m s ∧ ∀ i, ∀ z ∈ N i, P i z = m i • z

structure Lattice (x : κ → I → E) (τ : κ → ℝ) (G : I → Matrix κ κ ℤ) : Prop where
  mem (j) : ∀ᶠ i in I.𝒰, x j i ∈ N i
  vec (j) : IsVectorAtAnchoredPlaces W U v (x j) (τ j)
  indep : ∀ᶠ i in I.𝒰, LinearIndependent ℤ_[ℓ] fun j => x j i
  gram : IsGram tr (fun _ => d) x G
  size (j k) : I.SizeLE (fun i => G i j k) (τ j + τ k)
  coords {σ ω Δ a} {y : I → E} : Anchored W U v σ ω → I.Negligible Δ → (∀ᶠ i in I.𝒰, y i ∈ N i) →
    (W.fibre I ω Δ).Vec (Z W U 1) (fun i => (U i).conj (σ i) (y i)) a → ∃ (m : I → ℤ) (u : κ → I → ℤ), I.IntSize m 0 ∧
      (∀ j, I.SizeLE (fun i => u j i) (a - τ j)) ∧ I.Null ℤ_[ℓ] fun i => m i • y i - ∑ j, u j i • x j i
  factor {σ ω c} {P : I → Module.End ℤ_[ℓ] E} : Anchored W U v σ ω → (∀ i z, P i z ∈ N i) →
    (W.fibre I ω fun _ => 1).Bdd (Z W U 1) (Z W U 1) (fun i => (U i).conj (σ i) ∘ₗ P i ∘ₗ (U i).conj (σ i)⁻¹) c →
    ∃ (m : I → ℤ) (l : κ → I → E →ₗ[ℤ_[ℓ]] ℤ_[ℓ]), I.IntSize m 0 ∧
      (∀ j, (W.fibre I ω fun _ => 1).Bdd (Z W U 1) (fun _ => W.β ℤ_[ℓ]) (l j) (c - τ j)) ∧
      ∀ᶠ i in I.𝒰, ∀ z, m i • P i z = ∑ j, l j i ((U i).conj (σ i) z) • x j i

def PositiveAt (U : GalRep ℤ_[ℓ] E) (v : AlgebraicPrime) : Prop := ∀ (I : Index) (x : I → E) (q : I → ℤ),
  (∀ᶠ i in I.𝒰, Commute (U.ρ v.frob) (x i)) → IsVectorAtAnchoredPlaces W (fun _ => U) (fun _ => v) x 0 → I.Negligible (fun i => q i) →
  I.Null ℤ_[ℓ] (fun i => tr (d (x i) * x i) - q i) → ∀ᶠ i in I.𝒰, 0 ≤ q i

structure Cuts (N : Submodule ℤ_[ℓ] E) {r : ℕ} (g : E →ₗ[ℤ_[ℓ]] Fin r → ℤ_[ℓ]) : Prop where
  onto : Function.Surjective g
  ker (z) : g z = 0 ↔ z ∈ N

end Definitions

variable [Module.Free ℤ_[ℓ] E] [Module.Finite ℤ_[ℓ] E] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [W.HasShtukas]
  [W.HasSpeed] {U : I → GalRep ℤ_[ℓ] E} {v : I → AlgebraicPrime} {tr : E →ₗ[ℤ_[ℓ]] ℤ_[ℓ]} {d : E →ₗ[ℤ_[ℓ]] E}
  {N : I → Submodule ℤ_[ℓ] E} {a b c : ℝ} {σ : I → GalQ} {ω : I → W.Place} {x : κ → I → E} {τ : κ → ℝ}
  {G : I → Matrix κ κ ℤ} {y : I → E}

theorem standard : I.HasSize ((fun _ => 1) / 1) 0 := standard_self (s := 1) fun _ => one_pos

theorem isLattice (h : Shtuka.Small U tr) (A : Anchored W U v σ ω) (Δ) : (W.fibre I ω Δ).IsLattice (Z W U 1) := by
  have k : ∀ᶠ i in I.𝒰, W.char (ω i) = (v i).p ∧ W.frob (ω i) ∈ (U i).G := by
    filter_upwards [A.prime, A.notMem, A.mem, A.frob, A.pri] with i a b c d e
    exact ((U i).anchored_frob a b c d e).imp_right And.left
  exact (HeightedPlaceSystem.HasShtukas.zFacts h).lattice Δ (fun _ => one_pos) ⟨A.toGood.of_eq (k.mono fun _ => And.left),
    k.mono fun _ => And.right⟩

theorem sizeLE_form {u w : κ → I → ℤ} (g : ∀ j k, I.SizeLE (fun i => G i j k) (τ j + τ k))
    (hu : ∀ j, I.SizeLE (fun i => u j i) (a - τ j)) (hw : ∀ j, I.SizeLE (fun i => w j i) (b - τ j)) :
    I.SizeLE (fun i => ((u · i) ⬝ᵥ G i *ᵥ (w · i) : ℤ)) (a + b) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  exact .sum fun j _ => .sum fun k _ => ((hu j).mul ((g j k).mul (hw k))).mono (by linarith)

theorem null_form (g : IsGram tr (fun _ => d) x G) {y z : I → E} {u w : κ → I → ℤ}
    (hy : I.Null ℤ_[ℓ] fun i => y i - ∑ j, u j i • x j i) (hz : I.Null ℤ_[ℓ] fun i => z i - ∑ j, w j i • x j i) :
    I.Null ℤ_[ℓ] fun i => tr (d (y i) * z i) - ((u · i) ⬝ᵥ G i *ᵥ (w · i) : ℤ) := by
  have k : I.Null ℤ_[ℓ] fun i => tr (d (∑ j, u j i • x j i) * ∑ j, w j i • x j i) - ((u · i) ⬝ᵥ G i *ᵥ (w · i) : ℤ) := by
    refine (Index.Null.sum (s := .univ) fun j _ => Index.Null.sum (s := .univ) fun k _ =>
      ((g.null j k).zsmul (w k)).zsmul (u j)).of_eq fun i => ?_
    rw [map_sum, Finset.sum_mul_sum]
    simp only [map_sum, map_zsmul, smul_mul_smul_comm, dotProduct, mulVec, Finset.mul_sum, Int.cast_sum,
      ← Finset.sum_sub_distrib]
    congr! 2
    simp only [zsmul_eq_mul]; push_cast; ring
  refine (((hy.map fun i => formAt tr (z i) ∘ₗ d).add
    (hz.map fun i => tr ∘ₗ .mulLeft _ (d (∑ j, u j i • x j i)))).add k).of_eq fun i => ?_
  simp only [map_sub, LinearMap.comp_apply, formAt_apply, LinearMap.mulLeft_apply]
  ring

namespace Setting
variable (S : Setting W U v tr d N c)
include S

theorem exists_place {P} (h : EventuallyAtAnchoredPlaces W U v P) : ∃ σ ω, Anchored W U v σ ω ∧ P σ ω := by
  have o : ∀ᶠ i in I.𝒰, IsOpen ((U i).G : Set GalQ) := .of_forall fun i => (U i).isOpen_G
  have := HeightedPlaceSystem.neBot_anchored (W := W) (v := fun i => .of (v i)) o S.good.prime
  obtain ⟨C, hC⟩ := S.weight.small.degree
  obtain ⟨ω, k, h⟩ := ((HeightedPlaceSystem.nearly_anchored (W := W) o fun i => .of (v i)).and
    (Eventually.filter_mono (HeightedPlaceSystem.nearly_anchored_le_above (W := W) hC fun i => .of (v i)) h)).exists
  have A : Anchored W U v (fun i => W.mover (.of (v i)) (ω i)) ω := ⟨S.good, .of_forall S.frob, k.mono fun _ => And.right,
    k.mono fun i k => by rw [Preworld.prime_eq_mover_smul k.1, Spot.prime_of₂]⟩
  exact ⟨_, _, A, h _ A⟩

theorem d_bdd : (W.generic I).Bdd (Z W U 1) (Z W U 1) (fun _ => d) 0 :=
  bdd_Z_Z.2 (HeightedPlaceSystem.HasSpeed.dagger S.weight (fun _ => one_pos) (lowLattice_β W _ _))

theorem vect_apply_d (h : IsVectorAtAnchoredPlaces W U v y a) : IsVectorAtAnchoredPlaces W U v (fun i => d (y i)) a := fun σ ω Δ A n => by
  have l := isLattice S.weight.small A Δ
  exact ((((W.generic_finer _).bdd S.d_bdd).vec (h A n) l l).of_eq (A.mem.mono fun i m => S.conj i _ m _)).mono (by simp)

theorem exists_cuts : ∃ r, ∀ᶠ i in I.𝒰, ∃ g : E →ₗ[ℤ_[ℓ]] Fin r → ℤ_[ℓ], Cuts (N i) g := by
  obtain ⟨⟨r, _⟩, h⟩ := Index.exists_eq_const (I := I) (α := Fin (Module.finrank ℤ_[ℓ] E + 1)) fun i =>
    ⟨_, Nat.lt_succ_of_le (N i).finrank_quotient_le⟩
  refine ⟨r, h.mono fun i e => ?_⟩
  have : Module.IsTorsionFree ℤ_[ℓ] (E ⧸ N i) := .of_smul_eq_zero fun t z e => or_iff_not_imp_left.2 fun n => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2 (S.saturated i n ((Submodule.Quotient.mk_eq_zero _).1 e))
  have f := (Module.finBasisOfFinrankEq ℤ_[ℓ] (E ⧸ N i) (Fin.mk.inj e)).equivFun
  exact ⟨f.toLinearMap ∘ₗ (N i).mkQ, f.surjective.comp (N i).mkQ_surjective, fun z => by simp⟩

variable {r : ℕ} {g : I → E →ₗ[ℤ_[ℓ]] Fin r → ℤ_[ℓ]} (hg : ∀ᶠ i in I.𝒰, Cuts (N i) (g i))
include hg

theorem fixed : ∃ (x : Fin (Module.finrank ℤ_[ℓ] E - r) → I → E) (τ : _), Speed.Fixed W U v g x τ := by
  obtain ⟨P, m, s, p, hm, e⟩ := S.proj
  obtain ⟨σ, ω, A, st, b⟩ := S.exists_place (P := fun σ ω => _ ∧ _)
    ((Eventually.and S.still p.bdd).mono fun ω h σ A => ⟨h.1 σ A, h.2 σ A⟩)
  obtain ⟨i, hi⟩ := hg.exists
  have le := LinearMap.finrank_le_finrank_of_surjective hi.onto
  obtain ⟨x, τ, h, -⟩ := HeightedPlaceSystem.HasSpeed.fixed (κ := Fin (Module.finrank ℤ_[ℓ] E - r)) (g := g) (P := P)
    (P' := fun _ => .id) S.weight.small A st (by simp at le ⊢; omega) (hg.mono fun _ h => h.onto)
    (hg.mono fun i h z k => S.commute i z ((h.ker z).1 k)) hm (hg.mono fun i h z => (h.ker _).2 (p.mem i z))
    (hg.mono fun i h z k => e i z ((h.ker z).1 k)) ((W.fibre_finer ω 0 le_rfl (by simp)).bdd b)
    ((isLattice S.weight.small A 0).bdd_id.of_eq (A.mem.mono fun i m => ((U i).conj_comp_inv m).symm))
  exact ⟨x, τ, h⟩

theorem isForm : IsForm W U v g tr fun _ => d := by
  refine ⟨S.weight.small, S.good, .of_forall S.frob, S.d_bdd, .of_forall S.conj, fun y hy h => ?_⟩
  obtain ⟨P, m, s, p, hm, e⟩ := S.proj
  have all (z : I → E) : I.Null ℤ_[ℓ] fun i => tr (d (y i) * z i) :=
    .of_zsmul ((h (fun i => P i (z i)) (hg.mono fun i h => (h.ker _).2 (p.mem i _))).congr <| hg.mono fun i h => by
      rw [← p.symm, e i _ (S.d_mem i _ ((h.ker _).1 (hy i))), smul_mul_assoc, map_zsmul]) hm
  obtain ⟨n, hn⟩ := S.weight.small.toIsTrace.exists_formAt
  let B := Module.finBasis ℤ_[ℓ] E
  have co (j) : I.Null ℤ_[ℓ] fun i => B.repr (y i) j := by
    obtain ⟨z, hz⟩ := hn (B.coord j ∘ₗ d)
    refine .of_zsmul ((all fun _ => z).of_eq fun i => ?_) (Index.intSize_const (k := (Adic.L ℤ_[ℓ] : ℤ) ^ n)
      (by have := Adic.one_lt (R := ℤ_[ℓ]); positivity))
    simpa [S.d_d] using LinearMap.congr_fun hz (d (y i))
  exact (Index.Null.sum (s := .univ) fun j _ => (co j).map fun _ => .toSpanSingleton _ _ (B j)).of_eq fun i => B.sum_repr _

theorem lattice (F : Speed.Fixed W U v g x τ) : ∃ x G, Lattice W U v tr d N x τ G := by
  obtain ⟨m, G, hm, gram, size⟩ := HeightedPlaceSystem.HasSpeed.gram (S.isForm hg) F
  refine ⟨_, G, fun j => hg.mono fun i h => zsmul_mem ((h.ker _).1 (F.mem j i)) _, fun j σ ω Δ A n => ?_, ?_, gram, size,
    fun {σ ω Δ a y} A n hy h => ?_, fun {σ ω c P} A hP h => ?_⟩
  · exact ((((F.basis A n).spans 0).vec j).zsmul (isLattice S.weight.small A Δ) hm.int_sizeLE).cast
      (fun i => (map_zsmul _ _ _).symm) (by simp)
  · obtain ⟨σ, ω, A, -⟩ := S.exists_place (P := fun _ _ => True) (Eventually.of_forall fun _ _ _ => trivial)
    obtain ⟨k, _, l, hk, -, h⟩ := (F.basis A (.const 0)).inverse
    filter_upwards [h, hk.int_ne, hm.int_ne] with i h a b
    refine Fintype.linearIndependent_iff.2 fun t e j => ?_
    have := congrArg (fun z => l j i ((U i).conj (σ i) z)) e
    simp only [map_sum, map_smul, map_zsmul, map_zero] at this
    rw [Fintype.sum_eq_single j fun k n => by rw [(h.2 j).2 k n, smul_zero, smul_zero], (h.2 j).1] at this
    simpa [a, b] using this
  · obtain ⟨k, u, -, hk, hu, e⟩ := (F.basis A n).coords (Index.Null.zero.congr <| by
      filter_upwards [hg, hy, A.mem] with i h a b
      rw [LinearMap.comp_apply, (U i).conj_inv_conj b, (h.ker _).2 a]) h
    refine ⟨fun i => m i * k i, u, by simpa only [add_zero] using hm.int_mul hk, hu,
      ((e.map fun i => (U i).conj (σ i)⁻¹).zsmul m).congr (A.mem.mono fun i b => ?_)⟩
    simp only [map_sub, map_sum, map_zsmul, (U i).conj_inv_conj b, smul_sub, Finset.smul_sum, smul_smul, mul_comm]
  · have L := isLattice S.weight.small A fun _ => 1
    obtain ⟨k, l, hk, hl, e⟩ := HeightedPlaceSystem.HasSpeed.factor L L (F.basis A (.const 1)) h <| by
      filter_upwards [hg, A.mem] with i h b z
      simp only [LinearMap.comp_apply, (U i).conj_inv_conj b, h.ker, hP]
    refine ⟨fun i => m i * k i, l, by simpa only [add_zero] using hm.int_mul hk, hl, ?_⟩
    filter_upwards [e, A.mem] with i e b z
    simpa only [LinearMap.comp_apply, map_sum, map_smul, map_zsmul, (U i).conj_inv_conj b, Finset.smul_sum, mul_smul,
      smul_comm (m i) (_ : ℤ_[ℓ])] using congrArg (fun z => m i • (U i).conj (σ i)⁻¹ z) (e ((U i).conj (σ i) z))

omit hg in
theorem exists_lattice : ∃ (n : ℕ) (x : Fin n → I → E) (τ G : _), Lattice W U v tr d N x τ G := by
  obtain ⟨r, h⟩ := S.exists_cuts
  obtain ⟨g, hg⟩ := I.skolem h
  obtain ⟨x, τ, F⟩ := S.fixed hg
  obtain ⟨x, G, L⟩ := S.lattice hg F
  exact ⟨_, x, τ, G, L⟩

end Setting

namespace Lattice
variable (L : Lattice W U v tr d N x τ G) (S : Setting W U v tr d N c)
include L S

theorem isVectorAtAnchoredPlaces_of_null {m : I → ℤ} {u : κ → I → ℤ} (hm : I.IntSize m 0) (hu : ∀ j, I.SizeLE (fun i => u j i) (a - τ j))
    (e : I.Null ℤ_[ℓ] fun i => m i • y i - ∑ j, u j i • x j i) : IsVectorAtAnchoredPlaces W U v y a := fun σ ω Δ A n => by
  have l := isLattice S.weight.small A Δ
  refine .of_zsmul ((Fibre.Vec.sum (s := .univ) fun j _ => ((L.vec j A n).zsmul l (hu j)).mono (by simp)).congr_null <|
    (e.map fun i => (U i).conj (σ i)).neg.of_eq fun i => ?_) l hm
  simp only [map_sub, map_sum, map_zsmul, neg_sub]

theorem spread (A : Anchored W U v σ ω) (hy : ∀ᶠ i in I.𝒰, y i ∈ N i)
    (h : (W.fibre I ω fun _ => 1).Vec (Z W U 1) (fun i => (U i).conj (σ i) (y i)) a) : IsVectorAtAnchoredPlaces W U v y a :=
  let ⟨_, _, hm, hu, e⟩ := L.coords A (.const 1) hy h
  L.isVectorAtAnchoredPlaces_of_null S hm hu e

theorem exists_coords (hy : ∀ᶠ i in I.𝒰, y i ∈ N i) (h : IsVectorAtAnchoredPlaces W U v y a) : ∃ (m : I → ℤ) (u : κ → I → ℤ), I.IntSize m 0 ∧
    (∀ j, I.SizeLE (fun i => u j i) (a - τ j)) ∧ I.Null ℤ_[ℓ] fun i => m i • y i - ∑ j, u j i • x j i := by
  obtain ⟨σ, ω, A, -⟩ := S.exists_place (P := fun _ _ => True) (Eventually.of_forall fun _ _ _ => trivial)
  exact L.coords A (.const 1) hy (h A (.const 1))

theorem duals {P} (p : IsSelfAdjointIntegralMap W U v tr N P b) : ∃ (m : I → ℤ) (z : κ → I → E), I.IntSize m 0 ∧
    (∀ j, (∀ᶠ i in I.𝒰, z j i ∈ N i) ∧ IsVectorAtAnchoredPlaces W U v (z j) (b - τ j)) ∧
    ∀ᶠ i in I.𝒰, ∀ y, m i • P i y = ∑ j, tr (y * z j i) • x j i := by
  have T := S.weight.small.toIsTrace
  obtain ⟨σ, ω, A, t, h⟩ := S.exists_place (P := fun σ ω => _ ∧ _)
    ((Eventually.and (Z_tfae (W := W) S.weight.small (fun _ => one_pos) S.good standard) p.bdd).mono
      fun ω h σ A => ⟨h.1, h.2 σ A⟩)
  obtain ⟨m, l, hm, hl, e⟩ := L.factor A p.mem h
  obtain ⟨k, hk, hz⟩ : ∃ k : ℤ, k ≠ 0 ∧ ∀ l, ∃ z, ∀ y, tr (y * z) = k • (l : E →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) y := by
    obtain ⟨n, h⟩ := T.exists_formAt
    exact ⟨(Adic.L ℤ_[ℓ] : ℤ) ^ n, by have := Adic.one_lt (R := ℤ_[ℓ]); positivity,
      fun l => (h l).imp fun z e y => by simpa using LinearMap.congr_fun e y⟩
  choose z hz using fun j i => hz (l j i ∘ₗ (U i).conj (σ i))
  have e : ∀ᶠ i in I.𝒰, ∀ y, (k * m i) • P i y = ∑ j, tr (y * z j i) • x j i := e.mono fun i e y => by
    simp only [mul_smul, e, hz, Finset.smul_sum, smul_assoc, LinearMap.comp_apply]
  have ext {a b : E} (h : ∀ y, tr (a * y) = tr (b * y)) : a = b :=
    sub_eq_zero.1 (T.nondeg _ fun y => by rw [sub_mul, map_sub, h, sub_self])
  have mem (j) : ∀ᶠ i in I.𝒰, z j i ∈ N i := by
    obtain ⟨Q, n, s, q, hn, fix⟩ := S.proj
    filter_upwards [e, L.indep, hn.int_ne] with i e ind ne
    refine S.saturated i (Int.cast_ne_zero.2 ne) ?_
    rw [Int.cast_smul_eq_zsmul, ext (b := Q i (z j i)) (a := n i • z j i) fun y => ?_]
    · exact q.mem _ _
    have pq : P i (n i • y) = P i (Q i y) := ext fun w => by
      rw [p.symm, p.symm, q.symm, fix i _ (p.mem i w), smul_mul_assoc, mul_smul_comm]
    rw [q.symm, T.comm (z j i), smul_mul_assoc, ← mul_smul_comm, T.comm]
    exact (Fintype.linearIndependent_iffₛ.1 ind _ _ ((e (Q i y)).symm.trans (pq ▸ e (n i • y))) j).symm
  refine ⟨fun i => k * m i, z, by simpa only [add_zero] using (Index.intSize_const hk).int_mul hm,
    fun j => ⟨mem j, L.spread S A (mem j) (((t (fun i => (U i).conj (σ i) (z j i)) (b - τ j)).out 4 1).1 ?_)⟩, e⟩
  refine (((hl j).zsmul (m := fun _ => k) (isLattice S.weight.small A _) (Fibre.isLattice_β _) (.const _)).of_eq <|
    A.mem.mono fun i b => LinearMap.ext fun y => ?_).mono (by simp)
  rw [← (U i).conj_conj_inv b y, formAt_apply, ← (U i).conj_map_mul b, (U i).tr_conj T b, hz]
  rfl

theorem le (j) : τ j ≤ c := by
  obtain ⟨P, p, onto⟩ := S.av
  obtain ⟨m, z, hm, hz, e⟩ := L.duals S p
  by_contra! lt
  obtain ⟨σ, ω, A, -⟩ := S.exists_place (P := fun _ _ => True) (Eventually.of_forall fun _ _ _ => trivial)
  obtain ⟨y, hy⟩ := I.skolem ((L.mem j).mono fun i => onto i _)
  have n := (((hz j).2 A (.const 1)).null (isLattice S.weight.small A _) (by linarith)).map fun i =>
    tr ∘ₗ .mulLeft _ (y i) ∘ₗ (U i).conj (σ i)⁻¹
  obtain ⟨i, a, b⟩ := (hm.int_ne.and <| int_null (w := fun _ => 0) hm.int_sizeLE.moderate (.const _) <| n.congr <| by
    filter_upwards [e, hy, A.mem, L.indep] with i e hy b ind
    simp only [LinearMap.comp_apply, (U i).conj_inv_conj b]
    simpa using Fintype.linearIndependent_iffₛ.1 ind _ (Pi.single j (m i))
      ((e (y i)).symm.trans (by simp [hy, Pi.single_apply, Int.cast_smul_eq_zsmul])) j).exists
  exact a b

theorem symm : ∀ᶠ i in I.𝒰, (G i)ᵀ = G i := by
  have h (j k) : ∀ᶠ i in I.𝒰, G i k j = G i j k := int_null (L.size k j).moderate (L.size j k).moderate <|
    ((L.gram.null j k).sub (L.gram.null k j)).congr <| S.weight.adjoint.mono fun i e => by
      rw [e, S.weight.small.comm]; ring
  exact (eventually_all.2 fun j => eventually_all.2 (h j)).mono fun _ => Matrix.ext

theorem norm_eq {q n : I → ℤ} (hy : ∀ᶠ i in I.𝒰, y i ∈ N i) (h : IsVectorAtAnchoredPlaces W U v y a) (hq : I.Moderate fun i => q i)
    (hn : I.Negligible fun i => n i) (e : I.Null ℤ_[ℓ] fun i => n i * tr (d (y i) * y i) - q i) :
    ∃ (m : I → ℤ) (u : κ → I → ℤ), I.IntSize m 0 ∧ (∀ j, I.SizeLE (fun i => u j i) (a - τ j)) ∧
      (I.Null ℤ_[ℓ] fun i => m i • y i - ∑ j, u j i • x j i) ∧
      ∀ᶠ i in I.𝒰, q i * (m i * m i) = n i * (u · i) ⬝ᵥ G i *ᵥ (u · i) := by
  obtain ⟨m, u, hm, hu, k⟩ := L.exists_coords S hy h
  refine ⟨m, u, hm, hu, k, int_null ?_ ?_ <|
    (((null_form L.gram k k).zsmul n).sub ((e.zsmul m).zsmul m)).of_eq fun i => ?_⟩
  · exact_mod_cast hq.mul (hm.int_sizeLE.moderate.mul hm.int_sizeLE.moderate)
  · exact_mod_cast hn.moderate.mul (sizeLE_form L.size hu hu).moderate
  · simp only [map_zsmul, smul_mul_smul_comm]
    simp only [zsmul_eq_mul]; push_cast; ring

variable (pos : ∀ᶠ i in I.𝒰, Nonneg (G i)) {q n : I → ℤ} (hy : ∀ᶠ i in I.𝒰, y i ∈ N i) (h : IsVectorAtAnchoredPlaces W U v y a)
  (hn : I.Negligible fun i => n i) (n0 : ∀ᶠ i in I.𝒰, 0 < n i) (e : I.Null ℤ_[ℓ] fun i => n i * tr (d (y i) * y i) - q i)
include pos hy h hn n0 e

theorem positive (hq : I.Moderate fun i => q i) : I.Null ℤ_[ℓ] y ∨ ∀ᶠ i in I.𝒰, 0 < q i := by
  obtain ⟨m, u, hm, -, k, e⟩ := L.norm_eq S hy h hq hn e
  refine (I.𝒰.em fun i => (u · i) = 0).imp (fun z => .of_zsmul (k.congr (z.mono fun i z => ?_)) hm) fun z => ?_
  · filter_upwards [z, e, pos, L.symm S, L.gram.det, n0] with i z e p s d n
    exact pos_of_mul_pos_left (e ▸ mul_pos n (p.pos s d z)) (mul_self_nonneg (m i))
  · simp [show ∀ j, u j i = 0 from congrFun z]

theorem short (hq : I.SizeLE (fun i => q i) b) : IsVectorAtAnchoredPlaces W U v y (b / 2) := by
  obtain ⟨m, u, hm, hu, k, e⟩ := L.norm_eq S hy h hq.moderate hn e
  refine L.isVectorAtAnchoredPlaces_of_null S hm (fun j => ?_) k
  have uu : I.SizeLE (fun i => ((u · i) ⬝ᵥ G i *ᵥ (u · i) : ℤ)) b := by
    refine (hq.mul_negligible (Index.Negligible.mul hm.int_sizeLE hm.int_sizeLE)).of_le ?_
    filter_upwards [e, pos, n0] with i e p n
    exact_mod_cast (abs_of_nonneg (p.int _)).trans_le (e ▸ le_mul_of_one_le_left (p.int _) n)
  obtain ⟨P, t, s, p, ht, fix⟩ := S.proj
  obtain ⟨m₁, z, h₁, hz, e⟩ := L.duals S p
  obtain ⟨m₂, w, h₂, hw, k⟩ := L.exists_coords S ((hz j).1.mono fun i => S.d_mem i _) (S.vect_apply_d (hz j).2)
  have big := h₂.int_mul (h₁.int_mul ht)
  have wu : ∀ᶠ i in I.𝒰, u j i * (m₂ i * (m₁ i * t i)) = (w · i) ⬝ᵥ G i *ᵥ (u · i) := by
    refine int_null (by exact_mod_cast (hu j).moderate.mul big.int_sizeLE.moderate) (sizeLE_form L.size hw hu).moderate <|
      (null_form (w := u) L.gram k (Index.Null.zero.of_eq fun i => (sub_self _).symm)).congr ?_
    filter_upwards [e, L.indep, eventually_all.2 L.mem] with i e ind mem
    have := Fintype.linearIndependent_iffₛ.1 ind _ (fun j => (m₁ i * (t i * u j i) : ℤ))
      ((e (∑ j, u j i • x j i)).symm.trans <| by
        rw [fix i _ (sum_mem fun j _ => zsmul_mem (mem j) _)]
        simp only [Int.cast_smul_eq_zsmul, Finset.smul_sum, mul_smul]) j
    rw [map_zsmul, S.d_d, smul_mul_assoc, map_zsmul, S.weight.small.comm, this, zsmul_eq_mul]
    push_cast; ring
  have cs : I.SizeLE (fun i => ((w · i) ⬝ᵥ G i *ᵥ (u · i) : ℤ)) (s - τ j + b / 2) := fun r hr => by
    filter_upwards [(sizeLE_form L.size hw hw).mul uu (2 * r) (by linarith), pos, L.symm S] with i l p s
    refine abs_le_of_sq_le_sq (le_trans (by exact_mod_cast p.sq_le s _ _) ((le_of_abs_le l).trans_eq ?_)) (Real.exp_pos _).le
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  refine ((cs.abs.mul big.inv.sizeLE).of_le ?_).mono (by linarith)
  filter_upwards [wu, big.pos] with i e p
  rw [← e, Int.cast_mul (u j i), abs_mul, mul_inv_cancel_right₀ p.ne']

end Lattice

def naturals : Index := .ofFilter atTop (fun n : ℕ => n + 1) (by simp)
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem Lattice.nonneg_const {U : GalRep ℤ_[ℓ] E} {v : AlgebraicPrime} (L : Lattice W (fun _ => U) (fun _ => v) tr d N x τ G)
    (S : Setting W (fun _ => U) (fun _ => v) tr d N 0) (p : PositiveAt W tr d U v) : ∀ᶠ i in I.𝒰, Nonneg (G i) := by
  refine (I.𝒰.em _).resolve_right fun n => ?_
  obtain ⟨u, hu⟩ := I.skolem (((L.symm S).and (L.gram.det.and n)).mono fun i h => exists_neg h.1 h.2.1 h.2.2)
  have g (j k) : I.Negligible fun i => G i j k := (L.size j k).mono (add_nonpos (L.le S j) (L.le S k))
  have s (j) : I.Negligible fun i => u i j := (negligible_reach g).of_le (hu.mono fun i h => h.2 j)
  have z : I.Null ℤ_[ℓ] fun i => ∑ j, u i j • x j i - ∑ j, u i j • x j i := Index.Null.zero.of_eq (by simp)
  obtain ⟨i, a, b⟩ := (hu.and <| p I _ _
    ((eventually_all.2 L.mem).mono fun i m => S.commute i _ (sum_mem fun j _ => zsmul_mem (m j) _))
    (L.isVectorAtAnchoredPlaces_of_null S (u := fun j i => u i j) (Index.intSize_const one_ne_zero) (fun j => (s j).mono (by linarith [L.le S j]))
      (by simpa only [one_smul] using z))
    ((sizeLE_form (τ := 0) (a := 0) (b := 0) (u := fun j i => u i j) (w := fun j i => u i j) (by simpa using g)
      (by simpa using s) (by simpa using s)).mono (by simp)) (null_form L.gram z z)).exists
  exact a.1.not_ge b

theorem Lattice.nonneg {A : Type} {U : A → GalRep ℤ_[ℓ] E} {v : A → AlgebraicPrime} {N : A → Submodule ℤ_[ℓ] E} {K : ℝ} (hK : 0 ≤ K)
    (S : ∀ (I : Index) (a : I → A) (b), I.HasSize (fun i => (v (a i)).p) b →
      Setting W (fun i => U (a i)) (fun i => v (a i)) tr d (fun i => N (a i)) (K * b))
    (prime : ∀ a, (v a).p.Prime) (p : ∀ a, PositiveAt W tr d (U a) (v a)) {a : I → A}
    (ha : I.HasSize (fun i => (v (a i)).p) 1) : ∃ (n : ℕ) (x : Fin n → I → E) (τ G : _),
      Lattice W (fun i => U (a i)) (fun i => v (a i)) tr d (fun i => N (a i)) x τ G ∧ ∀ᶠ i in I.𝒰, Nonneg (G i) := by
  have S₁ := S I a 1 ha
  obtain ⟨r, h⟩ := S₁.exists_cuts
  obtain ⟨B, f, g, hg, h⟩ : ∃ (B : Type) (f : B → A) (g : B → E →ₗ[ℤ_[ℓ]] Fin r → ℤ_[ℓ]),
      (∀ b, Cuts (N (f b)) (g b)) ∧ ∀ᶠ i in I.𝒰, ∃ b, f b = a i :=
    ⟨{p : A × (E →ₗ[ℤ_[ℓ]] Fin r → ℤ_[ℓ]) // Cuts (N p.1) p.2}, (·.1.1), (·.1.2), (·.2),
      h.mono fun i ⟨g, h⟩ => ⟨⟨(a i, g), h⟩, rfl⟩⟩
  have : Nonempty B := h.exists.choose_spec.nonempty
  obtain ⟨b, hb⟩ := I.skolem h
  obtain ⟨G₀, iso⟩ := HeightedPlaceSystem.HasSpeed.form (W := W) (κ := Fin (Module.finrank ℤ_[ℓ] E - r)) (fun b => U (f b))
    (fun b => v (f b)) g tr (fun _ => d) (∑ _j : Fin (Module.finrank ℤ_[ℓ] E - r), K) fun I b h => by
      obtain ⟨s, -, hs⟩ := h.moderate.exists_hasSize (.of_forall fun i => Nat.one_le_cast.2 (prime _).pos)
      have S := S I (fun i => f (b i)) s hs
      have c : ∀ᶠ i in I.𝒰, Cuts (N (f (b i))) (g (b i)) := .of_forall fun _ => hg _
      obtain ⟨x, τ, F⟩ := S.fixed c
      obtain ⟨_, _, L⟩ := S.lattice c F
      exact ⟨S.isForm c, x, τ, F, Finset.sum_le_sum fun j _ => (L.le S j).trans (mul_le_of_le_one_right hK (hs.sizeLE_iff.1 h))⟩
  have pos (b : B) : Nonneg (G₀ b) := by
    have S := S naturals (fun _ => f b) 0 (.const (Nat.cast_pos.2 (prime _).pos))
    rw [mul_zero] at S
    have c : ∀ᶠ _ : naturals in naturals.𝒰, Cuts (N (f b)) (g b) := .of_forall fun _ => hg _
    obtain ⟨_, τ, F⟩ := S.fixed c
    obtain ⟨x, G, L⟩ := S.lattice c F
    obtain ⟨σ, ω, An, -⟩ := S.exists_place (P := fun _ _ => True) (Eventually.of_forall fun _ _ _ => trivial)
    obtain ⟨i, h, k⟩ := ((L.nonneg_const S (p _)).and <| iso naturals (fun _ => b) σ ω _ x G
      ((Index.SizeLE.const _).mono zero_le_one) An (.const 1)
      (fun j => Index.Null.zero.congr ((L.mem j).mono fun i m => (((hg b).ker _).2 m).symm))
      (fun j => ⟨_, L.vec j An (.const 1)⟩) L.gram).exists
    exact (nonneg_congr k).1 h
  have c : ∀ᶠ i in I.𝒰, Cuts (N (a i)) (g (b i)) := hb.mono fun _ e => e ▸ hg _
  obtain ⟨_, τ, F⟩ := S₁.fixed c
  obtain ⟨x, G, L⟩ := S₁.lattice c F
  obtain ⟨σ, ω, An, -⟩ := S₁.exists_place (P := fun _ _ => True) (Eventually.of_forall fun _ _ _ => trivial)
  have size : I.SizeLE (fun i => (v (f (b i))).p) 1 := ha.sizeLE.congr (hb.mono fun i e => by rw [e])
  refine ⟨_, x, τ, G, L, (iso I b σ ω _ x G size ?_ (.const 1)
    (fun j => Index.Null.zero.congr ((c.and (L.mem j)).mono fun i m => ((m.1.ker _).2 m.2).symm))
    (fun j => ⟨τ j, ?_⟩) L.gram).mono fun i k => (nonneg_congr k).2 (pos _)⟩
  · have m {P : I → A → Prop} (h : ∀ᶠ i in I.𝒰, P i (a i)) : ∀ᶠ i in I.𝒰, P i (f (b i)) :=
      (hb.and h).mono fun _ h => h.1 ▸ h.2
    exact ⟨⟨.of_forall fun _ => prime _, m (P := fun _ a => (v a).p ∉ (U a).S) An.notMem, size.moderate⟩,
      m (P := fun _ a => (v a).frob ∈ (U a).G) An.frob, m (P := fun i a => σ i ∈ (U a).G) An.mem,
      m (P := fun i a => W.pri (ω i) = σ i • v a) An.pri⟩
  · have e : Equal (W.fibre I ω fun _ => 1) (Z W (fun i => U (a i)) 1) (Z W (fun i => U (f (b i))) 1) :=
      fun n t _ _ ε hε => .of_forall fun c => hb.mono fun i e => by simp only [Z, e, dist_self]; positivity
    exact Fibre.Vec.of_eq ((Equal.refl _).congr e (L.vec j An (.const 1))) (hb.mono fun i e => by simp only [e])

end ShtukaTheory.Abelian.Fixed
