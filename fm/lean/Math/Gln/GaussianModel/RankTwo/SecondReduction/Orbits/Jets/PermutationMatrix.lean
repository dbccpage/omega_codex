import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.WidthIndependence
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.SmallOrderOperators

noncomputable section
namespace RankTwoForms.Planes.Acts
open GaussianFoundations Maass Filter Polynomial Integers
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {Q Z : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} {μ : Type} [Finite μ]

def WidensRight (𝒜 : Acts Z R L) (ℬ : Acts (Q.mul Z) R L) : Prop :=
  ∀ a, Entries R a → (ℬ.act fun i => ((1 : Matrix (Fin (Q i)) (Fin (Q i)) Qbar) ⊗ₖ a i).reindex finProdFinEquiv finProdFinEquiv) = 𝒜.act a

variable {𝒜 : Acts Q R L} {𝒜' : Acts Z R L} (ℬ : Acts (Q.mul Z) R L) (e : ∀ i, Nat.card μ * Q i = Z i)

def exchange (i) : Equiv.Perm (Fin (Nat.card μ * Q i) × Fin (Z i)) := (Equiv.prodComm ..).trans ((finCongr (e i).symm).prodCongr (finCongr (e i)))

def swap : L.Map μ μ := ℬ.op ((Space.monomials Q μ).widen Z) ((Space.monomials Q μ).widen Z) fun i => Matrix.submatrix 1 (exchange e i) (Equiv.refl _)

variable {ℬ} [PolyClosed R] [Q.Linear] [Ranked L] (w : 𝒜.Widens ℬ)

variable (𝒜) in
theorem op_monomials_one : 𝒜.op (.monomials Q μ) (.monomials Q μ) (fun _ => 1) = 1 := by
  rw [← 𝒜.oper_id, oper]; congr 1; ext; simp [operMatrix, Matrix.one_apply, Fin.ext_iff]

include w

theorem Widens.swap_swap : Function.Involutive (ℬ.swap e) := fun x => by
  rw [swap, ℬ.op_op _ _ _ (Entries.one.submatrix ..) (Entries.one.submatrix ..)]
  refine Eq.trans ?_ (DFunLike.congr_fun ((w.op_eq _ _ .one).symm.trans 𝒜.op_monomials_one) x)
  congr 2; funext i
  rw [Matrix.one_submatrix_mul, Matrix.one_kronecker_one]; rfl

variable (w' : 𝒜'.WidensRight ℬ)
include w'

theorem Widens.op_right {b} (h : Entries R b) (x k) :
    ℬ.op ((Space.monomials Q μ).widen Z) ((Space.monomials Q μ).widen Z) (fun i => 1 ⊗ₖ b i) x k = 𝒜'.act b (fun _ => x k) () := by
  have := Fintype.ofFinite μ
  refine Eq.trans ?_ congr($(𝒜.op_monomials_one) (fun k => 𝒜'.act b (fun _ => x k) ()) k)
  simp only [op_apply, Space.part_widen]
  refine Finset.sum_congr rfl fun l _ => ?_
  have p := (Entries.one (P := R)).part (.monomials Q μ) (.monomials Q μ) k l
  have m := ℬ.act_mul ((p.kronecker (.one (P := R)) fun _ _ => RingClosed.mul).submatrix (fun _ => finProdFinEquiv.symm) fun _ => finProdFinEquiv.symm)
    (((Entries.one (P := R)).kronecker h fun _ _ => RingClosed.mul).submatrix (fun _ => finProdFinEquiv.symm) fun _ => finProdFinEquiv.symm)
  refine Eq.trans ?_ congr($(m.trans congr($(w _ p) * $(w' _ h))) (fun _ => x l) ())
  refine congrArg (ℬ.act · _ ()) (funext fun i => ?_)
  refine Eq.trans ?_ (Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _).symm
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl

theorem Widens.match_swap [Z.Linear] (k : μ) (y) : letI σ := (Lin.Map.ofMat (.pull fun _ : Unit => k)).comp (ℬ.swap e); Orbits.Match 𝒜 𝒜' σ y (σ y) := by
  intro T o; funext _
  simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app]
  rw [oper, oper, w.op_eq _ _ o.block, 𝒜'.op_eq_act _ (fun i u => u.cast (by simp)) (fun _ _ => monomials_emb ..) o.block,
    ← w.op_right w' (o.block.submatrix ..), swap, ℬ.op_op _ _ _ (Entries.one.submatrix ..) (o.block.kronecker .one fun _ _ => RingClosed.mul),
    ℬ.op_op _ _ _ ((Entries.one (P := R)).kronecker (o.block.submatrix ..) fun _ _ => RingClosed.mul) (Entries.one.submatrix ..)]
  refine congrArg (ℬ.op _ _ · y k) (funext fun i => ?_)
  rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]; ext; simp [exchange, operMatrix, Matrix.one_apply, Fin.ext_iff]

omit [Q.Linear] [Ranked L] in
theorem Widens.scalar {d} (h : R d) : (𝒜'.act fun i => d i • 1) = 𝒜.act fun i => d i • 1 := by
  rw [← w _ (.scalar h), ← w' _ (.scalar h)]; simp only [Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem Widens.match_unit [Z.Linear] (e : ∀ i, Nat.card Unit * Q i = Z i) (y) :
    Orbits.Match 𝒜 𝒜' (ℬ.swap e) y (ℬ.swap e y) ∧ Orbits.Match 𝒜' 𝒜 (ℬ.swap e) y (ℬ.swap e y) := by
  have h y : Orbits.Match 𝒜 𝒜' (ℬ.swap e) y (ℬ.swap e y) := fun _ o => by simpa using! w.match_swap e w' () y o
  exact ⟨h y, fun _ o => (w.swap_swap e).injective (by rw [h _ o, w.swap_swap, w.swap_swap])⟩

end RankTwoForms.Planes.Acts

namespace RankTwoForms.Integers.Orbits
open GaussianFoundations Maass Planes
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {Q Z : Width τ} {R : (τ → Qbar) → Prop} {α μ : Type} [Finite μ] {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {𝒜' : Ordinary Z R K}
  {ℬ : Ordinary (Q.mul Z) R K} [PolyClosed R]

theorem Ordinary.widensRight_res (w : 𝒜'.WidensRight ℬ.toActs) : 𝒜'.res.WidensRight ℬ.res := fun a h => Lin.Map.graph_injective <| by
  rw [← 𝒜'.red_act h, ← w a h]; exact (ℬ.red_act (((Entries.one (P := R)).kronecker h fun _ _ => RingClosed.mul).submatrix ..)).symm

theorem Row.HasJets.image_swap [Q.Linear] [Z.Linear] [Infinite α] {x : Row α 𝒜} {x' : Row α 𝒜'} {A σ} (j : x.HasJets A σ) (j' : x'.HasJets A σ) (pt : x.pt = x'.pt)
    (e : ∀ i, Nat.card μ * Q i = Z i) (w : 𝒜.Widens ℬ.toActs) (w' : 𝒜'.WidensRight ℬ.toActs) (o : ∀ k, On ℬ.sitesᶜ (A k)) :
    (ℬ.res.swap e).image (x.jets μ A (Nat.card μ)) = (x'.jets Unit A 1).pow μ := by
  refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun y h => Lin.Map.mem_preimage.2 (Lin.Sub.mem_pow.2 fun k => ?_)) ?_
  · refine j.image_le pt e (HasValue.comp (x := (ValuedField.red (K := K)).toSpec) (.ofMat _) (ℬ.red_op _ _ (Entries.one.submatrix ..))) (w.match_swap e w' k)
      ((Ordinary.widens_res w).match_swap e (Ordinary.widensRight_res w') k) (fun l y h => ?_) j' (Lin.Map.mem_image.2 ⟨y, h, by simp [Acts.swap]⟩)
    simpa [Acts.swap] using Lin.Sub.mem_pow.1 (ℬ.op_mem_pow _ _ (Entries.one.submatrix ..) (ℬ.stable (o l)) h) k
  · rw [Lin.Map.rk_image_eq _ _ ((Ordinary.widens_res w).swap_swap e).injective, j.rk_jets (Nat.cast_nonneg _) le_rfl, rk_pow, j'.rk_jets zero_le_one (by simp)]
    simp [mul_sub, mul_comm]

end RankTwoForms.Integers.Orbits
