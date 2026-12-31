import Gln.GaussianModel.Varieties.Heart.Sheaf.ComplexMapSubspace
import Gln.GaussianModel.Varieties.Heart.Translation.BoundedFormulas

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule MulOpposite GaussianFoundations.Laurent Marked
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α β γ : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype γ] {n : ℕ} [NeZero n] {c c' g : X.G}

variable (X n) in
def condIdeal : Option S.Spot → Ideal X.A | none => ⊥ | some p => ball X (p.1 · |>.1) (orders (S.units n) p)

instance (p) : X.Homog (condIdeal X n p) := by cases p <;> unfold condIdeal <;> infer_instance

variable (X n) in
structure Ripe (g : X.G) : Prop where
  free : e.GoodFrom X.O g
  good (p) : e.GoodFrom (X.O.quot (condIdeal X n p)) g
  sat (p : S.Spot) (a) : a - g ∈ e.cone → ∀ f ∈ X.deg a, f ∈ markIdeal X (S.units n) p ↔ f ∈ condIdeal X n p

theorem Ripe.mem (h : Ripe X n g) (p : S.Spot) {a} (l : a - g ∈ e.cone) {f} (m : f ∈ forms X R a) : f ∈ (markIdeal X (S.units n) p).baseChange R ↔ f ∈ widen R (condIdeal X n p) := by
  simp only [mem_baseChange]; exact forall_congr' fun φ => h.sat p a l _ (mem_baseChange.1 m φ)

variable (R n) in
def Points (p : γ → Option S.Spot) (c : X.G) : X.Rep R := .pi fun k => (Times R (X.O.quot (condIdeal X n (p k)))).twist (- -c)

namespace Points
variable (p : γ → Option S.Spot)

def row (c : X.G) : (∀ k, R ⊗[Qbar] X.O.quot (condIdeal X n (p k))) ≃ₗ[R] Points R n p c :=
  { AddEquiv.piCongrRight fun _ => (coefs R _).toAddEquiv with map_smul' c v := funext fun i => (coefs R _).map_smul c (v i) }

def proj (c : X.G) : Free R γ c ⟶ Points R n p c :=
  Variety.Rep.piLift fun k => Variety.Rep.piProj _ k ≫ Variety.Rep.twistMap (Mod.timesMap (X.O.toQuot _) .id) _

theorem proj_row (v : γ → Forms X R) : proj (n := n) p c (Heart.row c v) = row p c fun k => ((condIdeal X n (p k)).restrictScalars Qbar).mkQ.lTensor R (v k) :=
  funext fun k => show Mod.timesMap (X.O.toQuot _) (.id : R →ₗ[R] R) (coefs R X.O (v k)) = coefs R (X.O.quot (condIdeal X n (p k)))
    (((condIdeal X n (p k)).restrictScalars Qbar).mkQ.lTensor R (v k)) from (v k).inductionOn (fun _ _ => rfl) fun _ _ p q => by rw [map_add, map_add, map_add, p, q]; exact (map_add ..).symm

theorem proj_eq_zero (v : γ → Forms X R) : proj (n := n) p c (Heart.row c v) = 0 ↔ ∀ k, v k ∈ widen R (condIdeal X n (p k)) := by
  rw [proj_row, LinearEquiv.map_eq_zero_iff, funext_iff]
  exact forall_congr' fun k => SetLike.ext_iff.1 (lTensor_mkQ R _) _

instance : Module.Projective R (Points R n p c) := .of_equiv' (DFinsupp.linearEquivFunOnFintype.trans (row p c))

theorem onto (g : X.G) : Function.Surjective ((proj (R := R) (n := n) p c).part g) := Variety.Rep.part_surjective (g := g) <| (row p c).surjective.forall.2 fun w => by
  choose v h using fun k => LinearMap.lTensor_surjective R ((condIdeal X n (p k)).restrictScalars Qbar).mkQ_surjective (w k)
  exact ⟨_, (proj_row p v).trans (congrArg _ (funext h))⟩

instance : Module.Finite R ((Points R n p c).Part g) := .of_surjective _ (onto p g)

theorem fin : isFin _ ((Cx.of X R).obj (Points R n p c)) := Cx.isFin_of (.pi fun _ => (Variety.Rep.isSheaf_times R .of_finite).twist _)

end Points

theorem good_free' (h : e.GoodFrom X.O g) {b} (l : b + c - g ∈ e.cone) : e.GoodFrom (Free R α c).toMod b := fun v =>
  good_free (h.at (by convert add_mem l (e.mem_cone.2 ⟨v, rfl⟩) using 1; abel))

theorem Ripe.points (h : Ripe X n g) {b} (l : b + c - g ∈ e.cone) (p : γ → _) : e.GoodFrom (Points R n p c).toMod b := fun v => Mod.good_pi.2 fun _ =>
  Mod.good_twist.2 (Variety.Rep.Present.good ((h.good _).at (by convert add_mem l (e.mem_cone.2 ⟨v, rfl⟩) using 1; abel)) R)

variable (X) in
def constant (f : γ → β → R) : Matrix β γ (Forms X R) := .of fun b k => f k b ⊗ₜ 1

theorem maps_constant (f : γ → β → R) (c : X.G) : Maps (formed X R) c c (constant X f) := fun _ _ => forms_tmul _ (by simpa using X.one_mem)

variable (n) in
def conditions (W : γ → Option S.Spot × (β → R)) (c : X.G) : sheaf R β c ⟶ ⟨_, Points.fin (R := R) (n := n) (c := c) (W · |>.1)⟩ :=
  ObjectProperty.homMk ((Cx.of X R).map (strict _ (maps_constant (W · |>.2) c) ≫ Points.proj _ c))

theorem conditions_comp {W : Conds S.Spot R α} {T : Marked.Formula S.Spot R α} [Fintype W] [Fintype T.conds] (h : Prod.map id T.out.mulVec '' W ⊆ T.conds) :
    ∃ u, matrix _ (maps_constant T.out.transpose c) ≫ conditions n (Subtype.val : W → _) c = conditions n (Subtype.val : T.conds → _) c ≫ u := by
  let i (k : W) : T.conds := ⟨_, h ⟨k, k.2, rfl⟩⟩
  let u : Points R n (fun k : T.conds => k.1.1) c ⟶ Points R n (fun k : W => k.1.1) c := Variety.Rep.piLift fun k => Variety.Rep.piProj _ (i k)
  refine ⟨ObjectProperty.homMk ((Cx.of X R).map u), ObjectProperty.hom_ext _ (((Cx.of X R).map_comp ..).symm.trans (.trans (congrArg _ (row_ext fun v => ?_)) ((Cx.of X R).map_comp ..)))⟩
  change Points.proj _ c (strict _ _ (strict _ _ _)) = u (Points.proj _ c (strict _ _ _))
  rw [strict_row, strict_row, strict_row, Matrix.vecMul_vecMul, show constant X T.out.transpose * constant X (fun k : W => k.1.2) = constant X fun k => (i k).1.2 by
    ext; simp [constant, i, Matrix.mul_apply, Matrix.mulVec, dotProduct, TensorProduct.sum_tmul]]; rfl

theorem Ripe.sol_eq (h : Ripe X n g) {ε : R →ₐ[Qbar] R} (K : Kernel X ε) (L) {a} (l : K.b + a - g ∈ e.cone) (W : Conds S.Spot R β) : (K.markedOn L (S.units n) a).sol W =
    rows β ((K.probe L).deg a) ⊓ (Submodule.pi .univ fun k : W => rows _ (rows _ (widen R (condIdeal X n k.1.1)))).comap ((K.probe L).mat (constant X fun k : W => k.1.2)) := by
  ext v
  have form (k : W) : (K.probe L).mat (constant X fun k : W => k.1.2) v k = (K.markedOn L (S.units n) a).form k.1.2 v := by rw [Probe.mat_apply, form_apply]; rfl
  simp only [mem_sol, mem_inf, mem_comap, mem_pi (I := .univ (α := W)), mem_pi (I := .univ (α := β)), form, Set.mem_univ, true_imp_iff, Subtype.forall]
  refine and_congr_right fun m => forall₂_congr fun ⟨p, f⟩ _ => ?_
  obtain _ | p := p; simp [condIdeal, widen]
  refine forall₂_congr fun i t => forall₂_congr fun j _ => h.mem p ?_ (((K.markedOn L (S.units n) a).form_mem (f := f) m).1 i t j t)
  exact add_sub_right_comm (K.b + a) _ g ▸ add_mem l (step_mem (L.ht j))

namespace View
variable {w : View X R n} {a : ℤ} {E : FiniteComplexes X R} {f : E ⟶ sheaf R β c}

theorem yields_forms {M : X.Rep R} [Module.Projective R M] [∀ g, Module.Finite R (M.Part g)] (h : Fit n w.b a (Free R β c)) (k : Fit n w.b a M) (fin) {d : Free R β c ⟶ M}
    (x : (w.rank a).IsExact (C := ⟨_, fin⟩) f (ObjectProperty.homMk ((Cx.of X R).map d))) (m : Matrix β γ _) (I : γ → Ideal X.A)
    (ker : ∀ v, d (row c v) = 0 ↔ ∀ k, Matrix.vecMul v m k ∈ widen R (I k)) :
    w.Yields a f (rows β (w.probe.deg (w.degree a c)) ⊓ (Submodule.pi .univ fun k => rows _ (rows _ (widen R (I k)))).comap (w.probe.mat m)) := by
  refine yields_ker h k fin x fun v => and_congr_right' ?_
  rw [show (linear d ∘ₗ (row c).toLinearMap).ker = (Submodule.pi .univ fun k => widen R (I k)).comap (m.vecMulLinear.restrictScalars R) from Submodule.ext fun v => (ker v).trans (by simp),
    rise_comap (f' := (m.map (changeCoefficients (odd w.z.e) _)).vecMulLinear.restrictScalars R) ((isInduced_changeCoefficients ..).each _) ((isInduced_changeCoefficients ..).each _)
      fun _ => funext (by simp [Matrix.vecMul, dotProduct, changeCoefficients_mul]), rise_pi]
  simp [rise_baseChange, Probe.mat_apply, Matrix.vecMul, dotProduct, (w.z.kernel w.K).testObject_act]
  exact ⟨fun h _ _ _ _ => h _ _ _ _, fun h _ _ _ _ => h _ _ _ _⟩

theorem yields_matrix (h : Fit n w.b a (Free R β c)) (k : Fit n w.b a (Free R γ c')) {m : Matrix β γ _} {p : Maps _ c c' m} (x : (w.rank a).IsExact f (matrix m p)) :
    w.Yields a f (w.probe.ker m (w.degree a c)) := by
  simpa [widen] using yields_forms h k (sheaf R γ c').2 x m ⊥ (by simp [funext_iff, widen])

theorem yields_sol (h : Ripe X n g) (le : -(S.width + 3) ≤ w.K.tw 1) (l : (a - (2 * S.width + 5)) • (polar X n).deg + w.b + c - g ∈ e.cone) {W : Conds S.Spot R β} [Fintype W]
    (x : (w.rank a).IsExact f (conditions n (Subtype.val : W → _) c)) : w.Yields a f (((w.z.kernel w.K).markedOn w.L (S.units n) (w.degree a c)).sol W) := by
  rw [h.sol_eq]
  · refine yields_forms (good_free' h.1 l) (h.points l _) _ x _ _ fun v => ?_
    rw [← Points.proj_eq_zero (c := c), ← strict_row _ (maps_constant (fun k : W => k.1.2) c)]; rfl
  convert add_mem l (polar_mem (X := X) (n := n) (a := w.K.tw 1 + (2 * S.width + 5)) (by omega)) using 1; dsimp only [View.degree]; module

end View
end GaussianVarieties.Heart
