import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Module
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Ideal

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Filter Function

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Ψ : σ → ((Fin 3 → Hs) → Cl) → (Fin 3 → Hs) → Cl}
  {p : Hs} {δ : Dˣ} {η : ℝ} {𝕜 : Coef}

namespace IsNode
variable (h : IsNode p δ η Ψ) (L : Cuts K (Fin 4 → Hs) (Fin 4 → G))
include h

theorem lift_mul : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f (g : (Fin 4 → Hs) → Cl), IsFn 𝕜 f → (∀ z y y', g ![z 0, y, y', z 3] = g z) →
    lift (Ψ i) (g * f) = g * lift (Ψ i) f := by
  obtain ⟨⟨r, e⟩, _, l⟩ := And.intro h.formula (isOper_lift h.isOper).linear
  filter_upwards [l] with i l 𝕜 f g k m
  ext z
  exact .trans (by simp [lift_apply, e, m, Fin.init]) (apply_const_mul (P := fun _ => Fin 4 → Hs) (a := ()) l k (g z) z)

theorem along_eq_zero {a φ} (k : IsGraph 𝕜 a φ) (e : ∀ v z y y', (k.eqn v).1 ![z 0, y, y', z 3] = (k.eqn v).1 z) {r s} (m : L.along a φ r s = 0) :
    L.along a φ r (L.app (fun i => lift (Ψ i)) s) = 0 := by
  have o := isOper_lift h.isOper
  have t := isOper_taylorAlong (.expo (σ := σ) r) (a := a) k.isFn
  suffices L.along a φ r * L.app (fun i => lift (Ψ i)) = L.along a φ r * L.app (fun i => lift (Ψ i)) * L.along a φ r by
    simpa [m] using congr($this s)
  rw [Cuts.along, ← Jets.app_comp t o, ← Jets.app_comp (t.comp o) t]
  refine Jets.app_congr (t.comp o) ((t.comp o).comp t) ?_
  obtain ⟨F, l, lin, -⟩ := ((eventually_ge_atTop 𝕜).and o.eventually).exists
  have q : IsGraph F a φ := ⟨k.isFn.mono l, k.indep⟩
  filter_upwards [lin, h.lift_mul] with i lin mul f n
  let Φ : Fn F (Fin 4 → Hs) →+ Fn F (Fin 4 → Hs) :=
    .mk' (fun f => ⟨lift (Ψ i) f, mem_Fn.2 (lin.isFn (mem_Fn.1 f.2))⟩) fun f g => Subtype.ext (lin.add (mem_Fn.1 f.2) (mem_Fn.1 g.2))
  have := q.map_mem_mul Φ (fun v f => Subtype.ext (mul _ _ _ (mem_Fn.1 f.2) (e v))) (I := ⊤) (J := ⊤) (by simp)
    ((Ideal.mul_top _).ge (q.sub_tay_mem (expo r i) ⟨f, mem_Fn.2 (n.mono bot_le)⟩))
  rw [Ideal.mul_top, ← q.tay_eq_zero, map_sub, map_sub, sub_eq_zero] at this
  exact congrArg Subtype.val this

theorem mul_along_one : (L.app fun i => lift (Ψ i)) * L.along 1 (fun _ => unitMat δ • p) η = L.app fun i => lift (Ψ i) := by
  have o := isOper_lift h.isOper
  have t := isOper_taylorPoly (.expo (σ := σ) η) (unitMat δ • p)
  have c := o.comp (t.onFactor (P := fun _ => Hs) (a := 1))
  obtain ⟨r, e⟩ := h.formula
  refine (Jets.app_comp o (t.onFactor (P := fun _ => Hs) (a := 1))).symm.trans (Jets.app_congr c o ((c.ext_outer o ?_).mono fun _ h => h ⊥))
  have k {𝕜} {f : Fin 4 → Hs → Cl} (a : IsFn 𝕜 (f 1)) (b : IsFn ⊥ (f 2)) (n x x' w w' d e) :
      jetOf n x (fun y => jetOf n x' (fun y' => outer f ![w, y, y', w']) e) d = f 0 w * f 3 w' * jetOf n x' (f 2) e * jetOf n x (f 1) d := by
    have (y y' : Hs) : outer f ![w, y, y', w'] = f 0 w * f 3 w' * f 1 y * f 2 y' := by simp [outer, Fin.prod_univ_four]; ring
    simp only [this, jetOf_const_mul _ b, Pi.smul_apply, smul_eq_mul]
    simp only [mul_right_comm _ (f 1 _), jetOf_const_mul _ a, Pi.smul_apply, smul_eq_mul]
  filter_upwards [t.onFactor_outer (P := fun _ : Fin 4 => Hs) (a := 1)] with i u f m
  obtain ⟨F, n⟩ := exists_isFn_taylorPoly (expo η i) (unitMat δ • p) (f 1)
  ext z
  simp only [u _ f (m 1), lift_apply, e]
  simp [k (m 1) (m 2), k (f := update f 1 (taylorPoly (expo η i) (unitMat δ • p) (f 1))) n (m 2)]

theorem mul_along_two : (L.app fun i => lift (Ψ i)) * L.along 2 (fun z => unitMat δ • z 0) η = L.app fun i => lift (Ψ i) := by
  obtain ⟨r, e⟩ := h.formula
  rw [Cuts.along, ← Jets.app_comp (isOper_lift h.isOper) (by ordinary)]
  have w (a b c d y : Hs) : update ![a, b, c, d] 2 y = ![a, b, y, d] := by funext b; fin_cases b <;> rfl
  congr 1; ext; simp [lift_apply, e, taylorAlong, w]

theorem acts (T : DisjointFramings K (Fin 4)) : T.IsNode p δ η (T.label.app fun i => lift (Ψ i)) where
  commute Y := Cuts.commute_only_app Y (isOper_lift h.isOper)
  passive k := k.app_mem h.isOper
  one m := by rw [← h.mul_along_one, Module.End.mul_apply, m, map_zero]
  two m := by rw [← h.mul_along_two, Module.End.mul_apply, m, map_zero]
  root {y _ _} := let ⟨_, m⟩ := (Coef.eventually_has y).exists; h.along_eq_zero _ ⟨isFn_point m, fun _ _ => rfl⟩ fun _ _ _ _ => rfl
  graph := h.along_eq_zero (𝕜 := ⊥) _ ⟨by is_fn, fun _ _ => rfl⟩ fun _ _ _ _ => rfl

end IsNode
end SteinbergRankThree.Rotations
