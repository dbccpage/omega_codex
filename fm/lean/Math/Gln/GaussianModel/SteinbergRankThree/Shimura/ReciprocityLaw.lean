import Gln.GaussianModel.SteinbergRankThree.Shimura.Action
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.Defs

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Half Filter Topology
open GaussianFoundations.Ideles (Idele ev)

variable [Datum] {Z : GaussianFoundations.Flow} {W : Weil Z} {M K Ω : Lin} [Tensor M] [Tensor K] [Tensor Ω] {φ : Z × Addrˣ} {y y' : CMPoint} {κ : Type} [Finite κ]
  {ρ : Action Z M} {j : SitedFieldEmbedding M K}

variable (W ρ j) in
def Weil.HasLines {σ : Scale} [Complete K] [AdicAction σ K] : Prop := ∀ x : Special, ∃ (𝕜 : Coef) (Q : Line.Embedding x.prime 𝕜.field) (m C 𝒰 : _),
  (∀ a, Q.pos a = x.eig a) ∧ Line.IsLine Q (adic K 𝕜) m C ∧ C.IsFull ∧ Line.Ample 𝒰 ∧
    ∀ z t, (W.artin x.emb).ActsAs z t → Line.Carries C 𝒰 (j.comp (ρ z)) (Real.exp (Z.pos z)) t

theorem Artin.ActsAs.exp_mul {x : Special} {A : Artin Z x.F} {z t} (h : A.ActsAs z t) :
    Real.exp (Z.pos z) * modulus (Units.map x.away.toMonoidHom t) = 1 := by
  obtain ⟨t, r, u, e⟩ := h
  have := x.modulus_idele t
  rw [u, mul_one, Ideles.inorm_eq_exp, ← A.pos_eq r] at this
  rw [show Units.map x.away.toMonoidHom _ = x.idele t from Units.ext (congrArg x.away e.symm)]
  simp [this, ← Real.exp_add]

theorem Weil.Moves.exists_unit {x : Special} {g : Gt} (m : W.Moves φ (g • x.point) y') : ∃ (g' : Gt) (t : Idele x.F),
    g' • x.point = y' ∧ (φ.1, (t : Ideles.Class x.F)) ∈ (W.artin x.emb).rel ∧ φ.2 * g' = g * x.idele t ∧ ‖ev x.prime t.1‖ = 1 := by
  obtain ⟨g', t, rfl, r, e⟩ := Weil.moves_iff.1 m
  have ne : ‖ev x.prime t⁻¹.1‖ ≠ 0 := norm_ne_zero_iff.2 (t⁻¹.isUnit.map _).ne_zero
  obtain ⟨a, n⟩ := (x.prime.denseRange_algebraMap x.F).exists_mem_open (IsUltrametricDist.isOpen_sphere 0 ne) ⟨ev x.prime t⁻¹.1, by simp⟩
  rw [mem_sphere_zero_iff_norm] at n
  lift a to x.Fˣ using isUnit_iff_ne_zero.2 (by rintro rfl; rw [map_zero, norm_zero] at n; exact ne n.symm)
  let δ := Units.map x.incl.toMonoidHom a
  let u : Idele x.F := Units.map (algebraMap x.F _).toMonoidHom a
  have one : (u : Ideles.Class x.F) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩
  refine ⟨g' * toGt δ, t * u, ?_, by rwa [QuotientGroup.mk_mul, one, mul_one], ?_, ?_⟩
  · rw [mul_smul, x.smul_point_eq_iff.2 ⟨δ, a.1.2, rfl⟩]
  · rw [Subgroup.coe_mul, ← mul_assoc, e, map_mul, mul_assoc]; congr 2; ext; simp [δ, u]
  · rw [Units.val_mul, map_mul, norm_mul, show ‖ev x.prime u.1‖ = _ from n, ← norm_mul, ← map_mul, t.mul_inv, _root_.map_one, norm_one]

variable (K κ) in
structure Scaled where
  toFun : ℝ → Addrˣ → Hs → K.Sub κ
  invariant (s δ g z) : toFun s (unitAddr δ * g) (unitMat δ • z) = toFun s g z
  continuous : Equicontinuous fun (y : Addrˣ × Hs) (x : ℝ × Addrˣ) => toFun x.1 (y.1 * x.2) y.2

namespace Scaled
instance : CoeFun (Scaled K κ) fun _ => ℝ → Addrˣ → Hs → K.Sub κ := ⟨toFun⟩

variable (f : Scaled K κ)

def cm (y : CMPoint) (a : ℝ × Addrˣ) : K.Sub κ :=
  y.liftOn (s := CMPoint.setoid) (fun y => f a.1 (y.1.1⁻¹ * a.2) y.2.pt) fun _ _ ⟨δ, g, x⟩ => by
    rw [← f.invariant _ δ, g, ← x]; simp [mul_assoc]

@[simp] theorem cm_point (g : Gt) (x : Special) (a) : f.cm (g • x.point) a = f a.1 (g.1⁻¹ * a.2) x.pt :=
  congrArg (fun g : Gt => f a.1 (g.1⁻¹ * a.2) x.pt) (mul_one g)

@[simps] def move (φ : Z × Addrˣ) (a : ℝ × Addrˣ) : ℝ × Addrˣ := (a.1 + Z.pos φ.1, φ.2⁻¹ * a.2)

variable (W ρ j) in
def IsRational : Prop := ∀ (x : Special) (s g), ∃ X, ∀ z t, (W.artin x.emb).ActsAs z t →
  j (ρ z X) = f (s + Z.pos z) ((Units.map x.away.toMonoidHom t)⁻¹ * g) x.pt

namespace IsRational
variable {f} (h : f.IsRational W ρ j)

include h in
theorem exists_val (y a) : ∃ X, ∀ φ y', W.Moves φ y y' → j (ρ φ.1 X) = f.cm y' (move φ a) := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  refine (h x a.1 (g.1⁻¹ * a.2)).imp fun X k φ y' m => ?_
  obtain ⟨g', t, rfl, r, e, u⟩ := m.exists_unit
  rw [k _ (Units.map (Away.proj _).toMonoidHom t) ⟨t, r, u, rfl⟩, cm_point, move_snd, ← mul_assoc, ← mul_assoc, ← mul_inv_rev, ← mul_inv_rev, e]
  rfl

def val (y : CMPoint) (a : ℝ × Addrˣ) : M.Sub κ := (h.exists_val y a).choose

@[simp] theorem map_val (y a) : j (h.val y a) = f.cm y a := by
  simpa [ρ.one_apply, move, val] using (h.exists_val y a).choose_spec (1, 1) y (by simpa using W.moves_one 1 y)

theorem act_val (m : W.Moves φ y y') (a) : ρ φ.1 (h.val y a) = h.val y' (move φ a) :=
  j.eq_iff.1 (((h.exists_val y a).choose_spec φ y' m).trans (h.map_val ..).symm)

end IsRational

omit [Datum] in
theorem rk_pi_inf_diagonal (X : Fin 2 → K.Sub κ) : rk (pi X ⊓ (⊤ : K.Sub κ).map (.pull Prod.snd)) = rk (X 0 ⊓ X 1) := by
  have : pi X ⊓ (⊤ : K.Sub κ).map (.pull Prod.snd) = (X 0 ⊓ X 1).map (.pull Prod.snd) := by
    ext x; constructor
    · rintro ⟨m, v, -, rfl⟩; exact ⟨v, by simpa using m, rfl⟩
    · rintro ⟨v, m, rfl⟩; exact ⟨by simpa using m, v, trivial, rfl⟩
  rw [this]
  exact rk_map_eq (fun v _ e => funext fun i => by simpa using congrFun e (0, i))

theorem exists_action [Complete M] [Complete Ω] {J : Type*} {f : J → Scaled K κ} (h : ∀ b, (f b).IsRational W ρ j) (i : SitedFieldEmbedding M Ω)
    {B : J × ℝ × Addrˣ → Ω.Sub κ} {l} (gen : Weil.IsGeneric l) (t : ∀ {n : ℕ} (p : Fin n → Equiv.Perm Site) (a : Fin n → J × ℝ × Addrˣ) (C),
      Tendsto (fun y => rk (pi (fun m => perm (p m) ((f (a m).1).cm y (a m).2)) ⊓ j C)) l (𝓝 (rk (pi (fun m => perm (p m) (B (a m))) ⊓ i C)))) :
    ∃ τ : PAction W.pairs (i.range.adjoin B), (∀ {ι : Type} [Finite ι] (φ) (X : M.Sub ι), τ φ (i X) = i (ρ φ.1.1 X)) ∧
      ∀ φ a, τ φ (B a) = B (a.1, move φ.1 a.2) := by
  let σ : PAction W.pairs i.range :=
    { toFun φ := i.transfer (i.comp (ρ φ.1.1))
      mem := by rintro _ _ φ _ ⟨X, -, rfl⟩; simp
      one_apply := by rintro _ _ _ ⟨X, -, rfl⟩; simp [ρ.one_apply]
      mul_apply := by rintro _ _ _ _ _ ⟨X, -, rfl⟩; simp [ρ.mul_apply]
      continuous := by
        rintro _ _ _ ⟨X, -, rfl⟩
        simpa [Function.comp_def] using i.continuous.comp ((ρ.continuous X).comp (continuous_fst.comp (continuous_subtype_val (p := (· ∈ W.pairs))))) }
  have inf a b : Tendsto (fun y => rk ((f (Prod.fst a)).cm y a.2 ⊓ (f (Prod.fst b)).cm y b.2)) l (𝓝 (rk (B a ⊓ B b))) := by
    simpa [rk_pi_inf_diagonal] using t 1 ![a, b] ((⊤ : M.Sub κ).map (.pull Prod.snd))
  have := gen.neBot
  have dist {N : Lin} [Tensor N] (X Y : N.Sub κ) : rk X + rk Y - 2 * rk (X ⊓ Y) = dist X Y := by linarith [dist_eq_rk X Y, rk_sup_add_inf X Y]
  have cont b : Continuous fun a => B (b, a) := continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε e => by
    filter_upwards [Metric.equicontinuousAt_iff_right.1 ((f b).continuous a) _ (half_pos e)] with a' near
    have := ((inf (b, a') (b, a')).add (inf (b, a) (b, a))).sub ((inf (b, a') (b, a)).const_mul 2)
    simp only [inf_idem, dist] at this
    exact (le_of_tendsto' this (Quotient.ind fun y => (dist_comm ..).trans_le (near (y.1.1⁻¹, y.2.pt)).le)).trans_lt (half_lt_self e)
  have : Weil.AreCoordinates σ (fun φ a => (a.1, move φ.1 a.2)) B (fun y a => i ((h a.1).val y a.2)) l :=
    { one := by simp [move]
      mul := by simp [move, add_assoc, mul_assoc]
      continuous a := (cont a.1).comp (by unfold move; fun_prop)
      mem := by simp
      law m a := by simp [σ, (h _).act_val m]
      generic := gen
      tendsto := by
        rintro n p a _ ⟨C, -, rfl⟩
        refine (t p a C).congr fun y => ?_
        have e {N : Lin} [Tensor N] (i : SitedFieldEmbedding M N) := i.rk_eq (pi (fun m => perm (p m) ((h (a m).1).val y (a m).2)) ⊓ C)
        simpa only [Hom.map_inf, Lax.map_pi, SitedFieldEmbedding.map_perm, IsRational.map_val] using (e j).trans (e i).symm }
  obtain ⟨τ, c, g⟩ := this.exists_action
  exact ⟨τ, fun φ X => by rw [c φ (by simp)]; simp [σ], g⟩

end Scaled
end SteinbergRankThree
