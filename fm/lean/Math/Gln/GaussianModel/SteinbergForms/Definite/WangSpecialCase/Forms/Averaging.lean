import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.Conjugates
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Model.SpecialPointTranslation
noncomputable section
namespace SteinbergForms.Definite.Wang.Signs
open GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing Forms ComplexConjugate
open scoped MatrixGroups

theorem exists_invariant {Γ X : Type} [Group Γ] (ρ : Γ → X → X) (mul : ∀ a b x, ρ (a * b) x = ρ a (ρ b x)) (C : (X → ℝ) → Prop) (add : ∀ e f, C e → C f → C (e + f))
    {e : X → ℝ} (mem : ∀ g, C fun x => e (ρ g x)) (H : Subgroup Γ) (fin : H.index ≠ 0) (fix : ∀ h ∈ H, ∀ x, e (ρ h x) = e x) : ∃ f, C f ∧ ∀ g x, f (ρ g x) = f x := by
  have := Subgroup.fintypeOfIndexNeZero fin
  refine ⟨_, Finset.sum_induction_nonempty _ C add Finset.univ_nonempty fun (q : Γ ⧸ H) _ => mem q.out⁻¹, fun g x => .symm ?_⟩
  simp only [Finset.sum_apply]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
  obtain ⟨h, o⟩ := QuotientGroup.mk_out_eq_mul H (g * q.out)
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, o, ← fix _ (inv_mem h.2), ← mul, ← mul]; simp [mul_assoc]

variable [Datum] {U : Wide} {e : LeafGroup → ℝ} {W V : Subgroup (Full D)ˣ} {B : auto → auto → ℂ} {f f' : LeafGroup → ℝ} {h k : (Full D)ˣ} {b : NormOneGroup D FullAdeleRing}

variable (U) in
def averagingAdeleSubgroup : Subgroup (Full D)ˣ := CM.units ⊓ flat ⊓ (Tests.narrow U.p).comap U.P.full.glAt

theorem plain_of_mem_averagingSubgroup (c : h ∈ averagingAdeleSubgroup U) : Model.Plain h := ⟨c.1.1, fun w => (Algebra.IsCentral.mem_center_iff ℂ).1 (Subalgebra.mem_center_iff.2 (mem_flat.1 c.1.2 w))⟩

theorem iwahori_conj (c : h ∈ averagingAdeleSubgroup U) {k : GL (Fin n) ℚ_[U.p]} (i : IsIwahori k.1) : IsIwahori (U.P.full.glAt h * k * (U.P.full.glAt h)⁻¹).1 := by
  obtain ⟨c, a⟩ := c.2
  generalize U.P.full.glAt h = x at a
  exact (congrArg IsIwahori (by simp)).mp (Tests.iwahori_mul (Tests.iwahori_mul a i) (Tests.iwahori_inv (b := c.1⁻¹ • x⁻¹.1) a (by simp)))

theorem glAt_mem_iwahori_of_mem_averagingSubgroup (c : b.1 ∈ averagingAdeleSubgroup U) : U.P.full.glAt b ∈ Tests.iwahori U.p := by
  obtain ⟨c, a⟩ := c.2
  have det : (U.P.full.glAt b).1.det = 1 := (U.P.full.slAt b).2
  generalize U.P.full.glAt b = g at a det
  have m : c • g ∈ Tests.iwahori U.p := a
  have one : ‖c.1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n_ne_zero).1 (by
    simpa [det] using show ‖(c.1 • g.1).det‖ = 1 from norm_det_integral (k := c • g) ⟨a.le, IsIwahori.le (a := (c • g)⁻¹.1) ((Tests.iwahori U.p).inv_mem m)⟩)
  exact ⟨by simpa [one] using a.le, fun o => by simpa [one] using a.lt o, by simpa [one] using a.diag⟩

variable (U e) in
structure IsRough : Prop where
  tame : e ∈ tame
  finite : FiniteDimensional ℂ (image e)
  twist {α : realFactor.R ≃ₜ* realFactor.R} (u) : KeepsCosets realFactor.U α → e (realFactor.extend α u) = e u
  central {g : NormOneGroup D FullAdeleRing} (u) : Full.Scalar g.1 → e (u * Full.toGc g) = e u
  smooth : ∀ᶠ h in deeply, Keeps e h
  support : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → Supported P e
  iwahori_support {g : NormOneGroup D FullAdeleRing} : e (Full.toGc g) ≠ 0 → IsIwahori (U.P.full.glAt g).1
  iwahori_level {k : SL(n, ℚ_[U.p])} (u) : IsIwahori k.1 → e (u * Full.toGc (U.P.full.sl k)) = e u

theorem IsRough.comb (a : IsRough U e) (b : IsRough U f) (c d : ℝ) : IsRough U (c • e + d • f) := by
  have or {u} (z : (c • e + d • f) u ≠ 0) : e u ≠ 0 ∨ f u ≠ 0 := by contrapose! z; simp [z]
  have := a.finite; have := b.finite
  refine ⟨add_mem (Forms.tame.smul_mem c a.1) (Forms.tame.smul_mem d b.1), Submodule.finiteDimensional_of_le (S₂ := image e ⊔ image f) (Submodule.span_le.2 ?_),
    fun u k => by simp [a.twist u k, b.twist u k], fun u k => by simp [a.central u k, b.central u k],
    (a.smooth.and b.smooth).mono fun h ⟨a, b⟩ => ⟨by simp [a.1, b.1], fun g e => by simp [a.2 g e, b.2 g e]⟩,
    (a.support.and b.support).mono fun v h p _ P e i g z => (or z).elim (h.1 p P e i g) (h.2 p P e i g),
    fun z => (or z).elim a.iwahori_support b.iwahori_support, fun u k => by simp [a.iwahori_level u k, b.iwahori_level u k]⟩
  rintro _ ⟨φ, k, p, rfl⟩
  refine Set.mem_of_eq_of_mem (funext fun x => ?_) (Submodule.add_mem_sup (Submodule.smul_mem _ (c : ℂ) (Submodule.subset_span ⟨φ, k, p, rfl⟩))
    (Submodule.smul_mem _ (d : ℂ) (Submodule.subset_span ⟨φ, k, p, rfl⟩)))
  simpa [add_mul, mul_assoc, integral_const_mul] using
    integral_add ((IsPeriodic.integrable ⟨k, p⟩ a.1.2.1 x).const_mul c) ((IsPeriodic.integrable ⟨k, p⟩ b.1.2.1 x).const_mul d)

theorem isRough_move (t : IsTest U e) (c : h ∈ averagingAdeleSubgroup U) (d : b.1 ∈ averagingAdeleSubgroup U) : IsRough U fun u => e (LeafGroup.conj (Full.toAddr h) u * Full.toGc b) := by
  have right {g u} (p : ∀ u, e (u * Full.toGc (G.conj (b.1⁻¹ * h) g)) = e u) :
      e (LeafGroup.conj (Full.toAddr h) (u * Full.toGc g) * Full.toGc b) = e (LeafGroup.conj (Full.toAddr h) u * Full.toGc b) := by
    refine .trans ?_ (p _)
    rw [map_mul, ← toGc_conj, mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 3; exact Subtype.ext (by simp [mul_assoc])
  refine ⟨(finite_conj t c.1.1 b).1, (finite_conj t c.1.1 b).2, fun {α} u k => .trans ?_ (t.twist _ k),
    fun u s => right (t.central · (mem_trivialPart_iff.1 (Subgroup.Normal.conj_mem inferInstance _ (mem_trivialPart_iff.2 s) _))), ?_, ?_, fun {g} z => ?_, fun {k} u i => right fun u => ?_⟩
  · rw [map_mul, Coordinates.extend_conj (plain_of_mem_averagingSubgroup c), realFactor.extend_eq_self α (c := Full.toGc b)]
    exact (proj_toG b).trans (ArchimedeanGroup.ofD_eq_one.2 fun w => Subgroup.mem_center_iff.2 fun x => Subtype.ext (mem_flat.1 d.1.2 w x.1))
  · obtain ⟨N, pos, keeps⟩ := deeply_iff.1 (deeply_keeps t)
    filter_upwards [(tendsto_conj h).eventually (deeply_steady pos), (tendsto_conj (b.1⁻¹ * h)).eventually (deeply_steady pos)] with k x y
    refine ⟨fun u => ?_, fun g o u => right ((keeps y).2 _ (by rw [G.val_conj, o]))⟩
    beta_reduce
    rw [← (keeps x).1 (LeafGroup.conj _ u * _), ← (keeps (mul_mem y (inv_mem x))).2 (b⁻¹ * G.conj (h * k * h⁻¹) b) (by simp [mul_assoc]) (LeafGroup.conj _ (LeafGroup.conj _ u) * _),
      map_mul Full.toGc, toGc_conj]
    simp [← LeafGroup.conj_mul, mul_assoc]
  · filter_upwards [t.support, eventually_integral h, eventually_integral b.1] with v s x y p _ P e i g z
    have := s p P e i (G.conj h g * b) (by rwa [map_mul, toGc_conj])
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (x p P e i)) (mul_mem this (inv_mem (y p P e i)))) (x p P e i)
  · have : _ ∈ Tests.iwahori U.p := t.iwahori_support (g := G.conj h g * b) (by rwa [map_mul, toGc_conj])
    convert iwahori_conj (inv_mem c) (mul_mem this (inv_mem (glAt_mem_iwahori_of_mem_averagingSubgroup d))) using 2; simp [mul_assoc]
  · refine .trans ?_ (t.iwahori_level (k := U.P.full.slAt (G.conj (b.1⁻¹ * h) (U.P.full.sl k))) u ?_)
    · congr 3; exact Subtype.ext (by simp only [Split.val_sl, toGL_slAt, G.val_conj, Split.conj_gl, Split.glAt_gl])
    · show IsIwahori (U.P.full.glAt (G.conj (b.1⁻¹ * h) (U.P.full.sl k)).1).1
      rw [G.val_conj, Split.val_sl, Split.conj_gl, Split.glAt_gl]; exact iwahori_conj (mul_mem (inv_mem d) c) i

variable (U e) in
def moves : Submodule ℝ (LeafGroup → ℝ) := .span ℝ {f | ∃ h ∈ averagingAdeleSubgroup U, ∃ b : NormOneGroup D FullAdeleRing, b.1 ∈ averagingAdeleSubgroup U ∧ (fun u => e (LeafGroup.conj (Full.toAddr h) u * Full.toGc b)) = f}

theorem self_mem_moves : e ∈ moves U e := Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by simp⟩

theorem isRough (t : IsTest U e) (m : f ∈ moves U e) : IsRough U f :=
  (Submodule.span_le (p := .ofLinearComb {f | IsRough U f} ⟨_, isRough_move t (one_mem _) (b := 1) (one_mem _)⟩ fun _ a _ => IsRough.comb a)).2
    (by rintro _ ⟨_, c, _, d, rfl⟩; exact isRough_move t c d) m

theorem moves_comp (m : f ∈ moves U e) (τ : LeafGroup → LeafGroup) (step : ∀ h ∈ averagingAdeleSubgroup U, ∀ b : NormOneGroup D FullAdeleRing, b.1 ∈ averagingAdeleSubgroup U → ∃ k ∈ averagingAdeleSubgroup U, ∃ a : NormOneGroup D FullAdeleRing, a.1 ∈ averagingAdeleSubgroup U ∧
    (fun u => e (LeafGroup.conj (Full.toAddr k) u * Full.toGc a)) = fun u => e (LeafGroup.conj (Full.toAddr h) (τ u) * Full.toGc b)) : (fun u => f (τ u)) ∈ moves U e :=
  (Submodule.span_le (p := (moves U e).comap (.funLeft ℝ ℝ τ))).2 (by rintro _ ⟨h, c, b, d, rfl⟩; exact Submodule.subset_span (step h c b d)) m

theorem moves_right (m : f ∈ moves U e) (c : b.1 ∈ averagingAdeleSubgroup U) : (fun u => f (u * Full.toGc b)) ∈ moves U e := moves_comp m _ fun h x a y =>
  ⟨h, x, G.conj h b * a, mul_mem (mul_mem (mul_mem x c) (inv_mem x)) y, by simp only [map_mul, toGc_conj, mul_assoc]⟩

theorem moves_flip (t : IsTest U e) (m : f ∈ moves U e) : (f ·⁻¹) ∈ moves U e := moves_comp m _ fun h x a y =>
  ⟨a⁻¹.1 * h, mul_mem (inv_mem y) x, a⁻¹, inv_mem y, funext fun u => by rw [← t.symm, map_mul, LeafGroup.conj_mul, Full.toAddr_val, LeafGroup.conj_val]; simp⟩

variable (W V) in
structure Nest : Prop where
  le : V ≤ W
  normal {w v} : w ∈ W → v ∈ V → w⁻¹ * v * w ∈ V
  level : ∀ᶠ h in deeply, h ∈ V

theorem Nest.shift_mem (N : Nest W V) (m : h ∈ W) {φ} (f : φ ∈ fixedBy V) : shift h φ ∈ fixedBy V := fun v k => by
  simpa only [← shift_mul, mul_assoc, mul_inv_cancel_left] using congrArg (shift h) (f _ (N.normal m k))

variable (V f) in
def Periods : Prop := ∀ g : NormOneGroup D FullAdeleRing, g.1 ∈ V → ∀ u, f (u * Full.toGc g) = f u

variable (U e V B f) in
structure Gives : Prop where
  mem : f ∈ moves U e
  eq : ∃ c > (0 : ℝ), ∀ φ ∈ fixedBy V, ∀ ψ ∈ fixedBy V, dot φ (op f ψ) = c * B φ ψ

namespace Gives
variable (t : IsTest U e)
include t

theorem integrable (a : Gives U e V B f) : Integrable f := (isRough t a.1).1.2.1

theorem add (a : Gives U e V B f) (b : Gives U e V B f') : Gives U e V B (f + f') :=
  let ⟨c, p, x⟩ := a.2; let ⟨d, q, y⟩ := b.2
  ⟨add_mem a.1 b.1, _, add_pos p q, fun φ i ψ j => by simp [op_add (a.integrable t) (b.integrable t), x φ i ψ j, y φ i ψ j, add_mul]⟩

theorem exists_mean (N : Nest W V) (le : W ≤ averagingAdeleSubgroup U) (fin : ∀ {N}, N ≠ 0 → (steady N).relIndex W ≠ 0) (a : Gives U e V B f)
    (herm : ∀ φ ψ, conj (B φ ψ) = B ψ φ) (inv : ∀ h ∈ W, ∀ φ ∈ fixedBy V, ∀ ψ ∈ fixedBy V, B (shift h φ) (shift h ψ) = B φ ψ) :
    ∃ f, (Gives U e V B f ∧ Periods V f ∧ ∀ u, f u⁻¹ = f u) ∧ ∀ (h : W) u, f (LeafGroup.conj (Full.toAddr h) u) = f u := by
  have flip {f} (a : Gives U e V B f) : Gives U e V B (f ·⁻¹) := ⟨moves_flip t a.1, a.2.imp fun c => .imp_right fun x φ i ψ j => by
    rw [dot_flip (a.integrable t), ← conj_dot, x ψ j φ i, map_mul, herm, Complex.conj_ofReal]⟩
  have right {f} (a : Gives U e V B f) : ∃ f', (Gives U e V B f' ∧ (Periods V (f ·⁻¹) → Periods V (f' ·⁻¹))) ∧ Periods V f' := by
    obtain ⟨M, pos, keeps⟩ := deeply_iff.1 (isRough t a.1).smooth
    let ι := (NormOneGroup D FullAdeleRing).subtype.comp (V.subgroupOf (NormOneGroup D FullAdeleRing)).subtype
    refine (exists_invariant (e := f) (fun (g : V.subgroupOf (NormOneGroup D FullAdeleRing)) u => u * Full.toGc g⁻¹.1) (by simp [mul_assoc])
      (fun f' => Gives U e V B f' ∧ (Periods V (f ·⁻¹) → Periods V (f' ·⁻¹)))
      (fun _ _ a b => ⟨a.1.add t b.1, fun p g m u => congrArg₂ (· + ·) (a.2 p g m u) (b.2 p g m u)⟩)
      (fun g => ⟨⟨moves_right a.1 (le (N.le g⁻¹.2)), a.2.imp fun c => .imp_right fun x φ i ψ j => ?_⟩, fun p k m u => ?_⟩) ((steady M).comap ι) ?_
      fun g m => (keeps (inv_mem m)).2 _ rfl).imp fun _ => .imp_right fun p g m u => by simpa using p ⟨g, m⟩⁻¹ u
    · rw [op_right (a.integrable t), j g⁻¹.1.1⁻¹ (V.inv_mem g⁻¹.2), x φ i ψ j]
    · simpa [mul_assoc] using p k m (Full.toGc g * u)
    · rw [Subgroup.index_comap]; exact mt (Subgroup.relIndex_eq_zero_of_le_right (by rintro _ ⟨g, rfl⟩; exact N.le g.2)) (fin pos)
  obtain ⟨_, ⟨a, -⟩, p⟩ := right a
  obtain ⟨f, ⟨a, l⟩, r⟩ := right (flip a)
  obtain ⟨f, a, p, s⟩ : ∃ f, Gives U e V B f ∧ Periods V f ∧ ∀ u, f u⁻¹ = f u :=
    ⟨_, a.add t (flip a), fun g m u => congrArg₂ (· + ·) (r g m u) (l (by simpa only [inv_inv] using p) g m u), by simp [add_comm]⟩
  obtain ⟨M, pos, keeps⟩ := deeply_iff.1 (isRough t a.1).smooth
  refine exists_invariant (e := f) (fun h : W => LeafGroup.conj (Full.toAddr h)) (by simp [LeafGroup.conj_mul]) _
    (fun _ _ a b => ⟨a.1.add t b.1, fun g m u => congrArg₂ (· + ·) (a.2.1 g m u) (b.2.1 g m u), by simp [a.2.2, b.2.2]⟩)
    (fun h => ⟨⟨moves_comp a.1 _ fun k x b y => ⟨k * h, mul_mem x (le h.2), b, y, by simp [LeafGroup.conj_mul]⟩, a.2.imp fun c => .imp_right fun x φ i ψ j => ?_⟩,
      fun g m u => by simpa only [map_mul, toGc_conj] using p (G.conj h.1 g) (by simpa using N.normal (inv_mem h.2) m) _, by simp [s]⟩) _ (fin pos) fun h m => (keeps m).1
  rw [← inv h h.2 φ i ψ j, ← x _ (N.shift_mem h.2 i) _ (N.shift_mem h.2 j), ← op_conj (a.integrable t), dot_shift]; simp [← shift_mul]

end Gives
end SteinbergForms.Definite.Wang.Signs
