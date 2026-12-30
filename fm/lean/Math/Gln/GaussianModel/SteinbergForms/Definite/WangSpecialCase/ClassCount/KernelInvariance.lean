import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.TwistingAutomorphism
import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.MatchingRelation

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open Minors Finset Function MeasureTheory
open Definite.Count (Approx column of_columns unitForms_level)
open Definite.Traces (forms dot eq_zero_of_dot)
open Unitary.Building (IsKernel ChamberTranslates)
set_option maxSynthPendingDepth 3
variable [Datum] {ι : Type} {e : LeafGroup → ℝ} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ}

structure Move where
  h : Addrˣ
  d : D'ˣ
  s : LocalSL
  eq : unitReducedNorm (unitAddr d) = unitReducedNorm h
  mem : s ∈ deep.1
  near (i) : ∃ c : ℚ_[ℓ], (unitMat d i).1 = c • (s i).1

theorem Lift.exists_move {h} (L : Lift h) : ∃ t : Move, t.h = Full.toAddr h := by
  have δ := L.pick D'
  obtain ⟨γ, k⟩ := Γ.denseRange_toSL.exists_mem_open (deep.isOpen.preimage (continuous_mul_const (L.R.toSL δ))) ⟨(L.R.toSL δ)⁻¹, by simp⟩
  let d : Twisted.Coset D' L.a := ⟨γ.1 * δ.1, (map_mul ..).trans ((congrArg₂ (· * ·) (γ.2 : Orbits.norm γ.1 = 1) δ.2).trans (one_mul _))⟩
  exact ⟨⟨_, _, _, L.norm_eq' d, by rw [L.R.toSL_eq (γ := δ) (u := γ) (v := 1) (mul_one _).symm, map_one, mul_one]; exact k, L.exists_scalar d⟩, rfl⟩

namespace Move
variable (t : Move)

def one : Move := ⟨1, 1, 1, by simp, one_mem _, fun _ => ⟨1, by simp⟩⟩

def inv : Move := ⟨t.h⁻¹, t.d⁻¹, t.s⁻¹, by simp [t.eq], inv_mem t.mem, fun i => by
  obtain ⟨c, e⟩ := t.near i
  refine ⟨c⁻¹, .trans congr(($(map_inv unitMat t.d) i).1) (Units.inv_eq_of_mul_eq_one_right ?_)⟩
  rw [e, smul_mul_smul, mul_inv_cancel₀ (left_ne_zero_of_smul (e ▸ Units.ne_zero _)), one_smul]
  exact congr(($(mul_inv_cancel (t.s i))).1)⟩

def move (g : LeafGroup) : LeafGroup := G.toGc (Twisted.shift t.eq 1) * LeafGroup.conj t.h⁻¹ g

def conj : Γ ≃* Γ := MulAut.conjNormal t.d⁻¹

theorem move_toGc (g) : t.move (G.toGc g) = G.toGc (Twisted.shift t.eq g) := by rw [move, LeafGroup.conj_toGc, ← map_mul, ← shift_mul, one_mul]

@[fun_prop] theorem continuous_move : Continuous t.move := (LeafGroup.continuous_conj _).const_mul _

@[simp] theorem move_one : ∀ g, one.move g = g := G.toGc_surjective.forall.2 fun g =>
  (move_toGc ..).trans (congrArg _ (Subtype.ext (by rw [val_shift]; simp [one])))

@[simp] theorem move_inv : ∀ g, t.move (t.inv.move g) = g := G.toGc_surjective.forall.2 fun g => by
  rw [move_toGc, move_toGc]; exact congrArg _ (Subtype.ext (by rw [val_shift, val_shift]; simp [inv, mul_assoc]))

theorem move_smul (γ : Γ) : ∀ g, t.move (γ • g) = t.conj γ • t.move g := G.toGc_surjective.forall.2 fun g => by
  simp only [SteinbergForms.Lam.smul_G, ← G.toGc_toG, ← map_mul, move_toGc, shift_of, conj]

theorem toSL_conj (γ) : Γ.toSL (t.conj γ) = t.s⁻¹ * Γ.toSL γ * t.s := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine funext fun i => Subtype.ext ?_
  obtain ⟨c, e⟩ := t.near i
  have : unitMat t.d * unitMat (t.conj γ) = unitMat γ * unitMat t.d := by rw [← map_mul, ← map_mul, conj, MulAut.conjNormal_apply]; congr 1; group
  refine smul_right_injective _ (left_ne_zero_of_smul (e ▸ Units.ne_zero _)) ((smul_mul_assoc ..).symm.trans (.trans ?_ (mul_smul_comm ..)))
  rw [← e]; exact congr(($this i).1)

theorem conj_mem (γ) : Γ.toSL (t.conj γ) ∈ deep.1 ↔ Γ.toSL γ ∈ deep.1 := by rw [toSL_conj, mul_mem_cancel_right t.mem, mul_mem_cancel_left (inv_mem t.mem)]

def twist : Twist deepToG := ⟨Twisted.shift t.eq, continuous_shift _, keeps_shift _, t.conj.subtypeEquiv fun γ => (t.conj_mem γ).symm, fun γ => shift_of _ γ.1⟩

def Fixes (K : LeafGroup × LeafGroup → ℝ) : Prop := ∀ x y, K (t.move x, t.move y) = K (x, y)

theorem fixes (h : Approx e f K) (c : Continuous e) (k : ∀ u, e (LeafGroup.conj t.h⁻¹ u) = e u) : t.Fixes K := G.toGc_surjective.forall₂.2 fun x y => by
  let col (y : G) : forms deepToG := ⟨_, of_columns h.1 (column K (G.toGc y)).2⟩
  have val (y φ) : dot _ (col y) φ = _ := h.integral_eq φ.2.1 φ.2.2 y
  suffices dot _ (t.twist.op (col (t.twist.τ y)) - col y) = 0 by
    rw [move_toGc, move_toGc]
    exact congr($(sub_eq_zero.1 (eq_zero_of_dot (LinearMap.congr_fun this _))).1 x)
  ext φ
  obtain ⟨φ, rfl⟩ : ∃ ψ, t.twist.op ψ = φ := ⟨t.inv.twist.op φ, Subtype.ext <| funext fun x => congrArg φ.1 <| Subtype.ext <|
    show (Twisted.shift t.inv.eq (Twisted.shift t.eq x)).1 = _ by rw [val_shift, val_shift]; simp [inv, mul_assoc]⟩
  rw [map_sub, LinearMap.sub_apply, Twist.dot_op, val, val]
  exact sub_eq_zero.2 (Twist.Keeps.integral_eq (T := t.twist) (fun x y => (congrArg (e ∘ G.toGc) (shift_div t.eq x y)).trans (k (G.toGc _))) (c.comp G.continuous_toGc) φ y).symm

theorem graphClass_conj (a b : ι) (γ) : graphClass a b (t.conj γ) = graphClass a b γ := by
  have k (i) : diagonal (halves a b i) (chambers (t.conj γ) i) = diagonal (halves a b i) (chambers γ i) := by
    refine .trans ?_ (diagonal_congr (sameAt_mul (k := fun _ => t.s i) fun _ => t.mem i trivial))
    rw [← diagonal_smul (t.s i)]; congr 1; funext s; cases s <;> simp [chambers, toSL_conj, mul_assoc]
  ext1; simp only [graphClass, k]

variable {t}

theorem Fixes.eq (k : t.Fixes K) (x y) : K (t.move x, y) = K (x, t.inv.move y) := by rw [← k x, move_inv]

theorem Fixes.swap (k : t.Fixes K) : t.inv.Fixes (K ∘ Prod.swap) := fun _ _ => (k ..).symm.trans (by simp)

theorem Fixes.series_eq (k : t.Fixes K) (h : IsKernel f K) {a b : ι} {g g' : ι → LeafGroup} (p : g' a = t.move (g a)) (q : g' b = t.move (g b)) :
    series a b K.curry g' = series a b K.curry g := by
  let F (g : ι → LeafGroup) (γ : Γ) := K (g a, γ⁻¹ • g b) • graphClass a b γ
  have out (g) (γ : Γ) : F g (γ : Minors.Coset).out = F g γ := by
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (deep.1.comap Γ.toSL) γ
    obtain ⟨y, z⟩ := G.toGc_surjective (γ⁻¹ • g b)
    refine congrArg₂ (fun r : ℝ => (r • ·)) ?_ (graphClass_out a b γ)
    rw [e, mul_inv_rev, mul_smul, ← z]
    exact (of_columns h.swap (column _ (g a)).2).2 δ⁻¹ y
  obtain ⟨_, -, mem⟩ := exists_cosets.choose_spec
  have eq (g) : series a b K.curry g = ∑ᶠ q : Minors.Coset, F g q.out :=
    (finsum_eq_sum_of_support_subset _ fun q z => q.out_eq' ▸ (mem (right_ne_zero_of_smul z)).1).symm
  rw [eq, eq, ← finsum_comp_equiv (α := Minors.Coset) (β := Minors.Coset) (Quotient.congr t.conj.toEquiv fun γ δ => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]; exact (t.conj_mem _).symm.trans (by rw [map_mul t.conj, map_inv]; rfl))]
  refine finsum_congr (QuotientGroup.forall_mk.2 fun γ => (out _ (t.conj γ)).trans (.trans ?_ (out ..).symm))
  simp only [F, p, q, ← map_inv, ← move_smul, k _, graphClass_conj]

end Move

variable (t : ι → Move)

def moves (g : ι → LeafGroup) (c : ι) : LeafGroup := (t c).move (g c)

def room : ChamberTranslates (ι × Fin 2) := fun j => (t j.1).s j.2

theorem room_mem (S) : room t ∈ faceStabiliser S := mem_faceStabiliser.2 fun j k _ => Hs.normStabiliser_le_stab k ((t j.1).mem j.2 trivial)

theorem unitForms_right {J : Type} {ω} (h : ω ∈ unitForms m J) (s) : (fun x => ω (x * s)) ∈ unitForms m J := by
  refine unitForms_induction h (one_mem _) (fun _ _ => add_mem) (fun c _ p => Subalgebra.smul_mem _ p c) fun u k _ _ => mul_mem (ι_mem_unitForms (u := fun x => u (x * s)) ?_)
  obtain rfl | ⟨j, α, β, rfl⟩ := k
  exacts [.inl rfl, .inr ⟨j, α * (s j)⁻¹, β * (s j)⁻¹, by simp [mul_assoc]⟩]

theorem isClass_moves {M d} {z : (ι → LeafGroup) → _} (h : ∀ g, IsClass M mats d fun δ : ι → Γ => z (δ • g)) (g) : IsClass M mats d fun δ => z (moves t (δ • g)) := by
  classical
  let σ (δ : ι → Γ) (c) := (t c).conj (δ c)
  have e (δ) : moves t (δ • g) = σ δ • moves t g := funext fun _ => Move.move_smul ..
  have k (δ) : mats (σ δ) = (room t)⁻¹ * (mats δ * room t) := funext fun _ => by simp [mats_apply, σ, Move.toSL_conj, room, mul_assoc]
  simp only [e]
  refine ⟨fun _ => (h _).poly _, fun _ => (h _).closed _, fun p l s => ?_⟩
  obtain ⟨ω, u, eq⟩ := (h (moves t g)).glued p l (s.image σ)
  exact ⟨_, unitForms_right u (room t), fun δ a b => (eq _ (mem_image_of_mem σ a) (k δ ▸ mul_mem (inv_mem (room_mem t _)) (mul_mem b (room_mem t _)))).trans
    (by rw [k, unitForms_level u (inv_mem (room_mem t _))])⟩

end SteinbergForms.Definite.Wang.Twisted
