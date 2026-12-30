import Gln.GaussianModel.RationalPoints.Construction.Fourier.Degree

noncomputable section
namespace GaussianFoundations.Points.Construction.Modules
open Filter LineBundle Module
variable {k : Type} [Field k] {F G X Y : Type} [Finite F] [Finite G]

theorem exists_weighted (d : G → k) (e : G → F) :
    ∃ f : Matrix G F k, ∀ (V : Type) [AddCommGroup V] [Module k V] (x : F → V), act f x = fun a => d a • x (e a) := by
  classical
  have := Fintype.ofFinite F
  exact ⟨.of fun a i => if i = e a then d a else 0, by simp [act_eq]⟩

variable (k) in
theorem exists_select (e : G → F) : ∃ f : Matrix G F k, ∀ (V : Type) [AddCommGroup V] [Module k V] (x : F → V), act f x = fun a => x (e a) := by
  simpa using exists_weighted (fun _ => (1 : k)) e

theorem map_tensor_composed {f : Matrix F (F × F) k} (e : ∀ x : _ → k, act f x = fun i => x (i, i)) (z : F → X) (U V : Submodule k (X → k)) :
    (tensor (composed z U) (composed z V)).map (actₗ k f) = composed z (U * V) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (tensor_le.2 ?_)) (Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 fun u a v b =>
    ⟨_, mul_mem_tensor (mem_composed.2 ⟨u, a, rfl⟩) (mem_composed.2 ⟨v, b, rfl⟩), e _⟩))
  rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
  exact ⟨_, Submodule.mul_mem_mul a b, by rw [actₗ_apply, e]; rfl⟩

variable [Ground k] {ξ η : LineBundle (M k)} {f g : M k → k}

theorem mul_sec {U : Submodule k (M k → k)} (l : U ≤ ξ.sec) (free : ∀ p, ∃ f ∈ U, f p ≠ 0) (p : 0 ≤ ξ.deg) (n : ξ.deg < η.deg) : U * η.sec = (ξ * η).sec := by
  have := (ξ * η).isSystem.finite
  have a := (ξ.isSystem.pencil η.isSystem l free n).finrank_eq (by omega)
  have b := (ξ * η).isSystem.finrank_eq (by simp; omega)
  exact Submodule.eq_of_le_of_finrank_le ((mul_le_mul_left l _).trans LineBundle.sec_mul_le) (by rw [deg_mul] at b; omega)

theorem mul_ne_zero_of_sec (h : f ∈ ξ.sec) (h' : g ∈ η.sec) (n : f ≠ 0) (n' : g ≠ 0) : f * g ≠ 0 := fun e =>
  let ⟨p, a, b⟩ := ((ξ.isSystem.eventually_ne_zero h n).and (η.isSystem.eventually_ne_zero h' n')).exists; mul_ne_zero a b (congrFun e p)

theorem nsmul_onto {n : ℕ} (h : n ≠ 0) : Function.Surjective fun p : M k => n • p := by simpa using zsmul_surjective (k := k) (a := n) (by simpa)

abbrev cover (n : ℕ) : LineBundle (M k) →* LineBundle (M k) := pull fun p : M k => n • p

theorem cover_cover (m n : ℕ) : cover m (cover n ξ) = cover (n * m) ξ := (pull_pull ..).trans (pull_congr _ _ fun _ => (mul_smul ..).symm)

variable (k Y) in
structure DegreeZeroBundleFamily where
  δ : Y → LineBundle (M k)
  Δ : LineBundle (M k)
  ρ : Y → M k → k
  deg (p) : (δ p).deg = 0
  mem (p) : ρ p ∈ (Δ / δ p).sec
  ne (p) : ρ p ≠ 0

attribute [simp] DegreeZeroBundleFamily.deg

namespace DegreeZeroBundleFamily
variable (D D' : DegreeZeroBundleFamily k Y) {z : F → M k} {p : Y}

@[simps] def comp (φ : X → Y) : DegreeZeroBundleFamily k X := ⟨fun p => D.δ (φ p), D.Δ, fun p => D.ρ (φ p), by simp, fun _ => D.mem _, fun _ => D.ne _⟩

@[simps] def mul : DegreeZeroBundleFamily k Y := ⟨fun p => D.δ p * D'.δ p, D.Δ * D'.Δ, fun p => D.ρ p * D'.ρ p, by simp,
  fun p => mem_cast (LineBundle.mul_mem (D.mem p) (D'.mem p)) (div_mul_div_comm ..), fun p => mul_ne_zero_of_sec (D.mem p) (D'.mem p) (D.ne p) (D'.ne p)⟩

@[simps] def pull {n : ℕ} (h : n ≠ 0) : DegreeZeroBundleFamily k Y := ⟨fun p => cover n (D.δ p), cover n D.Δ, fun p s => D.ρ p (n • s), by simp [deg_pull_nsmul],
  fun p => mem_cast (comp_mem (D.mem p) fun s : M k => n • s) (map_div ..), fun p e => D.ne p (funext ((nsmul_onto h).forall.2 (congrFun e)))⟩

def val (ξ : LineBundle (M k)) (z : F → M k) (p : Y) : Submodule k (F → k) := composed z (scaled (D.ρ p) (ξ * D.δ p).sec)

theorem eq_zero (j : z.Injective) (l : ξ.deg + D.Δ.deg < Nat.card F) (h : f ∈ (ξ * D.δ p).sec) (e : ∀ i, D.ρ p (z i) * f (z i) = 0) : f = 0 := by
  have := Fintype.ofFinite F
  by_contra n
  exact mul_ne_zero_of_sec (D.mem p) h (D.ne p) n <| (isSystem _).determined (S := Finset.univ.map ⟨z, j⟩) (by simp at l ⊢; omega) _
    (LineBundle.mul_mem (D.mem p) h) (Finset.forall_mem_map.2 fun i _ => e i)

theorem finrank_val (j : z.Injective) (l : ξ.deg + D.Δ.deg < Nat.card F) (h : 0 < ξ.deg) (p) : finrank k (D.val ξ z p) = ξ.deg.toNat := by
  have := (ξ * D.δ p).isSystem.finrank_eq (by simpa)
  rw [val, composed, scaled, ← Submodule.map_comp, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  · simp at this; omega
  · exact (injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (D.eq_zero j l f.2 (congrFun e))

theorem mem_val_iff (j : z.Injective) (l : ξ.deg + 2 * η.deg + D.Δ.deg < Nat.card F) (h : η.Generated) {v} :
    v ∈ D.val ξ z p ↔ ∀ g ∈ η.sec, (fun i => g (z i) * v i) ∈ D.val (ξ * η) z p := by
  simp only [val, mem_composed, mem_scaled, exists_exists_and_eq_and]
  refine ⟨?_, fun m => ?_⟩
  · rintro ⟨f, m, rfl⟩ g n
    exact ⟨fun s => f s * g s, mem_cast (LineBundle.mul_mem m n) (mul_right_comm ..), by ext; simp; ring⟩
  choose! f m e using m
  have c {g g'} (a : g ∈ η.sec) (b : g' ∈ η.sec) s : f g s * g' s = f g' s * g s := sub_eq_zero.1 <| congrFun (D.eq_zero (ξ := ξ * η * η) j (by simp; omega)
    (mul_right_comm (ξ * η) _ η ▸ sub_mem (LineBundle.mul_mem (m g a) b) (LineBundle.mul_mem (m g' b) a)) fun i => by
      have a := congrFun (e g a) i; have b := congrFun (e g' b) i
      simp only [Pi.mul_apply, Pi.sub_apply] at a b ⊢; linear_combination g' (z i) * a - g (z i) * b) s
  choose g a n using id h
  have q {g'} (b : g' ∈ η.sec) s : f g' s = f (g s) s / g s s * g' s := by have := n s; have := c (a s) b s; grind
  refine ⟨fun s => f (g s) s / g s s, h.mem_of_mul fun g' b => mem_cast (m g' b) (mul_right_comm ..) (q b), funext fun i => ?_⟩
  have := congrFun (e _ (a (z i))) i; have := n (z i)
  simp only [Pi.mul_apply] at *; field_simp; assumption

end DegreeZeroBundleFamily

abbrev ofPoint (p : M k) : LineBundle (M k) := ofDiv (divOf {p})

def dual (p : M k) : LineBundle (M k) := ofPoint 0 / ofPoint p

variable (k) in
@[simps] def DegreeZeroBundleFamily.standard : DegreeZeroBundleFamily k (M k) := ⟨dual, ofPoint 0, fun p => theta {p}, by simp [dual], fun p => by simpa [dual] using theta_mem_sec {p},
  fun p e => let ⟨q, n⟩ := exists_ne p; n (by simpa using congrFun e q)⟩

theorem dual_add (p q : M k) : (dual (p + q)).cls = (dual p).cls + (dual q).cls := by
  have a : (ofDiv (divOf {p} + divOf {q} - (divOf {0} + divOf {p + q}))).cls = 0 := by rw [cls_eq_zero, sec_ofDiv]; exact exists_unit_sec (by simp) (by simp)
  have b := congrArg (fun D => (ofDiv D).cls) (sub_add_cancel (divOf {p} + divOf {q}) (divOf {0} + divOf {p + q}))
  simp only [ofDiv_add, cls_mul, a] at b
  simp only [dual, cls_div]; linear_combination (norm := abel) -b

end GaussianFoundations.Points.Construction.Modules
