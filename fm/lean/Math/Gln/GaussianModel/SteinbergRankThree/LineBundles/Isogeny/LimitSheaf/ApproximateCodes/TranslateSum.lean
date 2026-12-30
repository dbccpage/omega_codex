import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Torus
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function
open scoped UpperHalfPlane
variable {R V ι : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℂ V] {τ : Bool → ℍ} {ν : ℕ} {x : Bool → ι → ℂ} {f : Bool} {s : ι → ℤ}
  {d d' : ℤ} {c c' : ℂ} {σ : ℍ} {φ ψ : ℂ → V} {W : Presheaf R V τ ι} {F : Invariant R V ι τ}

variable (W) in
def spread : Invariant R (Torus ι τ → V) ι τ where
  Γ f s d c := {
    carrier := {φ | ∀ x, (fun y => φ y (pt τ (x + along f s y))) ∈ W.Γ f x s d c}
    zero_mem' x := (W.Γ ..).zero_mem
    add_mem' h k x := (W.Γ ..).add_mem (h x) (k x)
    smul_mem' r _ h x := (W.Γ ..).smul_mem r (h x) }
  automorphic {f s _ _ _} h p y := funext fun z => by
    simpa [along_add, pt_along (period_mem p)] using W.automorphic (h (z.lift - along f s y)) p y
  shift {f s _ _ _} a h x := by simpa [along_add] using W.shift a (h (x - along f s a))
  scale n h x := by simpa only [smul_along] using W.scale n (h x)
  mul g h x := W.mul g (h x)

variable (τ) in
def delta (x : Bool → ι → ℂ) : V →ₗ[ℂ] Torus ι τ → V := .single ℂ (fun _ => V) (pt τ x)

theorem delta_apply (v : V) (z) : delta τ x v z = if z = pt τ x then v else 0 := Pi.single_apply ..

theorem delta_mem (h : ψ ∈ W.Γ f x s d c) : (fun y => delta τ (x + along f s y) (ψ y)) ∈ (spread W).Γ f s d c := fun x' => by
  simp only [delta_apply, map_add, add_left_inj]
  split_ifs with e
  exacts [W.periodic f s d c (same_iff.2 e) ▸ h, (W.Γ ..).zero_mem]

theorem mem_cast (h : φ ∈ F.Γ f s d c) (a : d = d') (b : c = c') (e : ∀ y, φ y = ψ y) : ψ ∈ F.Γ f s d' c' := a ▸ b ▸ funext e ▸ h

def weight (σ : ℍ) (d : ℤ) (c y : ℂ) (ω : Fin ν × Fin ν) : ℂ := ν ^ 2 * multiplier σ d c (ω.1.1, ω.2.1) y

theorem fibreMean_eq (y) : fibreMean σ ν d c φ y = ∑ ω : Fin ν × Fin ν, (weight σ d c y ω)⁻¹ • φ (spot σ y ω) := rfl

theorem multiplier_mem (σ) (d : ℤ) (c p) : multiplier σ d c p ∈ Sec σ 0 (d * period σ p) := by
  convert (Sec σ _ _).smul_mem (multiplier σ d c p 0) (expUnit_mem (int_mul_mem_periods d (period_mem p))) using 1
  ext y
  simp only [Pi.smul_apply, smul_eq_mul, multiplier_eq_exp, expUnit, ← Complex.exp_add, map_mul, map_intCast]
  congr 1; ring

theorem inv_weight_mem (σ) (d : ℤ) (c) (ω : Fin ν × Fin ν) : (fun y => (weight σ d c (ν * y) ω)⁻¹) ∈ Sec σ 0 (-(ν * d * smallPeriod σ ω)) := by
  simpa [weight, multiplier_neg, mul_assoc, smallPeriod] using
    Sec.mul (Sec.scale (multiplier_mem σ (-d) (-c) (ω.1.1, ω.2.1)) ν) (Sec.const ((ν : ℂ) ^ 2)⁻¹)

variable [Algebra ℂ R] [IsScalarTower ℂ R V] [NeZero ν]

@[simp] theorem weight_ne_zero (y) (ω : Fin ν × Fin ν) : weight σ d c y ω ≠ 0 := by simp [weight, NeZero.ne]

theorem spot_mul (y) (ω : Fin ν × Fin ν) : spot σ (ν * y) ω = y + spot σ 0 ω := by simp [spot, add_div, NeZero.ne]

variable (F ν) in
def push : Invariant R V ι τ where
  Γ f s d c := {
    carrier := {φ | Automorphic (τ f) d c φ ∧ (fun y => φ (ν * y)) ∈ F.Γ f s (ν ^ 2 * d) (ν * c)}
    zero_mem' := ⟨.zero, (F.Γ ..).zero_mem⟩
    add_mem' h k := ⟨h.1.add k.1, (F.Γ ..).add_mem h.2 k.2⟩
    smul_mem' r _ h := ⟨fun p y => by simp [h.1 p y, smul_comm r], (F.Γ ..).smul_mem r h.2⟩ }
  automorphic h := h.1
  shift a h := have := NeZero.ne (ν : ℂ)
    ⟨h.1.shift a, mem_cast (F.shift (a / ν) h.2) rfl (by push_cast; field_simp) fun y => by congr 1; field_simp⟩
  scale n h := ⟨h.1.scale _, mem_cast (F.scale n h.2) (by ring) (by ring) fun y => by rw [mul_left_comm]⟩
  mul g h := ⟨(g.2.smul h.1).cast (add_comm ..) (add_comm ..), mem_cast (F.mul (Sec.scale g ν) h.2) (by ring) (by push_cast; ring) fun y => by simp⟩

theorem fibreMean_mem (h : ψ ∈ F.Γ f s (ν ^ 2 * d) (ν * c)) : fibreMean (τ f) ν d c ψ ∈ (push ν F).Γ f s d c := by
  refine ⟨(F.automorphic h).fibreMean, ?_⟩
  simp only [fibreMean_eq, ← Finset.sum_fn]
  refine sum_mem fun ω _ => mem_cast (F.mul (inv_weight_mem _ d c ω) (F.shift (spot (τ f) 0 ω) h)) (add_zero _) ?_ fun y => by rw [spot_mul]
  push_cast; linear_combination ν * d * mul_spot (σ := τ f) (y := 0) ω

variable (W ν) in
def mean : Invariant R (Torus ι τ → V) ι τ := push ν (spread W)

theorem exists_read {φ} (h : φ ∈ (mean ν W).Γ f s d c) (x) : ∃ ψ ∈ W.Γ f x s (ν ^ 2 * d) (ν * c), ∀ y (ω : Fin ν × Fin ν),
    ψ (spot (τ f) y ω) = weight (τ f) d c y ω • φ y (pt τ (x + along f s (spot (τ f) y ω))) :=
  ⟨_, Submodule.smul_of_tower_mem _ ((ν : ℂ) ^ 2) (h.2 x), fun y ω => by simp [mul_spot, smallPeriod, h.1 _ y, weight, mul_smul]⟩

theorem write_mem (h : ψ ∈ W.Γ f x s (ν ^ 2 * d) (ν * c)) :
    fibreMean (τ f) ν d c (fun y => delta τ (x + along f s y) (ψ y)) ∈ (mean ν W).Γ f s d c := fibreMean_mem (delta_mem h)
