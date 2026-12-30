import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.ProjectiveBundle
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points
import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.HyperplaneClass
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension

noncomputable section
namespace RamanujanBound.Variety.Blow
open Function Test Covering
variable {k : Type} [Field k] [IsGround k] {X Y : Variety k} [X.Projective] [Y.Projective] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} {D : Y.Covering Γ}

local notation "𝟏" => Representation.trivial ℂ Γ ℂ

def total : C.Test 𝟏 →ₗ[ℂ] ℂ := degree fun _ => .id

theorem total_point {x : X.Point} (h : x ∈ C.Z) (m : ℂ) : total (C.point 𝟏 x m) = m := by
  obtain ⟨l, c⟩ := @Classical.epsilon_spec _ _ x.exists_isMax
  refine (lift_symbol' (l := fun _ (V : X.Mod) (m : ℂ) => V.euler 0 • m) (fun c => ⟨fun _ _ n => ?_, fun f g _ o i e s => ?_, fun z l _ => ?_⟩)
    (fun _ _ _ _ => ⟨smul_add _, smul_comm _⟩) (mem_Z_of_le h l) (Point.over _) m).trans (by rw [Jacobian.euler_point c, one_smul])
  · rw [Mod.euler_of_null n, zero_smul]
  · rw [← add_smul, ← Jacobian.additive_euler.exact f g o.on i e s]
  · exact congrArg _ (z.2 _ l)

theorem pow_mem_below {M : Type} [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ Γ M} (g : X.G) {i j n : ℕ} {t : C.Test ρ}
    (h : t ∈ C.below ρ n) (l : n ≤ j + i) : (chern g ^ i : Module.End ℂ _) t ∈ C.below ρ j := by
  induction i generalizing j with
  | zero => exact below_mono l h
  | succ i ih => rw [pow_succ']; exact chern_mem_below g (ih (by omega))

theorem pow_eq_zero {M : Type} [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ Γ M} (g : X.G) {i n : ℕ} {t : C.Test ρ}
    (h : t ∈ C.below ρ n) (l : n ≤ i) : (chern g ^ i : Module.End ℂ _) t = 0 := by
  simpa using pow_mem_below (j := 0) (i := i) g h (by omega)

theorem commute {M : Type} [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ Γ M} (g h : X.G) :
    Commute (chern g : Module.End ℂ (C.Test ρ)) (chern h) := LinearMap.ext (chern_comm g h)

theorem map_pow {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B] (φ : A →ₗ[ℂ] B) {u : Module.End ℂ A} {v : Module.End ℂ B}
    (h : ∀ t, φ (u t) = v (φ t)) (i : ℕ) (t : A) : φ ((u ^ i) t) = (v ^ i) (φ t) := by
  simpa only [Module.End.pow_apply] using Semiconj.iterate_right h i t

theorem exists_smul [X.Integral] (z : X.generic ∈ C.Z) {t : C.Test 𝟏} (h : t ∈ C.below 𝟏 1) : ∃ c : ℂ, t = c • C.point 𝟏 X.generic 1 :=
  ⟨C.degreeOn 𝟏 X.generic t, by rw [← map_smul, smul_eq_mul, mul_one, point_degreeOn z generic_le h]⟩

theorem pow_gen {g : X.G} (a : X.Ample g) {x : X.Point} (h : x ∈ C.Z) :
    ∃ n : ℕ, 0 < n ∧ (chern g ^ x.dim : Module.End ℂ _) (C.gen 𝟏 x 1) = (n : ℂ) • C.point 𝟏 x 1 := by
  have p := x.number_pos (l := .replicate x.dim g) (by simp) (by simp [a])
  have e := C.prod_chern_gen (ρ := 𝟏) h (l := .replicate x.dim g) (by simp) 1
  lift x.number (.replicate x.dim g) to ℕ using p.le with n
  exact ⟨n, by omega, by simpa [Nat.cast_smul_eq_nsmul] using e⟩

theorem total_pos {g : X.G} (a : X.Ample g) {V : X.Mod} (o : V.IsCoherentSupportedIn C.Z) {w : X.Point} (m : w ∈ X.supp V) (top : ∀ x ∈ X.supp V, x.dim ≤ w.dim) :
    ∃ n : ℕ, 0 < n ∧ total ((chern g ^ w.dim : Module.End ℂ _) (C.of 𝟏 (fun _ => 1) V)) = n := by
  have dom : C.Z ⊆ C.dom 𝟏 fun _ => 1 := fun _ z => ⟨z, fun _ _ => rfl⟩
  suffices ∃ n : ℕ, (w ∈ X.supp V → 0 < n) ∧ total ((chern g ^ w.dim : Module.End ℂ _) (C.of 𝟏 (fun _ => 1) V)) = n by simpa [m] using this
  refine o.induction (P := fun V => ∃ n : ℕ, (w ∈ X.supp V → 0 < n) ∧ total ((chern g ^ w.dim : Module.End ℂ _) (C.of 𝟏 (fun _ => 1) V)) = n)
    (fun N n => ⟨0, by simp [n.supp_eq, of_null n]⟩) (fun x s d => ?_) ?_
  · have z := o.supp s
    rw [← twist_of (x.over.on_dom (dom z)), of_sheaf (dom z),
      sub_eq_zero.1 ((map_sub ..).symm.trans (pow_eq_zero g (twist_gen_sub (C := C) (ρ := 𝟏) d x 1) (top x s)))]
    obtain l | e := (top x s).lt_or_eq
    · exact ⟨0, fun h => absurd (Point.dim_anti ((x.over.twist d).on.supp h)) l.not_ge, by
        rw [pow_eq_zero g (gen_mem_below l _) le_rfl]; simp⟩
    · obtain ⟨n, p, h⟩ := pow_gen a z
      exact ⟨n, fun _ => p, by rw [← e, h, map_smul, total_point z]; simp⟩
  · rintro U N W o e ⟨i, hi, ei⟩ ⟨j, hj, ej⟩
    refine ⟨i + j, fun s => ?_, by rw [(C.isAdditive_of 𝟏 _).ext (o.mono dom) e, map_add, map_add, ei, ej, Nat.cast_add]⟩
    obtain ⟨u, v, -, e, -⟩ := e
    exact (supp_subset_of_exact (f := u.hom) (g := v.hom) e s).elim (fun s => Nat.add_pos_left (hi s) _) fun s => Nat.add_pos_right _ (hj s)

theorem total_pull {p : ℕ} [CharP k p] [Fact p.Prime] [C.Smooth] [D.Smooth] [X.Integral] [Y.Integral] (f : D.Hom C) [f.Linear] {e : ℕ}
    (d : Y.dim = X.dim + e) {g : Y.G} (a : Y.Ample g) {x : X.Point} (z : x ∈ C.Z) (c : IsMax x) (s : ∃ y, f.pt y = x)
    (fl : f.FlatOn {y | x ≤ f.pt y}) : ∃ n : ℕ, 0 < n ∧ total ((chern g ^ e : Module.End ℂ _) (f.pull (C.point 𝟏 x 1))) = n := by
  have b : f.pull (C.point 𝟏 x 1) ∈ D.below 𝟏 (e + 1) := f.pull_mem_below (point_mem_below x 1) (by omega)
  have supp (y) : y ∈ Y.supp (Y.O.quot (x.ideal.map f.ring)) ↔ x ≤ f.pt y := by rw [supp_quot_ring]; exact f.le_pt.symm
  obtain ⟨y, hy⟩ := s
  obtain ⟨v, -, -, hv, l⟩ := f.exists_fibre_le (Y.generic_le y)
  obtain ⟨_, ⟨w, m, rfl⟩, top⟩ := BddAbove.exists_isGreatest_of_nonempty (S := Point.dim '' {y | x ≤ f.pt y})
    ⟨Y.dim, Set.forall_mem_image.2 fun y _ => y.dim_le⟩ ⟨_, y, hy.ge, rfl⟩
  obtain ⟨n, pos, h⟩ := total_pos (C := D) a (.of_finite fun y m => f.mem_Z.2 (mem_Z_of_le z ((supp y).1 m))) ((supp w).2 m)
    fun y m => top ⟨y, (supp y).1 m, rfl⟩
  have : f.pull (C.point 𝟏 x 1) = D.of 𝟏 (fun _ => 1) (Y.O.quot (x.ideal.map f.ring)) := by
    have dom : x ∈ C.dom 𝟏 fun _ => 1 := ⟨z, fun _ _ => rfl⟩
    rw [point_of_isMax c, ← of_sheaf dom, f.pull_sheaf_of_flatOn dom fl]; rfl
  rw [← this] at h
  obtain rfl : w.dim = e := by
    have := top ⟨v, (hv.trans hy).ge, rfl⟩
    have := (f.pt Y.generic).dim_le
    rw [dim_generic] at l
    by_contra
    rw [pow_eq_zero g b (by omega), map_zero] at h
    exact pos.ne (mod_cast h)
  exact ⟨n, pos, h⟩

end RamanujanBound.Variety.Blow
