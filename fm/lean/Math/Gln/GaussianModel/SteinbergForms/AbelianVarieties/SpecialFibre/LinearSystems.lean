import Gln.GaussianModel.SteinbergForms.AbelianVarieties.IntegralModels
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries
open scoped Pointwise

section
variable {T T' T'' σ ι κ R : Type} [CommRing R] [Fintype ι] [Fintype κ] {S S' U U' : Submodule R (T → MvPowerSeries σ R)}

theorem pullSys_mul (φ : T → T') (ψ : Germ σ κ R) (S S') : pullSys φ ψ (S * S') = pullSys φ ψ S * pullSys φ ψ S' := Submodule.map_mul ..
theorem pullSys_pow (φ : T → T') (ψ : Germ σ κ R) (S) (k : ℕ) : pullSys φ ψ (S ^ k) = pullSys φ ψ S ^ k := Submodule.map_pow ..
theorem pullSys_one (φ : T → T') (ψ : Germ σ κ R) : pullSys φ ψ 1 = 1 := Submodule.map_one _

theorem pullSys_pullSys (φ : T → T') (ψ : Germ σ ι R) (φ' : T' → T'') (ψ' : Germ ι κ R) (S) :
    pullSys φ ψ (pullSys φ' ψ' S) = pullSys (fun a => φ' (φ a)) (ψ'.comp ψ) S := by
  rw [pullSys, pullSys, ← Submodule.map_comp]; congr 1; ext1 f; ext1 a; simp [Germ.comp_pull]

theorem pullSys_id (S : Submodule R (T → MvPowerSeries ι R)) : pullSys (fun a => a) .id S = S := by
  convert Submodule.map_id S; ext1 f; ext1 a; simp

namespace Below

theorem of_smul_le {u : T → MvPowerSeries σ R} (i : IsUnit u) (h : u • S ≤ S') : Below S S' :=
  fun _ => ⟨u, fun a _ => i.apply a, fun _ m => h (Submodule.smul_mem_pointwise_smul _ _ _ m)⟩

theorem of_le (h : S ≤ S') : Below S S' := fun _ => ⟨1, by simp, fun f m => by simpa using h m⟩

theorem of_le_smul {u : T → MvPowerSeries σ R} (i : IsUnit u) (h : S ≤ u • S') : Below S S' := fun _ => by
  obtain ⟨u, rfl⟩ := i
  refine ⟨u⁻¹.1, fun a _ => u⁻¹.isUnit.apply a, fun f m => ?_⟩
  obtain ⟨g, m, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 (h m)
  simpa

@[refl] protected theorem refl (S : Submodule R (T → MvPowerSeries σ R)) : Below S S := of_le le_rfl

@[trans] protected theorem trans (h : Below S S') (k : Below S' U) : Below S U := fun s =>
  let ⟨u, i, h⟩ := h s; let ⟨v, j, k⟩ := k s
  ⟨v * u, fun a m => (j a m).mul (i a m), fun f m => mul_assoc v u f ▸ k _ (h f m)⟩

instance : Trans (Below (T := T) (σ := σ) (R := R)) Below Below := ⟨Below.trans⟩

protected theorem mul (h : Below S S') (k : Below U U') : Below (S * U) (S' * U') := fun s =>
  let ⟨u, i, h⟩ := h s; let ⟨v, j, k⟩ := k s
  ⟨u * v, fun a m => (i a m).mul (j a m), fun _ m => Submodule.mul_induction_on m
    (fun f a g b => mul_mul_mul_comm u f v g ▸ Submodule.mul_mem_mul (h f a) (k g b)) fun f g a b => mul_add _ f g ▸ add_mem a b⟩

protected theorem pow (h : Below S S') (k : ℕ) : Below (S ^ k) (S' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

protected theorem pull {S S' : Submodule R (T' → MvPowerSeries κ R)} (h : Below S S') (φ : T → T') (ψ : Germ σ κ R) :
    Below (pullSys φ ψ S) (pullSys φ ψ S') := fun s => by
  classical
  obtain ⟨u, i, h⟩ := h (s.image φ)
  refine ⟨pullJets φ ψ u, fun a m => (i _ (Finset.mem_image_of_mem _ m)).map ψ.pull, ?_⟩
  rintro _ ⟨f, m, rfl⟩
  exact ⟨_, h f m, map_mul (pullJets φ ψ) ..⟩

theorem one_iff : Below 1 S ↔ ∀ s : Finset T, ∃ f ∈ S, ∀ a ∈ s, IsUnit (f a) := forall_congr' fun _ => exists_congr fun u =>
  ⟨fun h => ⟨by simpa using h.2 1 (Submodule.one_le.1 le_rfl), h.1⟩, fun h => ⟨h.2, fun f m => by
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 m
    rw [mul_comm, ← Algebra.smul_def]; exact S.smul_mem _ h.1⟩⟩

theorem mul_right (h : Below 1 U) (S) : Below S (S * U) := by simpa using (Below.refl S).mul h
theorem mul_left (h : Below 1 U) (S) : Below S (U * S) := mul_comm S U ▸ h.mul_right S

theorem one_pull {S : Submodule R (T' → MvPowerSeries κ R)} (h : Below 1 S) (φ : T → T') (ψ : Germ σ κ R) : Below 1 (pullSys φ ψ S) :=
  pullSys_one φ ψ ▸ h.pull φ ψ

theorem pull_zero (S : Submodule R (T' → MvPowerSeries κ R)) (b) : Below (pullSys (fun _ : T => b) (0 : Germ σ κ R) S) 1 := of_le <| by
  rintro _ ⟨f, -, rfl⟩
  exact Submodule.mem_one.2 ⟨constantCoeff (f b), by ext1; simp [MvPowerSeries.algebraMap_apply]⟩

end Below
end

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {R : Type} [CommRing R] {p : ℕ} {A : Torus V ι} {Λ : Submodule ℤ V}

namespace Scheme
variable (X : Scheme A Λ p R) {H H' : Matrix ι ι ℂ} {S S' : Submodule R (tame Λ p → MvPowerSeries ι R)}

theorem one_below (h : A.Ample Λ H) : Below 1 (X.Θ H) := Below.one_iff.2 (X.exists_unit h)

theorem mul_mem (h : A.Ample Λ H) (h' : A.Ample Λ H') {f g} (a : f ∈ X.Θ H) (b : g ∈ X.Θ H') : f * g ∈ X.Θ (H + H') :=
  X.mul_le h h' (Submodule.mul_mem_mul a b)

theorem pow_le (h : A.Ample Λ H) {k : ℕ} (z : 0 < k) : X.Θ H ^ k ≤ X.Θ (k • H) := by
  induction k, z using Nat.le_induction with
  | base => simp
  | succ k z ih => rw [pow_succ, succ_nsmul]; exact (mul_le_mul' ih le_rfl).trans (X.mul_le (h.nsmul z) h)

theorem below_of_sub (h : A.Ample Λ H) (h' : A.Ample Λ (H' - H)) : Below (X.Θ H) (X.Θ H') :=
  ((X.one_below h').mul_right _).trans (.of_le (by simpa using X.mul_le h h'))

structure Regular (S : Submodule R (tame Λ p → MvPowerSeries ι R)) : Prop where
  free : Below 1 S
  bounded : ∃ H, A.Ample Λ H ∧ Below S (X.Θ H)

theorem regular (h : A.Ample Λ H) : X.Regular (X.Θ H) := ⟨X.one_below h, H, h, .refl _⟩

theorem regular_one [A.HasCM] [Λ.IsLattice ℚ] : X.Regular 1 := ⟨.refl _, (A.exists_ample Λ).imp fun _ h => ⟨h, X.one_below h⟩⟩

variable {X}

theorem Regular.mul (a : X.Regular S) (b : X.Regular S') : X.Regular (S * S') :=
  let ⟨_, h, x⟩ := a.2; let ⟨_, k, y⟩ := b.2
  ⟨by simpa using a.1.mul b.1, _, h.add k, (x.mul y).trans (.of_le (X.mul_le h k))⟩

theorem Regular.of_below (a : X.Regular S') (f : Below 1 S) (b : Below S S') : X.Regular S := ⟨f, a.2.imp fun _ h => ⟨h.1, b.trans h.2⟩⟩

theorem Regular.pow (a : X.Regular S) (k : ℕ) : X.Regular (S ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact a.of_below (.refl _) a.1
  | succ k ih => rw [pow_succ]; exact ih.mul a

theorem Regular.eventually (a : X.Regular S) (h : A.Ample Λ H) : ∀ᶠ k : ℕ in .atTop, Below S (X.Θ (k • H)) :=
  let ⟨_, g, x⟩ := a.2
  (h.eventually_sub g.1.1 g.2).mono fun _ e => x.trans (X.below_of_sub g e)

variable (X)

theorem below_square (h : A.Ample Λ H) {T σ : Type} (f g : T → tame Λ p) (x y : X.law.Pt σ) :
    Below (pullSys (f + g) (x + y).germ (X.Θ H) * pullSys (f - g) (x - y).germ (X.Θ H))
      (pullSys f x.germ (X.Θ (2 • H)) * pullSys g y.germ (X.Θ (2 • H))) := by
  obtain ⟨u, i, l⟩ := X.square h
  have := (Below.of_smul_le i l).pull (fun a => (f a, g a)) (.pair x.germ y.germ)
  simp only [pullSys_mul, pullSys_pullSys, Law.sub_comp, Germ.inl_comp, Germ.inr_comp] at this
  exact this

end Scheme
end SteinbergForms.Abelian
