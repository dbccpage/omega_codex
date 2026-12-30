import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.Homomorphisms
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.NewtonOverconvergence

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian Submodule MvPowerSeries Filter

section
variable {R O O' : Type} [CommRing R] [CommRing O] [CommRing O'] [Algebra R O] [Algebra R O'] {π c : R} {S S' U U' : Submodule R O}

def Under (c : R) (S S' : Submodule R O) : Prop := ∃ u, IsUnit u ∧ ∀ f ∈ S, u * f ∈ S' ⊔ multiples c

theorem under_iff : Under c S S' ↔ ∃ u, IsUnit u ∧ (R ∙ u) * S ≤ S' ⊔ multiples c := by
  simp [Under, SetLike.le_def, mem_span_singleton_mul]

theorem under_zero : Under 0 S S' ↔ ∃ u, IsUnit u ∧ ∀ f ∈ S, u * f ∈ S' := by simp [Under]

namespace Under

theorem of_le (h : S ≤ S') : Under c S S' := ⟨1, isUnit_one, fun _ m => mem_sup_left (by simpa using h m)⟩

theorem mono (h : Under c S S') (d : π ∣ c) : Under π S S' := h.imp fun _ h => ⟨h.1, fun f m => sup_le_sup_left (multiples_le d) S' (h.2 f m)⟩

theorem weaken (h : Under 0 S S') : Under c S S' := h.mono (dvd_zero c)

protected theorem mul (a : Under c S S') (b : Under c U U') : Under c (S * U) (S' * U') := by
  obtain ⟨u, i, a⟩ := under_iff.1 a
  obtain ⟨v, j, b⟩ := under_iff.1 b
  exact under_iff.2 ⟨_, i.mul j, by rw [← Set.singleton_mul_singleton, ← span_mul_span, mul_mul_mul_comm]; exact mul_le_mod a b⟩

protected theorem trans (a : Under c S S') (b : Under c S' U) : Under c S U := by
  obtain ⟨u, i, a⟩ := under_iff.1 a
  obtain ⟨v, j, b⟩ := under_iff.1 b
  exact under_iff.2 ⟨_, j.mul i, by
    rw [← Set.singleton_mul_singleton, ← span_mul_span, mul_assoc]; exact (mul_le_mod le_sup_left a).trans (sup_le b le_sup_right)⟩

protected theorem pow (a : Under c S S') : ∀ n : ℕ, Under c (S ^ n) (S' ^ n)
  | 0 => .of_le le_rfl
  | n + 1 => (a.pow n).mul a

protected theorem map (a : Under c S S') (ψ : O →ₐ[R] O') : Under c (S.map ψ.toLinearMap) (S'.map ψ.toLinearMap) := by
  obtain ⟨u, i, a⟩ := a
  refine ⟨_, i.map ψ, ?_⟩
  rintro _ ⟨f, m, rfl⟩
  obtain ⟨y, m⟩ := mem_sup_multiples.1 (a f m)
  exact mem_sup_multiples.2 ⟨ψ y, _, m, by simp⟩

end Under
end

variable {V W ι κ α T R : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] [CommRing R] {p : ℕ}
  {A : Torus V ι} {B : Torus W κ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {H H' : Matrix ι ι ℂ} {π : R}

def restrict (s : α → T) : (T → MvPowerSeries ι R) →ₐ[R] α → MvPowerSeries ι R := AlgHom.pi fun a => Pi.evalAlgHom R _ (s a)

omit [Fintype ι] in
@[simp] theorem restrict_apply (s : α → T) (f : T → MvPowerSeries ι R) (a) : restrict s f a = f (s a) := rfl

omit [Fintype ι] in
theorem under_of_below [Finite α] {S S' : Submodule R (T → MvPowerSeries ι R)} (h : Below S S') (s : α → T) :
    Under 0 (S.map (restrict s).toLinearMap) (S'.map (restrict s).toLinearMap) := by
  obtain ⟨u, i, l⟩ := h (Set.finite_range s).toFinset
  exact under_zero.2 ⟨restrict s u, Pi.isUnit_iff.2 fun a => i _ (by simp), by rintro _ ⟨f, m, rfl⟩; exact ⟨_, l f m, rfl⟩⟩

omit [Fintype ι] in
theorem isUnit_iff_residue [IsLocalRing R] {f : MvPowerSeries ι R} : IsUnit f ↔ IsLocalRing.residue R (constantCoeff f) ≠ 0 := by
  rw [isUnit_iff_constantCoeff, IsLocalRing.residue_ne_zero_iff_isUnit]

variable (X : Scheme A Λ p R) (s : α → tame Λ p)

abbrev sec (H : Matrix ι ι ℂ) : Submodule R (α → MvPowerSeries ι R) := (X.Θ H).map (restrict s).toLinearMap

theorem exists_smul_eq (h : A.Ample Λ H) {f} (m : f ∈ X.Θ H) {a} (d : ∀ i, π ∣ coeff i (f a)) : ∃ g ∈ X.Θ H, π • g = f := by
  obtain ⟨c, r⟩ := X.exists_retraction h
  obtain ⟨ρ, e⟩ := r 1 one_pos a
  choose g d using d
  refine ⟨ρ (g ·.1), by simpa using (ρ (g ·.1)).2, .trans ?_ congr($(e ⟨f, by simpa⟩).1)⟩
  rw [← Submodule.coe_smul, ← map_smul]; simp only [d]; rfl

theorem below_translate (h : A.Ample Λ H) (c) : Below (pullSys (· + c) .id (X.Θ H)) (X.Θ (2 • H)) := by
  have := ((Below.mul_right ((X.one_below h).one_pull _ _) _).trans (X.below_square h (fun a => a) (fun _ => c) ⟨.id⟩ 0)).trans
    ((Below.refl _).mul (.pull_zero _ _))
  rwa [add_zero, mul_one, pullSys_id] at this

variable {X s} in
theorem mul_mem_sec (h : A.Ample Λ H) (h' : A.Ample Λ H') {f g} : f ∈ sec X s H → g ∈ sec X s H' → f * g ∈ sec X s (H + H') := by
  rintro ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, X.mul_mem h h' a b, rfl⟩

theorem sec_mul_le (h : A.Ample Λ H) (h' : A.Ample Λ H') : sec X s H * sec X s H' ≤ sec X s (H + H') := mul_le.2 fun _ a _ => mul_mem_sec h h' a

theorem ample_add_nsmul (h : A.Ample Λ H) (h' : A.Ample Λ H') : ∀ n : ℕ, A.Ample Λ (H + n • H')
  | 0 => by simpa
  | n + 1 => h.add (h'.nsmul n.succ_pos)

theorem mul_pow_le (h : A.Ample Λ H) (h' : A.Ample Λ H') : ∀ n : ℕ, X.Θ H * X.Θ H' ^ n ≤ X.Θ (H + n • H')
  | 0 => by simp
  | n + 1 => by grw [_root_.pow_succ, ← mul_assoc, mul_pow_le h h' n, X.mul_le (ample_add_nsmul h h' n) h', succ_nsmul, add_assoc]

theorem sec_mul_pow_le (h : A.Ample Λ H) (h' : A.Ample Λ H') (n : ℕ) : sec X s H * sec X s H' ^ n ≤ sec X s (H + n • H') := by
  rw [← Submodule.map_pow, ← Submodule.map_mul]; exact Submodule.map_mono (mul_pow_le X h h' n)

theorem eventually_normal (h : A.Ample Λ H) : ∀ᶠ k : ℕ in atTop, ∀ n > 0, X.Θ (n • k • H) = X.Θ (k • H) ^ n := by
  obtain ⟨c, l⟩ := X.le_mul (fun _ : Fin 1 => H) fun _ => h
  have (k) (z : c ≤ k) (j : ℕ) : X.Θ ((k + j) • H) ≤ X.Θ (k • H) * X.Θ H ^ j := by
    induction j with
    | zero => simp
    | succ j i => grw [_root_.pow_succ, ← mul_assoc, ← i, ← add_assoc, succ_nsmul]; simpa using l (fun _ => k + j) 0 (by omega)
  filter_upwards [eventually_gt_atTop c] with k z n o
  refine le_antisymm ?_ (X.pow_le (h.nsmul (by omega)) o)
  induction n, o using Nat.le_induction with
  | base => simp
  | succ n o i => grw [smul_smul, add_one_mul, this _ (z.le.trans (Nat.le_mul_of_pos_left _ o)), mul_smul, i, X.pow_le h (by omega), _root_.pow_succ]

theorem fg_Θ (h : A.Ample Λ H) : (X.Θ H).FG := let ⟨_, b, _⟩ := X.exists_basis h; Module.Finite.iff_fg.1 (.of_basis b)

variable [Finite α]

theorem exists_unit (h : A.Ample Λ H) : ∃ θ ∈ sec X s H, IsUnit θ :=
  let ⟨f, m, u⟩ := X.exists_unit h (Set.finite_range s).toFinset; ⟨_, ⟨f, m, rfl⟩, Pi.isUnit_iff.2 fun a => u _ (by simp)⟩

theorem under_mul_sec (h : A.Ample Λ H) (S) : Under π S (sec X s H * S) :=
  let ⟨θ, m, u⟩ := exists_unit X s h; ⟨θ, u, fun _ n => mem_sup_left (mul_mem_mul m n)⟩

variable [A.HasCM] [Λ.IsLattice ℚ]

def reg : Subalgebra R (α → MvPowerSeries ι R) where
  carrier := {x | ∃ H, A.Ample Λ H ∧ ∃ θ ∈ sec X s H, IsUnit θ ∧ θ * x ∈ sec X s H}
  mul_mem' := fun ⟨_, h, _, m, u, a⟩ ⟨_, k, _, n, v, b⟩ =>
    ⟨_, h.add k, _, mul_mem_sec h k m n, u.mul v, by convert mul_mem_sec h k a b using 1; ring⟩
  add_mem' := fun ⟨_, h, _, m, u, a⟩ ⟨_, k, _, n, v, b⟩ =>
    ⟨_, h.add k, _, mul_mem_sec h k m n, u.mul v, by convert add_mem (mul_mem_sec h k a n) (mul_mem_sec h k m b) using 1; ring⟩
  algebraMap_mem' r := let ⟨H, h⟩ := A.exists_ample Λ; let ⟨θ, m, u⟩ := exists_unit X s h
    ⟨H, h, θ, m, u, by rw [mul_comm, ← Algebra.smul_def]; exact smul_mem _ _ m⟩

theorem reg_translate (c) : reg X (s · + c) = reg X s := by
  have (s : α → tame Λ p) (c) : reg X (s · + c) ≤ reg X s := by
    rintro x ⟨H, h, θ, m, u, n⟩
    obtain ⟨v, i, l⟩ := under_zero.1 (under_of_below (below_translate X h c) s)
    have {f} : f ∈ sec X (s · + c) H → v * f ∈ sec X s (2 • H) := by rintro ⟨f, m, rfl⟩; exact l _ ⟨_, ⟨f, m, rfl⟩, by ext1; simp⟩
    exact ⟨_, h.nsmul two_pos, _, this m, i.mul u, mul_assoc v .. ▸ this n⟩
  exact (this s c).antisymm (by simpa using this (s · + c) (-c))

variable {X s} in
theorem exists_denominator {U : Submodule R (α → MvPowerSeries ι R)} (g : U.FG) (l : U ≤ (reg X s).toSubmodule) :
    ∃ H, A.Ample Λ H ∧ ∃ θ ∈ sec X s H, IsUnit θ ∧ ∀ x ∈ U, θ * x ∈ sec X s H := by
  induction U, g using fg_induction with
  | singleton x =>
    obtain ⟨H, h, θ, m, u, n⟩ := l (mem_span_singleton_self x)
    exact ⟨H, h, θ, m, u, fun y m => by obtain ⟨r, rfl⟩ := mem_span_singleton.1 m; rw [mul_smul_comm]; exact smul_mem _ _ n⟩
  | sup _ _ _ _ a b =>
    obtain ⟨_, h, _, m, u, a⟩ := a (le_sup_left.trans l)
    obtain ⟨_, k, _, n, v, b⟩ := b (le_sup_right.trans l)
    refine ⟨_, h.add k, _, mul_mem_sec h k m n, u.mul v, fun _ z => ?_⟩
    obtain ⟨x, i, y, j, rfl⟩ := Submodule.mem_sup.1 z
    convert add_mem (mul_mem_sec h k (a x i) n) (mul_mem_sec h k m (b y j)) using 1; ring

theorem local_reg [IsLocalRing R] [IsDomain R] (z : π ≠ 0) (n : π ∈ IsLocalRing.maximalIdeal R) : Local π (reg X s) where
  unit y := by simp only [Pi.isUnit_iff, isUnit_iff_residue]; simp [-IsLocalRing.residue_eq_zero_iff, (IsLocalRing.residue_eq_zero_iff _).2 n]
  div := by
    rintro x ⟨H, h, θ, m, u, f, i, e⟩
    obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty α
    · exact Subsingleton.elim 0 x ▸ zero_mem _
    rw [mul_smul_comm] at e
    obtain ⟨g, k, rfl⟩ := exists_smul_eq X (π := π) h i (a := s a) fun d => ⟨_, congr(coeff d ($e a))⟩
    exact ⟨H, h, θ, m, u, g, k, by ext a d; exact mul_left_cancel₀ z congr(coeff d ($e a))⟩
  inv := fun ⟨H, h, θ, m, u, n⟩ e => ⟨H, h, _, n, u.mul (.of_mul_eq_one _ e), by rwa [mul_assoc, e, mul_one]⟩

variable {X s} [B.HasCM] [Λ'.IsLattice ℚ] {Y : Scheme B Λ' p R} {s' : α → tame Λ' p} {ψ : (α → MvPowerSeries κ R) →ₐ[R] α → MvPowerSeries ι R}

theorem Under.exists_ratio (l : Local π (reg X s)) {S} (h : Under π (Submodule.map ψ.toLinearMap S) (sec X s H)) {θ} (m : θ ∈ S) (u : IsUnit θ) :
    ∃ θ' ∈ sec X s H, ∃ v, θ' * v = 1 ∧ ∀ x, θ * x ∈ S → ψ x ∈ (R ∙ v) * sec X s H ⊔ multiples π := by
  obtain ⟨w, i, h⟩ := h
  obtain ⟨y, n⟩ := mem_sup_multiples.1 (h (ψ θ) ⟨_, m, rfl⟩)
  obtain ⟨v, e⟩ := (l.unit y (i.mul (u.map ψ))).exists_right_inv
  refine ⟨_, n, v, e, fun x m => ?_⟩
  obtain ⟨z, n⟩ := mem_sup_multiples.1 (h (ψ (θ * x)) ⟨_, m, rfl⟩)
  refine mem_sup_multiples.2 ⟨v * (z - y * ψ x), mem_span_singleton_mul.2 ⟨_, n, ?_⟩⟩
  simp only [Algebra.smul_def, map_mul] at e ⊢; linear_combination ψ x * e

theorem ratio_le_reg (h : A.Ample Λ H) {θ v} (m : θ ∈ sec X s H) (e : θ * v = 1) : (R ∙ v) * sec X s H ≤ (reg X s).toSubmodule := fun x n => by
  obtain ⟨f, n, rfl⟩ := mem_span_singleton_mul.1 n
  exact ⟨H, h, θ, m, .of_mul_eq_one _ e, by rwa [← mul_assoc, e, one_mul]⟩

theorem Unramified.under_pow {y} (r : Unramified π y (reg Y s')) (l : Local π (reg X s)) (hy : ∀ x ∈ y, ψ x ∈ reg X s)
    (hψ : ∀ K, B.Ample Λ' K → ∃ H, A.Ample Λ H ∧ Under π ((sec Y s' K).map ψ.toLinearMap) (sec X s H)) {K} (k : B.Ample Λ' K) (h : A.Ample Λ H)
    (le : Under π ((sec Y s' K).map ψ.toLinearMap) (sec X s H)) :
    ∃ G, A.Ample Λ G ∧ ∀ n D : ℕ, Under (π ^ D) ((sec Y s' K).map ψ.toLinearMap ^ n) (sec X s H ^ n * sec X s G ^ D) := by
  obtain ⟨θ, m, u⟩ := exists_unit Y s' k
  obtain ⟨v, e⟩ := u.exists_right_inv
  obtain ⟨θ', m', v', e', le⟩ := le.exists_ratio l m u
  obtain ⟨U, g, b, c⟩ := r.pow_le l ψ hy (fun x ⟨K, k, θ, m, u, n⟩ => let ⟨H, h, le⟩ := hψ K k; let ⟨_, m, _, e, le⟩ := le.exists_ratio l m u
      sup_le_sup_right (ratio_le_reg h m e) (multiples π) (le x n))
    ((fg_span_singleton v).mul ((fg_Θ Y k).map _)) (ratio_le_reg k m e) (one_le.2 (mem_span_singleton_mul.2 ⟨_, m', (mul_comm ..).trans e'⟩))
    (ratio_le_reg h m' e') (by
      rintro _ ⟨x, n, rfl⟩
      obtain ⟨f, n, rfl⟩ := mem_span_singleton_mul.1 n
      exact le _ (by rwa [← mul_assoc, e, one_mul]))
  obtain ⟨G, a, w, -, i, d⟩ := exists_denominator g b
  refine ⟨G, a, fun n D => .trans (.pow (.map ⟨v, .of_mul_eq_one_right _ e, fun f m => mem_sup_left (mul_mem_mul (mem_span_singleton_self v) m)⟩ ψ) n)
    (.trans ⟨1, isUnit_one, fun f m => (one_mul f).symm ▸ c n D m⟩ (.mul (.pow ⟨θ', .of_mul_eq_one _ e', fun x n => mem_sup_left ?_⟩ n)
      (.pow ⟨w, i, fun f m => mem_sup_left (d f m)⟩ D)))⟩
  obtain ⟨f, n, rfl⟩ := mem_span_singleton_mul.1 n
  rwa [← mul_assoc, e', one_mul]

end SteinbergForms.Deform.Sections
