import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.SumsAndDistance

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open Real Triangles Angles

variable {C ι : Type*} [Triangles C] [DecidableEq ι] [AddAction (ι → ℤ) C] {σ ρ : Angles C} {a b : ι → ℤ} {k : ι} {θ x y : ℝ} {E : C}

@[ext] theorem Angles.ext (p : ∀ E, σ.Z E = ρ.Z E) (q : ∀ θ E, σ.χ θ E = ρ.χ θ E) : σ = ρ :=
  le_antisymm (And.intro p fun θ E => (q θ E).le) (And.intro (fun E => (p E).symm) fun θ E => (q θ E).ge)

namespace Lines

variable (𝓛 : Lines C ι)

abbrev step (k : ι) : ι → ℤ := Pi.single k 1

def twist (a : ι → ℤ) (σ : Angles C) : Angles C where
  Z E := σ.Z (a +ᵥ E)
  χ θ E := σ.χ θ (a +ᵥ E)
  Z_add T := σ.Z_add (𝓛.tri a T)
  χ_le T := σ.χ_le (𝓛.tri a T)
  χ_zero θ := by rw [𝓛.vadd_zero, χ_zero]
  χ_shift θ E := by rw [← 𝓛.shift_vadd, χ_shift]
  convex _ := σ.convex _
  χ_atBot _ := σ.χ_atBot _
  χ_atTop _ := σ.χ_atTop _

abbrev pair (k : ι) (σ : Angles C) : Angles C := σ + 𝓛.twist (step k) σ

structure Fresh (k : ι) (σ : Angles C) : Prop where
  cuts : σ.HasCuts
  null {E : C} : (∀ a : ι → ℤ, a k = 0 → 𝓛.base.mass (a +ᵥ E) = 0) → σ.mass E = 0

variable {𝓛}

@[simp] theorem twist_Z : (𝓛.twist a σ).Z E = σ.Z (a +ᵥ E) := rfl
@[simp] theorem twist_χ : (𝓛.twist a σ).χ θ E = σ.χ θ (a +ᵥ E) := rfl
@[simp] theorem twist_mass : (𝓛.twist a σ).mass E = σ.mass (a +ᵥ E) := rfl
@[simp] theorem twist_above : (𝓛.twist a σ).above θ E = σ.above θ (a +ᵥ E) := rfl
@[simp] theorem twist_below : (𝓛.twist a σ).below θ E = σ.below θ (a +ᵥ E) := rfl
@[simp] theorem twist_zero : 𝓛.twist 0 σ = σ := by ext <;> simp
theorem twist_twist : 𝓛.twist a (𝓛.twist b σ) = 𝓛.twist (b + a) σ := by ext <;> simp [add_vadd]

theorem pair_comm (j k : ι) : 𝓛.pair j (𝓛.pair k σ) = 𝓛.pair k (𝓛.pair j σ) := by
  ext <;> simp [vadd_comm (step j) (step k)] <;> ring

theorem moves_twist (H : Moves σ ρ x y) (a : ι → ℤ) : Moves (𝓛.twist a σ) (𝓛.twist a ρ) x y := fun s p =>
  let ⟨M, p, H⟩ := H s p
  ⟨M, p, fun θ t E => H θ t (a +ᵥ E)⟩

theorem moves_pair (H : Moves σ ρ x y) (k : ι) : Moves (𝓛.pair k σ) (𝓛.pair k ρ) x y :=
  (((Moves.of_le le_rfl).left.trans H).add ((Moves.of_le le_rfl).right.trans (moves_twist H _))).mono

theorem euler_le (𝓛 : Lines C ι) (σ : Angles C) (k : ι) (θ : ℝ) (E : C) : σ.above θ (step k +ᵥ E) ≤ 2 * σ.above θ E + σ.above (θ + π) (-step k +ᵥ E) ∧
    σ.below θ (step k +ᵥ E) ≤ 2 * σ.below θ E + σ.below (θ + π) (-step k +ᵥ E) := by
  obtain ⟨D, S, T⟩ := 𝓛.euler k E
  constructor
  · grw [σ.above_le T.next, σ.above_le S, above_shift, two_mul]
  · grw [σ.below_le T.next, σ.below_le S, below_shift, two_mul]

theorem moves_second : Moves (𝓛.pair k σ) (𝓛.twist (step k) (𝓛.twist (step k) σ)) (-π) 0 := by
  refine .of_bound two_pos (fun θ E => ?_) fun θ E => ?_ <;> simp only [twist_below, twist_above, add_below, add_above, add_zero]
  · grw [(𝓛.euler_le σ k _ _).2, neg_vadd_vadd, neg_add_cancel_right]
    linarith [σ.below_nonneg θ E, σ.below_mono (step k +ᵥ E) (show θ + -π ≤ θ by linarith [pi_pos])]
  · grw [(𝓛.euler_le σ k _ _).1, neg_vadd_vadd]
    linarith [σ.above_nonneg θ E, σ.above_anti E (show θ ≤ θ + π by linarith [pi_pos])]

theorem Fresh.exists_free (H : 𝓛.Fresh k σ) (E : C) (θ : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ F R, Tri F E R ∧ σ.above θ F ≤ ε ∧ σ.below θ R ≤ ε ∧ σ.mass (-step k +ᵥ F) = 0 := by
  obtain ⟨A, Q, c⟩ := H.cuts.exists_isCut E θ p
  obtain ⟨F, N, T, z⟩ := 𝓛.beilinson k A
  obtain ⟨R, U, V⟩ := assoc T c.tri
  have := H.null fun a => (z a).2
  refine ⟨F, R, U, ?_, ?_, H.null fun a e => ?_⟩
  · linarith [σ.above_le T.prev θ, c.above_le, σ.above_le_mass θ (shift.symm N), σ.mass_unshift N]
  · linarith [σ.below_le V θ, c.below_le, σ.below_le_mass θ N]
  · rw [vadd_vadd]; exact (z _).1 (by simp [e])

theorem Fresh.pair (H : 𝓛.Fresh k σ) : (𝓛.pair k σ).HasCuts := fun E θ ε p => by
  obtain ⟨F, R, S, a, b, z⟩ := H.exists_free E θ (ε := ε / 4) (by positivity)
  obtain ⟨G, Q, T, a', b', z'⟩ := H.exists_free (step k +ᵥ R) θ (ε := ε / 4) (by positivity)
  have T := 𝓛.tri (-step k) T
  rw [neg_vadd_vadd] at T
  obtain ⟨B, U, V⟩ := coassoc S T
  refine ⟨_, _, V, le_trans (above_anti _ _ (le_add_of_nonneg_right p.le)) ((above_le _ U θ).trans ?_),
    le_trans (below_mono _ _ (sub_le_self θ p.le)) ?_⟩ <;> simp only [add_above, add_below, twist_above, twist_below, vadd_neg_vadd]
  · linarith [(𝓛.euler_le σ k θ F).1, σ.above_le_mass (θ + π) (-step k +ᵥ F), σ.above_le_mass θ (-step k +ᵥ G)]
  · linarith [σ.below_le T.next θ, σ.below_le_mass θ (shift (-step k +ᵥ G)), σ.mass_shift (-step k +ᵥ G)]

end Lines

end SteinbergRankThree.Picard.Slices
