import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.BalancedConjugate

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Filter Kronecker
variable {ι κ G : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Semisimple (ρ : G → Matrix ι ι ℂ) : Prop := ∀ W, Stable ρ W → ∃ W', Stable ρ W' ∧ IsCompl W W'

def Harmonic (ρ : G → Matrix ι ι ℂ) : Prop := ∀ᶠ S : Finset G in atTop, ∃ x y : Matrix ι ι ℂ, y * x = 1 ∧ Balanced fun s : S => x * ρ s * y

section
variable {ρ : G → Matrix ι ι ℂ} {σ : G → Matrix κ κ ℂ}

theorem Harmonic.one : Harmonic fun _ : G => (1 : Matrix ι ι ℂ) := .of_forall fun _ => ⟨1, 1, by simpa using .one⟩

theorem Harmonic.kronecker (a : Harmonic ρ) (b : Harmonic σ) : Harmonic fun g => ρ g ⊗ₖ σ g := by
  filter_upwards [a, b] with S ⟨x, y, h, a⟩ ⟨x', y', h', b⟩
  exact ⟨x ⊗ₖ x', y ⊗ₖ y', by simpa [← mul_kronecker_mul, h, h'] using a.kronecker b⟩

theorem Harmonic.blocks (a : Harmonic ρ) (b : Harmonic σ) : Harmonic fun g => fromBlocks (ρ g) 0 0 (σ g) := by
  filter_upwards [a, b] with S ⟨x, y, h, a⟩ ⟨x', y', h', b⟩
  exact ⟨fromBlocks x 0 0 x', fromBlocks y 0 0 y', by simpa [fromBlocks_multiply, h, h'] using a.blocks b⟩

theorem card_eq {A : Matrix ι κ ℂ} (b : Function.Bijective A.mulVec) : Fintype.card κ = Fintype.card ι := by
  simpa using (LinearEquiv.ofBijective A.mulVecLin b).finrank_eq

theorem Harmonic.congr (a : Harmonic σ) {A : Matrix ι κ ℂ} (b : Function.Bijective A.mulVec) (h : ∀ g, ρ g * A = A * σ g) : Harmonic ρ := by
  have r := Fintype.equivOfCardEq (card_eq b).symm
  obtain ⟨B, i⟩ := mulVec_surjective_iff_exists_right_inverse.1 b.2
  have j : B * A = 1 := (mul_eq_one_comm_of_equiv r).1 i
  have e (g) : σ g = B * (ρ g * A) := by simp [h, ← Matrix.mul_assoc, j]
  filter_upwards [a] with S ⟨x, y, k, a⟩
  refine ⟨(x * B).submatrix r id, (A * y).submatrix id r, ?_, ?_⟩
  · rw [submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_assoc y]; simp [k, i]
  · convert a.submatrix r using 2 with s
    rw [show x * σ s * y = x * B * ρ s * (A * y) by simp [e, Matrix.mul_assoc]]; rfl

variable (ρ) in
theorem eventually_mem : ∀ᶠ S : Finset G in atTop, ∀ v (W : Submodule ℂ (ι → ℂ)), (∀ s : S, ρ s *ᵥ v ∈ W) → ∀ g, ρ g *ᵥ v ∈ W := by
  obtain ⟨κ, a, -, e, l⟩ := exists_linearIndependent' ℂ ρ
  have := l.finite
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop ({a i} : Finset G)] with S m v W h g
  exact (Submodule.span_le (p := W.comap ((mulVecBilin ℂ ℂ).flip v))).2 (Set.range_subset_iff.2 fun i => h ⟨a i, by simpa using m i⟩)
    (e.ge (Submodule.subset_span ⟨g, rfl⟩))

variable (ρ) in
theorem eventually_adjoint : ∀ᶠ S : Finset G in atTop, ∀ x y : Matrix ι ι ℂ, (Balanced fun s : S => x * ρ s * y) →
    ∀ W, Stable (fun g => x * ρ g * y) W → Stable (fun g => (x * ρ g * y)ᴴ) W := by
  filter_upwards [eventually_mem fun g => (ρ g)ᴴ] with S h x y b W w g v m
  simpa using h (xᴴ *ᵥ v) (W.comap yᴴ.mulVecLin) (fun s => by simpa using b.stable (fun s => w s) s v m) g

theorem Semisimple.of_adjoint (h : ∀ W, Stable ρ W → Stable (fun g => (ρ g)ᴴ) W) : Semisimple ρ := fun W s => by
  obtain ⟨m, E, n, w⟩ := exists_isometry W
  refine ⟨LinearMap.ker Eᴴ.mulVecLin, fun g v (m : Eᴴ *ᵥ v = 0) => show Eᴴ *ᵥ _ = 0 from ?_, Submodule.disjoint_def.2 fun v m z => ?_,
    codisjoint_iff_le_sup.2 fun v _ => Submodule.mem_sup.2 ⟨_, (w _).2 ⟨Eᴴ *ᵥ v, rfl⟩, _, ?_, add_sub_cancel _ _⟩⟩
  · simpa [← mulVec_mulVec, m] using congrArg (·ᴴ *ᵥ v) ((h W s).compress n w g)
  · obtain ⟨u, rfl⟩ := (w v).1 m
    simp [show u = 0 by simpa [n] using z]
  · simp [mulVec_sub, ← Matrix.mul_assoc, n]

end

variable [Group G] {ρ : G →* Matrix ι ι ℂ} {σ : G →* Matrix κ κ ℂ}

theorem Semisimple.subquotient (s : Semisimple ρ) (Φ : (ι → ℂ) →ₗ[ℂ] κ → ℂ) (h : ∀ v, ∃ u, ∀ g, Φ (ρ g *ᵥ u) = σ g *ᵥ v) : Semisimple σ := by
  intro W w
  obtain ⟨T, t⟩ : ∃ T : Submodule ℂ (ι → ℂ), ∀ u, u ∈ T ↔ ∀ g, Φ (ρ g *ᵥ u) = σ g *ᵥ Φ u :=
    ⟨⨅ g, LinearMap.eqLocus (Φ ∘ₗ (ρ g).mulVecLin) ((σ g).mulVecLin ∘ₗ Φ), by simp⟩
  have st : Stable ρ T := fun g u m => by simp [t, ← map_mul, (t u).1 m]
  obtain ⟨N, n, c⟩ := s (T ⊓ W.comap Φ) fun g u m => ⟨st g u m.1, by simpa [(t u).1 m.1] using w g _ m.2⟩
  refine ⟨(T ⊓ N).map Φ, ?_, Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro g _ ⟨u, m, rfl⟩; exact ⟨_, ⟨st g u m.1, n g u m.2⟩, (t u).1 m.1 g⟩
  · rintro _ w ⟨u, m, rfl⟩; simp [Submodule.disjoint_def.1 c.1 u ⟨m.1, w⟩ m.2]
  · obtain ⟨u, e⟩ := h v
    obtain rfl : Φ u = v := by simpa using e 1
    obtain ⟨a, b, p, q, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.2 u
    rw [map_add]
    exact Submodule.add_mem_sup p.2 ⟨b, ⟨(T.add_mem_iff_right p.1).1 ((t _).2 e), q⟩, rfl⟩

theorem Harmonic.semisimple (h : Harmonic ρ) : Semisimple ρ := by
  obtain ⟨S, ⟨x, y, i, b⟩, a⟩ := (h.and (eventually_adjoint ρ)).exists
  have c (z) : y * (x * z) = z := by rw [← mul_assoc, i, one_mul]
  let σ : G →* Matrix ι ι ℂ := ⟨⟨fun g => x * ρ g * y, by simpa using mul_eq_one_comm.1 i⟩, by simp [mul_assoc, c]⟩
  exact (Semisimple.of_adjoint (ρ := σ) (a x y b)).subquotient y.mulVecLin fun v => ⟨x *ᵥ v, by simp [σ, mul_assoc, c, i]⟩

theorem Semisimple.restrict (s : Semisimple ρ) {W} (h : Stable ρ W) : ∃ (m : ℕ) (E : Matrix ι (Fin m) ℂ) (σ : G →* Matrix (Fin m) (Fin m) ℂ),
    Semisimple σ ∧ (∀ g, ρ g * E = E * σ g) ∧ (∀ u, E *ᵥ u = 0 → u = 0) ∧ ∀ v, v ∈ W ↔ ∃ u, E *ᵥ u = v := by
  obtain ⟨m, E, n, w⟩ := exists_isometry W
  have c := h.compress n w
  refine ⟨m, E, ⟨⟨fun g => Eᴴ * ρ g * E, by simpa⟩, fun g k => ?_⟩, s.subquotient Eᴴ.mulVecLin fun v => ⟨E *ᵥ v, by simp [Matrix.mul_assoc]⟩, c,
    fun u z => by simpa [n] using congrArg (Eᴴ *ᵥ ·) z, w⟩
  simpa [Matrix.mul_assoc] using congrArg (Eᴴ * ρ g * ·) (c k)

theorem Semisimple.harmonic (s : Semisimple ρ) : Harmonic ρ := by
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ N ih
  by_cases! irr : ∀ W, Stable ρ W → W = ⊥ ∨ W = ⊤
  · filter_upwards [eventually_mem ρ] with S h
    exact exists_balanced (fun s => (Group.isUnit _).map ρ) fun W w => irr W fun g v m => h v W (w · v m) g
  obtain ⟨W, w, bot, top⟩ := irr
  obtain ⟨W', w', c⟩ := s W w
  obtain ⟨m, E, σ, t, h, i, w⟩ := s.restrict w
  obtain ⟨m', E', σ', t', h', i', w'⟩ := s.restrict w'
  have b : Function.Bijective (fromCols E E').mulVec := by
    refine ⟨(injective_iff_map_eq_zero (fromCols E E').mulVecLin).2 fun u z => ?_, fun v => ?_⟩
    · rw [mulVecLin_apply, fromCols_mulVec] at z
      have := Submodule.disjoint_iff_add_eq_zero.1 c.1 ((w _).2 ⟨_, rfl⟩) ((w' _).2 ⟨_, rfl⟩) z
      ext (j | j)
      exacts [congrFun (i _ this.1) j, congrFun (i' _ this.2) j]
    · obtain ⟨a, b, p, q, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.2 v
      obtain ⟨u, rfl⟩ := (w _).1 p
      obtain ⟨u', rfl⟩ := (w' _).1 q
      exact ⟨Sum.elim u u', by simp⟩
  have : m + m' = N := by simpa [e] using card_eq b
  have : m ≠ 0 := by rintro rfl; exact bot (by simp [Submodule.eq_bot_iff, w])
  have : m' ≠ 0 := by rintro rfl; exact top (eq_top_of_isCompl_bot (by rwa [← show W' = ⊥ by simp [Submodule.eq_bot_iff, w']]))
  exact ((ih m (by omega) t (by simp)).blocks (ih m' (by omega) t' (by simp))).congr b fun g => by simp [fromCols_mul_fromBlocks, h, h']

end GaussianFoundations.SlidingFunctions.Chevalley
