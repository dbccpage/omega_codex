import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.Laurent
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Main

namespace RamanujanBound.Formal.Periodic
open AddMonoidAlgebra ENNReal Filter Topology
open LinearMap (mulRight)

theorem le_of_frequently {A B : ℝ≥0∞} {d : ℕ} (r : ℕ) (h : ∃ᶠ q : ℕ in atTop, (q ^ d : ℕ) * A ≤ ((q + r) ^ d : ℕ) * B) : A ≤ B := by
  have t : Tendsto (fun q : ℕ => (1 + r * (q : ℝ≥0∞)⁻¹) ^ d * B) atTop (𝓝 ((1 + r * 0) ^ d * B)) :=
    ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow
      ((ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (by simp)).const_add 1)) (by simp)
  simp only [mul_zero, add_zero, one_pow, one_mul] at t
  refine ge_of_tendsto_of_frequently t ((h.and_eventually (eventually_ne_atTop 0)).mono fun q ⟨l, n⟩ => ?_)
  rw [← ENNReal.mul_le_mul_iff_right (a := q ^ d) (by simp [n]) (by simp), ← mul_assoc, ← mul_pow, mul_add, mul_left_comm,
    ENNReal.mul_inv_cancel (by simpa) (by simp)]
  simpa using l

variable {R : Type*} [Ring R] {d : ℕ} {P Q : Ideal (Laurent R d)} {y z : Laurent R d}

variable (R d) in
noncomputable abbrev Low : Submodule R (Laurent R d) := LaurentSupportedIn R {α | toLex α ≤ 0}

theorem shift_mem_low {S : Set (Grid d)} {α : Grid d} (h : z ∈ LaurentSupportedIn R S) (l : ∀ β ∈ S, toLex β ≤ toLex α) :
    single (-α) 1 * z ∈ Low R d :=
  shift_mem_on h fun β b => neg_add_nonpos_iff.2 (l β b)

theorem lex_induction {P : Finset (Grid d) → Prop} (empty : P ∅)
    (insert : ∀ α S, α ∉ S → (∀ β ∈ S, toLex β ≤ toLex α) → P S → P (insert α S)) (S : Finset (Grid d)) : P S :=
  Finset.induction_on_max_value (α := Lex (Grid d)) toLex S empty insert

variable [RankRing R]

noncomputable def density (P : Ideal (Laurent R d)) : ℝ≥0∞ := dim R ((P.restrictScalars R ⊓ Low R d).map (co 0))

theorem density_mono (h : P ≤ Q) : density P ≤ density Q := dim_mono (Submodule.map_mono (inf_le_inf_right _ h))

theorem density_ne_top : density P ≠ ⊤ := ne_top_of_le_ne_top dim_ne_top (dim_submodule_le _)

theorem density_le {A B n : ℝ≥0∞} (h : ∀ z ∈ P, z ∈ Low R d → A + n * dim R (R ∙ z.coeff 0) ≤ B) : A + n * density P ≤ B := by
  have : density P ≤ ⨆ z : ↥(P.restrictScalars R ⊓ Low R d), dim R (R ∙ z.1.coeff 0) := by
    rw [density, dim_eq_iSup_fg]
    refine iSup₂_le fun I f => iSup_le fun l => ?_
    obtain ⟨e, -, rfl⟩ := exists_idempotent f
    obtain ⟨z, m, rfl⟩ := l (Submodule.mem_span_singleton_self e)
    exact le_iSup_of_le ⟨z, m⟩ le_rfl
  grw [this, ENNReal.mul_iSup, ENNReal.add_iSup]
  exact iSup_le fun z => h z z.2.1 z.2.2

theorem dim_le_density (P : Ideal (Laurent R d)) (T : Finset (Grid d)) :
    dim R ↥(P.restrictScalars R ⊓ LaurentSupportedIn R (T : Set (Grid d))) ≤ T.card * density P := by
  induction T using lex_induction with
  | empty => rw [LaurentSupportedIn, supported_eq_span_single, Finset.coe_empty, Set.image_empty, Submodule.span_empty, inf_bot_eq]; simp
  | insert α T n l ih =>
    rw [← dim_map_add (co α), Finset.card_insert_of_notMem n, add_comm T.card, Nat.cast_add, add_mul, Nat.cast_one, one_mul]
    refine add_le_add (dim_mono ?_) ((dim_mono ?_).trans ih)
    · rintro _ ⟨z, m, rfl⟩
      exact ⟨single (-α) 1 * z, ⟨P.mul_mem_left _ m.1, shift_mem_low m.2 (by simpa using l)⟩, by simp⟩
    · refine fun z m => ⟨m.1.1, mem_on.2 fun β b => (Finset.mem_insert.1 (mem_on.1 m.1.2 β b)).resolve_left ?_⟩
      rintro rfl; exact b m.2

theorem le_dim_multiples (h : z ∈ Low R d) (S : Finset (Grid d)) :
    S.card * dim R (R ∙ z.coeff 0) ≤ dim R ((LaurentSupportedIn R (S : Set (Grid d))).map (mulRight R z)) := by
  induction S using lex_induction with
  | empty => simp
  | insert α S n l ih =>
    rw [← dim_map_add (co (R := R) α), Finset.card_insert_of_notMem n, add_comm S.card, Nat.cast_add, add_mul, Nat.cast_one, one_mul]
    refine add_le_add (dim_mono ?_) (ih.trans (dim_mono (le_inf (Submodule.map_mono (supported_mono (by simp))) ?_)))
    · exact (Submodule.span_singleton_le_iff_mem ..).2 ⟨_, ⟨single α 1, single_mem_on (by simp) 1, rfl⟩, by simp⟩
    · rintro _ ⟨f, m, rfl⟩
      refine mem_supported'.1 (mul_mem_on m h (U := {β | toLex β < toLex α}) fun β b γ c => ?_) α (lt_irrefl (toLex α))
      exact (add_le_of_nonpos_right (a := toLex β) c).trans_lt ((l β b).lt_of_ne fun e => n (toLex.injective e ▸ b))

theorem dim_map_le_dim_map {M N N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup N'] [Module R M] [Module R N] [Module R N']
    {A : Submodule R M} (f : M →ₗ[R] N) {g : M →ₗ[R] N'} (h : ∀ x ∈ A, f x = 0 → g x = 0) : dim R (A.map g) ≤ dim R (A.map f) := by
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict, ← dim_congr (LinearMap.quotKerEquivRange _),
    ← dim_congr (LinearMap.quotKerEquivRange _)]
  have l : (f.domRestrict A).ker ≤ (g.domRestrict A).ker := fun x => h x x.2
  exact dim_le_of_surjective (Submodule.factor l) (Submodule.factor_surjective l)

theorem count {z' : Laurent R d} (S S' T : Finset (Grid d)) (hz : z ∈ P) (hz' : z' ∈ P) (lz : z ∈ Low R d) (ly : y ∈ Low R d)
    (s : ∀ f ∈ LaurentSupportedIn R (S : Set (Grid d)), f * z ∈ LaurentSupportedIn R (T : Set (Grid d)))
    (s' : ∀ f ∈ LaurentSupportedIn R (S' : Set (Grid d)), f * z' ∈ LaurentSupportedIn R (T : Set (Grid d)))
    (h : ∀ f ∈ LaurentSupportedIn R (S : Set (Grid d)), ∀ f' ∈ LaurentSupportedIn R (S' : Set (Grid d)), f * z = f' * z' → f' * y = 0) :
    S'.card * dim R (R ∙ y.coeff 0) + S.card * dim R (R ∙ z.coeff 0) ≤ T.card * density P := by
  let A := (LaurentSupportedIn R (S : Set (Grid d))).map (mulRight R z)
  refine le_trans ?_ ((dim_map_add A.mkQ _).trans_le (dim_le_density P T))
  refine add_le_add ((le_dim_multiples ly S').trans ?_) ((le_dim_multiples lz S).trans (dim_mono (le_inf ?_ A.ker_mkQ.ge)))
  · refine (dim_map_le_dim_map (A.mkQ ∘ₗ mulRight R z') fun f' m' e => ?_).trans (dim_mono ?_)
    · obtain ⟨f, m, e⟩ := (Submodule.Quotient.mk_eq_zero A).1 e
      exact h f m f' m' e
    · rintro _ ⟨f, m, rfl⟩
      exact ⟨f * z', ⟨P.mul_mem_left f hz', s' f m⟩, rfl⟩
  · rintro _ ⟨f, m, rfl⟩
    exact ⟨P.mul_mem_left f hz, s f m⟩

noncomputable def moved (P : Ideal (Laurent R d)) (a g : Laurent R d) : Ideal (Laurent R d) :=
  (Submodule.map (mulRight _ a) P).comap (mulRight _ g)

theorem add_density_moved {a g : Laurent R d} (hg : ∀ f, f * g = 0 → f = 0) (hz : z ∈ P) (lz : z ∈ Low R d) (e : z * a = 0) :
    dim R (R ∙ z.coeff 0) + density (moved P a g) ≤ density P := by
  rw [← one_mul (density (moved P a g))]
  refine density_le fun y ⟨z', hz', (e' : z' * a = y * g)⟩ ly => ?_
  obtain ⟨r, b, b'⟩ := ((eventually_mem_on z).and (eventually_mem_on z')).exists
  refine le_of_frequently (d := d) (2 * r) (.of_forall fun q => ?_)
  have s : ∀ α ∈ box d 0 q, ∀ β ∈ ball d r, α + β ∈ box d (-r) (q + r) := by
    simp only [mem_box, mem_ball, Pi.add_apply]; grind
  have := count (box d 0 q) (box d 0 q) (box d (-r) (q + r)) hz hz' lz ly (fun f m => mul_mem_on m b s) (fun f m => mul_mem_on m b' s)
    fun f _ f' _ h => hg _ (by rw [mul_assoc, ← e', ← mul_assoc, ← h, mul_assoc, e, mul_zero])
  rwa [card_box q (by simp), card_box (q + 2 * r) (by omega), ← mul_add, add_comm, ← one_mul (dim R (R ∙ y.coeff 0))] at this

theorem density_moved {a g : Laurent R d} (hg : ∀ f, f * g = 0 → f = 0) : density (moved P a g) ≤ density P :=
  le_add_self.trans (add_density_moved hg (zero_mem _) (zero_mem _) (zero_mul a))

theorem eq_zero_of_density_le {a g : Laurent R d} (hg : ∀ f, f * g = 0 → f = 0) (h : density P ≤ density (moved P a g))
    (hz : z ∈ P) (e : z * a = 0) : z = 0 := by
  by_contra n
  obtain ⟨α, m, l⟩ := z.coeff.support.exists_max_image toLex (by simpa)
  have := (add_density_moved (a := a) hg (P.mul_mem_left (single (-α) 1) hz)
    (shift_mem_low (S := z.coeff.support) (fun _ => id) l) (by rw [mul_assoc, e, mul_zero])).trans (h.trans (zero_add _).ge)
  rw [ENNReal.add_le_add_iff_right density_ne_top, nonpos_iff_eq_zero, dim_eq_zero_iff, Submodule.subsingleton_iff_eq_bot] at this
  exact Finsupp.mem_support_iff.1 m (by simpa using this)

theorem density_map_up (q : ℕ) [NeZero q] : density (P.map (up q)) ≤ density P := by
  have k : ∀ z ∈ P.map (up q), ∀ f, down q (f * z) ∈ P := fun z m => by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨v, m, rfl⟩ := m; exact fun f => down_mul_up (q := q) (f := f) (g := v) ▸ P.mul_mem_left _ m
    | zero => simp
    | add _ _ _ _ a b => exact fun f => by simpa [mul_add] using add_mem (a f) (b f)
    | smul c _ _ a => exact fun f => by simpa [mul_assoc] using a (f * c)
  refine dim_mono ?_
  rintro _ ⟨z, m, rfl⟩
  refine ⟨down q z, ⟨by simpa using k z m.1 1, mem_on.2 fun α n => ?_⟩, by simp [coeff_down]⟩
  exact (nsmul_nonpos_iff (x := toLex α) (NeZero.ne q)).1 (mem_on.1 m.2 (q • α) n)

end RamanujanBound.Formal.Periodic
