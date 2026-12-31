import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Shear
namespace SteinbergRankThree.Isogeny.Layers.Sheaf
open Filter Topology
open scoped UpperHalfPlane Nat
variable {S M ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [Fintype ι] {s t v : ι → ℤ}
  {f : Bool} {τ : Bool → ℍ} {u : ℝ} (F : Sheaf S M ι τ)

theorem thin_le_comap (u : ℝ) (z : v ≠ 0) (o : v ⬝ᵥ s = 0) (n : t ⬝ᵥ s ≠ 0) (a c y : ℂ) : F.thin u t a ≤ (F.thin u t a).comap ((F.Γ false v).T c y) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨s', m, b, l, Φ, k, rfl⟩
  obtain ⟨j, m, l, Ψ, k, e⟩ := (F.eventually_shear (r := 1) (u := u) (f := true) (f' := false) nofun k (dot_ne l) (dotProduct_comm t s ▸ n) (by rwa [mul_one])).exists
  exact Submodule.subset_span ⟨(j ! : ℤ) • s, m, 0, by rwa [mul_one] at l, fun p q => (F.Γ false v).T c y (Ψ p q),
    ⟨fun x => F.T_comp_mem (.mixed Bool.false_ne_true z (ne_zero_of_dot (dot_ne l)).1 (by rw [dotProduct_smul, o, smul_zero])) (k.1 x) ..,
      fun x => F.T_comp_mem (.of_dot z o n) (k.2 x) ..⟩, by simp [e]⟩

variable [HasDim S] [FinMod S M] [Nontrivial ι]

theorem le_comap_hull {H : Submodule S M} (z : t ≠ 0)
    (h : ∀ v s, v ≠ 0 → v ⬝ᵥ s = 0 → t ⬝ᵥ s ≠ 0 → ∀ y, H ≤ H.comap ((F.Γ f v).T 0 y)) (c y : ℂ) : H ≤ (hull H).comap ((F.Γ f t).T c y) := by
  obtain ⟨v, z', o⟩ := exists_orthogonal t
  let B := H.map (.pi fun _ : ℂ => .id)
  have a := F.le_realDim_plane B z (f := f) (ρ := 0) (C := 2) (realDim_nonneg B) ((eventually_gt_atTop 0).frequently.mono fun n p => ⟨2, 0, by simp, ?_⟩) 1 c
  · let H' := (plane (F.Γ f t 1 c) B).map ((.proj 0 : (ℂ → M) →ₗ[S] M) ∘ₗ .proj 0)
    have b {Φ} (m : Φ ∈ plane (F.Γ f t 1 c) B) (y) : Φ y 0 ∈ H ∧ ∀ x, Φ y x = Φ y 0 := by obtain ⟨w, k, e⟩ := m.2 y; simpa [← e] using k
    refine (le_hull_of_realDim_le (A := H') (Submodule.map_le_iff_le_comap.2 fun _ m => (b m 0).1) ?_).trans (hull_le_comap _ ?_)
    · rw [realDim_map_of_injective fun _ _ e => congrFun e 0] at a
      refine (le_of_eq_of_le (by simp) a).trans (realDim_map_eq fun Φ m e => ?_).ge
      exact (F.flat f z).plane_eq_zero m (y := fun _ : Unit => 0) Subsingleton.pairwise le_rfl fun _ => funext fun x => ((b m 0).2 x).trans e
    · rintro _ ⟨Φ, m, rfl⟩; simpa [(F.flat f z).T_apply (m.1 0)] using (b m y).1
  have := (F.flat f (smul_ne_zero (by omega : (n : ℤ) ≠ 0) z)).finDim_plane B
  have k : Compatible f v f ((n : ℤ) • t - v) := .of_dot z' o (by simp [-zsmul_eq_mul, -natCast_zsmul, o, z, p.ne'])
  refine realDim_mono ?_
  rintro _ ⟨w, m, rfl⟩
  refine ⟨fun y _ => (F.Γ f ((n : ℤ) • t - v)).T 0 y ((F.Γ f v).T 0 y w),
    ⟨fun _ => by simpa using F.shear_mem k.symm ((F.flat f z').T_mem 0 w) 0, fun y =>
      ⟨_, h _ ((v ⬝ᵥ v) • t + (n * t ⬝ᵥ t) • v) k.right ?_ ?_ y (h v t z' o (by simpa) y m), rfl⟩⟩,
    funext fun _ => ((F.flat f k.right).T_zero ..).trans ((F.flat f z').T_zero ..)⟩
  all_goals simp only [dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct, dotProduct_comm t v, o, smul_eq_mul]
  · ring
  · simp [z, z']

theorem values_le_hull (u : ℝ) (z : t ≠ 0) (c : ℂ) : F.values u ≤ hull (F.thin u t c) := by
  refine (F.values_le_thin u z).trans (iSup_le fun c' => Submodule.span_le.2 ?_)
  rintro _ ⟨s, m, a, l, Φ, k, rfl⟩
  replace k := flip_mem ((F.flat false z).plane_shift (flip_mem k) (c - c'))
  rw [Int.cast_one, one_mul, add_sub_cancel] at k
  have := F.le_comap_hull z (fun _ _ p q r => F.thin_le_comap u p q r c 0) c (c' - c) (Submodule.subset_span ⟨s, m, a, l, _, k, rfl⟩)
  rw [Submodule.mem_comap, (F.flat false z).T_apply (k.2 0)] at this
  simpa using this

theorem le_realDim_plane_one (h : F.values u = ⊤) (z : s ⬝ᵥ t ≠ 0) (m : ℕ) (a c : ℂ) :
    (m - u * (s ⬝ᵥ t : ℤ) ^ 2) * size S M ≤ realDim (plane (F.Γ true s m a) (F.Γ false t 1 c)) := by
  obtain ⟨zs, zt⟩ := ne_zero_of_dot z
  obtain p | p := (realDim_nonneg (⊤ : Submodule S M)).eq_or_lt
  · simp [size, ← p]
  refine le_of_tendsto ((tendsto_id.const_mul _).mono_left (nhdsWithin_le_nhds (s := .Iio (size S M)))) ?_
  filter_upwards [Ioo_mem_nhdsLT p] with r ⟨p, l⟩
  rw [size, ← top_unique (h ▸ F.values_le_hull u zt c), realDim_hull] at l
  have := (F.flat false zt).finDim 1 c
  have q (n : ℕ) := F.flat true (smul_ne_zero (by positivity : (n ! : ℤ) ≠ 0) zs)
  have (n : ℕ) := (q n).finDim_plane (F.Γ false t 1 c)
  let k (n : ℕ) := ⌊u * (s ⬝ᵥ t : ℤ) ^ 2 * n ! ^ 2⌋ + 2
  refine F.le_realDim_plane _ zs (C := 2) p.le (factorial_tendsto_atTop.frequently (Eventually.frequently ?_)) m a
  refine (eventually_lt_realDim (B := fun n => ((plane (F.Γ true ((n ! : ℤ) • s) (k n) 0) (F.Γ false t 1 c)).map (.proj 0)).map (.proj 0)) ?_ l).mono
    fun n l => ⟨k n, 0, by simp [k, Int.floor_le], l.le.trans (realDim_map_le ..)⟩
  rintro _ ⟨s', m, b, l, Φ, o, rfl⟩
  filter_upwards [F.eventually_shear (r := 1) (u := u) (f := true) (f' := false) nofun o (dot_ne l) z (by rwa [mul_one])] with n ⟨m, l, Ψ, o, e⟩
  rw [smul_dotProduct, smul_eq_mul] at l; push_cast at l
  obtain ⟨X, o, e'⟩ := (q n).plane_pad o (d' := k n) (by simp only [k, add_le_add_iff_right, Int.le_floor]; push_cast; linarith) 0 0
  exact ⟨_, ⟨X, o, e'.trans e⟩, rfl⟩
