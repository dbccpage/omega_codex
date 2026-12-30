import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Defs

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
variable {n : ℕ} {c c' : Chain n} {t t' : ℝ} {u : Euc (Fin n)} {v w : Fin n → ℤ} {x : Fin n → 𝔸}

@[simp] theorem ι_apply (i) : ι v i = v i := rfl
@[simp] theorem diag_apply (i) : diag v i = v i := rfl
@[simp] theorem real_diag : real (diag v) = ι v := by ext; simp
theorem diag_eq : diag v = rat fun i => v i := by ext1; simp
theorem finite_diag_mem (v) : finite (diag v) ∈ lattice (Fin n) 1 := mem_lattice_one.2 fun i => by simp
theorem ι_injective : Function.Injective (ι (n := n)) := fun _ _ e => funext fun i => by simpa using congr($e i)
@[simp] theorem ι_eq_zero : ι v = 0 ↔ v = 0 := map_eq_zero_iff _ ι_injective
@[simp] theorem ι_mem (v) : ι v ∈ grid n := ⟨v, rfl⟩
@[simp] theorem age_zero : age c 0 = 0 := by simp [age]
theorem age_eq (z : v ≠ 0) : age c v = start c - enter c (ι v) := by simp [age, z]

theorem cell_eq (a : (Window.sym 1).Cell n) : a = 0 := Subsingleton.elim (α := Fin n → ZMod 1) ..

theorem mem_atoms {x : (Window.sym 1).Point n} : x ∈ c.atoms (.sym 1) t ↔ x.1 ∈ points c t := by
  rw [atoms, Window.mem_image, cell_eq x.2]
  simp only [Window.inCell_zero, Nat.cast_one]
  exact ⟨fun ⟨y, a, b⟩ => ⟨_, b, rfl, a⟩, fun ⟨y, a, b, d⟩ => ⟨_, d, by simpa [← b]⟩⟩

variable (c) in
theorem points_mono : Monotone (points c) := fun _ _ l _ ⟨x, m, h⟩ => ⟨x, c.group_mono 1 l m, h⟩

theorem mem_points_of_forall_gt (h : ∀ t' > t, u ∈ points c t') : u ∈ points c t :=
  (mem_atoms (x := (u, 0))).1 (c.mem_atoms_of_forall_gt _ fun t' l => mem_atoms.2 (h t' l))

variable (c) in
theorem bddBelow_points (z : u ≠ 0) : BddBelow {t | u ∈ points c t} := by
  have k := c.eventually_disjoint_stab ((isCompact_lattice (q := 1)).image (f := vec u) (by fun_prop))
    fun ⟨_, _, e⟩ => z (by simpa using congrArg real e)
  obtain ⟨a, h, m⟩ := (((c.tendsto_radius 1).eventually k).and (c.eventually_mem_times 1)).exists
  refine ⟨a, fun t p => le_of_not_ge fun l => ?_⟩
  obtain ⟨x, g, rfl, i⟩ := points_mono c l p
  exact h x (c.group_of_mem m ▸ g) ⟨_, i, vec_real_finite x⟩

theorem mem_points_iff {s} (z : u ≠ 0) (m : u ∈ points c s) : u ∈ points c t ↔ enter c u ≤ t :=
  ⟨fun h => csInf_le (bddBelow_points c z) h, fun h => mem_points_of_forall_gt fun _ l =>
    let ⟨_, p, k⟩ := exists_lt_of_csInf_lt ⟨s, m⟩ (h.trans_lt l); points_mono c k.le p⟩

theorem points_smul (g k) : WithLp.toLp 2 (g.1 *ᵥ u) ∈ points (join g k • c) t ↔ u ∈ points c (t + c.G ((join g k)⁻¹ • origin n)) := by
  refine (mem_atoms (x := movePoint g (GeneralLinearGroup.map (Window.sym 1).residue k) (u, 0))).symm.trans (.trans ?_ (mem_atoms (x := (u, 0))))
  rw [smul_atoms]
  exact AddSubgroup.mem_map_iff_mem (Function.LeftInverse.injective (movePoint_inv _ _))

theorem enter_smul (g k) (z : u ≠ 0) (m : u ∈ points c t) :
    enter (join g k • c) (WithLp.toLp 2 (g.1 *ᵥ u)) = enter c u - c.G ((join g k)⁻¹ • origin n) := eq_of_forall_ge_iff fun a => by
  rw [sub_le_iff_le_add, ← mem_points_iff z m, ← points_smul]
  refine (mem_points_iff (s := t - c.G ((join g k)⁻¹ • origin n)) (fun e => z ?_) (by simpa [points_smul])).symm
  have := congrArg (fun w : Euc (Fin n) => g⁻¹.1 *ᵥ w) e
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, WithLp.ofLp_zero, mulVec_zero, WithLp.ofLp_eq_zero] using this

theorem data_congr (z : c.z = c'.z) (t : c.times 1 = c'.times 1) (p : points c = points c') : (Stays c ↔ Stays c') ∧ enter c = enter c' ∧
    start c = start c' ∧ stop c = stop c' ∧ duration c = duration c' ∧ age c = age c' := by
  have s : stay c (grid n) = stay c' (grid n) := by simp [stay, t, p]
  refine ⟨⟨fun h => ⟨z ▸ h.1, s ▸ h.2⟩, fun h => ⟨z ▸ h.1, s ▸ h.2⟩⟩, ?_⟩
  simp [funext_iff, age, enter, duration, start, stop, s, p]

theorem same_data (e : Same c c') : (Stays c ↔ Stays c') ∧ points c = points c' ∧ enter c = enter c' ∧ start c = start c' ∧ stop c = stop c' ∧
    duration c = duration c' ∧ age c = age c' ∧ Accurate c = Accurate c' := by
  have p : points c = points c' := by ext1; simp only [points, e.group 1]
  obtain ⟨a, b, d, f, g, h⟩ := data_congr e.z (e.times 1) p
  exact ⟨a, p, b, d, f, g, h, by ext1; simp only [Accurate, e.group 1, d]⟩

theorem bddBelow_stay : BddBelow (stay c (grid n)) :=
  have : NeZero n := ⟨c.dim_ne_zero⟩
  (bddBelow_points c (u := ι 1) (by simp)).mono fun _ h => h.2.ge (ι_mem _)

theorem ordConnected_stay {L} : (stay c L).OrdConnected :=
  ⟨fun _ a _ b _ m => ⟨c.isLowerSet_times 1 m.2 b.1, (b.2 ▸ points_mono c m.2).antisymm (a.2 ▸ points_mono c m.1)⟩⟩

theorem eventually_notMem_points (h : u ∉ points c t) : ∀ᶠ a in 𝓝 t, u ∉ points c a := by
  obtain ⟨a, l, m⟩ : ∃ a > t, u ∉ points c a := by contrapose! h; exact mem_points_of_forall_gt h
  exact (eventually_le_nhds l).mono fun _ k p => m (points_mono c k p)

theorem exists_gt_stay (z : c.z = 0) (h : t ∈ stay c (grid n)) : ∃ a > t, a ∈ stay c (grid n) := by
  obtain ⟨b, l, m⟩ := ((c.isOpen_times 1).eventually_mem h.1).exists_gt
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).image (f := WithLp.toLp 2) (by fun_prop)).isBounded.exists_norm_le
  have e := (((c.finite_atoms (.sym 1) z m R).image Prod.fst).inter_of_left (points c t)ᶜ).eventually_all.2 fun u p => eventually_notMem_points p.2
  obtain ⟨a, k, e, i⟩ := (e.and (eventually_le_nhds l)).exists_gt
  have g := h.2 ▸ points_mono c k.le
  refine ⟨a, k, c.isLowerSet_times 1 i m, le_antisymm (fun u p => by_contra fun o => ?_) g⟩
  have q := sub_mem p (g (ι_mem fun i => ⌊u i⌋))
  refine e _ ⟨⟨(_, 0), ⟨mem_atoms.2 (points_mono c i q), hR _ ⟨fun i => Int.fract (u i), ?_, rfl⟩⟩, rfl⟩, fun r => o ?_⟩ q
  · exact ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  · simpa using add_mem (h.2.le r) (ι_mem fun i => ⌊u i⌋)

theorem start_le (h : t ∈ stay c (grid n)) : start c ≤ t := csInf_le bddBelow_stay h

namespace Stays
variable (s : Stays c)
include s

theorem start_mem : start c ∈ stay c (grid n) := by
  obtain ⟨t, h⟩ := s.nonempty
  refine ⟨c.isLowerSet_times 1 (start_le h) h.1, (h.2 ▸ points_mono c (start_le h)).antisymm fun u m => mem_points_of_forall_gt fun a l => ?_⟩
  obtain ⟨b, k, l⟩ := exists_lt_of_csInf_lt s.nonempty l
  exact points_mono c l.le (k.2.ge m)

theorem mem_points (z : v ≠ 0) : ι v ∈ points c t ↔ start c - age c v ≤ t := by
  rw [age_eq z, sub_sub_cancel, mem_points_iff (by simpa) (s.start_mem.2.ge (ι_mem v))]

theorem age_nonneg (v) : 0 ≤ age c v := by
  obtain rfl | z := eq_or_ne v 0
  · simp
  · simpa using (s.mem_points z).1 (s.start_mem.2.ge (ι_mem v))

theorem grid_le_iff : grid n ≤ points c t ↔ start c ≤ t := by
  refine ⟨fun h => (le_total _ t).elim id fun l => ?_, fun l => s.start_mem.2 ▸ points_mono c l⟩
  exact start_le ⟨c.isLowerSet_times 1 l s.start_mem.1, h.antisymm' (s.start_mem.2 ▸ points_mono c l)⟩

end Stays
end FormsAsCovers.Tube
