import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.Convolution

noncomputable section
namespace RamanujanBound.Cusp.Spectrum
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Bounded
open mixedEmbedding (mixedSpace)
open scoped Classical
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_le_iff Matrix.coe_units_inv
variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {k : GA n E}

def archGL : GL (Fin n) (mixedSpace E) →* GA n E := Units.map
  { toFun y := of fun i j => withArch (y i j) (if i = j then 1 else 0)
    map_one' := Matrix.ext fun i j => by apply Adele.ext <;> simp [one_apply]
    map_mul' x y := Matrix.ext fun i j => by apply Adele.ext <;> simp [mul_apply] }

theorem archGL_apply (y : GL (Fin n) (mixedSpace E)) (i j) : archGL y i j = withArch (y i j) (if i = j then 1 else 0) := rfl

@[simp] theorem compArch_archGL (y : GL (Fin n) (mixedSpace E)) : compArch (archGL y) = y :=
  Units.ext <| Matrix.ext fun i j => by rw [compArch_apply, archGL_apply, arch_withArch]

@[simp] theorem comp_archGL (y : GL (Fin n) (mixedSpace E)) : comp v (archGL y) = 1 :=
  Units.ext <| Matrix.ext fun i j => by simp [comp_apply, archGL_apply, one_apply]

@[fun_prop] theorem continuous_archGL : Continuous (archGL (n := n) (E := E)) :=
  .units_map _ (continuous_matrix fun i j => continuous_withArch (continuous_id.matrix_elem i j) continuous_const)

theorem commute_archGL (e : compArch k = 1) (y) : Commute (archGL y) k := GA.ext (by simp [e]) (by simp)

abbrev centre : Idele E →* GA n E := GeneralLinearGroup.scalar (Fin n)

theorem commute_centre (z : Idele E) (g : GA n E) : Commute (centre z) g := GeneralLinearGroup.scalar_commute z g

theorem centre_diag (a : Eˣ) : (centre (GaussianFoundations.Ideles.diag a) : GA n E) = global (GeneralLinearGroup.scalar _ a) := by
  rw [GeneralLinearGroup.map_scalar]; rfl

variable (E N) in
def multiple : NonUnitalSubring (Adele E) where
  carrier := small E N 0
  zero_mem' := by simp [small]
  neg_mem' := neg_mem_small.2
  add_mem' a b := by simpa using add_mem_small a b
  mul_mem' a b := by simpa using mul_mem_small a (small_subset_cube b)

theorem mem_multiple {x : Adele E} : x ∈ multiple N E ↔ arch x = 0 ∧ ∀ v, ‖ev v x‖ ≤ ‖(N : v.adicCompletion E)‖ :=
  and_congr_left' norm_le_zero_iff

variable (n E N) in
def principal : Subgroup (GA n E) := Submonoid.units
  { carrier := {k | ∀ i j, (k - 1) i j ∈ multiple N E}
    one_mem' := by simp
    mul_mem' {g h} a b i j := by
      rw [show g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) by noncomm_ring]
      exact add_mem (add_mem (a i j) (b i j)) (sum_mem fun l _ => mul_mem (a i l) (b l j)) }

theorem comp_sub_one (i j) : ((comp v k).1 - 1) i j = ev v ((k.1 - 1) i j) := by simp [comp_apply, one_apply]

theorem compArch_eq_one : compArch k = 1 ↔ ∀ i j, arch ((k.1 - 1) i j) = 0 := by
  rw [Units.ext_iff, ← Matrix.ext_iff]; simp [compArch_apply, one_apply, sub_eq_zero]

def Near (N : ℕ) (h : GL (Fin n) (v.adicCompletion E)) : Prop := ∀ i j, ‖(h.1 - 1) i j‖ ≤ ‖(N : v.adicCompletion E)‖

@[simp] theorem near_one : Near N (1 : GL (Fin n) (v.adicCompletion E)) := by simp [Near]

theorem mem_principal : k ∈ principal n N E ↔ compArch k = 1 ∧ ∀ v, Near N (comp v k) ∧ Near N (comp v k)⁻¹ := by
  have (k : GA n E) : (∀ i j, (k.1 - 1) i j ∈ multiple N E) ↔ compArch k = 1 ∧ ∀ v, Near N (comp v k) := by
    simp only [mem_multiple, compArch_eq_one, Near, comp_sub_one]
    exact ⟨fun h => ⟨fun i j => (h i j).1, fun v i j => (h i j).2 v⟩, fun h i j => ⟨h.1 i j, (h.2 · i j)⟩⟩
  refine ((this k).and (this k⁻¹)).trans ?_
  simp only [map_inv, inv_eq_one, forall_and]; tauto

theorem matrixAt_mem {h : GL (Fin n) (v.adicCompletion E)} (a : Near N h ∧ Near N h⁻¹) : matrixAt v h ∈ principal n N E :=
  mem_principal.2 ⟨by simp, fun w => by obtain rfl | ne := eq_or_ne w v <;> simp [*]⟩

theorem integral_sub_one (h : GL (Fin n) (v.adicCompletion E)) (i j) : h i j ∈ v.adicCompletionIntegers E ↔ ‖(h.1 - 1) i j‖ ≤ 1 := by
  rw [← mem_integers, Matrix.sub_apply, sub_eq_add_neg, add_mem_cancel_right (neg_mem _)]
  rw [one_apply]; split_ifs <;> simp

theorem comp_mem (m : k ∈ principal n N E) (v) : comp v k ∈ maximalCompact n v :=
  have h := (mem_principal.1 m).2 v
  mem_maximalCompact.2 fun i j =>
    ⟨(integral_sub_one ..).2 ((h.1 i j).trans (norm_nat_le ..)), (integral_sub_one ..).2 ((h.2 i j).trans (norm_nat_le ..))⟩

theorem matrixAt_mem_of_norm (e : ‖(N : v.adicCompletion E)‖ = 1) {h} (m : h ∈ maximalCompact n v) : matrixAt v h ∈ principal n N E :=
  matrixAt_mem <| by simpa only [Near, e, mem_maximalCompact, integral_sub_one, forall_and] using m

theorem isCompact_principal : IsCompact (principal n N E : Set (GA n E)) := Submonoid.units_isCompact <|
  (Homeomorph.subRight (1 : Matrix (Fin n) (Fin n) (Adele E))).isCompact_preimage.2 isCompact_small.matrix

theorem principal_le {M} (d : N ∣ M) : principal n M E ≤ principal n N E := Submonoid.units_mono fun _ h i j => small_mono d le_rfl (h i j)

theorem exists_principal_subset {V : Set (GA n E)} (m : V ∈ 𝓝 1) : ∃ N ≠ 0, (principal n N E : Set (GA n E)) ⊆ V := by
  have : Nonempty {N : ℕ // N ≠ 0} := ⟨1, one_ne_zero⟩
  obtain ⟨N, h⟩ := exists_subset_nhds_of_isCompact (V := fun N : {N : ℕ // N ≠ 0} => (principal n N E : Set (GA n E))) (U := V)
    (fun N M => ⟨⟨N * M, mul_ne_zero N.2 M.2⟩, principal_le (by simp), principal_le (by simp)⟩) (fun _ => isCompact_principal) <| mem_nhdsSet_iff_forall.2 fun k h => by
      rwa [show k = 1 from Units.ext <| sub_eq_zero.1 <| Matrix.ext fun i j => Specializes.eq <| specializes_iff_pure.2 <|
        hasBasis_small.ge_iff.2 fun N ne => small_mono dvd_rfl (by positivity) ((Set.mem_iInter.1 h ⟨N, ne⟩).1 i j)]
  exact ⟨N, N.2, h⟩

theorem eventually_principal (ne : N ≠ 0) : ∀ᶠ h : GA n E in 𝓝 1, (archGL (compArch h))⁻¹ * h ∈ principal n N E := by
  have : ∀ᶠ h : GA n E in 𝓝 1, ∀ i j, (h.1 - 1) i j ∈ multiples E N := eventually_all.2 fun i => eventually_all.2 fun j =>
    ((Units.continuous_val.sub (continuous_const (y := 1))).matrix_elem i j).tendsto' (1 : GA n E) 0 (by simp)
      ((isOpen_multiples ne).mem_nhds (zero_mem _))
  filter_upwards [this, continuous_inv.tendsto' 1 1 inv_one this] with h a b
  refine mem_principal.2 ⟨by simp, fun v => ?_⟩
  rw [map_mul, map_inv, comp_archGL, inv_one, one_mul, ← map_inv]
  simp only [Near, comp_sub_one]
  exact ⟨(a · · v), (b · · v)⟩

end RamanujanBound.Cusp.Spectrum
