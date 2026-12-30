import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.Iwahori
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.TwistInvariantGauge

noncomputable section
namespace SteinbergForms.Definite.Tests
open NumberField GaussianFoundations.Ideles Filter Topology Crossing Function
open scoped Pointwise MatrixGroups
variable [Datum] {p N : ℕ} [Fact p.Prime] {g : NormOneGroup D FullAdeleRing} {h : (Full D)ˣ} {U : Wide}

def silent : Subgroup (NormOneGroup D FullAdeleRing) := ⨅ (v : Place F) (_ : (ℓ : 𝓞 F) ∉ v.asIdeal),
  (Submonoid.center _).units.comap ((Units.map (Addr.fin v (Finset.notMem_empty v) : Full D →+* _).toMonoidHom).comp (NormOneGroup D FullAdeleRing).subtype)

theorem mem_silent : g ∈ silent ↔ ∀ v : Place F, (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ x, Commute x (Addr.fin v (Finset.notMem_empty v) g.1.1) := by
  have k {A : Type} [Monoid A] (u : Aˣ) : u ∈ (Submonoid.center A).units ↔ ∀ x, Commute x u.1 :=
    (and_iff_left_of_imp Set.units_inv_mem_center).trans Semigroup.mem_center_iff
  simp only [silent, Subgroup.mem_iInf, Subgroup.mem_comap, k]; rfl

theorem conj_silent (h) (m : g ∈ silent) : G.conj h g ∈ silent := mem_silent.2 fun v l => by
  rw [G.val_conj, Units.val_mul, Units.val_mul, map_mul, map_mul, (mem_silent.1 m v l _).eq, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]
  exact mem_silent.1 m v l

instance : silent.Normal := ⟨fun _ m g => conj_silent g.1 m⟩

theorem real_silent (r) : NormOneGroup.real D ∅ r ∈ silent := mem_silent.2 (by simp)

theorem ker_le_silent : Full.toGc.ker ≤ silent := fun x e => mem_silent.2 fun v l y => by
  obtain ⟨r, k⟩ := (G.mem_unseen.1 (G.toGc_eq_one.1 e)).2.1 v (notMem_excludedPlaces l) l
  exact (Full.fin_addr_eq_iff _).1 k ▸ Algebra.commute_algebraMap_right ..

theorem silent_iwahori (P : SplitPrime D p) (m : g ∈ silent) : P.full.glAt g ∈ iwahori p := by
  obtain ⟨r, e, k⟩ := (Matrix.SpecialLinearGroup.mem_center_iff (A := P.full.slAt g)).1 <| Subgroup.mem_center_iff.2 fun x => Subtype.ext <| by
    simpa [Split.mat_single] using ((P.isAt_split (Finset.notMem_empty _)).mat_eq_iff (x := P.full.single x * g.1.1) (y := g.1.1 * P.full.single x)).2
      (by simpa only [map_mul] using (mem_silent.1 m _ P.ell_notMem _).eq)
  exact (congrArg IsIwahori k).mp (iwahori_diagonal fun _ => (pow_eq_one_iff_of_nonneg (norm_nonneg r) n_ne_zero).1 (by simpa using congrArg norm e))

theorem silent_bounded : ∃ C, IsCompact C ∧ ∀ g ∈ silent, G.realPart g = 1 → g ∈ C := by
  classical
  have c := ((isCompact_univ_pi fun v : primesOverEll => (CM.ramified_of_mem v.2).isCompact_reducedNorm_eq_one).prod (Addr.isCompact_lattice (N := 1))).image
    (f := fun p => (1 + ∑ v : primesOverEll, Addr.single v.1 (Finset.notMem_empty _) (p.1 v - 1) + p.2 * Alg.of FullAdeleRing (basisD D 0)⁻¹ : Full D)) (by fun_prop)
  generalize e : _ '' _ = C at c
  suffices ∀ g ∈ silent, G.realPart g = 1 → g.1.1 ∈ C from ⟨_, (isClosed_G (B := D) (R := FullAdeleRing)).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_units_inv c c),
    fun g m e => ⟨this g m e, this g⁻¹ (inv_mem m) (by simpa)⟩⟩
  refine fun g m one => e ▸ ⟨(fun v => Addr.fin v.1 (Finset.notMem_empty _) g.1.1,
    (g.1.1 - (1 + ∑ v : primesOverEll, Addr.single v.1 (Finset.notMem_empty _) (Addr.fin v.1 (Finset.notMem_empty _) g.1.1 - 1))) * Alg.of FullAdeleRing (basisD D 0)),
    ⟨fun v _ => by simp, realMat_eq_zero.1 ?_, Addr.mem_multiples_iff_fin.2 fun v k => ?_⟩,
    by simp only [mul_assoc, ← map_mul, mul_inv_cancel₀ ((basisD D).ne_zero 0), map_one, mul_one, add_sub_cancel]⟩
  · rw [map_mul, ← sub_sub, realMat_eq_zero.2 (sub_mem (G.realPart_eq_one.1 one) (sum_mem fun _ _ => Addr.single_mem_finite ..)), zero_mul]
  simp only [map_mul, map_sub (Addr.fin v k), map_add (Addr.fin v k), map_sum (Addr.fin v k), map_one]
  by_cases l : v ∈ primesOverEll
  · rw [Fintype.sum_eq_single (⟨v, l⟩ : primesOverEll) fun w d => Addr.fin_single_ne _ _ (fun e => d (Subtype.ext e.symm)) _, Addr.fin_single]; simp
  obtain ⟨r, e⟩ := Alg.exists_eq_algebraMap (x := Addr.fin v k g.1.1) fun _ => (mem_silent.1 m v (by simpa using l) _).eq
  have u : ‖r‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg r) n_ne_zero).1 (by simpa using congr(‖reducedNorm₂ $e.symm‖))
  rw [Finset.sum_eq_zero fun (w : primesOverEll) _ => Addr.fin_single_ne k _ (fun e => l (e ▸ w.2)) _, add_zero, e, Algebra.algebraMap_eq_smul_one,
    sub_mul, smul_mul_assoc, one_mul, Addr.fin_addr, Alg.norm_coords_le]
  intro i
  obtain rfl | d := eq_or_ne 0 i
  · simpa [Alg.coord_of, u, ← sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max r (-1)
  · simp [Alg.coord_of, d]

variable (U N) in
def core : Subgroup (NormOneGroup D FullAdeleRing) :=
  ⨅ h ∈ U.group, ((silent ⊔ NormOneGroup.level D ∅ N) ⊓ (iwahori U.p).comap (U.P.full.glAt.comp (NormOneGroup D FullAdeleRing).subtype)).comap (G.conj h).toMonoidHom

theorem mem_core : g ∈ core N U ↔ ∀ h ∈ U.group, G.conj h g ∈ silent ⊔ NormOneGroup.level D ∅ N ∧ U.P.full.glAt (G.conj h g) ∈ iwahori U.p := by
  simp only [core, Subgroup.mem_iInf]; rfl

theorem silent_le_core : silent ≤ core N U := fun _ m => mem_core.2 fun h _ => ⟨Subgroup.mem_sup_left (conj_silent h m), silent_iwahori _ (conj_silent h m)⟩

theorem conj_core (u : h ∈ U.group) (m : g ∈ core N U) : G.conj h g ∈ core N U := mem_core.2 fun k v => by
  simpa only [map_mul, MulAut.mul_apply] using mem_core.1 m _ (mul_mem v u)

theorem core_iwahori (m : g ∈ core N U) : IsIwahori (U.P.full.glAt g).1 := by simpa only [map_one] using! (mem_core.1 m 1 (one_mem _)).2

theorem exists_of_core (m : g ∈ core N U) : ∃ r, ∃ s ∈ silent, G.realPart s = 1 ∧ ∃ l ∈ NormOneGroup.level D ∅ N, NormOneGroup.real D ∅ r * s * l = g := by
  obtain ⟨s, a, l, b, e⟩ := Subgroup.mem_sup_of_normal_left.1 (mem_core.1 m 1 (one_mem _)).1
  exact ⟨G.realPart s, _, mul_mem (inv_mem (real_silent (G.realPart s))) a, by simp, l, b, by simpa using e⟩

theorem core_integral {P : SplitPrime D p} (i : P.full.Integral) (m : g ∈ core N U) : P.full.glAt g ∈ integralGL ℚ_[p] := by
  obtain ⟨r, s, a, -, l, b, rfl⟩ := exists_of_core m
  replace a := mul_mem (real_silent r) a
  rw [Subgroup.coe_mul, map_mul]
  exact mul_mem ⟨IsIwahori.le (silent_iwahori P a), IsIwahori.le (silent_iwahori P (inv_mem a))⟩ ⟨i.norm_le_one b, i.norm_le_one (h := l⁻¹.1) (inv_mem b)⟩

theorem sl_mem_core (i : U.P.full.Integral) (unit : ‖(N : ℚ_[U.p])‖ = 1) {k : SL(n, ℚ_[U.p])} (m : IsIwahori k.1) : U.P.full.sl k ∈ core N U := mem_core.2 fun h u => by
  have : U.P.full.glAt h * k.toGL * (U.P.full.glAt h)⁻¹ ∈ iwahori U.p := by
    obtain ⟨c, a⟩ := U.iwahori u
    generalize U.P.full.glAt h = x at a
    have z : c ≠ 0 := fun z => by simpa [z] using a.diag 0
    exact (congrArg IsIwahori (by simp [z])).mp (iwahori_mul (iwahori_mul a m) (iwahori_inv (b := c⁻¹ • x⁻¹.1) a (by simp [z])))
  refine ⟨Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.2 ?_), ?_⟩ <;> rw [G.val_conj, Split.val_sl, Split.conj_gl]
  · exact i.gl_mem_level (IsIwahori.le this) (norm_det_integral ⟨IsIwahori.le this, IsIwahori.le (inv_mem this)⟩) unit
  · rwa [Split.glAt_gl]

theorem core_mem_nhds (pos : N ≠ 0) : (core N U : Set (NormOneGroup D FullAdeleRing)) ∈ 𝓝 1 := by
  obtain ⟨M, z, sub⟩ := exists_level_subset (U.P.full.continuous_glAt.tendsto' 1 1 (map_one _) eventually_iwahori)
  replace z := mul_ne_zero z pos
  have := U.finite z
  have near : ∀ᶠ g in 𝓝 1, g ∈ silent ⊔ NormOneGroup.level D ∅ (M * N) := (G.eventually_level z).mono fun g m => by
    simpa using Subgroup.mul_mem_sup (real_silent (G.realPart g)) m
  filter_upwards [eventually_all.2 fun q : U.group ⧸ (steady (M * N)).subgroupOf U.group =>
    ((G.continuous_conj (h := fun _ => q.out.1⁻¹) continuous_const continuous_id).tendsto' 1 1 (map_one _)).eventually near] with g all
  refine mem_core.2 fun h u => ?_
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul ((steady (M * N)).subgroupOf U.group) ⟨h⁻¹, inv_mem u⟩
  obtain ⟨s, a, l, b, eq⟩ := Subgroup.mem_sup_of_normal_left.1 (e ▸ all _)
  replace a := conj_silent k.1.1 a
  replace b := (conj_steady k.2).2 l b
  rw [show G.conj h g = G.conj k.1.1 (s * l) by rw [eq, ← MulAut.mul_apply, ← map_mul]; simp, map_mul, Subgroup.coe_mul, map_mul]
  exact ⟨Subgroup.mul_mem_sup a (level_le (dvd_mul_left ..) b), mul_mem (silent_iwahori _ a) (sub (level_le (dvd_mul_right ..) b))⟩

variable (U) in
def cylinder (pos : N ≠ 0) : Cylinder where
  toSubgroup := (core N U).map Full.toGc
  isOpen' := Full.isOpenQuotientMap_toGc.isOpenMap _ (Subgroup.isOpen_of_mem_nhds _ (core_mem_nhds pos))
  incl := ArchimedeanGroup.ofD_surjective.forall.2 fun r => ⟨_, silent_le_core (real_silent r), (incl_ofD r).symm⟩
  compact := by
    obtain ⟨C, c, sub⟩ := silent_bounded
    refine ⟨_, (c.mul (G.isCompact_level (N := N))).image Full.isOpenQuotientMap_toGc.continuous, ?_⟩
    rintro _ ⟨g, m, rfl⟩ one
    obtain ⟨r, s, a, e, l, b, rfl⟩ := exists_of_core m
    rw [← Full.toGc_toG, proj_toG, map_mul, map_mul G.realPart, e, G.realPart_of_level b, G.realPart_real, mul_one, mul_one] at one
    exact ⟨_, Set.mul_mem_mul (sub s a e) b, by rw [mul_assoc, map_mul _ _ (s * l), ← Full.toGc_toG (NormOneGroup.real D ∅ r), ← incl_ofD, one, map_one, one_mul]⟩

theorem mem_cylinder {pos : N ≠ 0} : Full.toGc g ∈ (cylinder U pos).toSubgroup ↔ g ∈ core N U :=
  SetLike.ext_iff.1 (Subgroup.comap_map_eq_self (ker_le_silent.trans silent_le_core)) g

end SteinbergForms.Definite.Tests
