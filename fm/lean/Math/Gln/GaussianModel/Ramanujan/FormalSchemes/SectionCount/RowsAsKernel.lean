import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.Vanishing
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.MonomialFiltration

namespace RamanujanBound.Formal.Count
open Filter Topology Space Finset ENNReal
open Submodule (span mem_iInf)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R] (𝒱 : 𝔛.LocalSystem R) (N : ℕ) (n : ℤ)
attribute [local instance 2000] Semiring.toNatAlgebra Ring.toIntAlgebra

variable (𝔛) in
theorem rel_sec_ne_top : rel (sec (fil 𝔛 N) n) (zeros (fil 𝔛 N)) ≠ ⊤ := by
  refine next_induction (P := fun s => rel (sec (lay 𝔛 s) n) (zeros (lay 𝔛 s)) ≠ ⊤) N.zero_le ?_ fun s α h _ i => ?_
  · rw [rel_eq_zero (Q := zeros (fil 𝔛 0)) fun _ _ y => fil_zero.ge trivial]; simp
  obtain ⟨_, g⟩ := exists_growth 𝔛
  obtain ⟨t, -, g⟩ := g (n - dg 𝔛 α)
  have le := monomial_layer_mono (𝔛 := 𝔛) (Set.subset_insert α s)
  let σ : Fn 𝔛 := fun x => mon (𝔛.tAt x) α
  rw [rel_add (Q := zeros (lay 𝔛 s)) (Q' := zeros (lay 𝔛 (insert α s))) fun _ m y => le y (m y)]
  refine add_ne_top.2 ⟨ne_top_of_le_ne_top i (rel_mono fun f m => Submodule.mem_sup_right fun x => mod_mono le (m x)),
    ne_top_of_le_ne_top (mul_ne_top (natCast_ne_top _) dim_ne_top) (le_trans ?_ (rel_le_card g))⟩
  refine rel_le_rel ((zeros (lay 𝔛 s)).comap (.fst k _ _ - .mulLeft k σ ∘ₗ .snd k (Fn 𝔛) _)) (fun f m => ?_)
    fun f g m z y => (Submodule.sub_mem_iff_left _ (h.mul_mem (z y))).1 (m y)
  have (y : _) : ∃ φ, f y - σ y * φ ∈ lay 𝔛 s y := by
    have : f y ∈ lay 𝔛 (insert α s) y := m.2 y
    rw [lay, Set.image_insert_eq] at this
    obtain ⟨φ, z, m, e⟩ := Ideal.mem_span_insert.1 this
    exact ⟨φ, by simpa [e, σ, mul_comm, lay] using m⟩
  choose g e using this
  refine ⟨g, fun x => h.isCoherent.div (h.mem_sec x) (.of_forall h.of_mul) ?_, e⟩
  obtain ⟨t, a, z⟩ := m.1 x
  exact ⟨t, by simpa, z.mono fun y z => by simpa using add_mem z (e y)⟩

variable (𝔛 R) in
theorem exists_basis : ∃ (m : ℕ) (θ : (Fin m → R) →ₗ[R] Over 𝔛 R), (∀ c, θ c ∈ glob (triv 𝔛 R) (fil 𝔛 N) n) ∧
    (∀ F ∈ glob (triv 𝔛 R) (fil 𝔛 N) n, ∃ c, θ c - F ∈ null R (fil 𝔛 N)) ∧ ∀ c, θ c ∈ null R (fil 𝔛 N) → c = 0 := by
  have := dim_ne_top_iff.1 (rel_sec_ne_top 𝔛 N n)
  obtain ⟨m, ⟨b⟩⟩ : ∃ m, Nonempty (Module.Basis (Fin m) k ((sec (fil 𝔛 N) n).map (zeros (fil 𝔛 N)).mkQ)) := ⟨_, ⟨Module.finBasis ..⟩⟩
  choose f mem eq using fun i => (b i).2
  have comb (c : Fin m → k) : (zeros (fil 𝔛 N)).mkQ (∑ i, c i • f i) = b.equivFun.symm c := by simp [-Submodule.mkQ_apply, eq]
  refine ⟨m, Fintype.linearCombination R (ofScalar R ∘ f), fun c => (mem_iInf _).2 fun x => ?_, fun F j => ?_, fun c z => ?_⟩
  · rw [Fintype.linearCombination_apply]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (mem_rows.2 (hom_triv.2 (Reg.tmul (mem i x) (1 : R))))
  · have := glob_triv_le (s := .range f) (fun g j => ?_) j
    · rw [← Set.range_comp, ← Fintype.range_linearCombination] at this
      obtain ⟨G, z, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 this
      exact ⟨c, by simpa⟩
    have := comb (b.equivFun ⟨_, g, j, rfl⟩)
    rw [LinearEquiv.symm_apply_apply] at this
    exact Submodule.mem_sup.2 ⟨_, (Submodule.Quotient.eq _).1 this.symm, _, (Submodule.mem_span_range_iff_exists_fun k).2 ⟨_, rfl⟩, sub_add_cancel ..⟩
  · refine funext fun j => (base k R).forall_coord_eq_zero_iff.1 fun i => congrFun (g := 0) (f := fun j => (base k R).repr (c j) i) ?_ j
    rw [← b.equivFun.symm.map_eq_zero_iff, ← Submodule.coe_eq_zero, ← comb]
    refine (Submodule.Quotient.mk_eq_zero _).2 fun y => ?_
    simpa [Fintype.linearCombination_apply, smul_ofScalar, MvPowerSeries.smul_eq_C_mul (R := k), mul_comm] using mem_nul_iff_slice_mem.1 (z y) i

variable [IsRankRing R] {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] [Coherent R M]

omit [IsRankRing R] in
theorem fg_iInf {ι : Type} [Fintype ι] {A : ι → Submodule R M} (h : ∀ i, (A i).FG) : (⨅ i, A i).FG :=
  inf_univ_eq_iInf A ▸ inf_induction Module.Finite.fg_top (fun _ a _ b => fg_inf a b) fun i _ => h i

theorem fg_comap_null (φ : M →ₗ[R] Over 𝔛 R) (h : ∀ a, φ a ∈ glob 𝒱 (fil 𝔛 N) n) : ((null R (fil 𝔛 N)).comap φ).FG := by
  obtain ⟨P⟩ := nonempty_factor 𝒱 (pow_le_fil N)
  obtain ⟨m, θ, -, onto, inj⟩ := exists_basis 𝔛 R N (n + P.w)
  rw [show (null R (fil 𝔛 N)).comap φ = ⨅ a, (null R (fil 𝔛 N)).comap (.mulRight R (P.col a) ∘ₗ φ) from
    le_antisymm (le_iInf fun a _ z => null_mul z _) fun _ z => P.mem_null ((mem_iInf _).1 z)]
  refine fg_iInf fun a => ?_
  let π := (null R (fil 𝔛 N)).mkQ
  have e := LinearEquiv.ofInjective (π ∘ₗ θ) ((injective_iff_map_eq_zero _).2 fun c z => inj c ((Submodule.Quotient.mk_eq_zero _).1 z))
  have (c : M) : (π ∘ₗ .mulRight R (P.col a) ∘ₗ φ) c ∈ (π ∘ₗ θ).range := (onto _ (P.mul_col (h c) a)).imp fun _ => (Submodule.Quotient.eq _).2
  have := fg_ker (e.symm.toLinearMap ∘ₗ .codRestrict _ _ this)
  rwa [LinearEquiv.ker_comp, LinearMap.ker_codRestrict, LinearMap.ker_comp, Submodule.ker_mkQ] at this

theorem exists_fg_glob (big : 𝔛.c + 1 ≤ N) : ∃ A ≤ glob 𝒱 (fil 𝔛 N) n, A.FG ∧ ∀ F ∈ glob 𝒱 (fil 𝔛 N) n, ∃ G ∈ A, G - F ∈ null R (fil 𝔛 N) := by
  obtain ⟨P⟩ := nonempty_factor 𝒱 (pow_le_fil N)
  obtain ⟨⟨m, θ, mem, onto, -⟩, h, one⟩ := And.intro (exists_basis 𝔛 R N (n + P.w)) P.cover.exists_partition
  obtain ⟨v, ev⟩ : ∃ v : Fin P.m → (Fin P.m → Fin m → R) →ₗ[R] Over 𝔛 R, ∀ a c, v a c = θ (c a) * P.row a :=
    ⟨fun a => .mulRight R (P.row a) ∘ₗ θ ∘ₗ .proj a, fun _ _ => rfl⟩
  have mv (a c x) : v a c ∈ rows 𝒱 (fil 𝔛 N) (P.e + n) x := by rw [ev]; exact hom_mul ((mem_iInf _).1 (mem (c a)) x) (P.row_mem a x)
  have avg {G : Fin P.m → Over 𝔛 R} {F} (z : ∀ a, G a - P.f a • F ∈ null R (fil 𝔛 N)) : ∑ a, h a • G a - F ∈ null R (fil 𝔛 N) := by
    simpa only [smul_sub, sum_sub_distrib, smul_smul, ← sum_smul, one, one_smul] using sum_mem (t := .univ) fun a _ => smul_null (z a) (h a)
  refine ⟨(⨅ b, ⨅ a, (null R (fil 𝔛 N)).comap (times R (P.f b) ∘ₗ v a - times R (P.f a) ∘ₗ v b)).map (∑ a, times R (h a) ∘ₗ v a), ?_,
    .map _ (fg_iInf fun b => fg_iInf fun a => fg_comap_null 𝒱 N (P.e + (P.e + n)) _ fun c => (mem_iInf _).2 fun x => ?_), fun F j => ?_⟩
  · rintro _ ⟨c, z, rfl⟩
    refine (mem_iInf _).2 fun x => ?_
    obtain ⟨b, u⟩ := P.cover.unit x
    simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply, DistribSMul.toLinearMap_apply] at z
    have := add_mem (rows_null (avg (z b))) (mv b c x)
    simp only [sub_add_cancel, smul_comm _ (P.f b), ← smul_sum] at this
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
    have le : fil 𝔛 N ≤ 𝔛.idealAt := pow_one 𝔛.idealAt ▸ fil_le_pow (by omega)
    exact hom_div (isCoherent_fil N) (P.cover.mem b x) ((eventually_isUnit (mod_mono le
      (P.cover.mem b x)) u).mono fun y u _ => (Ideal.unit_mul_mem_iff_mem _ u).1) (mem_rows.1 this)
  · simpa only [LinearMap.sub_apply, LinearMap.comp_apply, DistribSMul.toLinearMap_apply] using
      sub_mem (rows_smul (P.cover.mem b) (mv a c x) rfl) (rows_smul (P.cover.mem a) (mv b c x) rfl)
  · choose c z using fun a => onto _ (P.mul_col j a)
    have z (a) : v a c - P.f a • F ∈ null R (fil 𝔛 N) := by simpa only [ev, sub_mul, sub_add_sub_cancel] using add_mem (null_mul (z a) (P.row a)) (P.mul a F)
    refine ⟨_, Submodule.mem_map_of_mem (r := c) ((mem_iInf _).2 fun b => (mem_iInf _).2 fun a => ?_), by rw [LinearMap.sum_apply]; exact avg z⟩
    change P.f b • v a c - P.f a • v b c ∈ null R _
    convert sub_mem (smul_null (z a) (P.f b)) (smul_null (z b) (P.f a)) using 1; module

end RamanujanBound.Formal.Count
