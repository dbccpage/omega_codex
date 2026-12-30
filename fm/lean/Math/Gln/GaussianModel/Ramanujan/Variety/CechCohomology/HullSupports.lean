import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DimensionShifting

noncomputable section
namespace RamanujanBound.Variety.Shift
open Function
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {ι : Type}

section
variable {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module Y.A N] {a b : X.A} {s : ι → X.A} {t : ι → Y.A} {σ : X.A →+* Y.A}
  {u : M →ₛₗ[σ] N}

theorem awayMap_bijective {b : Y.A} (h : σ a = b) (hu : Bijective u) : Bijective (awayMap h u) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x z => ?_, fun y => ?_⟩
  · obtain ⟨n, m, e⟩ := away_surj x
    obtain ⟨r, hr⟩ := toAway_eq_zero.1 ((smul_awayMap h u e).symm.trans (by rw [z, smul_zero]))
    exact (away_bijective M a n).1 (by simpa [e] using toAway_eq_zero.2 ⟨r, hu.1 (by simpa [h])⟩)
  · obtain ⟨n, m, e⟩ := away_surj y
    obtain ⟨m, rfl⟩ := hu.2 m
    obtain ⟨x, hx⟩ := (away_bijective M a n).2 (toAway M a m)
    exact ⟨x, (away_bijective N b n).1 ((smul_awayMap h u hx).trans e.symm)⟩

theorem hullMap_bijective (h : ∀ j, σ (s j) = t j) (hu : Bijective u) : Bijective (hullMap h u) :=
  .piMap fun j => awayMap_bijective (h j) hu

theorem nextMap_bijective (h : ∀ j, σ (s j) = t j) (hu : Bijective u) : Bijective (nextMap h u) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x z => ?_,
    .of_comp (g := toNext M s) ((Submodule.mkQ_surjective _).comp (hullMap_bijective h hu).2)⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨m, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 z
  obtain ⟨m, rfl⟩ := hu.2 m
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m, (hullMap_bijective h hu).1 (by rwa [hullMap_toHull])⟩

theorem awayMap_lsmul (x : Away M a) : awayMap (σ := .id _) (b := a) rfl (b • .id) x = b • x :=
  LinearMap.congr_fun (away_ext (σ := .id _) (v := b • .id) rfl fun m => by simp) x

theorem away_unit (h : Bijective fun m : M => b • m) (a : X.A) : Bijective fun m : Away M a => b • m := by
  simp only [← awayMap_lsmul]
  exact awayMap_bijective (σ := .id X.A) (u := (b • .id : M →ₗ[X.A] M)) rfl h

theorem next_unit (h : Bijective fun m : M => b • m) (s : ι → X.A) : Bijective fun m : Next M s => b • m := by
  convert nextMap_bijective (σ := .id _) (s := s) (t := s) (u := b • .id) (fun _ => rfl) h with x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (toNext M s) (funext fun j => (awayMap_lsmul (x j)).symm)

theorem support_away : Module.support X.A (Away M a) ⊆ Module.support X.A M := fun P => by
  contrapose
  simp only [Module.notMem_support_iff']
  intro h x
  obtain ⟨n, m, e⟩ := away_surj x
  obtain ⟨r, hr, z⟩ := h m
  exact ⟨r, hr, (away_bijective M a n).1 (by simp only [smul_comm (a ^ n), e, ← map_smul, z, map_zero, smul_zero])⟩

theorem support_next [Fintype ι] : Module.support X.A (Next M s) ⊆ Module.support X.A M :=
  (Module.support_subset_of_surjective _ (Submodule.mkQ_surjective _)).trans fun P => by
    contrapose
    refine fun h => Module.notMem_support_iff'.2 fun x => ?_
    choose r hr z using fun j => Module.notMem_support_iff'.1 (fun m => h (support_away m)) (x j)
    refine ⟨∏ j, r j, P.asIdeal.primeCompl.prod_mem fun j _ => hr j, funext fun j => ?_⟩
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ j)
    rw [Pi.smul_apply, e, mul_comm, mul_smul, z, smul_zero]; rfl

theorem support_H (i : ℕ) : Module.support X.A (X.H i M) ⊆ Module.support X.A M := fun P => by
  contrapose
  refine fun h => Module.notMem_support_iff'.2 fun c => ?_
  have := Module.notMem_support_iff.1 h
  obtain ⟨r, e⟩ := (IsLocalizedModule.eq_zero_iff P.asIdeal.primeCompl (X.mapH i (LocalizedModule.mkLinearMap P.asIdeal.primeCompl M))
    (m := c)).1 (Null.of_subsingleton.H_eq_zero _)
  exact ⟨r, r.2, e⟩

variable (X M) in
structure Acyclic : Prop where
  zero : Bijective (X.toH M)
  succ {i : ℕ} (c : X.H (i + 1) M) : c = 0

theorem Acyclic.of_support (b : Bijective fun m : M => a • m) (h : ∀ P ∈ Module.support X.A M, X.irr ≤ P.asIdeal → a ∈ P.asIdeal) :
    Acyclic X M := by
  have key {L : Type} [AddCommGroup L] [Module X.A L] (le : Module.support X.A L ⊆ Module.support X.A M) {m : L} (t : m ∈ X.torsion L) :
      ∃ n : ℕ, a ^ n • m = 0 := by
    change a ∈ (Ideal.torsionOf X.A L m).radical
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun P ⟨e, p⟩ => h ⟨P, p⟩ (le (Module.mem_support_iff'.2 ⟨m, fun r n z => n (e z)⟩))
      ((mem_torsion_iff_radical.1 t).trans (p.radical_le_iff.2 e))
  have inj (i n : ℕ) : Injective fun c : X.H i M => a ^ n • c := fun c d e =>
    (X.congrH i (.ofBijective (a ^ n • .id : M →ₗ[X.A] M) (pow_smul_bijective b n))).injective <| by
      change X.mapH i (a ^ n • .id) c = X.mapH i (a ^ n • .id) d
      simpa using e
  refine ⟨⟨(injective_iff_map_eq_zero _).2 fun m z => ?_, fun c => ?_⟩, fun {i} c => ?_⟩
  · obtain ⟨n, e⟩ := key le_rfl (toH_eq_zero.1 z)
    exact (pow_smul_bijective b n).1 (by simpa)
  · obtain ⟨n, e⟩ := key ((Module.support_subset_of_surjective _ (Submodule.mkQ_surjective _)).trans (support_H 0))
      (X.null_coker_toH M (Submodule.Quotient.mk c))
    obtain ⟨m, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    obtain ⟨m, rfl⟩ := (pow_smul_bijective b n).2 m
    exact ⟨m, inj 0 n (by simpa using e)⟩
  · obtain ⟨n, e⟩ := key (support_H _) (X.null_H M i c)
    exact inj _ n (by simpa)

theorem Acyclic.of_chart (ha : a ∈ X.irr.radical) (b : Bijective fun m : M => a • m) : Acyclic X M :=
  ⟨toH_bijective_of_chart ha b, H_eq_zero_of_chart ha b⟩

theorem Acyclic.pi [Finite ι] {L : ι → Type} [∀ j, AddCommGroup (L j)] [∀ j, Module X.A (L j)] (h : ∀ j, Acyclic X (L j)) :
    Acyclic X (∀ j, L j) where
  zero := by
    rw [← (X.piH 0 L).bijective.of_comp_iff']
    convert Bijective.piMap fun j => (h j).zero
    ext; simp
  succ _ := (X.piH _ _).map_eq_zero_iff.1 (funext fun j => (h j).succ _)

variable (X M) in
theorem acyclic : Acyclic X (Hull M (gen X)) := .pi fun j => .of_chart (Ideal.le_radical (gen_mem j)) (smul_bijective_away M _)

end

variable [Finite ι] {M : X.Mod} {N : Y.Mod} {f : Map Y X} {u : M →ₛₗ[f.ring] N} {g : X.G}

theorem mem_away {s : X.Form} {x : Away M s.val} :
    x ∈ (M.away s).deg g ↔ ∃ n : ℕ, ∃ m ∈ M.deg (g + n • s.deg), toAway M s.val m = s.val ^ n • x := by
  refine Submodule.mem_iSup_of_directed _ (Monotone.directed_le (monotone_nat_of_le_succ ?_))
  rintro n x ⟨m, h, (e : toAway M s.val m = s.val ^ n • x)⟩
  exact ⟨s.val • m, M.smul_mem' s.mem h (by module), show toAway M s.val _ = s.val ^ (n + 1) • x by rw [map_smul, e, pow_succ', mul_smul]⟩

variable (M) in
abbrev hull (s : ι → X.Form) : X.Mod := .pi fun j => M.away (s j)

variable (M) in
abbrev η (s : ι → X.Form) : M ⟶ hull M s := ⟨toHull M fun j => (s j).val, fun h j _ => (M.toAway (s j)).map_mem h⟩

variable (M) in
abbrev next (s : ι → X.Form) : X.Mod := .coker (η M s)

variable (M) in
abbrev π (s : ι → X.Form) : hull M s ⟶ next M s := ⟨toNext M fun j => (s j).val, fun h => ⟨_, h, rfl⟩⟩

variable (f) in
abbrev forms (j : Fin (size X)) : Y.Form := ⟨f.deg (genForm X j).deg, f.ring (gen X j), f.map_mem (genForm X j).mem⟩

section
variable {d : X.G → Y.G} (hd : ∀ g h, d (g + h) = d g + f.deg h) (hu : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (d g))
include hd hu

theorem awayMap_mem (j) {x} (hx : x ∈ (M.away (genForm X j)).deg g) : awayMap rfl u x ∈ (N.away (forms f j)).deg (d g) := by
  obtain ⟨n, m, h, e⟩ := mem_away.1 hx
  exact mem_away.2 ⟨n, u m, by simpa [hd] using hu _ m h, (smul_awayMap rfl u e.symm).symm⟩

theorem hullMap_mem (g x) (hx : x ∈ (hull M (genForm X)).deg g) : hullMap (fun _ => rfl) u x ∈ (hull N (forms f)).deg (d g) :=
  fun j h => awayMap_mem hd hu j (hx j h)

theorem nextMap_mem (g) : ∀ x ∈ (next M (genForm X)).deg g, nextMap (s := gen X) (fun _ => rfl) u x ∈ (next N (forms f)).deg (d g) := by
  rintro _ ⟨x, h, rfl⟩
  exact ⟨_, hullMap_mem hd hu g x h, rfl⟩
end

variable (hu : ∀ g, Set.BijOn u (M.deg g) (N.deg (f.deg g)))
include hu

theorem awayMap_bijOn (j g) :
    Set.BijOn (awayMap (a := gen X j) rfl u) ((M.away (genForm X j)).deg g) ((N.away (forms f j)).deg (f.deg g)) := by
  refine ⟨fun _ => awayMap_mem f.deg.map_add (fun g => (hu g).1) j, (Set.injOn_iff_map_eq_zero _ _).2 fun x hx z => ?_, fun y hy => ?_⟩
  · obtain ⟨n, m, h, e⟩ := mem_away.1 hx
    obtain ⟨r, hr⟩ := toAway_eq_zero.1 ((smul_awayMap rfl u e.symm).symm.trans (by rw [z, smul_zero]))
    have := toAway_eq_zero.2 ⟨r, (hu _).injOn (M.smul_mem (X.pow_mem (genForm X j).mem r) h) (zero_mem (M.deg _)) (by simpa using hr)⟩
    exact (away_bijective M _ n).1 (by simpa [← e])
  · obtain ⟨n, m, h, e⟩ := mem_away.1 hy
    obtain ⟨m, h', rfl⟩ := (hu (g + n • (genForm X j).deg)).surjOn (a := m) (by simpa using h)
    obtain ⟨x, hx⟩ := (away_bijective M (gen X j) n).2 (toAway M _ m)
    exact ⟨x, mem_away.2 ⟨n, m, h', hx.symm⟩, (away_bijective N _ n).1 ((smul_awayMap rfl u hx).trans e)⟩

theorem hullMap_bijOn (g) :
    Set.BijOn (hullMap (s := gen X) (fun _ => rfl) u) ((hull M (genForm X)).deg g) ((hull N (forms f)).deg (f.deg g)) := by
  refine ⟨hullMap_mem f.deg.map_add (fun g => (hu g).1) g,
    fun x hx y hy e => funext fun j => (awayMap_bijOn hu j g).injOn (hx j trivial) (hy j trivial) (congrFun e j), fun y hy => ?_⟩
  choose x h e using fun j => (awayMap_bijOn hu j g).surjOn (hy j trivial)
  exact ⟨x, fun j _ => h j, funext e⟩

theorem nextMap_bijOn (g) :
    Set.BijOn (nextMap (s := gen X) (fun _ => rfl) u) ((next M (genForm X)).deg g) ((next N (forms f)).deg (f.deg g)) := by
  refine ⟨nextMap_mem f.deg.map_add (fun g => (hu g).1) g, (Set.injOn_iff_map_eq_zero _ _).2 ?_, ?_⟩
  · rintro _ ⟨x, h, rfl⟩ z
    obtain ⟨m, hn, e⟩ := Mod.exists_preimage (η N (forms f)) ((hullMap_bijOn hu g).1 h) ((Submodule.Quotient.mk_eq_zero _).1 z)
    obtain ⟨m, hm, rfl⟩ := (hu g).surjOn hn
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m, (hullMap_bijOn hu g).injOn ((η M _).map_mem hm) h ((hullMap_toHull _ u m).trans e)⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, h, rfl⟩ := (hullMap_bijOn hu g).surjOn hy
    exact ⟨_, ⟨x, h, rfl⟩, rfl⟩

end RamanujanBound.Variety.Shift
