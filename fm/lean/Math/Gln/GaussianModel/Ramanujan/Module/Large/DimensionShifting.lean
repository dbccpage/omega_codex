import Gln.GaussianModel.Ramanujan.Module.Large.Affine
import Gln.GaussianModel.Ramanujan.Module.Large.LongExactSequence
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees

noncomputable section
namespace RamanujanBound.Axes.Affine
open CategoryTheory Limits Function Pairing

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {k : Type} [CommRing k] {X : Variety k} (φ : 𝔸.Affine X) (R : Type) [Ring R] (d : X.G → G) (g : X.G)

structure Hulls where
  (L Q : GrMod 𝒜 (ModuleCat.{0} R) → GrMod 𝒜 (ModuleCat.{0} R))
  η (N) : N ⟶ L N
  π (N) : L N ⟶ Q N
  zero (N) : η N ≫ π N = 0
  nearly (N) : Nearly (𝔸.torsion R) (.mk _ _ (zero N))
  lift {N N'} (f : N ⟶ N') : ∃ v w, f ≫ η N' = η N ≫ v ∧ v ≫ π N' = π N ≫ w
  good (N a) : 𝔸.Good (L N) a
  good' {d N M} : φ.Elements d (L N) M → ∀ g, M.Good g
  torsion {d N M} (E : φ.Elements d N M) {g n} : (η N).app _ n = 0 → E.of g n ∈ X.torsion M

structure Compare (j : ℤ) (i : ℕ) where
  map {N M} : φ.Elements d N M → (𝔸.ModuleCohomology R (d g) j).obj N →+ X.H i M
  injective {N M} (E : φ.Elements d N M) : Injective (map E)
  mem_deg {N M} (E : φ.Elements d N M) (c) : c ∈ (M.H i).deg g ↔ ∃ b, map E b = c
  natural {N M N' M'} {E : φ.Elements d N M} {E' : φ.Elements d N' M'} {c f u} : E.Over E' c f u → ∀ b,
    X.mapH i u (map E b) = map E' (c • (𝔸.ModuleCohomology R (d g) j).map f b)

variable {φ R d g} {N N' : GrMod 𝒜 (ModuleCat.{0} R)} {M M' : X.Mod} {E : φ.Elements d N M} {E' : φ.Elements d N' M'}

namespace Elements
variable (E E')

theorem exists_map (f : N ⟶ N') : ∃ u : M ⟶ M', ∀ g n, u (E.of g n) = E'.of g (f.app _ n) := by simpa [Over] using E.exists_over E' 1 f

theorem ker_le (u : M ⟶ M') {S : Submodule X.A M} (h : ∀ g n, u (E.of g n) = 0 → E.of g n ∈ S) : u.hom.ker ≤ S :=
  M.le_of_homog fun g _ m => (E.mem_deg.1 m).elim fun n e => e ▸ h g n

include E in
theorem bijective (s : X.Form) (h : Inverts (φ.deg s.deg) (φ.ring s.val) N) : Bijective fun m : M => s.val • m := by
  have b {a b} (e : s.deg = b - a) := (ConcreteCategory.isIso_iff_bijective _).1 (h (d a) (d b) (by rw [e, E.sub, sub_add_cancel]))
  refine ⟨(injective_iff_map_eq_zero (M.mul s).hom).2 (E.ker_le (M.mul s) (S := ⊥) fun a n z => ?_), fun m => ?_⟩
  · have e : s.deg = s.deg + a - a := by simp
    exact E.of_eq_zero.2 ((b e).1 ((E.of_eq_zero.1 ((E.of_act (e ▸ s.mem) n).trans z)).trans (map_zero _).symm))
  · refine E.induction (fun a n => ?_) (fun _ _ ⟨x, p⟩ ⟨y, q⟩ => ⟨x + y, by simp [← p, ← q]⟩) m
    have e : s.deg = a - (a - s.deg) := by simp
    obtain ⟨n, rfl⟩ := (b e).2 n
    exact ⟨_, (E.of_act (by simpa using s.mem) n).symm⟩

theorem good_biproduct {ι : Type} [Fintype ι] {L : ι → GrMod 𝒜 (ModuleCat.{0} R)} [HasBiproduct L] (E : φ.Elements d (⨁ L) M)
    (h : ∀ i M, φ.Elements d (L i) M → M.Good g) : M.Good g := by
  choose P F using fun i => E.other (L i)
  replace F i := (F i).some
  choose u hu using fun i => (F i).exists_map E (biproduct.ι L i)
  choose p hp using fun i => E.exists_map (F i) (biproduct.π L i)
  refine (Variety.IsSum.good (u := u) (p := p) ⟨fun i m => ?_, fun m => ?_⟩).2 fun i => h i _ (F i)
  · refine (F i).induction (fun g n => ?_) (by simp +contextual) m
    rw [hu, hp, ← ConcreteCategory.comp_apply, ← GrMod.comp_app, biproduct.ι_π_self]; rfl
  · filter_upwards [Filter.eventually_ge_atTop Finset.univ] with t l
    obtain rfl := Finset.univ_subset_iff.1 l
    refine E.induction (fun g n => ?_) (by simp +contextual [Finset.sum_add_distrib]) m
    simpa [hu, hp, -biproduct.total] using congr(E.of g (($(biproduct.total (f := L))).app _ n))

end Elements

attribute [local instance] Abelian.hasFiniteBiproducts in
instance : Nonempty (Hulls φ R) := by
  obtain ⟨n, s, cov, nz, h⟩ := φ.charts
  let y j : Form 𝒜 := ⟨_, _, φ.mem _ _ (s j).mem, (h j).2.1⟩
  refine ⟨⟨fun N => (hull y N).X₂, fun N => (hull y N).X₃, fun N => (hull y N).f, fun N => (hull y N).g, fun N => (hull y N).zero, nearly_hull y nz,
    fun f => ?_, fun N a => good_biproduct fun j => good_of_inverts (y j) (h j).2.2 ((y j).inverts_away N) a,
    fun E g => E.good_biproduct fun j _ F => Variety.Mod.good_of_chart (h j).1 (F.bijective (s j) ((y j).inverts_away _)), fun {d N M} E g n z a ha => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := exists_hullMap y f
    exact ⟨_, _, v.comm₁₂, v.comm₂₃⟩
  · refine (Ideal.radical_le_radical_iff (J := (LinearMap.toSpanSingleton X.A M (E.of g n)).ker)).2
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (cov ha)
    obtain ⟨l, e⟩ := hull_ker y (m := Tot.of N _ n) ((Tot.map_of ..).trans ((Tot.of_eq_zero _).2 z)) j
    exact ⟨l, (E.of_act (b := l • (s j).deg + g) (by simpa using X.pow_mem (s j).mem l) n).symm.trans 
      (E.of_eq_zero.2 (by simpa using smul_of_eq_zero.1 e _))⟩

namespace Hulls
variable (h : Hulls φ R)

structure Side (E : φ.Elements d N M) where
  (L Q : X.Mod)
  EL : φ.Elements d (h.L N) L
  EQ : φ.Elements d (h.Q N) Q
  η : M ⟶ L
  π : L ⟶ Q
  η_of (g n) : η (E.of g n) = EL.of g ((h.η N).app _ n)
  π_of (g n) : π (EL.of g n) = EQ.of g ((h.π N).app _ n)
  short : X.ShortExact η.hom π.hom

instance : Nonempty (h.Side E) := by
  obtain ⟨L, ⟨EL⟩⟩ := E.other (h.L N)
  obtain ⟨Q, ⟨EQ⟩⟩ := E.other (h.Q N)
  obtain ⟨η, p⟩ := E.exists_map EL (h.η N)
  obtain ⟨π, q⟩ := EL.exists_map EQ (h.π N)
  have ex a : Exact ((h.η N).app a) ((h.π N).app a) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((GrMod.exact_iff _).1 (h.nearly N).exact a)
  have : Epi (h.π N) := (h.nearly N).epi
  refine ⟨⟨L, Q, EL, EQ, η, π, p, q, E.ker_le η fun g n z => h.torsion E (by simpa [p] using z),
    E.induction (fun g n => by simp [p, q, (ex _).apply_apply_eq_zero]) (by simp +contextual [add_mem]), fun m z _ _ => ⟨0, ?_⟩, fun m _ _ => ⟨0, ?_⟩⟩⟩
  all_goals rw [pow_zero, one_smul]
  · refine EL.ker_le π (S := η.hom.range) (fun g n z => ?_) z
    obtain ⟨n, rfl⟩ := (ex _ n).1 (by simpa [q] using z)
    exact ⟨_, p g n⟩
  · refine EQ.induction (P := (· ∈ π.hom.range)) (fun g n => ?_) (fun _ _ => add_mem) m
    obtain ⟨n, rfl⟩ := (ModuleCat.epi_iff_surjective ((h.π N).app _)).1 inferInstance n
    exact ⟨_, q g n⟩

variable {h} in
theorem Side.lift (s : h.Side E) (s' : h.Side E') {c f u} (o : E.Over E' c f u) : ∃ v w v' w', f ≫ h.η N' = h.η N ≫ v ∧ v ≫ h.π N' = h.π N ≫ w ∧
    s.EL.Over s'.EL c v v' ∧ s.EQ.Over s'.EQ c w w' ∧ (∀ m, v' (s.η m) = s'.η (u m)) ∧ ∀ m, w' (s.π m) = s'.π (v' m) := by
  obtain ⟨v, w, p, q⟩ := h.lift f
  obtain ⟨v', a⟩ := s.EL.exists_over s'.EL c v
  obtain ⟨w', b⟩ := s.EQ.exists_over s'.EQ c w
  refine ⟨v, w, _, _, p, q, a, b, E.induction (fun g n => ?_) (by simp +contextual), s.EL.induction (fun g n => ?_) (by simp +contextual)⟩
  · rw [s.η_of, a, o, s'.η_of, LinearMap.map_smul]
    exact congr(s'.EL.of g (c • ($p).app _ n)).symm
  · rw [s.π_of, a, b, s'.π_of, LinearMap.map_smul]
    exact congr(s'.EQ.of g (c • ($q).app _ n)).symm

theorem injective (N a) : Injective ((𝔸.ModuleCohomology R a 0).map (h.η N)) := (injective_iff_map_eq_zero _).2 fun c z => by
  obtain ⟨D⟩ := 𝔸.nonempty_delta R a (neg_add_cancel 1)
  obtain ⟨b, rfl⟩ := (D.exact₁ (h.nearly N) c).1 z
  have : Subsingleton ((𝔸.ModuleCohomology R a (-1)).obj (h.Q N)) := ModuleCat.subsingleton_of_isZero (𝔸.isZero_H_single (.inl (by simp)))
  exact (congrArg _ (this.elim b 0)).trans (map_zero _)

theorem bijective (N a) : Bijective ((𝔸.toH₀ R a).app (h.L N)) := (ConcreteCategory.isIso_iff_bijective _).1 (good_iff.1 (h.good N a)).1

omit h in
theorem map_toH₀ (f : N ⟶ N') {a} (n : N.obj a) : (𝔸.ModuleCohomology R a 0).map f ((𝔸.toH₀ R a).app N n) = (𝔸.toH₀ R a).app N' (f.app a n) :=
  congr($((𝔸.toH₀ R a).naturality f) n).symm

include h in
theorem toH₀_eq_zero (E : φ.Elements d N M) (n : N.obj (d g)) : (𝔸.toH₀ R _).app N n = 0 ↔ X.toH M (E.of g n) = 0 := by
  obtain ⟨s⟩ : Nonempty (h.Side E) := inferInstance
  rw [← map_eq_zero_iff _ (h.injective N _), map_toH₀, map_eq_zero_iff _ (h.bijective N _).1, ← map_eq_zero_iff _ s.short.injective,
    Variety.mapH_toH, s.η_of, ← s.EL.of_eq_zero]
  exact ⟨fun z => by rw [z, map_zero], fun z => (h.good' s.EL g).eq_zero (s.EL.of_mem ..) (Variety.toH_eq_zero.1 z)⟩

variable {h} (g) in
theorem Side.zero (s : h.Side E) : ∃ e : (𝔸.ModuleCohomology R (d g) 0).obj N →+ X.H 0 M, Injective e ∧ (∀ c, c ∈ (M.H 0).deg g ↔ ∃ b, e b = c) ∧
    ∀ c (p : (h.L N).obj (d g)), (𝔸.toH₀ R _).app _ p = (𝔸.ModuleCohomology R _ 0).map (h.η N) c → X.mapH 0 s.η.hom (e c) = X.toH s.L (s.EL.of g p) := by
  obtain ⟨D⟩ := 𝔸.nonempty_delta R (d g) (zero_add 1)
  have key (p : (h.L N).obj (d g)) : (∃ c, (𝔸.ModuleCohomology R _ 0).map (h.η N) c = (𝔸.toH₀ R _).app _ p) ↔ X.mapH 0 s.π.hom (X.toH s.L (s.EL.of g p)) = 0 := by
    rw [Variety.mapH_toH, s.π_of, ← h.toH₀_eq_zero, ← map_toH₀]
    exact (D.exact₂ (h.nearly N) _).symm
  choose p hp using fun c => (h.bijective N (d g)).2 ((𝔸.ModuleCohomology R _ 0).map (h.η N) c)
  choose e m he using fun c => s.short.exists₂ (s.L.toH.map_mem (s.EL.of_mem g (p c))) ((key _).1 ⟨c, (hp c).symm⟩)
  have w c (q : (h.L N).obj (d g)) (z : (𝔸.toH₀ R _).app _ q = (𝔸.ModuleCohomology R _ 0).map (h.η N) c) : X.mapH 0 s.η.hom (e c) = X.toH s.L (s.EL.of g q) :=
    (h.bijective N _).1 ((hp c).trans z.symm) ▸ he c
  refine ⟨.mk' e fun a b => s.short.injective ?_, fun a b z => h.injective N _ ?_, fun c => ⟨fun z => ?_, by rintro ⟨b, rfl⟩; exact m b⟩, w⟩
  · rw [w _ (p a + p b) (by rw [map_add, map_add, hp, hp]), map_add, map_add, map_add, w a _ (hp a), w b _ (hp b)]
  · rw [← hp, ← hp, s.EL.injective g ((h.good' s.EL g).bijOn.injOn (s.EL.of_mem ..) (s.EL.of_mem ..) ((he a).symm.trans ((congrArg _ z).trans (he b))))]
  · obtain ⟨q, l, v⟩ := (h.good' s.EL g).exists ((Variety.Mod.mapH s.η 0).map_mem z)
    obtain ⟨q, rfl⟩ := s.EL.mem_deg.1 l
    obtain ⟨b, u⟩ := (key q).2 ((s.short.exact₂ 0 _).2 ⟨c, v.symm⟩)
    exact ⟨b, s.short.injective ((w b q u.symm).trans v)⟩

end Hulls

variable (φ R d g) in
theorem exists_compare : ∃ C : Compare φ R d g 0 0, ∀ {N M} (E : φ.Elements d N M) n, C.map E ((𝔸.toH₀ R _).app N n) = X.toH M (E.of g n) := by
  obtain ⟨h⟩ : Nonempty (Hulls φ R) := inferInstance
  have s {N M} (E : φ.Elements d N M) : h.Side E := Classical.arbitrary _
  choose e i m w using fun N M (E : φ.Elements d N M) => (s E).zero g
  refine ⟨⟨e _ _, i _ _, m _ _, fun {N M N' M' E E' c f u} o b => (s E').short.injective ?_⟩, fun {N M} E n => (s E).short.injective ?_⟩
  · obtain ⟨v, -, v', -, p, -, a, -, q, -⟩ := (s E).lift (s E') o
    obtain ⟨n, z⟩ := (h.bijective N (d g)).2 ((𝔸.ModuleCohomology R _ 0).map (h.η N) b)
    rw [Variety.mapH_mapH, show (s E').η.hom ∘ₗ u = v' ∘ₗ (s E).η.hom from (LinearMap.ext q).symm, ← Variety.mapH_mapH, w _ _ E b n z,
      Variety.mapH_toH, a, w _ _ E' _ (c • v.app _ n)]
    rw [map_smul, map_smul, ← Hulls.map_toH₀, z, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, p]
  · rw [w _ _ E _ _ (Hulls.map_toH₀ ..).symm, Variety.mapH_toH, (s E).η_of]

theorem Compare.succ {j : ℤ} {i : ℕ} (C : Compare φ R d g j i) (l : 0 ≤ j) : Nonempty (Compare φ R d g (j + 1) (i + 1)) := by
  obtain ⟨h⟩ : Nonempty (Hulls φ R) := inferInstance
  obtain ⟨D⟩ := 𝔸.nonempty_delta R (d g) (j := j) rfl
  have s {N M} (E : φ.Elements d N M) : h.Side E := Classical.arbitrary _
  let δ N : (𝔸.ModuleCohomology R (d g) j).obj (h.Q N) →ₗ[R] (𝔸.ModuleCohomology R (d g) (j + 1)).obj N := (D.δ (h.nearly N) :).hom
  have surj N : Surjective (δ N) := fun c =>
    (D.exact₁ (h.nearly N) c).1 ((ModuleCat.subsingleton_of_isZero ((good_iff.1 (h.good N _)).2 _ (by omega))).elim ..)
  have ex N M (E : φ.Elements d N M) : ∃ e : (𝔸.ModuleCohomology R (d g) (j + 1)).obj N →+ X.H (i + 1) M, Injective e ∧
      ∀ c, e (δ N c) = (s E).short.δ i (C.map (s E).EQ c) := by
    have nat b := C.natural (E := (s E).EL) (E' := (s E).EQ) (c := 1) (f := h.π N) (u := (s E).π.hom) (by simp [Elements.Over, (s E).π_of]) b
    simp only [one_smul] at nat
    have key c : δ N c = 0 ↔ (s E).short.δ i (C.map (s E).EQ c) = 0 := by
      refine (D.exact₃ (h.nearly N) c).trans ⟨fun ⟨b, e⟩ => ((s E).short.exact₃ i _).2 ⟨_, e ▸ nat b⟩, fun z => ?_⟩
      obtain ⟨b, m, e⟩ := (s E).short.exists₃ ((C.mem_deg _ _).2 ⟨c, rfl⟩) z
      obtain ⟨b, rfl⟩ := (C.mem_deg (s E).EL b).1 m
      exact ⟨b, C.injective _ ((nat b).symm.trans e)⟩
    let e := (δ N).toAddMonoidHom.liftOfSurjective (surj N) ⟨((s E).short.δ i).toAddMonoidHom.comp (C.map (s E).EQ), fun c => (key c).1⟩
    have w c : e (δ N c) = (s E).short.δ i (C.map (s E).EQ c) := (δ N).toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _ c
    exact ⟨e, (injective_iff_map_eq_zero _).2 ((surj N).forall.2 fun c z => (key c).2 (w c ▸ z)), w⟩
  choose e inj w using ex
  refine ⟨⟨e _ _, inj _ _, fun {N M} E c => ⟨fun m => ?_, ?_⟩, fun {N M N' M' E E' c f u} o => (surj N).forall.2 fun b => ?_⟩⟩
  · obtain ⟨b, m', rfl⟩ := (s E).short.exists₁ m (((h.good' (s E).EL g).higher i).le ((Variety.Mod.mapH (s E).η _).map_mem m))
    obtain ⟨b, rfl⟩ := (C.mem_deg (s E).EQ b).1 m'
    exact ⟨_, w _ _ E b⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := surj N b
    exact w _ _ E b ▸ (s E).short.δ_mem ((C.mem_deg _ _).2 ⟨b, rfl⟩)
  · obtain ⟨v, t, v', t', p, q, -, a, p', q'⟩ := (s E).lift (s E') o
    rw [w, (s E).short.mapH_δ (s E').short u v' t' p' q', C.natural a, ← w, map_smul]
    exact congr(e _ _ E' (c • $(D.natural (h.nearly N) (h.nearly N') ⟨f, v, t, p, q⟩) b)).symm

theorem nonempty_compare : ∀ i : ℕ, Nonempty (Compare φ R d g i i)
  | 0 => (exists_compare φ R d g).nonempty
  | i + 1 => (nonempty_compare i).elim (·.succ (by simp))

end RamanujanBound.Axes.Affine
