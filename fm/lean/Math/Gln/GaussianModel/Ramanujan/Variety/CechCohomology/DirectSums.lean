import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Sections

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory TensorProduct Function DirectSum
variable {k : Type} [CommRing k] {X : Variety k} {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {i : ℕ} {ι : Type}

theorem Cech.exists_fg (z : N ⊗[X.A] M) : ∃ S : Submodule X.A M, S.FG ∧ ∃ y, S.subtype.lTensor N y = z := by
  obtain ⟨S, h, e⟩ := exists_finite_submodule_right_of_setFinite {z} (Set.finite_singleton z)
  exact ⟨S, Module.Finite.iff_fg.1 h, e rfl⟩

theorem exists_fg_H (c : X.H i M) : ∃ S : Submodule X.A M, S.FG ∧ ∃ b, X.mapH i S.subtype b = c := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := cls_surjective c
  obtain ⟨S, hS, y, rfl⟩ := Cech.exists_fg z
  exact ⟨S, hS, X.cls i S ⟨y, Cech.lTensor_injective (ShortExact.sub S).inj (by rwa [← d_lTensor, map_zero])⟩, rfl⟩

theorem exists_fg_H_eq_zero {S : Submodule X.A M} {c : X.H i S} (h : X.mapH i S.subtype c = 0) :
    ∃ T : Submodule X.A M, T.FG ∧ ∀ (U : Submodule X.A M) (le : S ≤ U), T ≤ U → X.mapH i (Submodule.inclusion le) c = 0 := by
  cases i with
  | zero => exact ⟨⊥, Submodule.fg_bot, by simp [(map_eq_zero_iff _ (ShortExact.sub S).injective).1 h]⟩
  | succ i =>
    obtain ⟨z, rfl⟩ := cls_surjective c
    obtain ⟨w, e : _ = S.subtype.lTensor _ z.1⟩ := cls_eq_zero.1 h
    obtain ⟨T, hT, y, rfl⟩ := Cech.exists_fg w
    refine ⟨T, hT, fun U le le' => cls_eq_zero.2 ⟨(Submodule.inclusion le').lTensor _ y, (?_ : _ = (Submodule.inclusion le).lTensor _ z.1)⟩⟩
    refine Cech.lTensor_injective (ShortExact.sub U).inj ?_
    rwa [← d_lTensor, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]

section
variable {L : ι → Type} [∀ j, AddCommGroup (L j)] [∀ j, Module X.A (L j)]

variable (X) in
structure IsSum (u : ∀ j, L j →ₗ[X.A] M) (p : ∀ j, M →ₗ[X.A] L j) : Prop where
  retract (j : ι) (x : L j) : p j (u j x) = x
  sum (m : M) : ∀ᶠ t : Finset ι in Filter.atTop, ∑ j ∈ t, u j (p j m) = m

theorem IsSum.H {u : ∀ j, L j →ₗ[X.A] M} {p : ∀ j, M →ₗ[X.A] L j} (h : X.IsSum u p) (i : ℕ) :
    X.IsSum (fun j => X.mapH i (u j)) fun j => X.mapH i (p j) := by
  refine ⟨fun j c => by simp [mapH_mapH, show p j ∘ₗ u j = .id from LinearMap.ext (h.retract j)], fun c => ?_⟩
  obtain ⟨_, ⟨s, rfl⟩, b, rfl⟩ := exists_fg_H c
  filter_upwards [s.eventually_all.2 fun m _ => h.sum m] with t ht
  have e : (∑ j ∈ t, u j ∘ₗ p j) ∘ₗ (Submodule.span X.A s).subtype = (Submodule.span X.A (s : Set M)).subtype :=
    LinearMap.ext fun m => LinearMap.eqOn_span (f := ∑ j ∈ t, u j ∘ₗ p j) (g := .id) (fun m hm => by simpa using ht m hm) m.2
  simpa [mapH_comp] using congr(X.mapH i $e b)

variable (X L) in
theorem isSum_pi [Finite ι] [DecidableEq ι] : X.IsSum (LinearMap.single X.A L) LinearMap.proj :=
  have := Fintype.ofFinite ι
  ⟨by simp, fun m => (Filter.eventually_ge_atTop .univ).mono fun t e => Finset.univ_subset_iff.1 e ▸ Finset.univ_sum_single m⟩

variable (X L) in
theorem isSum_sum [DecidableEq ι] : X.IsSum (lof X.A ι L) (component X.A ι L) := by
  classical
  refine ⟨by simp, fun m => (Filter.eventually_ge_atTop m.support).mono fun t e => ?_⟩
  exact (Finset.sum_subset e fun j _ h => (congrArg _ (DFinsupp.notMem_support_iff.1 h)).trans (map_zero _)).symm.trans (sum_support_of m)

variable (X M ι) in
theorem isSum_finsupp : X.IsSum (L := fun _ : ι => M) (M := ι →₀ M) Finsupp.lsingle Finsupp.lapply :=
  ⟨by simp, fun m => (Filter.eventually_ge_atTop m.support).mono fun _ e => (m.sum_of_support_subset e Finsupp.single (by simp)).symm.trans m.sum_single⟩
end

variable (X i M N) in
def prodH : X.H i (M × N) ≃ₗ[X.A] X.H i M × X.H i N := .ofBijective ((X.mapH i (.fst ..)).prod (X.mapH i (.snd ..))) <| by
  refine bijective_iff_has_inverse.2 ⟨fun c => X.mapH i (.inl ..) c.1 + X.mapH i (.inr ..) c.2, fun c => ?_, fun c => by simp [mapH_mapH]⟩
  have e : LinearMap.inl X.A M N ∘ₗ .fst .. + .inr .. ∘ₗ .snd .. = .id := by ext <;> simp
  simpa [mapH_comp] using congr(X.mapH i $e c)

@[simp] theorem prodH_apply (c : X.H i (M × N)) : X.prodH M N i c = (X.mapH i (.fst ..) c, X.mapH i (.snd ..) c) := rfl

section
variable (X i) (L : ι → Type) [∀ j, AddCommGroup (L j)] [∀ j, Module X.A (L j)]

def piH [Finite ι] : X.H i (∀ j, L j) ≃ₗ[X.A] ∀ j, X.H i (L j) := .ofBijective (.pi fun j => X.mapH i (.proj j)) <| by
  classical
  have := Fintype.ofFinite ι
  refine ⟨(injective_iff_map_eq_zero _).2 fun c h => H_pi_eq_zero (congrFun h), fun c => ⟨∑ j, X.mapH i (.single X.A L j) (c j), funext fun j => ?_⟩⟩
  rw [LinearMap.pi_apply, map_sum, Fintype.sum_eq_single j fun l n => ?_]
  · exact ((X.isSum_pi L).H i).retract j _
  · simp [mapH_mapH, LinearMap.proj_comp_single_ne X.A L j l n.symm]

@[simp] theorem piH_apply [Finite ι] (c : X.H i (∀ j, L j)) (j : ι) : X.piH i L c j = X.mapH i (.proj j) c := rfl

def sumH [DecidableEq ι] : (⨁ j, X.H i (L j)) ≃ₗ[X.A] X.H i (⨁ j, L j) := .ofBijective (toModule X.A ι _ fun j => X.mapH i (lof X.A ι L j)) <| by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c h => ext_component X.A fun j => ?_, fun c => ?_⟩
  · have e : X.mapH i (component X.A ι L j) ∘ₗ (toModule X.A ι _ fun j => X.mapH i (lof X.A ι L j)) = component X.A ι _ j := by
      refine linearMap_ext _ fun l => LinearMap.ext fun b => ?_
      obtain rfl | n := eq_or_ne l j
      · simpa using ((X.isSum_sum L).H i).retract l b
      · simp [mapH_mapH, component.of, n, show component X.A ι L j ∘ₗ lof X.A ι L l = 0 by ext; simp [component.of, n]]
    simp [← e, h]
  · obtain ⟨t, ht⟩ := (((X.isSum_sum L).H i).sum c).exists
    exact ⟨∑ j ∈ t, lof X.A ι _ j (X.mapH i (component X.A ι L j) c), by simpa using ht⟩

@[simp] theorem sumH_lof [DecidableEq ι] (j : ι) (c : X.H i (L j)) :
    X.sumH i L (lof X.A ι (fun j => X.H i (L j)) j c) = X.mapH i (lof X.A ι L j) c := toModule_lof X.A (φ := fun j => X.mapH i (lof X.A ι L j)) j c

variable {X i L} in
theorem H_sum_eq_zero {c : X.H i (⨁ j, L j)} (h : ∀ j, X.mapH i (component X.A ι L j) c = 0) : c = 0 := by
  classical
  simpa [h, eq_comm] using (((X.isSum_sum L).H i).sum c).exists

end

section
variable (X i M) (R V : Type) [CommRing R] [Algebra R X.A] [Module R M] [IsScalarTower R X.A M] [Module R (X.H i M)]
  [IsScalarTower R X.A (X.H i M)] [AddCommGroup V] [Module R V]

def toTensorH : X.H i M ⊗[R] V →ₗ[X.A] X.H i (M ⊗[R] V) :=
  letI : Module R (X.H i (M ⊗[R] V)) := .compHom _ (algebraMap R X.A)
  haveI : IsScalarTower R X.A (X.H i (M ⊗[R] V)) := .of_algebraMap_smul fun _ _ => rfl
  AlgebraTensorModule.lift
  { toFun c :=
      { toFun v := X.mapH i ((AlgebraTensorModule.mk R X.A M V).flip v) c
        map_add' := by simp
        map_smul' r v := by
          rw [map_smul, ← algebraMap_smul X.A r, mapH_smul]
          rfl }
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }

@[simp] theorem toTensorH_tmul (c : X.H i M) (v : V) :
    X.toTensorH M i R V (c ⊗ₜ v) = X.mapH i ((AlgebraTensorModule.mk R X.A M V).flip v) c := rfl

theorem toTensorH_bijective [Module.Flat R V] : Bijective (X.toTensorH M i R V) := by
  let _ (i) : Module R (X.cech.K i) := .compHom _ (algebraMap R X.A)
  have _ (i) : IsScalarTower R X.A (X.cech.K i) := .of_algebraMap_smul fun _ _ => rfl
  let e (i) := AlgebraTensorModule.assoc R X.A X.A (X.cech.K i) M V
  let d := ((X.cech.d i).hom.rTensor M).restrictScalars R
  let j := (X.cocycles i M).subtype.restrictScalars R
  let q := (X.cls i M).restrictScalars R
  have comm (x) : (X.cech.d i).hom.rTensor _ (e i x) = e (i + 1) (d.rTensor V x) := by
    induction x with
    | add => simp only [map_add, *]
    | tmul x v => induction x with
      | add => simp only [add_tmul, map_add, *]
      | tmul => rfl
  have key (w) : ∃ z : X.cocycles i (M ⊗[R] V), z.1 = e i (j.rTensor V w) ∧ X.toTensorH M i R V (q.rTensor V w) = X.cls i _ z := by
    induction w with
    | add x y hx hy =>
      obtain ⟨⟨a, h, h'⟩, b, l, l'⟩ := hx, hy
      exact ⟨a + b, by simp only [map_add, Submodule.coe_add, h, l], by simp only [map_add, h', l']⟩
    | tmul z v =>
      refine ⟨_, (?_ : LinearMap.lTensor _ _ z.1 = e i (z.1 ⊗ₜ v)), rfl⟩
      induction z.1 with
      | add => simp only [add_tmul, map_add, *]
      | tmul => rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun c h => ?_, fun c => ?_⟩
  · obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective V (g := q) cls_surjective c
    obtain ⟨z, hz, l⟩ := key w
    suffices ∀ z ∈ X.coboundaries (M ⊗[R] V) i, ∃ w, e i (j.rTensor V w) = z ∧ q.rTensor V w = 0 by
      obtain ⟨w', a, b⟩ := this z (cls_eq_zero.1 (l ▸ h))
      rwa [← Module.Flat.rTensor_preserves_injective_linearMap (M := V) j Subtype.val_injective ((e i).injective (a.trans hz))]
    cases i with
    | zero => exact fun z h => ⟨0, by simpa using Eq.symm h, map_zero _⟩
    | succ i =>
      rintro _ ⟨y, rfl⟩
      induction y with
      | add x y hx hy =>
        obtain ⟨⟨a, h, h'⟩, b, l, l'⟩ := hx, hy
        exact ⟨a + b, by simp only [map_add, h, l], by simp only [map_add, h', l', add_zero]⟩
      | tmul c y => induction y with
        | add x y hx hy =>
          obtain ⟨⟨a, h, h'⟩, b, l, l'⟩ := hx, hy
          exact ⟨a + b, by simp only [tmul_add, map_add, h, l], by simp only [map_add, h', l', add_zero]⟩
        | tmul m v =>
          have b : X.cech.d i c ⊗ₜ m ∈ X.coboundaries M (i + 1) := ⟨c ⊗ₜ m, rfl⟩
          exact ⟨⟨_, Cech.d_coboundary b⟩ ⊗ₜ v, rfl, (congrArg (· ⊗ₜ[R] v) (cls_eq_zero.2 b)).trans (zero_tmul ..)⟩
  · obtain ⟨z, rfl⟩ := cls_surjective c
    obtain ⟨x, hx⟩ := (e i).surjective z
    obtain ⟨w, rfl⟩ := (Module.Flat.rTensor_exact V (f := j) (g := d) ((X.cech.d i).hom.rTensor M).exact_subtype_ker_map x).1
      ((e _).injective (by rw [← comm, hx, map_zero]; exact z.2))
    obtain ⟨z', hz, l⟩ := key w
    exact ⟨_, l.trans (congrArg _ (Subtype.ext (hz.trans hx)))⟩

def tensorH [Module.Flat R V] : X.H i M ⊗[R] V ≃ₗ[X.A] X.H i (M ⊗[R] V) := .ofBijective (X.toTensorH M i R V) (toTensorH_bijective ..)

@[simp] theorem tensorH_apply [Module.Flat R V] (c : X.H i M ⊗[R] V) : X.tensorH M i R V c = X.toTensorH M i R V c := rfl
end

namespace Mod
variable {M N : X.Mod} {L : ι → X.Mod} {g : X.G}

theorem exists_fg_H {c : X.H i M} (h : c ∈ (M.H i).deg g) :
    ∃ (S : Submodule X.A M) (_ : M.Homog S), S.FG ∧ ∃ b ∈ ((M.sub S).H i).deg g, X.mapH i S.subtype b = c := by
  obtain ⟨T, ⟨t, rfl⟩, b, rfl⟩ := Variety.exists_fg_H c
  let S := Submodule.span X.A (⋃ m ∈ t, (M.proj · m) '' M.degrees m)
  have : M.Homog S := M.homog_span <| by
    simp only [Set.mem_iUnion]
    rintro _ ⟨m, -, g, -, rfl⟩
    exact ⟨g, M.proj_mem ..⟩
  have le : Submodule.span X.A t ≤ S := Submodule.span_le.2 fun m hm =>
    M.sum_proj m ▸ S.sum_mem fun g hg => Submodule.subset_span (Set.mem_biUnion hm ⟨g, hg, rfl⟩)
  exact ⟨S, this, Submodule.fg_span (t.finite_toSet.biUnion fun _ _ => Set.toFinite _),
    exists_preimage (mapH (M.incl S) i) h ⟨X.mapH i (Submodule.inclusion le) b, mapH_mapH ..⟩⟩

theorem _root_.RamanujanBound.Variety.IsSum.eq_bot {u : ∀ j, L j ⟶ M} {p : ∀ j, M ⟶ L j} (h : X.IsSum (fun j => (u j).hom) fun j => (p j).hom) :
    M.deg g = ⊥ ↔ ∀ j, (L j).deg g = ⊥ := by
  refine ⟨fun e j => eq_bot_of_injective (u j) (LeftInverse.injective (h.retract j)) e, fun e => eq_bot_iff.2 fun m hm => ?_⟩
  have z (j) : p j m = 0 := (e j).le ((p j).map_mem hm)
  simpa [z, eq_comm] using (h.sum m).exists

theorem _root_.RamanujanBound.Variety.IsSum.H_eq_bot {u : ∀ j, L j ⟶ M} {p : ∀ j, M ⟶ L j} (h : X.IsSum (fun j => (u j).hom) fun j => (p j).hom) :
    (M.H i).deg g = ⊥ ↔ ∀ j, ((L j).H i).deg g = ⊥ := (h.H i).eq_bot (u := fun j => mapH (u j) i) (p := fun j => mapH (p j) i)

theorem exists_isSum_free (X : Variety k) (d : ι → X.G) : ∃ (u : ∀ j, X.O.twist (d j) ⟶ X.free d) (p : ∀ j, X.free d ⟶ X.O.twist (d j)),
    X.IsSum (fun j => (u j).hom) fun j => (p j).hom := by
  refine ⟨fun j => ⟨Finsupp.lsingle j, fun h => (Submodule.mem_iInf _).2 fun l => ?_⟩,
    fun j => ⟨Finsupp.lapply j, fun h => (Submodule.mem_iInf _).1 h j⟩, X.isSum_finsupp X.A ι⟩
  obtain rfl | n := eq_or_ne j l <;> simp [*]

theorem H_prod_eq_bot : ((M.prod N).H i).deg g = ⊥ ↔ (M.H i).deg g = ⊥ ∧ (N.H i).deg g = ⊥ :=
  ⟨fun h => ⟨eq_bot_of_surjective (mapH (fst M N) i) (fun c => ⟨X.mapH i (.inl ..) c, by simp [mapH_mapH]⟩) h,
    eq_bot_of_surjective (mapH (snd M N) i) (fun c => ⟨X.mapH i (.inr ..) c, by simp [mapH_mapH]⟩) h⟩,
    fun h => ShortExact.bot₂ (f := inl M N) (g := snd M N) (.of_exact LinearMap.inl_injective .inl_snd LinearMap.snd_surjective) h.1 h.2⟩

theorem H_pi_eq_bot [Finite ι] : ((pi L).H i).deg g = ⊥ ↔ ∀ j, ((L j).H i).deg g = ⊥ := by
  classical exact (X.isSum_pi fun j => L j).H_eq_bot (u := piIncl L) (p := piProj L)

theorem H_sum_eq_bot : ((sum L).H i).deg g = ⊥ ↔ ∀ j, ((L j).H i).deg g = ⊥ := by
  classical exact (X.isSum_sum fun j => L j).H_eq_bot (u := sumIncl L) (p := sumProj L)

theorem H_free_eq_bot {d : ι → X.G} : ((X.free d).H i).deg g = ⊥ ↔ ∀ j, (X.O.H i).deg (g + d j) = ⊥ := by
  obtain ⟨u, p, h⟩ := exists_isSum_free X d
  exact h.H_eq_bot.trans (forall_congr' fun j => (cohomologyDegreePart_twist X.O (d j) i g).congr_left)

end Mod
end RamanujanBound.Variety
