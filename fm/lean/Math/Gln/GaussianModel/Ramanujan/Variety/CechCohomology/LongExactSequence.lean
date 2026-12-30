import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Functoriality

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory TensorProduct Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P]

variable (X) in
structure ShortExact (f : M →ₗ[X.A] N) (g : N →ₗ[X.A] P) : Prop where
  inj (m : M) : f m = 0 → m ∈ X.torsion M
  comp (m : M) : g (f m) ∈ X.torsion P
  exact (n : N) : g n = 0 → ∀ a ∈ X.irr, ∃ (r : ℕ) (m : M), f m = a ^ r • n
  surj (p : P) : ∀ a ∈ X.irr, ∃ (r : ℕ) (n : N), g n = a ^ r • p

variable {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} {i : ℕ}

namespace Cech

theorem irr_smul_top (i : ℕ) : X.irr • (⊤ : Submodule X.A (X.cech.K i)) = ⊤ := by
  obtain ⟨n, s, L, ⟨e⟩, h⟩ := X.cech.charts i
  refine Submodule.eq_top_iff'.2 fun c => ?_
  rw [← Mod.inv_hom_apply e c, ← Finset.univ_sum_single (e.hom c), map_sum]
  refine sum_mem fun j _ => ?_
  obtain ⟨b, hb⟩ := (h j).2.2 (e.hom c j)
  rw [← hb, Pi.single_smul, map_smul]
  exact Submodule.smul_mem_smul (h j).1 trivial

theorem lTensor_eq_zero (h : ∀ m, f m ∈ X.torsion N) : f.lTensor (X.cech.K i) = 0 := TensorProduct.ext' fun c m => by
  obtain ⟨n, hn⟩ := mem_torsion_iff_pow.1 (h m)
  have (n : ℕ) : X.irr ^ n • (⊤ : Submodule X.A (X.cech.K i)) = ⊤ := by
    induction n <;> simp [pow_succ, mul_smul, irr_smul_top, *]
  exact Submodule.smul_induction_on (p := (· ⊗ₜ[X.A] f m = 0)) ((this n).ge trivial)
    (fun a ha c _ => by rw [smul_tmul, hn a ha, tmul_zero]) (by simp +contextual [add_tmul])

theorem exists_lTensor (h : ∀ n, g n = 0 → ∀ a ∈ X.irr, ∃ (r : ℕ) (m : M), f m = a ^ r • n) {z : X.cech.K i ⊗[X.A] N}
    (hz : g.lTensor _ z = 0) : ∃ y, f.lTensor _ y = z := by
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact (X.cech.K i) g.exact_subtype_ker_map z).1 hz
  refine (lTensor_exact _ f.exact_map_mkQ_range f.range.mkQ_surjective _).1 ?_
  rw [← LinearMap.lTensor_comp_apply, lTensor_eq_zero, LinearMap.zero_apply]
  exact fun n a ha => (h n n.2 a ha).imp fun r e => (Submodule.Quotient.mk_eq_zero _).2 e

theorem lTensor_injective (h : ∀ m, f m = 0 → m ∈ X.torsion M) : Injective (f.lTensor (X.cech.K i)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨y, rfl⟩ := exists_lTensor (f := (0 : M →ₗ[X.A] M)) (fun m e a ha => (h m e a ha).imp fun _ e => ⟨0, e.symm⟩) hz
  simp

theorem d_coboundary {z : X.cech.K i ⊗[X.A] M} (h : z ∈ X.coboundaries M i) : (X.cech.d i).hom.rTensor M z = 0 := by
  cases i with
  | zero => rw [show z = 0 from h, map_zero]
  | succ i =>
    obtain ⟨y, rfl⟩ := h
    induction y <;> simp_all [X.cech.d_d]

end Cech
open Cech

theorem mapH_eq_zero (h : ∀ m, f m ∈ X.torsion N) : X.mapH i f = 0 := by
  ext c; obtain ⟨z, rfl⟩ := cls_surjective c
  exact (mapH_cls (w := 0) (by simp [lTensor_eq_zero h])).trans (map_zero _)

theorem Null.H_eq_zero (h : X.Null M) (c : X.H i M) : c = 0 := by
  simpa using LinearMap.congr_fun (mapH_eq_zero (i := i) (f := .id) h) c

theorem mapH_injective (h : X.Null f.ker) : Injective (X.mapH 0 f) := by
  refine (injective_iff_map_eq_zero _).2 fun c e => ?_
  obtain ⟨z, rfl⟩ := cls_surjective c
  exact cls_eq_zero.2 ((map_eq_zero_iff _ (lTensor_injective (null_submodule.1 h))).1 (cls_eq_zero.1 e))

namespace ShortExact

theorem of_exact (hf : Injective f) (h : Function.Exact f g) (hg : Surjective g) : X.ShortExact f g :=
  ⟨fun m e => (map_eq_zero_iff f hf).1 e ▸ zero_mem _, fun m => h.apply_apply_eq_zero m ▸ zero_mem _,
    fun n e _ _ => ⟨0, by simpa using (h n).1 e⟩, fun p _ _ => ⟨0, hg _⟩⟩

theorem sub (S : Submodule X.A M) : X.ShortExact S.subtype S.mkQ := of_exact S.injective_subtype (LinearMap.exact_subtype_mkQ S) S.mkQ_surjective
theorem ker (h : X.Null (P ⧸ g.range)) : X.ShortExact g.ker.subtype g :=
  ⟨fun m e => (Subtype.ext e : m = 0) ▸ zero_mem _, by simp, fun n e _ _ => ⟨0, ⟨n, e⟩, by simp⟩, null_quotient.1 h⟩

theorem coker (h : X.Null f.ker) : X.ShortExact f f.range.mkQ :=
  ⟨null_submodule.1 h, fun m => f.exact_map_mkQ_range.apply_apply_eq_zero m ▸ zero_mem _,
    fun n e _ _ => ⟨0, by simpa using e⟩, fun p _ _ => ⟨0, f.range.mkQ_surjective _⟩⟩

theorem image (f : M →ₗ[X.A] N) : X.ShortExact f.ker.subtype f.rangeRestrict :=
  of_exact f.ker.injective_subtype (LinearMap.exact_iff.2 (by simp)) f.surjective_rangeRestrict

section
variable (E : X.ShortExact f g)
include E

theorem lTensor_surjective : Surjective (g.lTensor (X.cech.K i)) := fun _ => exists_lTensor (g := (0 : P →ₗ[X.A] P)) (fun p _ => E.surj p) (by simp)

theorem lTensor_comp (x : X.cech.K i ⊗[X.A] M) : g.lTensor _ (f.lTensor _ x) = 0 := by
  rw [← LinearMap.lTensor_comp_apply, lTensor_eq_zero (f := g ∘ₗ f) E.comp, LinearMap.zero_apply]

theorem exists_coboundary {z : X.cech.K i ⊗[X.A] P} (h : z ∈ X.coboundaries P i) : ∃ y ∈ X.coboundaries N i, g.lTensor _ y = z := by
  cases i with
  | zero => exact ⟨0, rfl, (map_zero _).trans h.symm⟩
  | succ i =>
    obtain ⟨z, rfl⟩ := h
    obtain ⟨y, rfl⟩ := E.lTensor_surjective z
    exact ⟨_, ⟨y, rfl⟩, (X.d_lTensor i g y).symm⟩

theorem exists_cocycle {z : X.cocycles i P} {y : X.cech.K i ⊗[X.A] N} (h : g.lTensor _ y = z.1) :
    ∃ x : X.cocycles (i + 1) M, f.lTensor _ x.1 = (X.cech.d i).hom.rTensor N y := by
  obtain ⟨x, hx⟩ := exists_lTensor E.exact (z := (X.cech.d i).hom.rTensor N y) (by simp [← d_lTensor, h])
  exact ⟨⟨x, lTensor_injective E.inj (by rw [← d_lTensor, hx, d_coboundary (i := i + 1) ⟨y, rfl⟩, map_zero])⟩, hx⟩

theorem exists_chase (c : X.H i P) : ∃ (z : X.cocycles i P) (y : X.cech.K i ⊗[X.A] N) (x : X.cocycles (i + 1) M),
    g.lTensor _ y = z.1 ∧ f.lTensor _ x.1 = (X.cech.d i).hom.rTensor N y ∧ X.cls i P z = c := by
  obtain ⟨z, rfl⟩ := cls_surjective c
  obtain ⟨y, hy⟩ := E.lTensor_surjective z.1
  obtain ⟨x, hx⟩ := E.exists_cocycle hy
  exact ⟨z, y, x, hy, hx, rfl⟩

theorem exists_δ (i : ℕ) : ∃ δ : X.H i P →ₗ[X.A] X.H (i + 1) M, ∀ (z : X.cocycles i P) (y : X.cech.K i ⊗[X.A] N) (x : X.cocycles (i + 1) M),
    g.lTensor _ y = z.1 → f.lTensor _ x.1 = (X.cech.d i).hom.rTensor N y → δ (X.cls i P z) = X.cls (i + 1) M x := by
  let S : Submodule X.A (X.H i P × X.H (i + 1) M) := .map ((X.cls i P).prodMap (X.cls (i + 1) M)) <|
    .comap ((X.cocycles i P).subtype.prodMap (f.lTensor _ ∘ₗ (X.cocycles (i + 1) M).subtype)) ((g.lTensor _).prod ((X.cech.d i).hom.rTensor N)).range
  have mem (z : X.cocycles i P) (y) (x : X.cocycles (i + 1) M) (hy : g.lTensor _ y = z.1) (hx : f.lTensor _ x.1 = (X.cech.d i).hom.rTensor N y) :
      (X.cls i P z, X.cls (i + 1) M x) ∈ S := ⟨(z, x), ⟨y, Prod.ext hy hx.symm⟩, rfl⟩
  suffices Bijective (Prod.fst ∘ S.subtype) by
    obtain ⟨δ, e⟩ := Submodule.exists_eq_graph this
    exact ⟨δ, fun z y x hy hx => (e.le (mem z y x hy hx)).symm⟩
  refine ⟨(injective_iff_map_eq_zero (LinearMap.fst _ _ _ ∘ₗ S.subtype)).2 ?_, fun c => ?_⟩
  · rintro ⟨_, ⟨z, x⟩, ⟨y, e⟩, rfl⟩ h
    obtain ⟨hy : g.lTensor _ y = z.1, hx : (X.cech.d i).hom.rTensor N y = f.lTensor _ x.1⟩ := Prod.ext_iff.1 e
    obtain ⟨b, hb, e⟩ := E.exists_coboundary (z := z.1) (cls_eq_zero.1 h)
    obtain ⟨w, hw⟩ := exists_lTensor E.exact (z := y - b) (by simp [e, hy])
    exact Subtype.ext (Prod.ext h ((cls_eq_zero (z := x)).2 ⟨w, lTensor_injective E.inj (by simp [← d_lTensor, hw, d_coboundary hb, hx])⟩))
  · obtain ⟨z, y, x, hy, hx, rfl⟩ := E.exists_chase c
    exact ⟨⟨_, mem z y x hy hx⟩, rfl⟩
end

def δ (E : X.ShortExact f g) (i : ℕ) : X.H i P →ₗ[X.A] X.H (i + 1) M := (E.exists_δ i).choose

variable (E : X.ShortExact f g)
include E

theorem δ_cls {z : X.cocycles i P} {y : X.cech.K i ⊗[X.A] N} {x : X.cocycles (i + 1) M} (hy : g.lTensor _ y = z.1)
    (hx : f.lTensor _ x.1 = (X.cech.d i).hom.rTensor N y) : E.δ i (X.cls i P z) = X.cls (i + 1) M x := (E.exists_δ i).choose_spec z y x hy hx

theorem injective : Injective (X.mapH 0 f) := mapH_injective (null_submodule.2 E.inj)
theorem exact₁ (i : ℕ) : Function.Exact (E.δ i) (X.mapH (i + 1) f) := by
  refine fun c => ⟨fun e => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := cls_surjective c
    obtain ⟨y, hy : _ = f.lTensor _ x.1⟩ := cls_eq_zero.1 e
    exact ⟨_, E.δ_cls (z := ⟨g.lTensor _ y, by simp [d_lTensor, hy, E.lTensor_comp]⟩) rfl hy.symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨z, y, x, hy, hx, rfl⟩ := E.exists_chase b
    rw [E.δ_cls hy hx]
    exact cls_eq_zero.2 ⟨y, hx.symm⟩

theorem exact₂ (i : ℕ) : Function.Exact (X.mapH i f) (X.mapH i g) := by
  refine LinearMap.exact_of_comp_of_mem_range (by rw [← mapH_comp]; exact mapH_eq_zero E.comp) fun c e => ?_
  obtain ⟨y, rfl⟩ := cls_surjective c
  obtain ⟨b, hb, e : _ = g.lTensor _ y.1⟩ := E.exists_coboundary (cls_eq_zero.1 e)
  obtain ⟨x, hx⟩ := exists_lTensor E.exact (z := y.1 - b) (by simp [e])
  refine ⟨X.cls i M ⟨x, lTensor_injective E.inj ?_⟩, cls_eq.2 (show f.lTensor _ x - _ ∈ _ by simpa [hx])⟩
  simp [← d_lTensor, hx, d_coboundary hb]

theorem exact₃ (i : ℕ) : Function.Exact (X.mapH i g) (E.δ i) := by
  refine fun c => ⟨fun e => ?_, ?_⟩
  · obtain ⟨z, y, x, hy, hx, rfl⟩ := E.exists_chase c
    rw [E.δ_cls hy hx] at e
    obtain ⟨b, hb⟩ := cls_eq_zero.1 e
    exact ⟨X.cls i N ⟨y - f.lTensor _ b, by simp [d_lTensor, hb, hx]⟩, mapH_cls (by simp [hy, E.lTensor_comp])⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨y, rfl⟩ := cls_surjective b
    exact (E.δ_cls (y := y.1) (x := 0) rfl (by simp)).trans (map_zero _)

theorem mapH_δ {M' N' P' : Type} [AddCommGroup M'] [Module X.A M'] [AddCommGroup N'] [Module X.A N'] [AddCommGroup P'] [Module X.A P']
    {f' : M' →ₗ[X.A] N'} {g' : N' →ₗ[X.A] P'} (E' : X.ShortExact f' g') (u : M →ₗ[X.A] M') (v : N →ₗ[X.A] N') (w : P →ₗ[X.A] P')
    (hu : ∀ m, v (f m) = f' (u m)) (hw : ∀ n, w (g n) = g' (v n)) (c : X.H i P) :
    X.mapH (i + 1) u (E.δ i c) = E'.δ i (X.mapH i w c) := by
  obtain ⟨z, y, x, hy, hx, rfl⟩ := E.exists_chase c
  rw [E.δ_cls hy hx]
  refine (E'.δ_cls (y := v.lTensor _ y) (?_ : _ = w.lTensor _ z.1) (?_ : f'.lTensor _ (u.lTensor _ x.1) = _)).symm
  · simp only [← hy, ← LinearMap.lTensor_comp_apply, show w ∘ₗ g = g' ∘ₗ v from LinearMap.ext hw]
  · simp only [d_lTensor, ← hx, ← LinearMap.lTensor_comp_apply, show v ∘ₗ f = f' ∘ₗ u from LinearMap.ext hu]

end ShortExact

theorem mapH_bijective (h : X.Null f.ker) (h' : X.Null (N ⧸ f.range)) (i : ℕ) : Bijective (X.mapH i f) := by
  have E : X.ShortExact f f.range.mkQ := .coker h
  refine ⟨?_, fun c => (E.exact₂ i c).1 (h'.H_eq_zero _)⟩
  cases i with
  | zero => exact E.injective
  | succ i =>
    refine (injective_iff_map_eq_zero _).2 fun c e => ?_
    obtain ⟨b, rfl⟩ := (E.exact₁ i c).1 e
    rw [h'.H_eq_zero b, map_zero]

theorem Mod.eq_bot_of_injective {M N : X.Mod} {d : X.G} (f : M ⟶ N) (hf : Injective f.hom) (h : N.deg d = ⊥) : M.deg d = ⊥ :=
  eq_bot_iff.2 fun _ hm => (map_eq_zero_iff _ hf).1 (h.le (f.map_mem hm))

theorem Mod.eq_bot_of_surjective {M N : X.Mod} {d : X.G} (f : M ⟶ N) (hf : Surjective f.hom) (h : M.deg d = ⊥) : N.deg d = ⊥ :=
  eq_bot_iff.2 fun n hn => by
    obtain ⟨m, hm, rfl⟩ := Mod.exists_preimage f hn (hf n)
    simp [show m = 0 from h.le hm]

theorem Mod.eq_bot_of_exact {M N P : X.Mod} {d : X.G} (f : M ⟶ N) (g : N ⟶ P) (e : Function.Exact f.hom g.hom) (h : M.deg d = ⊥)
    (h' : P.deg d = ⊥) : N.deg d = ⊥ := eq_bot_iff.2 fun n hn => by
  obtain ⟨m, hm, rfl⟩ := Mod.exists_preimage f hn ((e n).1 (h'.le (g.map_mem hn)))
  simp [show m = 0 from h.le hm]

namespace ShortExact
variable {M N P : X.Mod} {f : M ⟶ N} {g : N ⟶ P} (E : X.ShortExact f.hom g.hom) {d : X.G}
include E

theorem δ_mem {c : X.H i P} (h : c ∈ (P.H i).deg d) : E.δ i c ∈ (M.H (i + 1)).deg d := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨y, hy, e : g.hom.lTensor _ y = z.1⟩ := Mod.exists_preimage (Mod.tensorMap (𝟙 (X.cech.K i)) g) hz (E.lTensor_surjective z.1)
  obtain ⟨x, hx⟩ := E.exists_cocycle e
  refine ⟨x, Mod.mem_of_injective (u := Mod.tensorMap (𝟙 (X.cech.K (i + 1))) f) (lTensor_injective E.inj) ?_, (E.δ_cls e hx).symm⟩
  exact (congrArg (· ∈ (X.cech.K (i + 1)).tensorDeg N d) hx).mpr ((Mod.tensorMap (X.cech.d i) (𝟙 N)).map_mem hy)

@[simps] def delta (i : ℕ) : P.H i ⟶ M.H (i + 1) := ⟨E.δ i, E.δ_mem⟩

theorem exists₁ {c : X.H (i + 1) M} (h : c ∈ (M.H (i + 1)).deg d) (z : X.mapH (i + 1) f.hom c = 0) : ∃ b ∈ (P.H i).deg d, E.δ i b = c :=
  Mod.exists_preimage (E.delta i) h ((E.exact₁ i c).1 z)

theorem exists₂ {c : X.H i N} (h : c ∈ (N.H i).deg d) (z : X.mapH i g.hom c = 0) : ∃ b ∈ (M.H i).deg d, X.mapH i f.hom b = c :=
  Mod.exists_preimage (Mod.mapH f i) h ((E.exact₂ i c).1 z)

theorem exists₃ {c : X.H i P} (h : c ∈ (P.H i).deg d) (z : E.δ i c = 0) : ∃ b ∈ (N.H i).deg d, X.mapH i g.hom b = c :=
  Mod.exists_preimage (Mod.mapH g i) h ((E.exact₃ i c).1 z)

theorem bot₀ (h : (N.H 0).deg d = ⊥) : (M.H 0).deg d = ⊥ := Mod.eq_bot_of_injective (Mod.mapH f 0) E.injective h
theorem bot₁ (h : (P.H i).deg d = ⊥) (h' : (N.H (i + 1)).deg d = ⊥) : (M.H (i + 1)).deg d = ⊥ :=
  Mod.eq_bot_of_exact (E.delta i) (Mod.mapH f _) (E.exact₁ i) h h'

theorem bot₂ (h : (M.H i).deg d = ⊥) (h' : (P.H i).deg d = ⊥) : (N.H i).deg d = ⊥ :=
  Mod.eq_bot_of_exact (Mod.mapH f i) (Mod.mapH g i) (E.exact₂ i) h h'

theorem bot₃ (h : (N.H i).deg d = ⊥) (h' : (M.H (i + 1)).deg d = ⊥) : (P.H i).deg d = ⊥ :=
  Mod.eq_bot_of_exact (Mod.mapH g i) (E.delta i) (E.exact₃ i) h h'

end ShortExact
end RamanujanBound.Variety
