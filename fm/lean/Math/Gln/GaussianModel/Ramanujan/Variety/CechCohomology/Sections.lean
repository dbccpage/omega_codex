import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.LongExactSequence

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory TensorProduct Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {a : X.A} {i : ℕ}

theorem toH_bijective_of_chart (ha : a ∈ X.irr.radical) (h : Bijective fun m : M => a • m) : Bijective (X.toH M) := by
  obtain ⟨inj, ex, -⟩ := X.cech.resolves M ha h
  refine ⟨(injective_iff_map_eq_zero _).2 fun m e => (map_eq_zero_iff _ inj).1 (cls_eq_zero.1 e), fun c => ?_⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := cls_surjective c
  obtain ⟨m, rfl⟩ := (ex z).1 hz
  exact ⟨m, rfl⟩

theorem H_eq_zero_of_chart (ha : a ∈ X.irr.radical) (h : Bijective fun m : M => a • m) (c : X.H (i + 1) M) : c = 0 := by
  obtain ⟨z, rfl⟩ := cls_surjective c
  exact cls_eq_zero.2 (((X.cech.resolves M ha h).2.2 i z).1 z.2)

theorem exists_smul_H (S : Submonoid X.A) (h : ∀ m : M, ∃ a ∈ S, a • m ∈ X.torsion M) (c : X.H i M) : ∃ a ∈ S, a • c = 0 := by
  obtain ⟨z, rfl⟩ := cls_surjective c
  suffices ∀ z : X.cech.K i ⊗[X.A] M, ∃ a ∈ S, a • z = 0 from
    (this z).imp fun a e => ⟨e.1, by rw [← map_smul, show a • z = 0 from Subtype.ext e.2, map_zero]⟩
  intro z
  induction z with
  | tmul c m => exact (h m).imp fun a e => ⟨e.1, by
      simpa using LinearMap.congr_fun (Cech.lTensor_eq_zero (f := (X.torsion M).subtype) (·.2)) (c ⊗ₜ ⟨_, e.2⟩)⟩
  | add x y hx hy =>
    obtain ⟨⟨a, ha, e⟩, b, hb, e'⟩ := hx, hy
    exact ⟨a * b, S.mul_mem ha hb, by rw [smul_add, mul_smul, mul_smul, e', smul_comm, e]; simp⟩

theorem mapH_local_of (S : Submonoid X.A) {f : M →ₗ[X.A] N} (K : ∀ {i} (c : X.H i f.ker), ∃ a ∈ S, a • c = 0)
    (Q : ∀ {i} (c : X.H i (N ⧸ f.range)), ∃ a ∈ S, a • c = 0) (i : ℕ) :
    (∀ c, X.mapH i f c = 0 → ∃ a ∈ S, a • c = 0) ∧ ∀ c, ∃ a ∈ S, ∃ b, X.mapH i f b = a • c := by
  have E : X.ShortExact _ _ := .image f
  have F : X.ShortExact _ _ := .sub f.range
  have comp (c) : X.mapH i f c = X.mapH i f.range.subtype (X.mapH i f.rangeRestrict c) := (mapH_mapH f.range.subtype f.rangeRestrict c).symm
  refine ⟨fun c e => ?_, fun c => ?_⟩
  · obtain ⟨a, ha, z⟩ : ∃ a ∈ S, a • X.mapH i f.rangeRestrict c = 0 := by
      rw [comp] at e
      cases i with
      | zero => exact ⟨1, S.one_mem, F.injective (by simpa)⟩
      | succ i =>
        obtain ⟨b, hb⟩ := (F.exact₁ i _).1 e
        exact (Q b).imp fun a e => ⟨e.1, by rw [← hb, ← map_smul, e.2, map_zero]⟩
    obtain ⟨b, hb⟩ := (E.exact₂ i (a • c)).1 (by rwa [map_smul])
    obtain ⟨a', ha', z⟩ := K b
    exact ⟨a' * a, S.mul_mem ha' ha, by rw [mul_smul, ← hb, ← map_smul, z, map_zero]⟩
  · obtain ⟨a, ha, z⟩ := Q (X.mapH i f.range.mkQ c)
    obtain ⟨b, hb⟩ := (F.exact₂ i (a • c)).1 (by rwa [map_smul])
    obtain ⟨a', ha', z⟩ := K (E.δ i b)
    obtain ⟨b', hb'⟩ := (E.exact₃ i (a' • b)).1 (by rwa [map_smul])
    exact ⟨a' * a, S.mul_mem ha' ha, b', by rw [comp, hb', map_smul, hb, mul_smul]⟩

theorem mapH_local (S : Submonoid X.A) {f : M →ₗ[X.A] N} (inj : ∀ m, f m = 0 → ∃ a ∈ S, a • m = 0) (surj : ∀ n, ∃ a ∈ S, ∃ m, f m = a • n)
    (i : ℕ) : (∀ c, X.mapH i f c = 0 → ∃ a ∈ S, a • c = 0) ∧ ∀ c, ∃ a ∈ S, ∃ b, X.mapH i f b = a • c :=
  mapH_local_of S (exists_smul_H S fun m : f.ker => let ⟨a, h, e⟩ := inj m m.2; ⟨a, h, (Subtype.ext e : a • m = 0) ▸ zero_mem _⟩)
    (exists_smul_H S <| f.range.mkQ_surjective.forall.2 fun n =>
      let ⟨a, h, e⟩ := surj n; ⟨a, h, by rw [show a • f.range.mkQ n = 0 from (Submodule.Quotient.mk_eq_zero f.range).2 e]; exact zero_mem _⟩) i

theorem smul_bijective_H (h : Bijective fun m : M => a • m) (i : ℕ) : Bijective fun c : X.H i M => a • c := by
  convert (X.congrH i (.ofBijective (LinearMap.lsmul X.A M a) h)).bijective with c
  exact (mapH_lsmul a c).symm

theorem exists_pow_smul_H (h : ∀ m : M, ∃ n : ℕ, a ^ n • m ∈ X.torsion M) (c : X.H i M) : ∃ n : ℕ, a ^ n • c = 0 := by
  obtain ⟨_, ⟨n, rfl⟩, e⟩ := exists_smul_H (.powers a) (fun m => let ⟨n, e⟩ := h m; ⟨_, ⟨n, rfl⟩, e⟩) c
  exact ⟨n, e⟩

instance (S : Submonoid X.A) (f : M →ₗ[X.A] N) [IsLocalizedModule S f] : IsLocalizedModule S (X.mapH i f) := by
  obtain ⟨inj, surj⟩ := mapH_local S (f := f) (fun m e => let ⟨a, h⟩ := (IsLocalizedModule.eq_zero_iff S f).1 e; ⟨a, a.2, h⟩)
    (fun n => let ⟨⟨m, a⟩, h⟩ := IsLocalizedModule.surj S f n; ⟨a, a.2, m, h.symm⟩) i
  refine ⟨fun a => (Module.End.isUnit_iff _).2 (smul_bijective_H ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f a)) i),
    fun c => let ⟨a, ha, b, e⟩ := surj c; ⟨(b, ⟨a, ha⟩), e.symm⟩, fun {x y} e => ?_⟩
  obtain ⟨a, ha, z⟩ := inj (x - y) (by simp [e])
  exact ⟨⟨a, ha⟩, by rwa [smul_sub, sub_eq_zero] at z⟩

theorem H_pi_eq_zero {ι : Type} [Finite ι] {L : ι → Type} [∀ j, AddCommGroup (L j)] [∀ j, Module X.A (L j)] {c : X.H i (∀ j, L j)}
    (h : ∀ j, X.mapH i (.proj j) c = 0) : c = 0 := by
  classical
  have := Fintype.ofFinite ι
  have e : ∑ j, LinearMap.single X.A L j ∘ₗ .proj j = .id := LinearMap.ext fun x => by simpa using Finset.univ_sum_single x
  simpa [mapH_comp, h] using congr(X.mapH i $e c).symm

theorem toH_eq_zero {m : M} : X.toH M m = 0 ↔ m ∈ X.torsion M := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · let f := LocalizedModule.mkLinearMap (.powers a) M
    obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers a) f (m := m)).1 <|
      (toH_bijective_of_chart (Ideal.le_radical ha) (smul_bijective_away M a)).1 (by rw [← mapH_toH, h, map_zero, map_zero])
    exact ⟨n, e⟩
  · exact (mapH_toH (X.torsion M).subtype ⟨m, h⟩).symm.trans (by rw [mapH_eq_zero (·.2), LinearMap.zero_apply])

theorem ker_toH : (X.toH M).ker = X.torsion M := Submodule.ext fun _ => toH_eq_zero

theorem exists_toH_eq_pow_smul (ha : a ∈ X.irr.radical) (c : X.H 0 M) : ∃ (n : ℕ) (m : M), X.toH M m = a ^ n • c := by
  let f := LocalizedModule.mkLinearMap (.powers a) M
  obtain ⟨x, hx⟩ := (toH_bijective_of_chart ha (smul_bijective_away M a)).2 (X.mapH 0 f c)
  obtain ⟨⟨m, _, n, rfl⟩, e : a ^ n • x = f m⟩ := IsLocalizedModule.surj (.powers a) f x
  obtain ⟨⟨_, r, rfl⟩, e⟩ := IsLocalizedModule.exists_of_eq (S := .powers a) (f := X.mapH 0 f) (x₁ := X.toH M m) (x₂ := a ^ n • c)
    (by rw [mapH_toH, ← e, map_smul, map_smul, hx])
  exact ⟨r + n, a ^ r • m, by rwa [pow_add, mul_smul, map_smul]⟩

variable (X M) in
theorem null_ker_toH : X.Null (X.toH M).ker := null_submodule.2 ker_toH.le
variable (X M) in
theorem null_coker_toH : X.Null (X.H 0 M ⧸ (X.toH M).range) := null_quotient.2 fun c _ ha => exists_toH_eq_pow_smul (Ideal.le_radical ha) c
variable (X M) in
theorem null_H (i : ℕ) : X.Null (X.H (i + 1) M) := fun c a ha => by
  obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers a) (X.mapH _ (LocalizedModule.mkLinearMap (.powers a) M)) (m := c)).1
    (H_eq_zero_of_chart (Ideal.le_radical ha) (smul_bijective_away M a) _)
  exact ⟨n, e⟩

variable (X M) in
theorem torsion_H : X.torsion (X.H 0 M) = ⊥ := by
  obtain ⟨t, ht⟩ := X.irr_fg
  let f := LinearMap.pi fun a : t => LocalizedModule.mkLinearMap (.powers a.1) M
  refine eq_bot_iff.2 fun c hc => (map_eq_zero_iff _ (mapH_injective (f := f) (null_submodule.2 fun m hm => ?_))).1 (H_pi_eq_zero fun a => ?_)
  · rw [mem_torsion_iff_radical, ← ht, Ideal.span_le]
    intro a ha
    obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers a) (LocalizedModule.mkLinearMap (.powers a) M)).1 (congrFun hm ⟨a, ha⟩)
    exact ⟨n, e⟩
  · exact eq_zero_of_chart (Ideal.le_radical (ht.le (Ideal.subset_span a.2))) (smul_bijective_H (smul_bijective_away M a.1) 0)
      (map_mem_torsion _ (map_mem_torsion _ hc))

variable (X M) in
theorem mapH_toH_bijective (i : ℕ) : Bijective (X.mapH i (X.toH M)) := mapH_bijective (X.null_ker_toH M) (X.null_coker_toH M) i

theorem H_ext {f g : X.H 0 M →ₗ[X.A] X.H 0 N} (h : ∀ m, f (X.toH M m) = g (X.toH M m)) : f = g :=
  LinearMap.ext fun c => sub_eq_zero.1 <| (X.torsion_H N).le fun a ha => (exists_toH_eq_pow_smul (Ideal.le_radical ha) c).imp fun n ⟨m, e⟩ => by
    rw [smul_sub, ← map_smul, ← map_smul, ← e, h, sub_self]

variable (X M) in
theorem toH_H_bijective : Bijective (X.toH (X.H 0 M)) :=
  H_ext (f := X.mapH 0 (X.toH M)) (g := X.toH _) (mapH_toH _) ▸ X.mapH_toH_bijective M 0

def liftH (f : M →ₗ[X.A] X.H 0 N) : X.H 0 M →ₗ[X.A] X.H 0 N :=
  (LinearEquiv.ofBijective _ (X.toH_H_bijective N)).symm.toLinearMap ∘ₗ X.mapH 0 f

@[simp] theorem liftH_toH (f : M →ₗ[X.A] X.H 0 N) (m : M) : liftH f (X.toH M m) = f m := by simp [liftH]

theorem exists_glue {ι : Type*} (s : ι → X.A) (hs : X.irr ≤ (Ideal.span (.range s)).radical) (c : ι → X.H 0 M)
    (h : ∀ i j, s i • c j = s j • c i) : ∃ b : X.H 0 M, ∀ j, s j • b = c j := by
  let T : Submodule X.A (X.A × X.H 0 M) := ⨅ j, LinearMap.eqLocus (s j • LinearMap.snd X.A X.A _) ((LinearMap.fst X.A X.A (X.H 0 M)).smulRight (c j))
  have mem {x} : x ∈ T ↔ ∀ j, s j • x.2 = x.1 • c j := Submodule.mem_iInf _
  let p : T →ₗ[X.A] X.A := .fst _ _ _ ∘ₗ T.subtype
  let v (j) : T := ⟨(s j, c j), mem.2 (h · j)⟩
  have inj : Injective p := (injective_iff_map_eq_zero _).2 fun x (e : x.1.1 = 0) => Subtype.ext <| Prod.ext e <| (X.torsion_H M).le <|
    mem_torsion_iff_radical.2 <| hs.trans <| Ideal.radical_mono <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => by simpa [e] using mem.1 x.2 j
  have bij := mapH_bijective (f := p) (null_submodule.2 (by simp [LinearMap.ker_eq_bot.2 inj])) (null_quotient.2 fun x a ha =>
    (hs ha).imp fun n e => Ideal.mul_mem_right x _ ((Ideal.span_le (I := p.range)).2 (Set.range_subset_iff.2 fun j => ⟨v j, rfl⟩) e)) 0
  obtain ⟨b, hb⟩ := bij.2 (X.toH X.A 1)
  refine ⟨liftH (.snd _ _ _ ∘ₗ T.subtype) b, fun j => ?_⟩
  rw [← map_smul, show s j • b = X.toH T (v j) from bij.1 (by rw [map_smul, hb, ← map_smul]; simp [p, v]), liftH_toH]
  rfl

namespace Mod
variable {M N : X.Mod} {g : X.G}

@[simps] def liftH (f : M ⟶ N.H 0) : M.H 0 ⟶ N.H 0 := ⟨X.liftH f.hom, fun {g c} h => mem_of_injective (u := (N.H 0).toH) (X.toH_H_bijective N).1 <| by
  convert (mapH f 0).map_mem h
  exact (LinearEquiv.ofBijective _ (X.toH_H_bijective N)).apply_symm_apply _⟩

theorem exists_mem_deg_toH_eq_pow_smul {s : X.Form} (hs : s.val ∈ X.irr.radical) {c : X.H 0 M} (hc : c ∈ (M.H 0).deg g) :
    ∃ n : ℕ, ∃ m ∈ M.deg (g + n • s.deg), X.toH M m = s.val ^ n • c :=
  (Variety.exists_toH_eq_pow_smul hs c).imp fun n => exists_preimage M.toH ((M.H 0).smul_mem' (X.pow_mem s.mem n) hc (add_comm ..))

end Mod
end RamanujanBound.Variety
