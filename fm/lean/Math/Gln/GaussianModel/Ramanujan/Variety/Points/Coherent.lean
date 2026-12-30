import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P ι : Type*} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module X.A (F i)] {m : M}

theorem mem_torsion : m ∈ X.torsion M ↔ ∀ a ∈ X.irr, ∃ n : ℕ, a ^ n • m = 0 := .rfl
theorem mem_torsion_iff_radical : m ∈ X.torsion M ↔ X.irr ≤ (Ideal.torsionOf X.A M m).radical := .rfl

theorem mem_torsion_iff_pow : m ∈ X.torsion M ↔ ∃ n : ℕ, ∀ a ∈ X.irr ^ n, a • m = 0 :=
  ⟨fun h => Ideal.exists_pow_le_of_le_radical_of_fg (mem_torsion_iff_radical.1 h) X.irr_fg, fun ⟨n, h⟩ _ ha => ⟨n, h _ (Ideal.pow_mem_pow ha n)⟩⟩

theorem map_mem_torsion (f : M →ₗ[X.A] N) (h : m ∈ X.torsion M) : f m ∈ X.torsion N :=
  fun a ha => (h a ha).imp fun _ e => by rw [← map_smul, e, map_zero]

theorem map_mem_torsion_iff {f : M →ₗ[X.A] N} (hf : Injective f) : f m ∈ X.torsion N ↔ m ∈ X.torsion M := by
  simp only [mem_torsion, ← map_smul, map_eq_zero_iff f hf]

theorem mem_torsion_of_smul (h : ∀ a ∈ X.irr, ∃ n : ℕ, a ^ n • m ∈ X.torsion M) : m ∈ X.torsion M := fun a ha => by
  obtain ⟨i, h⟩ := h a ha
  obtain ⟨j, h⟩ := h a ha
  exact ⟨j + i, by rwa [pow_add, mul_smul]⟩

@[simp] theorem torsion_quot_torsion : X.torsion (M ⧸ X.torsion M) = ⊥ := by
  refine eq_bot_iff.2 ((Submodule.mkQ_surjective _).forall.2 fun m h => (Submodule.Quotient.mk_eq_zero _).2 (mem_torsion_of_smul ?_))
  exact fun a ha => (h a ha).imp fun _ => (Submodule.Quotient.mk_eq_zero _).1

theorem mem_torsion_iff_forms : m ∈ X.torsion M ↔ ∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = 0 := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · obtain ⟨s, hs, n⟩ := x.exists_form
    obtain ⟨i, hi⟩ := h _ hs
    exact ⟨s ^ i, mt (x.isPrime.mem_of_pow_mem i) n, hi⟩
  · choose s n e using h
    exact ((irr_le_radical_span s).2 fun x => ⟨x, n x⟩).trans
      (Ideal.radical_mono (J := Ideal.torsionOf X.A M m) (Ideal.span_le.2 (Set.range_subset_iff.2 e)))

instance Mod.homog_torsion (M : X.Mod) : M.Homog (X.torsion M) :=
  M.homog_of_proj fun g _ h => mem_torsion_iff_forms.2 fun x => (mem_torsion_iff_forms.1 h x).imp fun s e =>
    ⟨e.1, by rw [← M.proj_add_smul s.mem, e.2, map_zero]⟩

instance homog_torsion : X.Homog (X.torsion X.A) := .of_mod X.O.homog_torsion

theorem exists_pow_smul_eq_bot {S : Submodule X.A M} (fg : S.FG) (h : S ≤ X.torsion M) : ∃ n : ℕ, X.irr ^ n • S = ⊥ := by
  simp only [← Submodule.le_annihilator_iff]
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ X.irr_fg
  induction S, fg using Submodule.fg_induction with
  | singleton m => exact fun a ha => (h (Submodule.mem_span_singleton_self m) a ha).imp fun _ => (Submodule.mem_annihilator_span_singleton _ _).2
  | sup S T _ _ a b => rw [Submodule.annihilator_sup, Ideal.radical_inf]; exact le_inf (a (le_sup_left.trans h)) (b (le_sup_right.trans h))

theorem null_submodule {S : Submodule X.A M} : X.Null S ↔ S ≤ X.torsion M := by
  simp only [Null, ← map_mem_torsion_iff S.injective_subtype, Subtype.forall]; rfl

theorem null_quotient {S : Submodule X.A M} : X.Null (M ⧸ S) ↔ ∀ m : M, ∀ a ∈ X.irr, ∃ n : ℕ, a ^ n • m ∈ S := by
  simp only [Null, (Submodule.Quotient.mk_surjective S).forall, mem_torsion, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

namespace Null
theorem of_subsingleton [Subsingleton M] : X.Null M := fun _ _ _ => ⟨0, Subsingleton.elim ..⟩
theorem of_injective (h : X.Null N) (f : M →ₗ[X.A] N) (hf : Injective f) : X.Null M := fun _ => (map_mem_torsion_iff hf).1 (h _)
theorem of_surjective (h : X.Null M) (f : M →ₗ[X.A] N) (hf : Surjective f) : X.Null N := hf.forall.2 fun m => map_mem_torsion f (h m)
theorem of_equiv (h : X.Null M) (e : M ≃ₗ[X.A] N) : X.Null N := h.of_surjective e.1 e.surjective

theorem of_exact (hM : X.Null M) (hP : X.Null P) {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} (e : Exact f g) : X.Null N :=
  fun n => mem_torsion_of_smul fun a ha => (hP (g n) a ha).imp fun i hi => by
    obtain ⟨m, hm⟩ := (e (a ^ i • n)).1 (by rwa [map_smul])
    exact hm ▸ map_mem_torsion f (hM m)

theorem of_annihilator (h : X.irr ≤ (Module.annihilator X.A M).radical) : X.Null M :=
  fun m _ ha => Exists.imp (fun _ e => Module.mem_annihilator.1 e m) (h ha)

theorem sub (h : X.Null M) (S : Submodule X.A M) : X.Null S := h.of_injective S.subtype S.injective_subtype
theorem quot (h : X.Null M) (S : Submodule X.A M) : X.Null (M ⧸ S) := h.of_surjective S.mkQ S.mkQ_surjective
theorem prod (hM : X.Null M) (hN : X.Null N) : X.Null (M × N) := hM.of_exact hN .inl_snd

theorem sum (h : ∀ i, X.Null (F i)) : X.Null (DirectSum ι F) := fun m => by
  classical
  induction m using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of i m => exact map_mem_torsion (DirectSum.lof X.A ι F i) (h i m)
  | add _ _ a b => exact add_mem a b

theorem pi [Finite ι] (h : ∀ i, X.Null (F i)) : X.Null (∀ i, F i) :=
  have := Fintype.ofFinite ι
  (sum h).of_equiv (DirectSum.linearEquivFunOnFintype ..)

theorem tensor_left (h : X.Null M) : X.Null (M ⊗[X.A] N) := fun t =>
  t.inductionOn (fun m n => map_mem_torsion ((TensorProduct.mk X.A M N).flip n) (h m)) fun _ _ => add_mem

theorem tensor_right (h : X.Null N) : X.Null (M ⊗[X.A] N) := h.tensor_left.of_equiv (TensorProduct.comm ..)

theorem exists_pow [Module.Finite X.A M] (h : X.Null M) : ∃ n : ℕ, X.irr ^ n ≤ Module.annihilator X.A M := by
  simpa only [← Submodule.le_annihilator_iff, Submodule.annihilator_top] using exists_pow_smul_eq_bot Module.Finite.fg_top fun m _ => h m

end Null

theorem Null.coherent (h : X.Null M) : X.Coherent M := ⟨⊥, Submodule.fg_bot, h.quot _⟩

namespace Coherent
theorem of_finite [Module.Finite X.A M] : X.Coherent M := ⟨⊤, Module.Finite.fg_top, .of_subsingleton⟩

theorem of_null_coker (h : X.Coherent M) (f : M →ₗ[X.A] N) (hf : X.Null (N ⧸ f.range)) : X.Coherent N := by
  obtain ⟨S, fg, h⟩ := h
  refine ⟨S.map f, fg.map f, null_quotient.2 fun n a ha => ?_⟩
  obtain ⟨i, m, e⟩ := null_quotient.1 hf n a ha
  obtain ⟨j, hj⟩ := null_quotient.1 h m a ha
  exact ⟨j + i, _, hj, by rw [map_smul, e, pow_add, mul_smul]⟩

theorem of_surjective (h : X.Coherent M) (f : M →ₗ[X.A] N) (hf : Surjective f) : X.Coherent N :=
  h.of_null_coker f (null_quotient.2 fun _ _ _ => ⟨0, hf _⟩)

theorem of_equiv (h : X.Coherent M) (e : M ≃ₗ[X.A] N) : X.Coherent N := h.of_surjective e.1 e.surjective
theorem quot (h : X.Coherent M) (S : Submodule X.A M) : X.Coherent (M ⧸ S) := h.of_surjective S.mkQ S.mkQ_surjective

theorem of_exact [IsNoetherianRing X.A] (hM : X.Coherent M) (hP : X.Coherent P) {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} (e : Exact f g) :
    X.Coherent N := by
  obtain ⟨S, fS, hS⟩ := hM
  obtain ⟨T, fT, hT⟩ := hP
  obtain ⟨r, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (fT.of_le (inf_le_left (b := g.range)))
  choose w hw using fun i => (hv.le (Submodule.subset_span ⟨i, rfl⟩)).2
  have hU : (Submodule.span X.A (.range w)).map g = T ⊓ g.range := by
    rw [Submodule.map_span, ← Set.range_comp, ← hv]; congr 2; exact funext hw
  refine ⟨S.map f ⊔ .span X.A (.range w), (fS.map f).sup (Submodule.fg_span (Set.finite_range _)), null_quotient.2 fun n a ha => ?_⟩
  obtain ⟨i, hi⟩ := null_quotient.1 hT (g n) a ha
  obtain ⟨u, hu, eu⟩ := hU.ge ⟨hi, a ^ i • n, map_smul ..⟩
  obtain ⟨m, hm⟩ := (e (a ^ i • n - u)).1 (by simp [eu])
  obtain ⟨j, hj⟩ := null_quotient.1 hS m a ha
  exact ⟨j + i, Submodule.mem_sup.2 ⟨_, ⟨_, hj, rfl⟩, _, Submodule.smul_mem _ (a ^ j) hu, by rw [map_smul, hm]; module⟩⟩

theorem of_null_ker [IsNoetherianRing X.A] (h : X.Coherent N) (f : M →ₗ[X.A] N) (hf : f.ker ≤ X.torsion M) : X.Coherent M :=
  (null_submodule.2 hf).coherent.of_exact h f.exact_subtype_ker_map

theorem of_injective [IsNoetherianRing X.A] (h : X.Coherent N) (f : M →ₗ[X.A] N) (hf : Injective f) : X.Coherent M :=
  h.of_null_ker f (by simp [LinearMap.ker_eq_bot.2 hf])

theorem sub [IsNoetherianRing X.A] (h : X.Coherent M) (S : Submodule X.A M) : X.Coherent S := h.of_injective S.subtype S.injective_subtype

theorem prod (hM : X.Coherent M) (hN : X.Coherent N) : X.Coherent (M × N) := by
  obtain ⟨S, fS, hS⟩ := hM
  obtain ⟨T, fT, hT⟩ := hN
  refine ⟨S.prod T, fS.prod fT, null_quotient.2 fun m a ha => ?_⟩
  obtain ⟨i, hi⟩ := null_quotient.1 hS m.1 a ha
  obtain ⟨j, hj⟩ := null_quotient.1 hT (a ^ i • m.2) a ha
  exact ⟨j + i, by rw [pow_add, mul_smul]; exact ⟨S.smul_mem _ hi, hj⟩⟩

theorem pi [Finite ι] (h : ∀ i, X.Coherent (F i)) : X.Coherent (∀ i, F i) := by
  classical
  have := Fintype.ofFinite ι
  choose S fg h using h
  exact ⟨.pi .univ S, Submodule.fg_pi fg, (Null.pi h).of_equiv (Submodule.quotientPi S).symm⟩

theorem tensor (hM : X.Coherent M) (hN : X.Coherent N) : X.Coherent (M ⊗[X.A] N) := by
  obtain ⟨S, fS, hS⟩ := hM
  obtain ⟨T, fT, hT⟩ := hN
  refine ⟨.map₂ (TensorProduct.mk ..) S T, fS.map₂ _ fT, (Submodule.mkQ_surjective _).forall.2 fun t => ?_⟩
  rw [← Submodule.mem_comap]
  refine t.inductionOn (fun m n a ha => ?_) fun _ _ => add_mem
  obtain ⟨i, hi⟩ := null_quotient.1 hS m a ha
  obtain ⟨j, hj⟩ := null_quotient.1 hT n a ha
  refine ⟨i + j, (Submodule.Quotient.mk_eq_zero _ (x := a ^ (i + j) • m ⊗ₜ n)).2 ?_⟩
  rw [pow_add, ← smul_tmul_smul]
  exact Submodule.apply_mem_map₂ (TensorProduct.mk ..) hi hj

theorem exists_homog {M : X.Mod} (h : X.Coherent M) : ∃ S : Submodule X.A M, M.Homog S ∧ S.FG ∧ X.Null (M ⧸ S) := by
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := h
  refine ⟨.span X.A (⋃ m ∈ s, (M.proj · m) '' M.degrees m), M.homog_span ?_,
    Submodule.fg_span (s.finite_toSet.biUnion fun m _ => (M.degrees m).finite_toSet.image _),
    h.of_surjective _ (Submodule.factor_surjective (Submodule.span_le.2 fun m hm => ?_))⟩
  · simp only [Set.mem_iUnion]
    rintro _ ⟨m, _, g, _, rfl⟩
    exact ⟨g, M.proj_mem ..⟩
  · rw [SetLike.mem_coe, ← M.sum_proj m]
    exact sum_mem fun g hg => Submodule.subset_span (Set.mem_biUnion hm ⟨g, hg, rfl⟩)

end Coherent
end RamanujanBound.Variety
