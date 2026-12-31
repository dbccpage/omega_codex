import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent
import Gln.GaussianModel.Ramanujan.Variety.LocalProperties

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P ι : Type*} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module X.A (F i)] {x y : X.Point} {I : Ideal X.A}

theorem notMem_supp : x ∉ X.supp M ↔ ∀ m : M, ∃ a ∉ x.ideal, a • m = 0 := Module.notMem_support_iff'
theorem mem_supp : x ∈ X.supp M ↔ ∃ m : M, ∀ a ∉ x.ideal, a • m ≠ 0 := Module.mem_support_iff'
theorem notMem_supp_iff_stalk {M : Type} [AddCommGroup M] [Module X.A M] : x ∉ X.supp M ↔ Subsingleton (x.Stalk M) := Module.notMem_support_iff
theorem mem_supp_of_le (h : x ∈ X.supp M) (l : x ≤ y) : y ∈ X.supp M := Module.mem_support_mono (p := x.toSpec) l h

theorem supp_subset_of_injective (f : M →ₗ[X.A] N) (hf : Injective f) : X.supp M ⊆ X.supp N :=
  Set.preimage_mono (Module.support_subset_of_injective f hf)

theorem supp_subset_of_surjective (f : M →ₗ[X.A] N) (hf : Surjective f) : X.supp N ⊆ X.supp M :=
  Set.preimage_mono (Module.support_subset_of_surjective f hf)

theorem supp_congr (e : M ≃ₗ[X.A] N) : X.supp M = X.supp N := by rw [supp, supp, e.support_eq]
theorem supp_sub (S : Submodule X.A M) : X.supp S ⊆ X.supp M := supp_subset_of_injective _ S.injective_subtype
theorem supp_quot (S : Submodule X.A M) : X.supp (M ⧸ S) ⊆ X.supp M := supp_subset_of_surjective _ S.mkQ_surjective

theorem supp_subset_of_exact {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} (e : Exact f g) : X.supp N ⊆ X.supp M ∪ X.supp P := fun x => by
  contrapose
  simp only [Set.mem_union, not_or, notMem_supp]
  intro ⟨hM, hP⟩ n
  obtain ⟨a, ha, z⟩ := hP (g n)
  obtain ⟨m, hm⟩ := (e (a • n)).1 (by rwa [map_smul])
  obtain ⟨b, hb, z⟩ := hM m
  exact ⟨b * a, x.isPrime.mul_notMem hb ha, by rw [mul_smul, ← hm, ← map_smul, z, map_zero]⟩

theorem supp_of_exact {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} (e : Exact f g) (hf : Injective f) (hg : Surjective g) :
    X.supp N = X.supp M ∪ X.supp P :=
  congrArg (Point.toSpec ⁻¹' ·) (Module.support_of_exact e hf hg)

def Point.killed (x : X.Point) (M : Type*) [AddCommGroup M] [Module X.A M] : Submodule X.A M :=
  (Submodule.torsion' X.A M x.ideal.primeCompl).copy {m | ∃ a ∉ x.ideal, a • m = 0} (by ext; simp [Submonoid.smul_def])

theorem Point.mem_killed {m : M} : m ∈ x.killed M ↔ ∃ a ∉ x.ideal, a • m = 0 := .rfl
theorem Point.map_killed {m : M} (f : M →ₗ[X.A] N) (h : m ∈ x.killed M) : f m ∈ x.killed N := h.imp fun _ e => ⟨e.1, by rw [← map_smul, e.2, map_zero]⟩

theorem Point.killed_of_smul {m : M} {a : X.A} (ha : a ∉ x.ideal) (h : a • m ∈ x.killed M) : m ∈ x.killed M :=
  h.elim fun b e => ⟨b * a, x.isPrime.mul_notMem e.1 ha, by rw [mul_smul, e.2]⟩

theorem Point.torsion_le_killed (x : X.Point) : X.torsion M ≤ x.killed M := fun _ h => (mem_torsion_iff_forms.1 h x).elim fun _ e => ⟨_, e⟩
theorem notMem_supp_iff_killed : x ∉ X.supp M ↔ ∀ m, m ∈ x.killed M := notMem_supp

theorem supp_prod : X.supp (M × N) = X.supp M ∪ X.supp N := supp_of_exact .inl_snd LinearMap.inl_injective LinearMap.snd_surjective

theorem supp_sum : X.supp (DirectSum ι F) = ⋃ i, X.supp (F i) := by
  classical
  refine Set.Subset.antisymm (fun x => ?_) (Set.iUnion_subset fun i => supp_subset_of_injective (DirectSum.lof X.A ι F i) (DirectSum.of_injective i))
  contrapose
  simp only [Set.mem_iUnion, not_exists, notMem_supp_iff_killed]
  exact fun h m => DirectSum.induction_on m (zero_mem _) (fun i m => x.map_killed (DirectSum.lof X.A ι F i) (h i m)) fun _ _ => add_mem

theorem supp_pi [Finite ι] : X.supp (∀ i, F i) = ⋃ i, X.supp (F i) :=
  have := Fintype.ofFinite ι
  (supp_congr (DirectSum.linearEquivFunOnFintype X.A ι F)).symm.trans supp_sum

theorem supp_tensor_subset : X.supp (M ⊗[X.A] N) ⊆ X.supp M ∩ X.supp N := fun x => by
  contrapose
  simp only [Set.mem_inter_iff, not_and_or, notMem_supp_iff_killed]
  exact fun h t => t.inductionOn (fun m n => h.elim (fun h => x.map_killed ((TensorProduct.mk X.A M N).flip n) (h m))
    fun h => x.map_killed (TensorProduct.mk X.A M N m) (h n)) fun _ _ => add_mem

theorem supp_tensor [Module.Finite X.A M] [Module.Finite X.A N] : X.supp (M ⊗[X.A] N) = X.supp M ∩ X.supp N := by
  refine supp_tensor_subset.antisymm fun x => ?_
  simp only [supp, Set.mem_inter_iff, Set.mem_preimage, Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  exact fun ⟨_, _⟩ => (AlgebraTensorModule.distribBaseChange X.A x.toSpec.asIdeal.ResidueField M N).nontrivial

theorem supp_linearMap_subset [Module.Finite X.A M] : X.supp (M →ₗ[X.A] N) ⊆ X.supp M ∩ X.supp N := fun x => by
  contrapose
  simp only [Set.mem_inter_iff, not_and_or]
  refine fun h => notMem_supp.2 fun f => ?_
  have : x ∉ X.supp f.range := h.elim (mt (supp_subset_of_surjective _ f.surjective_rangeRestrict ·)) (mt (supp_sub _ ·))
  obtain ⟨a, h, n⟩ := SetLike.not_le_iff_exists.1 (Module.mem_support_iff_of_finite.not.1 this)
  exact ⟨a, n, LinearMap.ext fun m => congrArg Subtype.val (Module.mem_annihilator.1 h (f.rangeRestrict m))⟩

theorem supp_subset_zeros (h : I ≤ Module.annihilator X.A M) : X.supp M ⊆ X.zeros I :=
  fun _ m => h.trans (Module.annihilator_le_of_mem_support m)

theorem supp_eq_zeros [Module.Finite X.A M] : X.supp M = X.zeros (Module.annihilator X.A M) := Set.ext fun _ => Module.mem_support_iff_of_finite
@[simp] theorem supp_ring : X.supp X.A = .univ := Set.eq_univ_of_forall fun x => mem_supp.2 ⟨1, fun a h e => h (by simp_all)⟩
@[simp] theorem supp_quot_ring : X.supp (X.A ⧸ I) = X.zeros I := by rw [supp_eq_zeros, Ideal.annihilator_quotient]

theorem supp_modIdeal_subset : X.supp (M ⧸ (I • ⊤ : Submodule X.A M)) ⊆ X.supp M ∩ X.zeros I :=
  Set.subset_inter (supp_quot _) <| supp_subset_zeros <|
    (Module.isTorsionBySet_iff_subset_annihilator ..).1 (Module.isTorsionBySet_quotient_ideal_smul M I)

theorem supp_modIdeal [Module.Finite X.A M] : X.supp (M ⧸ (I • ⊤ : Submodule X.A M)) = X.supp M ∩ X.zeros I :=
  congrArg (Point.toSpec ⁻¹' ·) (Module.support_quotient I)

theorem Null.supp_eq (h : X.Null M) : X.supp M = ∅ := Set.eq_empty_of_forall_notMem fun x => notMem_supp.2 fun m => x.torsion_le_killed (h m)

theorem Null.supp_sub_eq {S : Submodule X.A M} (h : X.Null (M ⧸ S)) : X.supp S = X.supp M := by
  rw [supp_of_exact (LinearMap.exact_subtype_mkQ S) S.injective_subtype S.mkQ_surjective, h.supp_eq, Set.union_empty]

theorem Coherent.isClosed_supp (h : X.Coherent M) : IsClosed (X.supp M) := by
  obtain ⟨S, fg, h⟩ := h
  have := Module.Finite.iff_fg.2 fg
  rw [← h.supp_sub_eq, supp_eq_zeros]
  exact isClosed_zeros _

variable (M) in
theorem isClosed_supp [Module.Finite X.A M] : IsClosed (X.supp M) := Coherent.of_finite.isClosed_supp

namespace Mod
variable (M : X.Mod)

theorem exists_form_smul_mem {S : Submodule X.A M} [M.Homog S] {m : M} {g : X.G} (hm : m ∈ M.deg g) {a : X.A} (ha : a ∉ x.ideal) (h : a • m ∈ S) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ S := by
  obtain ⟨l, hl⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := x.ideal)) ha)
  exact ⟨⟨l, _, X.O.proj_mem l a⟩, hl, by simpa [M.proj_smul_right hm] using M.proj_mem_of_mem h (l + g)⟩

theorem exists_form_of_deg {S T : Submodule X.A M} [M.Homog S] [M.Homog T] (h : ∀ g, ∀ m ∈ M.deg g, m ∈ T → ∃ a ∉ x.ideal, a • m ∈ S)
    {m : M} (hm : m ∈ T) : ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ S := by
  rw [← M.sum_proj m]
  refine Finset.sum_induction _ (fun m => ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ S) ?_ ⟨1, x.ideal.one_notMem, by simp⟩ fun g _ => ?_
  · rintro m n ⟨s, hs, a⟩ ⟨t, ht, b⟩
    refine ⟨s * t, x.isPrime.mul_notMem hs ht, ?_⟩
    convert add_mem (S.smul_mem t.val a) (S.smul_mem s.val b) using 1
    rw [Form.val_mul]; module
  · obtain ⟨a, ha, h⟩ := h g _ (M.proj_mem g m) (M.proj_mem_of_mem hm g)
    exact M.exists_form_smul_mem (M.proj_mem g m) ha h

theorem notMem_supp : x ∉ X.supp M ↔ ∀ m : M, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = 0 :=
  Variety.notMem_supp.trans ⟨fun h _ => M.exists_form_of_deg (S := ⊥) (T := ⊤) (fun _ m _ _ => h m) trivial, fun h m => (h m).elim fun _ e => ⟨_, e⟩⟩

theorem notMem_supp_of_deg (h : ∀ g, ∀ m ∈ M.deg g, ∃ a ∉ x.ideal, a • m = 0) : x ∉ X.supp M :=
  notMem_supp_iff_killed.2 (M.induction h fun _ _ => add_mem)

theorem notMem_supp_of_finite [Module.Finite X.A M] : x ∉ X.supp M ↔ ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ m : M, s.val • m = 0 := by
  refine ⟨fun h => ?_, fun ⟨s, n, h⟩ => M.notMem_supp.2 fun m => ⟨s, n, h m⟩⟩
  rw [supp_eq_zeros] at h
  exact (exists_form h).imp fun _ e => ⟨e.2, Module.mem_annihilator.1 e.1⟩

theorem null_iff : X.Null M ↔ X.supp M = ∅ := ⟨Null.supp_eq, fun h m => mem_torsion_iff_forms.2 fun x => M.notMem_supp.1 (by simp [h]) m⟩

theorem supp_subset_zeros_iff : X.supp M ⊆ X.zeros I ↔ ∀ m : M, ∀ a ∈ I * X.irr, ∃ n : ℕ, a ^ n • m = 0 := by
  refine ⟨fun h m => ?_, fun h x hx => ?_⟩
  · refine ((zeros_subset_iff (I := X.core (.torsionOf X.A M m))).1 fun x hx => h (by_contra fun n => ?_)).trans (Ideal.radical_mono core_le)
    obtain ⟨s, n, e⟩ := M.notMem_supp.1 n m
    exact n (hx ((mem_core s.mem).2 e))
  · obtain ⟨m, hm⟩ := mem_supp.1 hx
    refine (x.isPrime.mul_le.1 fun a ha => ?_).resolve_right x.relevant
    obtain ⟨n, e⟩ := h m a ha
    exact x.isPrime.mem_of_pow_mem n (by_contra fun c => hm _ c e)

theorem disjoint_chart_supp {s : X.Form} (hs : s.val ∈ X.irr.radical) : Disjoint s.chart (X.supp M) ↔ ∀ m : M, ∃ n : ℕ, s.val ^ n • m = 0 := by
  rw [s.chart_eq, Set.disjoint_compl_left_iff_subset, supp_subset_zeros_iff]
  refine forall_congr' fun m => ?_
  change _ ≤ (Ideal.torsionOf X.A M m).radical ↔ s.val ∈ (Ideal.torsionOf X.A M m).radical
  refine ⟨fun h => Ideal.radical_le_radical_iff.2 h ?_, fun h => Ideal.mul_le_inf.trans (inf_le_left.trans (by simpa))⟩
  rw [Ideal.radical_mul]
  exact ⟨Ideal.le_radical (Ideal.mem_span_singleton_self _), hs⟩

theorem exists_pow_le_annihilator [Module.Finite X.A M] (fg : I.FG) (h : X.supp M ⊆ X.zeros I) :
    ∃ n : ℕ, (I * X.irr) ^ n ≤ Module.annihilator X.A M :=
  Ideal.exists_pow_le_of_le_radical_of_fg (zeros_subset_iff.1 (supp_eq_zeros.ge.trans h)) (fg.mul X.irr_fg)

theorem exists_pow_smul_le_torsion (hM : X.Coherent M) (fg : I.FG) (h : X.supp M ⊆ X.zeros I) : ∃ n : ℕ, I ^ n • ⊤ ≤ X.torsion M := by
  obtain ⟨S, _, fS, hS⟩ := hM.exists_homog
  have := Module.Finite.iff_fg.2 fS
  have : X.Homog S.annihilator := by rw [← Submodule.bot_colon]; infer_instance
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    ((zeros_subset_iff (I := S.annihilator)).1 (supp_eq_zeros.ge.trans ((supp_sub S).trans h))) (fg.mul X.irr_fg)
  refine ⟨n, Submodule.smul_le.2 fun b hb m _ a ha => ?_⟩
  obtain ⟨i, hi⟩ := null_quotient.1 hS m a ha
  rw [mul_pow] at hn
  exact ⟨n + i, by rw [← Submodule.mem_annihilator.1 (hn (Ideal.mul_mem_mul hb (Ideal.pow_mem_pow ha n))) _ hi]; module⟩

end Mod
end RamanujanBound.Variety
