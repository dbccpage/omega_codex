import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms
import Gln.GaussianModel.Ramanujan.Variety.Points.TensorExactness

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} (f : Map Y X) {S : Set X.Point}

section
variable {M : Type} [AddCommGroup M] [Module X.A M]

private theorem mem_of_toPull {K : Submodule Y.A (f.Pull M)} (h : ∀ m, f.toPull M m ∈ K) (t : f.Pull M) : t ∈ K := by
  let := f.ring.toAlgebra
  refine TensorProduct.inductionOn (motive := fun t : Y.A ⊗[X.A] M => K.carrier t) t (fun b m => ?_) fun _ _ => K.add_mem
  rw [tmul_eq_smul_one_tmul]
  exact K.smul_mem b (h m)

theorem Map.mem_torsion {N : Type} [AddCommGroup N] [Module Y.A N] (u : M →ₛₗ[f.ring] N) {m : M} (h : m ∈ X.torsion M) : u m ∈ Y.torsion N :=
  f.irr_le.trans <| (Ideal.radical_le_radical_iff (J := .torsionOf Y.A N (u m))).2 <| Ideal.map_le_iff_le_comap.2 fun a ha =>
    (h a ha).imp fun n e => by simpa using congrArg u e

theorem Null.pull (h : X.Null M) : Y.Null (f.Pull M) := mem_of_toPull f fun m => f.mem_torsion _ (h m)

theorem Coherent.pull (h : X.Coherent M) : Y.Coherent (f.Pull M) := by
  obtain ⟨S, fg, h⟩ := h
  let := f.ring.toAlgebra
  have := Module.Finite.iff_fg.2 fg
  have : Module.Finite Y.A (f.Pull S) := Module.Finite.base_change X.A Y.A S
  refine Coherent.of_finite.of_null_coker (f.pullLin S.subtype) ((Submodule.mkQ_surjective _).forall.2 fun t => ?_)
  refine mem_of_toPull f (K := (Y.torsion _).comap (Submodule.mkQ _)) (fun m => ?_) t
  exact f.mem_torsion (S.liftQ ((f.pullLin S.subtype).range.mkQ.comp (f.toPull M))
    fun m hm => (Submodule.Quotient.mk_eq_zero _).2 ⟨f.toPull S ⟨m, hm⟩, rfl⟩) (h (S.mkQ m))

end

theorem Map.supp_pull_subset (M : X.Mod) : Y.supp (f.Pull M) ⊆ f.pt ⁻¹' X.supp M := fun y => by
  contrapose
  exact fun h => notMem_supp_iff_killed.2 <| mem_of_toPull f fun m => (M.notMem_supp.1 h m).elim fun s e =>
    ⟨f.ring s.val, (f.mem_pt s.mem).not.1 e.1, by simpa using congrArg (f.toPull M) e.2⟩

theorem Map.supp_pull (M : X.Mod) [Module.Finite X.A M] : Y.supp (f.Pull M) = f.pt ⁻¹' X.supp M := by
  refine (f.supp_pull_subset M).antisymm fun y h => ?_
  let := f.ring.toAlgebra
  let q := y.ideal.under X.A
  have : Nontrivial (q.ResidueField ⊗[X.A] M) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct ⟨q, inferInstance⟩).1 (Module.mem_support_mono (p := (f.pt y).toSpec) core_le h)
  let := (Ideal.ResidueField.mapₐ q y.ideal (Algebra.ofId X.A Y.A) rfl).toAlgebra
  exact (Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := Y.A ⊗[X.A] M) y.toSpec).2
    ((AlgebraTensorModule.cancelBaseChange X.A Y.A y.ideal.ResidueField y.ideal.ResidueField M).trans
      (AlgebraTensorModule.cancelBaseChange X.A q.ResidueField y.ideal.ResidueField y.ideal.ResidueField M).symm).nontrivial

@[instance_reducible] private def plain (A : Type) [CommRing A] : Variety A where
  G := Unit
  A := A
  deg _ := ⊤
  graded := { (isInternal_of_proj (k := A) (M := A) (deg := fun _ : Unit => ⊤) (by simp) fun _ => ⟨.id _, by simp⟩).chooseDecomposition with
    one_mem := trivial, mul_mem _ _ _ _ _ _ := trivial }
  irr := ⊤
  irr_fg := Module.Finite.fg_top
  irr_homog _ _ _ := trivial

private theorem homog_of_subsingleton (h : Subsingleton X.G) (I : Ideal X.A) : X.Homog I := .of_mod <| X.O.homog_of_proj fun g a ha => by
  rwa [X.O.proj_of_mem (X.O.induction (P := (· ∈ X.O.deg g)) (fun l _ m => h.elim l g ▸ m) (fun _ _ => add_mem) a)]

variable {M N P : X.Mod} {u : M ⟶ N} {v : N ⟶ P}

theorem ExactOn.pull (h : X.ExactOn S u.hom v.hom) (hv : X.SurjOn S v.hom) :
    Y.ExactOn (f.pt ⁻¹' S) (f.pullLin u.hom) (f.pullLin v.hom) := fun y hy => by
  let := f.ring.toAlgebra
  let q : (plain X.A).Point :=
    { ideal := y.ideal.comap f.ring, isPrime := y.isPrime.comap f.ring, homog := homog_of_subsingleton (inferInstanceAs (Subsingleton Unit)) _,
      relevant := fun h => (y.ideal.comap f.ring).one_notMem (h trivial) }
  have out {p : X.A → Prop} : (∃ s : X.Form, s.val ∉ (f.pt y).ideal ∧ p s.val) → ∃ a ∉ q.ideal, p a :=
    fun ⟨s, n, h⟩ => ⟨_, (f.mem_pt s.mem).not.1 n, h⟩
  obtain ⟨z, e⟩ := Point.exact_iff.1 (h _ hy)
  let (K : X.Mod) : Module (plain X.A).A K := K.module
  let : Module (plain X.A).A Y.A := inferInstanceAs (Module X.A Y.A)
  have e : (plain X.A).ExactOn {q} (M := M) (N := N) (P := P) u.hom v.hom := fun _ eq => eq ▸ q.exact_iff.2
    ⟨fun m => out (by simpa using M.exists_form_of_deg (S := (CategoryTheory.CategoryStruct.comp u v).hom.ker) (T := ⊤) (x := f.pt y) (m := m) (fun _ m _ _ => by simpa using z m) trivial),
      fun n z => out (N.exists_form_of_deg (S := u.hom.range) (T := v.hom.ker) (fun _ m _ => e m) z)⟩
  have s : (plain X.A).SurjOn {q} (M := N) (N := P) v.hom := fun _ eq => eq ▸ q.surjective_iff.2 fun n => out ((Mod.surjOn_iff v).1 hv _ hy n)
  obtain ⟨z, e⟩ := q.exact_iff.1 (ExactOn.lTensor (X := plain X.A) Y.A e s q rfl)
  refine y.exact_iff.2 ⟨fun m => ?_, fun n h => ?_⟩
  · obtain ⟨a, ha, e⟩ := z m
    exact ⟨f.ring a, ha, (algebraMap_smul (R := X.A) (M := Y.A ⊗[X.A] P) Y.A a _).trans e⟩
  · obtain ⟨a, ha, m, e⟩ := e n h
    exact ⟨f.ring a, ha, m, e.trans (algebraMap_smul (R := X.A) (M := Y.A ⊗[X.A] N) Y.A a _).symm⟩

theorem SurjOn.pull (h : X.SurjOn S u.hom) : Y.SurjOn (f.pt ⁻¹' S) (f.pullLin u.hom) :=
  let := f.ring.toAlgebra
  (ExactOn.of_exact (f := f.pullLin u.hom) (g := f.pullLin u.hom.range.mkQ) (lTensor_exact Y.A u.hom.exact_map_mkQ_range (Submodule.mkQ_surjective _))).surj <|
    ((surjOn_iff_disjoint.1 h).preimage f.pt).mono_right (f.supp_pull_subset (.coker u))

theorem IsoOn.pull (h : X.IsoOn S u.hom) : Y.IsoOn (f.pt ⁻¹' S) (f.pullLin u.hom) :=
  .mk ((ExactOn.pull f (u := M.incl u.hom.ker) (.of_exact u.hom.exact_subtype_ker_map) h.surj).inj <|
    ((injOn_iff_disjoint.1 h.inj).preimage f.pt).mono_right (f.supp_pull_subset (.ker u))) (h.surj.pull f)

end RamanujanBound.Variety
