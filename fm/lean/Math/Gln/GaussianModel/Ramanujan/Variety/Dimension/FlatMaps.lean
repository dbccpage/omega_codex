import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Points.TensorExactness
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory TensorProduct

section
variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

private theorem flat_left (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Module.Flat A C] :
    (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] C).Flat := (RingHom.flat_algebraMap_iff (R := B) (S := B ⊗[A] C)).2 inferInstance

private theorem flat_right (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Module.Flat A B] :
    (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom.Flat :=
  (flat_left A C B).comp (.of_bijective (f := (Algebra.TensorProduct.comm A C B).toRingHom) (AlgEquiv.bijective _))

private theorem baseChange_killed (p : Ideal B) [p.IsPrime] [Module.Flat A (Localization.AtPrime p)] (u : M →ₗ[A] N) (i : Injective u)
    (m : B ⊗[A] M) (h : u.baseChange B m = 0) : ∃ b ∉ p, b • m = 0 := by
  let l := Algebra.linearMap B (Localization.AtPrime p)
  have e : u.lTensor _ (AlgebraTensorModule.rTensor A M l m) = AlgebraTensorModule.rTensor A N l (u.baseChange B m) := by
    clear h
    induction m <;> simp_all
  rw [h, map_zero, map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap u i), IsLocalizedModule.eq_zero_iff p.primeCompl] at e
  exact let ⟨b, e⟩ := e; ⟨b, b.2, e⟩

private theorem baseChange_lsmul (a : A) (m : B ⊗[A] M) : (LinearMap.lsmul A M a).baseChange B m = algebraMap A B a • m := by
  induction m <;> simp_all

private theorem baseChange_mkQ (I : Ideal A) (m : B ⊗[A] M) :
    (I • ⊤ : Submodule A M).mkQ.baseChange B m = 0 ↔ m ∈ (I.map (algebraMap A B) • ⊤ : Submodule B (B ⊗[A] M)) := by
  rw [← Submodule.restrictScalars_mem A, Submodule.restrictScalars_map_smul_eq]
  refine ⟨fun h => ?_, fun h => Submodule.smul_induction_on h (fun a ha n hn => ?_) (by simp +contextual)⟩
  · obtain ⟨n, rfl⟩ := (lTensor_exact B (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) m).1 h
    clear h
    induction n with
    | tmul b n => exact Submodule.smul_top_le_comap_smul_top I (TensorProduct.mk A B M b) n.2
    | add _ _ a b => rw [map_add]; exact add_mem a b
  · clear hn
    induction n with
    | tmul b n =>
      rw [← tmul_smul, LinearMap.baseChange_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha Submodule.mem_top), tmul_zero]
    | add _ _ a b => rw [smul_add, map_add, a, b, add_zero]

theorem RegAt.notMem {I p : Ideal A} [p.IsPrime] {a : A} (h : RegAt p.primeCompl A I a) (m : p ∈ I.minimalPrimes) : a ∉ p := fun ha => by
  have r (n : ℕ) : ∀ b ∉ p, a ^ n * b ∉ I := by
    induction n with
    | zero => exact fun b n l => n (m.1.2 (by simpa using l))
    | succ n ih =>
      intro b hb l
      obtain ⟨c, hc, l⟩ := regAt_ring.1 h (a ^ n * b) (by convert l using 1; ring)
      exact ih (c * b) (p.primeCompl.mul_mem hc hb) (by convert l using 1; ring)
  obtain ⟨q, hq, l, d⟩ := I.exists_le_prime_disjoint (.powers a ⊔ p.primeCompl) <| Set.disjoint_right.2 fun z hz => by
    obtain ⟨_, ⟨n, rfl⟩, b, hb, rfl⟩ := Submonoid.mem_sup.1 hz
    exact r n b hb
  have d := Set.disjoint_left.1 d
  exact d (m.2 ⟨hq, l⟩ (fun b hb => by_contra fun n => d hb (Submonoid.mem_sup_right n)) ha) (Submonoid.mem_sup_left (Submonoid.mem_powers a))

end

namespace Map
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''} {f : Map Y X}
  {S T : Set Y.Point} {Z : Set X.Point} {M N P : X.Mod} {u : M ⟶ N} {v : N ⟶ P} {s : List X.Form}

section
variable (f) {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P]

private theorem pull_comp (u : M →ₗ[X.A] N) (v : N →ₗ[X.A] P) : f.pullLin (v ∘ₗ u) = f.pullLin v ∘ₗ f.pullLin u :=
  letI := f.ring.toAlgebra; LinearMap.baseChange_comp ..

private theorem pull_lsmul (a : X.A) (m : f.Pull M) : f.pullLin (LinearMap.lsmul X.A M a) m = f.ring a • m :=
  letI := f.ring.toAlgebra; baseChange_lsmul a m

private theorem pull_mkQ (I : Ideal X.A) (m : f.Pull M) :
    f.pullLin (I • ⊤ : Submodule X.A M).mkQ m = 0 ↔ m ∈ (I.map f.ring • ⊤ : Submodule Y.A (f.Pull M)) := letI := f.ring.toAlgebra; baseChange_mkQ I m

private def pullRing : f.Pull X.A ≃ₗ[Y.A] Y.A := letI := f.ring.toAlgebra; AlgebraTensorModule.rid X.A Y.A Y.A

private theorem exists_pull_pull (g : Map W Y) (u : M →ₗ[X.A] N) : ∃ (a : g.Pull (f.Pull M) ≃ₗ[W.A] (f.comp g).Pull M)
    (b : g.Pull (f.Pull N) ≃ₗ[W.A] (f.comp g).Pull N), (f.comp g).pullLin u ∘ₗ a.1 = b.1 ∘ₗ g.pullLin (f.pullLin u) := by
  let := f.ring.toAlgebra
  let := g.ring.toAlgebra
  let := (f.comp g).ring.toAlgebra
  have : IsScalarTower X.A Y.A W.A := .of_algebraMap_eq fun _ => rfl
  exact ⟨AlgebraTensorModule.cancelBaseChange X.A Y.A W.A W.A M, AlgebraTensorModule.cancelBaseChange X.A Y.A W.A W.A N,
    AlgebraTensorModule.lTensor_comp_cancelBaseChange X.A Y.A W.A u⟩

end

def FlatOn (f : Map Y X) (S : Set Y.Point) : Prop := ∀ ⦃M N : X.Mod⦄ (u : M ⟶ N), Injective u → Y.InjOn S (f.pullLin u.hom)

theorem flatOn_of_stalks (h : ∀ y ∈ S, ((algebraMap Y.A y.Ring).comp f.ring).Flat) : f.FlatOn S := by
  refine fun M N u i => injOn_iff.2 fun y hy => ?_
  let := f.ring.toAlgebra
  have : Module.Flat X.A y.Ring := RingHom.flat_algebraMap_iff.1 (h y hy)
  exact baseChange_killed y.ideal u.hom i

theorem flatOn_of_ring (h : f.ring.Flat) : f.FlatOn S :=
  flatOn_of_stalks fun y _ => h.comp (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ y.ideal.primeCompl))

namespace FlatOn

theorem mono (h : f.FlatOn S) (l : T ⊆ S) : f.FlatOn T := fun _ _ u i => (h u i).mono l
theorem generise (h : f.FlatOn S) (l : ∀ x ∈ T, ∃ y ∈ S, x ≤ y) : f.FlatOn T := fun _ _ u i => (h u i).generise l

theorem injOn (h : f.FlatOn S) (l : Set.MapsTo f.pt S Z) (i : X.InjOn Z u.hom) : Y.InjOn S (f.pullLin u.hom) := by
  have : X.IsoOn Z (Mod.toImage u).hom := .mk (.of_comp (g := Submodule.subtype _) i) (.of_surjective (Mod.toImage_surjective u))
  have := (h (N.incl u.hom.range) Subtype.val_injective).comp ((this.pull f).inj.mono l)
  rwa [← pull_comp] at this

theorem exactOn (h : f.FlatOn S) (l : Set.MapsTo f.pt S Z) (e : X.ExactOn Z u.hom v.hom) : Y.ExactOn S (f.pullLin u.hom) (f.pullLin v.hom) := by
  have : X.ExactOn Z u.hom (Mod.toImage v).hom := (InjOn.of_injective (Submodule.injective_subtype _)).exactOn_comp.1 e
  have := (h (P.incl v.hom.range) Subtype.val_injective).exactOn_comp.2 ((this.pull f (.of_surjective (Mod.toImage_surjective v))).mono l)
  rwa [← pull_comp] at this

theorem comp {g : Map W Y} {U : Set W.Point} (h : f.FlatOn S) (h' : g.FlatOn U) (l : Set.MapsTo g.pt U S) : (f.comp g).FlatOn U := by
  intro M N u i
  have H := h'.injOn (u := f.pullMap u) l (h u i)
  obtain ⟨a, b, e⟩ := exists_pull_pull f g u.hom
  exact (injOn_congr (.of_bijective a.bijective) (.of_injective b.injective) e).1 H

theorem regAt (h : f.FlatOn S) {y : Y.Point} (hy : y ∈ S) {I : Ideal X.A} [X.Homog I] {t : X.Form} (r : RegAt (f.pt y).ideal.primeCompl M I t.val) :
    RegAt y.ideal.primeCompl (f.Pull M) (I.map f.ring) (f.ring t.val) := by
  have i : X.InjOn {f.pt y} ((M.modIdeal I).mul t).hom := injOn_iff_regAt.2 fun x hx => regAt_quot.2 (by rw [sup_bot_eq]; exact hx ▸ r)
  have i := (h.mono (Set.singleton_subset_iff.2 hy)).injOn (by simp) i
  intro m hm
  simp only [← pull_mkQ, map_smul] at hm ⊢
  exact injOn_iff.1 i y rfl _ ((pull_lsmul f t.val _).trans hm)

theorem seqAt (h : f.FlatOn S) {y : Y.Point} (hy : y ∈ S) {I : Ideal X.A} [X.Homog I] (r : SeqAt (f.pt y).ideal.primeCompl M I (s.map Form.val)) :
    SeqAt y.ideal.primeCompl (f.Pull M) (I.map f.ring) (s.map fun t => f.ring t.val) := by
  induction s generalizing I with
  | nil => trivial
  | cons t s ih => exact ⟨h.regAt hy r.1, by simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton] using ih r.2⟩

theorem exists_le (h : f.FlatOn S) {z : Y.Point} (hz : z ∈ S) {x : X.Point} (l : x ≤ f.pt z) : ∃ y ≤ z, f.pt y = x := by
  obtain ⟨y, hy, m⟩ := exists_minimalPrimes_le (I := x.ideal.map f.ring) (x := z) (f.le_pt.1 l)
  refine ⟨y, hy, le_antisymm (Point.le_def.2 <| le_of_forms fun t ht => by_contra fun n => ?_) (f.le_pt.2 m.1.2)⟩
  have r := (h.generise (T := {y}) fun _ e => ⟨z, hz, e ▸ hy⟩).regAt (M := X.O) (I := x.ideal) (t := t) rfl
    (regAt_ring.2 fun a ha => ⟨1, Submonoid.one_mem _, by simpa using (x.isPrime.mem_or_mem ha).resolve_left n⟩)
  exact ((regAt_equiv (pullRing f)).1 r).notMem m ((f.mem_pt t.mem).1 ht)

theorem regularSeq_pull (h : f.FlatOn (f.pt ⁻¹' X.zeros (.ofList (s.map Form.val)))) (r : X.RegularSeq M (s.map Form.val)) :
    Y.RegularSeq (f.Pull M) (s.map fun t => f.ring t.val) := by
  rw [regularSeq_iff_seqAt] at r ⊢
  intro y hy
  have : f.pt y ∈ X.zeros (.ofList (s.map Form.val)) :=
    Ideal.span_le.2 (List.forall_mem_map.2 fun t ht => (f.mem_pt t.mem).2 (hy (Ideal.subset_span (List.mem_map_of_mem (f := fun t : X.Form => f.ring t.val) ht))))
  simpa only [Ideal.map_bot] using h.seqAt this (r _ this)

theorem regularSeq (h : f.FlatOn (f.pt ⁻¹' X.zeros (.ofList (s.map Form.val)))) (r : X.RegularSeq X.A (s.map Form.val)) :
    Y.RegularSeq Y.A (s.map fun t => f.ring t.val) := (h.regularSeq_pull (M := X.O) r).of_equiv (pullRing f)

end FlatOn
end Map

variable {k : Type} [CommRing k] (X Y : Variety k)

theorem flat_fst [Module.Flat k Y.A] : (X.fst Y).ring.Flat := flat_left k X.A Y.A
theorem flat_snd [Module.Flat k X.A] : (X.snd Y).ring.Flat := flat_right k X.A Y.A
theorem flat_extendMap (K : Type) [CommRing K] [Algebra k K] [Module.Flat k K] : (X.extendMap K).ring.Flat := flat_right k K X.A

end RamanujanBound.Variety
