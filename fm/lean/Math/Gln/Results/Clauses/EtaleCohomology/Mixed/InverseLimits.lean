import Gln.Results.Clauses.EtaleCohomology.Mixed.AlgebraicSteps
import Mathlib.Order.KonigLemma
import Mathlib.RingTheory.Flat.Localization

set_option autoImplicit false

noncomputable section

open Function TensorProduct

namespace MainClauses.ArithmeticGeometry.Mixed

namespace TowerLimits

theorem pi_fin {G K : Type} [Field K] {P : ℤ → OperatorSpace G K → Prop} (hP : IsClass P) {w : ℤ} (n : ℕ) :
    ∀ (A : OperatorSpace G K) (B : Fin n → OperatorSpace G K) (φ : ∀ a, A.V →ₗ[K] (B a).V), (∀ a, A.IsMap (B a) (φ a)) →
      (∀ x, (∀ a, φ a x = 0) → x = 0) → (∀ a, P w (B a)) → P w A := by
  induction n with
  | zero => exact fun A B φ _ h _ => hP.zero (subsingleton_of_forall_eq 0 fun x => h x fun a => a.elim0)
  | succ n ih =>
    intro A B φ h1 h2 h3
    refine hP.pair (C := .pi fun a : Fin n => B a.succ) (φ 0) (LinearMap.pi fun a : Fin n => φ a.succ) (h1 0)
      (fun g x => funext fun a => h1 a.succ g x) (fun x h h' => h2 x (Fin.cases h fun a => congrFun h' a)) (h3 0) ?_
    exact ih (.pi fun a : Fin n => B a.succ) (fun a => B a.succ) (fun a => LinearMap.proj (φ := fun a : Fin n => (B a.succ).V) a)
      (fun _ _ _ => rfl) (fun x h => funext h) fun a => h3 a.succ

theorem pi_inj {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {ι : Type} [Finite ι] {M : Type} [AddCommGroup M] [Module R M]
    {N : ι → Type} [∀ a, AddCommGroup (N a)] [∀ a, Module R (N a)] (f : ∀ a, M →ₗ[R] N a) (h : ∀ x, (∀ a, f a x = 0) → x = 0)
    (x : S ⊗[R] M) (hx : ∀ a, (f a).baseChange S x = 0) : x = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hi : Injective (LinearMap.pi f) := (injective_iff_map_eq_zero _).2 fun x hx => h x fun a => congrFun hx a
  have key : ∀ x : S ⊗[R] M, (LinearMap.pi f).lTensor S x = ∑ a, (LinearMap.single R N a).lTensor S ((f a).baseChange S x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      simp only [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, ← tmul_sum]
      exact congrArg _ (Finset.univ_sum_single (LinearMap.pi f m)).symm
    | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ hi ?_
  simp [key x, hx]

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] {A B C : Tower G ℓ} {u : ∀ n, A.M n →ₗ[ℤ_[ℓ]] B.M n} {v : ∀ n, B.M n →ₗ[ℤ_[ℓ]] C.M n}

theorem flat : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])

theorem mem_lim {x : ∀ n, A.M n} : x ∈ A.lim ↔ ∀ n m (h : m ≤ n), A.red h (x n) = x m := by
  simp only [Tower.lim, Submodule.mem_iInf]
  rfl

theorem app (hu : ∀ n m (h : m ≤ n) x, B.red h (u n x) = u m (A.red h x)) (x : A.lim) (n : ℕ) : (A.limMap B u x).1 n = u n (x.1 n) := by
  have h : ∀ x ∈ A.lim, LinearMap.piMap u x ∈ B.lim := fun x hx =>
    mem_lim.2 fun n m h => (hu n m h (x n)).trans (congrArg (u m) (mem_lim.1 hx n m h))
  rw [Tower.limMap, dite_eq_left h]
  rfl

theorem hom_app (hu : A.IsHom B u) (x : A.lim) (n : ℕ) : (A.limMap B u x).1 n = u n (x.1 n) := app (fun _ _ h => hu.red h) x n

theorem act_app (hA : A.Lawful) (g : G) (x : A.lim) (n : ℕ) : (A.limMap A (A.act g) x).1 n = A.act g n (x.1 n) :=
  app (fun _ _ h => hA.act g h) x n

theorem lift (hu : A.IsHom B u) (y : B.lim) (hf : ∀ n, Finite {x // u n x = y.1 n}) (h : ∀ n, ∃ x, u n x = y.1 n) : ∃ x, A.limMap B u x = y := by
  have : ∀ n, Nonempty {x // u n x = y.1 n} := fun n => nonempty_subtype.2 (h n)
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := fun n => {x // u n x = y.1 n})
    (fun {i j} hij x => ⟨A.red hij x.1, by rw [← hu.red, x.2, mem_lim.1 y.2]⟩)
    (fun i a => Subtype.ext (hu.left.refl i a.1)) (fun i j k h h' a => Subtype.ext (hu.left.trans h' h a.1)) fun _ _ => Set.toFinite _
  exact ⟨⟨fun n => (f n).1, mem_lim.2 fun n m h => congrArg Subtype.val (hf h)⟩,
    Subtype.ext (funext fun n => (hom_app hu _ n).trans (f n).2)⟩

theorem map (hu : A.IsHom B u) : A.space.IsMap B.space (A.spaceMap B u) := fun g x => by
  have h : A.limMap B u ∘ₗ A.limMap A (A.act g) = B.limMap B (B.act g) ∘ₗ A.limMap B u :=
    LinearMap.ext fun x => Subtype.ext (funext fun n => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hom_app hu, act_app hu.left, act_app hu.right, hom_app hu, hu.act])
  have h' := congrArg (LinearMap.baseChange ℚ_[ℓ]) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h'
  exact LinearMap.congr_fun h' x

theorem comp (hu : A.IsHom B u) (hv : B.IsHom C v) : A.IsHom C fun n => v n ∘ₗ u n :=
  ⟨hu.left, hv.right, fun h x => (hv.red h _).trans (congrArg _ (hu.red h x)), fun g n x => (congrArg (v n) (hu.act g n x)).trans (hv.act g n _)⟩

theorem comp_space (hu : A.IsHom B u) (hv : B.IsHom C v) : A.spaceMap C (fun n => v n ∘ₗ u n) = B.spaceMap C v ∘ₗ A.spaceMap B u := by
  have h : A.limMap C (fun n => v n ∘ₗ u n) = B.limMap C v ∘ₗ A.limMap B u :=
    LinearMap.ext fun x => Subtype.ext (funext fun n => by
      rw [LinearMap.comp_apply, hom_app (comp hu hv), hom_app hv, hom_app hu, LinearMap.comp_apply])
  have h' := congrArg (LinearMap.baseChange ℚ_[ℓ]) h
  rw [LinearMap.baseChange_comp] at h'
  exact h'

theorem exact (hu : A.IsHom B u) (hv : B.IsHom C v) (hA : A.IsFinite) (h : ∀ n, Exact (u n) (v n)) : Exact (A.spaceMap B u) (B.spaceMap C v) := by
  have := flat (ℓ := ℓ)
  have he : Exact (A.limMap B u) (B.limMap C v) := fun y => by
    constructor
    · intro hy
      refine lift hu y (fun n => have := hA n; inferInstance) fun n => (h n _).1 ?_
      rw [← hom_app hv, hy]
      rfl
    · rintro ⟨x, rfl⟩
      refine Subtype.ext (funext fun n => ?_)
      rw [hom_app hv, hom_app hu]
      exact (h n _).2 ⟨_, rfl⟩
  exact Module.Flat.lTensor_exact ℚ_[ℓ] he

theorem inj (hu : A.IsHom B u) (h : ∀ n, Injective (u n)) : Injective (A.spaceMap B u) := by
  have := flat (ℓ := ℓ)
  have he : Injective (A.limMap B u) := fun x y hxy => Subtype.ext (funext fun n => h n (by rw [← hom_app hu, ← hom_app hu, hxy]))
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _ he

theorem surj (hu : A.IsHom B u) (hf : ∀ n y, Finite {x // u n x = y}) (h : ∀ n, Surjective (u n)) : Surjective (A.spaceMap B u) :=
  LinearMap.lTensor_surjective ℚ_[ℓ] (g := A.limMap B u) fun y => lift hu y (fun n => hf n _) fun n => h n _

theorem surj' (hu : A.IsHom B u) (hA : A.IsFinite) (h : ∀ n, Surjective (u n)) : Surjective (A.spaceMap B u) :=
  surj hu (fun n _ => have := hA n; inferInstance) h

theorem symm (h : A.Iso B) : B.Iso A := by
  obtain ⟨u, hu, h⟩ := h
  have e : ∀ n y, u n ((LinearEquiv.ofBijective (u n) (h n)).symm.toLinearMap y) = y := fun n =>
    (LinearEquiv.ofBijective (u n) (h n)).apply_symm_apply
  refine ⟨fun n => (LinearEquiv.ofBijective (u n) (h n)).symm.toLinearMap, ⟨hu.right, hu.left, fun {n m} hm y => (h m).1 ?_, fun g n y => (h n).1 ?_⟩,
    fun n => (LinearEquiv.ofBijective (u n) (h n)).symm.bijective⟩
  · rw [← hu.red, e, e]
  · rw [hu.act, e, e]

theorem iso (h : A.Iso B) : A.space.Iso B.space ∧ (A.Lifts → B.Lifts) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨⟨LinearEquiv.ofBijective (A.spaceMap B u) ⟨inj hu fun n => (h n).1, surj hu (fun n y => ?_) fun n => (h n).2⟩, map hu⟩, ?_⟩
  · have : Subsingleton {x // u n x = y} := ⟨fun a b => Subtype.ext ((h n).1 (a.2.trans b.2.symm))⟩
    infer_instance
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n y => ?_⟩
    obtain ⟨z, rfl⟩ := (h n).2 y
    obtain ⟨x, hx⟩ := hN n z
    exact ⟨A.limMap B u x, by rw [hom_app hu, hx, map_smul]⟩

theorem finite_ext (h : ∀ n, Exact (u n) (v n)) (hA : A.IsFinite) (hC : C.IsFinite) : B.IsFinite := fun n => by
  have := hA n
  have := hC n
  refine Finite.of_surjective (fun z : A.M n × C.M n => u n z.1 + invFun (v n) z.2) fun b => ?_
  obtain ⟨a, ha⟩ := (h n (b - invFun (v n) (v n b))).1 (by rw [map_sub, invFun_eq (f := v n) ⟨b, rfl⟩, sub_self])
  exact ⟨(a, v n b), eq_sub_iff_add_eq.1 ha⟩

theorem pure_pi {P} (hP : IsClass P) {w} {ι : Type} [Finite ι] {B : ι → Tower G ℓ} {u : ∀ a n, A.M n →ₗ[ℤ_[ℓ]] (B a).M n}
    (hu : ∀ a, A.IsHom (B a) (u a)) (h : ∀ n x, (∀ a, u a n x = 0) → x = 0) (hB : ∀ a, (B a).IsPure P w) : A.IsPure P w := by
  have := flat (ℓ := ℓ)
  refine ⟨fun n => ?_, ?_⟩
  · have := fun a => (hB a).1 n
    exact Finite.of_injective (LinearMap.pi fun a => u a n) ((injective_iff_map_eq_zero _).2 fun x hx => h n x fun a => congrFun hx a)
  · obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine pi_fin hP k _ (fun i => (B (e.symm i)).space) (fun i => A.spaceMap _ (u (e.symm i))) (fun i => map (hu _)) (fun x hx => ?_) fun i => (hB _).2
    refine pi_inj (S := ℚ_[ℓ]) (fun a => A.limMap (B a) (u a)) (fun y hy => Subtype.ext (funext fun n => h n _ fun a => ?_)) x fun a => ?_
    · rw [← hom_app (hu a), hy a]
      rfl
    · obtain ⟨i, rfl⟩ := e.symm.surjective a
      exact hx i

end TowerLimits

theorem towerLimitLaws_holds (hF : St_Filt) : TowerLimitLaws := fun _ ℓ _ =>
  { apply := TowerLimits.hom_app
    act := TowerLimits.act_app
    map := TowerLimits.map
    comp := fun hu hv => ⟨TowerLimits.comp hu hv, TowerLimits.comp_space hu hv⟩
    exact := TowerLimits.exact
    inj := TowerLimits.inj
    surj := TowerLimits.surj'
    symm := TowerLimits.symm
    trans := fun ⟨_, hu, h⟩ ⟨_, hv, h'⟩ => ⟨_, TowerLimits.comp hu hv, fun n => (h' n).comp (h n)⟩
    iso := TowerLimits.iso
    pure_inj := fun hP _ _ _ _ hu h hB =>
      ⟨fun n => have := hB.1 n; Finite.of_injective _ (h n), hP.sq (hF.inj _ (TowerLimits.map hu) (TowerLimits.inj hu h)) hB.2⟩
    pure_zero := fun hP _ A h => TowerLimits.pure_pi hP (ι := Empty) (B := fun _ => A) (u := fun _ _ => 0) (fun a => a.elim)
      (fun n _ _ => (h n).elim _ _) fun a => a.elim
    pure_pi := fun hP _ _ _ _ _ _ => TowerLimits.pure_pi hP
    mixed_inj := fun hP _ _ _ _ hu h hB =>
      ⟨fun n => have := hB.1 n; Finite.of_injective _ (h n), hF.sq hP (hF.inj _ (TowerLimits.map hu) (TowerLimits.inj hu h)) hB.2⟩
    mixed_surj := fun hP _ _ _ _ hu h hA =>
      ⟨fun n => have := hA.1 n; Finite.of_surjective _ (h n), hF.sq hP (hF.surj _ (TowerLimits.map hu) (TowerLimits.surj' hu hA.1 h)) hA.2⟩
    mixed_pure := fun hP _ A hA => ⟨hA.1, hF.ext hP (A := ⟨.of ℚ_[ℓ] PUnit, fun _ => 0⟩) 0 LinearMap.id (fun g _ => (map_zero (A.space.act g)).symm)
      (fun _ _ => rfl) (fun _ => ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩) (hF.zero hP (inferInstanceAs (Subsingleton PUnit))) hA.2⟩
    mixed_ext := fun hP _ _ _ _ _ _ hu hv h hA hC =>
      ⟨TowerLimits.finite_ext h hA.1 hC.1, hF.ext hP _ _ (TowerLimits.map hu) (TowerLimits.map hv) (TowerLimits.exact hu hv hA.1 h) hA.2 hC.2⟩ }

end MainClauses.ArithmeticGeometry.Mixed
