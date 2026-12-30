import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.AmitsurComplex

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory TensorProduct
variable {k : Type} [CommRing k] (X : Variety k)

structure Resolution where
  K : ℕ → X.Mod
  d (i : ℕ) : K i ⟶ K (i + 1)
  one : K 0
  one_mem : one ∈ (K 0).deg 0
  d_one : d 0 one = 0
  d_d (i : ℕ) (c : K i) : d (i + 1) (d i c) = 0
  flat (i : ℕ) : Module.Flat X.A (K i)
  charts (i : ℕ) : ∃ (n : ℕ) (s : Fin n → X.Form) (N : Fin n → X.Mod), Nonempty (K i ≅ .pi N) ∧
    ∀ j, (s j).val ∈ X.irr ∧ Function.Bijective fun c : N j => (s j).val • c
  resolves (M : Type) [AddCommGroup M] [Module X.A M] {a : X.A} : a ∈ X.irr.radical → (Function.Bijective fun m : M => a • m) →
    Function.Injective (TensorProduct.mk X.A (K 0) M one) ∧ Function.Exact (TensorProduct.mk X.A (K 0) M one) ((d 0).hom.rTensor M) ∧
      ∀ i, Function.Exact ((d i).hom.rTensor M) ((d (i + 1)).hom.rTensor M)

instance : Nonempty X.Resolution := by
  obtain ⟨n, s, hs⟩ := exists_forms X.irr_fg
  exact ⟨fun i => (Cech.C s).tensor (Cech.T s i), fun i => Cech.d s (i + 1), Cech.η s X.O 1, (Cech.η s X.O).map_mem X.one_mem,
    Cech.d_d s 0 (1 : X.A), fun i => Cech.d_d s (i + 1), fun i => Cech.flat s (i + 1),
    fun i => ⟨n, s, _, ⟨Cech.charts s _⟩, fun j => ⟨hs.le (Ideal.subset_span ⟨j, rfl⟩), smul_bijective_left _ (smul_bijective_away X.A _)⟩⟩,
    fun M _ _ a ha b => ⟨Cech.injective s hs ha b, Cech.exact_zero s hs ha b, fun i => Cech.exact s hs ha b (i + 1)⟩⟩

@[irreducible] def cech : X.Resolution := Classical.arbitrary _

instance (i : ℕ) : Module.Flat X.A (X.cech.K i) := X.cech.flat i

section
variable (i : ℕ) (M : Type) [AddCommGroup M] [Module X.A M] {N : Type} [AddCommGroup N] [Module X.A N]

abbrev cocycles : Submodule X.A (X.cech.K i ⊗[X.A] M) := ((X.cech.d i).hom.rTensor M).ker

def coboundaries : ∀ i, Submodule X.A (X.cech.K i ⊗[X.A] M)
  | 0 => ⊥
  | i + 1 => ((X.cech.d i).hom.rTensor M).range

def H : Type := X.cocycles i M ⧸ (X.coboundaries M i).comap (X.cocycles i M).subtype

instance : AddCommGroup (X.H i M) := inferInstanceAs (AddCommGroup (X.cocycles i M ⧸ _))
instance : Module X.A (X.H i M) := inferInstanceAs (Module X.A (X.cocycles i M ⧸ _))
instance : Module k (X.H i M) := .compHom _ (algebraMap k X.A)
instance : IsScalarTower k X.A (X.H i M) := .of_algebraMap_smul fun _ _ => rfl

def cls : X.cocycles i M →ₗ[X.A] X.H i M := Submodule.mkQ _

def toH : M →ₗ[X.A] X.H 0 M :=
  X.cls 0 M ∘ₗ (TensorProduct.mk X.A _ M X.cech.one).codRestrict _ fun m => by simp [X.cech.d_one]

variable {M} in
theorem d_lTensor (f : M →ₗ[X.A] N) (c : X.cech.K i ⊗[X.A] M) :
    (X.cech.d i).hom.rTensor N (f.lTensor _ c) = f.lTensor _ ((X.cech.d i).hom.rTensor M c) := by
  induction c <;> simp_all

variable {M} in
def mapH (f : M →ₗ[X.A] N) : X.H i M →ₗ[X.A] X.H i N :=
  Submodule.mapQ _ _ ((f.lTensor _).restrict (p := X.cocycles i M) (q := X.cocycles i N) (by simp +contextual [d_lTensor])) <| by
    rintro ⟨c, _⟩ h
    cases i with
    | zero => exact (congrArg (f.lTensor _) (h : c = 0)).trans (map_zero _)
    | succ i => obtain ⟨b, rfl⟩ := h; exact ⟨_, X.d_lTensor i f b⟩

variable {X M} in
@[simp] theorem mapH_toH (f : M →ₗ[X.A] N) (m : M) : X.mapH 0 f (X.toH M m) = X.toH N (f m) := rfl

def formal (I : Ideal X.A) : Submodule X.A (∀ n : ℕ, X.H 0 (M ⧸ (I ^ n • ⊤ : Submodule X.A M))) where
  carrier := {f | ∀ m n (h : m ≤ n), X.mapH 0 (Submodule.factorPow I M h) (f n) = f m}
  zero_mem' := by simp
  add_mem' a b m n h := by simp [a m n h, b m n h]
  smul_mem' c _ a m n h := by simp [a m n h]

def toFormal (I : Ideal X.A) : M →ₗ[X.A] X.formal M I :=
  (LinearMap.pi fun n => X.toH _ ∘ₗ Submodule.mkQ (I ^ n • ⊤ : Submodule X.A M)).codRestrict _ fun _ _ _ _ => rfl

end

namespace Mod
variable {X} (M : X.Mod)

def cohomologyDegreePart (i : ℕ) (g : X.G) : Submodule k (X.H i M) :=
  ((((X.cech.K i).tensor M).deg g).comap ((X.cocycles i M).subtype.restrictScalars k)).map ((X.cls i M).restrictScalars k)

theorem isInternal_subquotient {P Q : X.Mod} (f : P ⟶ Q) {Z B : Submodule X.A P} (hZ : f.hom.ker = Z) (hB : P.Homog B) {T : Type} [AddCommGroup T]
    [Module k T] (q : Z →ₗ[k] T) (surj : Function.Surjective q) (hq : ∀ z, q z = 0 ↔ z.1 ∈ B) :
    DirectSum.IsInternal fun g => ((P.deg g).comap (Z.subtype.restrictScalars k)).map q := by
  subst hZ
  refine isInternal_of_proj ?_ fun g => ⟨q.toAddMonoidHom.liftOfSurjective surj ⟨(q ∘ₗ (ker f).proj g).toAddMonoidHom, fun z hz => ?_⟩, ?_⟩
  · rw [← Submodule.map_iSup, ← LinearMap.range_eq_top.2 surj, ← Submodule.map_top]
    exact congrArg _ (ker f).iSup_deg
  · exact (hq _).2 ((congrArg (· ∈ B) (proj_hom (P.incl f.hom.ker) g z)).mp (P.proj_mem_of_mem ((hq z).1 hz) g))
  · rintro h _ ⟨z, hz, rfl⟩
    refine (q.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _ z).trans ((congrArg q ((ker f).proj_eq_ite hz g)).trans ?_)
    split_ifs <;> simp

theorem homog_coboundaries (i : ℕ) : ((X.cech.K i).tensor M).Homog (X.coboundaries M i) := by
  have bot (P : X.Mod) : P.Homog ⊥ := inferInstance
  have range {P Q : X.Mod} (f : P ⟶ Q) : Q.Homog f.hom.range := inferInstance
  cases i with
  | zero => exact bot _
  | succ i => exact range (tensorMap (X.cech.d i) (𝟙 M))

theorem isInternal_cohomology_degree (i : ℕ) : DirectSum.IsInternal (M.cohomologyDegreePart i) := by
  have := isInternal_subquotient (tensorMap (X.cech.d i) (𝟙 M)) (Z := X.cocycles i M) rfl (M.homog_coboundaries i) (T := X.H i M)
  exact this ((X.cls i M).restrictScalars k) (show Function.Surjective (X.cls i M) from Submodule.mkQ_surjective _)
    fun z => (Submodule.Quotient.mk_eq_zero _ : X.cls i M z = 0 ↔ _)

abbrev H (i : ℕ) : X.Mod where
  carrier := X.H i M
  deg := M.cohomologyDegreePart i
  internal := M.isInternal_cohomology_degree i
  smul_mem {_ _ a _} ha := fun ⟨c, h, e⟩ => ⟨a • c, ((X.cech.K i).tensor M).smul_mem ha h, e ▸ rfl⟩

@[simps] def toH : M ⟶ M.H 0 := ⟨X.toH M, fun h => ⟨_, by exact tmul_mem _ _ X.cech.one_mem h (zero_add _), rfl⟩⟩

variable {M} in
@[simps] def mapH {N : X.Mod} (f : M ⟶ N) (i : ℕ) : M.H i ⟶ N.H i :=
  ⟨X.mapH i f.hom, by rintro g _ ⟨c, h, rfl⟩; exact ⟨_, by exact (tensorMap (𝟙 (X.cech.K i)) f).map_mem h, rfl⟩⟩

structure Good (g : X.G) : Prop where
  bijOn : Set.BijOn (X.toH M) (M.deg g) ((M.H 0).deg g)
  higher (i : ℕ) : (M.H (i + 1)).deg g = ⊥

def h (i : ℕ) (g : X.G) : ℕ := Module.finrank k ((M.H i).deg g)

def euler (g : X.G) : ℤ := ∑ᶠ i : ℕ, (-1) ^ i * (M.h i g : ℤ)

def formalDeg (I : Ideal X.A) [X.Homog I] (g : X.G) : Submodule k (X.formal M I) where
  carrier := {f | ∀ n, f.1 n ∈ ((M.modIdeal (I ^ n)).H 0).deg g}
  zero_mem' _ := zero_mem _
  add_mem' a b n := add_mem (a n) (b n)
  smul_mem' c _ a n := Submodule.smul_mem _ c (a n)

def LocalWeakLefschetz (I : Ideal X.A) [X.Homog I] : Prop :=
  ∀ g, ∀ x ∈ X.zeros I, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ f ∈ M.formalDeg I g, ∃ m : M, s.val • f = X.toFormal M I m

end Mod

structure WeakLefschetz₃ (I : Ideal X.A) [X.Homog I] : Prop where
  nonempty : (X.zeros I).Nonempty
  out : X.O.LocalWeakLefschetz I

end RamanujanBound.Variety
