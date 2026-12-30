import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.CartierDivisor
import Gln.GaussianModel.Ramanujan.Cycles.Subquotients
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety
open Function TensorProduct
variable {k : Type} [CommRing k] {X Y : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {D : Y.Covering Γ} {s : X.Form} {L M N : Type}
  [AddCommGroup L] [Module X.A L] [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]

namespace Map.Onto
variable (f : Map Y X) [h : f.Onto]

variable (M) in
theorem toPull_surjective : Surjective (f.toPull M) := letI := f.ring.toAlgebra; TensorProduct.mk_surjective X.A M Y.A h.surjective

theorem mem_of_toPull {m : M} (e : f.toPull M m = 0) : m ∈ RingHom.ker f.ring • (⊤ : Submodule X.A M) := by
  let := f.ring.toAlgebra
  obtain ⟨x, e⟩ := (rTensor_exact M (Algebra.linearMap X.A Y.A).exact_subtype_ker_map h.surjective (1 ⊗ₜ m)).1
    (by rwa [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one])
  rw [← one_smul X.A m, ← lid_tmul m, ← e]
  clear e
  induction x using TensorProduct.inductionOn with
  | tmul a m => exact Submodule.smul_mem_smul (I := RingHom.ker f.ring) a.2 trivial
  | add _ _ a b => simpa using add_mem a b

end Map.Onto

namespace Covering.Hom
variable {f : D.Hom C}

theorem DivisorAt.exists_smul [f.Onto] {s t : X.A} (h : f.DivisorAt s t) {m : M} (e : f.toPull M m = 0) : ∃ n : M, t • m = s • n := by
  refine Submodule.smul_induction_on (Map.Onto.mem_of_toPull _ e) (fun a z m _ => ?_) fun _ _ ⟨a, e⟩ ⟨b, e'⟩ => ⟨a + b, by simp [e, e']⟩
  obtain ⟨b, e⟩ := h.dvd z
  exact ⟨b • m, by simp only [smul_smul, e]⟩

theorem DivisorAt.smul_toPull {s t : X.A} (h : f.DivisorAt s t) (m : M) : f.ring t • f.toPull M (s • m) = 0 := by
  rw [map_smulₛₗ, smul_smul, ← map_mul, h.zero, zero_smul]

variable [IsNoetherianRing X.A]

theorem IsDivisor.exists_at (h : f.IsDivisor s) {y : Y.Point} (z : y ∈ D.Z) : ∃ t, f.ring t ∉ y.ideal ∧ f.DivisorAt s.val t :=
  have ⟨t, n, d⟩ := h.exists_form (f.mem_Z.1 z)
  ⟨_, mt (f.mem_pt t.mem).2 n, d⟩

theorem IsDivisor.injOn_pull (h : f.IsDivisor s) {u : L →ₗ[X.A] M} {v : M →ₗ[X.A] N} (i : Injective u) (e : Exact u v)
    (r : X.InjOn C.Z (LinearMap.lsmul X.A N s.val)) : Y.InjOn D.Z (f.pullLin u) := by
  have := h.toOnto
  refine injOn_iff.2 fun y z => (Map.Onto.toPull_surjective L f.toMap).forall.2 fun l z' => ?_
  obtain ⟨t, n, d⟩ := h.exists_at z
  obtain ⟨m, hm⟩ := d.exists_smul (m := u l) z'
  obtain ⟨a, na, ha⟩ := injOn_iff.1 r _ (f.mem_Z.1 z) (v m) (by simpa [e.apply_apply_eq_zero] using congr(v $hm.symm))
  obtain ⟨l', hl⟩ := (e (a • m)).1 (by simpa)
  have : a • t • l = s.val • l' := i (by rw [map_smul, map_smul, map_smul, hm, hl, smul_comm a])
  refine ⟨_, y.isPrime.mul_notMem n (y.isPrime.mul_notMem (mt (Map.Onto.mem_pt _).2 na) n), ?_⟩
  simpa only [← this, map_smulₛₗ, mul_smul] using d.smul_toPull l'

end Covering.Hom

namespace Gysin
variable {S : Set X.Point} {u : L →ₗ[X.A] M} {v : M →ₗ[X.A] N}

private theorem cases (h : X.supp M ⊆ S) (x : X.Point) : x ∈ S ∨ Subsingleton (x.Stalk M) :=
  (em _).imp (@h x) notMem_supp_iff_stalk.1

theorem injOn_univ (i : X.InjOn S u) (h : X.supp L ⊆ S) : X.InjOn .univ u := fun x _ => (cases h x).elim (i x) fun _ => injective_of_subsingleton _

theorem surjOn_univ (i : X.SurjOn S u) (h : X.supp M ⊆ S) : X.SurjOn .univ u :=
  fun x _ => (cases h x).elim (i x) fun _ => surjective_to_subsingleton _

theorem isoOn_univ (i : X.IsoOn S u) (h : X.supp L ⊆ S) (h' : X.supp M ⊆ S) : X.IsoOn .univ u := .mk (injOn_univ i.inj h) (surjOn_univ i.surj h')

theorem exactOn_univ (i : X.ExactOn S u v) (h : X.supp M ⊆ S) : X.ExactOn .univ u v :=
  fun x _ => (cases h x).elim (i x) fun _ m => by simpa [Subsingleton.elim m 0] using ⟨0, map_zero _⟩

theorem eq_of_quotients [IsNoetherianRing X.A] {B : Type*} [AddCommGroup B] {l : X.Mod → B} (h : IsAdditive S l) {U V P : X.Mod} (oU : U.IsCoherentSupportedIn S)
    (oV : V.IsCoherentSupportedIn S) (a : P ⟶ U) (b : P ⟶ V) (sa : X.SurjOn S a.hom) (sb : X.SurjOn S b.hom)
    (ab : ∀ x ∈ S, ∀ m, a m = 0 → ∃ r ∉ x.ideal, r • b m = 0) (ba : ∀ x ∈ S, ∀ m, b m = 0 → ∃ r ∉ x.ideal, r • a m = 0) : l U = l V := by
  have := (inferInstance : ∀ {M N : X.Mod} (u : M ⟶ N), N.Homog u.hom.range) (Mod.pair a b)
  have o := (oU.prod oV).sub (Mod.pair a b).hom.range
  have key {T : X.Mod} (oT : T.IsCoherentSupportedIn S) (p : U.prod V ⟶ T) (s : X.SurjOn S (p.hom ∘ₗ (Mod.pair a b).hom))
      (i : ∀ x ∈ S, ∀ m, p (a m, b m) = 0 → ∃ r ∉ x.ideal, r • a m = 0 ∧ r • b m = 0) : l (Mod.image (Mod.pair a b)) = l T := by
    refine h.of_isoOn o (CategoryTheory.CategoryStruct.comp (Mod.incl ..) p) (isoOn_univ (.mk (injOn_iff.2 ?_) ?_) o.supp oT.supp)
    · rintro x z ⟨_, m, rfl⟩ e
      exact (i x z m e).imp fun r => .imp_right fun e => Subtype.ext (Prod.ext e.1 e.2)
    · exact .of_comp (f := (Mod.toImage (Mod.pair a b)).hom) s
  exact (key oU (Mod.fst ..) sa fun x z m (e : a m = 0) => by simpa [e] using ab x z m e).symm.trans
    (key oV (Mod.snd ..) sb fun x z m (e : b m = 0) => by simpa [e] using ba x z m e)

end Gysin
end RamanujanBound.Variety
