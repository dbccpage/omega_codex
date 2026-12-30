import Gln.GaussianModel.Ramanujan.Pairing.FreeCovers
import Mathlib.RingTheory.Regular.RegularSequence

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Function Submodule

section
variable {A : Type} [CommRing A] (S : Submonoid A) {T T' T'' : Type} [AddCommGroup T] [Module A T] [AddCommGroup T'] [Module A T']
  [AddCommGroup T''] [Module A T''] {J : Ideal A} {l : List A} {s : A}

def within (N : Submodule A T) : Submodule A T where
  carrier := {t | ∃ a ∈ S, a • t ∈ N}
  zero_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := fun ⟨a, h, m⟩ ⟨b, h', n⟩ => ⟨a * b, mul_mem h h', by convert add_mem (N.smul_mem b m) (N.smul_mem a n) using 1; module⟩
  smul_mem' c _ := fun ⟨a, h, m⟩ => ⟨a, h, by rw [smul_comm]; exact N.smul_mem c m⟩

variable (T) in
def RegularAt : List A → Prop
  | [] => True
  | s :: l => RegularAt l ∧ ∀ t : T, s • t ∈ Ideal.ofList l • (⊤ : Submodule A T) → t ∈ within S (Ideal.ofList l • ⊤)

variable {S}

theorem within_of_smul {N : Submodule A T} {a t} (h : a ∈ S) : a • t ∈ within S N → t ∈ within S N :=
  fun ⟨b, h', m⟩ => ⟨b * a, mul_mem h' h, by rwa [mul_smul]⟩

theorem map_mem_smul (f : T →ₗ[A] T') {t} (h : t ∈ J • (⊤ : Submodule A T)) : f t ∈ J • (⊤ : Submodule A T') := smul_top_le_comap_smul_top J f h

theorem mem_cons_smul {t : T} : t ∈ Ideal.ofList (s :: l) • (⊤ : Submodule A T) ↔ ∃ u, t - s • u ∈ Ideal.ofList l • (⊤ : Submodule A T) := by
  rw [Ideal.ofList_cons_smul, mem_sup]
  exact ⟨by rintro ⟨_, ⟨u, -, rfl⟩, m, h, rfl⟩; exact ⟨u, by simpa⟩, fun ⟨u, h⟩ => ⟨s • u, ⟨u, trivial, rfl⟩, _, h, by simp⟩⟩

theorem RegularAt.through (h : RegularAt S T' (s :: l)) (p : T →ₗ[A] T') (i : T' →ₗ[A] T) {t} (m : s • t ∈ Ideal.ofList l • (⊤ : Submodule A T)) :
    i (p t) ∈ within S (Ideal.ofList l • ⊤) :=
  let ⟨a, z, m⟩ := h.2 (p t) (by simpa using map_mem_smul p m); ⟨a, z, by simpa using map_mem_smul i m⟩

theorem RegularAt.add (h : RegularAt S T' l) (h' : RegularAt S T'' l) (p : T →ₗ[A] T') (i : T' →ₗ[A] T) (q : T →ₗ[A] T'') (j : T'' →ₗ[A] T)
    (e : ∀ t, i (p t) + j (q t) = t) : RegularAt S T l := by
  induction l with
  | nil => trivial
  | cons s l ih => exact ⟨ih h.1 h'.1, fun t m => e t ▸ add_mem (h.through p i m) (h'.through q j m)⟩

theorem RegularAt.free {B : Type} [Ring B] [Algebra A B] [Module B T] [IsScalarTower A B T] [Module.Free B T] (h : RegularAt S B l) : RegularAt S T l := by
  have b := Module.Free.chooseBasis B T
  induction l with
  | nil => trivial
  | cons s l ih =>
    exact ⟨ih h.1, fun t m => b.linearCombination_repr t ▸ sum_mem fun i _ =>
      h.through ((b.coord i).restrictScalars A) ((LinearMap.toSpanSingleton B T (b i)).restrictScalars A) m⟩

theorem regularAt_of_isWeaklyRegular (h : RingTheory.Sequence.IsWeaklyRegular (LocalizedModule S T) l.reverse) : RegularAt S T l := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    rw [List.reverse_cons, RingTheory.Sequence.isWeaklyRegular_append_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      isSMulRegular_quotient_iff_mem_of_smul_mem, show Ideal.ofList l.reverse = .ofList l by simp [Ideal.ofList]] at h
    refine ⟨ih h.1, fun t m => ?_⟩
    let f := LocalizedModule.mkLinearMap S T
    have := h.2 (f t) (by simpa using map_mem_smul f m)
    rw [← localized₀_top S f, ← localized₀_smul] at this
    obtain ⟨u, m, a, e⟩ := this
    obtain ⟨b, e⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f) ((IsLocalizedModule.mk'_eq_iff.1 e).trans (f.map_smul a.1 t).symm)
    exact within_of_smul a.2 ⟨b, b.2, Set.mem_of_eq_of_mem (s := SetLike.coe _) e.symm (smul_mem _ b.1 m)⟩

variable {i : T' →ₗ[A] T} {p : T →ₗ[A] T''} (inj : Injective i) (e : Exact i p) (onto : Surjective p)
include inj e onto

theorem RegularAt.pure (h : RegularAt S T'' l) {t} (m : i t ∈ Ideal.ofList l • (⊤ : Submodule A T)) : t ∈ within S (Ideal.ofList l • ⊤) := by
  induction l generalizing t with
  | nil => exact ⟨1, one_mem _, by simpa [map_eq_zero_iff i inj] using m⟩
  | cons s l ih =>
    obtain ⟨u, m⟩ := mem_cons_smul.1 m
    obtain ⟨a, ha, n⟩ := h.2 (p u) (by simpa [e.apply_apply_eq_zero] using map_mem_smul p m)
    rw [← LinearMap.range_eq_top.2 onto, ← Submodule.map_top, ← map_smul''] at n
    obtain ⟨v, n, z⟩ := n
    obtain ⟨w, z⟩ := (e (a • u - v)).1 (by simp [z])
    obtain ⟨b, hb, m⟩ := ih h.1 (t := a • t - s • w) (by convert add_mem (smul_mem _ a m) (smul_mem _ s n) using 1; simp only [map_sub, map_smul, z]; module)
    exact ⟨b * a, mul_mem hb ha, mem_cons_smul.2 ⟨b • w, by convert m using 1; module⟩⟩

theorem RegularAt.syzygy (h : RegularAt S T (s :: l)) (h' : RegularAt S T'' l) : RegularAt S T' (s :: l) := by
  have step {s l} (h : RegularAt S T (s :: l)) (h' : RegularAt S T'' l) (r : RegularAt S T' l) : RegularAt S T' (s :: l) :=
    ⟨r, fun t m => let ⟨a, z, m⟩ := h.2 (i t) (by simpa using map_mem_smul i m); within_of_smul z (h'.pure inj e onto (by simpa))⟩
  induction l generalizing s with
  | nil => exact step h h' trivial
  | cons _ _ ih => exact step h h' (ih h.1 h'.1)

end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] {Z : Set X.Point} {l : List X.A}

variable (𝒜 R Z l) in
def regularOn : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M => ∀ x ∈ Z, RegularAt x.ideal.primeCompl (Tot M) l

theorem enough_regularOn (h : ∀ x ∈ Z, RegularAt x.ideal.primeCompl B l) : Enough (regularOn 𝒜 R Z l) := by
  let _ : Algebra k B := .compHom B (algebraMap k X.A)
  have sum {l} : Summable (regularOn 𝒜 R Z l) := fun _ _ _ p i q j e a b x m =>
    (a x m).add (b x m) (lin X p) (lin X i) (lin X q) (lin X j) fun t => by simpa using congr(Tot.map $e t)
  refine ⟨sum, fun K => ?_⟩
  induction l with
  | nil => exact ⟨K, 𝟙 _, inferInstance, fun _ _ _ => trivial, id⟩
  | cons s l ih =>
    obtain ⟨P, u, _, a, le⟩ := ih fun x m => (h x m).1
    obtain ⟨Q, v, _, b, le'⟩ := exists_better k (sum (l := s :: l)) (fun _ _ x m => (h x m).free) P fun n M F i p _ s _ x m =>
      have : Mono i := s.mono_f
      have : Epi p := s.epi_g
      (h x m).free.syzygy (i := lin X i) (p := lin X p) (Tot.map_injective i) (LinearMap.exact_iff.2 (Tot.map_exact s.exact) :) (Tot.map_surjective p) (a n x m)
    exact ⟨Q, v ≫ u, inferInstance, b, le' ∘ le⟩

end RamanujanBound.Pairing
