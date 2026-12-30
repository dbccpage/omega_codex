import Gln.GaussianModel.Varieties.Germ.Basic
import Gln.GaussianModel.Cohomology.Field.Saturated

noncomputable section
namespace GaussianVarieties.Germs
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Problem

variable {S : Blocks} {F F' R α : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [Fintype α]

instance (γ : Germs F R) : GaussianFoundations.Unbounded (γ.filter : Filter ℕ) := ⟨_, γ.tendsto⟩

structure Hom (γ : Germs F R) (γ' : Germs F' R) where
  emb : F →ₒ[Qbar] F'
  index : ℕ → ℕ
  tendsto : Tendsto index γ'.filter γ.filter
  n_eq (i) : γ'.n i = γ.n (index i)
  comm (x) : γ'.emb (emb x) = UltraPower.reindex index tendsto (γ.emb x)

namespace Hom
variable {γ : Germs F R} {γ' : Germs F' R} (h : γ.Hom γ') (W : Problem S F α)

theorem mk_lift (x) : ultraMk Qbar R γ'.filter (fun i => γ.lift x (h.index i)) = γ'.emb (h.emb x) := by
  rw [h.comm, ← γ.mk_lift]; exact (UltraPower.reindex_mk _).symm

theorem limit_map {J : Type} [Fintype J] {f} {b : J → S.ι → ℝ} (t : Tame f b) : γ'.limit f (W.map h.emb) = γ.limit f W := by
  refine tendsto_nhds_unique (γ'.tendsto_limit_of_subset (l := atTop) (V := fun s => (W.part s).map h.emb) t (fun s => Set.image_mono (W.part_subset s)) ?_)
    ((γ.tendsto_limit_part t W).congr fun s => ?_)
  · rintro _ ⟨w, m, rfl⟩
    exact (eventually_subset_part (Set.finite_singleton w) (by simpa)).mono fun _ l => ⟨w, l rfl, rfl⟩
  · rw [show W.part s = .range fun k : s => (k.1.1.1, k.1.1.2) from Set.image_eq_range .., Problem.map_range]
    refine tendsto_nhds_unique ((γ.tendsto_limit t _ _ _ fun _ _ => γ.mk_lift _).comp h.tendsto) ?_
    simpa only [scaled, h.n_eq] using! γ'.tendsto_limit t (fun k : s => k.1.1.1) _ _ fun k a => h.mk_lift (k.1.1.2 a)

@[simp] theorem dim_map (a) : γ'.dim (W.map h.emb) a = γ.dim W a := h.limit_map W (tame_size a)

@[simp] theorem defect_map (a) : γ'.defect (W.map h.emb) a = γ.defect W a := h.limit_map W (tame_homology a)

@[simp] theorem isCycle_map : γ'.IsCycle (W.map h.emb) ↔ γ.IsCycle W := by simp only [IsCycle, defect_map]

end Hom

def iterated (V U : Ultrafilter ℕ) : Ultrafilter ℕ := V.bind fun j => U.map (Nat.pair j)

theorem eventually_iterated {V U} {p : ℕ → Prop} : (∀ᶠ k in iterated V U, p k) ↔ ∀ᶠ j in V, ∀ᶠ i in U, p (Nat.pair j i) := .rfl

variable (R) in
theorem exists_flatten (V U : Ultrafilter ℕ) : ∃ φ : UltraPower (UltraPower R U) V →ₒ[Qbar] UltraPower R (iterated V U),
    ∀ y : ℕ → ℕ → R, φ (.mk V fun j => .mk U (y j)) = .mk _ fun k => y k.unpair.1 k.unpair.2 := by
  let A : (ℕ → ℕ → R) →+* _ := (UltraPower.mk V).comp ((UltraPower.mk U).compLeft ℕ)
  let B : (ℕ → ℕ → R) →+* _ := (UltraPower.mk (iterated V U)).comp (.pi fun k => (Pi.evalRingHom _ k.unpair.2).comp (Pi.evalRingHom (fun _ => ℕ → R) k.unpair.1))
  have onto : Function.Surjective A := (UltraPower.mk_surjective V).comp (UltraPower.mk_surjective U).comp_left
  have norm (y) : ‖B y‖ = ‖A y‖ := tendsto_nhds_unique ((closed_nhds_basis _).tendsto_right_iff.2 fun s m =>
    (eventually_iterated.1 (UltraPower.tendsto_rank _ _ m.1)).mono fun j e => m.2.mem_of_tendsto (UltraPower.tendsto_rank U (y j)) (by simpa using e))
    (UltraPower.tendsto_rank V fun j => UltraPower.mk U (y j))
  obtain ⟨φ, e⟩ : ∃ φ : _ →+* _, ∀ y, φ (A y) = B y := ⟨_, A.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv onto)
    ⟨B, fun y (z : A y = 0) => norm_eq_zero.1 (by rw [norm, z, norm_zero])⟩⟩
  refine ⟨⟨⟨φ, fun g => onto.forall.2 fun y => ?_, onto.forall.2 fun y => e y ▸ norm y⟩, fun c => e fun _ _ => algebraMap Qbar R c⟩, e⟩
  rw [e, show g • A y = A fun j i => g • y j i by simp [A, RingHom.compLeft, Function.comp_def], e]
  exact (UltraPower.smul_mk ..).symm

variable (γ : Germs F R) (V : Ultrafilter ℕ)

theorem tendsto_inner (U) : Tendsto (·.unpair.2) (iterated V U).1 U := fun _ m => eventually_iterated.2 (.of_forall fun _ => by simpa)

def ultra : Germs (UltraPower F V) R where
  filter := iterated V γ.filter
  n k := γ.n k.unpair.2
  pos _ := γ.pos _
  tendsto := γ.tendsto.comp (tendsto_inner ..)
  emb := (exists_flatten R V γ.filter).choose.comp (γ.emb.ultraPower V)
  const := (toUltraPower Qbar F V).comp γ.const
  emb_const := Emb.ext fun x => (congrArg _ ((UltraPower.map_diag γ.emb.toOpHom _).trans (congrArg _ congr($γ.emb_const x)))).trans
    ((exists_flatten R V γ.filter).choose_spec fun _ _ => x)

theorem ultra_emb (x : ℕ → F) (y : ℕ → ℕ → R) (e : ∀ j, ultraMk Qbar R γ.filter (y j) = γ.emb (x j)) :
    (γ.ultra V).emb (ultraMk Qbar F V x) = ultraMk Qbar R (γ.ultra V).filter fun k => y k.unpair.1 k.unpair.2 :=
  (congrArg _ ((UltraPower.map_mk γ.emb.toOpHom x).trans (congrArg _ (funext e).symm))).trans ((exists_flatten R V γ.filter).choose_spec y)

def toUltra : γ.Hom (γ.ultra V) where
  emb := toUltraPower Qbar F V
  index := (·.unpair.2)
  tendsto := tendsto_inner ..
  n_eq _ := rfl
  comm x := (γ.ultra_emb V (fun _ => x) _ fun _ => γ.mk_lift x).trans (γ.mk_lift x ▸ (UltraPower.reindex_mk _).symm)

abbrev sat : Germs (Sat F) R := γ.ultra _

abbrev toSat : γ.Hom γ.sat := γ.toUltra _

end GaussianVarieties.Germs
