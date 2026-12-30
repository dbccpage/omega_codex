import Gln.GaussianModel.RationalPoints.Construction.Family.Mixture
import Gln.GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Peel
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X X' : Type} [Variety k X] [Variety k X'] {ι J : Type} [Finite ι] [Finite J]
  {L : Lin} [Module k L.M] [Linear k L] [Ranked L] {τ : Type*} [Fintype τ]

def adjoined (q : M k) (p : J → M k) (j : Option J) : M k := j.elim q p

omit [Uncountable k] in
@[fun_prop] theorem morphism_adjoined {q : X → M k} {p : X → J → M k} (h : Morphism q) (h' : Morphism p) : Morphism fun z => adjoined (q z) (p z) :=
  .pi fun | none => h | some j => (Morphism.apply j).comp h'

theorem _root_.Filter.Eventually.adjoined {P : (Option J → M k) → Prop} (h : ∀ᶠ p in general _, P p) :
    ∀ᶠ q in general (M k), ∀ᶠ p in general (J → M k), P (adjoined q p) :=
  ((Morphism.general (φ := fun z : M k × (J → M k) => Construction.adjoined z.1 z.2) (by fun_prop)
    fun p => ⟨(p none, (p ·)), funext fun | none | some _ => rfl⟩).eventually h).fubini

theorem IsFamily.eq_of_fubini {F G : X × X' → L.Sub ι} (f : IsFamily F) (g : IsFamily G)
    (h : ∀ᶠ p in general X, ∀ᶠ q in general X', F (p, q) = G (p, q)) : ∀ᶠ z in general _, F z = G z := by
  have e : ∀ᶠ z in general _, dist (F z) (G z) = dist (of F) (of G) := by
    filter_upwards [fibre_of f, fibre_of g, fibre_dist (of F) (of G)] with z a b c; rwa [a, b] at c
  obtain ⟨p, a, b⟩ := (h.and e.fubini).exists
  obtain ⟨q, a, b⟩ := (a.and b).exists
  simpa [← b, a] using e

variable [Complete L]

theorem Fam.exists_lift {S : (Fam (Option J → M k) L).Sub ι} (h : ∀ u, shift (twisted 0 1) u S = S) : ∃ Y, Fam.lift Y = S := by
  have m (u : M k) (p : Option J → M k) : move (twisted 0 1) u p = adjoined (p none + u) fun j : J => p j := by ext (_ | _) <;> simp [move, twisted, adjoined]
  have e := ((isFamily S).comp (φ := fun z : M k × _ => move (twisted 0 1) z.1 z.2) (by fun_prop) fun p => ⟨(0, p), by simp⟩).eq_of_fubini
    ((isFamily S).comp (φ := fun z : M k × _ => z.2) (by fun_prop) Prod.snd_surjective) <| .of_forall fun u =>
      (fibre_pull S (move_surjective (twisted 0 1) u) (by fun_prop)).mono fun p e => e.symm.trans (congrArg (·.fibre p) (h u))
  obtain ⟨q, e, f⟩ := ((Morphism.general (φ := fun z : M k × (Option J → M k) => (z.1 - z.2 none, z.2)) (by fun_prop)
    fun z => ⟨(z.1 + z.2 none, z.2), by simp⟩).eventually e |>.fubini.and (isFamily S).goodAt.adjoined).exists
  obtain ⟨p, f⟩ := f.exists
  have f := (f.comp (φ := adjoined q) (by fun_prop)).isFamily
  refine ⟨of fun p => S.fibre (adjoined q p), eq_iff.2 ?_⟩
  filter_upwards [e, fibre_pull (of fun p => S.fibre (adjoined q p)) restrict_some_surjective (by fun_prop),
    (Morphism.general (by fun_prop) restrict_some_surjective).eventually (fibre_of f)] with p a b c
  simpa [b, c, m] using a

omit [Complete L] in
theorem _root_.GaussianFoundations.Class.fam_lift {P : Class L} {Y : (Fam (J → M k) L).Sub ι} : P.fam _ (Fam.lift Y) ↔ P.fam _ Y := by
  refine ⟨fun h => ?_, Class.fam_pull _ _⟩
  obtain ⟨q, h⟩ := ((fibre_pull Y restrict_some_surjective (by fun_prop)).and h).adjoined.exists
  exact h.mono fun p ⟨e, m⟩ => by rwa [e] at m

theorem Peel.Deg.exists_largest {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (D : Deg α) {A : α} (a : D.C A)
    (top : ∀ S, D.C S → S ≤ A) (s : ℝ) :
    ∃ G, D.C G ∧ (∀ S, D.C S → D.d S + s * rk S ≤ D.d G + s * rk G) ∧ ∀ S, D.C S → D.d G + s * rk G ≤ D.d S + s * rk S → S ≤ G := by
  have := HarderNarasimhanLattice.isComplete_of_closed D.hn D.closed
  have p : HarderNarasimhanLattice.Pair D.C ⊥ A := ⟨D.bot, a, bot_le⟩
  have e := D.hn.h0_step p (-s)
  exact ⟨_, D.hn.step_mem p (-s), fun S m => by linarith [D.hn.le_h0 p m bot_le (top S m) (- -s)],
    fun S m l => D.hn.le_step_of_max p m bot_le (top S m) (by linarith)⟩

namespace FibreDeg
variable (B : FibreDeg k L) (T : Vectors J τ) (φ : τ → ℤ) {Y : (Fam (J → M k) L).Sub ι}

variable {B T φ} in
@[simp] theorem mem_lift : B.Mem (T.twist φ) (Fam.lift Y) ↔ B.Mem T Y := by
  have e : Fam.lift Y ≤ (const _ B.amb).pow ι ↔ Y ≤ (const _ B.amb).pow ι := by rw [← Fam.lift.le_iff (X := Y), Lax.map_pow, pull_const]
  exact ⟨fun h => ⟨Class.fam_lift.1 h.1, e.1 h.2, fun i => fin_lift.1 (h.3 i)⟩, fun h => ⟨Class.fam_lift.2 h.1, e.2 h.2, fun i => fin_lift.2 (h.3 i)⟩⟩

variable {B T} in
theorem mix_lift (h : B.Mem T Y) : (B.mix ι (T.twist φ)).d (Fam.lift Y) = (B.mix ι T).d Y := by simp [deg_pull _ _ h.1, Vectors.twist]

theorem exists_lift_ge (w : Weights ((Fam (J → M k) L).Sub ι)) (s : ℝ) {S} (m : B.Mem (T.twist φ) S) : ∃ Y, B.Mem T Y ∧
    (B.mix ι (T.twist φ)).d S + s * rk S + w.sum (fun F => rk (S ⊓ Fam.lift F)) ≤ (B.mix ι T).d Y + s * rk Y + w.sum fun F => rk (Y ⊓ F) := by
  let Q := (B.mix ι (T.twist φ)).weigh (w.map (Prod.map id fun F => Fam.lift F))
  have d S : Q.d S = (B.mix ι (T.twist φ)).d S + w.sum fun F => rk (S ⊓ Fam.lift F) := by simp [Q, Deg.weigh, Weights.sum, Function.comp_def]
  have top : Q.C ((const _ B.amb).pow ι) := ⟨Class.pow _ (Class.fam_const.2 B.mem_ambient), le_rfl, fun _ => Class.pow _ (fin_const _)⟩
  obtain ⟨G, g, best, large⟩ := Q.exists_largest top (fun _ h => h.2) s
  obtain ⟨Y, rfl⟩ := exists_lift (S := G) fun u => by
    refine eq_of_le_of_rk_le (large _ ⟨Class.fam_pull _ _ g.1, by simpa using (shift (twisted 0 1) u).mono g.2, by simpa using g.3⟩ (le_of_eq ?_)) (by simp)
    have e (F : (Fam (J → M k) L).Sub ι) : rk (shift (twisted 0 1) u G ⊓ Fam.lift F) = rk (G ⊓ Fam.lift F) := by
      rw [← (shift (twisted 0 1) u).rk_eq (G ⊓ _), Hom.map_inf, pull_pull]; simp [move, twisted]
    simp [d, e, deg_pull _ _ g.1]
  refine ⟨Y, mem_lift.1 g, ?_⟩
  have := best S m
  simp only [d, mix_lift φ (mem_lift.1 g), ← Hom.map_inf, Emb.rk_eq] at this; linarith

theorem point_lift : Peel.Point (B.mix ι T) (B.mix ι (T.twist φ)) 1 fun Y => Fam.lift Y where
  pos := one_pos
  mem := mem_lift.2
  map_inf _ _ := by simp
  rk_eq _ := by simp [rk_bot]
  d_eq h := by rw [mix_lift φ h, Lax.map_bot, Deg.d_bot]; ring
  descent {w s _ _} := by
    intros; rename_i h m _
    obtain ⟨Y, y, l⟩ := B.exists_lift_ge T φ w s m
    simpa [rk_bot] using l.trans (h Y y)

end FibreDeg
end GaussianFoundations.Points.Construction
