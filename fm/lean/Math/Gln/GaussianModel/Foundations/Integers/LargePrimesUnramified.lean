import Gln.GaussianModel.Foundations.Integers.ExtensionPlaces
import Gln.GaussianModel.Foundations.Integers.Covers
import Gln.GaussianModel.Foundations.Ultralimits.Sites
import Gln.GaussianModel.Foundations.Galois.Conjugate

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ι : Type} [Finite ι] {Z : Flow} {F : SubField L}

def point (v : L.Place) : Point L (Fib v) := ⟨val v, val_perm v⟩

@[simp] theorem point_apply (v : L.Place) (X : L.Sub ι) : point v X = val v X := rfl

def Unramified (D : PrimeDivisors L Nat.Primes) (F : SubField L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, F X → F Y →
  Tendsto (fun x : PrimePlace L => dist (val x.2 X) (val x.2 Y)) (likely D) (𝓝 (dist X Y))

theorem tendsto_ext_iff {L' : Lin} [World L'] [Sheaves L'] [Places L'] (φ : WeakExt L L') {X Y : L.Sub ι} {d : ℝ} :
    Tendsto (fun x : PrimePlace L' => dist (val x.2 (φ X)) (val x.2 (φ Y))) (likely (φ.primes D)) (𝓝 d) ↔
      Tendsto (fun x : PrimePlace L => dist (val x.2 X) (val x.2 Y)) (likely D) (𝓝 d) := by
  simp only [Metric.tendsto_nhds, likely_iff]
  exact forall₂_congr fun ε _ => tendsto_congr fun p => joint_law φ D p (fun _ : Unit => X) (fun _ => Y) (s := {f | ¬dist (f ()) d < ε}) (by measurability)

theorem tendsto_fst_likely : Tendsto Prod.fst (likely D) cofinite := fun _ h => likely_of_ae (Eventually.mono h fun _ m => ae_of_all _ fun _ => m)

theorem Cover.unramified_of [Theory] [HasCopies L] {Θ : Theta L} (N : Cover Θ Z) (h : Unramified D Θ.field) : Unramified D N.field := by
  refine fun ι _ X Y x y => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  have : Unbounded (𝒰 : Filter (PrimePlace L)) :=
    ⟨_, (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).comp (tendsto_fst_likely.mono_left le)⟩
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 (.supported fun x : PrimePlace L => Fib x.2)
  have := Λ.complete Families.closed_supported
  have s {ι : Type} [Finite ι] (X : L.Sub ι) : Families.supported _ fun x : PrimePlace L => val x.2 X :=
    (exists_on X).imp fun _ => .imp_right fun o _ => on_val _ o
  let v : Point L Ω := ⟨⟨⟨fun X => Λ.lim fun x => val x.2 X, by simp, by simp, fun l => by
    rw [← Λ.lim_comap _ (s _)]; exact Λ.lim_mono (s _) (Families.comap _ (s _)) (.of_forall fun _ => Lax.le_comap _ l)⟩,
    fun X => tendsto_nhds_unique (Λ.tendsto_rk (s X)) (by simp)⟩, fun g X => by simp [val_perm, s]⟩
  have lim {ι : Type} [Finite ι] (X Y : L.Sub ι) : Tendsto _ _ (𝓝 (dist (v X) (v Y))) := Λ.tendsto_dist (s X) (s Y)
  have inf {ι : Type} [Finite ι] {X Y : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) : v (X ⊓ Y) = v X ⊓ v Y := by
    have := tendsto_nhds_unique (lim X Y) ((h x y).mono_left le)
    simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at this
    exact eq_of_le_of_rk_le (v.inf_le X Y) (by rw [Spec.rk_eq]; linarith)
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} (x : Θ.field X) : v (X.map f) = (v X).map f := by
    have k : v (ker f) = ker f := by simp [v, val_comap]
    have := rk_exact f (v X)
    rw [← k, ← inf x (by in_class), Spec.rk_eq, Spec.rk_eq] at this
    exact (eq_of_le_of_rk_le (v.map_le X f) (by rw [Spec.rk_eq]; linarith [rk_exact f X])).symm
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub κ} (x : Θ.field X) : v (X.comap f) = (v X).comap f := by
    refine eq_of_le_of_rk_le (v.comap_le X f) ?_
    rw [Spec.rk_eq, rk_comap, rk_comap, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← v.map_top, ← map f (by simp), ← inf (by in_class) x, Spec.rk_eq, Spec.rk_eq]
  clear_value v
  obtain ⟨Ω', _, _, j, τ, e⟩ := N.facts.extend ⟨⟨⟨fun X => v X, inf, map, comap⟩, fun _ => v.rk_eq _⟩, fun g _ _ => v.map_perm g _⟩
  obtain ⟨g, k⟩ := N.galExt.action.conjugate τ.toSitedFieldEmbedding.toPoint (Point.after ⟨⟨j.toLax.comp v.toLax, by simp⟩, by simp⟩ N.field.incl)
    fun _ _ X m => (e (N.galExt.fixed_action.le m)).symm
  obtain ⟨X, rfl⟩ := N.field.exists_incl x
  obtain ⟨Y, rfl⟩ := N.field.exists_incl y
  convert lim (N.field.incl X) (N.field.incl Y) using 2
  simpa using (congrArg₂ dist (k X) (k Y)).symm

theorem eventually_forall_dist {l : Filter (PrimePlace L)} {S : Set Z} (s : IsCompact S) {B : Z → L.Sub ι} (c : Continuous B) {Y : L.Sub ι}
    (h : ∀ u, Tendsto (fun x : PrimePlace L => dist (val x.2 (B u)) (val x.2 Y)) l (𝓝 (dist (B u) Y))) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ x in l, ∀ u ∈ S, dist (B u) Y < dist (val x.2 (B u)) (val x.2 Y) + ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨t, -, cover⟩ := s.elim_nhds_subcover _ fun u _ => Metric.tendsto_nhds.1 (c.tendsto u) _ p
  filter_upwards [t.eventually_all.2 fun u _ => (h u).eventually_const_lt (sub_lt_self _ p)] with x k u m
  obtain ⟨z, m, near : dist (B u) (B z) < ε / 3⟩ := mem_iUnion₂.1 (cover m)
  linarith [k z m, dist_triangle (B u) (B z) Y, dist_triangle_left (val x.2 (B z)) (val x.2 Y) (val x.2 (B u)), (val x.2).dist_le (B u) (B z)]

theorem exists_near_one {B : Z → L.Sub ι} (c : Continuous B) (i : Function.Injective B) {V : Set Z} (n : V ∈ 𝓝 1) :
    ∃ δ > 0, ∀ g, Z.pos g = 0 → dist (B g) (B 1) < δ → g ∈ V := by
  obtain ⟨δ, d, h⟩ := (Z.isCompact_ker.diff (isOpen_interior (s := V))).exists_forall_le' (c.dist (continuous_const (y := B 1))).continuousOn
    fun g m => dist_pos.2 (i.ne fun e => m.2 (e ▸ mem_interior_iff_mem_nhds.2 n))
  exact ⟨δ, d, fun g p l => interior_subset (by_contra fun n => (h g ⟨p, n⟩).not_gt l)⟩

end GaussianFoundations.Integers
