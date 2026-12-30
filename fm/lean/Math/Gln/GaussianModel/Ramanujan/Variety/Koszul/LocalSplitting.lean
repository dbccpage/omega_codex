import Gln.GaussianModel.Ramanujan.Variety.Koszul.FiniteModuleProducts
import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.LocalSplitting
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn

namespace RamanujanBound.Variety.Mod
open CategoryTheory

section
variable {k : Type} [CommRing k] {X : Variety k} {M N : X.Mod} {c : X.Form}

theorem exists_section (h : c.val ∈ stable X.A M) {p : N ⟶ M} (hp : Function.Surjective p.hom) :
    ∃ u : M ⟶ N.twist c.deg, ∀ m, p (u m) = c.val • m := by
  obtain ⟨u, hu⟩ := exists_section_of_stable h hp
  obtain ⟨v, hv, e⟩ := Stable.exists_part_lift p (e := c.deg) (φ := LinearMap.lsmul X.A M c.val) (fun _ _ => (M.mul c).map_mem) u hu
  exact ⟨⟨v, hv _ _⟩, e⟩

theorem flatOn_of_stable {a : X.A} (h : a ∈ stable X.A M) : X.FlatOn {x | a ∉ x.ideal} M :=
  have ⟨u, hu⟩ := h
  flatOn_of_flat.of_retract u _ (fun _ => id) hu

theorem map_mem_spanDeg (f : M ⟶ N) {B : Set X.G} {m : M} (h : m ∈ M.spanDeg B) : f m ∈ N.spanDeg B :=
  (spanDeg_le (S := (N.spanDeg B).comap f.hom)).2 (fun _ hb _ hm => mem_spanDeg (f.map_mem hm) hb) h

theorem spanDeg_sub (B : Set X.G) : (M.sub (M.spanDeg B)).spanDeg B = ⊤ := Submodule.span_span_coe_preimage

end

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {h : X.G} (hh : X.Polarises h)
include hh

theorem exists_mem_stable {x : X.Point} {D : ℕ} (hx : IsMax x) [IsRegularLocalRing x.Ring] (hD : ringKrullDim x.Ring = D) (g g' : X.G) (B : Finset X.G) :
    ∃ c : X.Form, c.val ∉ x.ideal ∧ ∀ M : X.Mod, M.Regular h g → M.Deep D h g' → M.spanDeg B = ⊤ → c.val ∈ stable X.A M := by
  classical
  by_contra! H
  choose M reg deep gen bad using fun c : {c : X.Form // c.val ∉ x.ideal} => H c c.2
  obtain ⟨c, nc, u, hu⟩ := Stable.exists_stable (M := sum M) hx hD hh (fun n => good_sum.2 (reg · n)) (deep_sum deep) (B := B) <|
    Submodule.eq_top_iff'.2 fun m => DirectSum.induction_on m (zero_mem _)
      (fun c _ => map_mem_spanDeg (sumIncl M c) ((gen c).ge trivial)) fun _ _ => add_mem
  exact bad ⟨c, nc⟩ (mem_stable (u ∘ₗ (sumIncl M ⟨c, nc⟩).hom) ((sumProj M ⟨c, nc⟩).hom ∘ₗ Finsupp.linearCombination X.A id) fun m =>
    (congrArg (sumProj M _).hom (hu _)).trans ((map_smul ..).trans (congrArg (c.val • ·) (DirectSum.of_eq_same (β := fun c => M c) _ m))))

variable [X.Integral] {Z : Set X.Point} (hZ : IsClosed Z) (reg : ∀ x ∈ Z, IsRegularLocalRing x.Ring)
include hZ reg

theorem exists_le_stable (g g' : X.G) {B : Set X.G} (hB : B.Finite) : ∃ (J : Ideal X.A) (_ : X.Homog J), Disjoint (X.zeros J) Z ∧
    ∀ M : X.Mod, M.Regular h g → M.Deep X.dim h g' → M.spanDeg B = ⊤ → J ≤ stable X.A M := by
  lift B to Finset X.G using hB
  obtain ⟨J, le, hJ, -, d⟩ := exists_ideal_of_closed hZ
    (J := ⨅ (M : X.Mod) (_ : M.Regular h g) (_ : M.Deep X.dim h g') (_ : M.spanDeg B = ⊤), stable X.A M) fun x hx => by
      obtain ⟨y, l, hy⟩ := x.exists_isMax
      have := reg y (Point.mem_of_isClosed hZ hx l)
      obtain ⟨c, nc, H⟩ := exists_mem_stable hh (D := X.dim) hy (by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height y.ideal, y.height_eq]; simp [Point.dim, Order.coheight_eq_zero.2 hy]) g g' B
      exact ⟨c, fun m => nc (l m), by simpa only [Ideal.mem_iInf] using H⟩
  exact ⟨J, hJ, d.symm, by simpa only [le_iInf_iff] using le⟩

theorem eventually_stable (hg : X.Generated h) (g g' : X.G) : ∀ᶠ r : ℕ in .atTop, ∃ (J : Ideal X.A) (_ : X.Homog J), Disjoint (X.zeros J) Z ∧
    ∀ M : X.Mod, M.Regular h g → M.Deep X.dim h g' → X.Null (M ⧸ M.spanDeg {g + r • h}) ∧
      (∀ n ≥ r, ∀ m ∈ M.deg (g + n • h), m ∈ M.spanDeg {g + r • h}) ∧ J ≤ stable X.A (M.spanDeg {g + r • h}) := by
  filter_upwards [eventually_cover hh hg g] with r ⟨_, H⟩
  obtain ⟨J, hJ, d, le⟩ := exists_le_stable hh hZ reg (g + r • h) g' (Set.finite_singleton (g + r • h))
  refine ⟨J, hJ, d, fun M hM deep => ?_⟩
  obtain ⟨null, mem, -⟩ := H M hM
  exact ⟨null, mem, le (M.sub _) (fun n => (hM.add r n).sub_of_null null fun m hm => mem _ (r.le_add_right n) m (M.mem_of_eq hm (by module)))
    ((deep_congr (M.incl _) (.mk (.of_injective Subtype.val_injective) (.of_null (by rwa [incl_hom, Submodule.range_subtype])))).2 deep) (spanDeg_sub _)⟩

theorem exists_split (hg : X.Generated h) (g g' : X.G) : ∃ (r : ℕ) (J : Ideal X.A) (_ : X.Homog J), Disjoint (X.zeros J) Z ∧
    ∀ M : X.Mod, M.Regular h g → M.Deep X.dim h g' → X.Null (M ⧸ M.spanDeg {g + r • h}) ∧
      (∀ n ≥ r, ∀ m ∈ M.deg (g + n • h), m ∈ M.spanDeg {g + r • h}) ∧ ∀ c : X.Form, c.val ∈ J →
      ∃ (ι : Type) (v : X.free (fun _ : ι => -(g + r • h)) ⟶ M)
        (u : M.sub (M.spanDeg {g + r • h}) ⟶ (X.free fun _ : ι => -(g + r • h)).twist c.deg), ∀ m, v (u m) = c.val • m.1 := by
  obtain ⟨r, J, hJ, d, H⟩ := (eventually_stable hh hZ reg hg g g').exists
  refine ⟨r, J, hJ, d, fun M hM deep => (H M hM deep).imp_right (.imp_right fun le c hc => ?_)⟩
  obtain ⟨u, hu⟩ := exists_section (M := M.sub (M.spanDeg {g + r • h})) (le hc) (p := lift (M.coverDeg (g + r • h)) _ fun m => range_coverDeg.le ⟨m, rfl⟩)
    fun m => (range_coverDeg.ge m.2).imp fun _ => Subtype.ext
  exact ⟨_, M.coverDeg _, u, fun m => congrArg Subtype.val (hu m)⟩

theorem Deep.flatOn {M : X.Mod} {g g' : X.G} (d : M.Deep X.dim h g') (r : M.Regular h g) : X.FlatOn Z M := by
  obtain ⟨m, hg, hm⟩ := (hh.ample.generated.and (Filter.eventually_ne_atTop 0)).exists
  obtain ⟨n, J, _, dis, H⟩ := (eventually_stable (hh.nsmul hm) hZ reg hg g g').exists
  obtain ⟨null, -, le⟩ := H M (r.nsmul m) (d.nsmul m)
  refine (IsoOn.mk (f := (M.spanDeg {g + n • m • h}).subtype) (.of_injective Subtype.val_injective)
    (.of_null (by rwa [Submodule.range_subtype]))).flatOn_iff.1 fun x hx => ?_
  obtain ⟨a, ha, nx⟩ := Set.not_subset.1 (Set.disjoint_right.1 dis hx)
  exact flatOn_of_stable (M := M.sub _) (le ha) x nx

end RamanujanBound.Variety.Mod
