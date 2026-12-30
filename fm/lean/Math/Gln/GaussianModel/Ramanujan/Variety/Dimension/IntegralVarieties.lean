import Gln.GaussianModel.Ramanujan.Variety.Dimension.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.AssociatedPoints
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness
import Gln.GaussianModel.Ramanujan.Variety.Points.Support

noncomputable section
namespace RamanujanBound.Variety
open Function

section
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {x : X.Point} {a : X.A}

theorem Point.torsion_le (x : X.Point) : X.torsion X.A ≤ x.ideal := fun _ m =>
  (mem_torsion_iff_forms.1 m x).elim fun _ h => (x.isPrime.mem_or_mem_of_mul_eq_zero h.2).resolve_left h.1

theorem Integral.of_isDomain [IsDomain X.A] (h : X.irr ≠ ⊥) : X.Integral := ⟨⟨⊥, by simpa⟩, bot_le⟩

theorem Integral.of_prime (x : X.Point) (P : Ideal X.A) [P.IsPrime] (h : P ≤ X.torsion X.A) : X.Integral :=
  ⟨.of P fun l => x.relevant (l.trans (h.trans x.torsion_le)), core_le.trans h⟩

theorem Integral.of_point [IsDomain X.A] (x : X.Point) : X.Integral := .of_prime x ⊥ bot_le

instance (x : X.Point) : (X.cut x.ideal).Integral :=
  have : IsDomain (X.cut x.ideal).A := Ideal.Quotient.isDomain _
  .of_isDomain fun h => x.relevant (((Ideal.map_eq_bot_iff_le_ker _).1 h).trans Ideal.mk_ker.le)

theorem Point.notMem_supp_of_reduced (h : ∀ y, x ≤ y) {y : X.Point} (r : IsReduced y.Ring) : y ∉ X.supp x.ideal := by
  refine notMem_supp.2 fun a => ?_
  obtain ⟨s, m, n⟩ := y.exists_form
  have : IsNilpotent (a * s.val) := (zeros_subset_iff (I := ⊥)).1 (fun y _ => h y) (Ideal.mul_mem_mul a.2 m)
  obtain ⟨b, e⟩ := (IsLocalization.map_eq_zero_iff y.ideal.primeCompl _ _).1 (this.map (algebraMap X.A y.Ring)).eq_zero
  exact ⟨_, y.isPrime.mul_notMem b.2 n, Subtype.ext (show b * s.val * a = 0 by linear_combination e)⟩

theorem Integral.of_reduced (h : ∀ y, x ≤ y) (r : ∀ y : X.Point, IsReduced y.Ring) : X.Integral :=
  ⟨x, null_submodule.1 ((X.O.sub x.ideal).null_iff.2 (Set.eq_empty_of_forall_notMem fun y => Point.notMem_supp_of_reduced h (r y)))⟩

theorem Integral.of_associatedPoint [IsNoetherianRing X.A] (h : X.ass X.A ⊆ {x}) (r : IsReduced x.Ring) : X.Integral := by
  refine ⟨x, null_submodule.1 ((X.O.sub x.ideal).null_iff.2 (Set.eq_empty_of_forall_notMem fun y m => ?_))⟩
  obtain ⟨z, m, -⟩ := (X.O.sub x.ideal).exists_associatedPoint_le m
  obtain rfl : z = x := h (associatedPoints_subset_of_injective _ x.ideal.injective_subtype m)
  refine Point.notMem_supp_of_reduced (fun y => ?_) r (associatedPoints_subset_supp m)
  obtain ⟨w, m, l⟩ := X.O.exists_associatedPoint_le (supp_ring.ge (Set.mem_univ y))
  exact (h m).ge.trans l

theorem Integral.of_connected [IsNoetherianRing X.A] [ConnectedSpace X.Point] (h : ∀ x : X.Point, IsDomain x.Ring) : X.Integral := by
  obtain ⟨x, -, hx⟩ := exists_minimal_le isClosed_univ (Set.mem_univ (Classical.arbitrary X.Point))
  have key {y z} (a : x ≤ z) (b : y ≤ z) : x ≤ y := by
    have := RingHom.ker_isPrime (algebraMap X.A z.Ring)
    have l {y} (b : y ≤ z) : RingHom.ker (algebraMap X.A z.Ring) ≤ y.ideal := fun c m => by
      obtain ⟨d, e⟩ := (IsLocalization.map_eq_zero_iff z.ideal.primeCompl _ _).1 m
      exact (y.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left fun m => d.2 (b m)
    exact le_trans (α := Ideal X.A) (hx.2 (y := .of _ fun c => x.relevant (c.trans (l a))) trivial (core_le.trans (l a))) (core_le.trans (l b))
  obtain ⟨t, e⟩ := exists_finset_generic (X := X) isClosed_univ
  have : IsClosed (Set.Ici x)ᶜ := by
    convert (t.finite_toSet.sep (¬ x ≤ ·)).isClosed_biUnion fun y _ => isClosed_Ici (a := y)
    refine Set.ext fun z => .trans ?_ Set.mem_iUnion₂.symm
    exact ⟨fun n => ((e z).1 trivial).imp fun y h => ⟨⟨h.1, fun l => n (l.trans h.2)⟩, h.2⟩, fun ⟨y, m, b⟩ a => m.2 (key a b)⟩
  exact .of_reduced (Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨isClosed_Ici, isClosed_compl_iff.1 this⟩ Set.nonempty_Ici)) fun _ => inferInstance

variable (X) [X.Integral]

def generic : X.Point := Integral.out.choose

theorem generic_ideal : X.generic.ideal = X.torsion X.A := le_antisymm Integral.out.choose_spec X.generic.torsion_le

variable {X} in
@[simp] theorem generic_le (x : X.Point) : X.generic ≤ x := X.generic_ideal.trans_le x.torsion_le

variable {X} in
theorem mem_generic_iff (x : X.Point) : a ∈ X.generic.ideal ↔ ∃ b ∉ x.ideal, b * a = 0 :=
  ⟨fun h => (mem_torsion_iff_forms.1 (X.generic_ideal.le h) x).elim fun _ h => ⟨_, h⟩,
    fun ⟨_, n, e⟩ => (X.generic.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left fun m => n (generic_le x m)⟩

theorem associatedPoints_ring [IsNoetherianRing X.A] : X.ass X.A = {X.generic} := by
  obtain ⟨w, m, -⟩ := X.O.exists_associatedPoint_le (supp_ring.ge (Set.mem_univ X.generic))
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨w, m⟩, fun x m => (generic_le x).antisymm' fun a h => ?_⟩
  obtain ⟨_, b, -, e⟩ := X.O.mem_associatedPoints_iff_homogeneous.1 m
  exact (X.generic.isPrime.mem_or_mem_of_mul_eq_zero ((e a).2 h)).resolve_right fun m => ((mem_generic_iff x).1 m).elim fun c h => h.1 ((e c).1 h.2)

theorem generic_eq_bot [IsDomain X.A] : X.generic.ideal = ⊥ := eq_bot_iff.2 fun _ h =>
  ((mem_generic_iff X.generic).1 h).elim fun _ h => (mul_eq_zero.1 h.2).resolve_left fun e => h.1 (e ▸ zero_mem _)

instance : Nonempty X.Point := ⟨X.generic⟩
instance : Ideal.IsPrime (X.torsion X.A) := X.generic_ideal ▸ X.generic.isPrime
instance : IrreducibleSpace X.Point := (irreducibleSpace_def _).2 <| by
  convert (isIrreducible_singleton (x := X.generic)).closure
  ext; simp [Point.closure_singleton]

instance (x : X.Point) : IsDomain x.Ring := by
  have := IsLocalization.isPrime_of_isPrime_disjoint x.ideal.primeCompl x.Ring _ X.generic.isPrime (Set.disjoint_left.2 fun _ n m => n (generic_le x m))
  rw [(Ideal.map_eq_bot_iff_le_ker _).2 fun a m => (IsLocalization.map_eq_zero_iff x.ideal.primeCompl _ _).2 (by simpa using (mem_generic_iff x).1 m)] at this
  exact .of_bot_isPrime _

variable {X}

theorem generic_mem {U : Set X.Point} (hU : IsOpen U) (h : x ∈ U) : X.generic ∈ U := Point.mem_of_isOpen hU h (generic_le x)

theorem injOn_smul_of_generic (h : a ∉ X.generic.ideal) {S : Set X.Point} : X.InjOn S (LinearMap.lsmul X.A X.A a) :=
  injOn_iff.2 fun x _ _ e => (mem_generic_iff x).1 ((X.generic.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left h)

theorem Map.pt_generic [Y.Integral] (f : Map Y X) (h : Surjective f.pt) : f.pt Y.generic = X.generic :=
  (h X.generic).elim fun y e => (generic_le _).antisymm' ((f.pt_mono (generic_le y)).trans e.le)

omit [X.Integral] in
@[simp] theorem pt_generic_cut (x : X.Point) : (X.cutMap x.ideal).pt (X.cut x.ideal).generic = x := Point.ext_forms fun s => by
  have : IsDomain (X.cut x.ideal).A := Ideal.Quotient.isDomain _
  rw [Map.mem_pt _ s.mem, generic_eq_bot]
  exact Ideal.Quotient.eq_zero_iff_mem

end

variable {k : Type} [Field k] {X : Variety k} [X.Projective] [X.Integral] {x : X.Point}

@[simp] theorem dim_generic : X.generic.dim = X.dim := X.generic.dim_le.antisymm (dim_le_iff.2 fun x => Point.dim_anti (generic_le x))
theorem Point.dim_lt_of_ne (h : x ≠ X.generic) : x.dim < X.dim := (dim_lt ((generic_le x).lt_of_ne' h)).trans_eq dim_generic

theorem Point.height_eq (x : X.Point) : x.ideal.height = (X.dim - x.dim : ℕ) := by
  obtain ⟨y, -, e⟩ := x.exists_height_eq
  exact (e.trans_le (Nat.cast_le.2 (Nat.sub_le_sub_right y.dim_le _))).antisymm (dim_generic (X := X) ▸ le_height (generic_le x))

end RamanujanBound.Variety
