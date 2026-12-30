import Gln.GaussianModel.Ramanujan.Variety.Smooth.PerfectSheaves
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family

noncomputable section
namespace RamanujanBound.Variety
open RegularLocal

section
variable {k : Type} [CommRing k] {X : Variety k} {I J : Ideal X.A} {M : Type} [AddCommGroup M] [Module X.A M] {x y : X.Point}

theorem RegularAlong.projDimLE_of_height (h : X.RegularAlong I) {n : ℕ} (d : ∀ x ∈ X.zeros I, x.ideal.height ≤ n) : X.ProjDimLE (X.zeros I) M n :=
  fun x hx =>
  have := h x hx
  hasProjectiveDimensionLE ((IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal x.Ring).trans_le (WithBot.coe_le_coe.2 (d x hx))) _

theorem RegularAlong.perfect [IsNoetherianRing X.A] [Module.Finite X.A M] (h : X.RegularAlong I) (s : X.supp M ⊆ X.zeros I) : X.Perfect M :=
  perfect_of_forall fun x hx => ⟨embeddingDimension x.Ring, by rintro x rfl; have := h x (s hx); exact hasProjectiveDimensionLE (dim_eq _).le _⟩

theorem RegularAlong.exists_projDimLE [FiniteRingKrullDim X.A] (h : X.RegularAlong I) :
    ∃ n, ∀ (M : Type) [AddCommGroup M] [Module X.A M], X.ProjDimLE (X.zeros I) M n :=
  ⟨(LTSeries.longestOf (PrimeSpectrum X.A)).length, fun _ _ _ => h.projDimLE_of_height fun x _ => WithBot.coe_le_coe.1 <|
    (Ideal.height_le_ringKrullDim_of_ne_top x.isPrime.ne_top).trans Order.krullDim_eq_length_of_finiteDimensionalOrder.le⟩

theorem Point.regular_of_le (h : IsRegularLocalRing y.Ring) (l : x ≤ y) : IsRegularLocalRing x.Ring := atPrime_of_le h l

theorem RegularAlong.mono (h : X.RegularAlong I) (l : X.zeros J ⊆ X.zeros I) : X.RegularAlong J := fun x hx => h x (l hx)

theorem RegularAlong.isDomain (h : X.RegularAlong I) (hy : y ∈ X.zeros I) (l : x ≤ y) : IsDomain x.Ring :=
  have := Point.regular_of_le (h y hy) l
  RegularLocal.isDomain _

private theorem ker_le (l : x ≤ y) : RingHom.ker (algebraMap X.A y.Ring) ≤ x.ideal := fun a ha => by
  obtain ⟨b, e⟩ := (IsLocalization.map_eq_zero_iff y.ideal.primeCompl y.Ring a).1 ha
  exact (x.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left fun m => b.2 (l m)

theorem RegularAlong.exists_least (h : X.RegularAlong I) (hy : y ∈ X.zeros I) : ∃ x, IsLeast (Set.Iic y) x :=
  have := h.isDomain hy le_rfl
  have := RingHom.ker_isPrime (algebraMap X.A y.Ring)
  ⟨.of (RingHom.ker (algebraMap X.A y.Ring)) fun l => y.relevant (l.trans (ker_le le_rfl)), core_le.trans (ker_le le_rfl),
    fun _ l => core_le.trans (ker_le l)⟩

theorem RegularAlong.isLeast_of_mem_associatedPoints (h : X.RegularAlong I) (hy : y ∈ X.zeros I) (hx : x ∈ X.ass X.A) (l : x ≤ y) : IsLeast (Set.Iic y) x := by
  have := h.isDomain hy le_rfl
  obtain ⟨-, m, e⟩ := hx
  refine ⟨l, fun z hz a ha => ker_le hz ?_⟩
  obtain ⟨n, hn⟩ := e.le ha
  have : a ^ n * m = 0 := by simpa using hn
  refine (RingHom.ker_isPrime _).mem_of_pow_mem n (((RingHom.ker_isPrime _).mem_or_mem_of_mul_eq_zero this).resolve_right fun m0 => ?_)
  obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff y.ideal.primeCompl y.Ring m).1 m0
  exact b.2 (l (e.ge (Ideal.le_radical (by simpa))))

theorem RegularAlong.integral [IsNoetherianRing X.A] [ConnectedSpace X.Point] (h : X.RegularAlong ⊥) : X.Integral :=
  .of_connected fun x => h.isDomain (y := x) (X.mem_zeros.2 bot_le) le_rfl

variable {k' : Type} [CommRing k'] {Y : Variety k'}

theorem RegularAlong.comap [X.Homog I] (h : X.RegularAlong I) (f : Map Y X) (e : ∀ y, Nonempty ((f.pt y).Ring ≃+* y.Ring)) :
    Y.RegularAlong (I.map f.ring) := fun y hy =>
  have := h (f.pt y) (f.le_pt.2 hy)
  .of_ringEquiv (e y).some

theorem Point.exists_params [IsRegularLocalRing x.Ring] [X.Homog J] (q : IsRegularLocalRing (x.Ring ⧸ J.map (algebraMap X.A x.Ring))) :
    ∃ l, x.Equations J l ∧ Params (l.map fun s => algebraMap X.A x.Ring s.val) ∧
      .ofList (l.map fun s => algebraMap X.A x.Ring s.val) = J.map (algebraMap X.A x.Ring) := by
  obtain ⟨l, p, e⟩ := RegularLocal.exists_params (J := J.map (algebraMap X.A x.Ring)) (fun s : {s : X.Form // s.val ∈ J} => algebraMap X.A _ s.1.val) <|
    le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun s => Ideal.mem_map_of_mem _ s.2))
      (Ideal.map_le_iff_le_comap.2 (le_of_forms fun s hs => Ideal.subset_span ⟨⟨s, hs⟩, rfl⟩))
  refine ⟨l.map Subtype.val, ⟨List.forall_mem_map.2 fun s _ => s.2, (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff x.Ring x.Ring _).1 ?_,
    fun a ha => (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring _ a).1 ?_⟩, by rwa [List.map_map], by rwa [List.map_map]⟩
  · rw [List.map_map, List.map_map]; exact p.isWeaklyRegular
  · rw [Ideal.map_ofList, List.map_map, List.map_map]; exact e.ge (Ideal.mem_map_of_mem _ ha)

theorem Point.exists_equations (h : IsRegularLocalRing x.Ring) : ∃ l, x.Equations x.ideal l ∧ l.length = x.ideal.height := by
  obtain ⟨l, q, p, e⟩ := x.exists_params (J := x.ideal) (by rw [Localization.AtPrime.map_eq_maximalIdeal]; infer_instance)
  have := p.length (e.trans Localization.AtPrime.map_eq_maximalIdeal)
  rw [List.length_map, IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal x.Ring] at this
  exact ⟨l, q, WithBot.coe_injective this⟩

theorem regular_cut_iff [X.Homog J] (z : (X.cut J).Point) (e : x.ideal = z.ideal.comap (Ideal.Quotient.mk J)) :
    IsRegularLocalRing z.Ring ↔ IsRegularLocalRing (x.Ring ⧸ J.map (algebraMap X.A x.Ring)) :=
  @atPrime_quotient_iff X.A _ J x.ideal z.ideal _ z.isPrime e

theorem RegularAlong.isLocalCompleteIntersection_of_regularAlong [X.Homog J] (h : X.RegularAlong J) (h' : (X.cut J).RegularAlong ⊥) : X.IsLocalCompleteIntersection J := fun x hx => by
  have := h x hx
  have e : x.ideal = (x.ideal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := (Ideal.comap_map_mk hx).symm
  have : (x.ideal.map (X.cutMap J).ring).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hx
  let z : (X.cut J).Point := ⟨x.ideal.map (X.cutMap J).ring, fun l => x.relevant ((Ideal.map_le_iff_le_comap.1 l).trans e.ge)⟩
  exact (x.exists_params ((regular_cut_iff z e).1 (h' z ((mem_zeros _).2 bot_le)))).imp fun _ h => h.1

theorem Point.isWeaklyRegular_of_height (h : IsRegularLocalRing x.Ring) {l : List X.Form} (m : ∀ s ∈ l, s.val ∈ x.ideal)
    (c : ∀ y ≤ x, (∀ s ∈ l, s.val ∈ y.ideal) → l.length ≤ y.ideal.height) : RingTheory.Sequence.IsWeaklyRegular x.Ring (l.map Form.val) :=
  isWeaklyRegular_atPrime (List.forall_mem_map.2 m) fun Q _ le hQ => by
    rw [List.length_map]
    exact (c (.of Q fun i => x.relevant (i.trans le)) (core_le.trans le) fun s hs => (mem_core s.mem).2 (hQ _ (List.mem_map_of_mem hs))).trans
      (Ideal.height_mono core_le)

theorem RegularAlong.regularSeq {l : List X.Form} (h : X.RegularAlong (.ofList (l.map Form.val)))
    (c : ∀ x ∈ X.zeros (.ofList (l.map Form.val)), l.length ≤ x.ideal.height) : X.RegularSeq X.A (l.map Form.val) := fun x hx =>
  x.isWeaklyRegular_of_height (h x hx) (List.forall_mem_map.1 (ofList_le.1 hx)) fun y _ hy => c y (ofList_le.2 (List.forall_mem_map.2 hy))

theorem Map.flatOn_of_height [IsNoetherianRing X.A] (f : Map Y X) {S : Set Y.Point} (hY : ∀ y ∈ S, IsRegularLocalRing y.Ring)
    (hX : ∀ y ∈ S, IsRegularLocalRing (f.pt y).Ring) (d : ∀ y ∈ S, ∀ z ≤ y, f.pt z = f.pt y → (f.pt z).ideal.height ≤ z.ideal.height) :
    f.FlatOn S := f.flatOn_of_isWeaklyRegular (fun y hy => (hY y hy).toIsNoetherian) fun y hy => by
  obtain ⟨l, q, n⟩ := Point.exists_equations (hX y hy)
  have := y.isWeaklyRegular_of_height (hY y hy) (l := l.map f.form) (List.forall_mem_map.2 fun s hs => (f.mem_pt s.mem).1 (q.mem s hs))
    fun z le hz => by
      have e : f.pt z = f.pt y := le_antisymm (f.pt_mono le) fun a ha => by
        obtain ⟨b, hb, m⟩ := q.span a ha
        refine ((f.pt z).isPrime.mem_or_mem (ofList_le.2 ?_ m)).resolve_left fun m => hb (f.pt_mono le m)
        exact List.forall_mem_map.2 fun s hs => (f.mem_pt s.mem).2 (hz _ (List.mem_map_of_mem hs))
      rw [List.length_map, n, ← e]
      exact d y hy z le e
  exact ⟨l, q, by rwa [List.map_map] at this ⊢⟩

end

variable {k : Type} [Field k] {X : Variety k} {I : Ideal X.A}

theorem SmoothAlong.regular [Algebra.EssFiniteType k X.A] (h : X.SmoothAlong I) : X.RegularAlong I := fun x hx =>
  have := h x hx
  of_formallySmooth k

theorem RegularAlong.smooth [Algebra.EssFiniteType k X.A] [PerfectField k] (h : X.RegularAlong I) : X.SmoothAlong I := fun x hx =>
  have := h x hx
  formallySmooth k

variable [X.Projective]

theorem RegularAlong.projDimLE (h : X.RegularAlong I) (M : Type) [AddCommGroup M] [Module X.A M] : X.ProjDimLE (X.zeros I) M X.dim :=
  h.projDimLE_of_height fun y _ => by
    obtain ⟨x, -, e⟩ := y.exists_height_eq
    exact e.trans_le (Nat.cast_le.2 ((Nat.sub_le ..).trans x.dim_le))

variable [X.Integral]

theorem RegularAlong.regularSeq_of_dim {l : List X.Form} (h : X.RegularAlong (.ofList (l.map Form.val)))
    (c : ∀ x ∈ X.zeros (.ofList (l.map Form.val)), x.dim + l.length ≤ X.dim) : X.RegularSeq X.A (l.map Form.val) :=
  h.regularSeq fun x hx => (Nat.cast_le.2 (Nat.le_sub_of_add_le' (c x hx))).trans x.height_eq.ge

theorem RegularAlong.flatAt {ι : Type} [Fintype ι] {F : X.Family ι} {c : ι → k} (h : X.RegularAlong (F.ideal c))
    (d : ∀ x ∈ X.zeros (F.ideal c), x.dim + Fintype.card ι ≤ X.dim) : F.FlatAt X.A c := fun l n m => by
  have s : X.zeros (.ofList ((l.map (F.form c)).map Form.val)) ⊆ X.zeros (F.ideal c) := fun _ =>
    (Ideal.span_mono (Set.range_subset_iff.2 fun i => List.mem_map_of_mem (List.mem_map_of_mem (m i)))).trans
  have := (h.mono s).regularSeq_of_dim fun x hx => le_trans (by simpa using n.length_le_card) (d x (s hx))
  rwa [List.map_map] at this

theorem RegularAlong.flatOn {k' : Type} [Field k'] {Y : Variety k'} [Y.Projective] [Y.Integral] (h : X.RegularAlong I) (f : Map X Y)
    (hY : ∀ x ∈ X.zeros I, IsRegularLocalRing (f.pt x).Ring)
    (d : ∀ x ∈ X.zeros I, ∀ z ≤ x, f.pt z = f.pt x → z.dim + Y.dim ≤ (f.pt z).dim + X.dim) : f.FlatOn (X.zeros I) :=
  f.flatOn_of_height h hY fun x hx z l e => by
    have := d x hx z l e
    rw [Point.height_eq, Point.height_eq, Nat.cast_le]
    omega

end RamanujanBound.Variety
