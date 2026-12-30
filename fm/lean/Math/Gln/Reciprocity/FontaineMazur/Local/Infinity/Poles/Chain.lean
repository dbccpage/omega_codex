import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.IntermediateSubgroup

noncomputable section

open Real Filter MeasureTheory NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (IsGoodFrobenius)
open FontaineMazurTheory.Traces (Points logRange)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Rep T B ι} {bad : Finset ℕ}

variable {I : Type} {S : Scale I}

section General

variable {P : I → Points} {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] {A U M : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (U i)] [∀ i, Finite (U i)] [∀ i, AddCommGroup (M i)] [∀ i, Finite (M i)] [S.Moderate A] [S.Moderate U] [S.Moderate M]
  {Y Z : ∀ i, (P i).Point (M i)}

abbrev part (E : Elements S β) (g : ∀ i, (P i).Point (A i × M i)) : AddSubgroup (E.El M) := (E.group g).comap (E.map fun _ => .inr _ _)

theorem dim_part_inf {g : ∀ i, (P i).Point (A i × M i)} (h : S.IsSharp g) (k : S.IsCrudeSubgroup₂ Y) (E : Elements S β) :
    (E.value fun i => (β i).pair (g i) ((P i).sum 0 (Y i))) = E.dim (part E g ⊓ E.group Y) := by
  have := h.1
  rw [← h.dim_inf, E.group_sum, E.group_zero]
  refine (E.dim_eq_of_bijOn _ _ (E.map fun _ => .inr _ _) (by simp) (by simp) (E.forall_pair.2 fun x y m => ⟨y, ?_⟩)).symm
  obtain rfl : x = 0 := by simpa using m.2.1
  simpa using m

theorem dim_add_le (E : Elements S β) (f : E.El A →+ E.El M) [E.IsDefHom f] (a : AddSubgroup (E.El A)) (X Y Z : AddSubgroup (E.El M))
    [E.IsDef a] [E.IsDef X] [E.IsDef Y] [E.IsDef Z] (le : Z ≤ Y) (maps : ∀ x ∈ a, f x ∈ X ⊓ Y) :
    E.dim (X ⊓ Z) + E.dim a ≤ E.dim (X ⊓ Y) + E.dim (Z.comap f) := by
  linarith [E.dim_comap Z f, E.dim_map_add a f, E.dim_sup_add_dim_inf (a.map f) (X ⊓ Z), E.dim_mono (inf_le_right : a ⊓ f.ker ≤ _),
    E.dim_mono (inf_le_inf (a.map_le_range f) (inf_le_right : X ⊓ Z ≤ _)),
    E.dim_mono (X := a.map f ⊔ X ⊓ Z) (X' := X ⊓ Y) (sup_le (AddSubgroup.map_le_iff_le_comap.2 maps) (inf_le_inf_left X le))]

theorem maps_of_generic {c : ∀ i, (P i).Point (A i)} (h : S.IsSharp c) (k : S.IsCrudeSubgroup₂ Y) (f : ∀ i, A i →+ M i)
    (maps : ∀ E : Generic S P, ∀ x ∈ E.group c, E.map f x ∈ E.group Y) (E : Elements S β) : ∀ x ∈ E.group c, E.map f x ∈ E.group Y := by
  have sharp := (isMeet_graphOn (isAlmostHom f) h).sharp
  rw [← E.almostHomMap_hom_eq_map, ← graphOn_le_iff (isAlmostHom f) h k]
  refine Sharp.group_le sharp inferInstance ?_ E
  simpa using Sharp.small_of_group_le (β := fun i => (P i).innerPairing) sharp (isCrudeSubgroup_neg.sum k) fun E =>
    (graphOn_le_iff (isAlmostHom f) h k E).2 (by rw [E.almostHomMap_hom_eq_map]; exact maps E)

def glued (P : Points) {A U M : Type} [Finite A] [Nonempty A] [Finite U] [Nonempty U] [AddCommGroup M] [Finite M] (θ : A × U → M)
    (c : P.Point (A × U)) (Z : P.Point M) : P.Point ((A × U) × M) := graphOn P θ c ∔ P.sum (P.sum (P.neg A) 0) Z

variable {θ : ∀ i, A i × U i → M i} {c : ∀ i, (P i).Point (A i × U i)}

variable (S θ c Z) in
structure Glues : Prop where
  hom : S.IsAlmostHom θ
  left : S.IsSharp c
  right : S.IsSharp Z
  miss : S.Small fun i => ⟪(P i).sum ((P i).neg _) 0, c i⟫

namespace Glues

variable (h : Glues S Z θ c)
include h

theorem inf_eq_bot (E : Generic S P) :
    (E.group fun i => graphOn (P i) (θ i) (c i)) ⊓ (E.group fun i => (P i).sum ((P i).sum ((P i).neg (A i)) 0) (Z i)) = ⊥ := by
  have := h.left.1; have := h.right.1
  have miss := (E.dim_nonpos_iff _).1 ((value_inner (sharp_sum sharp_neg sharp_zero) h.left.1 E).ge.trans (E.value_nonpos h.miss))
  refine eq_bot_iff.2 <| E.forall_pair.2 fun x y m => ?_
  rw [AddSubgroup.mem_inf, mem_graphOn h.hom h.left, E.group_sum, E.mem_prod, E.fst_pair] at m
  obtain rfl : x = 0 := miss.le ⟨m.2.1, m.1.1⟩
  simp [← m.1.2]

theorem join : IsJoin S (fun i => graphOn (P i) (θ i) (c i)) (fun i => (P i).sum ((P i).sum ((P i).neg (A i)) 0) (Z i))
    fun i => glued (P i) (θ i) (c i) (Z i) :=
  isJoin (isMeet_graphOn h.hom h.left).sharp (sharp_sum (sharp_sum sharp_neg sharp_zero) h.right) h.inf_eq_bot

theorem le_part (E : Elements S β) : E.group Z ≤ part E fun i => glued (P i) (θ i) (c i) (Z i) := fun x m =>
  have := h.right.1
  E.group_mono h.join.right (by simpa using m)

theorem mem_part (E : Elements S β) {x} (m : E.pair x 0 ∈ E.group c) :
    E.inducedElementHom (fun i a => θ i (a, 0)) x ∈ part E fun i => glued (P i) (θ i) (c i) (Z i) := by
  have := h.right.1
  have e : E.inducedElementHom θ (E.pair x 0) = E.inducedElementHom (fun i a => θ i (a, 0)) x := by simpa using E.almostHomMap_map h.hom (fun _ => .inl _ _) x
  simpa using sub_mem (E.group_mono h.join.left ((mem_graphOn h.hom h.left E).2 ⟨m, e⟩))
    (E.group_mono h.join.right (x := E.pair (E.pair x 0) 0) (by simp))

theorem part_le {D : I → Type} [∀ i, AddCommGroup (D i)] [∀ i, Finite (D i)] [S.Moderate D] {J : ∀ i, (P i).Point (D i)} (crude : S.IsCrudeSubgroup₂ J)
    (f : ∀ i, M i × U i →+ D i) (graph : ∀ E : Generic S P, ∀ x ∈ E.group c, E.inducedElementHom (fun i a => f i (θ i a, a.2)) x ∈ E.group J)
    (box : ∀ E : Generic S P, ∀ x ∈ E.group Z, E.inducedElementHom (fun i a => f i (a, 0)) x ∈ E.group J) (E : Elements S β) :
    ∀ x ∈ part E fun i => glued (P i) (θ i) (c i) (Z i), E.map (fun i => (f i).comp (.inl _ _)) x ∈ E.group J := fun x m => by
  have := h.right.1; have := (isMeet_graphOn h.hom h.left).sharp.1
  simpa using maps_of_generic h.join.sharp crude (fun i => (f i).comp ((AddMonoidHom.snd _ _).prod ((AddMonoidHom.snd _ _).comp (.fst _ _))))
    (fun E => by
      rw [h.join.group_eq E (h.inf_eq_bot E)]
      refine sup_le (c := (E.group J).comap (E.map _)) (E.forall_pair.2 fun x y m => ?_) (E.forall_pair.2 fun x y m => ?_)
      · obtain ⟨mx, rfl⟩ := (mem_graphOn h.hom h.left E).1 m
        have := graph E x mx
        rw [← E.map_almostHomMap (h.hom.prod isAlmostHom_snd), E.almostHomMap_prod h.hom isAlmostHom_snd] at this
        simpa using this
      · have ⟨e, m⟩ : E.snd x = 0 ∧ y ∈ E.group Z := by simpa using m
        have := box E y m
        rw [← E.map_almostHomMap (isAlmostHom_id.prod isAlmostHom_zero), E.almostHomMap_prod isAlmostHom_id isAlmostHom_zero] at this
        simpa [e] using this) E _ m

end Glues

end General

theorem IsBoundedBelowRealPlaces.depth_pos {𝒱 : Set T.Place} (h : IsBoundedBelowRealPlaces T 𝒱) : 0 < T.depth 𝒱 := by
  have int : Integrable (𝒱.indicator (1 : T.Place → ℝ)) := (integrableOn_const (ENNReal.toReal_pos_iff.1 h.pos).2.ne).integrable_indicator h.measurable
  exact Depth.pos_of_size_pos (T.chart.nonneg int (Set.indicator_nonneg fun _ _ => zero_le_one))
    (h.pos.trans_eq ((T.chart.size_eq int).trans (integral_indicator_one h.measurable)).symm)

variable [Registers G] [Nonempty ι] {n N : I → ℕ} {r r' l l' u : I → ℝ} [len : IsLength S n] [IsLength S N]

theorem Settings.step (F : Settings V bad) (pole : HasPole V bad) {𝒱 : Set T.Place} (band : IsBoundedBelowRealPlaces T 𝒱) (𝔞 : Ideals G T.primes)
    (room : ∀ i, HasRoom V (n i) (N i) (r i)) (room' : ∀ i, HasRoom V (n i) (N i) (r' i)) (l0 : ∀ i, 0 ≤ l i) (ll : ∀ i, l i ≤ l' i)
    (ln : ∀ i, l' i ≤ n i * log 2) (eq : ∀ i, r' i + l' i = r i + l i) {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [S.Moderate A]
    {g : ∀ i, G.points.Point (A i × Reg ι (Res B (N i)) 1)} (sharp : S.IsSharp (P := fun _ => G.points) g)
    (collapse : ∀ E : Elements S fun i => G.pairingAt (exp (u i + l' i) • T.depth 𝒱),
      ∀ z ∈ E.group fun i => 𝔞.ideal (n i) (u i) (l i), E.inducedElementHom (fun i => scalar B ι (n i) (N i)) z ∈ part E g) :
    S.Small fun i => (G.pairingAt (exp (u i + l' i) • T.depth 𝒱)).pair (g i) (G.points.sum 0 (F.box (N i) (r' i) (u i + l' i) (u i))) + l' i -
      ((G.pairingAt (exp (u i + l i) • T.depth 𝒱)).pair (g i) (G.points.sum 0 (F.box (N i) (r i) (u i + l i) (u i))) + l i) := by
  obtain ⟨Y, crude, same, holds⟩ := F.exists_between S u room l0 ll ln 𝔞 band (fun i => (room' i).mem) eq
  obtain ⟨ideal, mass, -⟩ := 𝔞.ideal_box u len.1 fun i => ⟨l0 i, (ll i).trans (ln i)⟩
  have hl i : l' i ∈ Set.Icc 0 (n i * log 2) := ⟨(l0 i).trans (ll i), ln i⟩
  have le' i : u i ≤ u i + l' i := le_add_of_nonneg_right (hl i).1
  have high := (F.sharp S (fun i => (room' i).mem) le').1
  have low := (F.sharp S (fun i => (room i).mem) fun i => le_add_of_nonneg_right (a := u i) (l0 i)).1
  have := sharp.1; have := ideal.1
  have good := IsLow.pair (a := fun i => G.points.graphOf (scalar B ι (n i) (N i))) (isLow_of_zero fun _ => noise_htLE_infoSubWhole _)
    (IsLow.neg_sum (F.isLow S (fun i => (room' i).mem) le')) ((isAlmostHom_scalar B ι S n N).represents_graph (P := fun _ => G.points)).bounded
    (isCrudeSubgroup_neg.sum high).bounded_norm_sq (fun i => depth_pos (exp_pos (u i + l' i)) band.depth_pos)
    ((S.small_const (-log (size (T.depth 𝒱)))).mono fun i => by rw [size_smul, log_mul (exp_ne_zero _) (size_pos band.depth_pos).ne', log_exp]; linarith)
  have few : S.Small fun i => F.scalars (G.pairingAt (exp (u i + l' i) • T.depth 𝒱)) (n i) (N i) (r' i) (u i) (l' i) - (n i * log 2 - l' i) :=
    (good.add (F.small_scalars u room' hl pole)).mono fun i => by rw [scalars, scalars, Points.innerPairing_pair, sub_add_sub_cancel]
  have gain : S.Small fun i => (G.pairingAt (exp (u i + l' i) • T.depth 𝒱)).pair (g i) (G.points.sum 0 (F.box (N i) (r' i) (u i + l' i) (u i))) +
      -G.points.mass (𝔞.ideal (n i) (u i) (l i)) - ((G.pairingAt (exp (u i + l' i) • T.depth 𝒱)).pair (g i) (G.points.sum 0 (Y i)) +
        F.scalars (G.pairingAt (exp (u i + l' i) • T.depth 𝒱)) (n i) (N i) (r' i) (u i) (l' i)) :=
    small_of_elements (fun i => G.pairingAt (exp (u i + l' i) • T.depth 𝒱)) fun E => by
      rw [E.value_sub, E.value_add, E.value_add, E.value_neg, ← E.dim_group, dim_part_inf sharp high, dim_part_inf sharp crude, F.value_scalars room' hl, sub_nonpos]
      exact dim_add_le E _ _ _ _ _ (holds E).1 fun z m => ⟨collapse E z m, (holds E).2 z m⟩
  have equal : S.Small fun i => (G.pairingAt (exp (u i + l i) • T.depth 𝒱)).pair (g i) (G.points.sum 0 (Y i)) -
      (G.pairingAt (exp (u i + l i) • T.depth 𝒱)).pair (g i) (G.points.sum 0 (F.box (N i) (r i) (u i + l i) (u i))) :=
    small_of_elements (fun i => G.pairingAt (exp (u i + l i) • T.depth 𝒱)) fun E => by
      rw [E.value_sub, dim_part_inf sharp low, dim_part_inf sharp crude, same E, sub_self]
  exact ((gain.add equal).add (few.add mass)).mono fun i => by
    linarith [pairingAt_anti band.depth_pos.le (exp_pos (u i + l i)) (t := exp (u i + l' i)) (by grw [ll]) (g i) (G.points.sum 0 (Y i))]

end FontaineMazurTheory.Local.Infinity.Poles
