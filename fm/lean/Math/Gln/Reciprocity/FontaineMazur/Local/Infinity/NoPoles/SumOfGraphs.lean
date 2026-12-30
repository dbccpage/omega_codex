import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.EquationBarycentre
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.SpanningTraceForms
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AssociatedGroups
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence

noncomputable section

open Real Function CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {s : ℕ} {J : Type} [Fintype J]

section

variable {A C U : Type} [AddCommGroup A] [Finite A] [AddCommGroup C] [AddCommGroup U] [Finite U] {P : Points}

def combined (ℓ : A →+ C) (c : J → C →+ C) (f : J → U → C) (z : A × (J → U)) : C := ℓ z.1 - ∑ j, c j (f j (z.2 j))

theorem log_card_prod (A U : Type) [Finite A] [Nonempty A] [Finite U] [Nonempty U] : log (Nat.card (A × U)) = log (Nat.card A) + log (Nat.card U) := by
  rw [Nat.card_prod, Nat.cast_mul, log_mul (Nat.cast_pos.2 Nat.card_pos).ne' (Nat.cast_pos.2 Nat.card_pos).ne']

theorem pair_noise_infoSubWhole_snd_eq_slack (β : P.Pairing) [β.IsLocal] (y : P.Point (A × U)) : β.pair (P.noise (AddMonoidHom.snd A U)) (y ∔ P.neg _) = slack β y := by
  simp [slack, vertical, P.noise_infoSubWhole_snd]

theorem norm_lower_add (y : P.Point (A × U)) :
    ‖y ∔ P.neg _ ∔ P.infoMod (AddMonoidHom.snd A U).ker‖ ^ 2 = ‖y‖ ^ 2 - log (Nat.card A) + 2 * slack P.innerPairing y := by
  rw [← P.info_eq_infoMod_ker, coneAdd_comm, ← P.coneAdd_neg_assoc, coneAdd_comm _ y, P.coneAdd_neg_assoc, ← Points.noise, AddMonoidHom.coe_snd,
    P.noise_infoSubWhole_snd, ← vertical, coneAdd_comm, norm_coneAdd_sq, norm_vertical_sq, slack, P.innerPairing_pair]
  ring

theorem datum_neg : datum P s false (P.neg A) = P.neg A := by simp [datum]

theorem whole_inner_datum (x : P.Point A) : ⟪P.whole A, datum P s false x⟫ = s * (P.mass x + log (Nat.card A)) - log (Nat.card A) := by
  rw [P.whole_inner]; simp [datum, sub_eq_add_neg]

end

variable {I : Type} {S : Scale I} {W A C U : I → Type} [∀ i, Fintype (W i)] [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] [∀ i, AddCommGroup (U i)] [∀ i, Finite (U i)] {d : ∀ i, W i → Λ}
  (h : ∀ i, Depth.Apart Finset.univ (d i)) {β : I → G.points.Pairing} [∀ i, (β i).IsLocal] {ℓ : ∀ i, W i → A i →+ C i}

variable (s) in
abbrev lower (z : ∀ i, W i → G.points.Point (A i)) (i : I) : G.points.Point (A i) := bary (h i) fun w => datum G.points s false (z i w)

variable (s) in
theorem arrow_lower (θ : ∀ i, A i → C i) (z : ∀ i, W i → G.points.Point (A i)) (z' : ∀ i, W i → G.points.Point (C i))
    (a : (S.comap Sigma.fst).Arrow (P := fun _ => G.points) (fun j : Σ i, W i => θ j.1) (fun j => z j.1 j.2) fun j => z' j.1 j.2) :
    S.Arrow (P := fun _ => G.points) θ (lower s h z) (lower s h z') :=
  have ⟨_, short, pos, le⟩ := exists_short (a.short.const_mul s)
  short.arrow fun i => shearDist_bary_le _ (pos i) fun w => (shearDist_datum ..).trans_le (le i w)

theorem isAlmostHom_equation (ℓ : ∀ i, A i →+ C i) {f : ∀ i, U i → C i} (hom : S.IsAlmostHom f) :
    S.IsAlmostHom fun i (z : A i × U i) => ℓ i z.1 - f i z.2 := ((isAlmostHom ℓ).comp isAlmostHom_fst).sub (hom.comp isAlmostHom_snd)

theorem isAlmostHom_combined (ℓ : ∀ i, A i →+ C i) (c : ∀ i, J → C i →+ C i) {f : ∀ i, J → U i → C i} (hom : ∀ j, S.IsAlmostHom (f · j)) :
    S.IsAlmostHom fun i => combined (ℓ i) (c i) (f i) :=
  isAlmostHom_equation (U := fun i => J → U i) ℓ <| isAlmostHom_sum _ fun j _ =>
    (isAlmostHom (c · j)).comp ((hom j).comp (isAlmostHom fun i => Pi.evalAddMonoidHom (fun _ => U i) j))

variable (S s β ℓ) in
structure IsGraph (f : ∀ i, W i → U i → C i) : Prop where
  forms : ∀ i, AreForms (d i) s (ℓ i)
  hom : (S.comap Sigma.fst).IsAlmostHom fun j : Σ i, W i => f j.1 j.2
  spans : S.Short fun i => dist (upper G (h i) s fun w => ⇑(ℓ i w)) (G.points.whole _)
  slack : S.Small fun i => slack (β i) (equations G s (h i) (ℓ i) (f i))

variable (G ℓ) in
abbrev solutions (f : ∀ i, W i → U i → C i) (i) (w : W i) := G.points.noise fun z : A i × U i => ℓ i w z.1 - f i w z.2

variable {h}

namespace IsGraph

variable {f : ∀ i, W i → U i → C i} (g : IsGraph s S h β ℓ f)
include g

theorem represents : (S.comap Sigma.fst).Represents (P := fun _ => G.points) (fun j : Σ i, W i => solutions G ℓ f j.1 j.2)
    fun j => almostKer fun z : _ × _ => ℓ j.1 j.2 z.1 - f j.1 j.2 z.2 :=
  (isAlmostHom_equation (fun j : Σ i, W i => ℓ j.1 j.2) g.hom).represents_ker fun j => isUniform_equation ((g.forms j.1).onto j.2) _

theorem lower_eq (i) : lower s h (solutions G ℓ f) i = equations G s (h i) (ℓ i) (f i) ∔ G.points.neg _ := BarycentreOrbits.bary_datum _ (g.forms i).pos ..

variable [S.Moderate A] [S.Moderate U]

theorem isCrudeSubgroup : S.IsCrudeSubgroup₂ (P := fun _ => G.points) (lower s h (solutions G ℓ f)) :=
  (arrow_lower s h _ _ _ g.represents.isCrudeSubgroup.self).isCrudeSubgroup_of_short (fun _ => (AddMonoidHom.snd ..).ker) <|
    ((small_norm_equations h f g.forms g.spans).add (g.slack.const_mul 2)).mono fun i => by
      beta_reduce; rw [g.lower_eq, norm_lower_add]; gcongr; exact slack_generic_le ..

theorem onto (E : Elements S (P := fun _ => G.points) β) (u : E.El U) : ∃ z ∈ E.group (lower s h (solutions G ℓ f)), E.snd z = u := by
  have := g.isCrudeSubgroup
  have zero := (E.dim_nonpos_iff _).1 <| (E.dim_group_inf_ker (lower s h (solutions G ℓ f)) fun _ => .snd _ _).trans_le <|
    E.value_nonpos (g.slack.mono fun i => by rw [g.lower_eq, pair_noise_infoSubWhole_snd_eq_slack])
  refine E.surjOn_of_injOn _ ⊤ _ (fun _ _ => trivial) (fun x m e => zero.le ⟨m, e⟩) ?_ u trivial
  rw [E.dim_top, E.dim_group, ← E.value_neg]
  exact E.value_mono fun i => by rw [g.lower_eq, Points.mass_coneAdd, (g.forms i).mass_eq, Points.mass_neg, log_card_prod]; linarith

end IsGraph

variable [mA : S.Moderate A] [mC : S.Moderate C] [mU : S.Moderate U] [pA : BoundedPrimes A] [pC : BoundedPrimes C] [pU : BoundedPrimes U]

theorem small_mass_preimage {θ : ∀ i, A i → C i} (hom : S.IsAlmostHom θ) (onto : ∀ i, logRange (θ i) = log (Nat.card (C i))) {D}
    (approx : S.IsApprox D) {P : I → Points} {z : ∀ i, (P i).Point (A i)} (r : S.Represents z fun i => almostPreimage (θ i) (D i)) :
    S.Small fun i => log (Nat.card (C i)) - log (D i).ncard - ((P i).mass (z i) + log (Nat.card (A i))) :=
  small_of_elements (fun i => (P i).innerPairing) fun E => by
    have k := approx.represents (P := P)
    have := r.isCrudeSubgroup; have := k.isCrudeSubgroup
    have e := E.dim_group z
    have rank := E.rank_add_dim_ker (E.inducedElementHom θ)
    rw [k.group_preimage E hom r, E.dim_comap] at e
    simp only [hom.rank_almostHomMap E, onto, Elements.entropy] at rank
    simp only [Ruler.value_sub, Ruler.value_add]
    linarith [(E.dim_mono (inf_le_right (a := (E.inducedElementHom θ).range))).trans_eq (k.dim_group E)]

theorem sum_of_graphs [Nonempty J] (k : ∀ i, AreForms (d i) s (ℓ i)) {ℓ' : ∀ i, W i → J → A i →+ C i} {f : ∀ i, W i → J → U i → C i}
    {c : ∀ i, W i → J → C i →+ C i} (comp : ∀ i w j e, c i w j (ℓ' i w j e) = ℓ i w e) (g : ∀ j, IsGraph s S h β (ℓ' · · j) (f · · j))
    {D : ∀ i, Set (C i)} (approx : (S.comap Sigma.fst).IsApprox fun j : Σ i, W i => D j.1) {z : ∀ i, W i → G.points.Point (A i × (J → U i))}
    (r : (S.comap Sigma.fst).Represents (P := fun _ => G.points) (fun j : Σ i, W i => z j.1 j.2)
      fun j => almostPreimage (combined (ℓ j.1 j.2) (c j.1 j.2) (f j.1 j.2)) (D j.1)) :
    S.IsCrudeSubgroup₂ (P := fun _ => G.points) (lower s h z) ∧ ∀ E : Elements S (P := fun _ => G.points) β,
      E.dim ((E.group (lower s h z)).comap (E.map fun _ => .inl _ _)) ≤ E.value fun i => s * log (D i).ncard := by
  classical
  have hom := isAlmostHom_combined (fun x : Σ i, W i => ℓ x.1 x.2) (fun x => c x.1 x.2) (f := fun x => f x.1 x.2) fun j => (g j).hom
  let e j i : A i × U i →+ A i × (J → U i) := .prodMap (.id _) (.single (fun _ => U i) j)
  have arrow j := arrow_lower s h (fun i a => e j i a) _ z <| (g j).represents.arrow r (isAlmostHom fun x : Σ i, W i => e j x.1) <|
    (hom.within_preimage approx).2 <| by
      have few := (isAlmostHom_equation (fun x : Σ i, W i => ℓ' x.1 x.2 j) (g j).hom).within_ker.1 ⟨fun _ => Subtype.val, .rfl, fun _ => Subtype.property⟩
      choose a mem using approx.nonempty
      refine ⟨fun x _ => a x, HasSmallRange.close ((few.map fun x y => c x.1 x.2 j y - ∑ l ∈ {j}ᶜ, c x.1 x.2 l (f x.1 x.2 l 0)).of_eq fun x y => ?_) (hasSmallRange_const _), fun x _ => mem x⟩
      rw [combined, Fintype.sum_eq_add_sum_compl j, map_sub, comp, sub_sub]
      congr 2
      exacts [by simp [e], Finset.sum_congr rfl fun l m => by simp_all [e]]
  have zero j (θ : ∀ i, A i × (J → U i) → A i × U i) := ((g j).isCrudeSubgroup.from_zero θ).trans (arrow j)
  have crude : S.IsCrudeSubgroup₂ (P := fun _ => G.points) (lower s h z) :=
    ⟨((zero (Classical.arbitrary J) fun _ z => (z.1, 0)).add (Arrow.sum .univ fun j _ => zero j fun _ z => (0, z.2 j))).congr fun i z => by
        ext <;> simp [e, Prod.fst_sum, Prod.snd_sum],
      arrow_lower s h _ _ _ r.isCrudeSubgroup.self,
      (arrow_lower s h (fun _ a => a) z (fun _ _ => G.points.neg _) r.isCrudeSubgroup.neg).short.arrow fun i =>
        (congrArg _ (by rw [lower, datum_neg, bary_const _ (k i).pos htLE_neg])).le⟩
  refine ⟨crude, fun E => ?_⟩
  have onto : (E.group (lower s h z)).map E.snd = ⊤ := eq_top_iff.2 fun u _ => by
    rw [← E.tuple_proj u]
    refine sum_mem fun j _ => ?_
    obtain ⟨y, mem, eq⟩ := (g j).onto E (E.proj j u)
    exact ⟨_, E.map_mem_group _ (arrow j) mem, by rw [E.prodMap_map, E.snd_pair, eq]⟩
  have dim := E.dim_map_add (E.group (lower s h z)) E.snd
  rw [onto, E.dim_top, E.dim_group, Elements.entropy] at dim
  refine (E.dim_le_of_injOn _ (E.group (lower s h z) ⊓ E.snd.ker) (E.map fun _ => .inl _ _) (fun x m => ⟨m, by simp⟩) (by simp)).trans ?_
  rw [eq_sub_of_add_eq' dim, ← E.value_neg, ← E.value_sub]
  let p : (Σ i, W i) → I := Sigma.fst
  have := mA.comap p; have := mC.comap p; have := mU.comap p; have := pA.comap p; have := pC.comap p; have := pU.comap p
  obtain ⟨ε, small, le⟩ := comap_small.1 <| small_mass_preimage hom
    (fun x => logRange_equation ((k x.1).onto x.2) fun u : J → U x.1 => ∑ j, c x.1 x.2 j (f x.1 x.2 j (u j))) approx r
  refine E.value_le_of_le (small.const_mul s) fun i => ?_
  have : s * (log (Nat.card (C i)) - log (D i).ncard - ε i) - log (Nat.card (A i × (J → U i))) ≤ ⟪G.points.whole _, lower s h z i⟫ :=
    le_inner_bary _ (k i).pos htLE_whole fun w _ => by rw [whole_inner_datum]; gcongr; linarith [le ⟨i, w⟩]
  rw [Points.whole_inner, log_card_prod, (k i).card] at this
  linarith

end FontaineMazurTheory.Local.Infinity.NoPoles
