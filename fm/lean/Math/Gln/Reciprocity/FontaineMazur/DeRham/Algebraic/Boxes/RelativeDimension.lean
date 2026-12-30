import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.BarycentreGroups
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.ResidueSets
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.RankOnBoxIdeal
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence

noncomputable section

open Function Set Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped Pointwise RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Algebraic

variable {I : Type} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β) {Ω A B C : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]

section Sets

variable {f : ∀ i, Ω i → A i} {K : ∀ i, Set (A i)} {L : ∀ i, Set (B i)}

theorem within_of_mem_add {F : ∀ i, Finset (A i)} (small : S.Small fun i => log (F i).card)
    (mem : ∀ i x, f i x ∈ (F i : Set (A i)) + K i) : S.Within f K := by
  choose a ha b hb eq using mem
  exact ⟨b, ⟨(fewValues_of_mem_finite (fun i => (F i).finite_toSet) (by simpa using small) ha).of_eq fun i x => by
    simp [← eq]⟩, hb⟩

theorem isApprox_of_doubling {κ : I → ℝ} (small : S.Small κ) (h : ∀ i, Doubling (κ i) (K i)) : S.IsApprox K := by
  choose F le cover using fun i => (h i).exists_cover
  exact ⟨fun i => ⟨0, (h i).zero_mem⟩,
    within_of_mem_add (small.mono le) fun i x => cover i (sub_mem_sub x.1.2 x.2.2)⟩

theorem within_both (φ : ∀ i, A i →+ B i) (h : S.Within f K) (h' : S.Within (fun i x => φ i (f i x)) L) :
    S.Within f fun i => {z ∈ K i - K i | φ i z ∈ L i - L i} := by
  obtain ⟨g, ⟨c⟩, mem⟩ := h
  obtain ⟨g', ⟨c'⟩, mem'⟩ := h'
  let k i x := (f i x - g i x, φ i (f i x) - g' i x)
  let base i x : Ω i := rangeSplitting (k i) ⟨k i x, x, rfl⟩
  have eq i x : k i (base i x) = k i x := apply_rangeSplitting _ _
  refine ⟨fun i x => f i x - f i (base i x), ⟨(c.prod c').of_factors fun i x y e => ?_⟩, fun i x => ⟨?_, ?_⟩⟩
  · have : base i x = base i y := congrArg (rangeSplitting (k i)) (Subtype.ext e)
    simp [this]
  · exact ⟨_, mem i x, _, mem i (base i x), sub_eq_sub_iff_sub_eq_sub.1 (congrArg Prod.fst (eq i x)).symm |>.symm⟩
  · rw [map_sub]
    exact ⟨_, mem' i x, _, mem' i (base i x), sub_eq_sub_iff_sub_eq_sub.1 (congrArg Prod.snd (eq i x)).symm |>.symm⟩

theorem small_range_of_small_ker (φ : ∀ i, A i →+ B i) {F : ∀ i, Finset (A i)} (small : S.Small fun i => log (F i).card)
    (ker : ∀ i, ∀ z ∈ K i - K i, φ i z = 0 → z ∈ F i) (h : S.Within f K) (few : S.HasSmallRange fun i x => φ i (f i x)) :
    S.HasSmallRange f := by
  obtain ⟨g, c, mem⟩ := within_both φ h (within_zero.2 few)
  exact c.fewValues_of_close (fewValues_of_mem_finite (fun i => (F i).finite_toSet) (by simpa using small)
    fun i x => ker i _ (mem i x).1 (by simpa using (mem i x).2))

theorem small_range_of_injOn (φ : ∀ i, A i →+ B i) (inj : ∀ i, (K i).InjOn (φ i)) (h : S.Within f K)
    (few : S.HasSmallRange fun i x => φ i (f i x)) : S.HasSmallRange f := by
  refine small_range_of_small_ker φ (F := fun _ => {0}) (small_of_nonpos (by simp)) ?_ h few
  rintro i _ ⟨x, hx, y, hy, rfl⟩ e
  simp [inj i hx hy (by simpa [sub_eq_zero] using e)]

end Sets

def relDim (X Y : AddSubgroup (E.El A)) : E.Dim := E.dim X - E.dim (X ⊓ Y)

variable [S.Moderate A] [S.Moderate B] [S.Moderate C]

section

variable (X Y Z : AddSubgroup (E.El A)) (X' Y' : AddSubgroup (E.El B)) (u : E.El A →+ E.El B)
  [E.IsDef X] [E.IsDef Y] [E.IsDef Z] [E.IsDef X'] [E.IsDef Y'] [E.IsDefHom u]

theorem relDim_eq : relDim E X Y = E.dim (X ⊔ Y) - E.dim Y := by
  rw [relDim]; linarith [E.dim_sup_add_dim_inf X Y]

theorem relDim_mono_left (h : X ≤ Y) : relDim E X Z ≤ relDim E Y Z := by
  simpa [relDim_eq] using E.dim_mono (sup_le_sup_right h Z)

theorem relDim_anti_right (h : ∀ x ∈ X, x ∈ Y → x ∈ Z) : relDim E X Z ≤ relDim E X Y :=
  sub_le_sub_left (E.dim_mono (X := X ⊓ Y) (X' := X ⊓ Z) fun x hx => ⟨hx.1, h x hx.1 hx.2⟩) _

theorem relDim_triangle : relDim E X Z ≤ relDim E X Y + relDim E Y Z := by
  have a := relDim_mono_left E (X ⊓ Y) Y Z inf_le_right
  have b := E.dim_mono (X := X ⊓ Y ⊓ Z) (X' := X ⊓ Z) fun x h => ⟨h.1.1, h.2⟩
  simp only [relDim] at *
  linarith

theorem relDim_map : relDim E (X.map u) Y' = relDim E X (Y'.comap u) := by
  have a := E.dim_map_add (X ⊓ Y'.comap u) u
  rw [show (X ⊓ Y'.comap u).map u = X.map u ⊓ Y' by aesop,
    show X ⊓ Y'.comap u ⊓ u.ker = X ⊓ u.ker by aesop] at a
  simp only [relDim]
  linarith [E.dim_map_add X u]

theorem relDim_le_relDim (mem : ∀ x ∈ X, u x ∈ X') (inj : ∀ x ∈ X, u x ∈ Y' → x ∈ Y) :
    relDim E X Y ≤ relDim E X' Y' :=
  (relDim_anti_right E X (Y'.comap u) Y inj).trans <| (relDim_map E X Y' u).ge.trans <|
    relDim_mono_left E _ _ _ (AddSubgroup.map_le_iff_le_comap.2 mem)

theorem relDim_le_add (inj : ∀ x ∈ X, u x ∈ Y' → x ∈ Y) :
    relDim E X Y ≤ relDim E X (X'.comap u) + relDim E X' Y' := by
  refine (relDim_anti_right E X (Y'.comap u) Y inj).trans ?_
  simpa only [relDim_map] using relDim_triangle E (X.map u) X' Y'

end

variable [∀ i, Finite (A i)] [∀ i, Finite (B i)] [∀ i, Finite (C i)] [∀ i, (β i).IsLocal]

def relative {P : Points} {A : Type} [AddCommGroup A] [Finite A] (x y : P.Point A) : ℝ :=
  -P.mass x - ⟪P.noise fun a : A × A => a.2 - a.1, P.sum x y⟫

section

variable (x y z : ∀ i, (P i).Point (A i)) [S.IsCrudeSubgroup₂ x] [hy : S.IsCrudeSubgroup₂ y] [k : S.IsCrudeSubgroup₂ z]

theorem relDim_le_relative : relDim E (E.group x) (E.group y) ≤ E.value fun i => relative (x i) (y i) := by
  simp only [relDim, relative, E.dim_group, E.dim_group_inf_group, Ruler.value_sub, Ruler.value_neg]
  exact sub_le_sub_left (E.value_mono fun i => (β i).inner_le_pair _ _) _

theorem value_relative (E : Elements S fun i => (P i).innerPairing) :
    (E.value fun i => relative (x i) (y i)) = relDim E (E.group x) (E.group y) := by
  simp [relDim, relative, E.dim_group, E.dim_group_inf_group]

theorem le_dim_inf : (E.value fun i => ⟪y i, z i⟫ + ‖y i‖ ^ 2 + (P i).mass (y i)) ≤ E.dim (E.group y ⊓ E.group z) := by
  let σ i : A i × A i ≃+ A i × A i := ⟨shearBy fun a => a, fun a b => by simp [add_add_add_comm]⟩
  let D (x : ∀ i, (P i).Point (A i)) i := (P i).relabel (shearBy fun a => a) ((P i).sum (x i) 0)
  have crude (x) [h : S.IsCrudeSubgroup₂ x] : S.IsCrudeSubgroup₂ (D x) := (h.sum isCrudeSubgroup_zero).relabel σ
  have right : (E.value fun i => (β i).pair (D y i) ((P i).sum ((P i).neg _) (z i))) = E.value fun i => (β i).pair (y i) (z i) := by
    rw [← (k.neg.short_mirror inferInstance).value_pair_right β]
    refine E.value_eq (hy.zero.short.mul (isCrudeSubgroup_neg (A := A) |>.sum k).bounded_norm_sq) fun i => ?_
    have e : D y i = (P i).relabel (Points.mirror _) ((P i).relabel (shearBy fun a => a) ((P i).sum 0 (y i))) := by
      rw [← Points.relabel_mul, Points.mirror, inv_mul_cancel_right, Points.relabel_mul, Points.relabel_prodComm]
    simpa [e, Points.shearDist_eq, mul_comm] using (β i).abs_pair_sub_le_left
      ((P i).relabel (shearBy fun a => a) ((P i).sum 0 (y i))) ((P i).sum 0 (y i)) ((P i).sum ((P i).neg _) (z i))
  have le : S.Arrow (fun _ a => a) (D y) (D fun i => (P i).neg _) :=
    (((hy.neg.prodMap (.zero_zero fun i (a : A i) => a)).relabel_right fun i => (σ i).toEquiv).relabel_left
      fun i => (σ i).toEquiv).congr (by simp)
  have a := E.value_mono fun i => (β i).inner_le_pair (y i) (z i)
  have b := E.value_le (le.pair_mono_left β fun i => (P i).sum (y i) (z i))
  have d := E.value_mono fun i => (β i).le_pair_coneAdd (u := (P i).sum (y i) ((P i).neg _))
    (x := (P i).sum ((P i).neg _) (z i)) (by simp) (D y i)
  have e := hy.neg.short.value_pair_right (fun i => (P i).innerPairing) E.toRuler (D y)
  have sum i : (P i).sum ((P i).neg _) (z i) ∔ (P i).sum (y i) ((P i).neg _) = (P i).sum (y i) (z i) ∔ (P i).neg _ := by
    rw [← Points.sum_neg, Points.sum_coneAdd_sum, Points.sum_coneAdd_sum, coneAdd_comm]
  have diagonal i : ((P i).noise fun a : A i × A i => a.2 - a.1) = D (fun i => (P i).neg _) i := by
    simp [D, ← Points.noise_infoSubWhole_snd, Points.noise_relabel_infoSubWhole]
  simp only [Ruler.value_add, sum, right] at d
  simp only [D, Points.Pairing.pair_relabel, Points.Pairing.pair_sum, Points.Pairing.pair_self] at e
  simp only [E.dim_group_inf_group, diagonal]
  simp [D] at b d e ⊢
  linarith

theorem relDim_le_localDistance : let e := E.value fun i => √(log (Nat.card (A i))) * (β i).dis (x i) (y i)
    relDim E (E.group x) (E.group y) ≤ e ∧ relDim E (E.group y) (E.group x) ≤ e := by
  have key (w : ∀ i, (P i).Point (A i)) [S.IsCrudeSubgroup₂ w] :
      |E.dim (E.group w ⊓ E.group x) - E.dim (E.group w ⊓ E.group y)| ≤
        E.value fun i => √(log (Nat.card (A i))) * (β i).dis (x i) (y i) := by
    have norm i : ‖(P i).noise fun a : A i × A i => a.2 - a.1‖ = √(log (Nat.card (A i))) := by
      rw [← Points.graphOf.eq_1 (θ := fun a => a), Points.graphOf_eq, ← (P i).norm_neg_sq,
        sqrt_sq (EuclideanCone.norm_nonneg _), Points.norm_relabel, Points.norm_sum_zero]
    have le i := (β i).abs_pair_sub_le_norm_mul_pairingDist ((P i).noise fun a : A i × A i => a.2 - a.1)
      ((P i).sum (w i) (x i)) ((P i).sum (w i) (y i))
    simp only [norm, Points.Pairing.dis_sum_sum_right, abs_sub_le_iff] at le
    simp only [E.dim_group_inf_group, abs_sub_le_iff]
    exact ⟨by simpa using E.value_mono fun i => (le i).1, by simpa using E.value_mono fun i => (le i).2⟩
  exact ⟨by simpa only [relDim, inf_idem] using (abs_sub_le_iff.1 (key x)).1,
    by simpa only [relDim, inf_idem] using (abs_sub_le_iff.1 (key y)).2⟩

theorem value_rankOn {j : ∀ i, B i → A i} (hj : S.IsAlmostHom j) (e : ∀ i, B i →+ C i) :
    (E.value fun i => rankOn (β i) (x i) (j i) (e i)) = relDim E ((E.group x).comap (E.inducedElementHom j)) (E.map e).ker := by
  have := (hj.represents_graph (P := P)).isCrudeSubgroup
  let W i := (P i).sum (x i) ((P i).graphOf (j i))
  let f i : A i × B i × A i →+ A i := .fst _ _ - .comp (.snd _ _) (.snd _ _)
  let g i : A i × B i × A i →+ B i := .comp (.fst _ _) (.snd _ _)
  have a := E.dim_map_group W f
  have b := E.dim_map_group W fun i => (f i).prod ((e i).comp (g i))
  have a' := E.dim_map_add (E.group W) (E.map f)
  have b' := E.dim_map_add (E.group W) (E.map fun i => (f i).prod ((e i).comp (g i)))
  have image : (E.group x).comap (E.inducedElementHom j) = (E.group W ⊓ (E.map f).ker).map (E.map g) := by
    ext; simp [W, f, g, E.group_graphOf hj, E.exists_pair, sub_eq_zero]
  have ker : E.group W ⊓ (E.map f).ker ⊓ (E.map e).ker.comap (E.map g) =
      E.group W ⊓ (E.map fun i => (f i).prod ((e i).comp (g i))).ker := by ext; simp [and_assoc]
  rw [image, relDim_map, relDim, ker]
  change (E.value fun i => (β i).pair ((P i).info (f i)) (W i) -
    (β i).pair ((P i).info ((f i).prod ((e i).comp (g i)))) (W i)) = _
  rw [Ruler.value_sub]
  linarith

end

abbrev setGroup (K : ∀ i, Set (A i)) : AddSubgroup (E.El A) := E.group fun i => (P i).ofSet (K i)

variable {x x₀ : ∀ i, (P i).Point (A i)} {y : ∀ i, (P i).Point (B i)} {K K₀ : ∀ i, Set (A i)} {L : ∀ i, Set (B i)}
  {θ : ∀ i, A i → B i}

theorem mem_group_of_within [BoundedPrimes B] (hθ : S.IsAlmostHom θ) (h : S.Represents x K) (k : S.Represents y L)
    (h₀ : S.Represents x₀ K₀) (le : S.Maps (fun _ a => a) K₀ K)
    (within : ∀ (Ω : I → Type) (f : ∀ i, Ω i → A i), S.Within f K → S.Within (fun i x => θ i (f i x)) L → S.Within f K₀)
    {a} (mem : a ∈ E.group x) (mem' : E.inducedElementHom θ a ∈ E.group y) : a ∈ E.group x₀ := by
  have split {K : ∀ i, Set (A i)} {L : ∀ i, Set (B i)} {Ω : I → Type} (g : ∀ i, Ω i → B i) :
      S.Within g (fun i => θ i '' K i + L i) ↔ ∃ f, S.Within f K ∧ S.Within (fun i x => g i x - θ i (f i x)) L := by
    simp only [within_sum, hθ.within_image]
    exact ⟨fun ⟨_, ⟨f, w, c⟩, w'⟩ => ⟨f, w, (Close.rfl.sub c.symm).within w'⟩,
      fun ⟨f, w, w'⟩ => ⟨_, ⟨f, w, .rfl⟩, w'⟩⟩
  have large := (h₀.approx.image hθ).sum k.approx
  have m : S.IsMeetSum θ K (fun i => θ i '' K₀ i + L i) K₀ fun i => θ i '' K i + (θ i '' K₀ i + L i) := by
    refine ⟨fun Ω f => ⟨fun w => ⟨le.within isAlmostHom_id w, (split _).2 ⟨f, w, by simpa using k.approx.zero⟩⟩,
      fun ⟨w, w'⟩ => ?_⟩, fun _ => split⟩
    obtain ⟨g, wg, w'⟩ := (split _).1 w'
    simpa using h₀.approx.add (within _ _ (h.approx.sub w (le.within isAlmostHom_id wg))
      ((hθ.map_sub f g).within w')) wg
  rw [(m.group E hθ h large.represents h₀ ((h.approx.image hθ).sum large).represents).1]
  refine ⟨mem, E.group_mono (k.arrow large.represents isAlmostHom_id ?_) mem'⟩
  exact within_sum.2 ⟨_, (h₀.approx.image hθ).zero, by simpa using within_self⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : I → ℕ}

instance boundedPrimes_zmod : BoundedPrimes fun i => ZMod (ℓ ^ n i) :=
  ⟨ℓ, fun i p hp d => Nat.le_of_dvd (NeZero.pos ℓ) (hp.dvd_of_dvd_pow (by rwa [Nat.card_zmod] at d))⟩

theorem gain_nonneg' {n : ℕ} (a : ℤ_[ℓ]) {Ψ : Set (ZMod (ℓ ^ n))} (Ξ) (zero : 0 ∈ Ψ) : 0 ≤ gain a Ψ Ξ :=
  sub_nonneg.2 (log_natCast_mono (ncard_le_ncard (subset_add_left _ ⟨0, zero, smul_zero _⟩)))

theorem value_gain [S.Moderate fun i => ZMod (ℓ ^ n i)] {Ψ Ξ : ∀ i, Set (ZMod (ℓ ^ n i))} (hΨ : S.IsApprox Ψ)
    (hΞ : S.IsApprox Ξ) (a : I → ℤ_[ℓ]) : (E.value fun i => gain (a i) (Ψ i) (Ξ i)) =
      relDim E (setGroup E Ψ) ((setGroup E Ξ).comap (E.map fun i => .mulLeft (PadicInt.toZModPow (n i) (a i)))) := by
  have hom := isAlmostHom (S := S) fun i => AddMonoidHom.mulLeft (PadicInt.toZModPow (n i) (a i))
  have image := hΨ.image hom
  have := (hΨ.represents (P := P)).isCrudeSubgroup
  have := (hΞ.represents (P := P)).isCrudeSubgroup
  have sum := ((hΞ.isMeetSum image).group E isAlmostHom_id hΞ.represents image.represents
    (hΞ.inter image).represents (hΞ.sum image).represents).2
  rw [hΨ.represents.group_image E hom image.represents, E.almostHomMap_hom_eq_map,
    show E.inducedElementHom (fun i (a : ZMod (ℓ ^ n i)) => a) = .id _ from AddMonoidHom.ext (by simp), AddSubgroup.map_id] at sum
  rw [← relDim_map, relDim_eq, sup_comm, ← sum, (hΞ.sum image).represents.dim_group, hΞ.represents.dim_group,
    ← Ruler.value_sub]
  rfl

end FontaineMazurTheory.DeRham.Algebraic
