import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.SmallNumbers
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Shear

noncomputable section

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.Scale

variable {I : Type*} (S : Scale I) {P : I → Points} {A B C D A₀ B₀ : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] [∀ i, AddCommGroup (D i)] [∀ i, Finite (D i)]
  [∀ i, AddCommGroup (A₀ i)] [∀ i, Finite (A₀ i)] [∀ i, AddCommGroup (B₀ i)] [∀ i, Finite (B₀ i)]

structure Arrow (θ : ∀ i, A i → B i) (x : ∀ i, (P i).Point (A i)) (y : ∀ i, (P i).Point (B i)) : Prop where
  short : S.Short fun i => (P i).shearDist (θ i) (x i) (y i)

class IsCrudeSubgroup₂ (x : ∀ i, (P i).Point (A i)) : Prop where
  zero : S.Arrow (fun _ a => a) (fun _ => 0) x
  self : S.Arrow (fun _ a => a) x x
  neg : S.Arrow (fun _ a => a) x fun i => (P i).neg _

class IsCrudeSubgroupOn (ι : ∀ i, A₀ i →+ A i) (x : ∀ i, (P i).Point (A i)) : Prop where
  zero : S.Arrow (fun i a => ι i a) (fun _ => 0) x
  self : S.Arrow (fun _ a => a) x x
  neg : S.Arrow (fun _ a => a) x fun i => (P i).neg _

variable {S} {θ θ' : ∀ i, A i → B i} {x x' : ∀ i, (P i).Point (A i)} {y y' : ∀ i, (P i).Point (B i)}
  {z : ∀ i, (P i).Point (C i)} {w : ∀ i, (P i).Point (D i)} {d : I → ℝ}

theorem Short.arrow (h : S.Short d) (le : ∀ i, (P i).shearDist (θ i) (x i) (y i) ≤ d i) : S.Arrow θ x y :=
  ⟨h.mono (fun _ => Points.shearDist_nonneg ..) le⟩

namespace Arrow

theorem of_eq_zero (h : ∀ i, (P i).shearDist (θ i) (x i) (y i) = 0) : S.Arrow θ x y :=
  (S.short_const 0).arrow fun i => (h i).le

theorem congr (h : S.Arrow θ x y) (e : ∀ i a, θ i a = θ' i a) : S.Arrow θ' x y := funext₂ e ▸ h

theorem zero : S.Arrow (fun _ _ => 0) x y := of_eq_zero (by simp)

theorem add (h : S.Arrow θ x y) (k : S.Arrow θ' x y) : S.Arrow (fun i a => θ i a + θ' i a) x y :=
  (h.short.add k.short).arrow fun _ => Points.shearDist_add_le ..

theorem neg (h : S.Arrow θ x y) : S.Arrow (fun i a => -θ i a) x y := h.short.arrow (by simp)

theorem sub (h : S.Arrow θ x y) (k : S.Arrow θ' x y) : S.Arrow (fun i a => θ i a - θ' i a) x y :=
  (h.add k.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

theorem sum {J : Type*} (s : Finset J) {θ : J → ∀ i, A i → B i} (h : ∀ j ∈ s, S.Arrow (θ j) x y) :
    S.Arrow (fun i a => ∑ j ∈ s, θ j i a) x y :=
  (Finset.sum_induction θ (S.Arrow · x y) (fun _ _ => add) zero h).congr (by simp)

theorem trans {κ : ∀ i, B i → C i} (h : S.Arrow θ x y) (k : S.Arrow κ y z)
    (add : ∀ i a b, κ i (a + b) = κ i a + κ i b := by simp) : S.Arrow (fun i a => κ i (θ i a)) x z :=
  ((h.short.add k.short).const_mul 2).arrow fun i => (P i).shearDist_comp_le _ _ _ _ _ (add i)

theorem fst (h : S.Arrow θ x y) : S.Arrow (fun i a => θ i a.1) (fun i => (P i).sum (x i) (z i)) y :=
  h.short.arrow (by simp)

theorem snd (h : S.Arrow θ x y) : S.Arrow (fun i a => θ i a.2) (fun i => (P i).sum (z i) (x i)) y :=
  h.short.arrow (by simp)

theorem prod {κ : ∀ i, A i → C i} (h : S.Arrow θ x y) (k : S.Arrow κ x z) :
    S.Arrow (fun i a => (θ i a, κ i a)) x fun i => (P i).sum (y i) (z i) :=
  (h.short.add k.short).arrow fun _ => Points.shearDist_prod_le ..

theorem prodMap {κ : ∀ i, C i → D i} (h : S.Arrow θ x y) (k : S.Arrow κ z w) :
    S.Arrow (fun i a => (θ i a.1, κ i a.2)) (fun i => (P i).sum (x i) (z i)) fun i => (P i).sum (y i) (w i) :=
  h.fst.prod k.snd

theorem coneAdd (h : S.Arrow θ x y) (k : S.Arrow θ x' y') :
    S.Arrow θ (fun i => x i ∔ x' i) fun i => y i ∔ y' i :=
  (h.short.add k.short).arrow fun _ => Points.shearDist_coneAdd_le ..

theorem near_left (h : S.Arrow θ x y) (k : S.Short fun i => dist (x i) (x' i)) : S.Arrow θ x' y :=
  (h.short.add (k.const_mul 2)).arrow fun i => by simpa using (P i).shearDist_le_add (θ i) (x i) (x' i) (y i) (y i)

theorem near_right (h : S.Arrow θ x y) (k : S.Short fun i => dist (y i) (y' i)) : S.Arrow θ x y' :=
  (h.short.add (k.const_mul 2)).arrow fun i => by simpa using (P i).shearDist_le_add (θ i) (x i) (x i) (y i) (y' i)

theorem relabel_left (h : S.Arrow θ x y) (e : ∀ i, A i ≃ C i) :
    S.Arrow (fun i a => θ i ((e i).symm a)) (fun i => (P i).relabel (e i) (x i)) y :=
  h.short.arrow fun i => by
    simpa using ((P i).shearDist_relabel (e i) (.refl _) (θ := θ i) (θ' := fun a => θ i ((e i).symm a))
      (by simp) (x i) (y i)).le

theorem relabel_right (h : S.Arrow θ x y) (e : ∀ i, B i ≃ C i)
    (add : ∀ i a b, e i (a + b) = e i a + e i b := by simp) :
    S.Arrow (fun i a => e i (θ i a)) x fun i => (P i).relabel (e i) (y i) :=
  h.short.arrow fun i => by
    simpa using ((P i).shearDist_relabel (.refl _) (e i) (θ := θ i) (θ' := fun a => e i (θ i a))
      (by simp [add]) (x i) (y i)).le

theorem zero_zero (θ : ∀ i, A i → B i) : S.Arrow (P := P) θ (fun _ => 0) fun _ => 0 := of_eq_zero (by simp)

theorem neg_neg (θ : ∀ i, A i → B i) : S.Arrow θ (fun i => (P i).neg _) fun i => (P i).neg _ :=
  of_eq_zero (by simp)

theorem pull {J : Type*} {T : Scale J} (h : S.Arrow θ x y) (p : J → I)
    (le : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.Arrow (fun j => θ (p j)) (fun j => x (p j)) fun j => y (p j) := ⟨le h.short⟩

end Arrow

variable {ι : ∀ i, A₀ i →+ A i} {κ : ∀ i, B₀ i →+ B i}

theorem IsCrudeSubgroup₂.from_zero (h : S.IsCrudeSubgroup₂ y) (θ : ∀ i, A i → B i) : S.Arrow θ (fun _ => 0) y :=
  (Arrow.zero_zero θ).trans h.zero

theorem IsCrudeSubgroup₂.on (h : S.IsCrudeSubgroup₂ x) (ι : ∀ i, A₀ i →+ A i) : S.IsCrudeSubgroupOn ι x := ⟨h.from_zero _, h.self, h.neg⟩

theorem IsCrudeSubgroupOn.to_neg (h : S.IsCrudeSubgroupOn ι x) (f : ∀ i, A i →+ B i) :
    S.Arrow (fun i a => f i a) x fun i => (P i).neg _ := h.neg.trans (.neg_neg fun i a => f i a)

theorem IsCrudeSubgroup₂.to_neg (h : S.IsCrudeSubgroup₂ x) (f : ∀ i, A i →+ B i) :
    S.Arrow (fun i a => f i a) x fun i => (P i).neg _ := (h.on fun _ => .id _).to_neg f

theorem IsCrudeSubgroupOn.of_range (h : S.IsCrudeSubgroupOn ι x) (f : ∀ i, B i →+ A i) (le : ∀ i b, ∃ a, ι i a = f i b) :
    S.IsCrudeSubgroupOn f x := by
  choose g hg using le
  exact ⟨((Arrow.zero_zero g).trans h.zero).congr hg, h.self, h.neg⟩

theorem IsCrudeSubgroupOn.isCrudeSubgroup (h : S.IsCrudeSubgroupOn ι x) (onto : ∀ i, Function.Surjective (ι i)) : S.IsCrudeSubgroup₂ x :=
  ⟨(h.of_range (fun _ => .id _) onto).zero, h.self, h.neg⟩

theorem IsCrudeSubgroupOn.sum (h : S.IsCrudeSubgroupOn ι x) (k : S.IsCrudeSubgroupOn κ y) :
    S.IsCrudeSubgroupOn (fun i => (ι i).prodMap (κ i)) fun i => (P i).sum (x i) (y i) where
  zero := by have := h.zero.prodMap k.zero; simp only [Points.sum_zero] at this; exact this
  self := h.self.prodMap k.self
  neg := by simpa only [Points.sum_neg] using h.neg.prodMap k.neg

theorem IsCrudeSubgroup₂.sum (h : S.IsCrudeSubgroup₂ x) (k : S.IsCrudeSubgroup₂ y) : S.IsCrudeSubgroup₂ fun i => (P i).sum (x i) (y i) :=
  ((h.on fun _ => .id _).sum (k.on fun _ => .id _)).isCrudeSubgroup fun _ a => ⟨a, rfl⟩

instance [h : S.IsCrudeSubgroup₂ x] [k : S.IsCrudeSubgroup₂ y] : S.IsCrudeSubgroup₂ fun i => (P i).sum (x i) (y i) := h.sum k

theorem IsCrudeSubgroupOn.near (h : S.IsCrudeSubgroupOn ι x) (k : S.Short fun i => dist (x i) (x' i)) : S.IsCrudeSubgroupOn ι x' :=
  ⟨h.zero.near_right k, (h.self.near_left k).near_right k, h.neg.near_left k⟩

theorem IsCrudeSubgroup₂.near (h : S.IsCrudeSubgroup₂ x) (k : S.Short fun i => dist (x i) (x' i)) : S.IsCrudeSubgroup₂ x' :=
  ⟨h.zero.near_right k, (h.self.near_left k).near_right k, h.neg.near_left k⟩

theorem IsCrudeSubgroupOn.relabel (h : S.IsCrudeSubgroupOn ι x) (e : ∀ i, A i ≃+ B i) :
    S.IsCrudeSubgroupOn (fun i => (e i : A i →+ B i).comp (ι i)) fun i => (P i).relabel (e i).toEquiv (x i) where
  zero := h.zero.relabel_right fun i => (e i).toEquiv
  self := ((h.self.relabel_right fun i => (e i).toEquiv).relabel_left fun i => (e i).toEquiv).congr (by simp)
  neg := ((h.to_neg fun i => (e i : A i →+ B i)).relabel_left fun i => (e i).toEquiv).congr (by simp)

theorem IsCrudeSubgroup₂.relabel (h : S.IsCrudeSubgroup₂ x) (e : ∀ i, A i ≃+ B i) :
    S.IsCrudeSubgroup₂ fun i => (P i).relabel (e i).toEquiv (x i) :=
  ((h.on fun _ => .id _).relabel e).isCrudeSubgroup fun i => (e i).surjective

theorem IsCrudeSubgroup₂.pull {J : Type*} {T : Scale J} (h : S.IsCrudeSubgroup₂ x) (p : J → I)
    (le : ∀ {f}, S.Small f → T.Small fun j => f (p j)) : T.IsCrudeSubgroup₂ fun j => x (p j) :=
  ⟨h.zero.pull p le, h.self.pull p le, h.neg.pull p le⟩

instance isCrudeSubgroup_zero : S.IsCrudeSubgroup₂ fun i => (0 : (P i).Point (A i)) :=
  ⟨.zero_zero _, .zero_zero _, .of_eq_zero (by simp)⟩

instance isCrudeSubgroup_neg : S.IsCrudeSubgroup₂ fun i => (P i).neg (A i) := ⟨.of_eq_zero (by simp), .neg_neg _, .neg_neg _⟩

instance isCrudeSubgroup_subgroupPointNoise (K : ∀ i, AddSubgroup (A i)) : S.IsCrudeSubgroup₂ fun i => (P i).subgroupPointNoise (K i) where
  zero := .of_eq_zero fun i => (P i).noise_shearDist_zero_infoSubWhole _ (QuotientAddGroup.mk' (K i))
  self := .of_eq_zero fun i => (Points.shearDist_coneAdd_neg ..).trans <|
    (P i).shearDist_info_info _ (isUniform_mk _) (QuotientAddGroup.mk' (K i)) fun _ _ => id
  neg := .of_eq_zero fun i => (P i).noise_shearDist_infoSubWhole_neg ..

theorem Arrow.isCrudeSubgroup_of_short (h : S.Arrow (fun _ a => a) x x) (K : ∀ i, AddSubgroup (A i))
    (tight : S.Short fun i => ‖x i ∔ (P i).infoMod (K i)‖) : S.IsCrudeSubgroup₂ x := by
  have a := h.coneAdd (x' := fun i => (P i).infoMod (K i)) (y' := fun _ => 0)
    (.of_eq_zero fun i => (P i).shearDist_info_zero ..)
  have b := h.coneAdd (isCrudeSubgroup_subgroupPointNoise K).zero
  simp only [coneAdd_zero] at a b
  refine ⟨a.near_left (by simpa [EuclideanCone.norm_def] using tight), h, b.near_right (tight.mono (fun _ => dist_nonneg) fun i => ?_)⟩
  rw [Points.subgroupPointNoise, ← Points.coneAdd_neg_assoc, ← (P i).dist_coneAdd_whole, Points.coneAdd_neg_whole]
  simp [EuclideanCone.norm_def]

theorem Arrow.neg_of_leftInverse (h : S.Arrow θ x y) (k : S.IsCrudeSubgroup₂ y) (f : ∀ i, B i →+ A i)
    (inv : ∀ i a, f i (θ i a) = a) : S.Arrow (fun _ a => a) x fun i => (P i).neg _ :=
  (h.trans (k.to_neg f)).congr inv

theorem Arrow.zero_of_surjective {f : ∀ i, A i →+ B i} (h : S.Arrow (fun i a => f i a) x y) (k : S.IsCrudeSubgroup₂ x)
    (onto : ∀ i, Function.Surjective (f i)) : S.Arrow (fun _ a => a) (fun _ => 0) y := by
  choose g hg using onto
  exact ((k.from_zero g).trans h).congr hg

end FontaineMazurTheory.Fine.Scale
