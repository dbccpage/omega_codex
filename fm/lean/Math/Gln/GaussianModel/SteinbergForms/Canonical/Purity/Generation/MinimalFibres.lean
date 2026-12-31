import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.ThinCell
import Gln.GaussianModel.Foundations.Limit.StrictConstants

namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Generate
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open SteinbergForms.Atom (rg)
open Lin.Map (image_le_iff image_mono image_comp)
open Finset (univ mem_univ le_sup_of_le)
variable [SteinbergRankThree.Datum] {n m N : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {α ι : Type} [Finite α] [Finite ι]
  {S T U V : Set Site} {b c d e k t u w γ δ ε η θ Θ ν ρ : ℝ} {κ : Y.Pt → Bop K} {B : Y.Pt → K.Sub Unit} {q : Bop K}
set_option linter.unusedSectionVars false

namespace Net
variable (A : Net X s U m N k ε η) (a : Fin (m + 1))

noncomputable def coeff := (A.slides a).choose_spec.2.2.choose

noncomputable def family := (A.slides a).choose_spec.2.2.choose_spec.choose

theorem spec : (∀ l, (A.coeff a l).On (A.sites a)) ∧ Fam Y (A.sites a) (A.family a) ∧ IsExpr X (A.family a) ∧
    ∀ u ∈ Set.Ioc 0 ((n + 1) * N * k), dist (Generate.ideal Y s (A.coeff a) (A.family a) (k + u)) (op Y s u (k + u) (A.F a)).range ≤ η * size Y s k :=
  (A.slides a).choose_spec.2.2.choose_spec.choose_spec

noncomputable def cut (I : K.Mod (Fin (Y.dim (level s n (k + ε * k))))) := univ.sup fun a => sub (Generate.ideal Y s (A.coeff a) (A.family a) _) ⊓ I

theorem cut_le (I) : A.cut I ≤ I := Finset.sup_le fun _ _ => inf_le_right

theorem lies_cut {I} (c : U.Countable) (d : Disjoint Y.sites U) (l : Y.sites ∪ U ⊆ S) (o : Lies S I) : Lies S (A.cut I) :=
  Class.finsetSup _ fun a _ => Class.inf _ (lies_sub.2 (On.mono (on_ideal ((A.spec a).2.1.mono (A.subset a)) c d fun l => ((A.spec a).1 l).mono (A.subset a)) l)) o

theorem nearly_cut {I} (h : Nearly c e (R Y s (k + ε * k)) I) (d : Disjoint Y.sites U) (p : 0 ≤ η * k) (l : ε * k ∈ Set.Ioc 0 ((n + 1) * N * k)) :
    Nearly (η * k + (m + 1) * c) (η * size Y s k + (m + 1) * (η * size Y s k + e)) (R Y s _) (A.cut I) := by
  refine ((nearly_of_gens A.spans p (lat_le_ball _)).trans (nearly_sup (d := 0 + c) (e := η * size Y s k + e) (fun a => ?_) univ)).mono (by simp) (by simp)
  exact (((Nearly.nearly_zero_excess _ _).mono le_rfl ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le ((A.spec a).2.2.2 _ l)))).of_le_left (span_le_iff.1 (by simp))).inf
    (h.of_le_left ((A.form_F d a).im_le _ _))

def SlidingConclusion (u ρ : ℝ) : Prop := ∀ a {V B κ q ν b t δ M} {z : Bop K}, Trivial s V B κ q ν (k + u) b t δ ρ → Disjoint U V → On (U ∪ V) M →
  (Y.gauss.mean fun y => exc M (A.family a y ⊔ B y)) ≤ ρ * ν → z.On Y.sitesᶜ → (rg z ≤ univ.sup fun l => (Bop.val (A.coeff a l)).image M) →
    exc (op Y s b t fun _ => z).range ((op Y s u t (A.F a * (κ * fun _ => q))).range ⊔ sec Y s t B) ≤ ν * (m * (δ + η * size Y s k) + η * size Y s k)

theorem eventually_slidingConclusion (c : U.Countable) (d : Disjoint Y.sites U) (l : u ∈ Set.Ioc 0 ((n + 1) * N * k)) (p : 0 < η * size Y s k) : ∀ᶠ ρ in 𝓝 0, A.SlidingConclusion u ρ :=
  eventually_all.2 fun a => by
    simpa only [Fintype.card_fin] using eventually_slides ((A.spec a).2.1.mono (A.subset a)) c d (fun l => ((A.spec a).1 l).mono (A.subset a)) (A.form_F d a)
      (fun y => (A.on_F a y).mono (A.subset a)) ((A.spec a).2.2.2 u l) p

end Net
namespace Generate

theorem exists_spare (c : U.Countable) : ∃ W : Set Site, W.Countable ∧ Disjoint U W ∧ ∀ {M : K.Mod Unit} {S}, M ≤ ball 0 → Lies S M → S ⊆ U → ∃ c : Bop K, c.On (S ∪ W) ∧ c.lattice = M := by
  obtain ⟨W, w, big, far⟩ := GaussianFoundations.Limit.exists_infinite c
  replace far := far.symm
  refine ⟨W, w, far, fun {M S} i o le => ?_⟩
  obtain ⟨x, -, rfl⟩ := exists_const i Set.countable_empty (Lies.mono o (by simp))
  obtain ⟨T, t, k⟩ := exists_on (Bop.val x).graph
  obtain ⟨g, fix, into⟩ := GaussianFoundations.Limit.exists_into (F := W) (c.mono le) t (by rwa [(far.mono_left le).sdiff_eq_right])
  exact ⟨g • x, (Bop.On.perm k g).mono (by grw [into, Set.inter_subset_right]), by simpa using Lies.fixed o fix⟩

theorem comp_diag {f : K.Map Unit Unit} {σ : K.Map ι Unit} (i : Indep f.graph σ.graph) : σ.comp (Maass.Reduction.ValuationRanks.Valuations.diag ι f) = f.comp σ := by
  ext1 x; simpa [Maass.Reduction.ValuationRanks.Valuations.diag_apply] using Maass.Reduction.ValuationRanks.Valuations.apply_diag i.symm x

theorem dep_convex {M : K.Mod ι} (i : M ≤ ball 0) (Z) (p : 0 ≤ t) (l : t ≤ θ) : θ * dep t M (sub Z) ≤ t * dep θ M (sub Z) := by
  have j : (ball t : K.Mod ι) ≤ ball 0 := ball_le_ball p
  have a := dep_split (θ := θ) i i (sub Z)
  have b := dep_split (θ := t) i i (sub Z)
  have c := dep_split (θ := θ) j j (M ⊔ sub Z)
  have d : dep θ (ball t) (M ⊔ sub Z) ≤ (θ - t) * gens (ball t) (M ⊔ sub Z) := by
    simpa [dep_eq j, sup_comm] using len_sup_twist_le (ball t) (M ⊔ sub Z) (sub_nonneg.2 l)
  rw [show dep θ (ball 0) (ball t ⊔ (M ⊔ sub Z)) = dep t (ball 0) (M ⊔ sub Z) by rw [dep, ← sup_assoc, sup_of_le_right (ball_le_ball (K := K) (ι := ι) l), dep]] at c
  rw [dep_ball (p.trans l)] at a; rw [dep_ball p] at b
  nlinarith [mul_le_mul_of_nonneg_left (gens_le_dep p i Z) (sub_nonneg.2 l), mul_le_mul_of_nonneg_left d p]

theorem dep_part {f : K.Map ι ι} {M} (i : f.act (ball 0) ≤ ball 0) (j : M ≤ ball 0) (Z) (p : 0 ≤ θ) (l : θ ≤ Θ) :
    Θ * dep Θ (f.act M) (sub Z) ≤ Θ * dep θ M (sub (f.preimage Z)) + (Θ - θ) * dep Θ (f.act (ball 0)) (sub Z) := by
  have q := p.trans l
  grw [dep_step q (f.act M) (twist_le_ball p i), dep_twist p i, mul_add, dep_convex i Z (sub_nonneg.2 l) (sub_le_self _ p),
    dep_image i j (N := ball θ ⊔ sub (f.preimage Z)) (by rw [act_sup, act_ball, ← preact_sub]; exact sup_le_sup_left (act_le_iff.2 le_rfl) _)]
  rw [dep, ← sup_assoc, sup_of_le_right (ball_le_ball (K := K) (ι := ι) l)]; rfl

namespace FrameQuotientSections
variable {F : α → Y.Pt → K.Sub Unit} (Z : FrameQuotientSections Y s T V F B ν (k + ε * k) Θ γ ρ) {I : K.Mod (Fin (Y.dim (level s n (k + ε * k))))}

noncomputable def lift (I) := move Z.g (Z.σ.act I)

noncomputable def length (I) := Y.gauss.mean fun y => dep Θ (Z.lift I) (sub (B y))

theorem lift_mono : Monotone Z.lift := fun _ _ l => (move _).mono (act_mono _ l)

theorem lift_le (i : I ≤ R Y s _) : Z.lift I ≤ ball 0 := move_le_ball.2 ((act_mono _ (i.trans (lat_le_ball _))).trans Z.integral)

theorem lies_lift (l : S ⊆ T) (o : Lies (Y.sites ∪ S) I) : Lies (S ∪ V) (Z.lift I) :=
  Lies.mono (Lies.image (Lies.act (Lies.mono o (Set.union_subset_union_left S Z.sites.1)) (On.inl Z.on)) _) <| by
    grw [Set.image_union, Set.EqOn.image_eq_self (s := S) fun x m => Z.fix x (l m), Z.sites.2.1, Set.union_comm]

theorem exists_metric (h : Trivial s V B κ q ν (k + u) b (t + k) e ρ) (far : Disjoint (Y.sites ∪ V) T) (cT : T.Countable) (lS : S ⊆ T) (i : I ≤ R Y s _) (o : Lies (Y.sites ∪ S) I)
    (pν : 0 < ν) (r : ∀ y, exc ⊤ (B y) ≤ ν) (top : b ≤ t) (p : 0 < θ) (l : θ ≤ Θ) (long : ν * (Θ * (1 - δ)) ≤ Z.length I) :
    ∃ (W : _) (M : Metric Y s W b u), V ⊆ W ∧ Disjoint (T \ S) W ∧ M.B = B ∧ M.ν = ν ∧ ∀ {U} (A : Net X s U m N k ε η), U ⊆ T \ S → A.SlidingConclusion u ρ → (∀ a, A.family a ∈ Set.range F) →
      Z.length I ≤ Z.length (A.cut I) + ν * θ * δ → M.Serves A θ (m * (e + η * size Y s k) + η * size Y s k) (2 * δ) := by
  have := h.disjoint
  have lies := Z.lies_lift lS o
  obtain ⟨W₁, c₁, d₁, H₁⟩ := exists_spare (K := K) ((Y.countable.union cT).union h.countable)
  obtain ⟨W₂, c₂, d₂, H₂⟩ := exists_spare (K := K) (((Y.countable.union cT).union h.countable).union c₁)
  obtain ⟨φ, oφ, eq⟩ := H₁ (Z.lift_le i) lies (by gcongr; exact le_sup_of_le_right lS)
  have iφ := eq.trans_le (Z.lift_le i)
  have sub : V ⊆ S ∪ V ∪ W₁ ∪ W₂ := by sites
  have fq : Form Y s 0 fun _ => q := .const h.source.1 (h.source.2.1.mono h.disjoint.subset_compl_left)
  refine ⟨_, ⟨B, φ, κ * fun _ => q, ν, t, (((cT.mono lS).union h.countable).union c₁).union c₂, by sites, h.fam.mono sub, pν, r, iφ, oφ.mono le_sup_left, top, (h.form.mul fq).mono, ?_⟩,
    sub, by sites, rfl, rfl, fun {U} A lU slid mem flat => ?_⟩
  · grw [h.form.op_mul fq u u t, Lin.Map.range, image_comp, Lin.Map.rk_image_le, ← Lin.Map.range, ← (fq.acts u u).image_frame,
      image_const h.source.2.1 h.disjoint (On.compl (Y.on_frame _) h.disjoint.symm) le_rfl, ← excess_bot₂, excess_inf_pow₂ (Y.on_frame _) (Class.bot _) (On.compl (on_range₂ h.source.2.1) h.disjoint), excess_bot₂]
    exact mul_le_mul_of_nonneg_right h.source.2.2 (rk_nonneg _)
  have inT (a) : A.sites a ⊆ T := (A.subset a).trans (lU.trans Set.sdiff_subset)
  have dY (a) : Disjoint Y.sites (A.sites a) := far.mono le_sup_left (inT a)
  let J (a) := ValuedField.sub (Generate.ideal Y s (A.coeff a) (A.family a) _) ⊓ I
  choose z oz hz using fun a => H₂ (M := ball 0 ⊓ (Bop.val φ).submodulePreimage (Z.lift (J a))) (S := A.sites a ∪ S ∪ V ∪ W₁) inf_le_left
    (Class.inf _ (lies_ball ..) (Lies.lies_submodulePreimage (Lies.inl (Z.lies_lift (Set.union_subset (inT a) lS) (Class.inf _
      (lies_sub.2 (On.mono (on_ideal (A.spec a).2.1 (cT.mono (inT a)) (dY a) (A.spec a).1) (sup_le_sup_left le_sup_left _))) (Lies.mono o (sup_le_sup_left le_sup_right _)))))
      (oφ.mono (by gcongr; simp)))) (by gcongr ?_ ∪ _ ∪ _; exact le_sup_of_le_right (Set.union_subset (inT a) lS))
  have image (a) : (Bop.val φ).act (z a).lattice = Z.lift (J a) := by rw [hz, act_inf_preact]; exact inf_eq_right.2 ((Z.lift_mono inf_le_right).trans eq.ge)
  refine ⟨z, fun a => ⟨(hz a).trans_le inf_le_left, (oz a).mono (by simp only [Set.union_assoc]; rfl), ?_⟩, ?_⟩
  · obtain ⟨j, same⟩ := mem a
    have x := inT a
    refine slid a h (by sites) (On.mono (On.image (Class.HasMap.image (On.inl Z.on) (On.mono ((A.spec a).2.1.reads.on_sections (cT.mono x) (A.spec a).2.1.on)
      (Set.union_subset_union_left _ Z.sites.1))) _) ?_) (same ▸ Z.values j) ((oφ.mono (by sites)).mul ((oz a).mono (by sites))) ?_
    · grw [Set.image_union, Set.EqOn.image_eq_self (s := A.sites a) (f := Z.g) fun _ m => Z.fix _ (x m), Z.sites.2.1, A.subset, Set.union_comm]
    have k : rg (φ * z a) = span (Z.lift (J a)) := by rw [← image, ← lattice_mul, Bop.lattice, span_act, span_ball]
    grw [k, lift, show J a ≤ _ from inf_le_left, span_move, span_act, span_sub, ideal, SteinbergForms.Sections.image_finsetSup, Hom.map_finsetSup]
    refine Finset.sup_mono_fun fun l _ => ?_
    have oc := (A.spec a).1 l
    grw [op, Y.act_const _ (oc.mono (dY a).subset_compl_left), image_comp, Form.one.image_sec (A.spec a).2.1 .one _ _, ← image_comp,
      comp_diag (On.indep oc Z.on (Z.sites.2.2.mono_left x)), image_comp, Hom.map_image, ← Bop.val_perm, oc.fixed fun _ m => Z.fix _ (x m)]
  have pΘ := p.trans_le l
  have k := Y.gauss.mean.mono fun y => dep_part iφ (Finset.sup_le (s := univ) fun a _ => (hz a).trans_le inf_le_left) (B y) p.le l
  rw [Weight.map_add, Weight.const_mul, Weight.const_mul, Weight.const_mul, ← Bop.lattice, eq, show (Bop.val φ).act _ = Z.lift (A.cut I) by
    simp only [act_finsetSup, image, lift, Net.cut, Hom.map_finsetSup, J], ← length, ← length] at k
  exact le_of_mul_le_mul_left (by unfold Metric.ker; linear_combination k + Θ * flat + θ * long) pΘ

theorem exists_plateau {β : Type} [Fintype β] {J : ℕ} {U : Fin J → Set Site} (A : ∀ j, β → Σ W, Net X s W m N k ε η) (sub : ∀ j i, (A j i).1 ⊆ U j) (c : ∀ j, (U j).Countable)
    (d : ∀ j, Disjoint Y.sites (U j)) (r : ∀ y, exc ⊤ (B y) ≤ ν) (pη : 0 ≤ η) (pk : 0 ≤ k) (pΘ : 0 ≤ Θ) (l : ε * k ∈ Set.Ioc 0 ((n + 1) * N * k)) (big : Θ * ν < J * δ) :
    letI C : ℝ := (1 + Fintype.card β * (2 * m + 3)) ^ J
    ∃ j, ∃ I ≤ R Y s _, Lies (Y.sites ∪ ⋃ i < j, U i) I ∧ Nearly (C * η * k) (C * η * size Y s k) (R Y s _) I ∧ ∀ i, Z.length I ≤ Z.length ((A j i).2.cut I) + δ := by
  by_contra! none
  have size := rk_nonneg (Y.frame (level s n k))
  have one : (1 : ℝ) ≤ 1 + Fintype.card β * (2 * m + 3) := le_add_of_nonneg_right (by positivity)
  have chain (j : ℕ) (le : j ≤ J) : letI C : ℝ := (1 + Fintype.card β * (2 * m + 3)) ^ j
      ∃ I ≤ R Y s _, Lies (Y.sites ∪ ⋃ (i : Fin J) (_ : i < j), U i) I ∧ Nearly (C * η * k) (C * η * Generate.size Y s k) (R Y s _) I ∧ Z.length I + j * δ ≤ Θ * ν := by
    induction j with
    | zero =>
      refine ⟨_, le_rfl, lies_lat.2 (On.inl (Y.on_frame _)), (Nearly.refl _).mono (by positivity) (by positivity), ?_⟩
      simpa [length] using Y.gauss.mean.mono fun y => (dep_le pΘ (Z.lift (R Y s _)) (B y)).trans (mul_le_mul_of_nonneg_left (r y) pΘ)
    | succ j ih =>
      obtain ⟨I, i, o, near, short⟩ := ih (by omega)
      have grow := pow_le_pow_right₀ one (show j ≤ J by omega)
      obtain ⟨x, drop⟩ := none ⟨j, le⟩ I i o (near.mono (by gcongr ?_ * _ * _) (by gcongr ?_ * _ * _))
      have low := one_le_pow₀ (n := j) one
      replace o : Lies (Y.sites ∪ ⋃ (i : Fin J) (_ : i < j + 1), U i) I := Lies.mono o <| Set.union_subset_union_right _ <|
        Set.iUnion₂_subset fun i h => Set.subset_iUnion₂ (s := fun (i : Fin J) (_ : i < j + 1) => U i) i (Nat.lt_succ_of_lt h)
      refine ⟨R Y s _ ⊓ univ.inf fun x => (A ⟨j, le⟩ x).2.cut I, inf_le_left, Class.inf _ (lies_lat.2 (On.inl (Y.on_frame _))) (Class.finsetInf _ fun x _ =>
        Net.lies_cut _ ((c _).mono (sub _ x)) ((d _).mono_right (sub _ x)) (sup_le_sup_left (Set.subset_iUnion₂_of_subset ⟨j, le⟩ j.lt_succ_self (sub _ x)) _) o),
        (nearly_inf (fun x => Net.nearly_cut _ near ((d _).mono_right (sub _ x)) (by positivity) l) univ).inf_self.mono ?_ ?_, ?_⟩
      · rw [pow_succ, Finset.card_univ]; linear_combination (Fintype.card β * (m + 2) + 1) * (η * k) * low + (Fintype.card β * (m + 1) + 1 : ℝ) * mul_nonneg pη pk
      · rw [pow_succ, Finset.card_univ]; linear_combination (Fintype.card β * (m + 2) + 1) * (η * Generate.size Y s k) * low + mul_nonneg pη size
      have : Z.length (R Y s _ ⊓ univ.inf fun x => (A ⟨j, le⟩ x).2.cut I) ≤ Z.length ((A ⟨j, le⟩ x).2.cut I) :=
        Weight.mono _ fun y => dep_mono (Z.lift_mono (inf_le_of_right_le (Finset.inf_le (mem_univ x)))) le_rfl
      push_cast; linarith
  obtain ⟨I, -, -, -, short⟩ := chain J le_rfl
  linarith [show 0 ≤ Z.length I from Weight.nonneg _ fun _ => dep_nonneg ..]

end FrameQuotientSections
end Generate
end SteinbergForms.Canonical.Folding
