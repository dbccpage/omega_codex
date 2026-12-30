import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.JetApproximation
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.SurjectiveCombination
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.Frames
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.Main

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half hiding slash canon gap spread decayingWeightFunction
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology MeasureTheory MulOpposite Function
open SteinbergRankThree (AdicField Bop)
open scoped NNReal Pointwise

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Label K SquareLeaf (Fin 2 → Γ) (Fin 2 → LeafGroup)} {S : Set Site}
  {w v η : Width} {α β : Cell 𝔾} {Φ Ψ : L.End} {U : Finset Gd}

omit [Datum] in
theorem mul_eq_of_range {e a : Bop K} (i : e * e = e) (l : (Bop.val a).range ≤ (Bop.val e).range) : e * a = a :=
  Bop.val_injective <| DFunLike.ext _ _ fun x => by
    obtain ⟨y, -, h⟩ := Lin.Map.mem_image.1 (l (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
    exact (congrArg (Bop.val e) h).symm.trans (congr(Bop.val $i y).trans h)

variable (L w α β U) in
structure Copy where
  own : Label K SquareLeaf (Fin 2 → Γ) (Fin 2 → LeafGroup)
  T : own.Source (canonical₂ fun _ => w)
  F : Fin 2 → Frame K 𝔾 Point
  pair : Pair T F
  apart : Pairwise fun k k' => Disjoint (F k).sites (F k').sites
  sites : Set Site
  countable : sites.Countable
  subset : T.sites ⊆ sites
  far : Disjoint sites L.allSites
  (e p : Bop K)
  on_e : e.On (sites \ T.sites)
  on_p : p.On sites
  norm : ‖e * p‖ ≤ 1
  e_mul_e : e * e = e
  p_mul_p : p * p = p
  commute : Commute e p
  half : 1 / 2 ≤ e.rank
  range : (Bop.val p).range = T.space
  Φ : U → L.End
  piece : ∀ u, Piece L sites (op p • T.sec) (wide w) (α.about u.1) β (Φ u)
  into : ∀ u, L.left p * Φ u = Φ u

def Copy.power (X : Copy L w α β U) (e : Bop K) (n : ℕ) : L.End := L.left e * (∑ u, X.Φ u) ^ n * L.left X.p

def Copy.Onto (X : Copy L w α β U) (n : ℕ) (Z : Set (Fin 2 → LeafGroup)) (Y : Set SquareLeaf) : Prop :=
  ∃ C u, Small L.toCuts X.sites Z Y u C ∧ Small L.toCuts X.sites Z Y (-1) (X.power X.e n * C - L.left (X.e * X.p))

theorem exists_centres {r} (h : 1 < r) (R) : ∃ s ⊆ region SquareLeaf R, s.Finite ∧ ∀ y ∈ region SquareLeaf R, ∃ x ∈ s, ball₂ r y ⊆ ball₂ (r * r) x := by
  obtain ⟨p, fine⟩ := Tube.exists_polarisation h
  obtain ⟨s, fin, near, top⟩ := fine.exists.choose_spec R
  obtain ⟨t, sub, bij⟩ := Set.exists_subset_bijOn (region SquareLeaf R) fun z => {θ ∈ s | ‖θ z‖₊ = p.ω z}
  refine ⟨t, sub, .of_injOn (fun z _ => Set.sep_subset s _) bij.injOn fin.finite_subsets, fun y m => (bij.surjOn ⟨y, m, rfl⟩).imp fun x => .imp_right fun e z l k j => ?_⟩
  obtain ⟨θ, i⟩ := top y m
  have big {z} (e : ‖θ z‖₊ = p.ω z) : (ℓ : ℝ≥0)⁻¹ < ‖θ z‖₊ / p.ω z := by rw [e, div_self (fine.ample.1 z).ne']; exact inv_lt_one_of_one_lt₀ one_lt_ell
  exact (Lam.spread_triangle ..).trans (mul_le_mul' ((near θ i.1).2 x y (big (e.ge i).2) (big i.2) k j) (l k j))

variable [Lower L.toJets]

theorem exists_copy [HasLabels K] {R M r N} (big : 1 < r) (trials : Trials R (r * r) M N) (pos : η.Pos) (le : η ≤ w) (thick : ∀ j, w j ≤ M * η j) {V : Set Gd}
    (o : IsOpen V) (margin : ∀ u ∈ U, ∀ v ∈ V, ∀ p ∈ β, ((v * u : Gd) * p.1, fun j => p.2 j + 2 * η j) ∈ α.about u) {W} (c : IsCompact W)
    (good : ∀ g ∈ W, Good V N U g) {n} (ne : n ≠ 0) {A : Set Site} (a : A.Countable) (root : L.allSites ⊆ A) :
    ∃ X : Copy L w α β U, Disjoint A X.sites ∧ ∀ g ∈ W, ∀ y ∈ region SquareLeaf R, ∃ Z ∈ 𝓝 g, X.Onto n Z (ball₂ r y) := by
  obtain ⟨L', -, -, T, F, pair, -, apart⟩ := exists_pairs K (ι := Unit) (w := fun _ _ => w) (fun _ _ j => (pos j).trans_le (le j)) isCompact_empty a
  obtain ⟨pair, dT⟩ := pair ()
  replace apart := apart () ()
  generalize T () = T, F () = F at pair dT apart
  obtain ⟨p, off, np, idem, range⟩ := Bop.exists_proj_off a (GaussianFoundations.On.mono T.on_space dT.subset_compl_left)
  obtain ⟨S, cS, dS, sub, onp⟩ : ∃ S : Set Site, S.Countable ∧ Disjoint A S ∧ T.sites ⊆ S ∧ p.On S :=
    let ⟨S, c, o⟩ := p.exists_on
    ⟨T.sites ∪ S \ A, T.countable.union (c.mono Set.sdiff_subset), dT.union_right Set.disjoint_sdiff_right, le_sup_left, (o.inter off).mono le_sup_right⟩
  have far := (dS.mono_left root).symm
  obtain ⟨t, bd⟩ := Label.exists_le_of_mem (Submodule.smul_mem _ (op p) T.sec_mem) (metric₂_eq (σ := σ) w ▸ .pi fun _ => isMetric_metric w) (keeps_weight w)
  let G : L'.Fun := op (dilate K (-t)) • op p • T.sec
  have away : Away L S G := ⟨fun z => (((T.on_sec z).mono sub).mul onp).mul (SteinbergRankThree.on_scalarOp ..), T.chart_subset.trans sub, far⟩
  replace bd : L'.Le G fun i _ => weight w i := (bd.smul (norm_dilate (-t)).le).trans fun _ _ _ => by simp [size_neg]
  obtain ⟨R₁, ball⟩ := exists_ball_subset (r * r) R
  obtain ⟨B', -, inv⟩ := (small_peak (L := L) ∅ w R₁).exists
  let h := leftHom far
  have pp : L.left p * L.left p = L.left p := (h.map_mul ⟨p, onp⟩ ⟨p, onp⟩).symm.trans (congrArg L.left idem)
  have central {S Φ} (d : Disjoint S L.allSites) (k : Word L.toCuts S Φ) := (Word.fn (S := ∅) (isMult_peak₂ w).1).commute k (by simp) (by simp) d
  obtain ⟨s, rs, fin, centres⟩ := exists_centres big R
  have near (y : s) (g : W) : ∃ Z ∈ 𝓝 g.1, ∃ Ψ, Factors L S G (wide w) α β Ψ U ∧
      Small L.toCuts S Z (ball₂ (r * r) y) (-1 - B') (L.left p * Ψ - L.mul (peak₂ w) * L.left p) := by
    let b (z) : onSites K S := ⟨dilate K t * T.inv z, (SteinbergRankThree.on_scalarOp ..).mul ((T.on_inv z).mono sub)⟩
    choose u l using fun z => Jets.exists_norm_le_rpow (b z).1
    choose Z nhd Ψ f small using fun z => exists_near trials away (T.label_subset.trans sub) bd pos le thick o margin (good g g.2) (rs y.2) z (-1 - B' - u z)
    refine ⟨⋂ z ∈ T.points, Z z, (biInter_finset_mem _).2 fun z _ => nhd z, _, .sum (s := T.points) fun z => (f z).left le_rfl far (b z).2, ?_⟩
    have e : ∑ z ∈ T.points, L.left (b z) * L.left (G z) = L.left p := by
      refine .trans ?_ (congrArg L.left (mul_eq_of_range T.proj_mul_proj range.le))
      have sum : h (∑ z ∈ T.points, b z * ⟨G z, away.sites z⟩) = ∑ z ∈ T.points, L.left (b z) * L.left (G z) := by simp only [map_sum, map_mul]; rfl
      refine sum.symm.trans (congrArg L.left ?_)
      rw [AddSubmonoidClass.coe_finsetSum, Label.Source.proj, T.code_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => show dilate K t * T.inv z * (T.sec z * p * dilate K (-t)) = _ by
        rw [mul_assoc, (commute_dilate t _).eq]; simp [mul_assoc, ← dilate_add]
    convert ((Small.left (t := 0) onp far (by simpa)).mul (.sum (u := -1 - B') (F := T.points) fun z m =>
      ((Small.left (b z).2 far (l z)).mul (small z)).mono (by simp) (Set.iInter₂_subset (s := fun z (_ : z ∈ T.points) => Z z) z m))).mono (zero_add _).le using 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← (central far (.left (b _).2)).left_comm]
    rw [← Finset.mul_sum _ _ (L.mul _), e, ← (central far (.left onp)).left_comm, pp]
  choose Z nhd Ψ fac small using near
  choose E cover using fun y => c.elim_nhds_subcover' (fun g m => interior (Z y ⟨g, m⟩)) fun g m => interior_mem_nhds.2 (nhd y ⟨g, m⟩)
  have := fin.to_subtype
  obtain ⟨J, ⟨x⟩⟩ := Finite.exists_equiv_fin (Σ y, E y)
  obtain ⟨S', cS', d', ⟨X⟩⟩ := exists_shift K (n * J).succ_pos (a.union cS)
  obtain ⟨dA, d⟩ := Set.disjoint_union_left.1 d'
  have far' := (dA.mono_left root).symm
  have all := far.union_left far'
  let X' : Shift K (S ∪ S') _ :=
    { X with on_t := X.on_t.mono le_sup_right, on_t' := X.on_t'.mono le_sup_right, on_e := X.on_e.mono le_sup_right, on_Δ x := (X.on_Δ x).mono le_sup_right }
  replace fac (l) := fac (x.symm l).1 (x.symm l).2
  obtain ⟨B, pB, top⟩ := ((eventually_ge_atTop (-B')).and (eventually_all.2 fun l => ((fac l).left le_rfl far onp).small R₁)).exists
  have coef (l : Fin J) : (dilate K (-(B + B' + 1) * l ^ 2) * X.t ^ l.1).On S' := (SteinbergRankThree.on_scalarOp ..).mul ((onSites K S').pow_mem X.on_t _)
  obtain ⟨Φ, piece, sum⟩ := Factors.sum (s := .univ) fun l => (fac l).left le_sup_left all ((coef l).mono le_sup_right)
  refine ⟨⟨L', T, F, pair, apart, S ∪ S', cS.union cS', sub.trans le_sup_left, all, X.e, p, X.on_e.mono (Set.subset_sdiff.2 ⟨le_sup_right, (d.mono_left sub).symm⟩),
    onp.mono le_sup_left, (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) X.norm_e).trans np), X.idem, idem, X.on_e.commute onp d.symm, X.half, range, (L.left p * Φ ·),
    fun u => ?_, fun u => by rw [← mul_assoc, pp]⟩, dS.union_right dA, fun g m y ry => ?_⟩
  · have ⟨a, b, c, k⟩ := (piece u).left le_rfl all (onp.mono le_sup_left)
    refine ⟨a, b, c, fun o m => k o ?_⟩
    rw [smul_smul, ← (commute_dilate (-t) _).op.eq, mul_smul]; exact Submodule.smul_mem _ _ m
  obtain ⟨y', i, inside⟩ := centres y ry
  obtain ⟨g', j, k⟩ := Set.mem_iUnion₂.1 (cover ⟨y', i⟩ m)
  replace ball := inside.trans (ball y' (rs i))
  refine ⟨_, mem_interior_iff_mem_nhds.1 k, X'.onto all ne (Nat.le_succ _) (T := S) le_sup_left (fun k x => (Word.left (X.on_Δ x)).commute k d.symm far' far) onp np idem
    (X.on_t.commute onp d.symm) (X.on_t'.commute onp d.symm) (X.on_e.commute onp d.symm) (isMult_peak₂ w).1 (isMult_peak₂ w).2
    (fun i => funext fun z => mul_inv_cancel₀ (by simp [peak₂, movingJetFactor, Finset.prod_eq_zero_iff])) (neg_le_iff_add_nonneg.1 pB)
    ((inv.subset ball).mono le_rfl (Set.subset_univ _) (Set.empty_subset _)) (fun l => ((top l).subset ball).mono le_rfl (Set.subset_univ _)) (x ⟨⟨y', i⟩, g', j⟩)
    (by rw [x.symm_apply_apply]; exact (small ..).subset inside) ?_ ?_⟩
  · rw [← Finset.mul_sum, sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => ((Word.left onp).commute (.left (coef l)) d far far').left_comm _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
    simp only [pow_succ', ← Finset.mul_sum, ← mul_assoc, pp]

variable (L S w Φ) in
structure Homog : Prop where
  far : Disjoint S L.allSites
  word : Word L.toCuts S Φ
  bnd : ∃ c, IsBoundedOperator L.toCuts (fun i _ z => size c i * weight w i z) Φ
  acts : Acts L (canonical₂ fun _ => w) Φ

theorem same_add {w v : Fin 2 → Width} (a : 0 ≤ w) (b : 0 ≤ v) : (canonical₂ (σ := σ) (w + v)).Same (canonical₂ w * canonical₂ v) := by
  simpa using Tube.same_add_nsmul (σ := σ) a b 1

omit [Lower L.toJets] in
theorem act_congr {j j' : Cocycle σ SquareLeaf (Fin 2 → Γ)} (h : j.Same j') (γ) : L.act j γ = L.act j' γ := congrArg (· * L.push γ) (Jets.mul_congr (j.isMult γ) (h γ))

theorem Word.isLocal {μ} (h : Word L.toCuts S Φ) (d : Disjoint S L.allSites) (b : IsBoundedOperator L.toCuts μ Φ) : IsLocal L.toCuts μ Φ :=
  ⟨h.continuous d, fun m => (only (S := ∅) m).commute h (by simp) (by simp) d, fun m => (fn (S := ∅) m).commute h (by simp) (by simp) d, (b · ·)⟩

namespace Homog

theorem mul (h : Homog L S w Φ) (k : Homog L S v Ψ) (a : 0 ≤ w) (b : 0 ≤ v) : Homog L S (v + w) (Φ * Ψ) := by
  obtain ⟨⟨s, x⟩, t, y⟩ := And.intro h.bnd k.bnd
  refine ⟨h.far, h.word.mul k.word, ⟨s + t, (x.mul y ((IsMetric.size t).1.mul (isWeight_weight v))).mono
    ((eventually_all.2 fun j => scaledExponent_add (b j) (a j)).mono fun i e _ z => le_of_eq ?_)⟩, fun j γ s => ?_⟩
  · simp only [Pi.mul_apply, weight, canonicalWeightNorm, Pi.add_apply, e, pow_add, Finset.prod_mul_distrib, size_add]; ring
  erw [act_congr ((Cocycle.Same.refl j).mul (same_add (w := fun _ => v) (v := fun _ => w) (fun _ => b) fun _ => a)), ← mul_assoc]
  exact (h.acts ..).trans (congrArg Φ (k.acts ..))

theorem pow (h : Homog L S w Φ) (a : 0 ≤ w) {n : ℕ} (p : 0 < n) : Homog L S (n • w) (Φ ^ n) := by
  induction n, p using Nat.le_induction with
  | base => simpa
  | succ n _ k => rw [pow_succ', succ_nsmul]; exact h.mul k a (nsmul_nonneg a n)

theorem between (h : Homog L S w Φ) {a b : Bop K} (x : a.On S) (y : b.On S) : Homog L S w (L.left a * Φ * L.left b) := by
  obtain ⟨⟨s, p⟩, t, q⟩ := And.intro (Jets.exists_norm_le_rpow a) (Jets.exists_norm_le_rpow b)
  obtain ⟨c, k⟩ := h.bnd
  refine ⟨h.far, ((Word.left x).mul h.word).mul (.left y), ⟨s + c + t, (((bounded_left_of_norm_le x h.far p).mul k ((IsMetric.size c).1.mul (isWeight_weight w))).mul
    (bounded_left_of_norm_le y h.far q) (IsMetric.size t).1).mono (.of_forall fun _ _ _ => le_of_eq (by simp only [Pi.mul_apply, size_add]; ring))⟩, fun j γ s => ?_⟩
  exact congr($(commute_act_left x h.far _ γ) _).trans (congrArg (L.left a) ((h.acts ..).trans (congrArg Φ congr($(commute_act_left y h.far j γ) s))))

theorem isForm (h : Homog L S w Φ) : ∃ t, IsForm L (canonical₂ fun _ => w) (fun i g z => size t i * metric₂ (fun _ => w) i g z) Φ :=
  h.bnd.imp fun _ b => ⟨h.word.isLocal h.far (by rwa [metric₂_eq]), h.acts⟩

end Homog

theorem Word.mem_sections (h : Word L.toCuts S Φ) (d : Disjoint S L.allSites) {j j' s} (e : ∀ γ, L.act j' γ (Φ s) = Φ (L.act j γ s)) (m : s ∈ L.sections j) :
    Φ s ∈ L.sections j' := by
  have c {Z} (m : MeasurableSet Z) : L.only Z (Φ s) = Φ (L.only Z s) := congr($((only (S := ∅) m).commute h (by simp) (by simp) d) s)
  rw [Label.mem_sections] at m ⊢
  exact ⟨by rw [c .univ, m.1], fun γ => by rw [e, m.2, c (L.measurable_smul L.isOpen_window.measurableSet γ)]⟩

theorem left_mem_sections {a : Bop K} (o : a.On S) (d : Disjoint S L.allSites) {j s} (m : s ∈ L.sections j) : L.left a s ∈ L.sections j :=
  (Word.left o).mem_sections d (fun γ => congr($(commute_act_left o d j γ) s)) m

theorem Homog.mem_sections (h : Homog L S w Φ) (a : 0 ≤ w) {v : Fin 2 → Width} (b : 0 ≤ v) {s} (m : s ∈ L.sections (canonical₂ v)) :
    Φ s ∈ L.sections (canonical₂ (v + fun _ => w)) :=
  h.word.mem_sections h.far (fun γ => by rw [act_congr (same_add b fun _ => a)]; exact h.acts ..) m

theorem wide_nonneg (h : 0 ≤ w) : 0 ≤ wide w := smul_nonneg (Nat.cast_nonneg _) h

omit [Lower L.toJets] in
theorem Copy.homog (X : Copy L w α β U) (s : Finset U) : Homog L X.sites (wide w) (∑ u ∈ s, X.Φ u) := by
  have : Piece L X.sites (op X.p • X.T.sec) (wide w) α 0 (∑ u ∈ s, X.Φ u) := Finset.sum_induction _ (Piece L _ _ _ _ _) (fun _ _ => .add) .zero fun u _ =>
    { X.piece u with kills := fun _ _ _ _ => Edge.mem_ker.2 fun _ _ Z _ h => by simp [Set.eq_empty_of_forall_notMem fun g m => Cell.notMem_zero (h g m)] }
  exact ⟨X.far, this.1, this.2, this.3⟩

omit [Lower L.toJets] in
theorem Copy.left_mul (X : Copy L w α β U) {a b : Bop K} (x : a.On X.sites) (y : b.On X.sites) : L.left a * L.left b = L.left (a * b) :=
  ((leftHom X.far).map_mul ⟨a, x⟩ ⟨b, y⟩).symm

omit [Lower L.toJets] in
theorem Copy.ons (X : Copy L w α β U) : X.e.On X.sites ∧ (X.e * X.p).On X.sites := ⟨X.on_e.mono Set.sdiff_subset, (X.on_e.mono Set.sdiff_subset).mul X.on_p⟩

omit [Lower L.toJets] in
theorem Copy.idem (X : Copy L w α β U) : X.e * X.p * (X.e * X.p) = X.e * X.p := IsIdempotentElem.mul_of_commute X.commute X.e_mul_e X.p_mul_p

omit [Lower L.toJets] in
theorem Copy.p_mul (X : Copy L w α β U) {e : Bop K} (o : e.On X.sites) (c : Commute e X.p) (n) : L.left X.p * X.power e n = X.power e n := by
  rw [power, mul_assoc, ← mul_assoc, X.left_mul X.on_p o, ← c, ← X.left_mul o X.on_p, mul_assoc]
  congr 1
  cases n
  · simp [X.left_mul X.on_p X.on_p, X.p_mul_p]
  · simp only [pow_succ', ← mul_assoc, Finset.mul_sum, X.into]

variable {c n : ℕ} (X : Fin c → Copy L w α β U) (d : Pairwise fun a b => Disjoint (X a).sites (X b).sites) (o : 0 ≤ w) (p : 0 < n)

def row : Row L c (canonical₂ fun _ => n • wide w) (metric₂ fun _ => n • wide w) :=
  haveI h (a) := (((X a).homog .univ).pow (wide_nonneg o) p).between (X a).ons.1 (X a).on_p
  { Φ a := (X a).power (X a).e n
    e a := L.left ((X a).e * (X a).p)
    form a := (h a).isForm
    proj a := ⟨(Word.left (X a).ons.2).isLocal (X a).far ((bounded_left_of_norm_le (t := 0) (X a).ons.2 (X a).far (by simpa using (X a).norm)).mono (by simp)),
      fun j γ s => (mul_one j).symm ▸ congr($(commute_act_left (X a).ons.2 (X a).far j γ) s)⟩
    e_mul_e a := by rw [(X a).left_mul (X a).ons.2 (X a).ons.2, (X a).idem]
    e_mul a := by
      rw [← (X a).left_mul (X a).ons.1 (X a).on_p, mul_assoc, (X a).p_mul (X a).ons.1 (X a).commute]
      simp only [Copy.power, ← mul_assoc, (X a).left_mul (X a).ons.1 (X a).ons.1, (X a).e_mul_e]
    commute {a b} ne :=
      have k {Φ Ψ} (x : Word L.toCuts _ Φ) (y : Word L.toCuts _ Ψ) := x.commute y (d ne) (X a).far (X b).far
      ⟨k (h a).word (h b).word, k (h a).word (.left (X b).ons.2), k (.left (X a).ons.2) (.left (X b).ons.2)⟩ }

theorem row_onto {g Y} (h : ∀ a, ∃ Z ∈ 𝓝 g, (X a).Onto n Z Y) : ∃ Z ∈ 𝓝 g, MeasurableSet Z ∧ (row X d o p).Onto Z Y := by
  classical
  choose Z near C u small near' using h
  have le {μ : σ → (Fin 2 → LeafGroup) → SquareLeaf → ℝ≥0} (h : Grows μ) : ∀ᶠ t in atTop, ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z ≤ growth t i g z := by
    obtain ⟨n, l⟩ := h.exists
    refine (eventually_gt_atTop (n : ℝ)).mono fun t big => (l.and (eventually_mul_lt_exponent big)).mono fun i l g z => (l.1 g z).trans ?_
    rw [mul_pow, ← size_natCast]; exact mul_le_mul' (size_mono big.le) (pow_le_pow_right₀ (by simp) (mod_cast l.2.le))
  refine ⟨_, interior_mem_nhds.2 (iInter_mem.2 near), measurableSet_interior, fun a => ?_⟩
  obtain ⟨⟨word, _, -, x, b, -⟩, -, _, -, y, b', tiny⟩ := And.intro (small a) (near' a)
  obtain ⟨t, x, y⟩ := ((le x).and (le y)).exists
  refine ⟨C a, t, word.isLocal (X a).far (b.mono x), fun b ne => ?_, ((Word.only measurableSet_interior).mul (near' a).1).isLocal (X a).far fun ρ s w l =>
    (b' w l).only measurableSet_interior fun _ => (y.and tiny).mono fun i h g m z _ => mul_le_mul_left ?_ _⟩
  · have k {Ψ} (y : Word L.toCuts _ Ψ) := word.commute y (d ne.symm) (X a).far (X b).far
    exact ⟨k (((Word.left (X b).ons.1).mul (((X b).homog _).word.pow n)).mul (.left (X b).on_p)), k (.left (X b).ons.2)⟩
  dsimp only; split
  exacts [h.2 g (Set.mem_iInter.1 (interior_subset m.1) a) z ‹_›, h.1 g z]

end

end SteinbergForms.Factor.Forms
