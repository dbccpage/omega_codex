import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.UniformRankBound
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.AffineInvariance
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Main
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LetterSymmetries
import Gln.GaussianModel.RankTwo.Leaf.Defs

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Finset Points Points.Line
open scoped Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : Presurface Ω} {Y : Coordinate W} (R : S.Realises Y)
  {α : Type} [Fintype α] {U : Set Site} {C C' : Ω.Sub Unit} {γ η : ℝ}

structure IsConstant (U : Set Site) (C : Ω.Sub Unit) (c : Leg × Leg → L.Sub Unit) : Prop where
  const : S.const C
  off (l) : On Uᶜ (c l)
  expr : ∃ e : R.Expr Unit, R.generic e = C ∧ ∀ P, R.eval e P = c (P.s, P.w)
  legs {I : Type} [Countable I] {𝒰 : Ultrafilter I} {l : I → Leg × Leg} (t : Tendsto l 𝒰 genericLegs) : R.atLegs t C = ulim 𝒰 fun i => c (l i)

theorem exists_isConstant (u : U.Countable) (h : S.const C) (o : On Uᶜ C) (p : 0 < γ) : ∃ D c, IsConstant R U D c ∧ dist C D ≤ γ := by
  obtain ⟨β, _, p, x, T, b, near⟩ := SubField.exists_expr (show R.base.adjoin _ C from R.const_eq ▸ h) p
  obtain ⟨V, v, t⟩ := Site.exists_large (eventually_on (R.emb T))
  obtain ⟨X, l, c, fix⟩ := o
  obtain ⟨g, k, d⟩ := exists_perm_disjoint c (v.union (Set.countable_iUnion fun a => Y.countable.image (p a))) u (Set.subset_compl_iff_disjoint_left.1 l)
  have b' := R.base.perm_mem g b
  have v (a) : S.const (perm (g * p a) (S.value (x a).1.g (x a).2 (x a).1.sheet)) := S.const.perm_mem _ (R.const_eq ▸ R.base.adjoin_self (fun x : Anchor × Member => S.value x.1.g x.2 x.1.sheet) (x a))
  refine ⟨(perm g T).relImage (.sigma fun a => perm (g * p a) (S.value (x a).1.g (x a).2 (x a).1.sheet)),
    fun l => (R.emb (perm g T)).relImage (.sigma fun a => perm (g * p a) (Y.member (.ofPoint (x a).1.g l.1 l.2 (x a).1.sheet) (x a).2)),
    ⟨Class.relImage _ (R.base_le b') (Class.sigma _ v), fun _ => ?_, ⟨⟨β, fun a => (g * p a, some (x a).1, (x a).2), _, b'⟩, rfl, fun _ => rfl⟩, fun t => ?_⟩, ?_⟩
  · rw [R.emb.map_perm g b]; simp only [perm_mul]
    exact Class.relImage _ (On.compl (On.image (On.inl t) g) d) (Class.sigma _ fun a =>
      On.compl (On.image (On.inr (On.mono (On.image (Y.on _) (p a)) (Set.subset_iUnion (p · '' Y.sites) a))) g) d)
  · rw [PHom.map_relImage _ (R.base_le b') (Class.sigma _ v), PHom.map_sigma _ v, R.atLegs_base t b']
    simp [fun a => (R.atLegs t).map_perm (g * p a) ((S.const.perm_iff _).1 (v a))]
  · rw [← (perm g).dist_eq, fix g k] at near
    simpa [perm_mul] using near.le

def kernel {K : Lin} [Tensor K] (p : α → Equiv.Perm Site) (m : α → Member) (x : Member → K.Sub Unit) : K.Sub Unit := univ.sup fun a => perm (p a) (x (m a))

variable (p : α → Equiv.Perm Site) (m : α → Member)

omit [Complete Ω] in
theorem exists_sup (e e' : R.Expr Unit) : ∃ s : R.Expr Unit, R.generic s = R.generic e ⊔ R.generic e' ∧ ∀ P, R.eval s P = R.eval e P ⊔ R.eval e' P := by
  obtain ⟨⟨a, h₁⟩, b, h₂⟩ := And.intro (e.exists_comap (.fst (κ := Unit))) (e'.exists_comap (.snd (ι := Unit)))
  obtain ⟨a, h₃⟩ := a.exists_inf b
  obtain ⟨a, h⟩ := a.exists_map (.fst + .snd)
  exact ⟨a, by simp only [Members.Realises.generic, Members.Realises.eval, h, h₁, h₂, h₃, Lin.Sub.sup_eq_map, Lin.Sub.prod, implies_true, and_self]⟩

omit [Complete Ω] in
theorem exists_product : ∃ e : R.Expr Unit, R.generic e = kernel p m S.member ∧ ∀ P, R.eval e P = product Y.toRules p m P := by
  unfold kernel Line.product
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => exact (Expr.exists_const _ (Class.bot _)).imp fun _ h => by simp [Members.Realises.generic, Members.Realises.eval, h]
  | cons a s _ ih =>
    obtain ⟨e, x, y⟩ := ih
    obtain ⟨b : R.Expr Unit, h⟩ := Expr.exists_gen R.base.toClass (fun _ : Equiv.Perm Site × Letter => Unit) (p a, none, m a)
    exact (exists_sup R b e).imp fun _ k => ⟨by rw [k.1, sup_cons, x]; exact congrArg (· ⊔ _) (h ..), fun P => by rw [k.2, sup_cons, y]; exact congrArg (· ⊔ _) (h ..)⟩

omit [Complete Ω] in
theorem exists_piece {c c'} (h : IsConstant R U C c) (h' : IsConstant R U C' c') : ∃ e : R.Expr Unit, R.generic e = C ⊓ (kernel p m S.member ⊔ C') ∧
    ∀ P, R.eval e P = c (P.s, P.w) ⊓ (product Y.toRules p m P ⊔ c' (P.s, P.w)) := by
  obtain ⟨a, x, y⟩ := exists_product R p m
  obtain ⟨⟨e, u, v⟩, e', u', v'⟩ := And.intro h.expr h'.expr
  obtain ⟨s, k, l⟩ := exists_sup R a e'
  exact (e.exists_inf s).imp fun _ h => ⟨by rw [← u, ← u', ← x, ← k]; exact h .., fun P => by rw [← v, ← v', ← y, ← l]; exact h ..⟩

omit [Complete Ω] in
theorem exists_family (H : Y.HasLimits) (e : R.Expr Unit) : ∃ f : Degree.Family Y.toRules Unit, f.val = R.eval e ∧ f.corank = 1 - rk (R.generic e) := by
  have := Fintype.ofFinite e.α
  let f : Degree.Family Y.toRules Unit := ⟨H, e.α, fun a => (e.g a).1, fun a => (e.g a).2, R.emb e.K, R.neutral e.const⟩
  have t : Tracks (genericLimit 1) (fun _ => R.emb) Y.letter S.letter (R.eval e) (R.generic e) :=
    fun _ p => ⟨e, (dist_self _).trans_lt p, .of_forall fun _ => (dist_self _).trans_lt p⟩
  refine ⟨f, rfl, eq_of_forall_dist_le fun δ p => le_of_tendsto (tendsto_const_nhds.dist (((R.moving 1).tendsto_rk t).const_sub 1)) ?_⟩
  exact eventually_bind.2 ((f.eventually_good 1 (half_pos p)).mono fun _ h => eventually_map.2 (h.mono fun _ h => by
    rw [Real.dist_eq, abs_sub_comm]; simpa only [Nat.card_unique, Nat.cast_one, mul_div_cancel₀ δ two_ne_zero] using! h.corank))

variable (Y) in
theorem exists_rational : ∃ n a w, 0 < w ∧ 0 ≤ n ∧ 0 ≤ a ∧ ∀ᶠ q : RayPrime in cofinite, (∀ x, (m x).scale 1 ≤ (m x).scale 0 * q) ∧
    ∀ B c c', IsRational W w (a * q) n fun z => c ⊓ (product Y.toRules p m ⟨B, q.leg, 1, z⟩ ⊔ c') := by
  obtain ⟨n, z, rat⟩ := Far.exists_isRational Y.toRules α
  obtain ⟨a, ha, x⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun x => eventually_ge_atTop ((m x).scale 0))).exists
  obtain ⟨w, y, hw⟩ := ((eventually_all.2 fun x => Ioc_mem_nhdsGT ((m x).pos 1)).and self_mem_nhdsWithin).exists
  refine ⟨9 * (3 * (n + 0) + 2) + 8, a, w, hw, by positivity, ha.le, ?_⟩
  have t := tendsto_natCast_atTop_atTop (R := ℝ).comp RayPrime.tendsto_val
  filter_upwards [eventually_all.2 fun a => (t.const_mul_atTop ((m a).pos 0)).eventually_ge_atTop ((m a).scale 1), (t.const_mul_atTop ha).eventually_ge_atTop w] with q l l'
  refine ⟨l, fun B c c' => ?_⟩
  simp only [inf_comm c]
  exact ((rat (l := (q.leg, 1)) p (m := m) B hw l' fun k =>
    ⟨hw, by simpa using (y k).2, by simpa using l k, q.coe_leg ▸ mul_le_mul_of_nonneg_right (x k) (prime_pos q).le⟩).sup (.const hw l' c')).inf_const c

variable [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys)

theorem exists_rankLe (farey : FareyBound Y.toRules) (H : Y.HasLimits) (apart : ∀ a, Disjoint P.low.sites (p a '' Y.sites))
    (k : S.const C) (k' : S.const C') (o : On P.low.sitesᶜ C) (o' : On P.low.sitesᶜ C')
    {M : ℝ} (M0 : 0 ≤ M) (pos : 0 < η) : letI X := C ⊓ (kernel p m S.member ⊔ C')
    ∃ ε > 0, ∃ D c D' c', IsConstant R P.low.sites D c ∧ IsConstant R P.low.sites D' c' ∧ dist C D + dist C' D' ≤ η ∧ ∀ᶠ g in Leaf.long, ∀ V ∈ Set.Icc 0 M,
      P.RankLe (fun z => F.limit.lim fun i => c ((F.p i).leg, 1) ⊓ (product Y.toRules p m (far (F.p i) (z i)) ⊔ c' ((F.p i).leg, 1))) g V M
        ((1 - rk X) * V + ht (S.line.emb X) + η) ε := by
  set X := C ⊓ (kernel p m S.member ⊔ C')
  have x : S.Formula X := Class.inf _ (Class.le_adjoin _ _ k) (Class.sup _ (Class.finsetSup _ fun a _ => Class.adjoin_self _ (allCopies S.member) (p a, m a)) (Class.le_adjoin _ _ k'))
  have η0 : 0 < η / 5 := by positivity
  obtain ⟨n, a, w, hw, hn, ha, rat⟩ := exists_rational Y p m
  obtain ⟨M', max, big⟩ := ((principle W n a (M + 1) hw hn ha η0).and (eventually_ge_atTop M)).exists
  obtain ⟨Λ, farey, deg, Λ0⟩ := ((farey M' _ η0).and ((R.degree x _ η0).and (eventually_ge_atTop 0))).exists
  obtain ⟨γ, γ0, lγ⟩ := exists_pos_mul_lt η0 (1 + M + Λ)
  obtain ⟨D, c, h, d⟩ := exists_isConstant R P.low.countable k o (half_pos γ0)
  obtain ⟨D', c', h', d'⟩ := exists_isConstant R P.low.countable k' o' (half_pos γ0)
  obtain ⟨e, gen, val⟩ := exists_piece R p m h h'
  obtain ⟨f, eq, σ⟩ := exists_family R H e
  have near : dist X (R.generic e) ≤ γ := by rw [gen]; grw [dist_inf_inf, dist_sup_sup, dist_self]; linarith
  specialize farey f (ht (S.line.emb X) + (η / 5 + Λ * γ)) (fun B => (deg e B).mono fun _ h => h.mono fun _ h => by
    rw [Degree.Family.tilt, eq]; grw [← near]; exact sub_le_iff_le_add'.1 (abs_le.1 h).2) (4 * size fricke * (2 + Adele.cellSize) * (2 * Leg.maxSkew))
  obtain ⟨ε, farey, max, ε0⟩ := (farey.and (max.and self_mem_nhdsWithin)).exists
  refine ⟨ε, ε0, D, c, D', c', h, h', by nlinarith, ?_⟩
  filter_upwards [((tendsto_pow_atTop (mul_pos two_pos fldDeg_pos).ne').comp (tendsto_comap (f := fun g => markLen (mark g)))).eventually farey] with g farey V hV
  have off (Q : Problem) : On P.low.sitesᶜ (c (Q.s, Q.w) ⊓ (product Y.toRules p m Q ⊔ c' (Q.s, Q.w))) :=
    Class.inf _ (h.off _) (Class.sup _ (Class.finsetSup _ fun a _ => On.compl (On.image (Y.on _) (p a)) (apart a)) (h'.off _))
  refine P.rankLe_of_primes (A := fun i z => c ((F.p i).leg, 1) ⊓ (product Y.toRules p m (far (F.p i) z) ⊔ c' ((F.p i).leg, 1))) (fun i z => off (far _ z)) hV.1 ε0
    (by linarith) (lt_add_one M) (sub_lt_self _ η0) (fun _ e => (F.eventually_slide Y.toRules p m g e).mono fun _ h => h.mono fun _ h θ j z l => ?_) fun κ _ => ?_
  · grw [dist_inf_inf, dist_sup_sup, h θ j z l]; simp
  filter_upwards [F.tendsto_primes.eventually (farey.and ((exists_normal g).and rat))] with i ⟨⟨Z, many, b⟩, ⟨j, u, zero, s, nf⟩, ord, rat⟩ T t jets mass
  have q : ((Width.N τ).times (F.q i)).scale = (F.p i : ℕ) := by simp [F.coe_q]
  specialize b u s (P.frames i) q (fun Q => by rw [eq, val, P.sites_frames]; exact off Q) κ V ⟨hV.1, hV.2.trans big⟩
  have det : intEmb (j 0 0) * intEmb (j 1 1) = 1 := by simpa [zero] using congrArg intEmb (det_eq j)
  have ne := pow_ne_zero 2 (left_ne_zero_of_mul_eq_one det)
  have shift (z) : product Y.toRules p m ⟨g * fricke * dil (F.p i).leg⁻¹ * ofSL j, (F.p i).leg, 1, z⟩ =
      product Y.toRules p m (far (F.p i) (g * fricke, intEmb (j 0 0) ^ 2 * z + intEmb (j 0 0 * j 0 1))) :=
    sup_congr rfl fun a _ => congrArg _ (Y.val_eq (by
      rw [far_eq, Member.problem_mk, Member.problem_mk, ← mul_assoc (m a).g, ← ofInt_of j (zero ▸ dvd_zero _)]
      exact .basis _ (by simpa using ord a) (by simp only [IntMat.mat_of, zero, map_zero, map_mul]; linear_combination (intEmb (j 0 0) * z + intEmb (j 0 1)) * det)))
  simp only [Function.comp_apply, ← nf, eq, val, shift] at b
  set A := fun z : Qbar => c ((F.p i).leg, 1) ⊓ (product Y.toRules p m (far (F.p i) (g * fricke, z)) ⊔ c' ((F.p i).leg, 1))
  have r := max (P.frames i) κ (A := A) (Z := Z) (c := fun z => intEmb (j 0 0) ^ 2 * z + intEmb (j 0 0 * j 0 1)) (S := T) (o := t) (v := V)
  rw [q, P.sites_frames] at r
  grw [r (F.q_pos i) (fun _ => off (far _ _)) (by simp only [A, far_eq]; exact rat ..)
    ((add_left_injective _).comp (mul_right_injective₀ ne)) many jets mass ⟨hV.1, by linarith [hV.2]⟩,
    le_trans (rankOn_affine (P.frames i) (A' := A) (c' := fun z => intEmb (j 0 0) ^ 2 * z + intEmb (j 0 0 * j 0 1)) hV.1 ne (fun _ _ => by exact ⟨rfl, rfl⟩)
      fun _ => by exact P.sites_frames i ▸ off (far _ _)) b, σ]
  nlinarith [mul_le_mul ((le_abs_self _).trans ((abs_rk_sub_le ..).trans near)) hV.2 hV.1 γ0.le]

end RankTwoForms.Integers.Orbits.Sharp.Limit
