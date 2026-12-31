import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.SmithNormalForm
import Gln.GaussianModel.Varieties.Pascal.Basic
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.SiteShift
import Gln.GaussianModel.Cohomology.Field.Hardness.Main

noncomputable section
set_option maxHeartbeats 800000
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Lin.Sub Filter Topology Maass.Reduction.ValuationRanks.Valuations Setting Ground GaussianCohomology Matrix RamanujanBound
open GaussianFoundations.Sheaf (sheaf)
open scoped Kronecker
variable [Ground] {v : L.Place} {α β N : Type} [Fintype α] [Fintype β] [Ring N] [Norm N] [Neumann N] {t ε : ℝ}

instance : Algebra Qbar (Op L) := RingHom.toAlgebra' (RingHom.unop ((algebraMap Qbar Ops).fromOpposite (Algebra.commutes · <| algebraMap _ _ ·)))
  fun c x => congrArg MulOpposite.unop (Algebra.commutes (A := Ops) c (MulOpposite.op x)).symm

theorem mem_of_neutral {x : Op L} (n : Neutral x.graph) : x ∈ integralOperators₂ v := mem_of_pol n.1 (pol_neutral (by rwa [Class.HasMap, graph_asMap]))

def consts (v : L.Place) : Op (Integers.constants L).lin →+* integralOperators₂ v := (Op.mapHom (Integers.constants L).incl.toHom).codRestrict _ fun x =>
  mem_of_neutral (Op.graph_map (x := x) _ ▸ (Integers.constants L).incl_mem _)

instance : Algebra Qbar (integralOperators₂ v) := Subalgebra.algebra ⟨(integralOperators₂ v).toSubsemiring, fun c => mem_of_neutral (by
  change Neutral (Mirror.of.symm (toOps (const (algebraMap _ _ c)))).graph
  rw [← graph_toMap, graph_toOps, graphIn_const]; exact graphIn_mem (N := Integers.constants L) _)⟩

theorem sheaf_smul (g : Equiv.Perm Site) (x : Op L) (f : Mat _ Unit) : (sheaf (asMap (g • x)).graph).map f = Sheaf.move g ((sheaf (asMap x).graph).map f) := by
  rw [Hom.map_map, Sheaf.move_sheaf, graph_asMap, graph_asMap, Op.graph_smul]

theorem smul_mem (g : Equiv.Perm Site) {x} (h : x ∈ integralOperators₂ v) : g • x ∈ integralOperators₂ v :=
  ⟨by rw [Class.HasMap, graph_asMap, Op.graph_smul]; exact Invariant.bdl_perm g (bdl_graph_of_mem_ints h), by rw [dom, sheaf_smul, tail_move]; exact h.tail⟩

theorem norm_le (φ : integralOperators₂ v →+* N) (x) : ‖φ x‖ ≤ ‖x.1‖ := by
  obtain ⟨p, m, -, i, r, n⟩ := exists_proj v (Z := x.1.range) (Class.map _ (bdl_graph_of_mem_ints x.2))
  obtain ⟨D, e⟩ := (Integers.constants L).exists_incl n
  obtain ⟨q, j, -, rfl⟩ := Op.exists_proj (exists_isCompl D).choose_spec.symm
  replace e : (consts v q).1.ker = p.ker := (Op.ker_map _).trans e
  have : x = ⟨p, m⟩ * consts v q * x := Subtype.ext <| Op.ext fun u => by
    have a := (Op.mem_range_idem i (v := fun _ => x.1 u)).1 (r.ge (by simp))
    have b := e.le (x := fun _ => x.1 u - (consts v q).1 (x.1 u)) (by simp [← Op.mul_apply (x := (consts v q).1) (y := (consts v q).1), ← Subring.coe_mul, ← map_mul, j])
    simpa [a, sub_eq_zero] using b
  rw [← Op.rk_range, ← r, Op.rk_range]
  grw [this, map_mul, map_mul, Neumann.mul_le_mid, ← φ.comp_apply, Neumann.norm_map, ← Neumann.norm_map ((integralOperators₂ v).subtype.comp (consts v))]
  exact (sub_right_inj.1 (Op.rk_ker.symm.trans ((congrArg rk e).trans Op.rk_ker))).le

theorem le_norm (φ : integralOperators₂ v →+* N) (x : integralOperators₂ v) : 1 - tail (im (asMap x.1)) v 0 ≤ ‖φ x‖ := le_of_forall_pos_le_add fun ε pos => by
  have b : Bdl ((asMap x.1).graph.comap (.pair .snd .fst)) := Class.comap _ x.2.bdl
  obtain ⟨y, m, l⟩ := exists_section (v := v) b pos
  grw [tail_anti (Lin.Sub.map_mono .fst (map_graph_le (asMap x.1) (.pair .snd .fst) b (by simp [Lin.Map.mem_graph]))), map_map_eq _ _ _ .snd,
    ← rk_map_eq (f := .fst) (X := _ ⊓ y.graph) (fun u m z => by
      simp [← graph_asMap, Lin.Map.mem_graph, funext_iff, Unique.forall_iff] at m z ⊢; grind [map_zero y]),
    show Lin.Sub.map .fst (_ ⊓ y.graph) ≤ (1 - x.1 * y).ker from map_le_iff.2 fun u => by
      simp +contextual [← graph_asMap, Lin.Map.mem_graph, funext_iff, Unique.forall_iff], Op.rk_ker] at l
  have := norm_le φ (1 - x * ⟨y, m⟩); have k := Neumann.triangle 1 (φ x * φ ⟨y, m⟩) 0
  simp only [map_sub, _root_.map_one, map_mul, sub_zero, Neumann.one] at this k; push_cast at this
  unfold im; linarith [Neumann.mul_le_left (φ x) (φ ⟨y, m⟩)]

theorem exists_flat (m : Matrix α β (integralOperators₂ v)) : ∃ x, ∃ c > 0, ∀ {N : Type} [Ring N] [Norm N] [Neumann N] (φ : integralOperators₂ v →+* N), mrank (m.map φ) = c * ‖φ x‖ := by
  classical
  obtain ⟨S, c, l⟩ := Laurent.exists_lies fun a b => (m a b).1
  obtain ⟨⟨e, d⟩, ⟨θ⟩⟩ := And.intro (Integers.Criterion.exists_missing c) (GaussianCohomology.Fields.nonempty_flatten (R := Op (Integers.constants L).lin) (Option (α ⊕ β)))
  let ψ := (consts v).comp (copyAlong e)
  have comm (x a b) : Commute (ψ x) (m a b) := Subtype.ext (Lies.apart ((OpHom.ofFEmb (Integers.constants L).incl).lies_iff.2 (lies_copyAlong e x)) (lies_pi.1 (lies_pi.1 l a) b) d.symm).commute
  let E (i j) := ψ (θ (single i j 1))
  have mul (i j k l) : E i j * E k l = if j = k then E i l else 0 := by simp only [E, ← map_mul]; split_ifs with h <;> simp [h]
  let K := (of fun _ _ : Unit => E none none) ⊗ₖ m
  let A := of fun (_ : Unit) (a : Unit × α) => E (some (.inl a.2)) none; let B := of fun (b : Unit × β) (_ : Unit) => E none (some (.inr b.2))
  have back : (of fun (a : Unit × α) (_ : Unit) => E none (some (.inl a.2))) * (A * K * B) * (of fun (_ : Unit) (b : Unit × β) => E (some (.inr b.2)) none) = K := by
    have c (i j a b) : m a b * E i j = E i j * m a b := (comm ..).symm
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ B, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ A]
    refine Matrix.ext fun a b => ?_
    simp [Matrix.mul_apply, A, B, K, mul, Fintype.sum_prod_type]; rw [mul_assoc, mul_assoc, c]; simp [← mul_assoc, mul]
  have pos : 0 < ‖θ (single none none 1)‖ := by rw [Neumann.norm_map, Neumann.pos_iff]; exact fun h => by simpa using congrFun₂ h none none
  refine ⟨(A * K * B) () (), _, inv_pos.2 pos, fun φ => (eq_inv_mul_iff_mul_eq₀ pos.ne').2 ?_⟩
  have le := @(isMatrixRank_mrank.comap φ).mul_le
  have := (mrank_kronecker (φ.comp ψ) (of fun _ _ : Unit => θ (single none none 1)) (D := m.map φ) fun x a b => (comm x a b).map φ).symm.trans
    (.trans (congrArg mrank (by ext; simp [K, E])) ((back ▸ le _ (A * K * B) _ :).antisymm (le A K B)))
  simp only [mrank_unique] at this; exact this

theorem mrank_le (φ : integralOperators₂ v →+* N) (m : Matrix α β _) : mrank (m.map φ) ≤ mrank (m.map (integralOperators₂ v).subtype) := by
  obtain ⟨x, c, p, h⟩ := exists_flat m
  grw [h, h, norm_le]; rfl

theorem exists_depth (v : L.Place) (p : 0 < t) : ∃ (N : NeumannAlg ℚ) (φ : integralOperators₂ v →+* N), (∀ x, ‖φ x‖ = lenTo (im (asMap x.1)) v t / t) ∧
    ∀ {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β _), mrank (m.map φ) = lenTo (im (ofMatrix m)) v t / t :=
  let := Algebra.compHom (integralOperators₂ v) (algebraMap ℚ Qbar); let ⟨N, φ, h⟩ := exists_reduction v p
  ⟨N, φ, fun x => by simpa [mrank_unique, ofMatrix_unit] using h (of fun _ _ : Unit => x), h⟩

theorem le_mrank (φ : integralOperators₂ v →+* N) (m : Matrix α β _) : Nat.card α - tail (im (ofMatrix m)) v 0 ≤ mrank (m.map φ) := by
  obtain ⟨x, c, p, h⟩ := exists_flat m
  grw [h, ← le_norm]
  refine ge_of_tendsto ((((continuousWithinAt_tail _ v 0).mono Set.Ioi_subset_Ici_self).const_sub _).const_mul _) (eventually_nhdsWithin_of_forall fun t (pos : 0 < t) => ?_)
  obtain ⟨_, ψ, a, b⟩ := exists_depth v pos
  grw [(le_div_iff₀' pos).2 (le_lenTo _ v pos.le), ← b, h, a, (div_le_iff₀' pos).2 (Places.lenTo_le _ v pos.le)]; simp

def IsDeep (t : ℝ) (x : integralOperators₂ v) : Prop := lenTo (im (asMap x.1)) v t = 0

theorem IsDeep.mono {x : integralOperators₂ v} {s} (h : IsDeep t x) (l : s ≤ t) : IsDeep s x := ((monotone_lenTo _ v l).trans h.le).antisymm (lenTo_nonneg ..)

theorem IsDeep.tail {x : integralOperators₂ v} {s} (h : IsDeep t x) (p : 0 ≤ s) (l : s < t) : tail (im (asMap x.1)) v s = 1 := (tail_le_one ..).antisymm <| by
  have := le_lenTo_sub (im (asMap x.1)) v p l.le
  rw [h, h.mono l.le, Nat.card_unique, Nat.cast_one] at this; nlinarith

theorem isDeep_of_tail {x : integralOperators₂ v} (p : 0 ≤ t) (h : 1 ≤ tail (im (asMap x.1)) v t) : IsDeep t x :=
  ((Places.lenTo_le _ v p).trans (by grw [← h]; simp)).antisymm (lenTo_nonneg ..)

theorem exists_deep (x : integralOperators₂ v) (p : 0 ≤ t) (pos : 0 < ε) : ∃ y : integralOperators₂ v, ‖y.1‖ ≤ 1 - tail (im (asMap x.1)) v t + ε ∧ IsDeep t ((1 - y) * x) := by
  obtain ⟨e, b, z, mem, fix⟩ := exists_retraction v (P := Bdl) (fun _ _ _ => And.left) x.2.bdl
  let Q := (Lin.Map.ofMat .snd).comp e
  have w := IsWhole.of_pol b z; have q : IsWhole v Q := w.mat .snd fun _ => rfl
  obtain ⟨y, m, l, d⟩ := exists_span_of_pol q.bdl (((pol_mat_comp ..).trans z.le).antisymm (pol_nonneg ..)) p pos
  have eq {c : L.Map Unit Unit} (h : IsWhole v c) (t) (p : 0 ≤ t) : lenTo (im (c.comp Q)) v t = lenTo (im (c.comp (asMap x.1))) v t := le_antisymm
    (((h.comp x.2).comp_le ((IsWhole.ofMat .fst).comp w) p).2.trans_eq' (by congr 2; ext1 u; simpa [Q] using congrArg c (Lin.Map.mem_graph.1 (mem u))))
    (((h.comp q).comp_le ((IsWhole.ofMat 1).pair x.2) p).2.trans_eq' (by congr 2; ext1 u; simp [Q, fix, Lin.Map.mem_graph]))
  exact ⟨⟨y, m⟩, by rwa [← tail_congr (F := im Q) (G := im (asMap x.1)) (by simpa using eq (.of_pol .one pol_one)) p],
    by rwa [eq (sub_mem (one_mem (integralOperators₂ v)) m) t p] at d⟩

theorem norm_le_of_deep (φ : integralOperators₂ v →+* N) (p : 0 ≤ t) (h : ∀ x, IsDeep t x → φ x = 0) (x) : ‖φ x‖ ≤ 1 - tail (im (asMap x.1)) v t := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨y, l, d⟩ := exists_deep x p pos
  grw [show φ x = φ y * φ x by simpa [sub_mul, sub_eq_zero] using h _ d, Neumann.mul_le_left, norm_le, l]

theorem exists_rank (m : Matrix α β (integralOperators₂ v)) : ∃ r, ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, ∀ {N : Type} [Ring N] [Norm N] [Neumann N] (φ : integralOperators₂ v →+* N),
    (∀ x, IsDeep t x → φ x = 0) → |mrank (m.map φ) - r| ≤ ε := by
  obtain ⟨x, c, p, h⟩ := exists_flat m
  refine ⟨c * (1 - tail (im (asMap x.1)) v 0), fun ε pos => ?_⟩
  filter_upwards [self_mem_nhdsWithin, ((((continuousWithinAt_tail (im (asMap x.1)) v 0).mono Set.Ioi_subset_Ici_self).const_sub 1).const_mul c).eventually_le_const
    (lt_add_of_pos_right _ pos)] with t (q : 0 < t) l N _ _ _ φ z
  grw [← norm_le_of_deep φ q.le z] at l
  rwa [h, abs_of_nonneg (by grw [le_norm φ, sub_self]), sub_le_iff_le_add']

omit [Ground] in
theorem exists_gcd (x y : N) : ∃ w, (∃ a b, w = x * a + y * b) ∧ w ∣ x ∧ w ∣ y := by
  obtain ⟨a, h⟩ := Neumann.regular x
  obtain ⟨b, k⟩ := Neumann.regular ((1 - x * a) * y)
  have z : (1 - x * a) * x = 0 := by rw [sub_mul, h, one_mul, sub_self]
  obtain ⟨w, e⟩ : ∃ w, w = x * a + (1 - x * a) * y * b * (1 - x * a) := ⟨_, rfl⟩
  exact ⟨w, ⟨a - a * y * b * (1 - x * a), b * (1 - x * a), by rw [e]; noncomm_ring⟩, ⟨x, by rw [e, add_mul, h, mul_assoc, z, mul_zero, add_zero]⟩,
    y, by rw [e, add_mul, mul_assoc _ (1 - _), k]; noncomm_ring⟩

theorem IsDeep.mul {x y : integralOperators₂ v} {s} (a : IsDeep (s + ε) x) (b : IsDeep (t + ε) y) (p : 0 < s) (q : 0 ≤ t) (pos : 0 < ε) : IsDeep (s + t) (x * y) := by
  have st : 0 < s + t := by positivity
  obtain ⟨N, φ, e, -⟩ := exists_depth v st
  obtain ⟨S, c, l⟩ := Laurent.exists_lies (x.1, y.1)
  obtain ⟨g, k, -⟩ := GaussianFoundations.exists_copies ℕ Set.countable_empty c Set.countable_empty (by simp)
  let C (n) (x : integralOperators₂ v) := φ ⟨g n • x.1, smul_mem _ x.2⟩
  have zero {i j} (n : i ≠ j) : C i x * C j y = 0 := by
    rw [← map_mul, ← Neumann.eq_zero_iff, e, isDeep_of_tail st.le, zero_div]
    refine (tail_im_mul (smul_mem _ x.2) (smul_mem _ y.2) (Op.apart_iff.1 (((lies_prod.1 l).1.image _).apart ((lies_prod.1 l).2.image _) (k.pairwise n))) p.le q).1.trans_eq' ?_
    rw [im, im, sheaf_smul, sheaf_smul, tail_move, tail_move, ← im, ← im, a.tail p.le (by simpa), b.tail q (by simpa), one_mul]
  have same (n) : ‖C n x * C n y‖ = ‖φ (x * y)‖ := by rw [← map_mul, e, e, Subring.coe_mul, ← smul_mul', im, sheaf_smul, lenTo_move]; rfl
  have key (n : ℕ) : ∃ u : N, n * ‖φ (x * y)‖ ≤ ‖u‖ ∧ ∀ j ≥ n, C j x * u = 0 := by
    induction n with
    | zero => exact ⟨0, by simp [Neumann.nonneg]⟩
    | succ n ih =>
      obtain ⟨u, l, h⟩ := ih
      obtain ⟨w, ⟨a, b, rfl⟩, ⟨c, hc⟩, d, hd⟩ := exists_gcd u (C n y)
      refine ⟨u * a + C n y * b, ?_, fun j m => by simp [mul_add, ← mul_assoc, zero (Nat.ne_of_gt m), h j (Nat.le_of_lt m)]⟩
      have f := Neumann.frobenius (C n x) (u * a + C n y * b) c; have g := Neumann.mul_le_left (C n x * (u * a + C n y * b)) d
      rw [mul_assoc, ← hc, h n le_rfl, Neumann.norm_zero] at f; rw [mul_assoc, ← hd, same] at g
      push_cast; linarith
  refine (lenTo_nonneg ..).antisymm' (not_lt.1 fun h => ?_)
  obtain ⟨n, k⟩ := exists_lt_nsmul (div_pos h st) 1
  obtain ⟨u, l, -⟩ := key n
  exact k.not_ge (by grw [nsmul_eq_mul, ← e, l, Neumann.le_one])

end GaussianVarieties.Integral
