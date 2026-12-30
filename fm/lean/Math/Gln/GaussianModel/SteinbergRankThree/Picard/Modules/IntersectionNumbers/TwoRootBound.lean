import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound.StableHull
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound.NegligibleRelations

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

namespace Lower

variable {u : ℕ → ℝ} {β ψ : Profile G}

abbrev source (p : Pair v u β) (r : ℕ → Root Ω G P) (n : ℕ) : Ω.Sub Unit := p.whole n ⊓ (r n).source

noncomputable abbrev size (p : Pair v u β) (r : ℕ → Root Ω G P) (n : ℕ) : ℝ := (p.T n).unit * u n ^ 2 * ((p.T' n).unit * u n ^ 2) * (r n).unit

variable [IsRich Ω] [v.Pointed] {𝓕 : Family v.variety} (p : Pair v 𝓕.unit β) {R R' : ℕ → Frame Ω G P} {γ γ' : ℕ → Profile G} {s : Flat.IsStem 𝓕 R γ}
  {s' : Flat.IsStem 𝓕 R' γ'} {X Y L L' : ℕ → Sys Ω} {b b' : ℕ → Sys Ω × ℝ} (r : Flat.Rooted s Y b) (r' : Flat.Rooted s' X b') {F : ℕ → Set Site} {K : Set G}
  {c c' ε : ℝ}

theorem constants (f : ∀ n, Four (p.T n) (p.T' n) (F n) (r'.root n).sites) : 𝓕.Constants (size p r'.root) F (source p r'.root) r'.null := by
  obtain ⟨C, h⟩ := r'.size
  refine ⟨⟨fun n => ?_, fun n => Class.inf _ (Class.inf _ (v.const_space (p.sized n).mem) (v.const_space (p.sized' n).mem)) ((s'.copy.mul r'.copy).const n),
    fun n => v.const_le (r'.relations.const n), 16 * C, h.mono fun n h => ?_⟩, r'.relations.const,
    fun n => by unfold source Pair.whole; sites [(p.T n).on_space, (p.T' n).on_space, (r'.on_all n).1, (f n).left, (f n).roots],
    fun n => On.compl (r'.on_all n).2.2 (f n).roots⟩ <;> have := (p.T n).unit_pos <;> have := (p.T' n).unit_pos <;> have := 𝓕.unit_pos n
  · exact mul_pos (by positivity) (r'.unit_pos n)
  have := (p.T n).width_pos; have := (p.T' n).width_pos
  rw [source, inf_comm, excess_inf_eq_mul_rk₂ (r'.on_all n).1 (r'.on_all n).2.2 (by unfold Pair.whole; sites [(p.T n).on_space, (p.T' n).on_space, (f n).right]),
    (On.indep (p.T n).on_space (p.T' n).on_space (f n).frames).rk_inf, Frame.rk_space, Frame.rk_space]
  have := exc_nonneg (r'.root n).source (r'.null n)
  grw [(p.sized n).hi, (p.sized' n).hi]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

theorem Good.exists_fibre (good : Good v β K ψ) (k : IsCompact K) (z : β ≠ 0) (i : 𝓕.Inverse L L') (y : 𝓕.Mild Y) (x : 𝓕.Over X) (pc : 0 < c)
    (h : ∀ g : ℕ → G, (∀ᶠ n in 𝓕.𝒰, g n ∈ K) → c ≤ 𝓕.hull (fun n => Y n * moved v (g n) (X n)) c) (four : ∀ n, Four (p.T n) (p.T' n) (F n) (r'.root n).sites)
    (thick : ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, (r'.root n).Thick v (X n) (𝓕.unit n) (γ' n) δ) (e : 0 < ε) (e' : 0 < 1 - ε) :
    ∃ f : ∀ n, Fibre v (p.T n) (p.T' n) (𝓕.unit n • β) (𝓕.unit n • ψ) (r'.root n) (F n),
      (1 - ε) * (β.area ^ 2 * ψ.area) ≤ 𝓕.portion (size p r'.root) (source p r'.root) (f · |>.J) ∧ 𝓕.Modest (fun n => sys (source p r'.root n) (f n).J) ∧
        (1 - ε) * c ≤ 𝓕.hull ((fun n => sys (source p r'.root n) (f n).J) * (Y * (L * L') ^ 2)) c := by
  obtain ⟨δ, d, out⟩ := good.out e
  have := 𝓕.neBot_pads 𝓕.unit_pos
  obtain ⟨q, eq, out⟩ := (i.equivalent.and (𝓕.pads_of_eventually ((((s'.thin.tendsto.eventually out).filter_mono 𝓕.le_atTop).and (thick δ d)).mono fun n h =>
    h.1 _ (s'.one_le n) h.2 (s'.width n) (r'.relations.const n) (r'.on_all n).2.2 (p.sized n) (p.sized' n) (four n)))).exists
  obtain ⟨f, out⟩ := skolem.1 out
  have w := constants p r' four
  have t := tempered_quot (w.tempered_const w.const) (f · |>.field) fun n => le_sup_right.trans (le_sup_right.trans (f n).le)
  have l := ge_of_tendsto t.tendsto_portion (out.mono fun n h => (le_div_iff₀ (w.pos n)).2 h.1)
  have m := t.modest (l.trans_lt' (mul_pos e' (mul_pos (pow_pos (Divisor.area_pos.2 z) 2) (Divisor.area_pos.2 good.ne_zero))))
  replace eq := (eq.pow (i.mild.mul i.symm.mild) 2).mul_left y
  refine ⟨f, l, m, (ge_of_tendsto (Family.tendsto_term (m.over.mul eq.right).sourced pc.le) ?_).trans (eq.hull_eq m pc.le).ge⟩
  filter_upwards [eventually_le_hull_translates k y.over x pc d h, 𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually (out.and y.over)] with j h ⟨o, z⟩ ⟨out, y⟩
  have := 𝓕.unit_pos j.1
  rw [Family.term, le_div_iff₀ (by positivity)]
  refine ((out.2 _ (o.mul y) _ (by positivity) h).trans_eq' (by ring)).trans_eq (congrArg (Sys.hull · _ _) ?_)
  simp only [Pi.mul_apply, sq, mul_comm, mul_left_comm, mul_assoc]

variable (four : ∀ n, Four (p.T n) (p.T' n) (r.root n).sites (r'.root n).sites)
  (f : ∀ n, Fibre v (p.T n) (p.T' n) (𝓕.unit n • β) (𝓕.unit n • ψ) (r'.root n) (r.root n).sites)
include four

theorem exists_relations (d : ∀ n, v.const (p.diagonal ψ n)) : ∃ K : ℕ → Ω.Sub Unit, (∀ n, v.const (K n)) ∧
    (∀ n, exc ((r.root n).source ⊓ source p r'.root n) (K n) = number (p.T n) (p.T' n) (𝓕.unit n • β) (r.root n) (r'.root n) (p.diagonal ψ n)) ∧
      𝓕.Little (s.copy.rank * r.copy.rank * size p r'.root) fun n => exc (K n) ((s.copy.mul r.copy).kernel n ⊔ (f n).J) := by
  refine ⟨_, fun n => ?_, fun n => number_eq (R := R n) (R' := R' n) (four n) (r.off.disjoint n) (r.copy.on_source n) (r'.copy.on_source n) (r.on_null n)
    (r'.on_null n) (r'.off.disjoint n) ((r.le n).trans inf_le_right) (r'.le n), fun ε e => ?_⟩
  · have slim := p.cell.fitsWideFrames_one.smul (𝓕.unit_pos n)
    have o := Set.disjoint_union_left.1 (Set.disjoint_union_right.1 (four n).left).1
    have o' := Set.disjoint_union_left.1 (Set.disjoint_union_right.1 (four n).right).1
    obtain ⟨m, l, -⟩ := p.sized n
    obtain ⟨m', l', -⟩ := p.sized' n
    exact Class.sup _ (Class.sup _ (d n) (Class.sup _ (v.const_D (s'.mem n) m' o'.2.symm (slim.fits ⟨s'.mem n, (s'.width n).ge⟩) (slim.fits ⟨m', l'⟩))
      (r'.relations.const n))) (Class.inf _ (Class.sup _ (Class.inf _ (v.const_D (s.mem n) m o.1.symm (slim.fits ⟨s.mem n, (s.width n).ge⟩) (slim.fits ⟨m, l⟩))
        (r.copy.const n)) (Class.inf _ (r.relations.const n) (v.const_space m))) (Class.inf _ (v.const_space m') ((s'.copy.mul r'.copy).const n)))
  obtain ⟨C, h⟩ := r'.size
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (20 * C)
  obtain ⟨η, z, near⟩ := β.exists_lower_area d
  filter_upwards [h, r.relations.null δ d, (s.thin.tendsto.eventually (thin_inGraphs β z)).filter_mono 𝓕.le_atTop] with n h null i
  rw [inf_of_le_right (r.le n)] at null
  have up := 𝓕.unit_pos n
  refine (share_le (R := R n) (R' := R' n) (four n) (r.off.disjoint n) (r.copy.on_source n) (r'.copy.on_source n) (r.on_null n) (r'.on_null n)
    (r.copy.on_kernel n) ((i.smul (𝓕.unit n)).mono le_rfl (fun _ => le_mul_of_one_le_left (Divisor.nonneg ..) (le_max_of_le_left (s.one_le n))) le_rfl)
    (fun x => mul_le_mul_of_nonneg_left (β.lower_le_self η x) (le_max_right ..)) (f n).le).trans ?_
  have a : 0 ≤ s.copy.rank n := exc_nonneg ..
  have := r.off.pos n; have := r'.unit_pos n; have := (p.T n).unit_pos; have := (p.T' n).unit_pos; have := (p.T n).width_pos; have := (p.T' n).width_pos
  have := (exc_nonneg ..).trans h
  simp only [Divisor.area_smul, max_eq_left up.le, ← mul_sub, Frame.rk_space, Pi.mul_apply]
  calc _ ≤ (s.copy.rank n * ((p.T n).unit * (𝓕.unit n ^ 2 * δ)) * r.copy.rank n + δ * (s.copy.rank n * r.copy.rank n) * ((p.T n).unit * (2 * 𝓕.unit n) ^ 2)) *
        (C * (r'.root n).unit * ((p.T' n).unit * (2 * 𝓕.unit n) ^ 2)) := by
        have := (p.sized n).hi; have := (p.sized' n).hi; have := exc_nonneg ((R' n).space ⊓ r'.copy.source n) (r'.null n)
        gcongr
        exacts [mul_nonneg (p.T n).unit_pos.le (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Divisor.area_mono (β.lower_le_self η)))), le_rfl, by linarith, null, h]
    _ = 20 * C * δ * (s.copy.rank n * r.copy.rank n * size p r'.root n) := by ring
    _ ≤ _ := by gcongr

theorem le_corank (d : ∀ n, v.const (p.diagonal ψ n)) (o : 𝓕.Over fun n => sys (source p r'.root n) (f n).J) (pc : 0 ≤ c)
    (lt : c' * β.area ^ 2 < 𝓕.portion (size p r'.root) (source p r'.root) (f · |>.J) * 𝓕.hull ((fun n => sys (source p r'.root n) (f n).J) * r.copy.sys) c) :
    ∀ᶠ n in 𝓕.𝒰, c' ≤ p.corank (p.diagonal ψ) r.root r'.root n := by
  obtain ⟨K, k, e, z⟩ := exists_relations p r r' four f d
  have w := constants p r' four
  have off (n) := (r.on_all n).imp_right And.left
  have t := r.tempered.const w off
  have field (n) := Class.sup _ ((s.copy.mul r.copy).field n) (f n).field
  have le (n) := sup_le_sup_left (le_sup_right.trans (le_sup_right.trans (f n).le)) ((s.copy.mul r.copy).kernel n)
  have q := tempered_quot t field le
  refine (eventually_le_excess_of_lt_dimOf (r.filled.const r.tempered.toSized w off) t r.pos field le k z (lt.trans_le (le_trans ?_ (q.isLUB_portion.1 ⟨⌈c⌉₊, rfl⟩)))).mono fun n h => ?_
  · have eq : 𝓕.portion (s.copy.rank * r.copy.rank * size p r'.root) ((s.copy.mul r.copy).source ⊓ source p r'.root) (fun n => (s.copy.mul r.copy).kernel n ⊔ (f n).J) =
        𝓕.portion (size p r'.root) (source p r'.root) (f · |>.J) := congrArg 𝓕.lim <| funext fun n =>
      (congrArg (· / _) ((excess_inf_sup_of_on_compl₂ (off n).1 (off n).2 (w.on_source n) (f n).off).trans (congrArg (· * _) (excess_inf_sup_of_on_compl₂ (s.copy.on_source n) (s.copy.on_kernel n)
        (On.compl (r.copy.on_source n) (r.off.disjoint n)) (On.compl (r.copy.on_kernel n) (r.off.disjoint n)))))).trans (mul_div_mul_left _ _ (r.tempered.pos n).ne')
    have y := o.mul r.mild.over
    refine eq ▸ mul_le_mul_of_nonneg_left ((Family.hull_mono y pc (Nat.le_ceil c)).trans ((Family.hull_le_mul (Y := s.copy.sys) y
      (.of_forall fun n => v.over_pad (s.mem n) (FitsWideFrames.fits ⟨s.thin.small n, s.thin.wide n⟩ ⟨s.mem n, s.width n ▸ s.one_le n⟩) (s.thin.ne_zero n))
        (Nat.cast_nonneg _)).trans_eq ?_)) q.portion_nonneg
    congr 1; funext n
    refine Eq.trans ?_ (sys_mul (off n).1 (off n).2 (w.on_source n) (f n).off)
    refine Eq.trans ?_ (congrArg (· * _) (sys_mul_of_disjoint (r.off.disjoint n) (s.copy.on_source n) (s.copy.on_kernel n) (r.copy.on_source n) (r.copy.on_kernel n)))
    simp only [Pi.mul_apply, Copy.sys]; ac_rfl
  have := Divisor.area_pos.2 p.cell.ne_zero
  have eq : p.unit r.root r'.root n = β.area ^ 2 * ((r.root n).unit * size p r'.root n) := by unfold Pair.unit; ring
  rw [Pair.corank, ← e, eq, le_div_iff₀ (mul_pos (by positivity) (mul_pos (r.unit_pos n) (w.pos n))), ← mul_assoc]
  exact h.trans_eq' (congrArg _ (mul_assoc ..).symm)

end Lower

open Lower in
theorem exists_ample (v : S.Var) [IsRich Ω] [v.Pointed] : ∃ good, Ample good ∧ ∀ {𝓕 : Family v.variety} {β} (p : Pair v 𝓕.unit β) {L L' X ξ ξ' r r'} {a b : ℕ},
    𝓕.𝒰 = hyperfilter ℕ → 𝓕.Inverse L L' → Surface.Var.HasVolumes 𝓕 (L ^ a * L' ^ b) X ξ ξ' → Grown 𝓕 (L ^ (a + 2) * L' ^ (b + 2)) r → Grown 𝓕 X r' →
      p.Apart (fun n => (r n).sites) (fun n => (r' n).sites) → p.Full (good β) (Surface.Var.jointVolume ξ ξ') r r' := by
  refine ⟨_, ample_good v, ?_⟩
  rintro 𝓕 β p L L' X ξ ξ' _ _ a b e i vol ⟨R, γ, s, q, r, rfl, -⟩ ⟨R', γ', s', q', r', rfl, thick⟩ apart K ψ c k good c0 l c' lt
  have four (n) : Four (p.T n) (p.T' n) (r.root n).sites (r'.root n).sites :=
    have l := Set.union_subset (p.le n) (p.le' n)
    ⟨p.disjoint n, (apart.left n).mono_left l, (apart.right n).mono_left l, apart.roots n, (s.copy.mul r.copy).countable n, (s'.copy.mul r'.copy).countable n⟩
  have zb := Divisor.area_pos.2 p.cell.ne_zero
  have zp := Divisor.area_pos.2 good.ne_zero
  obtain rfl | pc := c0.eq_or_lt
  · refine .of_forall fun n => (mul_neg_of_neg_of_pos lt zp).le.trans (div_nonneg (exc_nonneg ..) ?_)
    have := r.unit_pos n; have := r'.unit_pos n; have := (p.T n).unit_pos; have := (p.T' n).unit_pos
    unfold Pair.unit; positivity
  obtain ⟨ε, lt, e0, e1⟩ := ((((Continuous.tendsto' (f := fun ε : ℝ => (1 - ε) ^ 2 * c) (by fun_prop) 0 c (by simp)).eventually_const_lt lt).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  rw [← sub_pos] at e1
  obtain ⟨f, rank, m, hull⟩ := good.exists_fibre p r' k p.cell.ne_zero i ((i.mild.pow a).mul (i.symm.mild.pow b)) vol.right pc (fun _ => vol.le_hull k c0 l) four
    thick e0 e1
  rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, ← r.equivalent.hull_eq m c0] at hull
  refine e ▸ le_corank p r r' four f (fun n => good.const (𝓕.unit_pos n) (p.sized n) (p.sized' n) (p.disjoint n)) m.over c0
    ((mul_le_mul rank hull (by positivity) (rank.trans' (by positivity))).trans_lt' ?_)
  linarith [mul_lt_mul_of_pos_right lt (mul_pos zp (pow_pos zb 2))]

end SteinbergRankThree.Picard.Modules
