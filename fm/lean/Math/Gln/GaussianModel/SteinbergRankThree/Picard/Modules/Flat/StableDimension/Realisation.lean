import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.DimensionLemmas

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {κ κ' ω μ f : ℕ → ℝ} {N N' A M Q C : ℕ → Ω.Sub Unit} {R : ℕ → Set Site} {Λ : ℝ}

namespace Family

theorem little_iff_exists (p : ∀ᶠ n in 𝓕.𝒰, 0 < μ n) : 𝓕.Little μ f ↔ ∃ e : ℕ → ℝ, Tendsto e 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, f n ≤ e n * μ n := by
  refine ⟨fun h => ⟨fun n => max (f n / μ n) 0, tendsto_order.2 ⟨fun _ l => by simp [l], fun ε e => ?_⟩, p.mono fun _ p => by simp [← div_le_iff₀ p]⟩,
    fun ⟨e, t, h⟩ ε z => ?_⟩
  · filter_upwards [p, h _ (half_pos e)] with n p h using max_lt (((div_le_iff₀ p).2 h).trans_lt (half_lt_self e)) e
  · filter_upwards [p, h, t.eventually_le_const z] with n p h l using by grw [h, l]

variable (𝓕 κ N A) in
noncomputable abbrev portion : ℝ := 𝓕.lim fun n => exc (N n) (A n) / κ n

namespace Sized

variable (s : 𝓕.Sized κ N A)
include s

theorem tendsto_portion : Tendsto (fun n => exc (N n) (A n) / κ n) 𝓕.𝒰 (𝓝 (𝓕.portion κ N A)) :=
  let ⟨_, h⟩ := s.size; 𝓕.tendsto_lim (h.mono fun n h => ⟨div_nonneg (exc_nonneg ..) (s.pos n).le, (div_le_iff₀ (s.pos n)).2 h⟩)

theorem portion_nonneg : 0 ≤ 𝓕.portion κ N A := ge_of_tendsto' s.tendsto_portion fun n => div_nonneg (exc_nonneg ..) (s.pos n).le

theorem little_iff_portion : 𝓕.Little κ (fun n => exc (N n) (A n)) ↔ 𝓕.portion κ N A = 0 := by
  rw [little_iff_exists (.of_forall s.pos)]
  exact ⟨fun ⟨_, t, h⟩ => s.portion_nonneg.antisymm' (le_of_tendsto_of_tendsto s.tendsto_portion t (h.mono fun n => (div_le_iff₀ (s.pos n)).2)),
    fun e => ⟨_, e ▸ s.tendsto_portion, by simp [(s.pos _).ne']⟩⟩

theorem zero_or_over : 𝓕.portion κ N A = 0 ∨ 𝓕.Over fun n => sys (N n) (A n) := s.portion_nonneg.eq_or_lt'.imp_right fun p =>
  (s.tendsto_portion.eventually_const_lt p).mono fun n h => ⟨by simp [s.source], by simp [s.kernel], by simpa [s.pos] using h⟩

end Sized

variable (𝓕) in
instance neBot_bases : 𝓕.bases.NeBot := (frequently_true_iff_neBot _).1 fun h => by
  obtain ⟨k, h, p⟩ := ((eventually_bind.1 h).and 𝓕.slow_width_pos).exists
  have := 𝓕.neBot_pads p
  simpa using h.exists

instance : CountableInterFilter 𝓕.bases :=
  ⟨fun _ c h => mem_bind'.2 (((eventually_countable_ball c).2 fun s m => mem_bind'.1 (h s m)).mono fun _ => (countable_sInter_mem c).2)⟩

variable [Complete Ω]

variable (𝓕) in
theorem bases_isBase : ∀ᶠ p in 𝓕.bases, 𝓕.IsBase p := eventually_bind.2 (by simpa using slow_pads (𝓕 := 𝓕) fun _ : Empty => .one)

theorem Over.eventually_bases_stabilisesHulls {X} (x : 𝓕.Over X) : ∀ᶠ p in 𝓕.bases, 𝓕.Late p X := eventually_bind.2 (eventually_slow_pads_stable x)

theorem Filled.tendsto_rawHull_div (h : 𝓕.Filled κ ω N A) (s : 𝓕.Sized κ N A) (p : ∀ᶠ n in 𝓕.𝒰, 0 < ω n) (l : 0 ≤ Λ) :
    Tendsto (fun n => rawHull V.const (ω n * Λ) (N n) (A n) / (ω n * κ n)) 𝓕.𝒰 (𝓝 (𝓕.portion κ N A * 𝓕.hull (fun n => sys (N n) (A n)) Λ)) := by
  obtain h | ⟨q, Y, b, y, late, e⟩ := h
  · have t := s.tendsto_portion.mul_const Λ
    rw [s.little_iff_portion.1 h, zero_mul] at t ⊢
    refine squeeze_zero' (p.mono fun n p => div_nonneg (unnormalisedHull_nonneg (by positivity)) (mul_pos p (s.pos n)).le) (p.mono fun n p => ?_) t
    have := s.pos n
    grw [unnormalisedHull_le_mul (s.source n) (by positivity)]; exact le_of_eq (by field_simp)
  rw [hull_congr (Y := (fun n => (q n).1) * Y) (e.mono fun _ => And.left), b.null.mul_hull y l]
  refine (s.tendsto_portion.mul (Saturation.tendsto_hull late b y l)).congr' ?_
  filter_upwards [e, p] with n ⟨a, b⟩ p
  rw [← Sys.raw_sys_eq_unnormalisedHull, ← Sys.rank_mul_hull (by simp [s.source]) (by positivity), ← a, ← b, Sys.rank_sys, div_mul_div_comm, mul_comm (κ n)]

theorem Tempered.isLUB_portion (t : 𝓕.Tempered κ N A) :
    IsLUB (.range fun Λ : ℕ => 𝓕.portion κ N A * 𝓕.hull (fun n => sys (N n) (A n)) Λ) (𝓕.dimOf κ N A) := by
  rw [t.dimOf_eq .one, mul_one, ← portion]
  obtain e | p := t.portion_nonneg.eq_or_lt'
  · simp [e]
  have m := t.modest p
  exact isLUB_of_tendsto_atTop (fun _ _ l => mul_le_mul_of_nonneg_left (hull_mono m.over (by simp) (mod_cast l)) p.le)
    (((m.finiteDim.tendsto m.over.sourced).comp tendsto_natCast_atTop_atTop).const_mul _)

theorem Filled.slow_relations (h : 𝓕.Filled κ ω N A) (t : 𝓕.Tempered κ N A) (p : ∀ n, 0 < ω n) :
    ∀ᶠ Λ in 𝓕.slow, 𝓕.Relations κ ω N A fun n => minimiser V.const (ω n * Λ n) (N n) (A n) := by
  have pos (n) := mul_pos (p n) (t.pos n)
  filter_upwards [slow_of_eventually ((eventually_gt_atTop 0).mono fun (j : ℕ) z => (h.tendsto_rawHull_div t.toSized (.of_forall p) j.cast_nonneg).eventually_le_const
    (lt_add_of_le_of_pos (t.isLUB_portion.1 ⟨j, rfl⟩) (inv_pos.2 (Nat.cast_pos.2 z)))), slow_pos, slow_tendsto] with Λ le z top
  have m (n) := isMinimiser (t.source n) (mul_nonneg (p n).le (Λ n).cast_nonneg) (A n)
  have i := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
  simp only [div_le_iff₀ (pos _), (m _).eq] at le
  refine ⟨fun n => (m n).mem, (little_iff_exists (.of_forall t.pos)).2 ⟨_, by simpa using i.mul (i.const_add (𝓕.dimOf κ N A)), le.mono fun n le => ?_⟩,
    (little_iff_exists (.of_forall pos)).2 ⟨_, i, le.mono fun n le => ?_⟩⟩ <;> have := p n <;> have := z n
  · rw [inf_eq_right.2 (m n).le, mul_assoc, le_inv_mul_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by linarith [le_of_add_le_of_nonneg_right le (exc_nonneg ..)]) (p n)
  · dsimp; linarith [le_of_add_le_of_nonneg_left le (mul_nonneg (by positivity) (exc_nonneg ..))]

theorem Filled.tight (h : 𝓕.Filled κ ω N A) (t : 𝓕.Tempered κ N A) (p : ∀ᶠ n in 𝓕.𝒰, 0 < ω n) (c : ∀ n, V.const (M n))
    (null : 𝓕.Little κ fun n => exc (N n ⊓ M n) (A n)) : 𝓕.Tight κ ω N A M := by
  intro ε e
  obtain ⟨_, ⟨Λ, rfl⟩, lt, -⟩ := t.isLUB_portion.exists_between (sub_lt_self _ e)
  obtain ⟨d, z, null⟩ := (little_iff_exists (.of_forall t.pos)).1 null
  filter_upwards [((h.tendsto_rawHull_div t.toSized p Λ.cast_nonneg).sub (z.const_mul (Λ : ℝ))).eventually_const_le (lt.trans_eq (by simp)), p, null] with n h p null
  rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos p (t.pos n))] at h
  grw [rawHull_le (by positivity) (V.const.inf (t.source n) (c n)), null, Hulls.excess_self_inf₃] at h
  dsimp; linarith

theorem Sized.eventually_filled (s : 𝓕.Sized κ N A) (a : ∀ n, On (R n) (N n)) (b : ∀ n, On (R n) (A n)) : ∀ᶠ p in 𝓕.bases, ∀ f : Copy V, f.Off R →
    (∀ᶠ n in 𝓕.𝒰, f.sys n = (p n).1) → 𝓕.Filled (κ * f.rank) (fun n => (p n).2 * 𝓕.unit n ^ 2) (N ⊓ f.source) (A ⊔ f.kernel) := by
  have e {f : Copy V} (o : f.Off R) (n) := sys_mul_of_disjoint (o.disjoint n) (a n) (b n) (f.on_source n) (f.on_kernel n)
  obtain z | x := s.zero_or_over
  · refine .of_forall fun _ f o _ => .inl fun ε p => (s.little_iff_portion.2 z ε p).mono fun n h => ?_
    have := congrArg Sys.rank (e o n)
    simp at this; dsimp; nlinarith [o.pos n]
  filter_upwards [𝓕.bases_isBase, x.eventually_bases_stabilisesHulls] with p b l f o h
  exact .inr ⟨p, _, b, x, l, h.mono fun n h => ⟨by rw [← h, mul_comm, e o]; rfl, rfl⟩⟩

theorem Sized.tempered_const [V.HasWidths] (s : 𝓕.Sized κ N A) (c : ∀ n, V.const (A n)) : 𝓕.Tempered κ N A := s.tempered fun p =>
  have x := s.zero_or_over.resolve_left p.ne'
  Modest.one.covers (by simpa using covers_mul_const .one (x.mono fun n x => ⟨x.source, by simp [c], x.pos⟩)) x

variable (𝓕) in
structure Constants (κ : ℕ → ℝ) (R : ℕ → Set Site) (Q C : ℕ → Ω.Sub Unit) : Prop extends 𝓕.Sized κ Q C where
  const (n) : V.const (C n)
  on_source (n) : On (R n)ᶜ (Q n)
  on_kernel (n) : On (R n)ᶜ (C n)

namespace Constants

variable (q : 𝓕.Constants κ' R Q C) (s : 𝓕.Sized κ N A) (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n))
include q

omit [Complete Ω] in
theorem zero_or_const : 𝓕.portion κ' Q C = 0 ∨ ∀ᶠ n in 𝓕.𝒰, (sys (Q n) (C n)).Over V.const V.const :=
  q.zero_or_over.imp_right fun x => x.mono fun n x => ⟨x.source, by simp [q.const], x.pos⟩

include o

omit [Complete Ω] in
theorem sys_eq : (fun n => sys ((N ⊓ Q) n) ((A ⊔ C) n)) = (fun n => sys (N n) (A n)) * fun n => sys (Q n) (C n) :=
  funext fun n => (sys_mul (o n).1 (o n).2 (q.on_source n) (q.on_kernel n)).symm

theorem excess_inf_sup_apply_eq_mul (n) : exc ((N ⊓ Q) n) ((A ⊔ C) n) = exc (N n) (A n) * exc (Q n) (C n) := excess_inf_sup_of_on_compl₂ (o n).1 (o n).2 (q.on_source n) (q.on_kernel n)

include s

theorem sized : 𝓕.Sized (κ * κ') (N ⊓ Q) (A ⊔ C) ∧ 𝓕.portion (κ * κ') (N ⊓ Q) (A ⊔ C) = 𝓕.portion κ N A * 𝓕.portion κ' Q C := by
  have t := s.tendsto_portion.mul q.tendsto_portion
  have p (n) := mul_pos (s.pos n) (q.pos n)
  simp only [div_mul_div_comm, ← q.excess_inf_sup_apply_eq_mul o] at t
  exact ⟨⟨p, fun n => V.const.inf (s.source n) (q.source n), fun n => V.field.sup (s.kernel n) (q.kernel n), _,
    (t.eventually_le_const (lt_add_one _)).mono fun n => (div_le_iff₀ (p n)).1⟩, 𝓕.lim_eq t⟩

theorem dimOf_mul : 𝓕.dimOf (κ * κ') (N ⊓ Q) (A ⊔ C) = 𝓕.dimOf κ N A * 𝓕.portion κ' Q C := by
  rw [(q.sized s o).1.dimOf_eq .one, s.dimOf_eq .one, ← portion, ← portion, (q.sized s o).2, q.sys_eq o, mul_one, mul_one, mul_right_comm]
  obtain z | x := s.zero_or_over; · simp only [z, zero_mul]
  obtain z | c := q.zero_or_const; · simp only [z, mul_zero]
  have y : 𝓕.Over fun n => sys (Q n) (C n) := c.mono fun _ c => c.mono le_rfl V.le
  simp only [dim, fun Λ : ℕ => ((covers_mul_const x c).hull_le x (x.mul y) Λ.cast_nonneg).antisymm (hull_le_mul x y Λ.cast_nonneg)]

end Constants

theorem Tempered.const (t : 𝓕.Tempered κ N A) (q : 𝓕.Constants κ' R Q C) (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n)) :
    𝓕.Tempered (κ * κ') (N ⊓ Q) (A ⊔ C) := by
  obtain ⟨s, e⟩ := q.sized t.toSized o
  refine s.tempered fun p => ?_
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (e.symm.trans_ne p.ne')
  have m := t.modest (t.portion_nonneg.lt_of_ne' a)
  exact m.covers (q.sys_eq o ▸ covers_mul_const m.over (q.zero_or_const.resolve_left b)) (s.zero_or_over.resolve_left p.ne')

theorem Filled.const (h : 𝓕.Filled κ ω N A) (s : 𝓕.Sized κ N A) (q : 𝓕.Constants κ' R Q C) (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n)) :
    𝓕.Filled (κ * κ') ω (N ⊓ Q) (A ⊔ C) := by
  rw [Filled, (q.sized s o).1.little_iff_portion, (q.sized s o).2, mul_eq_zero, or_assoc]
  refine h.imp s.little_iff_portion.1 fun ⟨p, Y, b, y, l, e⟩ => q.zero_or_const.imp_right fun c =>
    ⟨p, _, b, y.mul (c.mono fun _ c => c.mono le_rfl V.le), l.mul_const b y c, e.mono fun n e => ⟨?_, e.2⟩⟩
  simpa only [Pi.mul_apply, e.1, mul_assoc] using congrFun (q.sys_eq o) n

theorem Sized.little_mul {a : ℝ} (q : 𝓕.Sized κ' Q C) (p : ∀ n, 0 < μ n) (h : 𝓕.Little μ fun n => f n - a * μ n) :
    𝓕.Little (μ * κ') fun n => f n * exc (Q n) (C n) - a * 𝓕.portion κ' Q C * (μ n * κ' n) := by
  obtain ⟨e, t, h⟩ := (little_iff_exists (.of_forall p)).1 h
  refine (little_iff_exists (.of_forall fun n => mul_pos (p n) (q.pos n))).2
    ⟨_, by simpa using ((t.add_const a).mul q.tendsto_portion).sub_const (a * 𝓕.portion κ' Q C), h.mono fun n h => ?_⟩
  have := q.pos n; have := exc_nonneg (Q n) (C n)
  grw [sub_le_iff_le_add.1 h]; exact le_of_eq (by field_simp)

theorem Relations.mul_const (h : 𝓕.Relations κ ω N A M) (p : ∀ n, 0 < ω n) (s : 𝓕.Sized κ N A) (q : 𝓕.Constants κ' R Q C)
    (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n) ∧ On (R n) (M n)) : 𝓕.Relations (κ * κ') ω (N ⊓ Q) (A ⊔ C) (M ⊔ C) where
  const n := V.const.sup (h.const n) (q.const n)
  null := by
    simpa [fun n => excess_kernel_inf_sup (o n).1 (o n).2.2 (o n).2.1 (q.on_source n) (q.on_kernel n)] using
      q.little_mul (a := 0) s.pos (by simpa using h.null)
  corank := by
    simpa only [q.dimOf_mul s fun n => (o n).imp_right And.left, q.excess_inf_sup_apply_eq_mul fun n => (o n).imp_right And.right, Pi.mul_apply, mul_assoc] using
      q.little_mul (μ := ω * κ) (fun n => mul_pos (p n) (s.pos n)) h.corank

theorem Tight.const (h : 𝓕.Tight κ ω N A M) (p : ∀ n, 0 < ω n) (s : 𝓕.Sized κ N A) (q : 𝓕.Constants κ' R Q C)
    (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n) ∧ On (R n) (M n)) : 𝓕.Tight (κ * κ') ω (N ⊓ Q) (A ⊔ C) (M ⊔ C) := by
  simpa only [Tight, q.dimOf_mul s fun n => (o n).imp_right And.left, q.excess_inf_sup_apply_eq_mul fun n => (o n).imp_right And.right, Pi.mul_apply, mul_assoc, neg_mul,
    neg_sub_neg] using q.little_mul (μ := ω * κ) (f := fun n => -exc (N n) (M n)) (a := -𝓕.dimOf κ N A) (fun n => mul_pos (p n) (s.pos n))
      (by simpa only [Tight, Pi.mul_apply, neg_mul, neg_sub_neg] using h)

theorem Tight.congr (h : 𝓕.Tight κ ω N A M) (_ : 𝓕.Sized κ N A) (c : ∀ n, V.const (C n) ∧ C n ≤ A n ∧ N n ≤ N' n ∧ N' n ≤ N n ⊔ C n) :
    𝓕.Tight κ ω N' A M := by
  have e : 𝓕.dimOf κ N' A = 𝓕.dimOf κ N A := iSup_congr fun Λ => congrArg _root_.Filter.lim <| map_congr <| 𝓕.eventually_over_and_pos.mono fun ⟨n, X, w⟩ ⟨x, p⟩ => by
    obtain ⟨P, B, S, a, b, k, -, o, r, rfl⟩ := Sys.exists_apart₄ X (N n) (A n) (C n) ⊥
    obtain ⟨c, null, lo, hi⟩ := c n
    have l : 0 ≤ w * 𝓕.unit n ^ 2 * Λ := by positivity
    refine congrArg (· / _) (((rawWith_mono l hi).trans ?_).antisymm (rawWith_mono l lo))
    rw [Pi.one_apply, mul_one, rawWith_eq (Class.sup _ a k) b o r, rawWith_eq a b o r, pow_unit, Indep.sup_inf (by sites) (by sites),
      unnormalisedHull_sup_of_le (V.const.inf c (by simpa using x.source)) l (inf_le_of_left_le (le_sup_of_le_left null))]
  exact fun ε p => (h ε p).mono fun n h => by dsimp; grw [e, ← (c n).2.2.1]; exact h

end Family

variable [Complete Ω]

theorem Sheaf.eventually_realised (X : Sheaf V) (t : 𝓕.Tempered κ X.source X.kernel) : ∀ᶠ p in 𝓕.bases, ∀ f : Copy V, f.Off X.sites →
    (∀ᶠ n in 𝓕.𝒰, f.sys n = (p n).1) → letI ω n := (p n).2 * 𝓕.unit n ^ 2
      𝓕.Filled (κ * f.rank) ω (X.mul f).source (X.mul f).kernel ∧
        ∀ M, 𝓕.Relations (κ * f.rank) ω (X.mul f).source (X.mul f).kernel M → (X.mul f).Realised 𝓕 (κ * f.rank) ω M := by
  filter_upwards [t.eventually_filled X.on_source X.on_kernel, (t.mono X.const_top X.le).eventually_filled X.on_top X.on_kernel,
    (t.mono (N' := X.low) (fun n => V.const.inf (X.const n) (X.const_bot n)) fun _ => inf_le_left).eventually_filled
      (fun n => Class.inf _ (X.on_source n) (X.on_bot n)) X.on_kernel, 𝓕.bases_isBase] with p all top low b f o e
  have T := t.mul o ((covers_of_eq (e.mono fun _ => Eq.symm)).null b.null (b.over.congr (e.mono fun _ => Eq.symm))).mild
  have pos := b.pos.mono fun n p => mul_pos p (pow_pos (𝓕.unit_pos n) 2)
  refine ⟨all f o e, fun M r => ?_⟩
  have tight {N} (h) (c) (l : N ≤ (X.mul f).source) :=
    Filled.tight h (T.mono c l) pos r.const fun ε e => (r.null ε e).mono fun n h => by beta_reduce; grw [l n]; exact h
  refine ⟨pos, T, all f o e, r, tight (top f o e) (X.mul f).const_top (X.mul f).le,
    tight ?_ (fun n => V.const.inf ((X.mul f).const n) (X.const_bot n)) fun _ => inf_le_left⟩
  convert low f o e using 1; exacts [inf_right_comm X.source f.source X.bot, rfl]

end SteinbergRankThree.Hodge
