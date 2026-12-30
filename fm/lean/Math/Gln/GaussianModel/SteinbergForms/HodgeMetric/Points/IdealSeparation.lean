import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)

variable {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {k : SubField K} {S T : Set Site} {I J : SitedFieldEmbedding Ω K → K.Mod Unit}

scoped instance instTopologicalSpaceSitedFieldEmbedding_stein : TopologicalSpace (SitedFieldEmbedding Ω K) :=
  .induced (fun y (E : Ω.Sub Unit) (X : K.Sub Unit) (θ : Set.Ioi (0 : ℝ)) => excMod θ (y E) X) inferInstance

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → SitedFieldEmbedding Ω K} {x : SitedFieldEmbedding Ω K} :
    Tendsto f l (𝓝 x) ↔ ∀ E : Ω.Sub Unit, ∀ θ > 0, Tendsto (fun a => excMod θ (f a E) (x E)) l (𝓝 0) := by
  rw [nhds_induced, tendsto_comap_iff]
  simp only [tendsto_pi_nhds, Function.comp]
  refine ⟨fun h E θ p => by simpa using h E (x E) ⟨θ, p⟩, fun h E X ⟨θ, p⟩ => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun a => abs_sub_le_iff.2 ?_) (h E θ p)⟩
  have : excMod θ (x E) (f a E) = excMod θ (f a E) (x E) := by simpa using excMod_swap (f a E) (x E) p
  constructor <;> linarith [excMod_triangle (f a E) (x E) X p, excMod_triangle (x E) (f a E) X p]

def Same (x y : SitedFieldEmbedding Ω K) : Prop := ∀ E : Ω.Sub Unit, x E = y E

theorem same_iff {x y : SitedFieldEmbedding Ω K} : Same x y ↔ ∀ E : Ω.Sub Unit, x E ≤ y E :=
  forall_congr' fun _ => ⟨le_of_eq, fun h => eq_of_le_of_rk_le h (by simp)⟩

theorem isClosed_same : IsClosed {q : SitedFieldEmbedding Ω K × SitedFieldEmbedding Ω K | Same q.1 q.2} := by
  have c := continuous_induced_dom (f := fun (y : SitedFieldEmbedding Ω K) (E : Ω.Sub Unit) (X : K.Sub Unit) (θ : Set.Ioi (0 : ℝ)) => excMod θ (y E) X) (t := inferInstance)
  convert isClosed_eq (c.comp continuous_fst) (c.comp continuous_snd) using 3 with q
  refine ⟨fun h => funext fun E => by simp [h E], fun h => same_iff.2 fun E => excess_eq_zero₂.1 ?_⟩
  exact tendsto_nhds_unique (tendsto_excMod_atTop ..) (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun θ p => by
    simpa using congr($h E (q.2 E) ⟨θ, p⟩).symm))

variable (k S) in
inductive IsIdeal : (SitedFieldEmbedding Ω K → K.Mod Unit) → Prop
  | term {a : Bop K} {E : Ω.Sub Unit} : a ∈ Absolute.integers k → a.On S → On S E → IsIdeal fun y => (Bop.val a).act (lat (y E))
  | sup {I J : SitedFieldEmbedding Ω K → K.Mod Unit} : IsIdeal I → IsIdeal J → IsIdeal fun y => I y ⊔ J y
  | inf {I J : SitedFieldEmbedding Ω K → K.Mod Unit} : IsIdeal I → IsIdeal J → IsIdeal fun y => I y ⊓ J y

namespace IsIdeal

theorem one : IsIdeal k S fun _ : SitedFieldEmbedding Ω K => ball 0 := by simpa using term (k := k) (S := S) (E := (⊤ : Ω.Sub Unit)) (one_mem _) .one (Class.top _)

theorem bot : IsIdeal k S fun _ : SitedFieldEmbedding Ω K => ⊥ := by simpa using term (k := k) (S := S) (E := (⊤ : Ω.Sub Unit)) (zero_mem _) .zero (Class.top _)

theorem le (h : IsIdeal k S I) (y) : I y ≤ ball 0 := by
  induction h with
  | term m => exact (act_mono _ (lat_le_ball _)).trans m.1
  | sup _ _ a b => exact sup_le a b
  | inf _ _ a => exact inf_le_left.trans a

theorem lies (h : IsIdeal k S I) (y) : Lies S (I y) := by
  induction h with
  | term _ a e => exact Lies.act (lies_lat.2 (y.on e)) a
  | sup _ _ a b => exact Class.sup _ a b
  | inf _ _ a b => exact Class.inf _ a b

theorem congr (h : IsIdeal k S I) {x y} (s : Same x y) : I x = I y := by induction h <;> simp_all [s _]

theorem mono (h : IsIdeal k S I) (l : S ⊆ T) : IsIdeal k T I := by
  induction h with
  | term m a e => exact term m (a.mono l) (On.mono e l)
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

protected theorem move (h : IsIdeal k S I) (g : Equiv.Perm Site) : IsIdeal k (g '' S) fun y => move g (I y) := by
  induction h with
  | @term a _ m o e =>
    simpa [move_act] using term (k := k) (a := g • a) ⟨m.1.perm g, by simpa only [Bop.val_perm, ← Hom.map_graph] using k.perm_mem g m.2⟩ (o.perm g) (On.image e g)
  | sup _ _ a b => simpa using a.sup b
  | inf _ _ a b => simpa using a.inf b

theorem mul_of_term {U} (h : IsIdeal k S I) (l : ∀ y, Lies Sᶜ (J y)) (t : ∀ {a : Bop K} {E : Ω.Sub Unit}, a ∈ Absolute.integers k → a.On S → On S E →
    IsIdeal k U fun y => J y * (Bop.val a).act (lat (y E))) : IsIdeal k U fun y => J y * I y := by
  have p {I} (h : IsIdeal k S I) (y) : Apart (J y) (I y) := Apart.symm ⟨S, h.lies y, l y⟩
  induction h with
  | term m a e => exact t m a e
  | sup i j a b => simpa only [mul_sup_eq (p i _) (p j _)] using a.sup b
  | inf i j a b => simpa only [mul_inf_eq (p i _) (p j _)] using a.inf b

theorem mul (i : IsIdeal k S I) (j : IsIdeal k T J) (d : Disjoint S T) : IsIdeal k (S ∪ T) fun y => I y * J y :=
  j.mul_of_term (fun y => Lies.compl (i.lies y) d.symm) fun {a E} m o e => by
    simp only [mul_comm (I _)]
    refine i.mul_of_term (fun y => Lies.compl ((term m o e).lies y) d) fun {b F} m' o' e' => ?_
    convert term (mul_mem m' m) ((o'.mono Set.subset_union_left).mul (o.mono Set.subset_union_right)) (E := F ⊓ E) (by sites) using 2 with y
    have u := y.on e
    have v := y.on e'
    rw [mul_eq_smul, ← SteinbergRankThree.act_smul ((term m o e).lies y) (o'.mono d.subset_compl_right) (by sites), ← mul_eq_smul, mul_comm, mul_eq_smul,
      ← SteinbergRankThree.act_smul (lies_lat.2 v) (o.mono d.subset_compl_left) (by sites), ← mul_eq_smul, lat_mul_lat]
    simp

end IsIdeal

variable (k) in
def IsLaw (f : SitedFieldEmbedding Ω K → ℝ → ℝ) : Prop := ∀ T : Set Site, T.Countable → ∃ S I, S.Countable ∧ Disjoint T S ∧ IsIdeal k S I ∧ f = fun y t => rk (lead t (I y))

theorem IsIdeal.isLaw (h : IsIdeal k S I) (c : S.Countable) : IsLaw k fun y t => rk (lead t (I y)) := fun T t =>
  let ⟨g, _, d⟩ := exists_perm_disjoint Set.countable_empty c t (by simp)
  ⟨_, _, c.image g, d, h.move g, by simp⟩

namespace IsLaw

variable {f g : SitedFieldEmbedding Ω K → ℝ → ℝ}

theorem nonneg (h : IsLaw k f) (y t) : 0 ≤ f y t := by obtain ⟨_, _, -, -, -, rfl⟩ := h ∅ (by simp); exact rk_nonneg _

theorem le_one (h : IsLaw k f) (y t) : f y t ≤ 1 := by obtain ⟨_, _, -, -, -, rfl⟩ := h ∅ (by simp); exact rk_le_one _

theorem mono (h : IsLaw k f) (y) : Monotone (f y) := by obtain ⟨_, _, -, -, -, rfl⟩ := h ∅ (by simp); exact monotone_rk_lead _

theorem congr (h : IsLaw k f) {x y} (s : Same x y) : f x = f y := by obtain ⟨_, _, -, -, i, rfl⟩ := h ∅ (by simp); simp [i.congr s]

theorem join (h : IsLaw k f) (h' : IsLaw k g) : IsLaw k (fun y t => f y t * g y t) ∧ IsLaw k (fun y t => 1 - (1 - f y t) * (1 - g y t)) ∧
    ∃ e, IsLaw k e ∧ ∀ y s t, f y s * g y t ≤ e y (s + t) ∧ e y (s + t) ≤ g y t + f y s * g y (s + t) := by
  obtain ⟨S, I, c, -, i, rfl⟩ := h ∅ (by simp)
  obtain ⟨T, J, c', d, j, rfl⟩ := h' S c
  have a (y) := Lies.apart (i.lies y) (j.lies y) d
  have r (y s t) : rk (lead s (I y) ⊓ lead t (J y)) = rk (lead s (I y)) * rk (lead t (J y)) := Indep.rk_inf (by have := a y; sites)
  refine ⟨by simpa only [(a _).lead_inf, r] using (((i.mono Set.subset_union_left).inf (j.mono Set.subset_union_right)).isLaw (c.union c')), ?_,
    _, (i.mul j d).isLaw (c.union c'), fun y s t => ⟨(r ..).ge.trans (rk_mono (inf_le_lead_mul s t (a y))), ?_⟩⟩
  · convert ((i.mono Set.subset_union_left).sup (j.mono Set.subset_union_right)).isLaw (c.union c') using 3 with y t
    rw [(a y).lead_sup]; linarith [rk_sup_add_inf (lead t (I y)) (lead t (J y)), r y t t]
  have l := lead_mono (le_refl (s + t)) ((mul_le_inf (i.le y) (j.le y) (a y)).trans inf_le_right)
  beta_reduce
  rw [← r]
  refine (rk_mono ?_).trans (rk_sup_le ..)
  obtain p | p := le_total (s + t) t
  · exact le_sup_of_le_left (l.trans (lead_mono p le_rfl))
  rw [← sup_inf_assoc_of_le _ (lead_mono p le_rfl), sup_comm]
  exact le_inf (lead_mul_le s t (a y)) l

theorem sum (h : IsLaw k f) (N : ℕ) : IsLaw k fun y t => 1 - (1 - f y t) ^ N := by
  induction N with
  | zero => simpa using (IsIdeal.bot (Ω := Ω) (k := k)).isLaw Set.countable_empty
  | succ N i => simpa [pow_succ] using (i.join h).2.1

theorem power (h : IsLaw k f) (N : ℕ) : ∃ g, IsLaw k g ∧ ∀ y s, f y s ^ N ≤ g y (N * s) ∧ ∀ u, g y u ≤ (Real.exp (-s) + f y s) ^ N * Real.exp u := by
  induction N with
  | zero =>
    refine ⟨_, IsIdeal.one.isLaw Set.countable_empty, fun y s => ⟨by simp, fun u => ?_⟩⟩
    obtain p | p := le_or_gt 0 u <;> simp [p, Real.exp_nonneg]
  | succ N i =>
    obtain ⟨g, l, i⟩ := i
    obtain ⟨e, l', j⟩ := (h.join l).2.2
    refine ⟨e, l', fun y s => ⟨?_, fun u => ?_⟩⟩ <;> have := h.nonneg y s
    · grw [pow_succ', (i y s).1, (j ..).1]; simp [add_mul, add_comm]
    have := (j y s (-s + u)).2
    grw [add_neg_cancel_left, (i y s).2, (i y s).2, Real.exp_add] at this
    exact this.trans_eq (by ring)

theorem correct (h : IsLaw k f) {δ η : ℝ} (p : 0 < δ) (l : δ ≤ 1) (e : 0 < η) (s t L : ℝ) : ∀ᶠ N : ℕ in atTop, ∃ g, IsLaw k g ∧ ∀ y,
    (δ ≤ f y s → 1 - η ≤ g y (N * s)) ∧ ((Real.exp (-t) + f y t) * Real.exp L ≤ δ / 2 → g y (N * L) ≤ η) := by
  obtain ⟨C, c, q⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const e).and (eventually_ge_atTop 0)).exists
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (C + 1)).eventually_le_const e] with N n
  obtain ⟨g, i, j⟩ := h.power N
  refine ⟨_, i.sum ⌈C / δ ^ N⌉₊, fun y => ⟨fun u => sub_le_sub_left ?_ _, fun u => ?_⟩⟩
  · refine (pow_le_pow_left₀ (sub_nonneg.2 (i.le_one ..)) (Real.one_sub_le_exp_neg _) _).trans (le_trans ?_ c)
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
    grw [← (j y s).1, ← u, ← Nat.le_ceil]; field_simp; rfl
  have b : g y (N * L) ≤ (δ / 2) ^ N := by have := h.nonneg y t; grw [(j y t).2, Real.exp_nat_mul, ← mul_pow, u]
  have : ⌈C / δ ^ N⌉₊ * g y (N * L) ≤ η := by
    grw [b, Nat.ceil_lt_add_one (by positivity), ← n, div_pow]; field_simp; linarith [pow_le_one₀ p.le l (n := N)]
  linarith [one_add_mul_sub_le_pow (a := 1 - g y (N * L)) (by linarith [i.le_one y (N * L)]) ⌈C / δ ^ N⌉₊]

end IsLaw

def IsRational (k : SubField K) (x : SitedFieldEmbedding Ω K) : Prop := ∀ E : Ω.Sub Unit, ∃ a ∈ Absolute.integers k, (Bop.val a).ker = x E

theorem continuous_rkMod {a : Bop K} (m : a ∈ Absolute.integers k) (E : Ω.Sub Unit) {θ : ℝ} (p : 0 < θ) :
    Continuous fun y : SitedFieldEmbedding Ω K => rkMod θ ((Bop.val a).act (lat (y E))) := by
  have b (X) : (Bop.val a).act (lat X) ≤ ball 0 := (act_mono _ (lat_le_ball _)).trans m.1
  have l (X Y) : rkMod θ ((Bop.val a).act (lat X)) - rkMod θ ((Bop.val a).act (lat Y)) ≤ excMod θ X Y := by
    have u := b X
    have v := b Y
    rw [rkMod, rkMod, excMod, ← sub_div, inf_eq_left.2 u, inf_eq_left.2 v, div_le_div_iff_of_pos_right p, sub_le_iff_le_add,
      ← len_inf_of_le (lat_le_ball X), sup_comm, sup_inf_assoc_of_le _ (ball_le_ball p.le), ← len_sup' ((Bop.val a).act (lat Y))]
    have w : lat X ≲ ball θ ⊔ lat Y := by within
    refine (len_triangle _ (ball θ ⊔ (Bop.val a).act (lat Y)) _).trans (add_le_add_left (le_trans (len_mono_right _ ?_ (w.act _)) (len_act_le (Bop.val a) _ _ w)) _)
    rw [act_sup]; exact sup_le_sup_right (by simpa using m.1.act_le θ) _
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun y => abs_sub_le_iff.2 ⟨l .., (l ..).trans_eq ?_⟩) (tendsto_iff.1 (tendsto_id (x := 𝓝 x)) E θ p)
  simpa using excMod_swap (y E) (x E) p

end SteinbergForms.Cover.Points
