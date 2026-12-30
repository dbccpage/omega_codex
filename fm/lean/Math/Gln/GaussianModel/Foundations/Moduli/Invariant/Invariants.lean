import Gln.GaussianModel.Foundations.Moduli.Invariant.Limit

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Invariants Nullstellensatz
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {α β ι κ μ : Type} [Finite α] [Finite β] [Finite ι] [Finite κ] [Finite μ] {R S : Set Site} {q : ℝ}
  {F : SubField Ω} {τ : TripodRankType Ω} {τ' : TripodRankType Ω'} {σ : PartialFieldEmb F Ω'}

structure InvariantExpression (Ω : Lin) (ι : Type) where
  {α κ : Type}
  [finite : Finite α]
  [finite' : Finite κ]
  [nonempty : Nonempty κ]
  p : Pattern α
  rel : Ω.Sub (α ⊕ ι × κ)
  S : Set Site
  countable : S.Countable

attribute [instance] InvariantExpression.finite InvariantExpression.finite' InvariantExpression.nonempty

namespace Invariants

def Best (S : Set Site) (d : Ω.Sub ι → ℝ) (s : ℝ) (X : Ω.Sub ι) : Prop := On S X ∧ ∀ Z, On S Z → d Z - s * rk Z ≤ d X - s * rk X

theorem exists_near {d : Ω.Sub ι → ℝ} {E a b} (h : Supermodular d a b) (e : IsShadow (On S ·) d E) (s : ℝ) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ u in 𝓝[<] s, ∀ᶠ ε in 𝓝[>] 0, ∀ d' X, (∀ Z, dist (d' Z) (d Z) ≤ 2 * ε) → Best S d' u X → dist (E s) X < δ := by
  obtain ⟨v, c, l⟩ := ((Metric.tendsto_nhds.1 (E.tendsto_lt s) (δ / 3) (by positivity)).and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsLT l] with u i
  have l := sub_pos.2 i.1; have l' := sub_pos.2 i.2
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (u - v) * δ / 12), Ioo_mem_nhdsGT (by positivity : 0 < (s - u) * δ / 12)]
    with ε ⟨_, k⟩ ⟨_, k'⟩ d' X n ⟨o, m⟩
  replace m Z (z : On S Z) : d Z - u * rk Z ≤ d X - u * rk X + 4 * ε := by linarith [m Z z, abs_le.1 (n Z), abs_le.1 (n X)]
  have x : exc (E s) X ≤ δ / 3 := le_of_mul_le_mul_left (by
    rw [excess_eq_rank_sub_rank_inf₂]; linear_combination m _ (Class.sup _ (e.mem s) o) + e.max s (Class.inf _ (e.mem s) o) + h.add_le (E s) X + u * rk_sup_add_inf (E s) X + 4 * k') l'
  have y : exc X (E v) ≤ δ / 3 := le_of_mul_le_mul_left (by
    rw [excess_eq_rank_sub_rank_inf₂]; linear_combination m _ (Class.inf _ o (e.mem v)) + e.max v (Class.sup _ o (e.mem v)) + h.add_le X (E v) + v * rk_sup_add_inf X (E v) + 4 * k) l
  linarith [dist_eq_excess_add_excess (E s) X, excess_triangle₄ X (E v) (E s), excess_le_dist₂ (E v) (E s)]

theorem on_map (σ : PartialFieldEmb F Ω') {X : Ω.Sub ι} (m : F X) : On S X → On S (σ X) := (PPoint.ofPEmb σ.toPartialRankEmbedding le_rfl σ.map_perm).on m

variable [Complete Ω] [Complete Ω']

theorem exists_best (k : F.HasPackings) (σ : PartialFieldEmb F Ω') {Y : Ω.Sub ((ι × κ) × β)} [Nonempty κ] [Nonempty β] (y : F Y) (c : S.Countable) (s : ℝ) :
    ∃ X, F X ∧ Best S (fun Z => rk (Y ⊓ (Z.left κ).left β)) s X ∧ Best S (fun Z => rk (σ Y ⊓ (Z.left κ).left β)) s (σ X) := by
  obtain ⟨T, t, o⟩ := exists_on Y
  obtain ⟨Φ, p, m, o'⟩ := Class.Ample.exists_packing ⟨⟨F.closed, F.perm_mem⟩, k⟩ (κ × β) (c.union t)
  obtain ⟨Y, rfl⟩ := F.exists_incl y; obtain ⟨Φ, rfl⟩ := F.exists_incl m
  let X := shadow S (Flag.ind (pack (packAlong ι Φ) (Y.reindex (.prodAssoc ι κ β)))) (s / Nat.card (κ × β))
  have {K : Lin} [Tensor K] [Complete K] (j : SitedFieldEmbedding F.lin K) : Best S (fun Z => rk (j Y ⊓ (Z.left κ).left β)) s (j X) := by
    have p := (SubField.isPacking_of_emb _ p).hom j.toHom
    have o := On.inr (S := S) (j.on (F.incl.on_iff.1 o)); have o' := j.on (F.incl.on_iff.1 o')
    let C := pack (packAlong ι (j Φ)) ((j Y).reindex (.prodAssoc ι κ β))
    have e : shadow S (Flag.ind C) (s / Nat.card (κ × β)) = j X := by
      simpa [-Nat.card_prod] using DFunLike.congr_fun (shadow_img (Shadow.lawSupportedIn_ind (pack (packAlong ι Φ) (Y.reindex (.prodAssoc ι κ β)))) j S) (s / Nat.card (κ × β))
    have h := isShadow_shadow (Shadow.lawSupportedIn_ind C) S
    have r {Z} (z : On S Z) : rk (C ⊓ Z) = rk (j Y ⊓ (Z.left κ).left β) / Nat.card (κ × β) := by
      have z := On.inl (T := T) z
      conv_lhs => rw [← p.pack_left (On.indep_compl z o')]
      rw [← (p.along ι).pack_inf, p.rk_packAlong (On.indep_compl (by in_class) o'), ← rk_reindex (.prodAssoc ι κ β)]
      congr 2; ext; simp [forall_comm (α := β)]
    refine ⟨e ▸ h.mem _, fun Z z => ?_⟩
    have := h.max (s / Nat.card (κ × β)) z
    rw [Flag.meanOn_ind, Flag.meanOn_ind, r z, r (h.mem _), e] at this
    simp only [div_mul_eq_mul_div, ← sub_div] at this
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)).1 this
  exact ⟨F.incl X, by simp, this F.incl, this σ.toSitedFieldEmbedding⟩

end Invariants

namespace InvariantExpression
variable (r : InvariantExpression Ω ι)

abbrev map (σ : PartialFieldEmb F Ω') : InvariantExpression Ω' ι := ⟨r.p, σ r.rel, r.S, r.countable⟩
abbrev rescale (h : 0 < q) : InvariantExpression Ω ι := ⟨r.p.rescale h, r.rel, r.S, r.countable⟩
abbrev copy (g : Equiv.Perm Site) : InvariantExpression Ω ι := ⟨r.p, perm g r.rel, g '' r.S, r.countable.image g⟩

def meet (τ : TripodRankType Ω) (Z : Ω.Sub ι) : ℝ := τ.rank r.p (r.rel ⊓ (Z.left r.κ).comap .snd) / Nat.card r.κ

theorem meet_eq (τ : TripodRankType Ω) (Z : Ω.Sub ι) : r.meet τ Z =
    (τ r.p (r.rel.relPreimage (Z.left r.κ)) - τ r.p (r.rel.comap .inl) + rk (r.rel.comap .inr ⊓ Z.left r.κ)) / Nat.card r.κ := by
  unfold meet TripodRankType.rank; congr 3
  · rw [inf_comm]; rfl
  · congr 1; ext; simp
  · ext; simp

theorem dist_meet {θ : TripodRankType Ω} {ε} (h : ∀ K, dist (θ r.p K) (τ r.p K) ≤ ε) (Z) : dist (r.meet θ Z) (r.meet τ Z) ≤ 2 * ε := by
  rw [meet_eq, meet_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  refine (div_le_self (abs_nonneg _) (Nat.one_le_cast.2 Nat.card_pos)).trans (abs_le.2 ?_)
  constructor <;> linarith [abs_le.1 (h (r.rel.relPreimage (Z.left r.κ))), abs_le.1 (h (r.rel.comap .inl))]

theorem supermodular (h : Supermodular (τ r.p) 0 1) : Supermodular (r.meet τ) 0 1 := by
  have n : (0 : ℝ) < Nat.card r.κ := Nat.cast_pos.2 Nat.card_pos
  let K (Z : Ω.Sub ι) := r.rel ⊓ (Z.left r.κ).comap .snd
  let d (X : Ω.Sub (r.α ⊕ ι × r.κ)) := τ r.p (X.map .fst) + rk X - rk (X.map .fst)
  have e Z : r.meet τ Z = (d (K Z) - τ r.p (r.rel.comap .inl)) / Nat.card r.κ := by
    rw [meet, TripodRankType.rank, show (K Z).comap .inl = r.rel.comap .inl by ext; simp [K]]; congr 1; linear_combination rk_map_fst_add (K Z)
  have m {X Y} (l : X ≤ Y) : d X ≤ d Y := by
    linear_combination h.ge (map_mono .fst l) + rk_mono (comap_mono .inr l) - rk_map_fst_add X + rk_map_fst_add Y
  have k : Monotone K := fun X Y l => by unfold K; gcongr
  refine ⟨by simp [meet_eq, relPreimage_bot], fun X Y => ?_, fun l => ?_, fun {X Y} l => ?_⟩ <;> simp only [e, ← add_div, ← sub_div]
  · refine div_le_div_of_nonneg_right ?_ n.le
    have a := m (k.le_map_sup X Y)
    rw [show K (X ⊓ Y) = K X ⊓ K Y by ext; simp [K, forall_and]; tauto]
    simp only [d, Lin.Sub.map_sup] at a ⊢
    linear_combination a + h.add_le ((K X).map .fst) ((K Y).map .fst) + h.le ((gc Mat.fst).monotone_l.map_inf_le (K X) (K Y)) -
      rk_sup_add_inf (K X) (K Y) + rk_sup_add_inf ((K X).map .fst) ((K Y).map .fst)
  · rw [le_div_iff₀ n]; linarith [m (k l)]
  · have a := (excess_inf_inf r.rel _ r.rel _).trans (add_le_add (excess_self₃ _).le (excess_comap_le₄ .snd (Y.left r.κ) (X.left r.κ)))
    rw [excess_of_ge₂ (k l), excess_of_ge₂ (by gcongr), rk_left, rk_left] at a
    rw [div_le_iff₀ n]; linear_combination a + h.le (map_mono .fst (k l))

theorem meet_type {V : Rough Ω β} (h : V.HasLeg r.p.t) (o : V.In (On R)) (k : On Rᶜ r.rel) {Z} (z : On Rᶜ Z) : r.meet V.type Z =
    (rk (V.value r.p r.rel ⊓ (Z.left r.κ).left β) - Nat.card r.κ * rk V.zero * rk Z) / (Nat.card r.κ * exc (V.A r.p.t) V.zero) := by
  have z' := Class.left _ (κ := r.κ) z
  have a := (h.times o).map_inf k (Class.comap _ (f := .snd) z')
  rw [(h.times o).map_comap _ z'] at a; simp only [times_apply] at a
  have b := h.rk_inf_lax o ((h.leg.lax r.rel).relImage (h.leg.induce (V.steps r.p))) z'
  rw [h.lift_value, relImage, ← map_inf_comap, inf_assoc, ← a] at b
  rw [meet, h.rank_eq o (by in_class), relImage, b, rk_left]; ring

def shadow (τ : TripodRankType Ω) : Flag (Ω.Sub ι) := shadowOf (On r.S ·) (r.meet τ)

theorem shadow_rescale (h : 0 < q) : r.shadow (τ.rescale h) = (r.rescale h).shadow τ := rfl

variable [Complete Ω] [Complete Ω']

theorem isShadow (h : τ.In F) : IsShadow (On r.S ·) (r.meet τ) (r.shadow τ) :=
  (r.supermodular (h.supermodular _)).isShadowOf (Flag.isLat_class _) (On.closed _ ι)

theorem shadow_copy (h : τ.In F) (g s) : (r.copy g).shadow τ s = perm g (r.shadow τ s) := by
  refine DFunLike.congr_fun ((r.isShadow h).map (Flag.Map.isEmb_ofEmb (perm g)) (fun Y => ?_) fun Z => ?_).shadowOf_eq s
  · obtain ⟨Y, rfl⟩ : ∃ X, perm g X = Y := ⟨_, perm_perm_inv g Y⟩
    simp
  · change (r.copy g).meet τ (perm g Z) = _
    simp only [meet, TripodRankType.rank, ← Lax.map_left, ← Hom.map_comap, ← Hom.map_inf, ← Hom.map_map, h.perm_eq, Emb.rk_eq]

end InvariantExpression

variable [Complete Ω] [Complete Ω']

theorem TripodRankType.Takes.shadow (h : TripodRankType.Takes σ τ τ') (k : F.HasPackings) (r : InvariantExpression Ω ι) (m : F r.rel) (s) :
    F (r.shadow τ s) ∧ σ (r.shadow τ s) = (r.map σ).shadow τ' s := by
  suffices ∀ δ > 0, ∃ X, F X ∧ dist (r.shadow τ s) X < δ ∧ dist ((r.map σ).shadow τ' s) (σ X) < δ by
    have f := F.closed.of_dist fun δ d => (this δ d).imp fun _ h => ⟨h.1, h.2.1⟩
    refine ⟨f, eq_of_forall_dist_le fun δ d => ?_⟩
    obtain ⟨X, x, a, b⟩ := this _ (half_pos d)
    linarith [σ.dist_eq f x, dist_triangle_right (σ (r.shadow τ s)) ((r.map σ).shadow τ' s) (σ X)]
  intro δ d
  obtain ⟨u, a, b⟩ := ((exists_near (r.supermodular (h.left.supermodular _)) (r.isShadow h.left) s d).and
    (exists_near ((r.map σ).supermodular (h.right.supermodular _)) ((r.map σ).isShadow h.right) s d)).exists
  obtain ⟨ε, ⟨a, b⟩, e⟩ := ((a.and b).and self_mem_nhdsWithin).exists
  obtain ⟨β, _, V, v, n, n'⟩ := h r.p ε e
  obtain ⟨R, c, o⟩ := n.exists_on
  obtain ⟨T, t, o'⟩ := exists_on r.rel
  obtain ⟨g, dj⟩ := Site.exists_disjoint c (r.countable.union t)
  rw [disjoint_union_left] at dj
  obtain ⟨W, w, l, o, e, e'⟩ : ∃ W : Rough Ω β, W.In F.toClass ∧ (W.HasLeg r.p.t ∧ (W.map (σ ·)).HasLeg r.p.t) ∧ W.In (On (g '' R)) ∧
      W.type = V.type ∧ (W.map (σ ·)).type = (V.map (σ ·)).type := by
    have : (V.map (perm g ·)).map (σ ·) = (V.map (σ ·)).map (perm g ·) := by simp only [Rough.map_map]; exact v.map_congr fun _ => σ.map_perm g
    exact ⟨V.map (perm g ·), v.map fun _ => F.perm_mem g, ⟨⟨n.toValid.map fun _ _ => (perm g).mono, by simpa [Rough.map, lt_iff_le_not_ge] using n.lt⟩,
      this ▸ ⟨n'.toValid.map fun _ _ => (perm g).mono, by simpa [Rough.map, lt_iff_le_not_ge] using n'.lt⟩⟩, o.map fun _ o => On.image o g,
      V.type_map_perm g, this ▸ Rough.type_map_perm _ g⟩
  have : Nonempty β := by by_contra! e; exact n.lt.not_ge fun x _ => by simp [Subsingleton.elim x 0]
  have p : 0 < Nat.card r.κ * exc (W.A r.p.t) W.zero := mul_pos (Nat.cast_pos.2 Nat.card_pos) l.1.pos
  obtain ⟨X, x, y, z⟩ := exists_best k σ (w.value r.p m) r.countable (Nat.card r.κ * rk W.zero + u * (Nat.card r.κ * exc (W.A r.p.t) W.zero))
  replace o' := On.compl o' dj.2.symm
  refine ⟨X, x, a _ X (r.dist_meet n.near) ⟨y.1, fun Z i => ?_⟩, b _ _ ((r.map σ).dist_meet n'.near) ⟨z.1, fun Z i => ?_⟩⟩
  · have f {Z} (i : On r.S Z) := (eq_div_iff p.ne').1 (r.meet_type l.1 o o' (On.compl i dj.1.symm))
    rw [← e]; exact le_of_mul_le_mul_right (by linear_combination y.2 Z i + f i - f y.1) p
  · have f {Z} (i : On r.S Z) := (r.map σ).meet_type l.2 ⟨on_map σ w.1 o.1, fun t => ⟨on_map σ (w.2 t).1 (o.2 t).1, on_map σ (w.2 t).2.1 (o.2 t).2.1,
      on_map σ (w.2 t).2.2 (o.2 t).2.2⟩⟩ (on_map σ m o') (On.compl i dj.1.symm)
    simp only [show rk (W.map (σ ·)).zero = _ from σ.rk_eq w.1, show exc ((W.map (σ ·)).A r.p.t) (W.map (σ ·)).zero = _ from σ.exc_apply_apply (w.2 _).1 w.1,
      eq_div_iff p.ne'] at f
    rw [← e']; exact le_of_mul_le_mul_right (by have := z.2 Z i; rw [w.map_value r.p σ.toPHom m] at this; linear_combination this + f i - f z.1) p

end GaussianFoundations.Moduli
