import Gln.GaussianModel.MaassForms.Curve.Slopes.LeastSlopes
import Gln.GaussianModel.MaassForms.Curve.Slopes.FinePointSets
import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.Product

noncomputable section

namespace Maass.Slopes

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology HarderNarasimhanLattice

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {v : C.Var} {M : Marking Ω G P ι} {N : Marking Ω G P κ} {L : Marking Ω G P (ι × κ)} {R X X' : Ω.Sub ι} {Y Y' : Ω.Sub κ}
  {S : Set Site} {a s t δ ε : ℝ}

theorem markedHeight_perm (o : ∀ m ∈ M, On S m.2) {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) (X) : v.htm M (perm g X) = v.htm M X := by
  have := v.h0m_perm g M X
  rw [Set.image_congr (g := id) fun m h => by rw [On.fixed (o m h) f]; rfl, Set.image_id] at this
  simp [Curve.Var.htm, this]

variable (k : v.IsMarking M)
include k

theorem markedHeight_nonneg (x : v.Subbundle₃ X) : 0 ≤ v.htm M X := by simpa [v.h0m_of_nonpos] using v.mul_rk_sub_h0m_le_markedHeight k x 0

theorem markedHeight_bot : v.htm M ⊥ = 0 :=
  (le_of_tendsto' (v.tendsto_markedHeight k v.Subbundle₃.bot) fun w => by simp [rk_bot, v.h0m_nonneg]).antisymm (markedHeight_nonneg k v.Subbundle₃.bot)

theorem le_h0m (r : v.field R) (x : v.Subbundle₃ X) (l : X ≤ R) (w) : w * rk X - v.htm M X ≤ v.h0m M R w := by
  linarith [v.mul_rk_sub_h0m_le_markedHeight k x w, v.h0m_mono k (v.mem_field_of_bdl x) r le_rfl l w]

theorem h0m_eq (r : v.field R) (w) : v.h0m M R w = w * rk (v.markedStep M R w) - v.htm M (v.markedStep M R w) := by
  rw [← v.h0m_stepm_of_ge k r le_rfl, v.h0m_stepm_of_le k r le_rfl]

def marked : HarderNarasimhanLattice (fun X : Ω.Sub ι => v.Subbundle₃ X) rk fun X => -v.htm M X :=
  .ofRank (fun x y => ⟨v.Subbundle₃.sup x y, v.Subbundle₃.inf x y, by linarith [v.markedHeight_sup_add_inf_le k x y]⟩) ⟨0, fun _ x => neg_nonpos.2 (markedHeight_nonneg k x)⟩

instance : (marked k).IsComplete := isComplete_of_closed _ fun c => by simpa only [le_neg] using v.isClosed_setOf_markedHeight_le k (-c)

theorem on_marked_step (o : ∀ m ∈ M, On S m.2) (h : Pair (v.Subbundle₃ ·) X' X) (x' : On S X') (x : On S X) (t) : On S ((marked k).step X' X t) := by
  obtain ⟨U, c, y', y, m⟩ := Site.exists_large ((eventually_on X').and ((eventually_on X).and (k.finite.eventually_all.2 fun m _ => eventually_on m.2)))
  refine ⟨S ∩ U, Set.inter_subset_left, c.mono Set.inter_subset_right, fun g f => eq_of_le_of_rk_le ?_ (by simp)⟩
  refine (marked k).le_step_of_max h ((v.subbundle_perm g).2 ((marked k).step_mem h t)) ((On.fixed (On.inter x' y') f).ge.trans ?_)
    (le_trans ?_ (On.fixed (On.inter x y) f).le) ?_
  · simpa using (marked k).le_step h t
  · simpa using (marked k).step_le h t
  · rw [(marked k).h0_step h, markedHeight_perm (fun p i => On.inter (o p i) (m p i)) f, Emb.rk_eq]

variable [IsRich Ω]

theorem fine_step (h : Pair (v.Subbundle₃ ·) X' X) (g : (marked k).QuotientSlopesGe X' X s) (d : 0 < δ) (e : 0 < ε) :
    ∀ᶠ a in atTop, ∀ᶠ c in fine v a, rk X - rk (v.markedStep (M ∪ c.marks X') X (a - s + δ)) ≤ ε := by
  have q := half_pos (mul_pos d e)
  have f' := v.mem_field_of_bdl h.1
  have f := v.mem_field_of_bdl h.2
  filter_upwards [eventually_gt_atTop 0, (tendsto_atTop_add_const_right _ (-s) tendsto_id).eventually
    ((v.tendsto_markedHeight k h.1).eventually_const_le (sub_lt_self _ q))] with a p big
  filter_upwards [cost_eventually_fine_markedHeight_increment_mem_Icc k f', (cost_tendsto_mul_excess_fine k f' h.1 p).eventually_le_const (u := δ * ε / 2) (by simpa using q)] with c rate small
  have n := marking_union k (c.marking f')
  have b := v.bdl_stepm_of_field n f (a - s + δ)
  have l := sup_le (v.stepm_le n f (a - s + δ)) h.le
  have top := (le_h0m n f h.2 le_rfl _).trans (h0m_eq n f (a - s + δ)).le
  generalize v.markedStep _ X _ = V at *
  have r := (rate _ _ (v.Subbundle₃.sup b h.1) h.2 l).2
  have r' := (rate _ _ v.Subbundle₃.bot (v.Subbundle₃.inf b h.1) bot_le).1
  have := g _ (v.Subbundle₃.sup b h.1) le_sup_right l
  simp only [CellFamily.cost, markedHeight_bot k, markedHeight_bot n, id] at r r' small big this
  refine le_of_mul_le_mul_left ?_ d
  linarith [v.markedHeight_sup_add_inf_le n b h.1, le_h0m k f' (v.Subbundle₃.inf b h.1) inf_le_right (a + -s),
    congrArg ((a - s) * ·) (rk_sup_add_inf V X')]

theorem fine_shift (h : Pair (v.Subbundle₃ ·) X' X) (r : v.field R) (l : X ⊓ R ≤ X') (p : 0 < a) (e : 0 < ε) :
    ∀ᶠ c in fine v a, ∀ Z V, v.Subbundle₃ Z → v.Subbundle₃ V → X' ≤ Z → V ≤ X → a * (rk V - rk Z) - ε ≤ c.cost M R V - c.cost M R Z := by
  filter_upwards [cost_eventually_fine_markedHeight_increment_mem_Icc k r, ((cost_tendsto_mul_excess_fine k r h.2 p).sub (cost_tendsto_mul_excess_fine k r h.1 p)).eventually_const_le (sub_lt_self _ e)] with c rate full Z V z b u w
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (le_inf l inf_le_right).antisymm (inf_le_inf_right R h.le)] at full
  linarith [(rate _ _ h.1 z u).2, (rate _ _ b h.2 w).2]

omit k in
def IsProd (M : Marking Ω G P ι) (N : Marking Ω G P κ) (L : Marking Ω G P (ι × κ)) : Prop :=
  ∀ p ∈ L, ∃ m ∈ insert (0, ⊥) M, ∃ n ∈ insert (0, ⊥) N, p = (m.1 + n.1, m.2.left κ ⊔ n.2.right ι)

omit k in
theorem IsProd.isProd_union_marks (p : IsProd M N L) (c c' : CellFamily v) (x : v.field X) (y : v.field Y) :
    IsProd (M ∪ c.marks X) (N ∪ c'.marks Y) (L ∪ c.marks (X.left κ) ∪ c'.marks (Y.right ι)) := by
  rintro q ((h | ⟨z, h, rfl⟩) | ⟨z, h, rfl⟩)
  · obtain ⟨m, i, n, j, e⟩ := p q h; exact ⟨m, i.imp_right .inl, n, j.imp_right .inl, e⟩
  · exact ⟨_, .inr (.inr ⟨z, h, rfl⟩), _, .inl rfl, by simp [(v.val z).map_left x]⟩
  · exact ⟨_, .inl rfl, _, .inr (.inr ⟨z, h, rfl⟩), by simp [(v.val z).map_right y]⟩

variable (n : v.IsMarking N) (l : v.IsMarking L) (p : IsProd M N L) (oM : ∀ m ∈ M, On S m.2) (oN : ∀ m ∈ N, On Sᶜ m.2)
include n l p oM oN

theorem ge_tens (h : Pair (fun X => v.Subbundle₃ X ∧ On S X) X' X) (h' : Pair (fun Y => v.Subbundle₃ Y ∧ On Sᶜ Y) Y' Y) (g : (marked k).QuotientSlopesGe X' X s)
    (g' : (marked n).QuotientSlopesGe Y' Y t) : (marked l).QuotientSlopesGe (X'.tens Y ⊔ X.tens Y') (X.tens Y) (s + t) := fun Z z lo hi => by
  obtain ⟨⟨x', oX'⟩, ⟨x, oX⟩, lX⟩ := h
  obtain ⟨⟨y', oY'⟩, ⟨y, oY⟩, lY⟩ := h'
  have q : Pair (v.Subbundle₃ ·) (X'.tens Y ⊔ X.tens Y') (X.tens Y) := ⟨v.Subbundle₃.sup (v.Subbundle₃.tens x' y) (v.Subbundle₃.tens x y'), v.Subbundle₃.tens x y, lo.trans hi⟩
  have f := v.mem_field_of_bdl q.2
  have fX := v.mem_field_of_bdl x'
  have fY := v.mem_field_of_bdl y'
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 * (rk (X.tens Y) - rk Z) + 4)
  obtain ⟨w, w₁, w₂⟩ := (((v.tendsto_markedHeight l q.2).eventually_const_le (sub_lt_self _ d)).and (eventually_ge_atTop (2 * δ - s - t))).exists
  obtain ⟨η, e', small'⟩ := exists_pos_mul_lt d ((w - (2 * δ - s - t)) * (rk X + rk Y))
  obtain ⟨a, pos, a₁, a₂⟩ := ((eventually_gt_atTop 0).and ((fine_step k ⟨x', x, lX⟩ g d e').and (fine_step n ⟨y', y, lY⟩ g' d e'))).exists
  have := fine_neBot (v := v) pos
  obtain ⟨c, r, shift⟩ := (a₁.and (fine_shift l q (v.field.left fX) (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))) pos d)).exists
  have l₁ := marking_union l (c.marking (v.field.left fX))
  obtain ⟨c', r', shift'⟩ := (a₂.and (fine_shift l₁ q (v.field.right fY) (le_sup_of_le_right (inf_le_inf_right _ inf_le_left)) pos d)).exists
  have l₂ := marking_union l₁ (c'.marking (v.field.right fY))
  have k' := marking_union k (c.marking fX)
  have n' := marking_union n (c'.marking fY)
  have big := rk_mono (le_sup_of_le_left (b := Z) (v.markedStep_tens_le k' n' l₂ (p.isProd_union_marks c c' fX fY) (v.mem_field_of_bdl x) (v.mem_field_of_bdl y) oX oY
    (c.on_union fX oX' oM) (c'.on_union fY oY' oN) (a - s + δ) (a - t + δ)))
  rw [Tensor.rk_tens (v.on_stepm k' (v.mem_field_of_bdl x) oX (c.on_union fX oX' oM) _) (v.on_stepm n' (v.mem_field_of_bdl y) oY (c'.on_union fY oY' oN) _)] at big
  have b := v.bdl_stepm_of_field l₂ f (a - s + δ + (a - t + δ))
  have le := sup_le (v.stepm_le l₂ f (a - s + δ + (a - t + δ))) hi
  have top := (le_h0m l₂ f (v.Subbundle₃.inf b z) (inf_le_right.trans hi) _).trans (h0m_eq l₂ f (a - s + δ + (a - t + δ))).le
  generalize v.markedStep _ (X.tens Y) _ = V at *
  have near : rk (X.tens Y) - rk (V ⊔ Z) ≤ (rk X + rk Y) * η := by
    rw [Tensor.rk_tens oX oY]
    linarith only [big, mul_le_mul_of_nonneg_right r (rk_nonneg Y), mul_le_mul_of_nonneg_left r' (rk_nonneg (v.markedStep (M ∪ c.marks X') X (a - s + δ))),
      mul_le_mul_of_nonneg_right (rk_mono (v.stepm_le k' (v.mem_field_of_bdl x) (a - s + δ))) e'.le]
  specialize shift Z _ z (v.Subbundle₃.sup b z) lo le
  specialize shift' Z _ z (v.Subbundle₃.sup b z) lo le
  simp only [CellFamily.cost] at shift shift' ⊢
  linarith only [shift, shift', top, v.markedHeight_sup_add_inf_le l₂ b z, w₁, le_h0m l f (v.Subbundle₃.sup b z) le w, mul_le_mul_of_nonneg_left near (sub_nonneg.2 w₂), small, small',
    congrArg ((a - s + δ + (a - t + δ)) * ·) (rk_sup_add_inf V Z)]

theorem product (top : Nat.card κ * v.htm M ⊤ + Nat.card ι * v.htm N ⊤ ≤ v.htm L ⊤) :
    Product (marked k) (marked n) (marked l) (fun X => v.Subbundle₃ X ∧ On S X) (fun Y => v.Subbundle₃ Y ∧ On Sᶜ Y) fun X Y => X.tens Y := by
  have side {ι} [Finite ι] {M : Marking Ω G P ι} (k : v.IsMarking M) {S} (o : ∀ m ∈ M, On S m.2) {X' X} (h : Pair (fun X => v.Subbundle₃ X ∧ On S X) X' X) :
      Pair (v.Subbundle₃ ·) X' X ∧ ∀ t, v.Subbundle₃ ((marked k).step X' X t) ∧ On S ((marked k).step X' X t) :=
    have q : Pair (v.Subbundle₃ ·) X' X := ⟨h.1.1, h.2.1, h.le⟩
    ⟨q, fun t => ⟨(marked k).step_mem q t, on_marked_step k o q h.1.2 h.2.2 t⟩⟩
  refine Lower.product ⟨side k oM, side n oN, tens_inf_tens, fun x y => ⟨v.Subbundle₃.tens x.1 y.1, Tensor.rk_tens x.2 y.2⟩, ge_tens k n l p oM oN⟩
    ⟨⟨Class.bot _, Class.bot _⟩, ⟨Class.top _, Class.top _⟩, bot_le⟩ ⟨⟨Class.bot _, Class.bot _⟩, ⟨Class.top _, Class.top _⟩, bot_le⟩
    (neg_eq_zero.2 (markedHeight_bot k)) (neg_eq_zero.2 (markedHeight_bot n)) (neg_eq_zero.2 (markedHeight_bot l)) ?_
  rw [show (⊤ : Ω.Sub ι).tens (⊤ : Ω.Sub κ) = ⊤ by ext; simp, rk_top, rk_top]; linarith

end Maass.Slopes
