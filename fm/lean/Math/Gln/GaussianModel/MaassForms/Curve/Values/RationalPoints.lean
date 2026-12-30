import Gln.GaussianModel.MaassForms.Curve.Values.Boxes
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

variable (v : C.Var)

def cells : Filter (Frame Ω G P × Profile G) where
  sets := {s | ∃ (w : ℝ) (R : Set Site), R.Countable ∧ ∀ T ∈ v.frames, w ≤ T.width → Disjoint T.sites R → ∀ᶠ α in thin G, (T, α) ∈ s}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, R, c, h⟩ l => ⟨w, R, c, fun T m a b => (h T m a b).mono fun _ h => l h⟩
  inter_sets := fun ⟨w, R, c, h⟩ ⟨w', R', c', h'⟩ => ⟨max w w', R ∪ R', c.union c', fun T m a b =>
    (h T m (le_of_max_le_left a) (b.mono_right le_sup_left)).and (h' T m (le_of_max_le_right a) (b.mono_right le_sup_right))⟩

theorem cells_mem : ∀ᶠ i in cells v, i.1 ∈ v.frames ∧ 0 < i.2.mass ∧ i.2.mass < i.1.width :=
  ⟨1, ∅, by simp, fun _ m l _ => (thin_Ioo (one_pos.trans_le l)).mono fun _ h => ⟨m, h⟩⟩

theorem cells_off (X : Ω.Sub ι) : ∀ᶠ i in cells v, On i.1.sitesᶜ X :=
  let ⟨R, c, o⟩ := exists_on X; ⟨0, R, c, fun _ _ _ d => .of_forall fun _ => On.compl o d⟩

theorem cells_width : Tendsto (·.1.width) (cells v) atTop := tendsto_atTop.2 fun w => ⟨w, ∅, by simp, fun _ _ l _ => .of_forall fun _ => l⟩

instance : (cells v).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨w, _, c, h⟩ =>
  let ⟨T, m, e, d⟩ := v.exists_frame w c; (h T m e.ge d).exists.elim fun _ h => ⟨_, h⟩

theorem cells_move (g : Equiv.Perm Site) : Tendsto (fun i => (i.1.move g, i.2)) (cells v) (cells v) := fun _ ⟨w, R, c, h⟩ =>
  ⟨w, g ⁻¹' R, c.preimage g.injective, fun _ m l d => h _ (Ground.move_mem m g) l (Set.disjoint_image_left.2 d)⟩

theorem cells_jets (r : v.Rational y) (a : v.Subbundle₃ A) (p : 0 < ε) : ∀ᶠ i in cells v, exc (v.Γ i.1 A) ((i.1.K (i.2.about y)).pow ι) ∈
    Set.Icc (i.1.unit * i.2.mass * (rk A - ε)) (i.1.unit * i.2.mass * rk A) := by
  filter_upwards [cells_mem v, cells_off v A, (cells_width v).eventually (eventually_slope v a p)] with (T, α) ⟨m, q, l⟩ o s
  simp only [excess_sections_kernel_pow_of_div v m ⟨a.1, o⟩ (r.div α), Set.mem_Icc, mul_assoc, mul_le_mul_iff_right₀ T.unit_pos, Divisor.mass_about] at *
  exact ⟨s _ ⟨q.le, l.le⟩, by linarith [v.h0_le_add a.1 (sub_le_self T.width q.le)]⟩

structure Up (y : P) (A X : Ω.Sub ι) : Prop where
  bdl : v.Subbundle₃ A
  small : ∀ ε > 0, ∀ᶠ i in cells v, exc (v.Γ i.1 A) (i.1.mark (i.2.about y) X) ≤ i.1.unit * i.2.mass * ε

namespace Up

variable {v}

theorem const (c : v.const X) : Up v y X X := ⟨bundle_const₂ v c, fun ε p => by
  filter_upwards [cells_mem v, cells_off v X] with (T, α) ⟨m, q, _⟩ o
  rw [v.Γ_const m c o, Frame.mark, excess_eq_zero₂.2 le_sup_right]; positivity [T.unit_pos]⟩

theorem kernel (r : v.Rational y) (m : T ∈ v.frames) (ψ : Profile G) : Up v y (T.K (ψ.about v.pt)) (T.K (ψ.about y)) :=
  ⟨v.subbundle_kernel m ψ, fun _ p => ⟨0, _, T.countable, fun U u _ d => (thin_follows T ψ p).mono fun _ h =>
    h U d.symm y _ fun _ b => Γ_le_box v m u d.symm b (r.div _) (r.div _)⟩⟩

theorem inf (h : Up v y A X) (k : Up v y B Y) : Up v y (A ⊓ B) (X ⊓ Y) := ⟨v.Subbundle₃.inf h.1 k.1, fun ε p => by
  filter_upwards [h.2 _ (half_pos p), k.2 _ (half_pos p), cells_off v X, cells_off v Y] with (T, α) a b o o'
  grw [T.mark_inf o o', le_inf (v.Γ_mono T (inf_le_left (a := A) (b := B))) (v.Γ_mono T inf_le_right), excess_inf_inf]; linarith⟩

theorem comap (h : Up v y A X) (f : Mat κ ι) : Up v y (A.comap f) (X.comap f) := ⟨v.Subbundle₃.comap h.1, fun ε p => by
  filter_upwards [h.2 _ p, cells_mem v, cells_off v A, cells_off v X] with (T, α) a m o o'
  grw [T.mark_comap o', v.Γ_comap m.1 ⟨h.1.1, o⟩, excess_inf_right_le, excess_comap_le₄, a]⟩

theorem inter {A X : κ → Ω.Sub ι} (h : ∀ k, Up v y (A k) (X k)) : Up v y (inter A) (inter X) := by
  unfold Lin.Sub.inter
  induction (@Finset.univ κ (.ofFinite κ)) using Finset.cons_induction with
  | empty => exact const v.const.top
  | cons k s _ ih => simpa using (h k).inf ih

theorem copy (h : Up v y A X) (g) : Up v y (perm g A) (perm g X) := ⟨(v.subbundle_perm g).2 h.1, fun ε p => by
  filter_upwards [(cells_move v g⁻¹).eventually (h.2 ε p)] with (T, α) a
  rw [← (perm g⁻¹).excess_hom_eq, ← v.Γ_move]; simpa [Frame.mark] using a⟩

variable (r : v.Rational y)
include r

theorem rk_le (h : Up v y A X) : rk A ≤ rk X := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨⟨T, α⟩, a, b, m, o⟩ := ((h.2 _ (half_pos p)).and ((cells_jets v r h.1 (half_pos p)).and ((cells_mem v).and (cells_off v X)))).exists
  have := excess_pow_le₂ o (α.about y) (v.Γ T A)
  rw [Divisor.mass_about] at this
  exact le_of_mul_le_mul_left (by linarith [b.1]) (mul_pos T.unit_pos m.2.1)

theorem map (h : Up v y A X) (f : Mat ι κ) (e : rk (A.map f) + rk X ≤ rk (X.map f) + rk A) : Up v y (A.map f) (X.map f) := ⟨v.Subbundle₃.map h.1, fun ε p => by
  have q : 0 < ε / 3 := by positivity
  filter_upwards [h.2 _ q, cells_jets v r h.1 q, cells_jets v r (v.Subbundle₃.map (f := f) h.1) q, cells_mem v, cells_off v X]
    with (T, α) a ⟨b, _⟩ ⟨_, c⟩ ⟨_, n, l⟩ o
  dsimp only at *
  replace l := (α.mass_about y).trans_le l.le
  have k (S : Ω.Sub ι) : (S ⊔ (T.K (α.about y)).pow ι).map f ⊔ (T.K (α.about y)).pow κ = S.map f ⊔ (T.K (α.about y)).pow κ := by
    rw [Lin.Sub.map_sup, sup_assoc, sup_of_le_right (a := Lin.Sub.map f (pow ι _))]
    simpa [mark_bot] using T.map_mark_le (X := ⊥) f (α.about y)
  have d := (excess_sup_right_le _ _ ((T.K (α.about y)).pow κ)).trans (excess_map_le₃ f (T.mark (α.about y) X) (v.Γ T A ⊔ (T.K (α.about y)).pow ι))
  rw [k, show (T.mark (α.about y) X).map f ⊔ _ = T.mark (α.about y) (X.map f) from (sup_comm ..).trans (layer_pow_map (indep_K o 0) f)] at d
  have t := excess_triangle₄ (v.Γ T (A.map f)) ((v.Γ T A).map f ⊔ (T.K (α.about y)).pow κ) (T.mark (α.about y) (X.map f))
  rw [excess_sup_eq_sub (v.map_Γ_le ..), exc.eq_1 (Lin.Sub.map f _)] at t
  rw [excess_swap₂ _ (T.mark _ X), excess_swap₂ _ (T.mark _ (X.map f)), excess_sup_eq_of_le (le_mark T _ X), T.rk_mark o l, T.rk_mark ((On _).map o) l] at d
  rw [exc] at b
  simp only [rk_pow, T.rk_K_of_le l, Divisor.mass_about] at b t d
  linarith [mul_le_mul_of_nonneg_left e (mul_pos T.unit_pos n).le]⟩

theorem sup (h : Up v y A X) (k : Up v y B Y) (e : rk (A ⊔ B) + (rk X + rk Y) ≤ rk (X ⊔ Y) + (rk A + rk B)) : Up v y (A ⊔ B) (X ⊔ Y) := by
  rw [Lin.Sub.sup_eq_map A, Lin.Sub.sup_eq_map X] at e ⊢
  exact .map r (A := A.prod B) (X := X.prod Y) ((h.comap _).inf (k.comap _)) _ (by simpa only [rk_prod])

theorem preimage (h : Up v y A X) {f : Ω.Map κ ι} (c : v.const f.graph) : Up v y (f.preimage A) (f.preimage X) := by
  have e (X : Ω.Sub ι) : rk ((X.comap .snd ⊓ f.graph).map .fst) = rk (X.comap .snd ⊓ f.graph) := by
    rw [← rk_map_fst_add (X.comap .snd ⊓ f.graph), Lin.Sub.comap_inf]; simp
  exact ((h.comap .snd).inf (const c)).map r .fst (by rw [e, e, add_comm])

end Up

theorem exists_pPoint {F : SubField Ω} (R : ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω.Sub ι → Prop)
    (dense : ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, F A → ∀ ε > 0, ∃ A' X, R A' X ∧ dist A' A < ε)
    (rank : ∀ {ι : Type} [Finite ι] {A X : Ω.Sub ι}, R A X → rk X = rk A)
    (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A X B Y}, R A X → R B Y → exc X (Y.comap f) ≤ exc A (B.comap f))
    (copy : ∀ {ι : Type} [Finite ι] (g) {A X : Ω.Sub ι}, R A X → R (perm g A) (perm g X)) :
    ∃ p : PPoint F Ω, ∀ {ι : Type} [Finite ι] {A X : Ω.Sub ι}, F A → R A X → p A = X := by
  have lip {ι : Type} [Finite ι] {A X B Y : Ω.Sub ι} (a : R A X) (b : R B Y) : dist X Y ≤ dist A B := by
    simpa [dist_eq_excess_add_excess] using add_le_add (le 1 a b) (le 1 b a)
  have ex (ι : Type) [Finite ι] (A : Ω.Sub ι) (a : F A) : ∃ X, ∀ B Y, R B Y → dist Y X ≤ dist B A := by
    choose A' X' r d using fun n : ℕ => dense a (1 / (n + 1)) (by positivity)
    have t := squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨X, s, -⟩ := exists_tendsto_of_dist_le_add t fun m n => (lip (r m) (r n)).trans (dist_triangle_right ..)
    exact ⟨X, fun B Y b => le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist s) (tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 t))
      fun n => lip b (r n)⟩
  have (ι : Type) [Finite ι] (A : Ω.Sub ι) : ∃ X, F A → ∀ B Y, R B Y → dist Y X ≤ dist B A :=
    (em (F A)).elim (fun a => (ex ι A a).imp fun _ h _ => h) fun n => ⟨A, (absurd · n)⟩
  choose p h using this
  refine ⟨⟨⟨p _, fun {ι} _ A a => ?_, fun {ι κ} _ _ f A B a b l => ?_⟩, fun {ι} _ g A a => ?_⟩, fun a r => ?_⟩
  · refine eq_of_forall_dist_le fun ε e => ?_
    obtain ⟨A', X, r, d⟩ := dense a _ (half_pos e)
    have := abs_rk_sub_le X (p ι A); have := abs_rk_sub_le A' A; have := h ι A a _ _ r; have := rank r
    rw [Real.dist_eq]; simp only [abs_le] at *; constructor <;> linarith
  · refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_pos_le_add fun ε e => ?_))
    obtain ⟨A', X, r, d⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨B', Y, s, d'⟩ := dense b (ε / 4) (by positivity)
    have k (A A' : Ω.Sub ι) (B B' : Ω.Sub κ) : exc A (B.comap f) ≤ dist A A' + exc A' (B'.comap f) + dist B B' := by
      grw [excess_triangle₄ A (B'.comap f), excess_triangle₄ A A', excess_comap_le₄, excess_le_dist₂ A, excess_le_dist₂ B', dist_comm B]
    linarith [k (p ι A) X (p κ B) Y, k A' A B' B, le f r s, excess_eq_zero₂.2 l, h ι A a _ _ r, h κ B b _ _ s, dist_comm X (p ι A), dist_comm Y (p κ B)]
  · refine eq_of_forall_dist_le fun ε e => ?_
    obtain ⟨A', X, r, d⟩ := dense a _ (half_pos e)
    dsimp only
    grw [dist_triangle_left _ _ (perm g X), h ι _ (F.perm_mem g a) _ _ (copy g r), Emb.dist_eq, Emb.dist_eq, h ι A a _ _ r]; linarith
  · simpa [eq_comm] using h _ _ a _ _ r

def IsVal (y : P) (p : PPoint v.field Ω) : Prop := p.Fixes v.const ∧ ∀ T ∈ v.frames, ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = T.K (ψ.about y)

@[irreducible] def val (y : P) : PPoint v.field Ω := @Classical.epsilon _ ⟨(SitedFieldEmbedding.id Ω).toPoint.toPPoint _⟩ (IsVal v y)

def Counts (y : P) : Prop := ∀ {ι : Type} [Finite ι] {T} {A : Ω.Sub ι}, T ∈ v.frames → v.dom T A → ∀ α : Profile G,
  exc (v.Γ T A) ((T.K (α.about y)).pow ι) = T.unit * (v.h0 A T.width - v.h0 A (T.width - α.mass))

theorem counts_rational (r : v.Rational y) : Counts v y := fun m a α => by rw [excess_sections_kernel_pow_of_div v m a (r.div α), Divisor.mass_about]

theorem counts_pt : Counts v v.pt := fun {ι} _ T A m a α => by
  have := v.rk_Γ_marks_inf_pt (M := ∅) ⟨by simp, by simp, by simp⟩ m (by simp) a α
  rw [show T.marks ∅ = (T.K 0).pow ι by simp [Frame.marks], inf_of_le_left (v.Γ_le T A), v.h0m_empty] at this
  rw [excess_eq_rank_sub_rank_inf₂, this, v.rk_Γ m a, mul_sub]

theorem down_le {k F : SubField Ω} {p : PPoint F Ω} (f : p.Fixes k) {R U} {c : Cancel R ⊥ U} (i : c.In k.toClass) (a : F A) :
    p (c.down A) ≤ c.down (p A) := by
  simpa [Cancel.down, a] using f.preimage_le i.along (F.left a)

variable {v}

theorem Counts.exists_near (h : Counts v y) (a : v.field A) (p : 0 < ε) : ∃ A' X, v.field A' ∧ dist A' A < ε ∧ v.adjoin y X ∧ rk X = rk A' ∧
    (∀ p, IsVal v y p → p A' = X) ∧ (v.Rational y → Up v y A' X) := by
  obtain ⟨B, b, d⟩ := v.exists_subbundle_dist_lt₃ a p
  obtain ⟨w, d, q⟩ := (((tendsto_const_nhds.dist (v.tendsto_step b)).eventually_lt_const d).and (eventually_gt_atTop 0)).exists
  obtain ⟨R, n, o⟩ := exists_on B
  obtain ⟨T, m, rfl, s⟩ := v.exists_frame w n
  have b : v.dom T B := ⟨b.1, On.compl o s⟩
  obtain ⟨α, ⟨q, l⟩, near⟩ := ((thin_Ioo q).and (((v.tendsto_dist_step m b).div_const T.unit).eventually_lt_const
    ((zero_div _).trans_lt (sub_pos.2 d)))).exists
  obtain ⟨E, c, r, e, dy, i, n⟩ := exists_cancel_K m q l.le (α.about y) n
  have dx := (v.disjoint_about r α).symm
  have off : On c.newᶜ (v.Γ T B) := by sites [v.on_Γ T o]
  have k := v.const_Γ T B
  have same := (h m b α).trans (counts_pt v m b α).symm
  have mem (y) : v.adjoin y (v.Γ T B ⊔ (T.K (α.about y)).pow ι) := Class.sup _ (v.const_le_adjoin y k) (Class.pow _ ((v.adjoin_le.1 le_rfl).2 T m α))
  have mem' (y) := Cancel.In.down (i.mono (v.const_le_adjoin y)) (Class.bot _) (mem y)
  have rank : rk (c.down (v.Γ T B ⊔ (T.K (α.about y)).pow ι)) = rk (c.down (v.Γ T B ⊔ (T.K (α.about v.pt)).pow ι)) := by
    rw [rk_value c dy (by simpa) (v.Γ_le ..) off, rk_value c dx (by simpa) (v.Γ_le ..) off, same, α.mass_about, α.mass_about]
  simp only [exc, rk_pow, T.rk_K, Divisor.mass_about, sub_left_inj] at same
  refine ⟨_, _, mem' v.pt, ?_, mem' y, rank, fun p ⟨f, g⟩ => p.eq_of_le (mem' _) ((down_le f i (mem _)).trans_eq (congrArg _ ?_)) rank.le, fun r => ?_⟩
  · grw [dist_triangle_right _ _ (v.step B T.width), dist_value c dx (by simpa) (v.Γ_le ..) off (by sites [v.on_step b.1 o T.width]) (by simpa),
      Divisor.mass_about, div_mul_eq_div_div_swap]
    linarith
  · refine p.eq_of_ge (mem _) ?_ same.ge
    simpa only [f.eq k, p.map_pow (v.field_K m α), g T m] using p.sup_le (v.const_le k) (v.field.pow (v.field_K m α))
  · have u : Up v y (v.Γ T B ⊔ (T.K (α.about v.pt)).pow ι) (v.Γ T B ⊔ (T.K (α.about y)).pow ι) :=
      .sup r (.const k) (.inter fun _ => (Up.kernel r m α).comap _) (by simp [same, T.rk_K])
    exact .preimage r (.inter fun _ => .comap (by simpa using u) _) i.along

theorem Counts.unique (h : Counts v y) {p q} (s : IsVal v y p) (t : IsVal v y q) (a : v.field A) : p A = q A := eq_of_forall_dist_le fun ε e => by
  obtain ⟨B, X, b, d, -, -, k, -⟩ := h.exists_near a (half_pos e)
  linarith [dist_triangle_left (p A) (q A) X, k p s ▸ p.dist_le b a, k q t ▸ q.dist_le b a]

theorem Counts.mem (h : Counts v y) {p} (s : IsVal v y p) (a : v.field A) : v.adjoin y (p A) := (v.adjoin y).closed.of_dist fun ε e => by
  obtain ⟨B, X, b, d, m, -, k, -⟩ := h.exists_near a e
  exact ⟨X, m, by grw [← k p s, dist_comm, p.dist_le b a]; exact d⟩

theorem IsVal.spec {p} (h : IsVal v y p) : IsVal v y (val v y) := by
  unfold Values.val; exact Classical.epsilon_spec_aux _ (IsVal v y) ⟨p, h⟩

theorem isVal_rational (r : v.Rational y) : IsVal v y (val v y) := by
  obtain ⟨p, h⟩ := exists_pPoint (F := v.field) (fun A X => Up v y A X ∧ rk X = rk A)
    (fun a _ p => let ⟨B, X, _, d, _, e, _, u⟩ := Counts.exists_near (counts_rational v r) a p; ⟨B, X, ⟨u r, e⟩, d⟩) And.right
    (fun f _ _ _ _ a b => by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [(a.1.inf (b.1.comap f)).rk_le r, a.2]) fun g _ _ a => ⟨a.1.copy g, by simpa using a.2⟩
  exact IsVal.spec (p := p) ⟨⟨v.const_le, fun c => h (v.const_le c) ⟨.const c, rfl⟩⟩, fun T m ψ => h (v.field_K m ψ) ⟨.kernel r m ψ, by simp [T.rk_K]⟩⟩

theorem const_val (r : v.Rational y) (a : v.field A) : v.const (val v y A) := r.adjoin_eq ▸ Counts.mem (counts_rational v r) (isVal_rational r) a

end Maass.Values
