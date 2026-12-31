import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.TiltedHeights
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Real

variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] {P P' : SubField L} {X X' : L.Sub ι} {Y : L.Sub κ} {b c h h' η η' H H' H₁ H₂ H₁' H₂' : ℝ}
  {Θ : Integers.Theta L}

theorem low_self (p : P X) (x : Bdl X) : Low P 0 (ht X) X := ⟨X, p, x, by simp, le_rfl⟩

theorem low_of_tilt (p : 0 < b) (l : tilt P b b X < h) (k : h ≤ b * η) : Low P η h X := by
  obtain ⟨⟨Z, q, z⟩, e⟩ := exists_lt_of_ciInf_lt l
  rw [perturbedHeight_same, abs_of_pos p] at e
  exact ⟨Z, q, z, le_of_mul_le_mul_left (by linarith [ht_nonneg z]) p, by linarith [mul_nonneg p.le (dist_nonneg (x := Z) (y := X))]⟩

namespace Low

theorem mono (l : Low P η h X) (a : η ≤ η') (b : h ≤ h') : Low P η' h' X := let ⟨Z, p, z, d, e⟩ := l; ⟨Z, p, z, d.trans a, e.trans b⟩
theorem field (l : Low P η h X) (k : P ≤ P') : Low P' η h X := let ⟨Z, p, z⟩ := l; ⟨Z, k p, z⟩
theorem nonneg (l : Low P η h X) : 0 ≤ h := let ⟨_, _, z, _, e⟩ := l; (ht_nonneg z).trans e
theorem tilt_le (l : Low P η h X) (b) : tilt P b b X ≤ h + |b| * η := by obtain ⟨Z, p, z, d, e⟩ := l; grw [Square.tilt_le p z, perturbedHeight_same, d, e]

theorem near (l : Low P η h X) (k : dist X X' ≤ η') : Low P (η + η') h X' :=
  let ⟨Z, p, z, d, e⟩ := l; ⟨Z, p, z, by linarith [dist_triangle Z X X'], e⟩

theorem inf (l : Low P η h X) (k : Low P η' h' X') : Low P (η + η') (h + h') (X ⊓ X') :=
  let ⟨_, p, z, d, e⟩ := l; let ⟨_, p', z', d', e'⟩ := k
  ⟨_, P.inf p p', Bdl.inf z z', by grw [dist_inf_inf, d, d'], by grw [ht_inf_le z z', e, e']⟩

theorem map (l : Low P η h X) (f : Mat ι κ) : Low P η h (X.map f) :=
  let ⟨Z, p, z, d, e⟩ := l; ⟨Z.map f, P.map p, Bdl.map z, (dist_map_le ..).trans d, (ht_map_le f z).trans e⟩

theorem comap (l : Low P η h X) (f : Mat κ ι) : Low P η h (X.comap f) :=
  let ⟨Z, p, z, d, e⟩ := l; ⟨Z.comap f, P.comap p, Bdl.comap z, (dist_comap_le ..).trans d, (ht_comap_le f z).trans e⟩

protected theorem perm (l : Low P η h X) (g) : Low P η h (perm g X) :=
  let ⟨Z, p, z, d, e⟩ := l; ⟨_, P.perm_mem g p, (subbundle_perm_iff g).2 z, by rwa [(perm g).dist_eq], by rwa [ht_perm g z]⟩

theorem exists_off {S : Set Site} (l : Low P η h X) (c : S.Countable) (o : On Sᶜ X) : ∃ Z, P Z ∧ Bdl Z ∧ On Sᶜ Z ∧ dist Z X ≤ η ∧ ht Z ≤ h := by
  obtain ⟨Z, p, z, d, e⟩ := l
  obtain ⟨g, k, o⟩ := Maass.exists_perm_off c o Z
  exact ⟨_, P.perm_mem g p, (subbundle_perm_iff g).2 z, o, by rwa [← k, (perm g).dist_eq], by rwa [ht_perm g z]⟩

theorem tr [HasCopies L] (l : Low Θ.field η h X) (x : Θ.field X) (t : Posn) : Low Θ.field η (exp t.1 * h) (Θ.tr t X) :=
  let ⟨Z, p, z, d, e⟩ := l; ⟨_, Θ.tr_mem t p, Θ.bundle_transport t p z, by rwa [(Θ.tr t).dist_eq p x], by grw [Θ.ht_tr t p z, e]⟩

theorem mix [Fintype α] {R : Maass.Partition L α} {S : Set Site} {X : α → L.Sub ι} {h : α → ℝ} (l : ∀ a, Low P η (h a) (X a)) (k : constants L ≤ P) (n : R.In Neutral)
    (c : S.Countable) (r : R.In (On S)) (o : ∀ a, On Sᶜ (X a)) : Low P η (∑ a, rk (R a) * h a) (R.mix X) := by
  choose Z p z s d e using fun a => (l a).exists_off c (o a)
  exact ⟨R.mix Z, Maass.Partition.In.mix (fun a => k (n a)) p, n.bdl_mixture z, R.dist_mix_le (fun a => r.off (s a)) (fun a => r.off (o a)) d,
    (n.ht_mix z fun a => r.off (s a)).trans_le (R.mean_le_mean fun a _ => e a)⟩

theorem tens (l : Low P η h X) (k : Low P η' h' Y) (i : Indep X Y) :
    Low P (Nat.card κ * η + Nat.card ι * η') ((rk Y + η') * h + (rk X + η) * h') (X.tens Y) := by
  obtain ⟨S, T, s, t, j, x, y⟩ := i.exists_countable
  obtain ⟨Z, p, z, o, d, e⟩ := l.exists_off t (On.mono x j.subset_compl_right)
  obtain ⟨S, T, s, t, j, x, y⟩ := (On.indep_compl y o).exists_countable
  obtain ⟨Z', p', z', o', d', e'⟩ := k.exists_off t (On.mono x j.subset_compl_right)
  refine ⟨Z.tens Z', by in_class, by in_class, by grw [Lin.Sub.tens, Lin.Sub.tens, dist_inf_inf, dist_left, dist_right, d, d'], ?_⟩
  have a : rk Z ≤ rk X + η := by linarith [abs_le.1 (abs_rk_sub_le Z X)]
  have b : rk Z' ≤ rk Y + η' := by linarith [abs_le.1 (abs_rk_sub_le Z' Y)]
  have := l.nonneg; have := k.nonneg; have := rk_nonneg Z; have := rk_nonneg Z'
  grw [ht_tens z z' (On.indep_compl y o'), e, e', a, b]

end Low

variable {T : Type*} {l l' : Filter T} {w : T → ℝ}

def HeightApproxAlongCost (P : SubField L) (l : Filter T) (w : T → ℝ) (H : ℝ) (A : T → L.Sub ι) : Prop := ∀ η > 0, ∀ᶠ t in l, Low P η ((H + η) * exp (w t)) (A t)

abbrev HeightApproxAtBotCost (P : SubField L) (H : ℝ) (A : Posn → L.Sub ι) : Prop := HeightApproxAlongCost P Posn.atBot (fun _ => 0) H A
abbrev HeightApproxAtTopCost (P : SubField L) (H : ℝ) (A : Posn → L.Sub ι) : Prop := HeightApproxAlongCost P Posn.atTop (fun t => t.1) H A

namespace HeightApproxAlongCost
variable {A A' : T → L.Sub ι} {B : T → L.Sub κ}

theorem of_small (f g : ℝ → ℝ) (k : ∀ η > 0, ∀ᶠ t in l, Low P (f η) (g η * exp (w t)) (A t)) (cf : Continuous f := by fun_prop) (cg : Continuous g := by fun_prop)
    (f0 : f 0 ≤ 0 := by simp) (g0 : g 0 ≤ H := by simp) : HeightApproxAlongCost P l w H A := fun ε e => by
  obtain ⟨η, p, a, b⟩ := (((cf.tendsto 0).eventually_lt_const (f0.trans_lt e)).and ((cg.tendsto 0).eventually_lt_const (lt_add_of_le_of_pos g0 e))).exists_gt
  exact (k η p).mono fun t h => h.mono a.le (by grw [b])

theorem mono (a : HeightApproxAlongCost P l w H A) (k : H ≤ H') : HeightApproxAlongCost P l w H' A := fun η e => (a η e).mono fun _ h => h.mono le_rfl (by grw [k])
theorem field (a : HeightApproxAlongCost P l w H A) (k : P ≤ P') : HeightApproxAlongCost P' l w H A := fun η e => (a η e).mono fun _ h => h.field k
theorem map (a : HeightApproxAlongCost P l w H A) (f : Mat ι κ) : HeightApproxAlongCost P l w H fun t => (A t).map f := fun η e => (a η e).mono fun _ h => h.map f
theorem comap (a : HeightApproxAlongCost P l w H A) (f : Mat κ ι) : HeightApproxAlongCost P l w H fun t => (A t).comap f := fun η e => (a η e).mono fun _ h => h.comap f
protected theorem perm (a : HeightApproxAlongCost P l w H A) (g) : HeightApproxAlongCost P l w H fun t => perm g (A t) := fun η e => (a η e).mono fun _ h => h.perm g
theorem reindex (a : HeightApproxAlongCost P l w H A) (e : ι ≃ κ) : HeightApproxAlongCost P l w H fun t => (A t).reindex e := a.comap _

theorem nonneg [l.NeBot] (a : HeightApproxAlongCost P l w H A) : 0 ≤ H := le_of_forall_pos_le_add fun η e =>
  nonneg_of_mul_nonneg_left (a η e).exists.choose_spec.nonneg (exp_pos _)

theorem of_ht {f : T → ℝ} (t : Tendsto f l (𝓝 H)) (k : ∀ᶠ t in l, P (A t) ∧ Bdl (A t) ∧ ht (A t) ≤ f t * exp (w t)) : HeightApproxAlongCost P l w H A := fun η e => by
  filter_upwards [k, t.eventually_le_const (lt_add_of_pos_right H e)] with t ⟨p, a, h⟩ k using (low_self p a).mono e.le (by grw [h, k])

theorem neutral (p : P X) (n : Neutral X) : HeightApproxAlongCost P l w 0 fun _ => X := of_ht tendsto_const_nhds (.of_forall fun _ => ⟨p, n.1, by simp [n.2]⟩)

theorem inf (a : HeightApproxAlongCost P l w H A) (b : HeightApproxAlongCost P l w H' A') : HeightApproxAlongCost P l w (H + H') fun t => A t ⊓ A' t :=
  of_small (fun η => η + η) (fun η => H + η + (H' + η)) fun η e => by filter_upwards [a η e, b η e] with t h k using add_mul (H + η) .. ▸ h.inf k

theorem prod (a : HeightApproxAlongCost P l w H A) (b : HeightApproxAlongCost P l w H' B) : HeightApproxAlongCost P l w (H + H') fun t => (A t).prod (B t) := (a.comap _).inf (b.comap _)

theorem sup (a : HeightApproxAlongCost P l w H A) (b : HeightApproxAlongCost P l w H' A') : HeightApproxAlongCost P l w (H + H') fun t => A t ⊔ A' t := by
  simpa only [Lin.Sub.sup_eq_map] using (a.prod b).map (.fst + .snd)

theorem finsetInf {β : Type*} {s : Finset β} {A : β → T → L.Sub ι} {H : β → ℝ} (a : ∀ i ∈ s, HeightApproxAlongCost P l w (H i) (A i)) :
    HeightApproxAlongCost P l w (∑ i ∈ s, H i) fun t => s.inf (A · t) := by
  induction s using Finset.cons_induction with
  | empty => exact neutral P.top Neutral.top
  | cons i s _ k => rw [Finset.forall_mem_cons] at a; simpa only [Finset.sum_cons, Finset.inf_cons] using a.1.inf (k a.2)

theorem finsetSup {β : Type*} {s : Finset β} {A : β → T → L.Sub ι} {H : β → ℝ} (a : ∀ i ∈ s, HeightApproxAlongCost P l w (H i) (A i)) :
    HeightApproxAlongCost P l w (∑ i ∈ s, H i) fun t => s.sup (A · t) := by
  induction s using Finset.cons_induction with
  | empty => exact neutral P.toClass.bot Neutral.bot
  | cons i s _ k => rw [Finset.forall_mem_cons] at a; simpa only [Finset.sum_cons, Finset.sup_cons] using a.1.sup (k a.2)

theorem inter [Fintype α] {A : α → T → L.Sub ι} {H : α → ℝ} (a : ∀ i, HeightApproxAlongCost P l w (H i) (A i)) : HeightApproxAlongCost P l w (∑ i, H i) fun t => inter (A · t) := by
  unfold Lin.Sub.inter; convert finsetInf (s := .univ) fun i _ => a i

theorem pi [Fintype α] {A : α → T → L.Sub ι} {H : α → ℝ} (a : ∀ i, HeightApproxAlongCost P l w (H i) (A i)) : HeightApproxAlongCost P l w (∑ i, H i) fun t => .pi (A · t) :=
  inter fun i => (a i).comap _

theorem sigma [Fintype α] {ι : α → Type} [∀ i, Finite (ι i)] {A : ∀ i, T → L.Sub (ι i)} {H : α → ℝ} (a : ∀ i, HeightApproxAlongCost P l w (H i) (A i)) :
    HeightApproxAlongCost P l w (∑ i, H i) fun t => .sigma (A · t) := inter fun i => (a i).comap _

theorem inter_const {A : κ → T → L.Sub ι} (a : ∀ i, HeightApproxAlongCost P l w H (A i)) : HeightApproxAlongCost P l w (Nat.card κ * H) fun t => .inter (A · t) := by
  cases nonempty_fintype κ; simpa using inter a

theorem left (a : HeightApproxAlongCost P l w H A) (κ) [Finite κ] : HeightApproxAlongCost P l w (Nat.card κ * H) fun t => (A t).left κ := inter_const fun _ => a.comap _
theorem right (a : HeightApproxAlongCost P l w H A) (κ) [Finite κ] : HeightApproxAlongCost P l w (Nat.card κ * H) fun t => (A t).right κ := inter_const fun _ => a.comap _
theorem pow {A : T → L.Sub Unit} (a : HeightApproxAlongCost P l w H A) (κ) [Finite κ] : HeightApproxAlongCost P l w (Nat.card κ * H) fun t => (A t).pow κ := inter_const fun _ => a.comap _

theorem tens {r r'} (a : HeightApproxAlongCost P l w H A) (b : HeightApproxAlongCost P l w H' B) (i : ∀ t, Indep (A t) (B t)) (x : Tendsto (fun t => rk (A t)) l (𝓝 r))
    (y : Tendsto (fun t => rk (B t)) l (𝓝 r')) : HeightApproxAlongCost P l w (r' * H + r * H') fun t => (A t).tens (B t) :=
  of_small (fun η => Nat.card κ * η + Nat.card ι * η) (fun η => (r' + η + η) * (H + η) + (r + η + η) * (H' + η)) fun η e => by
    filter_upwards [a η e, b η e, x.eventually_le_const (lt_add_of_pos_right _ e), y.eventually_le_const (lt_add_of_pos_right _ e)] with t h k x y
    have := h.nonneg; have := k.nonneg
    exact (h.tens k (i t)).mono le_rfl (by grw [x, y]; linarith)

theorem mix [Fintype α] {R : Maass.Partition L α} {S : Set Site} {A : α → T → L.Sub ι} {H : α → ℝ} (a : ∀ i, HeightApproxAlongCost P l w (H i) (A i)) (k : constants L ≤ P)
    (n : R.In Neutral) (c : S.Countable) (r : R.In (On S)) (o : ∀ i t, On Sᶜ (A i t)) : HeightApproxAlongCost P l w (∑ i, rk (R i) * H i) fun t => R.mix (A · t) :=
  of_small (fun η => η) (fun η => ∑ i, rk (R i) * (H i + η)) fun η e => (eventually_all.2 fun i => a i η e).mono fun t h => by
    simpa only [Finset.sum_mul, mul_assoc] using Low.mix h k n c r (o · t)

theorem of_near (k : ∀ ε > 0, ∃ A', HeightApproxAlongCost P l w (H + ε) A' ∧ ∀ᶠ t in l, dist (A' t) (A t) ≤ ε) : HeightApproxAlongCost P l w H A :=
  of_small (fun η => η + η) (fun η => H + η + η) fun η e => by
    obtain ⟨A', a, d⟩ := k η e
    filter_upwards [a η e, d] with t h d using h.near d

theorem congr (a : HeightApproxAlongCost P l w H A) (d : Tendsto (fun t => dist (A t) (A' t)) l (𝓝 0)) : HeightApproxAlongCost P l w H A' :=
  of_near fun ε e => ⟨A, a.mono (by linarith), d.eventually_le_const e⟩

theorem tilt_le (a : HeightApproxAlongCost P l w H A) (b) (k : H < c) : ∀ᶠ t in l, tilt P (exp (w t) * b) (exp (w t) * b) (A t) ≤ exp (w t) * c := by
  obtain ⟨η, e, k⟩ := exists_pos_mul_lt (sub_pos.2 k) (1 + |b|)
  filter_upwards [a η e] with t h
  grw [h.tilt_le, abs_mul, abs_exp]
  linear_combination exp (w t) * k.le

theorem of_tilt (k : ∀ b > 0, ∀ c > H, ∀ᶠ t in l, tilt P (exp (w t) * b) (exp (w t) * b) (A t) ≤ exp (w t) * c) : HeightApproxAlongCost P l w H A := fun η e => by
  obtain ⟨b, p, h⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop ((H + η) / η))).exists
  filter_upwards [k b p (H + η / 2) (by linarith)] with t k
  exact low_of_tilt (b := exp (w t) * b) (by positivity) (by linarith [mul_pos (exp_pos (w t)) e]) (by linear_combination exp (w t) * (div_le_iff₀ e).1 h)

theorem exact [ExactField P'] (a : HeightApproxAlongCost P l w H A) (m : ∀ t, P' (A t)) : HeightApproxAlongCost P' l w H A :=
  of_tilt fun b _ c k => by simpa only [ExactField.tilt_eq (m _)] using (a.field le_top).tilt_le b k

theorem tr [HasCopies L] {T' : Type*} {l' : Filter T'} {w' : T' → ℝ} {u : T' → Posn} {f : T' → T} (a : HeightApproxAlongCost P l w H A) (m : ∀ t, Θ.field (A t)) (k : Tendsto f l' l)
    (e : ∀ t, (u t).1 + w (f t) = c + w' t) : HeightApproxAlongCost Θ.field l' w' (exp c * H) fun t => Θ.tr (u t) (A (f t)) :=
  of_small (fun η => η) (fun η => exp c * (H + η)) fun η p => (k.eventually (a.exact m η p)).mono fun t h => (h.tr (m _) _).mono le_rfl (by
    have := congrArg exp (e t)
    simp only [exp_add] at this
    linear_combination (H + η) * this)

end HeightApproxAlongCost

variable {A A' : Posn → L.Sub ι} {B : Posn → L.Sub κ}

theorem cost_heightBounds_iff : BoundedAtBothEndsCost P H₁ H₂ A ↔ HeightApproxAtBotCost P H₁ A ∧ HeightApproxAtTopCost P H₂ A := by simp [BoundedAtBothEndsCost, HeightApproxAlongCost, forall_and]

namespace HeightApproxAlongCost
variable [HasCopies L]

theorem scale₁ (h : HeightApproxAtBotCost P H A) (m : ∀ t, Θ.field (A t)) (a b : Posn) : HeightApproxAtBotCost Θ.field (exp a.1 * H) (scale Θ a b A) :=
  h.tr m (by simpa only [add_sub_assoc] using Posn.tendsto_add_atBot (b - a)) fun _ => rfl

theorem scale₂ (h : HeightApproxAtTopCost P H A) (m : ∀ t, Θ.field (A t)) (a b : Posn) : HeightApproxAtTopCost Θ.field (exp b.1 * H) (scale Θ a b A) :=
  h.tr m (by simpa only [add_sub_assoc] using Posn.tendsto_add_atTop (b - a)) fun _ => by simp [add_comm]

theorem mirror₁ (h : HeightApproxAtBotCost P H A) (m : ∀ t, Θ.field (A t)) : HeightApproxAtTopCost Θ.field H (mirror Θ A) :=
  (h.tr (c := 0) (u := fun t => t) m Posn.tendsto_neg_atTop (by simp)).mono (by simp)

theorem mirror₂ (h : HeightApproxAtTopCost P H A) (m : ∀ t, Θ.field (A t)) : HeightApproxAtBotCost Θ.field H (mirror Θ A) :=
  (h.tr (c := 0) (u := fun t => t) m Posn.tendsto_neg_atBot (by simp)).mono (by simp)

end HeightApproxAlongCost

namespace BoundedAtBothEndsCost

theorem mk (a : HeightApproxAtBotCost P H₁ A) (b : HeightApproxAtTopCost P H₂ A) : BoundedAtBothEndsCost P H₁ H₂ A := cost_heightBounds_iff.2 ⟨a, b⟩
theorem fst (a : BoundedAtBothEndsCost P H₁ H₂ A) : HeightApproxAtBotCost P H₁ A := (cost_heightBounds_iff.1 a).1
theorem snd (a : BoundedAtBothEndsCost P H₁ H₂ A) : HeightApproxAtTopCost P H₂ A := (cost_heightBounds_iff.1 a).2
theorem neutral (p : P X) (n : Neutral X) : BoundedAtBothEndsCost P 0 0 fun _ => X := mk (.neutral p n) (.neutral p n)

theorem of_ht (k : ∀ t, P (A t) ∧ Bdl (A t) ∧ ht (A t) ≤ H₁ + H₂ * exp t.1) : BoundedAtBothEndsCost P H₁ H₂ A := by
  refine mk (.of_ht (f := fun t => H₁ + H₂ * exp t.1) ?_ (by simp [k])) (.of_ht (f := fun t => H₁ / exp t.1 + H₂) ?_ (by simp [add_mul, k]))
  · simpa using ((tendsto_exp_atBot.comp Posn.tendsto_fst_atBot).const_mul H₂).const_add H₁
  · simpa using ((tendsto_exp_atTop.comp Posn.tendsto_fst_atTop).const_div_atTop H₁).add_const H₂

theorem const (p : P X) (x : Bdl X) : BoundedAtBothEndsCost P (ht X) 0 fun _ => X := of_ht fun _ => ⟨p, x, by simp⟩

theorem tr [HasCopies L] (p : Θ.field X) (x : Bdl X) : BoundedAtBothEndsCost Θ.field 0 (ht X) fun t => Θ.tr t X :=
  of_ht fun t => ⟨Θ.tr_mem t p, Θ.bundle_transport t p x, by simp [Θ.ht_tr t p x, mul_comm]⟩

section
variable (a : BoundedAtBothEndsCost P H₁ H₂ A)
include a

theorem mono (k : H₁ ≤ H₁') (k' : H₂ ≤ H₂') : BoundedAtBothEndsCost P H₁' H₂' A := mk (a.fst.mono k) (a.snd.mono k')
theorem field (k : P ≤ P') : BoundedAtBothEndsCost P' H₁ H₂ A := mk (a.fst.field k) (a.snd.field k)
theorem exact [ExactField P'] (m : ∀ t, P' (A t)) : BoundedAtBothEndsCost P' H₁ H₂ A := mk (a.fst.exact m) (a.snd.exact m)
theorem map (f : Mat ι κ) : BoundedAtBothEndsCost P H₁ H₂ fun t => (A t).map f := mk (a.fst.map f) (a.snd.map f)
theorem comap (f : Mat κ ι) : BoundedAtBothEndsCost P H₁ H₂ fun t => (A t).comap f := mk (a.fst.comap f) (a.snd.comap f)
theorem reindex (e : ι ≃ κ) : BoundedAtBothEndsCost P H₁ H₂ fun t => (A t).reindex e := a.comap _
protected theorem perm (g) : BoundedAtBothEndsCost P H₁ H₂ fun t => perm g (A t) := mk (a.fst.perm g) (a.snd.perm g)
theorem inf (b : BoundedAtBothEndsCost P H₁' H₂' A') : BoundedAtBothEndsCost P (H₁ + H₁') (H₂ + H₂') fun t => A t ⊓ A' t := mk (a.fst.inf b.fst) (a.snd.inf b.snd)
theorem sup (b : BoundedAtBothEndsCost P H₁' H₂' A') : BoundedAtBothEndsCost P (H₁ + H₁') (H₂ + H₂') fun t => A t ⊔ A' t := mk (a.fst.sup b.fst) (a.snd.sup b.snd)
theorem prod (b : BoundedAtBothEndsCost P H₁' H₂' B) : BoundedAtBothEndsCost P (H₁ + H₁') (H₂ + H₂') fun t => (A t).prod (B t) := mk (a.fst.prod b.fst) (a.snd.prod b.snd)
theorem left (κ) [Finite κ] : BoundedAtBothEndsCost P (Nat.card κ * H₁) (Nat.card κ * H₂) fun t => (A t).left κ := mk (a.fst.left κ) (a.snd.left κ)
theorem right (κ) [Finite κ] : BoundedAtBothEndsCost P (Nat.card κ * H₁) (Nat.card κ * H₂) fun t => (A t).right κ := mk (a.fst.right κ) (a.snd.right κ)

theorem congr (d : Tendsto (fun t => dist (A t) (A' t)) (cocompact Posn) (𝓝 0)) : BoundedAtBothEndsCost P H₁ H₂ A' :=
  mk (a.fst.congr (d.mono_left Posn.atBot_le_cocompact)) (a.snd.congr (d.mono_left Posn.atTop_le_cocompact))

theorem tens {r r'} (b : BoundedAtBothEndsCost P H₁' H₂' B) (i : ∀ t, Indep (A t) (B t)) (x : Tendsto (fun t => rk (A t)) (cocompact Posn) (𝓝 r))
    (y : Tendsto (fun t => rk (B t)) (cocompact Posn) (𝓝 r')) : BoundedAtBothEndsCost P (r' * H₁ + r * H₁') (r' * H₂ + r * H₂') fun t => (A t).tens (B t) :=
  mk (a.fst.tens b.fst i (x.mono_left Posn.atBot_le_cocompact) (y.mono_left Posn.atBot_le_cocompact))
    (a.snd.tens b.snd i (x.mono_left Posn.atTop_le_cocompact) (y.mono_left Posn.atTop_le_cocompact))

protected theorem scale [HasCopies L] (m : ∀ t, Θ.field (A t)) (b c : Posn) : BoundedAtBothEndsCost Θ.field (exp b.1 * H₁) (exp c.1 * H₂) (scale Θ b c A) :=
  mk (a.fst.scale₁ m b c) (a.snd.scale₂ m b c)

protected theorem mirror [HasCopies L] (m : ∀ t, Θ.field (A t)) : BoundedAtBothEndsCost Θ.field H₂ H₁ (mirror Θ A) := mk (a.snd.mirror₂ m) (a.fst.mirror₁ m)

end

theorem pow {A : Posn → L.Sub Unit} (a : BoundedAtBothEndsCost P H₁ H₂ A) (κ) [Finite κ] : BoundedAtBothEndsCost P (Nat.card κ * H₁) (Nat.card κ * H₂) fun t => (A t).pow κ :=
  mk (a.fst.pow κ) (a.snd.pow κ)

theorem of_near (k : ∀ ε > 0, ∃ A', BoundedAtBothEndsCost P (H₁ + ε) (H₂ + ε) A' ∧ ∀ᶠ t in cocompact Posn, dist (A' t) (A t) ≤ ε) : BoundedAtBothEndsCost P H₁ H₂ A :=
  mk (.of_near fun ε e => (k ε e).imp fun _ h => ⟨h.1.fst, Posn.atBot_le_cocompact h.2⟩) (.of_near fun ε e => (k ε e).imp fun _ h => ⟨h.1.snd, Posn.atTop_le_cocompact h.2⟩)

variable {A : α → Posn → L.Sub ι} {H₁ H₂ : α → ℝ} {s : Finset α}

theorem finsetInf (a : ∀ i ∈ s, BoundedAtBothEndsCost P (H₁ i) (H₂ i) (A i)) : BoundedAtBothEndsCost P (∑ i ∈ s, H₁ i) (∑ i ∈ s, H₂ i) fun t => s.inf (A · t) :=
  mk (.finsetInf fun i m => (a i m).fst) (.finsetInf fun i m => (a i m).snd)

theorem finsetSup (a : ∀ i ∈ s, BoundedAtBothEndsCost P (H₁ i) (H₂ i) (A i)) : BoundedAtBothEndsCost P (∑ i ∈ s, H₁ i) (∑ i ∈ s, H₂ i) fun t => s.sup (A · t) :=
  mk (.finsetSup fun i m => (a i m).fst) (.finsetSup fun i m => (a i m).snd)

theorem pi [Fintype α] (a : ∀ i, BoundedAtBothEndsCost P (H₁ i) (H₂ i) (A i)) : BoundedAtBothEndsCost P (∑ i, H₁ i) (∑ i, H₂ i) fun t => .pi (A · t) :=
  mk (.pi fun i => (a i).fst) (.pi fun i => (a i).snd)

end BoundedAtBothEndsCost
end RankTwoForms.Square
