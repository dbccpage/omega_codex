import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.Defs

noncomputable section

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Fibres Filter Polynomial
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on Small)

variable {P : Type} {Ω : Set P} {Z z u W : P → ℝ} {d : ℕ} [NeZero d] {D : Ω → ℝ}

theorem zero_unique {T : Sheaves P} {A B : T.Ob} (a : T.mass A = 0) (b : T.mass B = 0) : A = B :=
  let ⟨_, e, m, _⟩ := T.rotate ((T.ext_zero (A := A) b).2 rfl); (T.ext_zero (m.trans a)).1 e

theorem todd_sub_mem {S : Sheaves P} {C : ℕ} (l : S.C ≤ C) (m : u ∈ S.Div) : S.todd u - aeval (1 - S.shift (-u)) (exists_logPoly (2 * C)).choose ∈ S.triv := by
  obtain ⟨q, e⟩ : X ^ (2 * S.C - 1) ∣ (exists_logPoly (2 * S.C)).choose - (exists_logPoly (2 * C)).choose := by
    have z : AdjoinRoot.root (X ^ (2 * S.C) : ℝ[X]) ^ (2 * S.C) = 0 := by rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
    have := ((exists_logPoly (2 * S.C)).choose_spec _ _ z).symm.trans ((exists_logPoly (2 * C)).choose_spec _ _ (pow_eq_zero_of_le (by omega) z))
    rw [← mul_dvd_mul_iff_left X_ne_zero, ← pow_succ', Nat.sub_add_cancel (by have := S.one_le; omega), ← AdjoinRoot.mk_eq_zero, mul_sub, map_sub, sub_eq_zero]
    simpa using this
  rw [todd, ← map_sub, e, map_mul, map_pow, aeval_X]
  exact Ideal.mul_mem_right _ _ (pow_pred_mem_triv (neg_mem m))

variable (Ω) in
def pad : (Ω → ℝ) →ₗ[ℝ] P → ℝ := Function.ExtendByZero.linearMap ℝ Subtype.val

@[simp] theorem pad_val (p : Ω) : pad Ω D p = D p := Subtype.val_injective.extend_apply ..

theorem pad_out {p} (n : p ∉ Ω) : pad Ω D p = 0 := Function.extend_apply' _ _ _ (by simpa)

theorem forall_pad {Q : P → ℝ → Prop} (a : ∀ p : Ω, Q p (D p)) (b : ∀ p ∉ Ω, Q p 0) (p) : Q p (pad Ω D p) :=
  (em (p ∈ Ω)).elim (fun m => pad_val ⟨p, m⟩ ▸ a ⟨p, m⟩) fun n => pad_out n ▸ b p n

theorem pad_on (h : ∀ p ∉ Ω, u p = 0) : pad Ω (on Ω u) = u := funext (forall_pad (Q := fun p x => x = u p) (fun _ => rfl) fun p n => (h p n).symm)

theorem below_pad (n : 0 ≤ z) : Below D (on Ω z) → Below (pad Ω D) z
  | ⟨c, p, l⟩ => ⟨c, p, forall_pad (Q := fun p x => |x| ≤ c * z p) l fun q _ => abs_zero.trans_le (mul_nonneg p (n q))⟩

variable [Divisors P]

variable (Ω z) in
structure IsInside : Prop where
  div : z ∈ (whole P).Div
  nonneg : 0 ≤ z
  zero : ∀ p ∉ Ω, z p = 0

theorem IsInside.pad_on (h : IsInside Ω z) : Below u z → pad Ω (on Ω u) = u
  | ⟨_, _, l⟩ => Near.pad_on fun p n => by simpa [h.zero p n] using l p

theorem IsInside.pad_div (h : IsInside Ω z) (m : u ∈ (whole P).Div) : Below (on Ω u) (on Ω z) → pad Ω (on Ω u) ∈ (whole P).Div
  | ⟨c, _, l⟩ => by
    rw [show pad Ω (on Ω u) = u ⊓ c • z ⊔ -(c • z) from funext <| forall_pad (Q := fun p x => x = max (min (u p) (c * z p)) (-(c * z p)))
      (fun p => by have : |u p| ≤ c * z p := l p; change u p = _; grind) fun p n => by simp [h.zero p n]]
    have := h.div; divisor

theorem exists_space (node : IsNode Ω Z) {p : Inner Ω Z d → Prop} (h : ∀ᶠ I in inner Ω Z d, p I) :
    ∃ W ⊆ ((whole P).Div : Set (P → ℝ)), W.Countable ∧ ∀ᶠ S in theories P d, ∃ I, I.S = S ∧ I.V = .span ℝ W ∧ p I := by
  obtain ⟨_, ⟨x, hx, lx⟩, _, k, l⟩ := mem_inf_iff_superset.1 h
  obtain ⟨_, ⟨y, hy, ly⟩, _, ⟨z, hz, lz⟩, l'⟩ := mem_inf_iff_superset.1 k
  obtain ⟨t, sub, few, hy⟩ := exists_countable_of_eventually_rich (Q := (· ∈ y)) hy
  obtain ⟨s, div, count, hz⟩ : ∃ s ⊆ ((whole P).Div : Set (P → ℝ)), s.Countable ∧ ∀ V : Submodule ℝ _, s ⊆ V → V ∈ z := by
    obtain ⟨S, a, b, c⟩ := mem_countableGenerate_iff.1 hz
    choose! f m e using a
    exact ⟨f '' S, Set.image_subset_iff.2 m, b.image f, fun V l => c fun A k => e k ▸ l ⟨A, k, rfl⟩⟩
  choose! f cf ef using fun v (m : v ∈ t) => sub m
  obtain ⟨G, cG, dom⟩ := FormsAsCovers.Tests.exists_dominates (few.image f) (Set.forall_mem_image.2 cf)
  choose! c pos dom using dom
  have cA := (few.image f).insert G
  have all : ∀ v ∈ insert G (f '' t), IsConvex v := Set.forall_mem_insert.2 ⟨cG, Set.forall_mem_image.2 cf⟩
  obtain ⟨W, dW, cW, le, tame⟩ := Infinity.True.Finite.exists_tame Ω ((count.insert Z).union cA)
    (Set.union_subset (Set.insert_subset node.div div) fun v m => Space.mem_div (all v m))
  replace le := le.trans (Submodule.subset_span (R := ℝ))
  refine ⟨W, dW, cW, ?_⟩
  filter_upwards [hx, node.isFinite, node.hasAngles, eventually_theories_of_rich ((eventually_countable_ball cW).2 fun _ m => eventually_div (dW m)),
    eventually_theories_of_rich ((eventually_countable_ball cA).2 fun v m => (whole P).eventually_nef (all v m)),
    eventually_theories_of_rich ((eventually_countable_ball (few.image f)).2 fun v m => (whole P).eventually_nef (dom v m)), eventually_theories_of_rich (eventually_absorbs (Y := whole P) cG)]
    with S hx fin angles inS nef dom ⟨R, one, big⟩
  let m : Small (whole P) S Ω (S.LiesOn Z) _ := ⟨_, _, fin, Submodule.span_le.2 dW, tame, Submodule.span_le.2 inS,
    Submodule.smul_mem _ R⁻¹ (le (.inr (.inl rfl))), S.Nef.smul_mem (by positivity) (nef G (.inl rfl)), by
      convert S.Nef.smul_mem (r := R⁻¹) (by positivity) big using 1
      match_scalars <;> field_simp⟩
  have mZ : Z ∈ m.V := le (.inl (.inl rfl))
  refine ⟨⟨S, _, m.sheaves, _, m.inside, rfl, mZ, node.nonneg, m.inside.hasAngles mZ node.nonneg (fun _ => id) angles⟩, rfl, rfl,
    l ⟨lx hx, l' ⟨ly (hy _ fun v k => ?_), lz (hz _ fun _ k => le (.inl (.inr k)))⟩⟩⟩
  have i := Set.mem_image_of_mem f k
  exact ⟨f v, ⟨le (.inr (.inr i)), nef _ (.inr i), c (f v) * R, by simpa only [m, mul_smul, smul_inv_smul₀ (one_pos.trans_le one).ne'] using dom _ i⟩, (ef v k).symm⟩

variable (z) in
structure Pads (I : Inner Ω Z d) : Prop where
  node : IsNode Ω Z
  inside : IsInside Ω z
  mem {u : P → ℝ} : u ∈ I.V → Below (on Ω u) (on Ω z) → pad Ω (on Ω u) ∈ I.S.Div

theorem of_pads (node : IsNode Ω Z) (ins : IsInside Ω z) {p : Sheaves P → Prop} (h : ∀ᶠ I in inner Ω Z d, Pads z I → p I.S) : ∀ᶠ S in theories P d, p S := by
  obtain ⟨W, div, few, h⟩ := exists_space node h
  let U := ((space Ω).small .univ (on Ω z)).comap (on Ω)
  have (s) (m : s ∈ {s : Set _ | s.Finite ∧ s ⊆ W}) : ∀ᶠ S : Sheaves P in (whole P).rich, .span ℝ s ⊓ U ≤ S.Div.comap (pad Ω ∘ₗ on Ω) := by
    obtain ⟨t, e⟩ := (Submodule.fg_span (R := ℝ) m.1).of_le (inf_le_left (b := U))
    rw [← e]
    refine (t.eventually_all.2 fun u k => eventually_div (u := pad Ω (on Ω u)) ?_).mono fun _ h => Submodule.span_le.2 h
    obtain ⟨a, b⟩ := e.le (Submodule.subset_span k)
    exact ins.pad_div (Submodule.span_le.2 (m.2.trans div) a) (mem_small.1 b).2
  filter_upwards [h, eventually_theories_of_rich ((eventually_countable_ball (Set.countable_ofPred_finite_subset few)).2 this)] with _ ⟨I, e, V, k⟩ l
  subst e
  refine k ⟨node, ins, fun m b => ?_⟩
  obtain ⟨s, sub, i⟩ := Submodule.mem_span_finite_of_mem_span (V ▸ m)
  exact l s ⟨s.finite_toSet, sub⟩ ⟨i, mem_small.2 ⟨on_div (Submodule.span_le.2 div (V ▸ m)), b⟩⟩

variable (z) in
def Completes (I : Inner Ω Z d) (F : I.T.Formal (on Ω z)) (M : I.S.Ob) : Prop := ∀ ⦃D⦄, I.T.Eff D → Below D (on Ω z) → I.ι (F.cone D) = I.S.cone (pad Ω D) M

namespace Pads

variable {I : Inner Ω Z d} (h : Pads z I) {M : I.S.Ob} {F : I.T.Formal (on Ω z)} {t : I.S.Ob → ℝ}
include h

section

variable (e : I.T.Eff D) (b : Below D (on Ω z))
include e b

theorem eff : I.S.Eff (pad Ω D) := by
  obtain ⟨u, m, p, rfl⟩ := I.inside.eff e
  exact ⟨h.mem m b, forall_pad (Q := fun _ x => 0 ≤ x) e.2 fun _ _ => le_rfl⟩

theorem acts (N) : I.ι (I.T.twist (-D) N) = I.S.twist (-pad Ω D) (I.ι N) ∧ I.ι (I.T.cone D N) = I.S.cone (pad Ω D) (I.ι N) ∧
    (I.S.LiesOn (pad Ω D) (I.ι N) → I.T.LiesOn D N) := by
  have a := h.eff e b
  obtain ⟨u, m, p, rfl⟩ := I.inside.eff e
  have le : pad Ω (on Ω u) ≤ u := forall_pad (Q := fun p x => x ≤ u p) (fun _ => le_rfl) fun q _ => p q
  have E : I.S.Eff (u - pad Ω (on Ω u)) := ⟨sub_mem (I.inside.div m) a.1, sub_nonneg.2 le⟩
  have off : (u - pad Ω (on Ω u)) ⊓ Z = 0 := le_antisymm (fun q => (le_or_gt (Z q) 0).elim inf_le_of_right_le fun l =>
    inf_le_of_left_le (sub_nonpos.2 (pad_val (D := on Ω u) ⟨q, h.node.mem q l⟩).ge)) (le_inf E.2 I.nonneg)
  have zero {M} (k : I.S.LiesOn Z M) := ((liesOn_cone E M).inf (I.inside.thick.cone E k) E ⟨I.inside.div I.mem, I.nonneg⟩ (off ▸ zero_mem _)).mass_eq off.le
  have idle {M} (k : I.S.LiesOn Z M) := (I.S.ext_zero (zero k)).1 (I.S.ext_cone E M)
  have k := I.inside.mem N
  refine ⟨?_, ?_, fun l => (I.inside.liesOn m p).2 (l.mono fun q _ => le q)⟩
  · rw [← map_neg, I.inside.twist (neg_mem m)]
    conv_rhs => rw [← idle k, ← I.S.twist_add (neg_mem a.1) (neg_mem E.1), ← neg_add, add_sub_cancel]
  · rw [I.inside.cone m p, ← idle (I.inside.thick.cone a k), (I.S.ext_zero (zero k)).1 (I.S.cone_add a E _), add_sub_cancel]

theorem res_eq (c : Completes z I F M) (add : I.S.Additive (I.S.LiesOn Z) t) : F.res D (t ∘ I.ι) = I.S.res (pad Ω D) t M := by
  have a := h.eff e b
  have := I.inside.thick.act_triv (todd_sub_mem I.inside.le a.1) add (I.inside.mem (F.cone D))
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero] at this
  rw [res_apply, ← c e b, this, Formal.res_apply, todd]
  generalize F.cone D = N, (exists_logPoly (2 * I.T.C)).choose = L
  induction L using Polynomial.induction_on generalizing N with
  | C => simp [twist_zero]
  | add _ _ x y => simp [x, y]
  | monomial n r ih =>
    rw [pow_succ', mul_left_comm]
    generalize C r * X ^ n = L at ih
    simp [act_shift (neg_mem e.1), act_shift (neg_mem a.1), ih, (h.acts e b N).1]

end

theorem exists_formal (k : ∀ ⦃D⦄, I.S.Eff D → Below D z → I.S.LiesOn Z (I.S.cone D M)) : ∃ F, Completes z I F M := by
  have x (D) (e : I.T.Eff D) b := I.inside.range.1 (k (h.eff e b) (below_pad h.inside.nonneg b))
  have : Nonempty I.T.Ob := (x 0 ⟨zero_mem _, le_rfl⟩ .zero).nonempty
  choose! N x using x
  refine ⟨⟨N, fun e b => (h.acts e b _).2.2 (x _ e b ▸ liesOn_cone (h.eff e b) M), fun e e' b b' => ?_, fun e e' b b' => I.inside.injective ?_⟩, x⟩
  · rw [← I.inside.ext, (h.acts e' b' _).1, x _ e b, x _ e' b', x _ (eff_below_add ⟨e, b⟩ ⟨e', b'⟩).1 (b.add b'), map_add]
    exact I.S.cone_add (h.eff e b) (h.eff e' b') M
  · rw [(h.acts e b _).2.1, (h.acts e' b' _).2.1, x _ e b, x _ e' b', I.S.cone_comm (h.eff e b) (h.eff e' b')]

end Pads

theorem eventually_cones (w : W ∈ (whole P).Div) (m : z ∈ (whole P).Div) (l : Below (W ⊓ z) Z) :
    ∀ᶠ S : Sheaves P in (whole P).rich, ∀ ⦃M⦄, S.LiesOn W M → ∀ ⦃D⦄, S.Eff D → Below D z → S.LiesOn Z (S.cone D M) :=
  (eventually_inf w m).mono fun _ h M k _ e b => (h _ ((thick_liesOn W).cone e k) ((liesOn_cone e M).of_isBelow b)).of_isBelow l

theorem of_formally (ins : IsInside Ω z) (w : W ∈ (whole P).Div) (pos : 0 ≤ W) (ne : on Ω W ≠ 0) (l : Below (W ⊓ z) Z) {Q}
    (h : (space Ω).Formally (on Ω z) (on Ω z) (on Ω W) Q) :
    ∀ᶠ I in inner Ω Z d, Pads z I → ∀ ⦃M⦄, I.S.LiesOn W M → ∃ F, Completes z I F M ∧ Q I.T F := by
  obtain ⟨s, few, each, h⟩ := h
  have cones := inner_whole (Ω := Ω) (Z := Z) (eventually_theories_of_rich (d := d) (eventually_cones w ins.div l))
  suffices ∀ G ∈ s, ∀ᶠ I in inner Ω Z d, Pads z I → ∀ M F, I.S.LiesOn W M → Completes z I F M → F.Splits (on Ω z) G.2.2 by
    filter_upwards [(eventually_countable_ball few).2 this, eventually_inner_of_rich h, cones] with I k h c p M m
    exact (p.exists_formal (c m)).imp fun F f => ⟨f, h F fun G g => k G g p M F m f⟩
  rintro ⟨ι, _, G⟩ m
  obtain ⟨g, (sum : ∑ i, G i = _)⟩ := each _ m
  obtain ⟨i₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne ne)
  have (i : ι) : ∃ U ∈ (whole P).Div, 0 ≤ U ∧ on Ω U = G i ∧ (Below (G i) (on Ω z) → Below U z) := by
    by_cases b : Below (G i) (on Ω z)
    · have e := on_up (g i).1
      exact ⟨pad Ω (G i), by simpa only [e] using ins.pad_div (up_div (G i)) (by rwa [e]), forall_pad (Q := fun _ x => 0 ≤ x) (g i).2 fun _ _ => le_rfl,
        funext pad_val, below_pad ins.nonneg⟩
    · exact ⟨_, up_div _, up_nonneg (g i).2, on_up (g i).1, (absurd · b)⟩
  choose U div nn eq small using this
  let E := (W - ∑ i, U i) ⊔ 0
  have dE : E ∈ (whole P).Div := by unfold E; divisor
  have total (p : Ω) : (∑ i, U i) p = W p := congrFun (show on Ω (∑ i, U i) = on Ω W by simpa only [map_sum, eq] using sum) p
  have off : E ⊓ z ≤ 0 := fun p => (em (p ∈ Ω)).elim (fun m => inf_le_of_left_le (sup_le (sub_nonpos.2 (total ⟨p, m⟩).ge) le_rfl)) fun n => inf_le_of_right_le (ins.zero p n).le
  have dA : E + ∑ i, U i ∈ (whole P).Div := by divisor
  have le : W ≤ E + ∑ i, U i := sub_le_iff_le_add.1 le_sup_left
  replace l : Below ((E + ∑ i, U i) ⊓ z) Z := l.mono fun p => (em (p ∈ Ω)).elim (fun m => by simp [-Finset.sum_apply, E, total ⟨p, m⟩]) fun n => by
    rw [Pi.inf_apply, ins.zero p n, min_eq_right (b := 0) ((pos.trans le) p), abs_zero]; positivity
  filter_upwards [inner_whole (eventually_theories_of_rich (eventually_cones dA ins.div l)), eventually_all.2 fun i => inner_mem (div i), inner_mem dE, inner_mem ins.div,
    inner_whole (eventually_theories_of_rich (eventually_inf dE ins.div)), inner_whole (eventually_theories_of_rich (eventually_inf dA ins.div))] with I cones mU mE mz inf inf' h M F k c
  obtain ⟨r, built⟩ := exists_built (D := (Option.elim · E U)) (M := M) (Option.forall.2 ⟨⟨I.inside.div mE, le_sup_right⟩, fun i => ⟨I.inside.div (mU i), nn i⟩⟩)
    (k.mono fun p _ => by rw [Fintype.sum_option]; exact le p)
  refine (?_ : I.S.LiesOn (E + ∑ i, U i) M ∧ ∀ F, Completes z I F M → F.Splits (on Ω z) G).2 F c
  have away {M} (k : I.S.LiesOn E M) : I.S.LiesOn (E + ∑ i, U i) M ∧ ∀ F, Completes z I F M → F.Splits (on Ω z) G := by
    refine ⟨k.mono fun p _ => le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => nn i) p), fun F c => ?_⟩
    have zero {D} (e : I.T.Eff D) (b : Below D (on Ω z)) : I.T.mass (F.cone D) = 0 := by
      rw [← I.inside.mass, c e b]
      exact (inf _ ((thick_liesOn E).cone (h.eff e b) k) ((liesOn_cone (h.eff e b) M).of_isBelow (below_pad ins.nonneg b))).mass_eq off
    have Z := zero ⟨zero_mem _, le_rfl⟩ .zero
    exact .of i₀ (fun _ e b => (thick_liesOn _).zero (zero e b)) F.in_self fun _ => ⟨_, (thick_liesOn _).zero Z, fun D e b =>
      zero_unique (zero e b) (((thick_liesOn 0).cone e ((thick_liesOn _).zero Z)).mass_eq le_rfl)⟩
  clear k c
  induction built with
  | zero z => exact away ((thick_liesOn _).zero z)
  | @of _ M k =>
    obtain ⟨_ | i, k⟩ := k
    · exact away k
    have all : I.S.LiesOn (E + ∑ i, U i) M := k.mono fun p _ => le_add_of_nonneg_of_le le_sup_right (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ i) p)
    refine ⟨all, fun F c => .of i (fun D e b => ?_) F.in_self fun b => ?_⟩
    · rw [← eq, I.inside.liesOn (mU i) (nn i), c e b]; exact (thick_liesOn _).cone (h.eff e b) k
    obtain ⟨N, rfl⟩ := I.inside.range.1 ((inf' M all (k.of_isBelow (small i b))).of_isBelow l)
    exact ⟨N, eq i ▸ (I.inside.liesOn (mU i) (nn i)).2 k, fun D e b => I.inside.injective ((c e b).trans (h.acts e b N).2.1.symm)⟩
  | ext x _ _ _ a b =>
    obtain ⟨⟨A, p⟩, B, q⟩ := And.intro (h.exists_formal (cones a.1)) (h.exists_formal (cones b.1))
    refine ⟨(thick_liesOn _).ext₂ x a.1 b.1, fun F c => .ext (fun D e l => ?_) (a.2 A p) (b.2 B q)⟩
    rw [← I.inside.ext, p e l, q e l, c e l]; exact I.S.cone_ext (h.eff e l) x

end FormsAsCovers.Summit.Near
