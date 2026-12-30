import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.SmallConjugation

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Finset

theorem sum_parts_le {α ι : Type*} [Lattice α] [Fintype ι] [DecidableEq ι] {Good : ℕ → α → Prop} {Δ : ι → α → ℝ} {r : α → ℝ} {Y : ι → α} {e : ℝ} {n : ℕ}
    (mono : ∀ {k X}, Good k X → Good (k + 1) X) (base : ∀ {X Z}, Good n X → Good n Z → X ≤ Z → ∑ a, |Δ a Z - Δ a X| ≤ r Z - r X + e)
    (step : ∀ {k X Z} (a), k < n → Good k X → Good k Z → X ≤ Z → Good (k + 1) (Y a ⊓ Z ⊔ X) ∧ Δ a (Y a ⊓ Z) - Δ a (Y a ⊓ X) ≤ Δ a (Y a ⊓ Z ⊔ X) - Δ a X + e)
    (s : Finset ι) : ∀ {k X Z}, k + #s = n → Good k X → Good k Z → X ≤ Z →
    ∑ a ∈ s, (Δ a (Y a ⊓ Z) - Δ a (Y a ⊓ X)) + ∑ a ∈ sᶜ, |Δ a Z - Δ a X| ≤ r Z - r X + (2 * 2 ^ #s - 1) * e := by
  induction s using Finset.induction with
  | empty => rintro _ X Z rfl x z l; norm_num; exact base x z l
  | insert b s new ih =>
    intro k X Z q x z l
    rw [card_insert_of_notMem new] at q ⊢
    obtain ⟨w, m⟩ := step b (by omega) x z l
    have u := ih (by omega) (mono x) w le_sup_right; have v := ih (by omega) w (mono z) (sup_le inf_le_right l)
    rw [← add_sum_erase _ _ (mem_compl.2 new), ← compl_insert] at u v
    have := sum_le_sum (s := (insert b s)ᶜ) fun a _ => abs_sub_le (Δ a Z) (Δ a (Y b ⊓ Z ⊔ X)) (Δ a X)
    simp only [sum_insert new, sum_sub_distrib, sum_add_distrib, pow_succ] at u v this ⊢
    linarith [le_abs_self (Δ b (Y b ⊓ Z ⊔ X) - Δ b X), abs_nonneg (Δ b Z - Δ b (Y b ⊓ Z ⊔ X))]

variable {B : Ground} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {C γ ζ : ℝ} {A : B.Tame 𝒮} {V : Tuple A}

structure Tuple.IsStep (V : Tuple A) (ζ : ℝ) (X Z : A.L.Sub Unit) : Prop where
  le : X ≤ Z
  pos : 0 < rk Z - rk X
  left : V.IsAlgebraic X ∧ V.irr X ≤ ζ * (rk Z - rk X)
  right : V.IsAlgebraic Z ∧ V.irr Z ≤ ζ * (rk Z - rk X)
  top : V.irr ⊤ ≤ ζ * (rk Z - rk X)

def Tuple.Test.score (t : V.Test C) (X Z : A.L.Sub Unit) (c : B.Cell 𝒮) : ℝ := (t.val c Z - t.val c X) / (2 * (rk Z - rk X))

theorem Tuple.Test.abs_step (t : V.Test C) (s : B.SplitsAt 𝒮) (pos : 0 ≤ C) (c) {X Z e} (x : V.IsSub X) (z : V.IsSub Z) (l : X ≤ Z) (a : V.irr X ≤ e) (b : V.irr Z ≤ e) :
    |t.val c Z - t.val c X| ≤ rk Z - rk X + 3 * C * e := by
  obtain ⟨u, v⟩ := t.val_step c s pos x z l a b
  have := t.abs_on (x.isLimit (c := c) s) (z.isLimit s) ((c.emb A).mono l)
  simp only [Emb.rk_eq, abs_le] at this ⊢; constructor <;> linarith

theorem Tuple.IsSubOn.irr_inf {T Y Z} (y : V.IsSubOn T Y) (z : On (B.sites ∪ T)ᶜ Z) : rk (Y ⊓ Z) = rk Y * rk Z ∧ V.irr (Y ⊓ Z) = V.irr Y * rk Z := by
  have o := On.mono y.lies (Set.union_subset_union_left T (Set.subset_union_left (t := B.shared)))
  have l : Lies (B.sites ∪ T) V.d := V.d_lies.mono Set.subset_union_left
  have := Op.lies_iff.1 l
  simp [irregularity, Stable.img_inf l o z, Indep.rk_inf ⟨_, o, z⟩, Indep.rk_inf ⟨_, show On (B.sites ∪ T) (img V.d Y) by unfold img; in_class, z⟩]; ring

theorem Tuple.Test.spectator_step (t : V.Test C) (c : B.Cell 𝒮) (s : B.SplitsAt 𝒮) (pos : 0 ≤ C) {T U X Y Z e} (x : V.IsSubOn T X) (y : V.IsSubOn U Y) (l : X ≤ Y)
    (a : V.irr X ≤ e) (b : V.irr Y ≤ e) (top : V.irr ⊤ ≤ e) (z : On (B.sites ∪ T ∪ (B.sites ∪ U))ᶜ Z) : letI X' := c.emb A (X ⊓ Z); letI Y' := c.emb A (Y ⊓ Z);
    (V.IsLimit c X' ∧ V.IsLimit c Y') ∧
    rk Y' - rk X' ≤ (rk Y - rk X) * rk Z ∧ irregularity (c.lim A V.d) X' Y' ≤ 2 * e * rk Z ∧ |t.on c X' Y' - rk Z * (t.val c Y - t.val c X)| ≤ 5 * C * e * rk Z := by
  have u := On.mono z (Set.compl_subset_compl.2 Set.subset_union_left); have v := On.mono z (Set.compl_subset_compl.2 Set.subset_union_right)
  obtain ⟨x', p⟩ := t.val_spectator c s x u; obtain ⟨y', q⟩ := t.val_spectator c s y v
  have := rk_nonneg Z
  have a' : V.irr (X ⊓ Z) ≤ e * rk Z := by grw [(x.irr_inf u).2, a]
  have b' : V.irr (Y ⊓ Z) ≤ e * rk Z := by grw [(y.irr_inf v).2, b]
  obtain ⟨lo, hi⟩ := t.val_step c s pos x' y' (inf_le_inf_right _ l) a' b'
  grw [V.err_eq, sup_le a top] at p; grw [V.err_eq, sup_le b top] at q; rw [abs_le] at p q ⊢
  exact ⟨⟨x'.isLimit s, y'.isLimit s⟩, by rw [Emb.rk_eq, Emb.rk_eq, (x.irr_inf u).1, (y.irr_inf v).1, sub_mul], by rw [irregularity_emb]; linarith [irregularity_le V.d_sq (X ⊓ Z) (Y ⊓ Z)],
    by linarith, by linarith⟩

namespace Frame
variable {F : Frame V} {X Y : F.L.Sub Unit}

variable (F) in
def HasOrbits : Prop := ∀ x, TotallyBounded ((fun g => B.move 𝒮.map_id (fun _ => g) (A.ι (up F.j x))) '' V.group)

theorem IsWild.isAlgebraic (y : F.IsWild Y) (o : F.HasOrbits) : V.IsAlgebraic (F.j Y) := by
  obtain ⟨T, h⟩ := y.isSub
  obtain ⟨x, rfl, l⟩ := exists_ker (B.countable.mono Set.subset_union_right)
    (On.mono (F.j.on_iff.1 h.lies) (B.disjoint.union_left (h.2.symm.mono_right Set.subset_union_right)).subset_compl_right)
  obtain ⟨S, sub, cS, l⟩ := l.exists_countable
  have := h.mono (cS.mono Set.sdiff_subset) Set.disjoint_sdiff_right
  rw [← Op.ker_map] at this ⊢
  exact ⟨_, up F.j x, rfl, ⟨this.1, this.2, (up F.j).lies_iff.2 (l.mono (by clear * - sub; grind)), this.4⟩, o x⟩

theorem IsWild.irr_le (y : F.IsWild Y) (p : F.IsPure C γ) : V.irr (F.j Y) ≤ C * (F.growth Y + γ) := irr_eq Y ▸ (p.pure Y y).2

theorem IsWild.top : F.IsWild ⊤ := ⟨∅, by simp, by simp, by in_class, by simp [Keeps]⟩

theorem IsWild.err_le (y : F.IsWild Y) (p : F.IsPure C γ) (pos : 0 ≤ C) (γ0 : 0 ≤ γ) (tight : F.growth Y ≤ 2 * γ) : V.err (F.j Y) ≤ C * (2 * γ + γ) :=
  sup_le ((y.irr_le p).trans (by gcongr)) (by simpa using (IsWild.top.irr_le p).trans (mul_le_mul_of_nonneg_left (show _ ≤ 2 * γ + γ by linarith [p.top]) pos))

theorem IsWild.le_growth (y : F.IsWild Y) (p : F.IsPure C γ) : -γ ≤ F.growth Y := (p.pure Y y).1

theorem IsWild.modular (x : F.IsWild X) (y : F.IsWild Y) : F.growth (X ⊓ Y) + F.growth (X ⊔ Y) = F.growth X + F.growth Y := by
  have key {p} (m : p ∈ own F.kron.toMod) (i : p * p = p) : letI r Z := rk (img (up (.id _) p) Z); r (X ⊓ Y) + r (X ⊔ Y) = r X + r Y := by
    have l : Lies B.sites p := Lies.mono m.2 Set.subset_union_left
    have e : img (up (.id _) p) (X ⊓ Y) = img (up (.id _) p) X ⊓ img (up (.id _) p) Y := le_antisymm (le_inf (img_mono inf_le_left) (img_mono inf_le_right)) fun v n => by
      obtain ⟨u, -, e⟩ := mem_img.1 n.1
      exact mem_img.2 ⟨v (), ⟨x.keeps m.1 l n.1, y.keeps m.1 l n.2⟩, e ▸ congr($(IsIdempotentElem.map i (up (.id _))) u)⟩
    have := excess_eq_rank_sub_rank_inf₂ (img (up (.id _) p) X) (img (up (.id _) p) Y)
    simp only [e, img_sup]; rw [exc] at this; linarith
  simp only [growth, Kron.tilt]; linear_combination key F.kron.q_mem F.kron.q_idem - F.kron.l * key F.kron.p_mem F.kron.p_idem

end Frame

theorem exists_step (cp : 0 < C) (zp : 0 < ζ) {ρ : ℝ} (pos : 0 < ρ) (n : ℕ) : ∀ᶠ γ in 𝓝[>] 0, ∀ {B : Ground} {J ι : Type} [Countable J] [Fintype ι] [Nonempty ι] {𝒮 : Ultrafilter J}
    {A : B.Tame 𝒮} {V : Tuple A} (t : V.Test C) {F : Frame V} (Y : ι → F.L.Sub Unit) (p q : ι → B.Cell 𝒮), B.SplitsAt 𝒮 → F.IsPure C γ → F.HasOrbits → Fintype.card ι ≤ n →
    (∀ a, F.IsWild (Y a) ∧ F.growth (Y a) ≤ 2 * γ ∧ 4 * ρ ≤ t.val (p a) (F.j (Y a)) - t.val (q a) (F.j (Y a))) →
    ∃ X Z, V.IsStep ζ X Z ∧ ρ * Fintype.card ι ≤ ∑ a, |t.score X Z (p a) - t.score X Z (q a)| := by
  classical
  obtain ⟨e, ep, less⟩ := exists_pos_mul_lt pos (2 ^ n)
  obtain ⟨σ, sp, thin⟩ := exists_pos_mul_lt ep (4 * n)
  have lim : Tendsto (fun γ : ℝ => C * (5 ^ (n + 1) * γ)) (𝓝[>] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, lim.eventually_le_const (mul_pos zp sp), (lim.const_mul (3 * C)).eventually_le_const (u := σ) (by simpa),
    (lim.const_mul (10 * C)).eventually_le_const (u := e) (by simpa)] with γ (gp : 0 < γ) h₁ h₂ h₃ B J ι _ _ _ 𝒮 A V t F Y p q s pure orbits few gap
  let Good k X := F.IsWild X ∧ F.growth X + γ ≤ 5 ^ (k + 1) * γ
  have irr {k X} (l : k ≤ Fintype.card ι) (x : Good k X) : V.irr (F.j X) ≤ C * (5 ^ (n + 1) * γ) := by grw [x.1.irr_le pure, x.2, l, few]; all_goals norm_num
  have one (k : ℕ) : 5 * γ ≤ 5 ^ (k + 1) * γ := by gcongr; exact le_self_pow₀ (by norm_num) (by simp)
  by_contra! h
  have := sum_parts_le (Good := Good) (Δ := fun a X => t.val (p a) (F.j X) - t.val (q a) (F.j X)) (r := fun X => 2 * ρ * Fintype.card ι * rk X) (Y := Y) (e := e)
    (fun {k _} x => ⟨x.1, by rw [pow_succ]; linarith [x.2, one k]⟩) (fun {X Z} x z l => ?_) (fun {k X Z} a lt x z l => ?_) univ (k := 0) (X := ⊥) (Z := ⊤) (zero_add _)
    ⟨⟨∅, by simp, by simp, by in_class, by simp [Keeps]⟩, by simp [Kron.tilt]; linarith⟩ ⟨⟨∅, by simp, by simp, by in_class, by simp [Keeps]⟩, by norm_num; linarith [pure.top]⟩ bot_le
  · have zero c : t.val c ⊥ = 0 := by simpa [Tuple.Test.val] using t.abs_on (c := c) .bot .bot le_rfl
    simp only [inf_top_eq, inf_bot_eq, emb_bot, zero, sub_self, sub_zero] at this
    grw [← sum_le_sum fun a _ => (gap a).2.2, card_univ, pow_le_pow_right₀ one_le_two few] at this
    simp at this; nlinarith [show (1 : ℝ) ≤ Fintype.card ι from mod_cast Fintype.card_pos]
  · obtain small | big := le_total (rk Z - rk X) σ
    · have b c := t.abs_step s cp.le c x.1.isSub z.1.isSub (F.j.mono l) (irr le_rfl x) (irr le_rfl z)
      simp only [Emb.rk_eq] at b
      grw [sum_le_card_nsmul _ _ (4 * σ) fun a _ => by grw [sub_sub_sub_comm, abs_sub]; linarith [b (p a), b (q a)], ← rk_mono l, nsmul_eq_mul, card_univ]
      nlinarith [show (Fintype.card ι : ℝ) ≤ n from mod_cast few]
    have k {W} (w : Good _ W) := And.intro (w.1.isAlgebraic orbits) ((irr le_rfl w).trans (h₁.trans (mul_le_mul_of_nonneg_left big zp.le)))
    have pos := sp.trans_le big
    have := h (F.j X) (F.j Z) ⟨F.j.mono l, by simpa using pos, by simpa using k x, by simpa using k z,
      by simpa using (k (W := ⊤) ⟨.top, by linarith [pure.top, one (Fintype.card ι)]⟩).2⟩
    simp only [Tuple.Test.score, ← sub_div, abs_div, ← sum_div, Emb.rk_eq] at this
    rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)] at this
    rw [sum_congr rfl fun a _ => congrArg _ (sub_sub_sub_comm ..)]; linarith
  obtain ⟨y, tight, -⟩ := gap a
  have yz : F.IsWild _ := y.inf z.1
  have m := y.modular z.1; have m' := yz.modular x.1
  have := one k; have := Frame.IsWild.le_growth (y.sup z.1) pure; have := Frame.IsWild.le_growth (yz.sup x.1) pure; have := Frame.IsWild.le_growth (yz.inf x.1) pure
  have ⟨u, v, w⟩ : Good (k + 1) (Y a ⊓ Z) ∧ Good (k + 1) (Y a ⊓ Z ⊓ X) ∧ Good (k + 1) (Y a ⊓ Z ⊔ X) := by
    refine ⟨⟨yz, ?_⟩, ⟨yz.inf x.1, ?_⟩, yz.sup x.1, ?_⟩ <;> rw [pow_succ] <;> linarith [x.2, z.2]
  have b c := abs_le.1 (t.val_modular c s cp.le yz.isSub x.1.isSub (irr lt u) (irr lt.le x) (by simpa using irr lt v) (by simpa using irr lt w))
  simp only [← Hom.map_inf, ← Hom.map_sup, inf_assoc, inf_eq_right.2 l] at b
  exact ⟨w, by linarith [(b (p a)).2, (b (q a)).1]⟩

end FormsAsCovers.Summit.Prime
