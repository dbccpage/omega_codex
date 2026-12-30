import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FlandersKernel

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g t : Point} {W : Stage F}
  {I J I' J' : W.Part} {η B γ : ℝ} {u : W.Endo e}

namespace Family

open Stage

variable (𝒟 : Family W)

def grow (i : Dir) (g : Point) (I : W.Part) : ℝ := exc (g + i.by 1) (𝒟.span (i.by 1) I) 𝒟.bot

abbrev lack (g : Point) (I : W.Part) : ℝ := 𝒟.kernel g (Dir.one.by 1) I ⊤

def NoLowSlopeAbove (g : Point) (I : W.Part) (γ : ℝ) : Prop :=
  ∀ ⦃J⦄, 𝒟.Def g J → I ≤ J → exc g J I ≤ 4 * (d + 1) * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) + γ

structure IsTest (T : Point → W.Part → ℝ) (B : ℝ) : Prop where
  fine : 𝒟.IsFine
  pos : 0 < B
  le {g e : Point} {I J I' J' : W.Part} {u : W.Endo e} : e .slow = 0 → 𝒟.Op u → 𝒟.Def g I → 𝒟.Def g J → 𝒟.Def (g + e) I' → 𝒟.Def (g + e) J' →
    I ≤ J → I' ≤ J' → u.map I ≤ I' → u.map J ≤ J' → |T (g + e) J' - T (g + e) I' - (T g J - T g I)| ≤
      B * (𝒟.lack g I + 𝒟.lack g J + 𝒟.lack (g + e) I' + 𝒟.lack (g + e) J' + 𝒟.defect u g 0 I J I' J' + 𝒟.defect u g (Dir.one.by 1) I J I' J')

def saturatedValue (T : Point → W.Part → ℝ) (B : ℝ) (g : Point) (I : W.Part) : ℝ := (8 * d + 9) * B * 𝒟.grow .one g I + T g I - B * exc g I 𝒟.bot

def hull (T : Point → W.Part → ℝ) (B : ℝ) (g : Point) (I : W.Part) : ℝ := sInf ((fun J => 𝒟.saturatedValue T B g J + 3 * B * 𝒟.lack g J) '' {J | 𝒟.Def g J ∧ I ≤ J})

theorem grow_eq (i g I) : 𝒟.grow i g I = (𝒟.span (i.by 1) I).size (g + i.by 1) - 𝒟.bot.size (g + i.by 1) := excess_eq_size_sub_size_of_le le_sup_right _

theorem grow_sub (l : I ≤ J) (i g) : 𝒟.grow i g J - 𝒟.grow i g I = exc (g + i.by 1) (𝒟.span (i.by 1) J) (𝒟.span (i.by 1) I) := by
  simp [grow_eq, excess_eq_size_sub_size_of_le (𝒟.span_mono _ l)]

variable {𝒟} {T : Point → W.Part → ℝ}

section

variable (fine : 𝒟.IsFine)
include fine

theorem Def.span_zero (h : 𝒟.Def g I) : 𝒟.span 0 I = I := by rw [Family.span, Stage.span_zero, sup_of_le_left (h.bot_le fine)]

theorem Def.map_sup (h : 𝒟.Def g I) (z : e .slow = 0) (op : 𝒟.Op u) (k : 𝒟.Def (g + e) J) : 𝒟.Def (g + e) (u.map I ⊔ J) := by
  simpa only [sup_assoc, sup_of_le_right (k.bot_le fine)] using (h.map z op).sup k

theorem IsFine.map_span_le (op : 𝒟.Op u) (l : u.map I ≤ J) (t) : u.map (𝒟.span t I) ≤ 𝒟.span t J :=
  le_sup_left.trans ((fine.span_map op t I).ge.trans (𝒟.span_mono t l))

theorem IsFine.span_map_sup (op : 𝒟.Op u) (t I J) : 𝒟.span t (u.map I ⊔ J) = u.map (𝒟.span t I) ⊔ 𝒟.span t J := by
  rw [span_sup, fine.span_map op, sup_assoc, sup_of_le_right (show 𝒟.bot ≤ 𝒟.span t J from le_sup_right)]

theorem Def.index (h : 𝒟.Def g J) (k : 𝒟.Def (g + e) I') (a : I ≤ J) (b : I' ≤ J') (p : u.map I ≤ I') (q : u.map J ≤ J') :
    exc g (J ⊓ u.comap I') I - exc (g + e) J' (u.map J ⊔ I') = exc g J I - exc (g + e) J' I' := by
  have := h.excess_map_eq_comap_of_def fine k u
  rw [excess_eq_size_sub_size_inf g, exc] at this
  rw [excess_eq_size_sub_size_of_le (le_inf a (u.gc.le_u p)), excess_eq_size_sub_size_of_le (sup_le q b), excess_eq_size_sub_size_of_le a, excess_eq_size_sub_size_of_le b]; linarith

theorem Def.index_span (h : 𝒟.Def g J) (k : 𝒟.Def (g + e) I') (op : 𝒟.Op u) (z : t .slow = 0) (a : I ≤ J) (b : I' ≤ J') (p : u.map I ≤ I') (q : u.map J ≤ J') :
    exc (g + t) (𝒟.span t J ⊓ u.comap (𝒟.span t I')) (𝒟.span t I) - exc (g + t + e) (𝒟.span t J') (u.map (𝒟.span t J) ⊔ 𝒟.span t I') =
      exc (g + t) (𝒟.span t J) (𝒟.span t I) - exc (g + e + t) (𝒟.span t J') (𝒟.span t I') :=
  add_right_comm g t e ▸ (h.span fine z).index fine (add_right_comm g e t ▸ k.span fine z) (𝒟.span_mono t a) (𝒟.span_mono t b) (fine.map_span_le op p t) (fine.map_span_le op q t)

theorem Def.saturatedValue_sub (h : 𝒟.Def g I) (l : I ≤ J) : 𝒟.saturatedValue T B g J - 𝒟.saturatedValue T B g I =
    (8 * d + 9) * B * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) + (T g J - T g I) - B * exc g J I := by
  rw [saturatedValue, saturatedValue, ← grow_sub _ l, excess_eq_size_sub_size_of_le l, excess_eq_size_sub_size_of_le (h.bot_le fine), excess_eq_size_sub_size_of_le ((h.bot_le fine).trans l)]; ring

theorem Def.lack_le (h : 𝒟.Def g I) {C : ℝ} (z : 0 ≤ C)
    (k : ∀ ⦃J⦄, 𝒟.Def g J → I ≤ J → exc g J I ≤ C * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) + γ) : 𝒟.lack g I ≤ γ :=
  le_of_forall_pos_le_add fun _ p => by
    obtain ⟨η, p, l⟩ := exists_pos_mul_lt p C
    obtain ⟨K, a, b, -, c, s⟩ := h.exists_kernel (e := Dir.one.by 1) fine (.top h.has) le_top (by simp) p
    nlinarith [k a b, c.1]

theorem Def.exists_closure (h : 𝒟.Def g I) (p : 0 < η) :
    ∃ J, 𝒟.Def g J ∧ I ≤ J ∧ 𝒟.lack g J ≤ η ∧ exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) ≤ η := by
  obtain ⟨m, l⟩ := exists_lt_nsmul p (exc g ⊤ I)
  let f J := (m + 1) * 𝒟.grow .one g J - Part.size J g
  have sub {I J} (l : I ≤ J) : f J - f I = (m + 1) * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) - exc g J I := by
    rw [← grow_sub _ l, excess_eq_size_sub_size_of_le l]; ring
  obtain ⟨_, ⟨J, ⟨a, b⟩, rfl⟩, k⟩ := exists_lt_of_csInf_lt (s := f '' {J | 𝒟.Def g J ∧ I ≤ J}) ⟨_, I, ⟨h, le_rfl⟩, rfl⟩ (lt_add_of_pos_right _ p)
  have min {K} (a : 𝒟.Def g K) (b : I ≤ K) : f J ≤ f K + η := k.le.trans (add_le_add_left (csInf_le (s := f '' {J | 𝒟.Def g J ∧ I ≤ J}) ⟨0 - Part.size (⊤ : W.Part) g, Set.forall_mem_image.2 fun _ _ =>
    sub_le_sub (mul_nonneg (by positivity) (excess_nonneg₃ ..)) (size_mono g le_top)⟩ ⟨K, ⟨a, b⟩, rfl⟩) _)
  refine ⟨J, a, b, a.lack_le fine (C := m + 1) (by positivity) fun K x y => by linarith [min x (b.trans y), sub y], le_of_mul_le_mul_left ?_ m.cast_add_one_pos⟩
  rw [nsmul_eq_mul] at l; linarith [min h le_rfl, sub b, excess_mono₂ (le_top (a := J)) (le_refl I) g]

theorem Def.lack_inf (h : 𝒟.Def g I) (z : e .slow = 0) (op : 𝒟.Op u) (k : 𝒟.Def (g + e) J) : 𝒟.lack g (I ⊓ u.comap J) ≤ 𝒟.lack g I + 𝒟.lack (g + e) J :=
  le_of_forall_pos_le_add fun η p => by
    obtain ⟨m, a⟩ := 𝒟.exists_le_kernel g (Dir.one.by 1) I ⊤ (half_pos p)
    obtain ⟨n, b⟩ := 𝒟.exists_le_kernel (g + e) (Dir.one.by 1) J ⊤ (half_pos p)
    refine (h.inf (k.comap z op h.has)).lack_le fine (C := m + n) (by positivity) fun K x _ => ?_
    replace b := b (le_top (a := u.map K ⊔ J))
    rw [fine.span_map_sup op, excess_sup_self₂, excess_sup_self₂, x.excess_map_eq_comap_of_def fine k, add_right_comm g e,
      (x.span fine (by simp)).excess_map_eq_comap_of_def fine (add_right_comm g e _ ▸ k.span fine (by simp))] at b
    have c := excess_mono₂ (le_refl (𝒟.span (Dir.one.by 1) K)) (𝒟.span_mono (Dir.one.by 1) (inf_le_left (a := I) (b := u.comap J))) (g + Dir.one.by 1)
    have f := excess_mono₂ (le_refl (𝒟.span (Dir.one.by 1) K)) (u.gc.le_u (fine.map_span_le op (u.gc.l_le (inf_le_right (a := I) (b := u.comap J))) (Dir.one.by 1))) (g + Dir.one.by 1)
    linarith [a (le_top (a := K)), excess_inf_right_le₂ g K I (u.comap J), mul_le_mul_of_nonneg_left c m.cast_nonneg, mul_le_mul_of_nonneg_left f n.cast_nonneg]

theorem NoLowSlopeAbove.lack_le (k : 𝒟.NoLowSlopeAbove g I γ) (h : 𝒟.Def g I) : 𝒟.lack g I ≤ γ := h.lack_le fine (by positivity) k

end

theorem le_of_forall_mul {x y : ℝ} (C : ℝ) (h : ∀ η > 0, x ≤ y + C * η) : x ≤ y :=
  le_of_forall_pos_le_add fun _ p => let ⟨η, p, l⟩ := exists_pos_mul_lt p C; by linarith [h η p]

namespace IsTest

variable (τ : 𝒟.IsTest T B)
include τ

theorem pair (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) :
    |T g J - T g I| ≤ B * (3 * 𝒟.lack g I + 𝒟.lack g J + exc g J I + exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I)) := by
  have := τ.le rfl (τ.fine.scalar (.one W)) h h ((add_zero g).symm ▸ h) ((add_zero g).symm ▸ k) le_rfl l (Scalar.map_le ..) ((Scalar.map_le ..).trans l)
  simp only [defect, add_zero, sub_self, sub_zero, excess_eq_zero_of_le (inf_le_left (α := W.Part)), fun I => sup_of_le_right ((Scalar.one W).map_le I),
    h.span_zero τ.fine, k.span_zero τ.fine] at this
  linarith

theorem lower (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) : 𝒟.saturatedValue T B g I - 3 * B * 𝒟.lack g I +
    2 * B * (4 * (d + 1) * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) - exc g J I) ≤ 𝒟.saturatedValue T B g J + 3 * B * 𝒟.lack g J := by
  linarith [(abs_le.1 (τ.pair h k l)).1, h.saturatedValue_sub (T := T) (B := B) τ.fine l, mul_nonneg τ.pos.le (𝒟.kernel_nonneg g (Dir.one.by 1) J ⊤)]

theorem hull_le (k : 𝒟.Def g J) (l : I ≤ J) : 𝒟.hull T B g I ≤ 𝒟.saturatedValue T B g J + 3 * B * 𝒟.lack g J :=
  csInf_le ⟨𝒟.saturatedValue T B g 𝒟.bot - 3 * B * 𝒟.lack g 𝒟.bot + 2 * B * (4 * (d + 1) * 0 - exc g ⊤ 𝒟.bot), Set.forall_mem_image.2 fun _ m =>
    (τ.lower (.bot k.has) m.1 (m.1.bot_le τ.fine)).trans' (by have := τ.pos; gcongr; exacts [excess_nonneg₃ .., excess_mono₂ le_top le_rfl g])⟩ ⟨J, ⟨k, l⟩, rfl⟩

theorem exists_hull (h : 𝒟.Def g I) (p : 0 < η) : ∃ J, 𝒟.Def g J ∧ I ≤ J ∧ 𝒟.lack g J ≤ η ∧ 𝒟.saturatedValue T B g J ≤ 𝒟.hull T B g I + η := by
  obtain ⟨_, ⟨J, ⟨a, b⟩, rfl⟩, k⟩ := exists_lt_of_csInf_lt (by exact ⟨_, I, ⟨h, le_rfl⟩, rfl⟩) (lt_add_of_pos_right (𝒟.hull T B g I) (half_pos p))
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt (half_pos p) ((8 * d + 11) * B)
  obtain ⟨K, x, y, u, v⟩ := a.exists_closure τ.fine (lt_min p q)
  rw [le_min_iff] at u v
  have := τ.pos
  refine ⟨K, x, b.trans y, u.1, ?_⟩
  linarith [(abs_le.1 (τ.pair a x y)).2, a.saturatedValue_sub (T := T) (B := B) τ.fine y, mul_le_mul_of_nonneg_left u.2 this.le,
    mul_le_mul_of_nonneg_left v.2 (a := (8 * d + 10) * B) (by positivity)]

theorem hull_mono (k : 𝒟.Def g J) (l : I ≤ J) : 𝒟.hull T B g I ≤ 𝒟.hull T B g J :=
  le_csInf ⟨_, J, ⟨k, le_rfl⟩, rfl⟩ (Set.forall_mem_image.2 fun _ m => τ.hull_le m.1 (l.trans m.2))

theorem hull_map (z : e .slow = 0) (op : 𝒟.Op u) (h : 𝒟.Def g I) (k : 𝒟.Def (g + e) J) :
    𝒟.hull T B (g + e) (u.map I ⊔ J) + 𝒟.hull T B g (I ⊓ u.comap J) ≤ 𝒟.hull T B g I + 𝒟.hull T B (g + e) J := le_of_forall_mul ((8 * d + 24) * B + 2) fun η p => by
  obtain ⟨S, s, s₁, s₂, s₃⟩ := τ.exists_hull h p
  obtain ⟨R, r, r₁, r₂, r₃⟩ := τ.exists_hull k p
  obtain ⟨Q, q, q₁, q₂, q₃⟩ := (s.map_sup τ.fine z op r).exists_closure τ.fine p
  have m := s.inf (r.comap z op s.has)
  have le := u.gc.l_le (inf_le_right (a := S) (b := u.comap R))
  have ⟨l₁, l₂⟩ := sup_le_iff.1 q₁
  have main := (abs_le.1 (τ.le z op m s r q inf_le_left l₂ le l₁)).2
  have i₀ := s.index τ.fine r inf_le_left l₂ le l₁
  have i₁ := s.index_span (t := Dir.one.by 1) τ.fine r op (by simp) inf_le_left l₂ le l₁
  simp only [defect, add_zero, m.span_zero τ.fine, s.span_zero τ.fine, r.span_zero τ.fine, q.span_zero τ.fine, excess_self₂] at main i₀
  rw [τ.fine.span_map_sup op, add_right_comm] at q₃
  have b := τ.pos.le
  have c : 0 ≤ (d + 1 : ℝ) * B := by positivity
  have x := τ.hull_le q ((sup_le_sup (u.gc.monotone_l s₁) r₁).trans q₁)
  have y := τ.hull_le m (inf_le_inf s₁ (u.gc.monotone_u r₁))
  linarith [m.saturatedValue_sub (T := T) (B := B) τ.fine inf_le_left, r.saturatedValue_sub (T := T) (B := B) τ.fine l₂, congrArg (B * ·) i₀, congrArg ((8 * d + 9) * B * ·) i₁,
    mul_le_mul_of_nonneg_left (s.lack_inf τ.fine z op r) b, mul_le_mul_of_nonneg_left s₂ b, mul_le_mul_of_nonneg_left r₂ b, mul_le_mul_of_nonneg_left q₂ b,
    mul_le_mul_of_nonneg_left q₃ b, mul_le_mul_of_nonneg_left q₃ c,
    mul_nonneg c (excess_nonneg₃ (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) S ⊓ u.comap (𝒟.span (Dir.one.by 1) R)) (𝒟.span (Dir.one.by 1) (S ⊓ u.comap R)))]

theorem exists_pair (h : 𝒟.Def g I) (k : 𝒟.Def g J) (p : 0 < η) : ∃ R Q, 𝒟.Def g R ∧ 𝒟.Def g Q ∧ I ≤ R ∧ J ⊔ R ≤ Q ∧ 𝒟.lack g R ≤ η ∧ 𝒟.lack g Q ≤ η ∧
    exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) Q) (𝒟.span (Dir.one.by 1) (J ⊔ R)) ≤ η ∧
      𝒟.hull T B g J - 𝒟.hull T B g I ≤ 𝒟.saturatedValue T B g Q - 𝒟.saturatedValue T B g R + (3 * B + 1) * η := by
  obtain ⟨R, r, r₁, r₂, r₃⟩ := τ.exists_hull h p
  obtain ⟨Q, q, q₁, q₂, q₃⟩ := (k.sup r).exists_closure τ.fine p
  exact ⟨R, Q, r, q, r₁, q₁, r₂, q₂, q₃, by linarith [τ.hull_le q (le_sup_left.trans q₁), mul_le_mul_of_nonneg_left q₂ τ.pos.le]⟩

theorem hull_sub (h : 𝒟.Def g I) (k : 𝒟.Def g J) : 𝒟.hull T B g J - 𝒟.hull T B g I ≤
    (8 * d + 10) * B * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) := le_of_forall_mul ((8 * d + 17) * B + 1) fun η p => by
  obtain ⟨R, Q, r, q, r₁, q₁, r₂, q₂, q₃, main⟩ := τ.exists_pair h k p
  have l := le_sup_right.trans q₁
  have b := τ.pos.le
  have := excess_mono₂ (le_refl (𝒟.span (Dir.one.by 1) J)) (𝒟.span_mono (Dir.one.by 1) r₁) (g + Dir.one.by 1)
  rw [← excess_sup_self₂, ← span_sup] at this
  replace := (excess_triangle₃ _ _ _ _).trans (add_le_add q₃ this)
  linarith [(abs_le.1 (τ.pair r q l)).2, r.saturatedValue_sub (T := T) (B := B) τ.fine l, mul_le_mul_of_nonneg_left r₂ b, mul_le_mul_of_nonneg_left q₂ b,
    mul_le_mul_of_nonneg_left this (a := (8 * d + 10) * B) (by positivity)]

theorem abs_hull_sub_saturatedValue_le (h : 𝒟.Def g I) (k : 𝒟.NoLowSlopeAbove g I γ) : |𝒟.hull T B g I - 𝒟.saturatedValue T B g I| ≤ 5 * B * γ := by
  have b := τ.pos.le
  have a := mul_le_mul_of_nonneg_left (k.lack_le τ.fine h) b
  have : 𝒟.saturatedValue T B g I - 5 * B * γ ≤ 𝒟.hull T B g I := le_csInf ⟨_, I, ⟨h, le_rfl⟩, rfl⟩ <| Set.forall_mem_image.2 fun J m => by
    linarith [τ.lower h m.1 m.2, mul_le_mul_of_nonneg_left (k m.1 m.2) b]
  exact abs_le.2 ⟨by linarith, by linarith [τ.hull_le h le_rfl, mul_nonneg b (𝒟.kernel_nonneg g (Dir.one.by 1) I ⊤)]⟩

end IsTest

end Family

end FormsAsCovers.Summit.Products.Lat
