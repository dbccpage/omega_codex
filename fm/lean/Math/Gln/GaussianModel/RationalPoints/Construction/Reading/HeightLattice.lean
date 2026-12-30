import Gln.GaussianModel.Foundations.Flag.Defs
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Set
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]
attribute [local instance] RankLattice.isModular

structure Scale (P : α → Prop) (h : α → ℝ) (G : ℝ → α) : Prop where
  lat : Flag.IsLat P
  modular {a b} : P a → P b → h (a ⊔ b) + h (a ⊓ b) = h a + h b
  le {a b} : P a → P b → a ≤ b → h a ≤ h b
  mem (s) : P (G s)
  mono : Monotone G
  bot {s} : s < 0 → G s = ⊥
  right (s) : Tendsto G (𝓝[>] s) (𝓝 (G s))
  top : Tendsto G atTop (𝓝 ⊤)
  thin {t s a} : t ≤ s → P a → G t ≤ a → a ≤ G s → t * (rk a - rk (G t)) ≤ h a - h (G t) ∧ h a - h (G t) ≤ s * (rk a - rk (G t))

def Split (P : α → Prop) (G : ℝ → α) : Prop := ∀ s, ∃ c, P c ∧ IsCompl (G s) c

namespace Scale
variable {P : α → Prop} {h : α → ℝ} {G G' : ℝ → α} {a b c : α} {s t : ℝ} (g : Scale P h G)
include g

theorem step (p : P a) (l : t ≤ s) : t * (rk (a ⊓ G s) - rk (a ⊓ G t)) ≤ h (a ⊓ G s) - h (a ⊓ G t) ∧
    h (a ⊓ G s) - h (a ⊓ G t) ≤ s * (rk (a ⊓ G s) - rk (a ⊓ G t)) := by
  have q := g.lat.inf p (g.mem s)
  have := g.thin l (g.lat.sup q (g.mem t)) le_sup_right (sup_le inf_le_right (g.mono l))
  rwa [eq_sub_of_add_eq (g.modular q (g.mem t)), eq_sub_of_add_eq (rk_sup_add_inf (a ⊓ G s) (G t)), inf_assoc, inf_eq_right.2 (g.mono l),
    sub_right_comm, add_sub_cancel_right, sub_right_comm, add_sub_cancel_right] at this

omit g in
private theorem rk_step (l : a ≤ b) {x y : α} (m : x ≤ y) : rk (a ⊓ y) - rk (a ⊓ x) ≤ rk (b ⊓ y) - rk (b ⊓ x) := by
  simpa only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 m] using excess_mono₃ (inf_le_inf_right y l) (le_refl x)

theorem upper (p : P a) (q : P b) (l : a ≤ b) (u : b ≤ G s) : h b - h a ≤ s * (rk b - rk a) := by
  have := HarderNarasimhanLattice.le_of_increments (f := fun t => h (b ⊓ G t) - h (a ⊓ G t) - s * (rk (b ⊓ G t) - rk (a ⊓ G t))) (m := fun t => rk (a ⊓ G t))
    (min_le_left s (-1)) fun t r _ m n => by
      linarith [(g.step p m).1, (g.step q m).2, mul_nonneg (sub_nonneg.2 n) (sub_nonneg.2 (rk_step l (g.mono m)))]
  simpa [g.bot (s := min s (-1)) (by simp), u, l.trans u] using this

theorem lower (p : P a) (q : P b) (l : a ≤ b) (u : b ⊓ G s ≤ a) : s * (rk b - rk a) ≤ h b - h a := by
  have c : Continuous fun x => s * (rk (b ⊓ x) - rk (a ⊓ x)) := by fun_prop
  refine le_of_tendsto (by simpa using (c.tendsto ⊤).comp g.top) ((eventually_ge_atTop s).mono fun T n => ?_)
  have := HarderNarasimhanLattice.le_of_increments (f := fun t => s * (rk (b ⊓ G t) - rk (a ⊓ G t)) - (h (b ⊓ G t) - h (a ⊓ G t))) (m := fun t => rk (a ⊓ G t)) n
    fun t r n m _ => by linarith [(g.step p m).2, (g.step q m).1, mul_nonneg (sub_nonneg.2 n) (sub_nonneg.2 (rk_step l (g.mono m)))]
  have r := g.lat.inf q (g.mem T)
  have e := g.modular p r
  rw [← inf_assoc, inf_eq_left.2 l] at e
  simp only [le_antisymm (le_inf u inf_le_right) (inf_le_inf_right _ l)] at this
  dsimp; linarith [g.le (g.lat.sup p r) q (sup_le l inf_le_left)]

theorem le_of_lower (p : P a) (q : P b) (l : a ≤ b) (u : b ⊓ G s ≤ a) (e : h b - h a ≤ s * (rk b - rk a)) : rk b ≤ rk a := by
  have c : Continuous fun x => rk (a ⊔ b ⊓ x) := by fun_prop
  refine (ge_of_tendsto ((c.tendsto _).comp (g.right s)) (eventually_nhdsWithin_of_forall fun t (n : s < t) => ?_)).trans (by simp [u])
  have r := g.lat.sup p (g.lat.inf q (g.mem t))
  have m := sup_le l (inf_le_left (b := G t))
  dsimp; nlinarith [g.lower r q m le_sup_right, g.lower p r le_sup_left ((inf_le_inf_right _ m).trans u)]

theorem distrib (p : P a) (q : P b) (s) : a ⊓ G s ⊔ b ⊓ G s = (a ⊔ b) ⊓ G s := by
  have l : a ⊓ G s ⊔ b ⊓ G s ≤ (a ⊔ b) ⊓ G s := sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have key {f : α → ℝ} (m : ∀ {a b}, P a → P b → f (a ⊔ b) + f (a ⊓ b) = f a + f b) {x} (r : P x) (u : a ⊓ G s ≤ x) (v : x ≤ (a ⊔ b) ⊓ G s) :
      f ((x ⊔ a) ⊓ b) = f x + f a + f b - f (a ⊔ b) - f (a ⊓ G s) := by
    have i := m r p
    have j := m (g.lat.sup r p) q
    rw [show x ⊓ a = a ⊓ G s by order] at i; rw [show x ⊔ a ⊔ b = a ⊔ b by order] at j; linarith
  have x := g.lat.sup (g.lat.inf p (g.mem s)) (g.lat.inf q (g.mem s))
  have y := g.lat.inf (g.lat.sup p q) (g.mem s)
  have := g.le_of_lower (s := s) (g.lat.inf (g.lat.sup x p) q) (g.lat.inf (g.lat.sup y p) q) (by grw [l]) (by order)
  rw [key g.modular x le_sup_left l, key g.modular y (le_sup_left.trans l) le_rfl, key (fun _ _ => rk_sup_add_inf ..) x le_sup_left l,
    key (fun _ _ => rk_sup_add_inf ..) y (le_sup_left.trans l) le_rfl] at this
  exact eq_of_le_of_rk_le l (by linarith [this (by linarith [g.upper x y l inf_le_right])])

theorem central (q : P c) (i : IsCompl (G s) c) (p : P a) : a ⊓ G s ⊔ a ⊓ c = a := by
  have e := g.distrib p q s
  rw [i.symm.inf_eq_bot, sup_bot_eq] at e
  rw [inf_comm a c, ← sup_inf_assoc_of_le _ inf_le_left, inf_eq_right, e, inf_sup_assoc_of_le _ le_sup_right, i.sup_eq_top]; simp

theorem compl_unique (p : P a) (q : P b) (i : IsCompl (G s) a) (j : IsCompl (G s) b) : a = b :=
  le_antisymm (by simpa [i.symm.inf_eq_bot] using g.central q j p) (by simpa [j.symm.inf_eq_bot] using g.central p i q)

theorem unique (g' : Scale P h G') : G = G' := by
  have key {G G'} (g : Scale P h G) (g' : Scale P h G') s : G s ≤ G' s := inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <|
    have p := g.lat.inf (g.mem s) (g'.mem s)
    g'.le_of_lower p (g.mem s) inf_le_left le_rfl (g.upper p (g.mem s) inf_le_left le_rfl)
  exact le_antisymm (key g g') (key g' g)

theorem smul {h' : α → ℝ} (pos : 0 < t) (e : ∀ a, P a → h a = t * h' a) : Scale P h' fun s => G (t * s) where
  lat := g.lat
  modular p q := by simpa [e, p, q, g.lat.sup p q, g.lat.inf p q, ← mul_add, pos.ne'] using g.modular p q
  le p q l := by simpa [e, p, q, pos] using g.le p q l
  mem _ := g.mem _
  mono _ _ l := g.mono (by gcongr)
  bot l := g.bot (mul_neg_of_pos_of_neg pos l)
  right _ := (g.right _).comp (TendstoNhdsWithinIoi.const_mul pos tendsto_id)
  top := g.top.comp (tendsto_id.const_mul_atTop pos)
  thin l p u v := by simpa [e, p, g.mem, ← mul_sub, mul_assoc, pos] using g.thin (by gcongr) p u v

theorem split_of_zero (z : h ⊤ = h ⊥) : Split P G := fun t => by
  obtain l | l := lt_or_ge t 0
  · exact ⟨⊤, g.lat.top, g.bot l ▸ isCompl_bot_top⟩
  rw [eq_of_le_of_rk_le le_top (g.le_of_lower (g.mem t) g.lat.top le_top inf_le_right (by rw [z]; nlinarith [g.le g.lat.bot (g.mem t) bot_le, rk_mono (le_top (a := G t))]))]
  exact ⟨⊥, g.lat.bot, isCompl_top_bot⟩

theorem le_of_top (l : ∀ᶠ n : ℕ in atTop, a ⊓ G (n * t - 1) ≤ b) (pos : 0 < t) : a ≤ b :=
  inf_top_eq a ▸ le_of_tendsto (tendsto_const_nhds.inf_nhds (g.top.comp (tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.atTop_mul_const pos)))) l

theorem le_of_thin (split : Split P G) (pos : 0 < t) (p : P a) (l : ∀ s c, P c → c ≤ a → c ≤ G (s + t) → Disjoint c (G s) → c ≤ b) : a ≤ b := by
  refine g.le_of_top (.of_forall fun n => ?_) pos
  induction n with
  | zero => simp [g.bot]
  | succ n ih =>
    obtain ⟨c, q, i⟩ := split (n * t - 1)
    have r := g.lat.inf p (g.mem (n * t - 1 + t))
    rw [show (n + 1 : ℕ) * t - 1 = n * t - 1 + t by push_cast; ring, ← g.central q i r]
    exact sup_le (by order) (l _ _ (g.lat.inf r q) (by order) (inf_le_left.trans inf_le_right) (i.1.symm.mono_left inf_le_right))

variable [CompleteSpace α]

theorem split_of_span (closed : IsClosed {a | P a}) (span : ∀ s t, s < t → ∀ c, (∀ a, P a → Disjoint a (G s) → a ≤ c) → ⊤ ≤ G t ⊔ c) : Split P G := fun s => by
  let D := {a // P a ∧ a ⊓ G s = ⊥}
  let _ : SemilatticeSup D := Subtype.semilatticeSup fun a b p q => ⟨g.lat.sup p.1 q.1, by rw [← g.distrib p.1 q.1, p.2, q.2, sup_idem]⟩
  have : Nonempty D := ⟨⊥, g.lat.bot, by simp⟩
  have r : CauchySeq fun a : D => rk a.1 := (tendsto_atTop_ciSup (f := fun a : D => rk a.1) (fun _ _ l => rk_mono l) ⟨rk (⊤ : α), forall_mem_range.2 fun _ => rk_mono le_top⟩).cauchySeq
  obtain ⟨c, t⟩ := cauchySeq_tendsto_of_complete (u := fun a : D => a.1) <| Metric.cauchySeq_iff'.2 fun ε p =>
    (Metric.cauchySeq_iff'.1 r ε p).imp fun a k b l => by rw [dist_comm, dist_of_le l]; exact (le_abs_self _).trans_lt (k b l)
  have m := (closed.inter (isClosed_eq (f := (· ⊓ G s)) (by fun_prop) continuous_const)).mem_of_tendsto t (.of_forall Subtype.property)
  exact ⟨c, m.1, (disjoint_iff.2 m.2).symm, codisjoint_iff_le_sup.2 <| ge_of_tendsto ((g.right s).sup_nhds tendsto_const_nhds) <|
    eventually_nhdsWithin_of_forall fun _ l => span s _ l c fun a p d => ge_of_tendsto t (eventually_ge_atTop (α := D) ⟨a, p, d.eq_bot⟩)⟩

theorem split_add {h' h₁ h₂ G₁ G₂} (g' : Scale P h' G') (g₁ : Scale P h₁ G₁) (g₂ : Scale P h₂ G₂) (closed : IsClosed {a | P a}) (s₁ : Split P G₁) (s₂ : Split P G₂)
    (e : ∀ a, P a → h a + h' a = 2 * h₁ a + 2 * h₂ a) : Split P G := g.split_of_span closed fun s t l c max => by
  obtain ⟨δ, pos, rfl⟩ : ∃ δ > 0, t = s + 6 * δ := ⟨(t - s) / 6, by simpa, by ring⟩
  refine g₁.le_of_thin s₁ pos g.lat.top fun x a p _ u₁ d₁ => g₂.le_of_thin s₂ pos p fun y b q m u₂ d₂ => ?_
  have i := g.lat.inf q (g'.mem (2 * x + 2 * y - s - δ))
  have j := g.lat.inf i (g.mem s)
  have k := g.lat.sup (g.lat.inf q (g.mem (s + 6 * δ))) i
  have o := g.lat.bot
  have n := sup_le (inf_le_left (a := b) (b := G (s + 6 * δ))) (inf_le_left (b := G' (2 * x + 2 * y - s - δ)))
  refine (eq_of_le_of_rk_le n (le_of_mul_le_mul_left ?_ pos)).ge.trans <| sup_le_sup inf_le_right <| max _ i <|
    disjoint_iff.2 (eq_of_le_of_rk_le bot_le (le_of_mul_le_mul_left ?_ pos)).symm
  · linarith [g.lower k q n le_sup_left, g'.lower k q n le_sup_right, g₁.upper k q n (m.trans u₁), g₂.upper k q n u₂, e _ k, e _ q]
  · have n := (inf_le_left (b := G s)).trans (le_sup_right.trans n)
    linarith [g.upper o j bot_le inf_le_right, g'.upper o j bot_le (inf_le_left.trans inf_le_right), e _ o, e _ j,
      g₁.lower o j bot_le (d₁.mono_left (n.trans m)).le_bot, g₂.lower o j bot_le (d₂.mono_left n).le_bot]

end Scale
end GaussianFoundations.Points.Construction
