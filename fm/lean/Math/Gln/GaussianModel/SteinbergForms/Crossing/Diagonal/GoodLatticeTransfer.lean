import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LatticesToModuleNumbers

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Finset Filter Topology Lifting Degrees Nets Lin.Sub
open Lin.Map (image_le_iff)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α β : Type} [Finite α] [Finite β] {θ η δ x : ℝ}
set_option linter.unusedSectionVars false

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n W V N : ℕ} [NeZero n] {A : Nets κ n} {S : ι → A.Parts} {ν : Sides ι κ}

def Kept (ρ : A.B → K.Map α α) (N : ℕ) (X : (κ → ℕ) → K.Mod α) : Prop := ∀ d, ∀ s ∈ A.sec d, ∀ a, a + d ∈ window κ N → (ρ s).act (X a) ≤ X (a + d)

theorem window_left {a d : κ → ℕ} (h : a + d ∈ window κ N) : a ∈ window κ N := mem_Iic.2 (le_of_add_le_left (mem_Iic.1 h))

theorem window_add {a d : κ → ℕ} (h : a ∈ window κ V) (k : d ∈ window κ N) : a + d ∈ window κ (V + N) := mem_Iic.2 (add_le_add (mem_Iic.1 h) (mem_Iic.1 k))

theorem window_card {a : κ → ℕ} (h : a ∈ window κ V) (k) (I : Finset (Fin n)) : a + Pi.single k #I ∈ window κ (V + n) :=
  window_add h (mem_window.2 fun _ => by rw [Pi.single_apply]; split; exacts [card_finset_fin_le I, n.zero_le])

def cap (N : ℕ) (X : (κ → ℕ) → K.Mod α) (a : κ → ℕ) : K.Mod α := if a ∈ window κ N then X a else ⊤

theorem cap_eq {X : (κ → ℕ) → K.Mod α} {a} (h : a ∈ window κ N) : cap N X a = X a := ite_eq_left h

variable (S) in
def Shrinks (ρ : A.B → K.Map α α) : Prop := ∀ i, ∃ δ > 0, ∀ M, (ρ (S i).ϖ).act M ≤ twist δ M

theorem Shrinks.small {ρ : A.B →+* K.Map α α} (h : Shrinks S ρ) : (plainRep ρ).IsSmall S := ⟨fun i => (h i).imp fun _ k => ⟨k.1, by simpa using k.2⟩⟩

namespace Kept
variable {ρ : A.B → K.Map α α} {X Y : (κ → ℕ) → K.Mod α} (h : Kept ρ N X) (k : Kept ρ N Y)
include h

protected theorem twist (t) : Kept ρ N fun a => twist t (X a) := fun d s m a w => by grw [act_twist, h d s m a w]

omit h in
theorem stable {ρ : A.B →+* K.Map α α} (h : Kept ρ N X) : ((plainRep ρ).map sub).Stable (cap N X) := stable_plain fun d s m a => by
  by_cases w : a + d ∈ window κ N
  · rw [cap_eq w, cap_eq (window_left w)]; exact h d s m a w
  exact le_top.trans (ite_eq_right w).ge

include k

protected theorem sup : Kept ρ N fun a => X a ⊔ Y a := fun d s m a w => by grw [act_sup, h d s m a w, k d s m a w]

protected theorem inf : Kept ρ N fun a => X a ⊓ Y a := fun d s m a w => le_inf ((act_mono _ inf_le_left).trans (h d s m a w)) ((act_mono _ inf_le_right).trans (k d s m a w))

end Kept

abbrev Kept.mod {ρ : A.B →+* K.Map α α} {X} (h : Kept ρ N X) (p : 0 < θ) := (plainCut h.stable p.le).mod

variable (ι κ n W) in
theorem eventually_cuts : ∀ᶠ V in atTop, ∃ c ≥ 1, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {α : Type} [Finite α] {ρ : A.B →+* K.Map α α} {σ : A.B →+* SideOperator K}
    {X Y θ η} (h : Kept ρ (V + n) X) (k : Kept σ (V + n) Y) (p : 0 < θ) (φ : K.Map α Unit), Shrinks S ρ → Shrinks S σ → (∀ s x, φ (ρ s x) = σ s (φ x)) →
    (∀ a ∈ window κ (V + n), φ.act (X a) ≤ Y a ∧ Near (0, η) (Y a) (φ.act (X a)) ∧ freeRk (X a) ≤ freeRk (Y a) + η) →
    |A.defect V (h.mod p) - A.defect V (k.mod p)| ≤ c * (θ * η) ∧ |F (h.mod p).ranks - F (k.mod p).ranks| ≤ c * (A.defect V (k.mod p) + θ * η) := by
  obtain ⟨U, near⟩ := Functional.nearIso.{1} ι κ n W
  filter_upwards [eventually_ge_atTop U] with V l
  obtain ⟨c, one, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (#(window κ V) * (Fintype.card κ * (2 ^ n * 3)) : ℝ)).and
    ((eventually_ge_atTop (U : ℝ)).and (eventually_ge_atTop (U * (#(window κ U) * 3) : ℝ))))).exists
  refine ⟨c, one, fun {A S ν} F α _ ρ σ X Y θ η h k p φ s s' comm e => ?_⟩
  have le (a) : φ.act (cap (V + n) X a) ≤ cap (V + n) Y a := by unfold cap; split; exacts [(e a ‹_›).1, le_top]
  have u : (plainCut h.stable p.le).Sends (plainCut k.stable p.le) _ := (Rep.Commutes.map (R := plainRep ρ) (R' := plainRep σ) (φ := fun _ => φ) (X := ⊤)
    (fun _ _ s x _ _ => comm s x) sub).mono (fun _ => by simp) |>.sends le fun a => (act_twist ..).trans_le (twist_le_twist le_rfl (le a))
  have err {a} (m : a ∈ window κ (V + n)) : RamanujanBound.isoError (u.hom.app a) ≤ 3 * (θ * η) := by
    obtain ⟨l, n, r⟩ := e a m
    rw [isoError_eq_sub, u.rank_hom, Rep.Pair.len_mod, Rep.Pair.len_mod]
    change Diagonal.size θ (cap _ X a) + Diagonal.size θ (cap _ Y a) - 2 * len (φ.act (cap _ X a)) (twist θ (cap _ Y a)) ≤ _
    have o := n.out_le p.le
    rw [twist_zero, len_self] at o; rw [cap_eq m, cap_eq m]
    linarith only [o, size_eq (θ := θ) l, size_eq_mul p.le (X a), size_eq_mul p.le (Y a), mul_le_mul_of_nonneg_left r p.le]
  have pos : 0 ≤ θ * η := mul_nonneg p.le (e 0 (by simp)).2.1.pos.2
  constructor
  · simp only [Nets.defect, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a m => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
      (Mod.abs_homology_sub_le (A.isChain a i) u.hom).trans (sum_le_sum fun I _ => err (window_card m i I)))).trans ?_)
    grw [← c₁]; simp [mul_assoc]
  grw [near F u.hom (s.small.tors fun _ => le_rfl) (s'.small.tors fun _ => le_rfl), sum_le_card_nsmul _ _ _ fun a m =>
    err (mem_window.2 fun i => (mem_window.1 m i).trans (by omega)), show A.defect U _ ≤ _ from A.defect_mono _ l, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right c₃ pos, mul_le_mul_of_nonneg_right c₂ (A.defect_nonneg V (k.mod p))]

def Holds (F : Functional S ν W) (ρ : A.B →+* SideOperator K) (V : ℕ) (w z : (κ → ℕ) → K.Sub Unit) (x δ : ℝ) : Prop :=
  ∃ (X θ : _) (h : Kept ρ (V + n) X) (p : 0 < θ), (∀ a ∈ window κ (V + n), span (X a) = w a ∧ core (X a) = z a) ∧
    |θ * x - F (h.mod p).ranks| ≤ θ * δ ∧ A.defect V (h.mod p) ≤ θ * δ

def twice : SideOperator K →+* K.Map (Unit ⊕ Unit) (Unit ⊕ Unit) :=
  .mk' ⟨⟨fun u => u.prod u, by ext _ (_ | _) <;> simp⟩, fun _ _ => by ext _ (_ | _) <;> simp⟩ fun _ _ => by ext _ (_ | _) <;> simp

@[simp] theorem twice_eq (u : SideOperator K) : twice u = u.prod u := rfl

structure Iso (η : ℝ) (w z : K.Sub α) (w' z' : K.Sub Unit) (Θ : K.Sub (α ⊕ Unit)) : Prop where
  ge : z.prod z' ≤ Θ
  le : Θ ≤ w.prod w'
  onto : exc w' (Θ.map .snd) < η
  fn : exc (Θ.relImage ⊥) z' ≤ η
  count : exc w z ≤ exc w' z' + η

theorem Iso.ranks {w z w' z' : K.Sub Unit} {Θ} (h : Iso η w z w' z' Θ) :
    z ≤ w ∧ exc w (Θ.map .fst) < 3 * η ∧ rk Θ - rk (z.prod z') ≤ rk w - rk z + 3 * η ∧ rk Θ - rk (z.prod z') ≤ rk w' - rk z' + 3 * η := by
  have a : Θ.map .fst ≤ w := fun _ m => (mem_map_fst.1 m).elim fun _ r => (rel_prod.1 (h.le r)).1
  have b : z ≤ Θ.relPreimage ⊥ := fun _ m => mem_relPreimage.2 ⟨0, zero_mem _, h.ge (rel_prod.2 ⟨m, zero_mem _⟩)⟩
  have c : z ≤ w ∧ z' ≤ w' := ⟨fun _ m => (rel_prod.1 (h.le (h.ge (rel_prod.2 ⟨m, zero_mem _⟩)))).1, fun _ m => (rel_prod.1 (h.le (h.ge (rel_prod.2 ⟨zero_mem _, m⟩)))).2⟩
  have x := (Lin.Map.ofMat .fst).rk_exact Θ; have y := (Lin.Map.ofMat .snd).rk_exact Θ
  rw [show Θ ⊓ _ = .prod ⊥ (Θ.relImage ⊥) from rel_ext fun _ _ => by simp [Lin.Sub.ker]; grind] at x
  rw [show Θ ⊓ _ = .prod (Θ.relPreimage ⊥) ⊥ from rel_ext fun _ _ => by simp [Lin.Sub.ker]; grind] at y
  have k := h.count
  simp only [Lin.Map.image_ofMat, rk_prod, rk_bot, exc, sup_eq_left.2 c.1, sup_eq_left.2 c.2, sup_eq_left.2 a, c, true_and] at x y k ⊢
  and_intros <;> linarith [h.onto, h.fn, rk_le_rk_add_excess w' (Θ.map .snd), rk_le_rk_add_excess (Θ.relImage ⊥) z', rk_mono a, rk_mono b, exc_nonneg w' (Θ.map .snd)]

set_option maxHeartbeats 600000 in
variable (ι κ n W) in
theorem eventually_holds : ∀ᶠ V in atTop, ∃ c ≥ 1, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} {F : Functional S ν W} {ρ : A.B →+* SideOperator K} {w z w' z' : _ → K.Sub Unit} {Θ : _ → K.Sub _} {x δ},
    Shrinks S ρ → Shrinks S (twice.comp ρ) → Kept ρ (V + n) (lat <| w ·) → Kept ρ (V + n) (sub <| z ·) → Kept (twice.comp ρ) (V + n) (sub <| Θ ·) →
    (∀ a ∈ window κ (V + n), Iso δ (w a) (z a) (w' a) (z' a) (Θ a)) → Holds F ρ V w' z' x δ → Holds F ρ V w z x (c * δ) := by
  filter_upwards [eventually_cuts (K := K) ι κ n W] with V ⟨c, one, near⟩
  refine ⟨30 * c ^ 2, by nlinarith, fun {A S ν F ρ w z w' z' Θ x δ} s s' kw kz kΘ iso ⟨Y, θ, k, p, e, num, reg⟩ => ?_⟩
  let L (t a) := twist t (lat (w a)) ⊔ sub (z a)
  let G (t a) := sub (Θ a) ⊓ (L t a).prod (Y a)
  have spec (t) {a} (m : a ∈ window κ (V + n)) : span (G t a) = Θ a ∧ core (G t a) = (z a).prod (z' a) := by simp [G, L, e a m, (iso a m).ranks.1, (iso a m).le, (iso a m).ge]
  obtain ⟨t, onto⟩ := ((eventually_all_finset _).2 fun a m => eventually_twist (X := Y a) (Y := (sub (Θ a)).relImage (L 0 a)) (η := 3 * δ)
    (by rw [Hom.map_relImage, core_sub, (e a m).2]; exact fun _ h => mem_relImage.2 ⟨0, zero_mem _, (iso a m).ge (rel_prod.2 ⟨zero_mem _, h⟩)⟩) (by
    have : (Θ a).map .snd ≤ (Θ a).relImage (w a) := fun _ h => mem_relImage.2 ((mem_map_snd.1 h).imp fun _ r => ⟨(rel_prod.1 ((iso a m).le r)).1, r⟩)
    grw [Hom.map_relImage, span_sub, (e a m).1, ← show w a ≤ span (L 0 a) by simp [L], ← this]; linarith [(iso a m).onto, exc_nonneg (w' a) ((Θ a).map .snd)])).exists
  obtain ⟨u, total⟩ := ((eventually_all_finset _).2 fun a m => eventually_twist (X := lat (w a)) (Y := (G (-t) a).map .fst) (by simp)
    (by rw [Hom.map_map, (spec _ m).1, span_lat]; exact (iso a m).ranks.2.1)).exists
  have g : Kept (twice.comp ρ) (V + n) (G (-t)) := kΘ.inf fun d s m a l => (act_prod ..).trans_le (by gcongr; exacts [(kw.twist _).sup kz d s m a l, k d s m a l])
  have h : Kept ρ (V + n) fun a => twist u (lat (w a)) ⊔ (G (-t) a).map .fst := (kw.twist u).sup fun d s m a l => by
    grw [← g d s m a l]; simp only [← act_ofMat, ← act_comp]; exact le_of_eq (by congr 1; ext; simp)
  have x {a} (m : a ∈ window κ (V + n)) : letI X := twist u (lat (w a)) ⊔ (G (-t) a).map .fst; span X = w a ∧ core X = z a := by
    simp only [Hom.map_sup, Hom.map_map, spec _ m, span_twist, span_lat, sup_eq_left]
    exact ⟨by grw [(iso a m).le]; simp, by simp⟩
  obtain ⟨a₁, a₂⟩ := near F (η := 3 * δ) g k p (.ofMat .snd) s' s (by simp) fun a m => by
    rw [act_ofMat, freeRk, freeRk, (spec _ m).1, (spec _ m).2, (e a m).1, (e a m).2]
    exact ⟨by dsimp only [G]; grw [inf_le_right]; simp, (((onto a m).twist (-t)).inf (Y a)).mono (by simp) fun y => by
      rw [Hom.map_relImage, twist_sub, show twist (-t) (L 0 a) = L (-t) a by simp [L]]
      simp only [G, mem_map_snd, rel_inf, rel_prod, Lin.Sub.mem_inf, mem_relImage]; exact fun ⟨m, x, k, r⟩ => ⟨x, r, k, m⟩, (iso a m).ranks.2.2.2⟩
  obtain ⟨b₁, b₂⟩ := near F (η := 3 * δ) g h p (.ofMat .fst) s' s (by simp) fun a m => by
    rw [act_ofMat, freeRk, freeRk, (spec _ m).1, (spec _ m).2, (x m).1, (x m).2]
    exact ⟨le_sup_right, (total a m).absorb le_rfl, (iso a m).ranks.2.2.1⟩
  refine ⟨_, θ, h, p, fun _ => x, ?_⟩
  have z := (A.defect_nonneg ..).trans reg
  generalize A.defect V (g.mod p) = d₁, A.defect V (k.mod p) = d₂, A.defect V (h.mod p) = d₃ at *
  rw [abs_le] at a₁ a₂ b₁ b₂ num ⊢
  have o {x y : ℝ} (h : x ≤ y) := mul_le_mul_of_nonneg_left h (zero_le_one.trans one)
  have y := le_mul_of_one_le_left z one
  and_intros <;> linarith only [a₁.2, b₁.1, a₂.1, a₂.2, b₂.1, b₂.2, num.1, num.2, reg, o reg, o a₁.2, o b₁.1, y, o y, z]

variable {F : Functional S ν W} {ρ : A.B →+* SideOperator K} {w z w' z' : (κ → ℕ) → K.Sub Unit}

theorem Holds.mono {y ε} (h : Holds F ρ V w z x δ) (l : δ + |y - x| ≤ ε) (e : ∀ a ∈ window κ (V + n), w a = w' a ∧ z a = z' a) : Holds F ρ V w' z' y ε := by
  obtain ⟨X, θ, k, p, s, a, b⟩ := h
  refine ⟨X, θ, k, p, fun a m => by simp [s a m, e a m], ?_, by grw [b, ← l, ← abs_nonneg, add_zero]⟩
  grw [abs_sub_le _ (θ * x), a, ← l, ← mul_sub, abs_mul, abs_of_pos p]; linarith

theorem Holds.times {U : Set Site} (h : Holds F ρ V w z x δ) (c : U.Countable) (o : ∀ s, (On U).HasMap (ρ s)) :
    ∃ U : Set Site, U.Countable ∧ ∀ m, On Uᶜ m → Holds F ρ V (w · ⊓ m) (z · ⊓ m) (rk m * x) (rk m * δ) := by
  obtain ⟨X, θ, k, p, s, a, b⟩ := h
  obtain ⟨T, t, l⟩ := exists_lies_family X
  replace l (a) : Lies (U ∪ T) (X a) := Lies.inr (l a); replace o (s) : (On (U ∪ T)).HasMap (ρ s) := On.inl (o s)
  refine ⟨_, c.union t, fun m q => ?_⟩
  have h : Kept ρ (V + n) (lat m • X ·) := fun d s e a w => by
    have := l (a + d); have := Lies.act (l a) (o s)
    rw [act_lat_smul q (o s) (l a)]; exact smul_le_right (k d s e a w)
  have lies (a) : Lies (U ∪ T) (cap (V + n) X a) := by unfold cap; split; exacts [l a, Class.top _]
  have st := stable_smul (R := plainRep ρ) q (fun _ => o _) lies k.stable
  have le (a) : lat m • cap (V + n) X a ≤ cap (V + n) (lat m • X ·) a := by unfold cap; split <;> simp
  have u := Rep.Pair.sends_one (P := plainCut st p.le) (Q := plainCut h.stable p.le) le fun a => twist_le_twist le_rfl (le a)
  have := u.isIso (fun a => by simp only [cap]; split <;> simp [-smul_eq_mul]) fun a => by simp only [cap]; split <;> simp
  have r := (Mod.ranks_congr (CategoryTheory.asIso u.hom)).symm.trans
    (ranks_smul (R := plainRep ρ) q (fun _ => o _) (P := plainCut k.stable p.le) (θ := θ) lies rfl rfl rfl)
  refine ⟨_, θ, h, p, fun a w => ?_, ?_, ?_⟩
  · have := l a; rw [lat_smul]; simp [s a w]
  · grw [r, Functional.smul, mul_left_comm, ← mul_sub, abs_mul, a, abs_of_nonneg (rk_nonneg m), mul_left_comm]
  grw [defect_of_ranks r, b, mul_left_comm]; exact rk_nonneg m

end SteinbergForms.Crossing.Diagonal
