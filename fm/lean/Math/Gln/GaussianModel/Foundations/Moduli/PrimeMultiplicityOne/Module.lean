import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Defs
import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.JointEigenvalues
import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.SubquotientLimit

noncomputable section
namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Galois Equiv Sheaf Places MeasureTheory GaussianFoundations.Fibres
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) (v : L.Place) (J : L.Place → ℝ) (φ : Flow.line → ℝ)
  {ι : Type} [Finite ι] {A B : L.Sub ι}

abbrev van (k : ℕ) : (Fib v).Sub (Fin k) := val v (c.σ.van k J)

def part (k : ℕ) : (Fib v).Sub (Fin k) := val v (c.K k φ) ⊔ van c v J k

abbrev sections (B : L.Sub ι) (k : ℕ) : (Fib v).Sub (Fin k × ι) := val v (c.σ.Γ k (sheaf B))

def Spans (A B : L.Sub ι) : Prop := ∀ g : Perm Site, Disjoint (g '' c.σ.sites) c.σ.sites → Nearly (fun k => (part c v J φ k).left ι) fun k =>
  sections c v (perm g A) k ⊓ (part c v J φ k).left ι ⊔ (val v (perm g B)).right _ ⊔ (van c v J k).left ι

theorem on_van (k) : On c.σ.sites (van c v J k) := on_val v (c.σ.vanLaws.on ..)

theorem on_part (k) : On c.σ.sites (part c v J φ k) := Class.sup _ (on_val v (c.on_K ..)) (on_van ..)

variable {c J} (r : c.Regular J)
include r

theorem corank_van : ∀ᶠ k in atTop, corank (van c v J k) = ∫ v, J v :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J v)).mono fun k l => by simp [corank, c.σ.vanLaws.rk_eq r, l]

theorem submodule (o : Off c.σ B) : Tendsto (fun k => rk (sections c v B k ⊓ (part c v J φ k).left ι) - rk (sections c v B k ⊓ (van c v J k).left ι) -
    rk B * (rk (part c v J φ k) - rk (van c v J k))) atTop (𝓝 0) := by
  have E := enough_at o (c.place v)
  have f : Flat (sections c v B) (rk B) c.σ.sites (van c v J) := ⟨on_van c v J, ⟨∫ v, J v, fun k => by
    simp only [corank, Spec.rk_eq, c.σ.vanLaws.rk_eq r, Nat.card_fin]; linarith [le_max_left (k - ∫ v, J v) 0]⟩, fun ε p =>
      (corank_van v r).mono fun k e => by
        grw [defect, e, ← Lax.map_left, Spec.excess_spec_le, c.σ.vanLaws.excess_le_lenMod (Off.dom o) r, lenMod_sheaf r.nonneg o.2.1]; linarith⟩
  have t := (f.tendsto E).sub (((isFlat_K (x := c.place v) (fun _ _ _ _ => rfl) (c.graph φ) o).sup f E).tendsto E)
  refine (sub_zero (0 : ℝ) ▸ t).congr fun k => ?_
  simp only [defect_eq, corank, Pi.sup_apply, Curve.place_apply, part, Curve.K]; ring

theorem tendsto_sum (a : Off c.σ A) (b : Off c.σ B) :
    Tendsto (fun k => exc (sections c v A k ⊔ sections c v B k) ((van c v J k).left ι)) atTop (𝓝 (lenMod J (sheaf A ⊔ sheaf B))) := by
  have d := Class.sup _ (Off.dom a) (Off.dom b)
  have n k (F : L.Sheaf ι) := c.C.neutral (c.σ.const_Γ k F)
  have e k : exc (sections c v A k ⊔ sections c v B k) ((van c v J k).left ι) = exc (c.σ.Γ k (sheaf A) ⊔ c.σ.Γ k (sheaf B)) ((c.σ.van k J).left ι) := by
    rw [exc, ← val_sup v (n ..) (n ..), ← Lax.map_left, ← val_sup v (Class.sup _ (n ..) (n ..)) (Class.left _ (c.C.neutral (c.σ.vanLaws.const ..))),
      Spec.rk_eq, Spec.rk_eq, exc]
  have t (F : L.Sheaf ι) (d : ℝ) := (tendsto_H1 (bot_le (a := F))).comp (tendsto_atTop_add_const_right _ (-d) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((t (sheaf A ⊔ sheaf B) (∫ v, J v)).add (t (sheaf A ⊓ sheaf B) 0)).const_sub (lenMod J (sheaf A ⊔ sheaf B)))
    tendsto_const_nhds (fun k => ?_) fun k => ?_ <;> simp only [e, ← sub_eq_add_neg]
  · linarith [c.σ.vanLaws.lenMod_le d r k, c.σ.excess_sections_sup_le (k := k) (Off.dom a) (Off.dom b),
      excess_triangle₄ (c.σ.Γ k (sheaf A ⊔ sheaf B)) (c.σ.Γ k (sheaf A) ⊔ c.σ.Γ k (sheaf B)) ((c.σ.van k J).left ι)]
  · grw [c.σ.sup_Γ_le (Off.dom a) (Off.dom b), c.σ.vanLaws.excess_le_lenMod d r]

theorem tendsto_one (a : Off c.σ A) : Tendsto (fun k => exc (sections c v A k) ((van c v J k).left ι)) atTop (𝓝 (lenMod J (sheaf A))) := by
  simpa using tendsto_sum v r a a

theorem nearly_le (a : Off c.σ A) (b : Off c.σ B) (h : lenMod J (sheaf B ⊔ sheaf A) ≤ lenMod J (sheaf B)) :
    Nearly (sections c v A) fun k => sections c v B k ⊔ (van c v J k).left ι := by
  have t := (tendsto_sum v r b a).sub (tendsto_one v r b)
  rw [h.antisymm (lenMod_mono r.integrable le_sup_left), sub_self] at t
  exact t.congr fun k => by simp only [exc, sub_sub_sub_cancel_right]; congr 2; ac_rfl

theorem nearly_inf (a : Off c.σ A) (b : Off c.σ B) (h : ∀ᵐ v, J v ≠ 0 → val v (A ⊔ B) = val v A ⊔ val v B) :
    Nearly (fun k => (sections c v A k ⊔ (van c v J k).left ι) ⊓ (sections c v B k ⊔ (van c v J k).left ι))
      fun k => sections c v (A ⊓ B) k ⊔ (van c v J k).left ι := by
  have e : lenMod J (sheaf A ⊔ sheaf B) = rk (A ⊔ B) * ∫ v, J v := by
    refine le_antisymm (by simpa [a.2.1, b.2.1] using lenMod_le_rk r.integrable r.nonneg (sheaf A ⊔ sheaf B)) ?_
    rw [← integral_const_mul]; refine integral_mono_ae (r.integrable.const_mul _) (integrable_lenTo _ r.integrable) ?_
    filter_upwards [h, r.nonneg] with v h (n : 0 ≤ J v)
    by_cases z : J v = 0; · simp [z]
    grw [← le_lenTo _ v n, tail_le_share]; simp [share, a.2.1, b.2.1, ← h z, mul_comm]
  have i := Class.inf _ a b
  have t := (((tendsto_one v r a).add (tendsto_one v r b)).sub (tendsto_sum v r a b)).sub (tendsto_one v r i)
  rw [e, lenMod_sheaf r.nonneg a.2.1, lenMod_sheaf r.nonneg b.2.1, lenMod_sheaf r.nonneg i.2.1, ← add_mul, ← rk_sup_add_inf, add_mul,
    add_sub_cancel_left, sub_self] at t
  refine t.congr fun k => ?_
  have l {X} (x : Off c.σ X) (l : A ⊓ B ≤ X) := sup_le_sup_right ((val v).mono (c.σ.Γ_mono (k := k) (Off.dom i) (Off.dom x) (sheaf_mono x.2.1 l)))
    ((van c v J k).left ι)
  have s := rk_sup_add_inf (sections c v A k ⊔ (van c v J k).left ι) (sections c v B k ⊔ (van c v J k).left ι)
  rw [← sup_sup_distrib_right] at s
  rw [excess_of_ge₂ (le_inf (l a inf_le_left) (l b inf_le_right))]; simp only [exc]; linarith

variable (c J) in
structure IsEigenvalue {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding (Fib v) Ω) (y : c.Valued Ω) : Prop where
  const ⦃ι : Type⦄ [Finite ι] (C : L.Sub ι) : c.C C → j (val v C) = y C
  le {ι : Type} [Finite ι] {A B : L.Sub ι} : c.Alg A → Bdl A → c.Alg B → Bdl B → lenMod J (sheaf B ⊔ sheaf A) ≤ lenMod J (sheaf B) → y A ≤ y B
  inf {ι : Type} [Finite ι] {A B : L.Sub ι} : c.Alg A → Bdl A → c.Alg B → Bdl B →
    (∀ᵐ v, J v ≠ 0 → val v (A ⊔ B) = val v A ⊔ val v B) → y (A ⊓ B) = y A ⊓ y B
  spans {ι : Type} [Finite ι] {A B : L.Sub ι} : c.Alg A → Bdl A → On c.σ.sites A → On c.σ.sites B → rk A + rk B = Nat.card ι →
    Spans c v J φ A B → y A ⊔ j (val v B) = ⊤

omit r in
theorem exists_moves {R : Set Site} {e : Site ≃ {s // s ∉ R}} {s : Emb L L} (h : IsShift (fun t => (e t).1) s) (A B : L.Sub ι) :
    ∃ g, s A = perm g A ∧ s B = perm g B :=
  let ⟨_, n, a, b⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  (Site.exists_extend n h.injective.injOn).imp fun _ q => ⟨h.eq a q, h.eq b q⟩

theorem exists_eigenvalue (big : ¬Nearly (part c v J φ) (van c v J)) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding (Fib v) Ω) (y : c.Valued Ω), IsEigenvalue c v J φ j y := by
  classical
  obtain ⟨e⟩ : Nonempty (Site ≃ {s // s ∉ c.σ.sites}) :=
    Cardinal.eq.1 (Cardinal.mk_compl_of_infinite _ (c.σ.countable.le_aleph0.trans_lt (by simp))).symm
  have inj : Function.Injective fun t => (e t).1 := Subtype.val_injective.comp e.injective
  obtain ⟨s, h⟩ := exists_shift L inj; obtain ⟨s', h'⟩ := exists_shift (Fib v) inj
  obtain ⟨N, _, ⟨V⟩⟩ := exists_space e (on_van c v J) (on_part c v J φ) (fun _ => le_sup_right) big
  obtain ⟨i, ei⟩ := V.exists_fEmb (on_van c v J) (on_part c v J φ) h'
  have off {ι : Type} [Finite ι] {B : L.Sub ι} (b : (c.Alg ⊓ Bdl) B) : Off c.σ (s B) := by
    have o := off_shift h B
    obtain ⟨g, q, -⟩ := exists_moves h B B
    rw [q] at o ⊢; exact ⟨c.reg_of_alg (c.alg_perm.2 b.1), Invariant.bdl_perm g b.2, o⟩
  have const {ι : Type} [Finite ι] {C : L.Sub ι} (k : c.C C) : V.lim (sections c v (s C)) = i (val v C) := by
    obtain ⟨S, n, o⟩ := exists_on C; obtain ⟨g, q⟩ := Site.exists_extend n inj.injOn
    unfold sections
    simp only [ei, h'.eq (on_val v o) q, ← val_perm, ← h.eq o q, c.σ.Γ_const _ (h.eq o q ▸ c.const_perm.2 k) (off_shift h C), Lax.map_right]
  obtain ⟨y, ey⟩ : ∃ y : PPoint c.C.toClass (c.Alg ⊓ Bdl) N, ∀ {ι : Type} [Finite ι] (B : L.Sub ι), y B = V.lim (sections c v (s B)) := by
    refine ⟨⟨fun B => V.lim (sections c v (s B)), fun _ _ _ k => ⟨c.alg_of_const k, c.finiteHeight_of_const k⟩,
      fun b => (V.rk_eq (submodule v φ r (off b))).trans (s.rk_eq _), fun a b l => V.le_comap fun k => (val v).le_comap ?_, fun g B _ => ?_,
      fun f C k => ?_⟩, fun _ => rfl⟩
    · rw [← c.σ.Γ_comap _ _ (Off.dom (off b)), ← sheaf_comap _ (off b).2.1]
      exact c.σ.Γ_mono (Off.dom (off a)) (Off.dom (Class.comap _ (off b))) (sheaf_mono (Bdl.comap (off b).2.1) (s.le_comap l))
    · unfold sections
      simp only [← V.lim_perm, ← val_perm, shift_perm h, ← move_sheaf,
        c.σ.Γ_move _ _ fun _ m => g.extendDomain_apply_not_subtype e (not_not.2 m)]
    · rw [const k, const (Class.map _ k), val_map v f (c.C.neutral k), Hom.map_map]
  have inf {ι : Type} [Finite ι] {A B : L.Sub ι} (a : (c.Alg ⊓ Bdl) A) (b : (c.Alg ⊓ Bdl) B)
      (k : ∀ᵐ v, J v ≠ 0 → val v (A ⊔ B) = val v A ⊔ val v B) : y (A ⊓ B) = y A ⊓ y B := by
    refine (y.inf_le a b).antisymm ?_
    rw [ey, ey, ey, V.inf, Hom.map_inf]
    refine V.le ((nearly_inf v r (off a) (off b) (k.mono fun v k z => ?_)).mono (fun _ => inf_le_left) fun _ => le_rfl)
    obtain ⟨g, q, q'⟩ := exists_moves h A B
    rw [q, q', ← Hom.map_sup, val_perm, k z, Hom.map_sup, val_perm, val_perm]
  have m : IsModule y i := by
    refine ⟨fun g _ b => ⟨c.alg_perm.2 b.1, Invariant.bdl_perm g b.2⟩, fun a b k => ?_, fun {_ _ _ _ A X S} a o x => ?_⟩
    · rw [tens, inf (Class.left _ a) (Class.right _ b) (.of_forall fun v _ => by simp [val_left_sup_right v k]), y.map_left a, y.map_right b, tens]
    · rw [ey, ei, ← s.rk_eq, ← s'.rk_eq]
      refine V.le_rk_tens (on_van c v J) (on_part c v J φ) (fun k => On.indep (on_val v (c.σ.on_Γ (lies_sheaf (on_shift h o)))) (on_shift h' x)
        (.union_left (Set.disjoint_right.2 (Set.forall_mem_image.2 fun t _ => (e t).2)) ((Set.disjoint_image_iff inj).2 disjoint_compl_right)))
        (off_shift h' X) (submodule v φ r (off a))
  obtain ⟨Ω, _, _, j, x, rel⟩ := m.exists_point
  have dense : c.Alg ≤ (c.Alg ⊓ Bdl).closure := Class.closure_mono (P := c.Expr) fun _ _ _ k => ⟨c.alg_of_expr k, c.isBundle_of_expr k⟩
  refine ⟨Ω, _, ‹_›, j, x.restrict (fun _ _ _ => c.alg_of_const) le_rfl dense, fun _ _ C k => (((rel (y.le k)).1 _).1 ((ey C).trans (const k))).symm,
    fun {_ _ A B} a a' b b' l => ((rel ⟨a, a'⟩).2 _ ⟨b, b'⟩).1 ?_, fun a a' b b' k => ((rel ⟨a, a'⟩).2 _ ⟨b, b'⟩).2 (inf ⟨a, a'⟩ ⟨b, b'⟩ k),
    fun {ι _ A B} a a' o o' k sp => ((rel ⟨a, a'⟩).1 _).2 ?_⟩
  · obtain ⟨g, q, q'⟩ := exists_moves h A B
    rw [ey, ey]; refine V.le ((nearly_le v r (off ⟨a, a'⟩) (off ⟨b, b'⟩) ?_).mono (fun _ => inf_le_left) fun _ => le_rfl)
    rwa [q, q', ← move_sheaf, ← move_sheaf, ← Hom.map_sup, lenMod_move, lenMod_move]
  obtain ⟨g, q⟩ := Site.exists_extend c.σ.countable inj.injOn
  have top : y A ⊔ i (val v B) = ⊤ := by
    rw [← top_le_iff, ← i.map_top, ei, ei, ey, V.sup, h.eq o q, h'.eq (on_val v o') q, ← val_perm]
    exact V.le ((sp g (Set.disjoint_left.2 (Set.forall_mem_image.2 fun t m => q t m ▸ (e t).2))).mono (fun _ => inf_le_right) fun _ => le_rfl)
  have := rk_sup_add_inf (y A) (i (val v B))
  rw [top, y.rk_eq ⟨a, a'⟩, i.rk_eq, Spec.rk_eq, k] at this
  exact .of_eq (by simpa using this) top

end GaussianFoundations.Moduli.Once
