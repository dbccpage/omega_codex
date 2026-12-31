import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Tests
open Filter Sheaves Space
open MvPolynomial (X C)
variable {P Λ ι : Type} [PseudoMetricSpace Λ] [Fintype ι] {k : ℕ} {Y : Space P} {S V D F u v e : P → ℝ} {ζ : Poly P} {c : ℝ} {U U' : Set P}

namespace Space

variable (Y) in
def NearlyFlat (V : P → ℝ) (U : Set P) (u : P → ℝ) : Prop := ∃ v, Y.FlatOn U v ∧ ∃ c ≥ 0, ∀ p ∈ U, |u p - v p| ≤ c * V p

theorem NearlyFlat.mono (h : Y.NearlyFlat V U u) (l : U' ⊆ U) (e : U'.EqOn u v := by exact fun _ _ => rfl) : Y.NearlyFlat V U' v :=
  let ⟨v, f, c, q, b⟩ := h; ⟨v, f.mono l, c, q, fun p m => e m ▸ b p (l m)⟩


def slight (Y : Space P) (S V F : P → ℝ) : Ideal (Poly P) where
  carrier := {ζ | ∀ᶠ T : Sheaves P in Y.rich, Keeps T S V → ∀ c χ, T.IsTest (T.LiesOn S) c χ → T.Slight S V F (T.op ζ χ)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    filter_upwards with _ _ _ _ _ using by simpa using Slight.zero
  add_mem' a b := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [a, b] with _ a b k c χ t using by simpa using (a k c χ t).add (b k c χ t)
  smul_mem' ξ _ a := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [a] with _ h k c χ t
    rw [smul_eq_mul, mul_comm, op_mul]
    exact h k _ _ ((thick_liesOn S).exists_op t ξ).choose_spec

theorem mem_slight : ζ ∈ Y.slight S V F ↔ ∀ᶠ T in Y.rich, T.Keeps S V → ∀ c χ, T.IsTest (T.LiesOn S) c χ → T.Slight S V F (T.op ζ χ) := Set.mem_ofPred

theorem slight_of_null (s : S ∈ Y.Div) (f : F ∈ Y.Div) (h : ζ ∈ Y.null (S ⊓ F)) : ζ ∈ Y.slight S V F :=
  mem_slight.2 <| ((eventually_null h (inf_div s f)).and (eventually_inf s f)).mono fun _ h _ _ _ t =>
    Slight.zero.congr fun M a b => h.1 (t.mono fun _ m => m.mono fun _ _ => inf_le_left) (h.2 M a b)

theorem slight_of_below (s : S ∈ Y.Div) (f : F ∈ Y.Div) (d : u ∈ Y.Div) (q : 0 ≤ V) (l : ∀ p, |u p| ≤ c * V p) : X u ∈ Y.slight S V F := by
  have key (u) (d : u ∈ Y.Div) (l : ∀ p, |u p| ≤ c * V p) : X (u ⊔ 0) ∈ Y.slight S V F := mem_slight.2 <| (eventually_eff d).mono fun _ e k _ _ t =>
    k.slight_X t e (n := 2 * ⌈c⌉₊) fun p => by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil c) (q p)
      have : (u ⊔ 0) p ≤ |u p| := max_le (le_abs_self _) (abs_nonneg _)
      push_cast; linarith [l p]
  have : X u - (X (u ⊔ 0) - X (-u ⊔ 0)) ∈ Y.slight S V F := slight_of_null s f <| by
    rw [mem_null]; simp only [map_sub, mk_X]; rw [← cls_sub, sub_eq_zero]
    exact congrArg _ (posPart_sub_negPart u).symm
  simpa using add_mem this (sub_mem (key u d l) (key (-u) (neg_mem d) (by simpa using l)))

theorem IsLabel.slight {g : P → Λ} (h : Y.IsLabel e g) (s : S ∈ Y.Div) (f : F ∈ Y.Div) (hV : V ∈ Y.Div) (q : 0 ≤ V) (pos : 1 ≤ c)
    (l : ∀ p, 0 < F p → F p ≤ c * e p ∧ V p ≤ e p) (d : u ∈ Y.Div) (b : Below u e) (n : Y.NearlyFlat V {p | 0 < (S ⊓ F) p} u) (w : Weight Λ) :
    X (weigh g w u) ∈ Y.slight S V F := by
  obtain ⟨v', ⟨⟨v, cv, ev⟩, ⟨v₂, cv₂, ev₂⟩⟩, a, pa, n⟩ := n
  have := mem_div cv; have := h.div
  let x := (u - v) ⊓ a • (V ⊓ e) ⊔ -(a • (V ⊓ e))
  have dx : x ∈ Y.Div := by unfold x; divisor
  have bx (p) : |x p| ≤ a * min (V p) (e p) :=
    abs_le.2 ⟨le_sup_right, sup_le inf_le_right (neg_le_self (mul_nonneg pa (le_min (q p) (h.nonneg p))))⟩
  have b₁ : Below x e := ⟨a, pa, fun p => by grw [bx, min_le_right]⟩
  have b₂ : Below (u - x) e := let ⟨c, p, l⟩ := b; ⟨c + a, by positivity, fun p => by grw [Pi.sub_apply, abs_sub, l, bx, min_le_right, add_mul]⟩
  have eq (p) (m : 0 < (S ⊓ F) p) : (u - x) p = v' p := by
    have := abs_le.1 (n p m)
    simp [x, ← ev m, (l p (lt_inf_iff.1 m).2).2, this.1, this.2, -neg_le_sub_iff_le_add]
  have z : X (u - x) ∈ Y.null (S ⊓ F) :=
    cls_eq_zero.1 (cls_flat ⟨⟨v, cv, fun p m => (eq p m).trans (ev m)⟩, v₂, cv₂, fun p m => (congrArg _ (eq p m)).trans (ev₂ m)⟩)
  have y : X (weigh g w (u - x)) ∈ Y.null (S ⊓ F) := by
    refine null_of_le (D := S ⊓ F ⊓ e) (h.null (h.label_constant_weigh w (sub_mem d dx) b₂) (fun _ _ => inf_le_right) fun _ =>
      ⟨_, univ_mem, by simpa using Ideal.mul_mem_left _ _ (null_inf z)⟩) c fun p m => ?_
    rw [Pi.inf_apply _ e, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (le_mul_of_one_le_left m.le pos) (inf_le_right.trans (l p (lt_inf_iff.1 m).2).1)
  have sum : X (weigh g w u) - X (weigh g w x) ∈ Y.null (S ⊓ F) := by
    rw [mem_null, map_sub, mk_X, mk_X, ← cls_sub (h.weigh_div w d b) (h.weigh_div w dx b₁), cls_eq_zero]
    convert y using 2; ext; simp [weigh, mul_sub]
  obtain ⟨K, cK, mK⟩ := h.compact
  obtain ⟨m, hm⟩ := cK.exists_bound_of_continuousOn (f := w) w.continuous.continuousOn
  simpa using add_mem (slight_of_null s f sum) <| slight_of_below (c := |m| * a) s f (h.weigh_div w dx b₁) q fun p => by
    have : 0 ≤ V p := q p
    obtain z | z := (h.nonneg p).eq_or_lt
    · simpa [weigh, show x p = 0 by simpa [← z, this] using bx p] using by positivity
    · grw [weigh, abs_mul, bx, min_le_left, show |w (g p)| ≤ |m| from (hm _ (mK p z)).trans (le_abs_self m), mul_assoc]

theorem slight_split (u : ι → P → ℝ) (hu : ∀ i, u i ∈ Y.Div) (d : D ∈ Y.Div) (Φ : ∀ T : Sheaves P, (T.Ob → ℝ) → Prop)
    (add : ∀ T t, Φ T t → T.Keeps S V ∧ T.Additive (T.LiesOn S) t)
    (h : ∀ F ∈ Y.Div, F ≤ D → (∀ i, (∀ p, 0 < F p → u i p < 2 * D p) ∨ ∀ p, 0 < F p → D p < u i p) → ∀ᶠ T in Y.rich, ∀ t, Φ T t → T.Slight S V F t) :
    ∀ᶠ T in Y.rich, ∀ t, Φ T t → T.Slight S V D t := by
  classical
  suffices ∀ s : Finset ι, ∀ F ∈ Y.Div, F ≤ D → (∀ i ∉ s, (∀ p, 0 < F p → u i p < 2 * D p) ∨ ∀ p, 0 < F p → D p < u i p) →
    ∀ᶠ T in Y.rich, ∀ t, Φ T t → T.Slight S V F t from this .univ D d le_rfl (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact fun F f l k => h F f l fun i => k i (by simp)
  | insert i s _ ih =>
    intro F f l k
    have key (G) (g : G ∈ Y.Div) (c : (∀ p, 0 < G p → u i p < 2 * D p) ∨ ∀ p, 0 < G p → D p < u i p) :=
      (eventually_eff (inf_div f g)).and <| ih (F ⊓ G) (inf_div f g) (inf_le_left.trans l) fun j n => by
        obtain rfl | e := eq_or_ne j i
        · exact c.imp (fun h p m => h p (lt_inf_iff.1 m).2) fun h p m => h p (lt_inf_iff.1 m).2
        · exact (k j (by simp [e, n])).imp (fun h p m => h p (lt_inf_iff.1 m).1) fun h p m => h p (lt_inf_iff.1 m).1
    filter_upwards [key ((2 : ℝ) • D - u i) (by divisor) (.inl fun _ => sub_pos.1), key (u i - D) (by divisor) (.inr fun _ => sub_pos.1)] with T a b t m
    have up {G} (h : T.Slight S V G t) : T.Slight S V (G ⊔ 0) t := h.of_le 1 zero_le_one fun p q => by simp at q; simp [q.le]
    exact ((add T t m).1.add a.1 b.1 (add T t m).2 (up (a.2 t m)) (up (b.2 t m))).of_le 1 zero_le_one fun p q => by
      have : F p ≤ D p := l p
      simp only [Pi.add_apply, Pi.sup_apply, Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; grind

end Space

theorem geom_mul_left {R : Type*} [CommRing R] (k : ℕ) (r a b : R) : geom k (r * a) (r * b) = r ^ (k - 1) * geom k a b := by
  simp only [geom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l m => ?_
  rw [← pow_mul_pow_sub r (show l ≤ k - 1 by grind)]; ring

structure Cancels {κ : Type} (π : ι → Patch Y k Λ) (w : ι → Weight Λ) (r : ι → ℝ) (S V D : P → ℝ) (c : ℝ) (g : ι → κ → P → ℝ) : Prop where
  one_le : 1 ≤ c
  ne (α) : r α ≠ 0
  div (α x) : g α x ∈ Y.Div
  below (α x p) : g α x p ≤ (π α).e p
  cover (α p) : 0 < (π α).e p → w α ((π α).label p) ≠ 0 → ∃ x, g α x p = (π α).e p
  main (α p) : 0 < S p → 0 < D p → 0 < (π α).e p → w α ((π α).label p) ≠ 0 → D p ≤ c * ((π α).e p + (π α).main p)
  le (α β y p) : 0 < S p → 0 < D p → c * V p < g β y p → 0 < (π α).e p → w α ((π α).label p) ≠ 0 → g β y p ≤ c * (π α).e p
  sum (β y p) : 0 < S p → 0 < D p → c * V p < g β y p → ∑ α with 0 < (π α).e p, r α ^ (k - 1) * w α ((π α).label p) = 0
  left (α β x y i j) : Y.NearlyFlat V {p | 0 < S p ∧ 0 < D p ∧ c * V p < g α x p ∧ c * V p < g β y p ∧ (π α).a i p < (π α).e p ∧ (π β).a j p < (π β).e p}
    ((π α).a i - (r α / r β) • (π β).a j)
  right (α β x y i j) : Y.NearlyFlat V {p | 0 < S p ∧ 0 < D p ∧ c * V p < g α x p ∧ c * V p < g β y p ∧ (π α).b i p < (π α).e p ∧ (π β).b j p < (π β).e p}
    ((π α).b i - (r α / r β) • (π β).b j)

theorem Cancels.slight {κ : Type} [Fintype κ] {π : ι → Patch Y k Λ} {w r} {g : ι → κ → P → ℝ} (h : Cancels π w r S V D c g)
    (s : S ∈ Y.Div) (hV : V ∈ Y.Div) (q : 0 ≤ V) (d : D ∈ Y.Div) :
    ∀ᶠ T in Y.rich, T.Keeps S V → ∀ a b χ (t : ι → T.Ob → ℝ), T.IsTest (T.LiesOn S) a χ → (∀ α, (π α).IsFar T (w α) S χ (t α)) →
      T.IsTest (T.LiesOn S) b (∑ α, t α) → T.Slight S V D (∑ α, t α) := by
  classical
  have c₁ := h.one_le
  have de (α) := (π α).isLabel.div
  refine (slight_split (S := S) (V := V) (ι := Unit ⊕ (ι × κ ⊕ ι × κ) ⊕ (ι × Fin k ⊕ ι × Fin k))
    (Sum.elim (fun _ => (32 * c ^ 3) • V) (Sum.elim (Sum.elim (fun x => (4 * c) • g x.1 x.2) fun x => (8 * c ^ 2) • g x.1 x.2)
      (Sum.elim (fun x => (32 * c ^ 2) • (π x.1).a x.2) fun x => (32 * c ^ 2) • (π x.1).b x.2))) ?_ d
    (fun T s => T.Keeps S V ∧ (∃ b, T.IsTest (T.LiesOn S) b s) ∧ ∃ (a χ : _) (t : ι → _), T.IsTest (T.LiesOn S) a χ ∧
      (∀ α, (π α).IsFar T (w α) S χ (t α)) ∧ ∑ α, t α = s) (fun _ _ h => ⟨h.1, h.2.1.choose_spec.1⟩) fun F f l sp => ?_).mono
    fun T h k a b χ t x y z => h _ ⟨k, ⟨b, z⟩, a, χ, t, x, y, rfl⟩
  · rintro (_ | (_ | _) | _ | _) <;> refine Y.Div.smul_mem _ ?_
    exacts [hV, h.div _ _, h.div _ _, (π _).left.div _, (π _).right.div _]
  have pD {p} (m : 0 < F p) : 0 < D p := m.trans_le (l p)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Pi.smul_apply, smul_eq_mul, forall_const] at sp
  obtain ⟨sV | sV, ⟨s₁, s₂⟩, sa, sb⟩ := sp
  swap
  · exact .of_forall fun T t ⟨k, ⟨_, b⟩, _⟩ => (k.slight_self b).of_le (32 * c ^ 3) (by positivity) fun p m => (l p).trans (sV p m).le
  have van (α) (b : ∀ x p, 0 < F p → 4 * c * g α x p < 2 * D p) :
      ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn S) a χ → (π α).IsFar T (w α) S χ t → ∀ M, T.LiesOn S M → T.LiesOn F M → t M = 0 := by
    filter_upwards [eventually_inf s f, (π α).vanishes (w := w α) (c := 2 * c) s (inf_div s f) (by positivity) fun p m x y => by
      have m := lt_inf_iff.1 m
      have : (S ⊓ F) p ≤ D p := inf_le_right.trans (l p)
      obtain ⟨z, e⟩ := h.cover α p x y
      linarith [h.main α p m.1 (pD m.2) x y, e ▸ b z p m.2]] with T i v a χ t x y M m n
    exact v a χ t (x.mono fun _ m => m.mono fun _ _ => inf_le_left) y M m (i M m n)
  obtain n | ⟨β, hβ⟩ := forall_or_exists_not fun α => ∀ x p, 0 < F p → 4 * c * g α x p < 2 * D p
  · filter_upwards [eventually_all.2 fun α => van α (n α)] with T v _ ⟨_, _, a, χ, t, x, y, e⟩
    exact Slight.zero.congr fun M m n => by simp [← e, v _ a χ _ x (y _) M m n]
  obtain ⟨y, hβ⟩ := not_forall.1 hβ
  replace hβ := (s₁ β y).resolve_left hβ
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, ∀ α, α ∈ I ↔ ∃ x, ∀ p, 0 < F p → D p < 8 * c ^ 2 * g α x p := (Set.toFinite _).exists_finset
  have : Nonempty κ := ⟨y⟩
  choose! z big using fun α => (hI α).1
  have out {α} (m : α ∉ I) (x) := (s₂ α x).resolve_right fun h => m ((hI α).2 ⟨x, h⟩)
  have up {x p} (n : 0 < F p) (l : D p < 4 * c * x) : 2 * (4 * c * x) ≤ 8 * c ^ 2 * x := by nlinarith [pD n]
  have mβ : β ∈ I := (hI β).2 ⟨y, fun p m => by linarith [up m (hβ p m), hβ p m, pD m]⟩
  have lt {p x y} (n : 0 < F p) (l : D p < 8 * c ^ 2 * y) (b : 32 * c ^ 2 * x < 2 * D p) : x < y :=
    lt_of_mul_lt_mul_left (a := 32 * c ^ 2) (by linarith [pD n]) (by positivity)
  have ltV {p y} (n : 0 < F p) (l : D p < 8 * c ^ 2 * y) : c * V p < y := lt n l (by linarith [sV p n])
  have lte {α} (m : α ∈ I) {p x} (n : 0 < F p) (b) : x < (π α).e p := (lt n (big α m p n) b).trans_le (h.below _ _ _)
  have ltβ {p} (n : 0 < F p) : c * V p < g β y p := ltV n (by linarith [up n (hβ p n), hβ p n, pD n])
  let mk := Ideal.Quotient.mk (Y.slight S V F)
  let φ : Y.Chow (S ⊓ F) →+* _ := Ideal.Quotient.factor fun _ => slight_of_null (V := V) s f
  have hφ (u) : mk (X u) = φ (Y.cls _ u) := rfl
  have hC (x) : mk (C x) = φ (algebraMap ℝ _ x) := rfl
  have frame (a : ι → Fin k → P → ℝ) (fr : ∀ α, Y.IsFrame (π α).e (a α))
      (sp : ∀ α i, (∀ p, 0 < F p → 32 * c ^ 2 * a α i p < 2 * D p) ∨ ∀ p, 0 < F p → D p < 32 * c ^ 2 * a α i p)
      (fl : ∀ α i j, Y.NearlyFlat V {p | 0 < S p ∧ 0 < D p ∧ c * V p < g α (z α) p ∧ c * V p < g β y p ∧ a α i p < (π α).e p ∧ a β j p < (π β).e p}
        (a α i - (r α / r β) • a β j)) : ∃ i : ι → Fin k, (∀ α p, 0 < F p → 32 * c ^ 2 * a α (i α) p < 2 * D p) ∧
      (∀ α ∈ I, mk (X (a α (i α))) = mk (C (r α / r β)) * mk (X (a β (i β)))) ∧
      ∑ α ∈ I, mk (C (r α / r β)) ^ (k - 2) * mk (X (weigh (π α).label (w α) (a α (i α)))) = 0 := by
    have ex (α) : ∃ i, ∀ p, 0 < F p → 32 * c ^ 2 * a α i p < 2 * D p := by
      by_cases! e : ∃ p, 0 < F p
      · obtain ⟨p, m⟩ := e
        exact ((fr α).zero p).imp fun i z => (sp α i).resolve_right fun h => (pD m).not_gt (by simpa [z] using h p m)
      · exact ⟨⟨0, by linarith [(π α).two_le]⟩, fun p m => absurd m (e p).not_gt⟩
    choose i hi using ex
    let x (α) := a β (i β) ⊓ (π α).e
    have dx (α) : x α ∈ Y.Div := inf_div ((fr β).div _) (de α)
    have px (α) : 0 ≤ x α := le_inf ((fr β).nonneg _) (π α).isLabel.nonneg
    have wx (α w) := (π α).isLabel.weigh_div w (dx α) (.of_le (px α) inf_le_right)
    have ex {α} (m : α ∈ I) {p} (n : 0 < F p) : x α p = a β (i β) p := inf_eq_left.2 (lte m n (hi β p n)).le
    have key {α} (m : α ∈ I) (w) : mk (X (weigh (π α).label w (a α (i α)))) = mk (C (r α / r β)) * mk (X (weigh (π α).label w (x α))) := by
      have := (π α).isLabel.slight (c := 8 * c ^ 2) (u := a α (i α) - (r α / r β) • x α) s f hV q (by nlinarith)
        (fun p n => ⟨by grw [← h.below α (z α), ← big α m p n]; exact l p,
          (le_mul_of_one_le_left (q p) c₁).trans ((ltV n (big α m p n)).le.trans (h.below _ _ _))⟩) (sub_mem ((fr α).div _) (Y.Div.smul_mem _ (dx α)))
        ⟨1 + |r α / r β|, by positivity, fun p => by
          grw [Pi.sub_apply, abs_sub, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ((fr α).nonneg _ p), abs_of_nonneg (px α p), (fr α).le,
            show x α p ≤ (π α).e p from inf_le_right, one_add_mul]⟩
        ((fl α (i α) (i β)).mono (fun p n => have n := lt_inf_iff.1 n
          ⟨n.1, pD n.2, ltV n.2 (big α m p n.2), ltβ n.2, lte m n.2 (hi α p n.2), lte mβ n.2 (hi β p n.2)⟩) fun p n => by
          simp [ex m (lt_inf_iff.1 n).2]) w
      rw [← sub_eq_zero, hφ, hφ, hC, ← map_mul, ← map_sub, ← cls_smul _ (wx α w),
        ← cls_sub ((π α).isLabel.weigh_div w ((fr α).div _) (.of_le ((fr α).nonneg _) ((fr α).le _))) (Y.Div.smul_mem _ (wx α w)), ← hφ,
        Ideal.Quotient.eq_zero_iff_mem]
      convert this using 2; ext; simp [weigh]; ring
    refine ⟨i, hi, fun α m => ?_, ?_⟩
    · have o (u) : weigh (π α).label 1 u = u := by ext; simp [weigh]
      simpa only [o, hφ, cls_congr (D := S ⊓ F) (fun p n => ex m (lt_inf_iff.1 n).2) (dx α) ((fr β).div _)] using key m 1
    have sum (J : Finset ι) : ∑ α ∈ J, mk (C (r α / r β)) ^ (k - 1) * mk (X (weigh (π α).label (w α) (x α))) =
        mk (X (∑ α ∈ J, (r α / r β) ^ (k - 1) • weigh (π α).label (w α) (x α))) := by
      induction J using Finset.induction with
      | empty => simp [hφ]
      | insert α J n ih => rw [Finset.sum_insert n, Finset.sum_insert n, ih, hφ (_ + _), cls_add, cls_smul]; simp only [hφ, hC, map_add, map_mul, map_pow]
    rw [Finset.sum_congr rfl fun α m => by rw [key m, ← mul_assoc, ← pow_succ], show k - 2 + 1 = k - 1 by have := (π β).two_le; omega, sum, hφ,
      cls_congr (v := 0), cls_zero, map_zero]
    intro p n
    have n := lt_inf_iff.1 n
    rw [Pi.zero_apply, ← zero_div (r β ^ (k - 1)), Finset.sum_apply]
    suffices ∑ α ∈ I, r α ^ (k - 1) * w α ((π α).label p) = 0 by
      rw [← zero_mul (a β (i β) p), ← this, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun α m => by simp [weigh, ex m n.2, div_pow]; ring
    rw [← h.sum β y p n.1 (pD n.2) (ltβ n.2)]
    refine Finset.sum_subset (fun α m => by simpa using lte (x := 0) m n.2 (by linarith [pD n.2])) fun α e m => ?_
    by_contra z
    replace e : 0 < (π α).e p := by simpa using e
    have := h.le α β y p n.1 (pD n.2) (ltβ n.2) e (right_ne_zero_of_mul z)
    obtain ⟨x, e⟩ := h.cover α p e (right_ne_zero_of_mul z)
    nlinarith [e ▸ out m x p n.2, hβ p n.2]
  obtain ⟨i, hi, ea, za⟩ := frame _ (fun α => (π α).left) sa fun α => h.left α β _ _
  obtain ⟨j, hj, eb, zb⟩ := frame _ (fun α => (π α).right) sb fun α => h.right α β _ _
  have null : ∑ α ∈ I, (π α).form (w α) (i α) (j α) ∈ Y.slight S V F := by
    have := congrArg₂ (fun x y => x * geom (k - 1) (mk (X ((π β).a (i β)))) (-mk (X ((π β).b (j β)))) - y * (-mk (X ((π β).b (j β)))) ^ (k - 2)) za zb
    simp only [zero_mul, sub_self, Finset.sum_mul, ← Finset.sum_sub_distrib] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← this]
    refine Finset.sum_congr rfl fun α m => ?_
    have g (u v) : mk (geom (k - 1) u v) = geom (k - 1) (mk u) (mk v) := by simp [geom]
    change mk _ = _
    rw [Patch.form, map_sub, map_mul, map_mul, g, map_pow, map_neg, ea α m, eb α m,
      show ∀ x y : Poly P, -(mk x * mk y) = mk x * -mk y from fun _ _ => by ring, geom_mul_left, mul_pow, Nat.sub_sub]
    ring
  filter_upwards [mem_slight.1 null, (eventually_all_finset Iᶜ).2 fun α m => van α fun x p n => not_le.1 fun l => by
      linarith [out (by simpa using m : α ∉ I) x p n, up (x := g α x p) n (by linarith [pD n]), pD n]]
    with T sl v _ ⟨kp, _, a, χ, t, x, y, e⟩
  refine (sl kp a χ x).congr fun M m n => ?_
  rw [← e, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_subset I.subset_univ fun α _ o => v α (by simpa using o) a χ _ x (y α) M m n]
  refine Finset.sum_congr rfl fun α o => (y α).cycle m (n.of_le (32 * c ^ 2) fun p n => ?_)
  change F p ≤ _ * ((π α).e p - max _ _)
  obtain e | e := max_choice ((π α).a (i α) p) ((π α).b (j α) p) <;> rw [e] <;> 
    linarith [big α o p n, mul_le_mul_of_nonneg_left (h.below α (z α) p) (sq_nonneg c), hi α p n, hj α p n, pD n, show F p ≤ D p from l p]

end FormsAsCovers.Tests
