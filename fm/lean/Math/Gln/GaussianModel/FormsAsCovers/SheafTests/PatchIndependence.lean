import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Space Sheaves
open MvPolynomial (X C)
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P}

structure Atlas (Y : Space P) (k : ℕ) (Λ : Type) [PseudoMetricSpace Λ] (ι L : Type) where
  patch : ι → Patch Y k Λ
  point : ι → P → L
  core : ι → Set L
  le {i j p} : 0 < (patch j).e p → point j p ∈ core i → (patch j).e p ≤ (patch i).e p ∧ point i p = point j p
  left (i j r s) : X ((patch i).a r) - X ((patch j).a s) ∈
    Y.null ({p | point i p = point j p}.indicator (((patch i).e - (patch i).a r) ⊓ ((patch j).e - (patch j).a s)))
  right (i j r s) : X ((patch i).b r) - X ((patch j).b s) ∈
    Y.null ({p | point i p = point j p}.indicator (((patch i).e - (patch i).b r) ⊓ ((patch j).e - (patch j).b s)))

namespace Patch
variable (π : Patch Y k Λ) {w w' : Weight Λ}

theorem form_eq (h : ∀ p, 0 < π.e p → w (π.label p) = w' (π.label p)) : π.form w = π.form w' := by
  have e {u : P → ℝ} (a : ∀ p, 0 ≤ u p) (b : ∀ p, u p ≤ π.e p) : weigh π.label w u = weigh π.label w' u :=
    funext fun p => (a p).eq_or_lt.elim (fun z => by simp [weigh, ← z]) fun z => by simp [weigh, h p (z.trans_le (b p))]
  funext i j
  rw [form, form, e (π.left.nonneg i) (π.left.le i), e (π.right.nonneg j) (π.right.le j)]

theorem IsFar.congr {π : Patch Y k Λ} {T B χ t} (f : π.IsFar T w B χ t) (h : ∀ p, 0 < π.e p → w (π.label p) = w' (π.label p)) : π.IsFar T w' B χ t :=
  ⟨f.1, π.form_eq h ▸ f.cycle, f.3⟩

end Patch

namespace Atlas
variable (A : Atlas Y k Λ ι L) {f g : L → ℝ} {i j : ι} {B : P → ℝ} {c : ℝ}

def smooth : Subalgebra ℝ (L → ℝ) where
  carrier := {f | ∀ i, ∃ w : Weight Λ, ∀ p, 0 < (A.patch i).e p → w ((A.patch i).label p) = f (A.point i p)}
  add_mem' := by intro _ _ a b i; obtain ⟨⟨w, a⟩, w', b⟩ := And.intro (a i) (b i); exact ⟨w + w', by simp +contextual [a, b]⟩
  mul_mem' := by intro _ _ a b i; obtain ⟨⟨w, a⟩, w', b⟩ := And.intro (a i) (b i); exact ⟨w * w', by simp +contextual [a, b]⟩
  algebraMap_mem' := by intro r i; exact ⟨.const r, by simp⟩

def weight (i : ι) (f : L → ℝ) : Weight Λ := Classical.epsilon fun w => ∀ p, 0 < (A.patch i).e p → w ((A.patch i).label p) = f (A.point i p)

def Alone (j : ι) (f : L → ℝ) : Prop := ∀ i p, 0 < (A.patch i).e p → 0 < (A.patch j).e p → f (A.point i p) ≠ 0 → A.point i p = A.point j p

structure Admits (S : Set L) (B : P → ℝ) (c : ℝ) : Prop where
  div : B ∈ Y.Div
  nonneg : 0 ≤ B
  pos : 0 < c
  le (i : ι) (p : P) : 0 < (A.patch i).e p → A.point i p ∈ A.core i → A.point i p ∈ S → B p ≤ c * ((A.patch i).e p + (A.patch i).main p)

variable {A}

theorem weight_eq (s : f ∈ A.smooth) {p} (q : 0 < (A.patch i).e p) : A.weight i f ((A.patch i).label p) = f (A.point i p) :=
  Classical.epsilon_spec (s i) p q

theorem alone_of_core (h : f.support ⊆ A.core j) : A.Alone j f := fun _ _ q _ z => (A.le q (h z)).2.symm

theorem Admits.patch {S} (h : A.Admits S B c) (s : f ∈ A.smooth) (a : f.support ⊆ A.core i) (b : f.support ⊆ S) : (A.patch i).Admits (A.weight i f) B c :=
  ⟨h.1, h.2, h.3, fun p q z => by rw [weight_eq s q] at z; exact h.le i p q (a z) (b z)⟩

theorem form_congr (h : f ∈ A.smooth) (core : f.support ⊆ A.core i) (al : A.Alone j f) (r s r' s') :
    (A.patch i).form (A.weight i f) r s - (A.patch j).form (A.weight j f) r' s' ∈ Y.null ((A.patch i).piece r s ⊓ (A.patch j).piece r' s') := by
  set π := A.patch i
  set ρ := A.patch j
  set D := π.piece r s ⊓ ρ.piece r' s'
  have pos {p} (q : 0 < D p) : 0 < π.e p ∧ 0 < ρ.e p := (lt_min_iff.1 q).imp (·.trans_le (π.piece_le r s p)) (·.trans_le (ρ.piece_le r' s' p))
  have d {u} (x : u ∈ Y.Div) : u ⊓ π.e ∈ Y.Div := inf_div x π.isLabel.div
  have b {u : P → ℝ} (x : 0 ≤ u) : Below (u ⊓ π.e) π.e := .of_le (le_inf x π.isLabel.nonneg) inf_le_right
  have le {p} (q : 0 < D p) (z : f (A.point i p) ≠ 0) : ρ.e p ≤ π.e p ∧ A.point i p = A.point j p :=
    A.le (pos q).2 (al i p (pos q).1 (pos q).2 z ▸ core z)
  have move {u} (x : u ∈ Y.Div) (y : 0 ≤ u) (l : u ≤ ρ.e) : Y.cls D (weigh ρ.label (A.weight j f) u) = Y.cls D (weigh π.label (A.weight i f) (u ⊓ π.e)) := by
    refine cls_congr (fun p q => ?_) (ρ.isLabel.weigh_div _ x (.of_le y l)) (π.isLabel.weigh_div _ (d x) (b y))
    rw [weigh, weigh, weight_eq h (pos q).1, weight_eq h (pos q).2]
    by_cases z : f (A.point i p) = 0
    · rw [z, show f (A.point j p) = 0 from by_contra fun n => n ((A.le (pos q).2 (core n)).2 ▸ z), zero_mul, zero_mul]
    · rw [(le q z).2, Pi.inf_apply, min_eq_left ((l p).trans (le q z).1)]
  have := π.isLabel.null (D := D) ((π.freezes_form (A.weight i f) r s).sub
    (((π.isLabel.label_constant_weigh (A.weight i f) (d (ρ.left.div r')) (b (ρ.left.nonneg r'))).mul (geom (k - 1) (X (ρ.a r')) (-X (ρ.b s')))).sub
      ((π.isLabel.label_constant_weigh (A.weight i f) (d (ρ.right.div s')) (b (ρ.right.nonneg s'))).mul ((-X (ρ.b s')) ^ (k - 2)))))
    (fun p _ => (min_le_left ..).trans (π.piece_le r s p)) fun x => by
      by_cases z : A.weight i f x = 0
      · exact ⟨_, univ_mem, by simp [z]⟩
      refine ⟨{y | A.weight i f y ≠ 0}, (A.weight i f).continuous.continuousAt.eventually_ne z, ?_⟩
      set F := (π.label ⁻¹' {y | A.weight i f y ≠ 0}).indicator D
      replace le {p} (q : 0 < F p) := have m := indicator_pos.1 q; le m.2 (weight_eq h (pos m.2).1 ▸ m.1)
      have e {u} (x : u ∈ Y.Div) (l : u ≤ ρ.e) : Y.cls F (u ⊓ π.e) = Y.cls F u := cls_congr (fun p q => min_eq_left ((l p).trans (le q).1)) (d x) x
      have fd {p} (q : 0 < F p) : F p = D p := Set.indicator_of_mem (indicator_pos.1 q).1 _
      have x := null_indicator (D := F) (A.left i j r r') fun p q =>
        ⟨(fd q).trans_le (min_le_min (sub_le_sub_left (le_max_left ..) _) (sub_le_sub_left (le_max_left ..) _)), (le q).2⟩
      have y := null_indicator (D := F) (A.right i j s s') fun p q =>
        ⟨(fd q).trans_le (min_le_min (sub_le_sub_left (le_max_right ..) _) (sub_le_sub_left (le_max_right ..) _)), (le q).2⟩
      simp only [Space.mem_null, Patch.theta, map_sub, map_mul, map_pow, map_geom, map_neg, mk_X, sub_eq_zero] at x y ⊢
      rw [e (ρ.left.div r') (ρ.left.le r'), e (ρ.right.div s') (ρ.right.le s'), show Y.cls F (π.a r) = Y.cls F (ρ.a r') from x,
        show Y.cls F (π.b s) = Y.cls F (ρ.b s') from y]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
      rw [geom_succ]; simp only [Nat.add_sub_cancel, Nat.add_one_sub_one]; ring
  simpa only [Space.mem_null, Patch.form, map_sub, map_mul, mk_X, move (ρ.left.div r') (ρ.left.nonneg r') (ρ.left.le r'),
    move (ρ.right.div s') (ρ.right.nonneg s') (ρ.right.le s')] using this

theorem cycle (h : f ∈ A.smooth) (core : f.support ⊆ A.core i) (al : A.Alone j f) (d : B ∈ Y.Div) (r s) :
    ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn B) a χ → (A.patch i).IsFar T (A.weight i f) B χ t →
      ∀ M, T.LiesOn B M → T.LiesOn ((A.patch j).piece r s) M → t M = T.op ((A.patch j).form (A.weight j f) r s) χ M := by
  set π := A.patch i
  set ρ := A.patch j
  have bd := inf_div d (ρ.piece_div r s)
  have ed := sub_mem ρ.isLabel.div π.isLabel.div
  have pos {p} (q : 0 < (ρ.e - π.e) p) : 0 < ρ.e p := (π.isLabel.nonneg p).trans_lt (sub_pos.1 q)
  have no {p} (q : 0 < (ρ.e - π.e) p) : ¬f (A.point j p) ≠ 0 := fun z => (A.le (pos q) (core z)).1.not_gt (sub_pos.1 q)
  filter_upwards [eventually_inf d (ρ.piece_div r s), eventually_cover _ bd (π.part_div bd 1) _ (π.exists_part _ 1),
    π.vanishes (w := A.weight i f) d ed le_rfl fun p q e z => by rw [weight_eq h e] at z; exact (no q (al i p e (pos q) z ▸ z)).elim,
    ρ.form_null (w := A.weight j f) (i := r) (j := s) (D := ρ.e - π.e) le_rfl (fun p q e z => (no q (weight_eq h e ▸ z)).elim) _ (inf_div bd ed)
      fun p _ => min_le_min_right _ (min_le_right ..),
    eventually_all.2 fun r' => eventually_all.2 fun s' => form_congr h core al r' s' r s _ (inf_div bd (π.piece_div r' s'))
      fun p _ => le_min (min_le_right ..) ((min_le_left ..).trans (min_le_right ..))] with T inf cov zero null same a χ t test far M x y
  have on {F} (N) (m : T.LiesOn (B ⊓ ρ.piece r s ⊓ F) N) : T.LiesOn B N := m.mono (by simp)
  refine sub_eq_zero.1 (cov _ ((far.1.sub ((thick_liesOn B).additive_op test.1 _)).mono fun _ m => m.mono (by simp)) ?_ M (inf M x y))
  rintro (_ | ⟨r', s'⟩) N m
  · have n : T.LiesOn (B ⊓ ρ.piece r s ⊓ (ρ.e - π.e)) N := m.mono fun p _ => min_le_min_left _ (by simp [Patch.part, ρ.piece_le r s p])
    simp [null (test.mono on) n, zero a χ t (test.mono fun _ m => m.mono (by simp)) far N (on N m) (n.mono fun p _ => min_le_right ..)]
  · simpa [far.cycle (on N m) (m.mono fun p _ => min_le_right ..)] using same r' s' (test.mono on) m

theorem isFar {S} (h : f ∈ A.smooth) (x : f.support ⊆ A.core i) (y : f.support ⊆ A.core j) (z : f.support ⊆ S) (b : A.Admits S B c) :
    ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn B) a χ → (A.patch i).IsFar T (A.weight i f) B χ t → (A.patch j).IsFar T (A.weight j f) B χ t := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  filter_upwards [eventually_all.2 fun r => eventually_all.2 (cycle h x (alone_of_core y) b.div r),
    (A.patch i).vanishes (w := A.weight i f) b.div ((A.patch j).part_div b.div n none) b.pos.le fun p _ q ne => by
      have := (b.patch h x z).le p q ne
      rw [weight_eq h q] at ne
      have := (A.le q (y ne)).1; dsimp [Patch.part]; nlinarith [b.pos]] with T cyc zero a χ t test far
  exact ⟨far.1, fun u v => cyc _ _ a χ t test far _ u v, n, fun M m => zero a χ t (test.mono fun _ m => m.mono (by simp)) far M
    (m.mono fun p _ => sub_le_self _ (mul_nonneg n.cast_nonneg ((A.patch j).isLabel.nonneg p))) m⟩

end Atlas
end FormsAsCovers.Tests
