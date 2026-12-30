import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests Space Sheaves Filter Finset
open MvPolynomial (X C supported)
variable {P ι κ : Type} {Y : Space P} {S B D F G : P → ℝ} {ζ : Poly P} {c : ℝ}

abbrev Rule (P : Type) := ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ

def degree : Poly P →ₗ[ℝ] Rule P where
  toFun ζ T χ := T.op ζ χ
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (Y S) in
def zero (F : P → ℝ) : Submodule ℝ (Rule P) where
  carrier := {t | ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn S) a χ → ∀ M, T.LiesOn (S ⊓ F) M → t T χ M = 0}
  zero_mem' := by simp
  add_mem' a b := (a.out.and b.out).mono fun _ h a χ t M m => by simp [h.1 a χ t M m, h.2 a χ t M m]
  smul_mem' _ _ a := a.out.mono fun _ h a χ t M m => by simp [h a χ t M m]

variable (Y S) in
def adds (F : P → ℝ) : Submodule ℝ (Rule P) where
  carrier := {t | ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn S) a χ → T.Additive (T.LiesOn (S ⊓ F)) (t T χ)}
  zero_mem' := by simp [Objects.Additive]
  add_mem' a b := (a.out.and b.out).mono fun _ h a χ t => (h.1 a χ t).add (h.2 a χ t)
  smul_mem' r _ a := a.out.mono fun _ h a χ t => (h a χ t).smul r

variable {t s : Rule P}

theorem mem_zero : t ∈ zero Y S F ↔ ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn S) a χ → ∀ M, T.LiesOn (S ⊓ F) M → t T χ M = 0 := Set.mem_ofPred

theorem mem_adds : t ∈ adds Y S F ↔ ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn S) a χ → T.Additive (T.LiesOn (S ⊓ F)) (t T χ) := Set.mem_ofPred

variable (S) in
def Within (F G : P → ℝ) : Prop := ∃ c ≥ (0 : ℝ), ∀ p, 0 < S p → 0 < F p → F p ≤ c * G p

theorem Within.of_le (l : F ≤ G) : Within S F G := ⟨1, zero_le_one, fun p _ _ => by simpa using l p⟩

theorem Within.liesOn (h : Within S F G) {T : Sheaves P} (M) (m : T.LiesOn (S ⊓ F) M) : T.LiesOn (S ⊓ G) M := by
  obtain ⟨c, _, l⟩ := h
  refine m.of_le (c + 1) fun p q => ?_
  obtain ⟨a, b⟩ := lt_inf_iff.1 q
  have := l p a b
  rw [Pi.inf_apply S G, mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min (by nlinarith) (by nlinarith)

theorem zero_mono (h : t ∈ zero Y S G) (l : Within S F G) : t ∈ zero Y S F :=
  mem_zero.2 <| (mem_zero.1 h).mono fun _ h a χ t M m => h a χ t M (l.liesOn M m)

theorem adds_mono (h : t ∈ adds Y S G) (l : Within S F G) : t ∈ adds Y S F := mem_adds.2 <| (mem_adds.1 h).mono fun _ h a χ t => (h a χ t).mono l.liesOn

theorem on_left {T : Sheaves P} (M) (m : T.LiesOn (S ⊓ F) M) : T.LiesOn S M := m.mono fun _ _ => inf_le_left

theorem on_right {T : Sheaves P} (M) (m : T.LiesOn (S ⊓ F) M) : T.LiesOn F M := m.mono fun _ _ => inf_le_right

theorem adds_all (h : t ∈ adds Y S S) : t ∈ adds Y S F := mem_adds.2 <| (mem_adds.1 h).mono fun _ h a χ t => (h a χ t).mono (by simpa using on_left)

theorem degree_adds : degree ζ ∈ adds Y S F := mem_adds.2 <| .of_forall fun _ _ _ t => ((thick_liesOn S).additive_op t.1 ζ).mono on_left

theorem degree_zero (s : S ∈ Y.Div) (f : F ∈ Y.Div) (h : ζ ∈ Y.null (S ⊓ F)) : degree ζ ∈ zero Y S F :=
  mem_zero.2 <| (eventually_null h (inf_div s f)).mono fun _ h _ _ t _ m => h (t.mono on_left) m

theorem zero_pi [Finite ι] [Fintype κ] [Nonempty κ] (s : S ∈ Y.Div) (d : D ∈ Y.Div) (a : t ∈ adds Y S D) (G : ι → κ → P → ℝ) (g : ∀ α x, G α x ∈ Y.Div)
    (cover : ∀ α p, 0 < D p → ∃ x, D p ≤ G α x p) (h : ∀ x : ι → κ, ∀ F ∈ Y.Div, F ≤ D → (∀ α, F ≤ G α (x α)) → t ∈ zero Y S F) : t ∈ zero Y S D := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ I : Finset ι, ∀ F ∈ Y.Div, F ≤ D → (∀ α ∉ I, ∃ x, F ≤ G α x) → t ∈ zero Y S F from this univ D d le_rfl (by simp)
  intro I
  induction I using Finset.induction with
  | empty => exact fun F f l k => h _ F f l fun α => (k α (by simp)).choose_spec
  | insert α I _ ih =>
    refine fun F f l k => mem_zero.2 ?_
    filter_upwards [mem_adds.1 (adds_mono a (.of_le l)),
      eventually_cover (G α) (inf_div s f) (g α) 1 fun p q => (cover α p (q.trans_le (inf_le_right.trans (l p)))).imp fun _ b => by
        rw [one_mul]; exact inf_le_right.trans ((l p).trans b),
      eventually_all.2 fun x => mem_zero.1 (ih (F ⊓ G α x) (inf_div f (g α x)) (inf_le_left.trans l) fun β n =>
        (eq_or_ne β α).elim (· ▸ ⟨x, inf_le_right⟩) fun e => (k β (by simp [e, n])).imp fun _ => inf_le_left.trans)] with T add cov z a χ t
    exact cov _ (add a χ t) fun x => by simpa only [inf_assoc] using z x a χ t

variable (Y S) in
def piecewise (B : P → ℝ) : Set (Rule P) := {t | t ∈ adds Y S B ∧ ∃ (κ : Type) (_ : Fintype κ) (F : κ → P → ℝ) (ζ : κ → Poly P),
  (∀ x, F x ∈ Y.Div ∧ ζ x ∈ supported ℝ Y.Div) ∧ (∀ x, t - degree (ζ x) ∈ zero Y S (F x)) ∧ ∀ p, 0 < (S ⊓ B) p → ∃ x, (S ⊓ B) p ≤ F x p}

theorem degree_piecewise (s : S ∈ Y.Div) (m : ζ ∈ supported ℝ Y.Div := by exact zero_mem _) : degree ζ ∈ piecewise Y S B :=
  ⟨degree_adds, Unit, inferInstance, fun _ => S, fun _ => ζ, fun _ => ⟨s, m⟩, by simp, by simp⟩

theorem add_piecewise (h : t ∈ piecewise Y S B) (k : s ∈ piecewise Y S B) : t + s ∈ piecewise Y S B := by
  obtain ⟨⟨a, κ, _, F, ζ, d, z, c⟩, a', κ', _, F', ζ', d', z', c'⟩ := And.intro h k
  refine ⟨add_mem a a', κ × κ', inferInstance, fun x => F x.1 ⊓ F' x.2, fun x => ζ x.1 + ζ' x.2, fun _ => ⟨inf_div (d _).1 (d' _).1, add_mem (d _).2 (d' _).2⟩, fun x => ?_,
    fun p q => let ⟨x, a⟩ := c p q; let ⟨y, b⟩ := c' p q; ⟨(x, y), le_inf a b⟩⟩
  rw [map_add, add_sub_add_comm]
  exact add_mem (zero_mono (z _) (.of_le inf_le_left)) (zero_mono (z' _) (.of_le inf_le_right))

theorem smul_piecewise (h : t ∈ piecewise Y S B) (r : ℝ) : r • t ∈ piecewise Y S B :=
  let ⟨a, κ, f, F, ζ, d, z, c⟩ := h
  ⟨Submodule.smul_mem _ r a, κ, f, F, r • ζ, fun x => ⟨(d x).1, Subalgebra.smul_mem _ (d x).2 r⟩, fun x => by simpa [smul_sub] using Submodule.smul_mem _ r (z x), c⟩

theorem sub_piecewise (h : t ∈ piecewise Y S B) (k : s ∈ piecewise Y S B) : t - s ∈ piecewise Y S B := by
  simpa [sub_eq_add_neg] using add_piecewise h (smul_piecewise k (-1))

theorem sum_piecewise (s : S ∈ Y.Div) {I : Finset ι} {t : ι → Rule P} (h : ∀ i, t i ∈ piecewise Y S B) : ∑ i ∈ I, t i ∈ piecewise Y S B :=
  I.sum_induction _ _ (fun _ _ => add_piecewise) (by simpa using degree_piecewise (ζ := 0) s) fun i _ => h i

theorem piecewise_all (h : t ∈ piecewise Y S S) : t ∈ piecewise Y S B :=
  let ⟨a, κ, f, F, ζ, d, z, c⟩ := h
  ⟨adds_all a, κ, f, F, ζ, d, z, fun p q => (c p (by simpa using (lt_inf_iff.1 q).1)).imp fun _ => le_trans (by simp)⟩

theorem zero_all (h : t ∈ zero Y S S) : t ∈ zero Y S F := mem_zero.2 <| (mem_zero.1 h).mono fun _ h a χ t M m => h a χ t M (by simpa using on_left M m)

theorem zero_adds (h : t ∈ zero Y S F) : t ∈ adds Y S F :=
  mem_adds.2 <| (mem_zero.1 h).mono fun _ h a χ t _ _ _ _ x y z => by simp [h a χ t, x, y, z]

theorem piecewise_congr (h : t ∈ piecewise Y S B) (k : s - t ∈ zero Y S S) : s ∈ piecewise Y S B :=
  let ⟨a, κ, f, F, ζ, d, z, c⟩ := h
  ⟨by simpa using add_mem (zero_adds (zero_all k)) a, κ, f, F, ζ, d, fun x => by simpa using add_mem (zero_all k) (z x), c⟩

theorem exists_glue [Fintype ι] (s : S ∈ Y.Div) (F : ι → P → ℝ) (t : ι → Rule P) (d : ∀ i, F i ∈ Y.Div) (h : ∀ i, t i ∈ piecewise Y S (F i))
    (e : ∀ i j, t i - t j ∈ zero Y S (F i ⊓ F j)) (one : 1 ≤ c) (cover : ∀ p, 0 < (S ⊓ B) p → ∃ i, (S ⊓ B) p ≤ c * F i p) :
    ∃ r ∈ piecewise Y S B, ∀ i, r - t i ∈ zero Y S (F i) := by
  let Φ (T : Sheaves P) (χ r : T.Ob → ℝ) := T.Additive (T.LiesOn (S ⊓ B)) r ∧ ∀ i M, T.LiesOn (S ⊓ F i) M → r M = t i T χ M
  replace cover (p) (q : 0 < (S ⊓ B) p) : ∃ i, (S ⊓ B) p ≤ c * (S ⊓ F i) p := (cover p q).imp fun i l => by
    rw [Pi.inf_apply S (F i), mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (inf_le_left.trans (le_mul_of_one_le_left (lt_inf_iff.1 q).1.le one)) l
  have key : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn S) a χ → Φ T χ (Classical.epsilon (Φ T χ)) := by
    filter_upwards [eventually_glue (F := fun i => S ⊓ F i ⊔ 0) univ (fun i => sup_div (inf_div s (d i)) (zero_mem _)) fun _ => le_sup_right,
      eventually_all.2 fun i => mem_adds.1 (h i).1, eventually_all.2 fun i => eventually_all.2 fun j => mem_zero.1 (e i j)] with T glue add e a χ k
    obtain ⟨r, add, e⟩ := glue (t · T χ) (fun i => by rw [liesOn_sup_zero]; exact add i a χ k) fun i j M m =>
      sub_eq_zero.1 (e i j a χ k M (m.mono fun p => by simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]; clear * -; grind))
    refine Classical.epsilon_spec ⟨r, add.mono fun M m => m.of_le c fun p q => ?_, fun i M m => e i (mem_univ i) M (by rwa [liesOn_sup_zero])⟩
    obtain ⟨i, l⟩ := cover p q
    exact l.trans (mul_le_mul_of_nonneg_left (le_sup_left.trans (single_le_sum (f := fun i => S ⊓ F i ⊔ 0) (fun _ _ => le_sup_right) (mem_univ i) p)) (by positivity))
  have eq (i) : (fun T χ => Classical.epsilon (Φ T χ) : Rule P) - t i ∈ zero Y S (F i) :=
    mem_zero.2 (key.mono fun _ h a χ k M m => sub_eq_zero.2 ((h a χ k).2 i M m))
  choose κ _ G ζ g z cov using fun i => (h i).2
  refine ⟨_, ⟨mem_adds.2 (key.mono fun _ h a χ k => (h a χ k).1), Σ i, κ i, inferInstance, fun x => c • (F x.1 ⊓ G x.1 x.2), fun x => ζ x.1 x.2,
    fun x => ⟨Y.Div.smul_mem _ (inf_div (d _) (g _ _).1), (g _ _).2⟩,
    fun x => zero_mono (G := F x.1 ⊓ G x.1 x.2) ?_ ⟨c, by positivity, fun _ _ _ => le_rfl⟩, fun p q => ?_⟩, eq⟩
  · simpa using add_mem (zero_mono (eq x.1) (.of_le inf_le_left)) (zero_mono (z x.1 x.2) (.of_le inf_le_right))
  obtain ⟨i, l⟩ := cover p q
  obtain ⟨x, b⟩ := cov i p (pos_of_mul_pos_right (q.trans_le l) (by positivity))
  exact ⟨⟨i, x⟩, l.trans (mul_le_mul_of_nonneg_left (le_inf inf_le_right b) (by positivity))⟩

theorem exists_glue_two (dS : S ∈ Y.Div) (dF : F ∈ Y.Div) (dG : G ∈ Y.Div) (h : t ∈ piecewise Y S F) (k : s ∈ piecewise Y S G) (e : t - s ∈ zero Y S (F ⊓ G))
    (cover : ∀ p, 0 < S p → B p ≤ F p ∨ B p ≤ G p) : ∃ r ∈ piecewise Y S B, r - t ∈ zero Y S F ∧ r - s ∈ zero Y S G :=
  (exists_glue dS (cond · F G) (cond · t s) (Bool.rec dG dF) (Bool.rec k h) (by
    rintro (_ | _) (_ | _); exacts [by simp, by simpa [inf_comm] using neg_mem e, e, by simp]) le_rfl fun p q => by
      simp only [one_mul]
      exact (cover p (lt_inf_iff.1 q).1).elim (⟨true, inf_le_right.trans ·⟩) (⟨false, inf_le_right.trans ·⟩)).imp fun _ h => ⟨h.1, h.2 true, h.2 false⟩

theorem piecewise_mono (h : t ∈ piecewise Y S B) (l : D ≤ B) : t ∈ piecewise Y S D :=
  let ⟨a, κ, f, F, ζ, d, z, c⟩ := h
  have b := inf_le_inf_left S l
  ⟨adds_mono a (.of_le l), κ, f, F, ζ, d, z, fun p q => (c p (q.trans_le (b p))).imp fun _ => (b p).trans⟩

variable {Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {π : Patch Y k Λ} {w : Weight Λ}

variable (S π w) in
def far : Rule P := (π.test · w S ·)

theorem form_supported (i j) : π.form w i j ∈ supported ℝ Y.Div := by
  have x {u} (m : u ∈ Y.Div) : X u ∈ supported ℝ (Y.Div : Set (P → ℝ)) := MvPolynomial.X_mem_supported.2 m
  have b := neg_mem (x (π.right.div j))
  exact sub_mem (mul_mem (x (π.isLabel.weigh_div w (π.left.div i) (.of_le (π.left.nonneg i) (π.left.le i))))
    (sum_mem fun _ _ => mul_mem (pow_mem (x (π.left.div i)) _) (pow_mem b _)))
    (mul_mem (x (π.isLabel.weigh_div w (π.right.div j) (.of_le (π.right.nonneg j) (π.right.le j)))) (pow_mem b _))

theorem far_cycle (h : π.Admits w S c) (i j) : far S π w - degree (π.form w i j) ∈ zero Y S (π.piece i j) :=
  mem_zero.2 <| (π.isFar h).mono fun _ h a χ t M m => sub_eq_zero.2 ((h a χ (t.mono on_left)).cycle (on_left M m) (on_right M m))

theorem far_main (h : π.Admits w S c) (d : D ∈ Y.Div) {K : ℝ} (pos : 0 ≤ K)
    (l : ∀ p, 0 < S p → 0 < D p → 0 < π.e p → w (π.label p) ≠ 0 → D p ≤ K * π.main p) : far S π w ∈ zero Y S D := mem_zero.2 <| by
  filter_upwards [π.isFar h, π.vanishes (w := w) h.div (inf_div h.div d) pos fun p q a b => inf_le_right.trans (l p (lt_inf_iff.1 q).1 (lt_inf_iff.1 q).2 a b)]
    with T h v a χ t M m using v a χ _ (t.mono on_left) (h a χ (t.mono on_left)) M (on_left M m) m

theorem far_piecewise (h : π.Admits w S c) : far S π w ∈ piecewise Y S S := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  refine ⟨mem_adds.2 ((π.isFar h).mono fun _ h a χ t => (h a χ (t.mono on_left)).1.mono on_left), Option (Fin k × Fin k), inferInstance,
    fun x => (2 * n + 2 : ℝ) • π.part S n x, (·.elim 0 fun x => π.form w x.1 x.2), fun x => ⟨Y.Div.smul_mem _ (π.part_div h.div n x), x.rec (zero_mem _) fun _ => form_supported _ _⟩,
    fun x => zero_mono (G := π.part S n x) ?_ ⟨2 * n + 2, by positivity, fun _ _ _ => le_rfl⟩, by rw [inf_idem]; exact π.exists_part S n⟩
  obtain _ | x := x
  · simp only [Option.elim, map_zero, sub_zero]
    exact far_main h (π.part_div h.div n _) h.pos.le fun p _ _ q z => by have := h.le p q z; dsimp [Patch.part]; nlinarith
  · exact far_cycle h _ _

end FormsAsCovers.Summit.Hecke
