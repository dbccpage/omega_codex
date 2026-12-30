import Gln.GaussianModel.Varieties.CycleClasses.SheafCombinations
import Gln.GaussianModel.Varieties.CycleClasses.Solutions
import Gln.GaussianModel.Varieties.Relation.Lifts

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family

variable {F R α β : Type} {D : Type*} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] (γ : Germs F R)
  [Fintype α] [Fintype β] {g : ℤ} {μ : ℕ → X.Rep R → ℝ} {W : Problem S F α} {M : Family X R ℕ}

variable (S) in
def limits (o : Order D) : Order (D × ℕ) where
  toFun h := ∃ (c : D → ℝ) (k : D → ℕ → ℝ), o c ∧ (∀ d, Tendsto (k d) γ.filter (𝓝 (c d))) ∧ ∀ d i, h (d, i) ≤ S.volAt (γ.n i) * k d i
  zero := ⟨_, fun _ _ => 0, o.zero, by simp⟩
  add := fun ⟨_, _, a, b, c⟩ ⟨_, _, a', b', c'⟩ => ⟨_, _, o.add a a', fun d => (b d).add (b' d), fun d i => by linarith [c d i, c' d i]⟩
  mul {_ C} p := fun ⟨_, _, a, b, c⟩ => ⟨_, _, o.mul p a, fun d => (b d).const_mul C, fun d i => (mul_le_mul_of_nonneg_left (c d i) p).trans_eq (mul_left_comm ..)⟩
  le := fun ⟨_, _, a, b, c⟩ l => ⟨_, _, a, b, fun d i => (l _).trans (c d i)⟩

variable {γ}

theorem nul_iff_tendsto {h : ℕ → ℝ} (p : ∀ i, 0 ≤ h i) : nullVolumeOrder S γ h ↔ Tendsto (fun i => h i / S.volAt (γ.n i)) γ.filter (𝓝 0) :=
  (Order.times_iff _ (γ.volAt_pos S)).trans (Order.null_iff fun i => div_nonneg (p i) (γ.volAt_pos S i).le)

theorem tendsto_abs {h : ℕ → ℝ} {c} (t : Tendsto (fun i => h i / S.volAt (γ.n i)) γ.filter (𝓝 c)) : Tendsto (fun i => |h i| / S.volAt (γ.n i)) γ.filter (𝓝 |c|) :=
  t.abs.congr fun i => by rw [abs_div, abs_of_pos (γ.volAt_pos S i)]

theorem nul_abs_iff_tendsto {h : ℕ → ℝ} : nullVolumeOrder S γ (|h ·|) ↔ Tendsto (fun i => h i / S.volAt (γ.n i)) γ.filter (𝓝 0) := by
  rw [nul_iff_tendsto fun _ => abs_nonneg _, tendsto_zero_iff_abs_tendsto_zero (h · / _)]
  simp only [comp_def, abs_div, abs_of_pos (γ.volAt_pos S _)]

theorem bdd_of {h : ℕ → ℝ} {c} (t : Tendsto (fun i => h i / S.volAt (γ.n i)) γ.filter (𝓝 c)) : bdd S γ h :=
  (Order.times_iff _ (γ.volAt_pos S)).2 ⟨_, t.eventually_le_const (lt_add_one c)⟩

theorem limits_iff {o : Order D} {h : D × ℕ → ℝ} {c : D → ℝ} (t : ∀ d, Tendsto (fun i => h (d, i) / S.volAt (γ.n i)) γ.filter (𝓝 (c d))) : limits S γ o h ↔ o c :=
  ⟨fun ⟨_, _, a, b, l⟩ => o.le a fun d => le_of_tendsto_of_tendsto' (t d) (b d) fun i => (div_le_iff₀' (γ.volAt_pos S i)).2 (l d i),
    fun a => ⟨_, _, a, t, fun _ i => (mul_div_cancel₀ _ (γ.volAt_ne S i)).ge⟩⟩

theorem absorbs_limits (o : Order D) : Absorbs γ (limits S γ o) (.pi fun _ => bdd S γ) Prod.snd := fun _ _ t p b => by
  choose k a l using fun d => absorbs t p (b d)
  choose _ t m using a
  exact ⟨_, _, o.zero, t, fun d i => (l d i).trans (mul_le_mul_of_nonneg_left (m d i) (γ.volAt_pos S i).le)⟩

variable (γ μ g) in
def value (M : Family X R ℕ) : ℝ := limUnder γ.filter fun i => μ i (M.twist (axesAt X γ id) g i) / S.volAt (γ.n i)

theorem Gauge.tendsto (h : Gauge γ μ) (s : M.SmallFrom (bdd S γ) g (axesAt X γ id)) :
    Tendsto (fun i => μ i (M.twist (axesAt X γ id) g i) / S.volAt (γ.n i)) γ.filter (𝓝 (value γ g μ M)) :=
  have ⟨C, b⟩ := (Order.times_iff _ (γ.volAt_pos S)).1 (h.small s)
  tendsto_nhds_limUnder (((isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (γ.filter.map _)
    (b.mono fun i l => abs_le.1 (by rwa [abs_div, abs_of_pos (γ.volAt_pos S i)]))).imp fun _ => And.right)

variable (X γ) in
abbrev reps (P : ℕ → Problem S R α) : Family X R ℕ := ⟨fun i => rep X (S.units (γ.n i)) (P i)⟩

variable (X γ) in
abbrev lifted (W : Problem S F α) : Family X R ℕ := reps X γ fun i => W.map (γ.lift · i)

variable (X γ) in
theorem tendsto_dim (h : W.Finite) (j : ℤ) :
    Tendsto (fun i => dim (lifted X γ W i) (j • (axesAt X γ id i).deg) / S.volAt (γ.n i)) γ.filter (𝓝 (γ.dim W fun _ => j)) :=
  (γ.tendsto_dim_lift h _).congr fun _ => congrArg (· / _) (dim_rep _ (h.image _) j).symm

variable (X γ) in
theorem tendsto_defect (h : W.Finite) (j : ℤ) :
    Tendsto (fun i => defect (lifted X γ W i) (axesAt X γ id i).form (j • (axesAt X γ id i).deg) / S.volAt (γ.n i)) γ.filter (𝓝 (γ.defect W fun _ => j)) :=
  (γ.tendsto_lift (Problem.tame_homology _) h).congr fun _ => congrArg (· / _) (by rw [zsmul_unit]; exact (defect_rep _ (h.image _) _).symm)

abbrev join (M : D → Family X R ℕ) : Family X R (D × ℕ) := ⟨fun x => M x.1 x.2⟩

variable (S F) in
private structure Datum where
  {α β : Type}
  [_α : Fintype α] [_β : Fintype β]
  W : Problem S F α
  W' : Problem S F β
  G : Matrix α β F
  h : W.Finite
  h' : W'.Finite

attribute [local instance] Datum._α Datum._β

variable (X γ) in
theorem tendsto_comap {W' : Problem S F β} (h : W.Finite) (h' : W'.Finite) (G : Matrix α β F) (j : ℤ) :
    Tendsto (fun i => dim (reps X γ (fun i => W.map (γ.lift · i) ∪ (W'.map (γ.lift · i)).comap (G.map (γ.lift · i))) i) (j • (axesAt X γ id i).deg) / S.volAt (γ.n i))
      γ.filter (𝓝 (γ.dim (W ∪ W'.comap G) fun _ => j)) := by
  have := h.to_subtype; have := h'.to_subtype
  have k {A B C : Type} (s : Set A) (t : Set B) (f : A → C) (g : B → C) (h : s ⊕ t → C) (a : ∀ x, h (.inl x) = f x) (b : ∀ x, h (.inr x) = g x) :
      Set.range h = f '' s ∪ g '' t := by simp only [Sum.range_eq, Function.comp_def, a, b, Set.image_eq_range]
  have := γ.tendsto_dim (κ := W ⊕ W') (Sum.elim (·.1.1) (·.1.1)) (Sum.elim (·.1.2) (G.mulVec ·.1.2))
    (Sum.elim (fun c a => γ.lift (c.1.2 a)) fun c a => ∑ b, γ.lift (G a b) * γ.lift (c.1.2 b)) (by simp [Matrix.mulVec, dotProduct]) fun _ => j
  rw [k W W' id (Prod.map id G.mulVec) _ (fun _ => rfl) fun _ => rfl, Set.image_id] at this
  refine this.congr fun i => congrArg (· / _) (Eq.trans (congrArg (Problem.size _ · _) ?_) (dim_rep _ ((h.image _).union ((h'.image _).image _)) j).symm)
  exact (k W W' _ _ _ (fun _ => by rfl) fun _ => by exact Prod.ext rfl (funext fun _ => Finset.sum_apply ..)).trans (congrArg _ (Set.image_comp ..))

theorem Gauge.exact (h : Gauge γ μ) {o b : Order D} {f} {A B C B' C' : Family X R D} (k : Absorbs γ o b f) (t : ∀ x, Seq (A x) (B' x) (C' x))
    (p : Fills o g (axesAt X γ f) B' B) (q : Fills o g (axesAt X γ f) C' C) (r₁ : A.RegularFrom o g (axesAt X γ f)) (r₂ : B.RegularFrom o g (axesAt X γ f))
    (r₃ : C.RegularFrom o g (axesAt X γ f)) (s₂ : B.SmallFrom b g (axesAt X γ f)) (s₃ : C.SmallFrom b g (axesAt X γ f)) :
    o fun x => |μ (f x) (B.twist (axesAt X γ f) g x) - μ (f x) (A.twist (axesAt X γ f) g x) - μ (f x) (C.twist (axesAt X γ f) g x)| :=
  o.le (o.add (o.add (h.sub k p r₂ s₂) (h.add k t r₁ (q.regular.2 r₃) fun j l => b.le (s₂ j l) fun x => have ⟨_, t, _⟩ := p
    (le_add_of_nonneg_right (dim_nonneg ..)).trans ((t x).dim _).ge)) (h.sub k q r₃ s₃)) fun _ =>
    le_of_eq_of_le (congrArg _ (by ring)) ((abs_sub ..).trans (add_le_add_left (abs_add_le ..) _))

private theorem Gauge.nearly (h : Gauge γ μ) (g : ℤ) : letI E (d : Datum F S) (a) := γ.defect d.W a + γ.defect (d.W ∪ .ker d.G) a + γ.defect d.W' a + γ.gap d.W d.G d.W' a
    ∃ p : ∀ d (j : ℤ), 0 ≤ E d fun _ => j, Order.span (fun j d => E d fun _ => (g + j : ℤ)) (fun _ _ => p ..)
      fun d => |value γ g μ (lifted X γ d.W) - value γ g μ (lifted X γ (d.W ∪ .ker d.G)) - value γ g μ (lifted X γ d.W')| := by
  have fin (d : Datum F S) : (d.W ∪ .ker d.G).Finite := d.h.union (Set.finite_range _)
  let B (d : Datum F S) := reps X γ fun i => d.W.map (γ.lift · i) ∪ (d.W'.map (γ.lift · i)).comap (d.G.map (γ.lift · i))
  have this (x : Datum F S × ℕ) : ∃ v : B x.1 x.2 ⟶ lifted X γ x.1.W' x.2, Seq (lifted X γ (x.1.W ∪ .ker x.1.G) x.2) (B x.1 x.2) (Rep.image v) := by
    dsimp only [lifted, reps]
    rw [show Problem.map (γ.lift · x.2) (x.1.W ∪ .ker x.1.G) = _ ∪ Problem.ker (x.1.G.map (γ.lift · x.2)) from (Set.image_union ..).trans (congrArg _ (Set.range_comp ..).symm)]
    exact exists_exact X _ (S.units_pos (γ.pos _)) (x.1.h.image _) (x.1.h'.image _) _
  choose v t using this
  have tB (d : Datum F S) := tendsto_comap X γ d.h d.h' d.G
  have tC (d : Datum F S) (j : ℤ) := (((tendsto_dim X γ d.h' j).add (tendsto_dim X γ (fin d) j)).sub (tB d j)).congr
    (f₂ := fun i => (dim (lifted X γ d.W' i) (j • (axesAt X γ id i).deg) - dim (Rep.image (v (d, i))) (j • (axesAt X γ id i).deg)) / S.volAt (γ.n i))
    fun i => by rw [(t (d, i)).dim]; ring
  have pC (d j) := ge_of_tendsto' (tC d j) fun i => div_nonneg (sub_nonneg.2 (dim_le_of_injective (Rep.fromImage _) Subtype.val_injective _)) (γ.volAt_pos S i).le
  have pB (d : Datum F S) (a) : γ.dim (d.W ∪ d.W'.comap d.G) a ≤ γ.dim d.W a := γ.dim_anti Set.subset_union_left
  let E (d : Datum F S) (a) := γ.defect d.W a + γ.defect (d.W ∪ .ker d.G) a + γ.defect d.W' a + γ.gap d.W d.G d.W' a
  have pE (d : Datum F S) (j : ℤ) := And.intro (pC d j) <| And.intro (pB d fun _ => j) <| And.intro (γ.defect_nonneg (W := d.W) (a := fun _ => j)) <|
    And.intro (γ.defect_nonneg (W := d.W') (a := fun _ => j)) (γ.defect_nonneg (W := d.W ∪ .ker d.G) (a := fun _ => j))
  have E0 (d) (j : ℤ) : 0 ≤ E d fun _ => j := by simp only [E, Germs.gap]; linarith [pE d j]
  refine ⟨E0, ?_⟩
  let o := Order.span (fun j d => E d fun _ => (g + j : ℤ)) fun _ _ => E0 ..
  have mem {j} (l : g ≤ j) : o (E · fun _ => j) := have ⟨n, h⟩ := Int.le.dest l; h ▸ Order.span_mem _ n
  have small {α : Datum F S → Type} [∀ d, Fintype (α d)] {W : ∀ d, Problem S F (α d)} (h : ∀ d, (W d).Finite) :
      (join fun d => lifted X γ (W d)).SmallFrom (.pi fun _ => bdd S γ) g (axesAt X γ Prod.snd) := fun j _ d => bdd_of (tendsto_dim X γ (h d) j)
  have reg {α : Datum F S → Type} [∀ d, Fintype (α d)] {W : ∀ d, Problem S F (α d)} (h : ∀ d, (W d).Finite) (l : ∀ d (j : ℤ), γ.defect (W d) (fun _ => j) ≤ E d fun _ => j) :
      (join fun d => lifted X γ (W d)).RegularFrom (limits S γ o) g (axesAt X γ Prod.snd) := fun j k =>
    (limits_iff fun d => tendsto_defect X γ (h d) j).2 (o.le (mem k) (l · j))
  have r₁ := reg fin fun d j => by simp only [E, Germs.gap]; linarith [pE d j]
  have r₂ := reg Datum.h fun d j => by simp only [E, Germs.gap]; linarith [pE d j]
  have r₃ := reg Datum.h' fun d j => by simp only [E, Germs.gap]; linarith [pE d j]
  have f₂ : Fills (limits S γ o) g (axesAt X γ Prod.snd) (join B) (join fun d => lifted X γ d.W) :=
    fills_of (fun x => exists_injective X _ ((x.1.h.image _).union ((x.1.h'.image _).image _)) Set.subset_union_left) fun j k =>
      (limits_iff fun d => ((tendsto_dim X γ d.h j).sub (tB d j)).congr fun _ => (sub_div ..).symm).2 (o.le (mem k) fun d => by simp only [E, Germs.gap]; linarith [pE d j])
  have f₃ : Fills (limits S γ o) g (axesAt X γ Prod.snd) ⟨fun x => Rep.image (v x)⟩ (join fun d => lifted X γ d.W') :=
    fills_of (fun x => ⟨Rep.fromImage _, Subtype.val_injective⟩) fun j k => (limits_iff (tC · j)).2 (o.le (mem k) fun d => by simp only [E, Germs.gap]; linarith [pE d j])
  have T {α : Type} [Fintype α] {W : Problem S F α} (f : W.Finite) := h.tendsto (g := g) fun j _ => bdd_of (tendsto_dim X γ f j)
  exact (limits_iff fun d => tendsto_abs ((((T d.h).sub (T (fin d))).sub (T d.h')).congr fun _ => (congrArg (· - _) (sub_div ..).symm).trans (sub_div ..).symm)).1
    (h.exact (B' := join B) (absorbs_limits o) t f₂ f₃ r₁ r₂ r₃ (small Datum.h) (small Datum.h'))

theorem Gauge.isTest (h : Gauge γ μ) (g : ℤ) :
    ∃ grid C, γ.IsTest (S := S) (fun _ _ W => value γ g μ (lifted X γ W)) grid C ∧ ∀ a ∈ grid, ∀ k, (g : ℝ) ≤ a k := by
  obtain ⟨E0, L, C, C0, a⟩ := h.nearly g
  have T {α : Type} [Fintype α] {W : Problem S F α} (f : W.Finite) := h.tendsto (g := g) fun j _ => bdd_of (tendsto_dim X γ f j)
  obtain ⟨L', C', C0', b⟩ := (limits_iff (o := .span (fun j (d : Datum F S) => γ.dim d.W fun _ => (g + j : ℤ)) fun _ _ => γ.dim_nonneg) fun d => tendsto_abs (T d.h)).1 <|
    h.small (f := Prod.snd) (M := join fun d : Datum F S => lifted X γ d.W) fun j l =>
      (limits_iff fun d => tendsto_dim X γ d.h j).2 (have ⟨n, h⟩ := Int.le.dest l; h ▸ Order.span_mem _ n)
  classical
  let grid := (Finset.range (L + L')).image fun (j : ℕ) (_ : S.ι) => ((g + j : ℤ) : ℝ)
  have k (f : (S.ι → ℝ) → ℝ) (p : ∀ j : ℤ, 0 ≤ f fun _ => j) {n c} (l : n ≤ L + L') (m : c ≤ C + C') :
      c * ∑ j ∈ .range n, f (fun _ => (g + j : ℤ)) ≤ (C + C') * (L + L' : ℕ) * ∑ a ∈ grid, f a := by
    have q : ∀ a ∈ grid, 0 ≤ f a := Finset.forall_mem_image.2 fun _ _ => p _
    rw [mul_assoc]
    refine mul_le_mul m ((Finset.sum_le_card_nsmul _ _ _ fun j m => Finset.single_le_sum q (Finset.mem_image_of_mem _ (Finset.range_mono l m))).trans ?_)
      (Finset.sum_nonneg fun _ _ => p _) (by positivity)
    rw [← nsmul_eq_mul]; exact nsmul_le_nsmul_left (Finset.sum_nonneg q) (by simpa)
  exact ⟨grid, _, ⟨fun {_ _ W} f => (b ⟨W, W, 0, f, f⟩).trans (k _ (fun _ => γ.dim_nonneg) (by omega) (by linarith)),
    fun {_ _ _ _ W W'} G f f' => (a ⟨W, W', G, f, f'⟩).trans (k _ (E0 ⟨W, W', G, f, f'⟩) (by omega) (by linarith))⟩, Finset.forall_mem_image.2 (by simp)⟩

variable (γ g W) in
structure Follows (P : ℕ → Problem S R α) : Prop where
  finite (i) : (P i).Finite
  mem : ∀ c ∈ W, ∃ x : α → ℕ → R, (∀ a, ultraMk Qbar R γ.filter (x a) = γ.emb (c.2 a)) ∧ ∀ᶠ i in γ.filter, (c.1, (x · i)) ∈ P i
  tendsto : ∀ j ≥ g, Tendsto (fun i => dim (reps X γ P i) (j • (axesAt X γ id i).deg) / S.volAt (γ.n i)) γ.filter (𝓝 (γ.dim W fun _ => j))
  defect : ∀ j ≥ g, γ.defect W (fun _ => j) = 0

theorem follows_of_regularFrom {a₀} (h : γ.RegularFrom a₀ W) : Follows (X := X) γ a₀ W (γ.chosenLift W) := by
  classical
  have l := γ.lifts_honest_of_countable h.countable
  exact ⟨l.finite, fun c m => ⟨_, fun _ => γ.mk_lift _, l.mem c m⟩, fun j _ => (l.tendsto _).congr fun i => congrArg (· / _) (dim_rep _ (l.finite i) j).symm,
    fun j k => h.defect _ fun _ => mod_cast k⟩

namespace Follows
variable {P : ℕ → Problem S R α} (h : Follows (X := X) γ g W P)
include h

theorem mono {j} (l : g ≤ j) : Follows (X := X) γ j W P := ⟨h.1, h.2, fun _ k => h.3 _ (l.trans k), fun _ k => h.4 _ (l.trans k)⟩

theorem small : (reps X γ P).SmallFrom (bdd S γ) g (axesAt X γ id) := fun j l => bdd_of (h.tendsto j l)

theorem fills : let o := limits S γ (.null (atTop : Filter (Finset W))); let B := join fun s => lifted X γ (W.part s)
    B.RegularFrom o g (axesAt X γ Prod.snd) ∧ ∃ N, Fills o g (axesAt X γ Prod.snd) N B ∧ Fills o g (axesAt X γ Prod.snd) N (join fun _ => reps X γ P) := by
  have fin (s i) : ((W.part s).map (γ.lift · i) ∪ P i).Finite := ((W.part_finite s).image _).union (h.finite i)
  have t (s j) (l : g ≤ j) : Tendsto (fun i => dim (reps X γ (fun i => (W.part s).map (γ.lift · i) ∪ P i) i) (j • (axesAt X γ id i).deg) / S.volAt (γ.n i)) γ.filter
      (𝓝 (γ.dim W fun _ => j)) := by
    choose x a b using fun c : s => h.mem c.1 c.1.2
    have p := γ.tendsto_dim (fun c : s => c.1.1.1) _ x a fun _ => j
    have q := γ.tendsto_dim (κ := s ⊕ s) (Sum.elim (·.1.1.1) (·.1.1.1)) (Sum.elim (·.1.1.2) (·.1.1.2)) (Sum.elim (fun c a => γ.lift (c.1.1.2 a)) x) (by simp [a]) fun _ => j
    simp only [Sum.range_eq, comp_def, Sum.elim_inl, Sum.elim_inr, Set.union_self] at q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ((h.tendsto j l).add q).sub p) (h.tendsto j l) ((eventually_all.2 b).mono fun i m => ?_) (.of_forall fun i =>
      div_le_div_of_nonneg_right (have ⟨u, k⟩ := exists_injective X (S.units (γ.n i)) (fin s i) Set.subset_union_right; dim_le_of_injective u k _) (γ.volAt_pos S i).le)
    refine ((congrArg (· - _) (add_div ..).symm).trans (sub_div ..).symm).trans_le (div_le_div_of_nonneg_right ?_ (γ.volAt_pos S i).le)
    have k {A B C : Problem S R α} (l : B ⊆ C) (a u) : C.size a u + Problem.size a (A ∪ B) u - B.size a u ≤ Problem.size a (A ∪ C) u := by
      unfold Problem.size
      generalize (fun i => ⌈a i * u i⌉) = g
      linarith [realModuleDim_sup_add_inf (C.sol u g) (Problem.sol (A ∪ B) u g), realModuleDim_mono (sup_le (Problem.sol_anti (u := u) (g := g) l) (Problem.sol_anti (Set.subset_union_right (s := A)))),
        realModuleDim_mono (B := Problem.sol (A ∪ C) u g) (Problem.sol_union.ge.trans (Problem.sol_anti (W' := C ∪ (A ∪ B)) (by grind)))]
    erw [dim_rep _ (h.finite i), dim_rep _ (fin s i), show (W.part s).map (γ.lift · i) = _ from (Set.image_image ..).trans (Set.image_eq_range ..)]
    exact k (Set.range_subset_iff.2 m) ..
  exact ⟨fun j l => (limits_iff fun s => tendsto_defect X γ (W.part_finite s) j).2 ⟨_, h.defect j l ▸ γ.tendsto_defect_part W _, fun _ => le_rfl⟩,
    join fun s => reps X γ fun i => (W.part s).map (γ.lift · i) ∪ P i,
    fills_of (fun _ => exists_injective X _ (fin ..) Set.subset_union_left) fun j l =>
      (limits_iff fun s => ((tendsto_dim X γ (W.part_finite s) j).sub (t s j l)).congr fun _ => (sub_div ..).symm).2
        ⟨_, tendsto_sub_nhds_zero_iff.2 (γ.tendsto_dim_part W _), fun _ => le_rfl⟩,
    fills_of (fun _ => exists_injective X _ (fin ..) Set.subset_union_right) fun j l =>
      (limits_iff fun s => ((h.tendsto j l).sub (t s j l)).congr fun _ => (sub_div ..).symm).2 (Order.le _ (Order.zero _) (by simp))⟩

theorem regular : (reps X γ P).RegularFrom (nullVolumeOrder S γ) g (axesAt X γ id) := fun j l => by
  obtain ⟨r, _, a, b⟩ := h.fills
  obtain ⟨c, k, ⟨c', t, m⟩, u, n⟩ := b.regular.1 (a.regular.2 r) j l
  refine (nul_iff_tendsto fun _ => defect_nonneg ..).2 (tendsto_order.2 ⟨fun _ l => .of_forall fun i => l.trans_le (div_nonneg (defect_nonneg ..) (γ.volAt_pos S i).le), fun ε p => ?_⟩)
  obtain ⟨s, l⟩ := (t.eventually_lt_const p).exists
  exact ((u s).eventually_lt_const ((m s).trans_lt l)).mono fun i => ((div_le_iff₀' (γ.volAt_pos S i)).2 (n s i)).trans_lt

theorem tendsto_value (G : Gauge γ μ) : Tendsto (fun s => value γ g μ (lifted X γ (W.part s))) atTop (𝓝 (value γ g μ (reps X γ P))) := by
  obtain ⟨r, _, a, b⟩ := h.fills
  have s (s) (j) (_ : j ≥ g) := bdd_of (tendsto_dim X γ (W.part_finite s) j)
  have := Order.le _ (Order.add _ (G.sub (absorbs_limits _) a r fun j l d => s d j l) (G.sub (absorbs_limits _) b (b.regular.1 (a.regular.2 r)) fun j l _ => h.small j l))
    fun _ => (congrArg abs (sub_sub_sub_cancel_right ..).symm).trans_le (abs_sub ..)
  exact tendsto_iff_dist_tendsto_zero.2 ((Order.null_iff fun _ => dist_nonneg).1 <|
    (limits_iff fun d => tendsto_abs (((G.tendsto (s d)).sub (G.tendsto h.small)).congr fun _ => (sub_div ..).symm)).1 this)

end Follows

end GaussianVarieties.Class
