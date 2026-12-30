import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.LongFibreRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Filter Topology Finset

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] {x y j : Axes.Form 𝒜} {M N V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} {a b c z z' : G}

variable (M x y b) in
def joint : ℝ := len (M.obj b) - mrank (b - ![x.g, y.g] ·) (fun _ : Unit => b) (fun i _ => ![x.x, y.x] i) M

theorem le_joint (p : M ⟶ V) [Epi (p.app b)] (k : Ends x V) {w : Axes.Form 𝒜} (d : w ∣ y) (e : a + w.g = b) : len (V.obj b) - rank (V.act a b w.x) ≤ joint x y M b := by
  obtain ⟨v, rfl⟩ := d
  have l := rank_sylvester (biproduct.matrix fun i (_ : Unit) => M.act (b - ![x.g, (w * v).g] i) b (![x.x, (w * v).x] i))
    (biproduct.π _ () ≫ p.app b ≫ cokernel.π (V.act a b w.x))
  rw [RamanujanBound.rank_eq_zero_iff.2 (show biproduct.matrix _ ≫ _ = 0 from biproduct.hom_ext' _ _ <| Fin.forall_fin_two.2 ⟨by simp [k _ _ (sub_add_cancel ..)], by
    simp [-mul_g, ← V.act_comp' (b := a) (show w.x ∈ 𝒜 (b - a) by simpa [← e] using w.mem)]⟩), rank_of_epi (_ ≫ _), len_cokernel, len_congr (biproductUniqueIso _)] at l
  unfold joint mrank; linarith

theorem IsQuot.le_joint (q : IsQuot x M V) {w : Axes.Form 𝒜} : w ∣ y → a + w.g = b → len (V.obj b) - rank (V.act a b w.x) ≤ joint x y M b :=
  let ⟨p, k⟩ := q; have := (k b).choose_spec.1; Finer.le_joint p q.ends.1

theorem IsQuot.coker_le (s) : IsQuot x M V → len (V.obj b) - rank (V.act a b s) ≤ len (M.obj b) - rank (M.act a b s) := fun ⟨p, k⟩ => by
  have := (k b).choose_spec.1
  linarith [rank_sylvester (M.act a b s) (p.app b), (congrArg rank (p.comm a b s)).trans_le (rank_comp_le_right ..), rank_of_epi (p.app b)]

theorem IsQuot.len_eq (q : IsQuot x M V) (e : a + x.g = b) : len (M.obj b) = rank (M.act a b x.x) + len (V.obj b) := eq_sub_of_add_eq e ▸ (q.choose_spec b).choose_spec.2.2

variable {ζ : ℝ}

local notation "𝐩" => plane z z'

variable (M x b) in
abbrev missed : ℝ := len (M.obj b) - rank (M.act (b - x.g) b x.x)

variable (M j a) in
def IsFast (x : Axes.Form 𝒜) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, ∃ v, x ^ n ∣ v ∧ joint (j ^ p) v M (a + n • x.g + p • j.g) ≤ ε * p

theorem IsFast.le (k : IsFast j M a x) (ε : ℝ) (pos : 0 < ε) : ∀ᶠ p : ℕ in atTop, ∀ ⦃N⦄, IsQuot (j ^ p) M N → ∀ n : ℕ, missed (x ^ n) N (a + n • x.g + p • j.g) ≤ ε * p :=
  (k ε pos).mono fun _ k _ q n => let ⟨_, d, l⟩ := k n; (q.le_joint d (sub_add_cancel ..)).trans l

theorem joint_twist : joint x y (M.twist a) b = joint x y M (b + a) := by
  simp only [joint, add_sub_right_comm b a]; rfl

theorem ends_of_mem {s : Set (Axes.Form 𝒜)} (k : ∀ y ∈ s, Ends y M) (m : x.x ∈ Ideal.span ((·.x) '' s)) : Ends x M := by
  suffices ∀ a b, M.act a b x.x = 0 from fun a b _ => this a b
  refine Submodule.span_induction (fun _ ⟨y, m, e⟩ a b => ?_) (fun _ _ => AddMonoidHom.map_zero _) (fun _ _ _ _ x y a b => by rw [AddMonoidHom.map_add, x, y, add_zero]) (fun c x _ k a b => ?_) m
  · rw [← e]; dsimp only
    rw [← one_mul y.x, ← M.act_comp (b := a + y.g) (by simpa using y.mem), k y m _ _ rfl, zero_comp]
  induction c using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [zero_smul, AddMonoidHom.map_zero]
  | add _ _ x y => rw [add_smul, AddMonoidHom.map_add, x, y, add_zero]
  | @homogeneous g c => rw [smul_eq_mul, ← M.act_comp' (b := b - g) (by simp), k, zero_comp]

theorem IsQuot.coker_pow {u v : Axes.Form 𝒜} (q₁ : IsQuot j M N) (q₂ : IsQuot y N V) (m : (x * v).x ∈ Ideal.span {y.x, u.x, j.x}) (a) (n : ℕ) :
    len (V.obj (a + n • u.g)) - rank (V.act a (a + n • u.g) (u ^ n).x) ≤ ∑ i ∈ range n, (joint x u M (a + (i + 1) • u.g) + missed v N (a + (i + 1) • u.g - x.g)) := by
  induction n with
  | zero => rw [zero_smul, add_zero]; rw [show (u ^ 0).x = 1 from pow_zero _, V.act_one]; simp [rank_of_mono]
  | succ n ih =>
    grw [sum_range_succ, ← ih, pow_succ', mul_x, ← V.act_comp (b := a + n • u.g) (by simpa using (u ^ n).mem)]
    have l := rank_sylvester (V.act a (a + n • u.g) (u ^ n).x) (V.act _ (a + (n + 1) • u.g) u.x)
    obtain ⟨C, q⟩ := exists_quot u V; obtain ⟨D, q'⟩ := exists_quot x C
    have e := q.len_eq (a := a + n • u.g) (b := a + (n + 1) • u.g) (by rw [succ_nsmul, add_assoc])
    generalize a + (n + 1) • u.g = b at *
    have zero := ends_of_mem (s := {y, u, j}) (M := C) (x := x * v) (by simp [q.ends.1, q.ends.2 q₂.ends.1, q.ends.2 (q₂.ends.2 q₁.ends.1)]) (by simpa only [Set.image_insert_eq, Set.image_singleton])
    have h₁ := rank_sylvester (C.act (b - x.g - v.g) (b - x.g) v.x) (C.act _ b x.x)
    rw [C.act_comp (by simpa using v.mem), ← mul_x, zero _ _ (by rw [mul_g]; abel), RamanujanBound.rank_zero] at h₁
    have h₂ := (q.coker_le _).trans (q₂.coker_le (a := b - x.g - v.g) (b := b - x.g) v.x)
    have : Epi ((q₁.choose ≫ q₂.choose ≫ q.choose ≫ q'.choose).app b) :=
      epi_comp' (q₁.choose_spec b).choose_spec.1 (epi_comp' (q₂.choose_spec b).choose_spec.1 (epi_comp' (q.choose_spec b).choose_spec.1 (q'.choose_spec b).choose_spec.1))
    have h₃ := Finer.le_joint (q₁.choose ≫ q₂.choose ≫ q.choose ≫ q'.choose) q'.ends.1 (dvd_refl u) (sub_add_cancel b _)
    rw [q'.ends.2 q.ends.1 _ _ (sub_add_cancel ..), RamanujanBound.rank_zero] at h₃
    linarith [q'.len_eq (sub_add_cancel b _)]

variable (M j y c z z' ζ) in
structure IsEven (e : G → Axes.Form 𝒜) : Prop where
  deg (g : G) : (e g).g = g
  inj {u : ℝ × ℝ} {x : Axes.Form 𝒜} : 0 ≤ u → x = y ∨ (∃ n : ℕ, j ^ n = x) → len (M.obj (c + 𝐩 u)) ≤ rank (M.act (c + 𝐩 u) (c + 𝐩 u + x.g) x.x)
  slope : ∃ σ, ∀ t ≥ 0, ∀ᶠ p in atTop, |len (M.obj (c + 𝐩 (p, t) + y.g)) - len (M.obj (c + 𝐩 (p, t))) - σ * p| ≤ ζ * p
  slow : ∀ t ≥ (0 : ℝ), ∃ (x u : Axes.Form 𝒜) (n : ℕ), e (t • z') ∣ u ^ n ∧ (∀ᶠ p : ℕ in atTop, (x * e z ^ (3 * p)).x ∈ Ideal.span {y.x, u.x, (j ^ p).x}) ∧
    letI a (p) (i : ℕ) := c + 𝐩 (p, t) + y.g - n • u.g + (i + 1) • u.g
    (∀ᶠ p in atTop, ∑ i ∈ range n, joint x u M (a p i) ≤ ζ / 2 * p) ∧ ∀ δ ≥ 0, ∀ i, IsFast j M (a δ i - x.g) (e z)
  fast : ∀ u ≥ 0, IsFast j M (c + 𝐩 u) (e z)

variable {e : G → Axes.Form 𝒜} {θ : ℝ × ℝ} {M₁ M₂ : ℕ → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)}

theorem IsEven.twist (k : IsEven y j M (c + a) z z' ζ e) : IsEven y j ((GrMod.twistF 𝒜 _ a).obj M) c z z' ζ e := by
  have row (c) : len (((GrMod.twistF 𝒜 _ a).obj M).obj c) = len (M.obj (c + a)) := rfl
  refine ⟨k.deg, fun {u x} p m => ?_, ?_, ?_, ?_⟩
  · have := k.inj p m; rwa [add_right_comm c, add_right_comm _ a] at this
  · simpa only [row, add_right_comm _ a] using k.slope
  · simpa only [IsFast, joint_twist, add_right_comm _ a, add_sub_right_comm _ a] using k.slow
  simpa only [IsFast, joint_twist, add_right_comm _ a] using k.fast

theorem IsEven.eventually (k : IsEven y j M c z z' ζ e) (pos : 0 < ζ) (dj : j.g = z) (θ0 : 0 ≤ θ) (dy : y.g = 𝐩 θ) (q₁ : ∀ p, IsQuot (j ^ p) M (M₁ p)) (q₂ : ∀ p, IsQuot y (M₁ p) (M₂ p))
    {f : ℕ} (three : 3 ≤ f) {δ t : ℝ} (δ0 : 0 ≤ δ) (t0 : 0 ≤ t) : ∀ᶠ p : ℕ in atTop, ∀ a, c + 𝐩 ((f + 1) * p + δ, 0) + y.g = a → ∀ b, a + t • z' = b →
      isoError ((M₂ p).act a b (e (t • z')).x) ≤ (4 * f + 6) * (ζ * p) ∧ len ((M₂ p).obj a) + len ((M₁ p).obj (a - y.g)) ≤ len ((M₁ p).obj a) + (4 * f + 6) * (ζ * p) ∧
        ∀ b ∈ [a, a - y.g], len ((M₁ p).obj b) + len (M.obj (b - (j ^ p).g)) = len (M.obj b) := by
  obtain ⟨⟨N, q⟩, ⟨σ, slope⟩, x, u, n, ⟨v, dvd⟩, rel, slow, onto⟩ := And.intro (exists_quot y M) (And.intro k.slope (k.slow t t0))
  have top {f : ℝ} (p : 0 < f) := tendsto_atTop_add_const_right _ δ (tendsto_natCast_atTop_atTop.const_mul_atTop p)
  have near {t} (t0 : 0 ≤ t) (f : ℕ) : ∀ᶠ p : ℕ in atTop,
      |len (M.obj (c + 𝐩 (f * p + δ, t) + y.g)) - len (M.obj (c + 𝐩 (f * p + δ, t))) - σ * (f * p)| ≤ (f + 1 / 8) * (ζ * p) := by
    have large (x) := (tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop (8 * x)
    obtain rfl | f0 := f.eq_zero_or_pos
    · exact (large |len (M.obj (c + 𝐩 (δ, t) + y.g)) - len (M.obj (c + 𝐩 (δ, t)))|).mono fun p l => by rw [Nat.cast_zero, zero_mul, zero_add, mul_zero, sub_zero]; linarith
    filter_upwards [(top (Nat.cast_pos.2 f0)).eventually (slope t t0), large (|σ * δ| + ζ * δ)] with p l m
    rw [abs_le] at l ⊢; constructor <;> linarith [le_abs_self (σ * δ), neg_abs_le (σ * δ)]
  filter_upwards [near le_rfl 1, near le_rfl f, near le_rfl (f + 1), near t0 f, near t0 (f + 1), (top f.cast_add_one_pos).eventually slow,
    (k.fast ((δ, 0) + θ) (add_nonneg ⟨δ0, le_rfl⟩ θ0)).le ζ pos, (tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop (8 * (ζ * δ)), rel,
    (range n).eventually_all.2 fun i _ => (onto δ δ0 i).le (ζ / 2 / (n + 1)) (by positivity)]
  rintro p l₁ l₂ l₃ l₄ l₅ slow fast big rel onto _ rfl b eq
  obtain rfl : b = c + 𝐩 ((f + 1) * p + δ, t) + y.g := by rw [← eq]; simp only [plane_apply]; module
  rw [Nat.cast_succ] at l₃ l₅
  have one {u : ℝ × ℝ} (u0 : 0 ≤ u) {a b} (x : c + 𝐩 u = a) (eq : a + (j ^ p).g = b) : len ((M₁ p).obj b) + len (M.obj a) = len (M.obj b) := by
    subst x eq; linarith [(q₁ p).len_eq (a := c + 𝐩 u) rfl, k.inj u0 (.inr ⟨p, rfl⟩), rank_le_src (M.act (c + 𝐩 u) (c + 𝐩 u + (j ^ p).g) (j ^ p).x)]
  have step (t) : c + 𝐩 (f * p + δ, t) + (j ^ p).g = c + 𝐩 ((f + 1) * p + δ, t) := by simp only [pow_g, dj, plane_apply]; module
  have early {t} (t0 : 0 ≤ t) := one (u := (f * p + δ, t)) ⟨by dsimp; positivity, t0⟩ rfl (step t)
  have late {t} (t0 : 0 ≤ t) := one (u := (f * p + δ, t) + θ) (a := c + 𝐩 (f * p + δ, t) + y.g) (add_nonneg ⟨by dsimp; positivity, t0⟩ θ0) (by rw [map_add, dy, add_assoc])
    ((add_right_comm ..).trans (congrArg (· + y.g) (step t)))
  have high : len ((M₂ p).obj (c + 𝐩 ((f + 1) * p + δ, 0) + y.g)) ≤ σ * p + (2 + 1 / 8) * (ζ * p) := by
    let a := c + 𝐩 ((1 : ℕ) * p + δ, 0)
    have x := ((q₂ p).coker_le _).trans (fast (q₁ p) (f * p))
    grw [rank_le_src, show c + 𝐩 ((δ, 0) + θ) + (f * p) • (e z).g + p • j.g = c + 𝐩 ((f + 1) * p + δ, 0) + y.g by simp only [dy, dj, k.deg, map_add, plane_apply]; module,
      show c + 𝐩 ((f + 1) * p + δ, 0) + y.g - (e z ^ (f * p)).g = a + y.g by simp only [a, pow_g, k.deg, plane_apply]; module] at x
    have h := (((q₁ p).swap (q₂ p) q).len_eq (sub_add_cancel (a + y.g) _)).ge
    have e := q.len_eq (a := a) rfl
    unfold a at x h e
    have inj := k.inj (u := ((1 : ℕ) * p + δ, 0)) (x := y) ⟨by dsimp; positivity, le_rfl⟩ (.inl rfl)
    have l := le_of_abs_le l₁
    grw [← rank_nonneg, zero_add] at h
    generalize c + 𝐩 ((1 : ℕ) * p + δ, 0) = a at x h e inj l
    rw [Nat.cast_one] at l; linarith only [x, h, e, inj, l]
  have : 0 ≤ f * (ζ * p) := by positivity
  have : 0 ≤ ζ * p := by positivity
  rw [abs_le] at l₂ l₃ l₄ l₅; rw [add_sub_cancel_right]
  refine ⟨?_, by linarith [early le_rfl, late le_rfl], List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩
  · have x := (q₁ p).coker_pow (q₂ p) (x := x) (v := e z ^ (f * p)) (by
      rw [← Nat.sub_add_cancel three, add_mul, pow_add, mul_left_comm]; exact Ideal.mul_mem_left _ _ rel) (c + 𝐩 ((f + 1) * p + δ, t) + y.g - n • u.g) n
    grw [sub_add_cancel, sum_add_distrib, slow, sum_le_card_nsmul _ _ _ fun i m => le_of_eq_of_le (congrArg _ (by simp only [dj, k.deg, plane_apply]; module)) (onto i m (q₁ p) (f * p)),
      card_range, nsmul_eq_mul, ← mul_assoc (n : ℝ), mul_div_left_comm (n : ℝ), div_le_one_of_le₀ (by simp : (n : ℝ) ≤ n + 1) (by positivity), dvd, mul_x,
      ← (M₂ p).act_comp' (b := c + 𝐩 ((f + 1) * p + δ, 0) + y.g) (by simpa [← eq, k.deg] using (e (t • z')).mem), rank_comp_le_right] at x
    have h := ((q₂ p).len_eq (a := c + 𝐩 ((f + 1) * p + δ, t)) rfl).le
    grw [rank_le_src] at h
    rw [isoError_eq]; linarith [early t0, late t0]
  · rw [add_sub_right_comm, ← eq_sub_of_add_eq (step 0)]; exact late le_rfl
  rw [← eq_sub_of_add_eq (step 0)]; exact early le_rfl

end FormsAsCovers.Summit.Fibres.Finer
