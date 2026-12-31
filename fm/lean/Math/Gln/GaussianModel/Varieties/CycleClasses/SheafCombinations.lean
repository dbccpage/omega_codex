import Gln.GaussianModel.Varieties.CycleClasses.Gauge

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family
open Fintype (card)

variable {F R : Type} {D : Type*} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] (γ : Germs F R)
  (μ : D → ℕ → X.Rep R → ℝ) {o b : Order (D × ℕ)} {A B C M : Family X R (D × ℕ)} {k : ℕ} {N : D × ℕ → ℝ}

local notation "𝔷" => axesAt X γ (Prod.snd : D × ℕ → ℕ)

def Order.pi (o : D → Order ℕ) : Order (D × ℕ) :=
  ⟨fun h => ∀ d, o d fun i => h (d, i), fun d => (o d).zero, fun a b d => (o d).add (a d) (b d), fun p a d => (o d).mul p (a d), fun a l d => (o d).le (a d) fun _ => l _⟩

theorem Order.pi_times (o : D → Order ℕ) (N) : (pi o).times N = pi fun d => (o d).times fun i => N (d, i) := ext fun _ =>
  ⟨fun ⟨_, a, l⟩ d => ⟨_, a d, fun _ => l _⟩, fun h => by choose g a l using h; exact ⟨fun x => g x.1 x.2, a, fun _ => l ..⟩⟩

variable (S) in
def nullVolumeOrder : Order ℕ := (Order.null γ.filter).times fun i => S.volAt (γ.n i)

variable (S) in
def bdd : Order ℕ := (Order.bounded γ.filter).times fun i => S.volAt (γ.n i)

variable (S o b) in
def Suits : Prop := ∃ w : D × ℕ → ℝ, (∀ x, 0 < w x) ∧ o = (Order.pi fun _ => nullVolumeOrder S γ).times w ∧ b = (Order.pi fun _ => bdd S γ).times w

def VanishesAfterConvolutions : ℕ → Order (D × ℕ) → Family X R (D × ℕ) → Prop
  | 0, o, M => ∀ᶠ g in atTop, o fun x => |μ x.1 x.2 (M.twist 𝔷 g x)|
  | k + 1, o, M => ∀ N (K : Kernel X ((γ.stages S).comap Prod.snd) N), ∀ᶠ g in atTop, VanishesAfterConvolutions k (o.times N) (K.conv (M.twist 𝔷 g))

variable {γ μ}

theorem absorbs : Absorbs γ (nullVolumeOrder S γ) (bdd S γ) id := fun η _ t p ⟨k, ⟨C, b⟩, l⟩ =>
  ⟨fun i => η i * max (k i) C, ⟨_, (zero_mul C ▸ t.mul_const C).congr' (b.mono fun i l => congrArg _ (max_eq_right l).symm), fun _ => le_rfl⟩, fun i => by
    have := γ.volAt_pos S i
    have : 0 ≤ η i := p i
    dsimp only [id]; grw [l, mul_left_comm, ← le_max_left]⟩

theorem Absorbs.times {J} {o b : Order J} {f N} (h : Absorbs γ o b f) : Absorbs γ (o.times N) (b.times N) f := fun _ _ t p ⟨_, a, l⟩ =>
  ⟨_, h t p a, fun i => (mul_le_mul_of_nonneg_left (l i) (p _)).trans_eq (mul_left_comm ..)⟩

@[simp] theorem Order.times_one {I} (o : Order I) : o.times 1 = o := ext fun _ => (o.times_iff fun _ => one_pos).trans (by simp)

theorem suits : Suits S γ (.pi fun _ : D => nullVolumeOrder S γ) (.pi fun _ => bdd S γ) := ⟨1, by simp⟩

theorem Suits.times (h : Suits S γ o b) (p : ∀ x, 0 < N x) : Suits S γ (o.times N) (b.times N) := by
  obtain ⟨w, h, rfl, rfl⟩ := h
  exact ⟨N * w, fun x => mul_pos (p x) (h x), Order.times_times _ fun x => (p x).le, Order.times_times _ fun x => (p x).le⟩

theorem Suits.out (h : Suits S γ o b) : ∃ o' b' : D → Order ℕ, o = .pi o' ∧ b = .pi b' ∧ ∀ d, Absorbs γ (o' d) (b' d) id ∧ ∀ h, o' d h → b' d h := by
  obtain ⟨w, h, rfl, rfl⟩ := h
  exact ⟨_, _, Order.pi_times .., Order.pi_times .., fun d => ⟨absorbs.times, fun _ ⟨_, ⟨_, ⟨_, t, k⟩, a⟩, l⟩ =>
    ⟨_, ⟨_, ⟨1, (t.eventually_le_const one_pos).mono fun i => (k i).trans⟩, a⟩, l⟩⟩⟩

theorem Suits.le (h : Suits S γ o b) (f) (a : o f) : b f := by
  obtain ⟨o, b, rfl, rfl, H⟩ := h.out
  exact fun d => (H d).2 _ (a d)

omit e in
theorem Family.twist_twist {I σ} (x : I → X.System σ) (M : Family X R I) (a b : ℤ) : (M.twist x a).twist x b = M.twist x (b + a) :=
  (Family.mk.injEq ..).mpr (funext fun _ => (twist_eq ..).trans (by rw [add_smul]))

theorem dies_twist_iff (j : ℤ) : VanishesAfterConvolutions γ μ k o (M.twist 𝔷 j) ↔ VanishesAfterConvolutions γ μ k o M := by
  have h (p : ℤ → Prop) : (∀ᶠ g in atTop, p (g + j)) ↔ ∀ᶠ g in atTop, p g := by rw [← eventually_map (m := (· + j)), map_add_atTop_eq]
  cases k with
  | zero => exact Iff.trans (by simp only [VanishesAfterConvolutions, twist_eq, add_smul]) (h _)
  | succ k => exact forall₂_congr fun _ _ => Iff.trans (by simp only [Family.twist_twist]) (h _)

variable [IsHard (lin R)] [AlgClosed R]

theorem Kernel.regular {I} {s : Stages S I} {N o} {M : Family X R I} (K : Kernel X s N) (h : M.Regular o (s.axes X)) :
    ∀ᶠ g in atTop, (K.conv (M.twist (s.axes X) g)).Regular (o.times N) (s.axes X) := (K.res_round h).mono fun _ ⟨_, r, n⟩ => n.regular.1 r.regular

variable (G : ∀ d, Gauge γ (μ d))
include G

theorem dies_of_small (h : Suits S γ o b) (s : M.Small o 𝔷) : VanishesAfterConvolutions γ μ k o M := by
  induction k generalizing o b M with
  | zero =>
    obtain ⟨o, b, rfl, rfl, -⟩ := h.out
    exact (eventually_forall_ge_atTop.2 s).mono fun g s d => (G d).small (f := id) (M := ⟨fun i => M (d, i)⟩) fun j l => s j l d
  | succ k ih => exact fun N K => (K.small_conv s).mono fun _ => ih (h.times K.pos)

theorem dies_two_out_of_three (h : Suits S γ o b) (u : ∀ x, A x ⟶ B x) (v : ∀ x, B x ⟶ C x) (ex : ∀ x, Exact (u x).hom (v x).hom ∧ Surjective (v x).hom)
    (t : Family.Small o 𝔷 ⟨fun x => Rep.ker (u x)⟩) (a : A.Regular o 𝔷) (c : C.Regular o 𝔷) (s : B.Small b 𝔷) :
    (VanishesAfterConvolutions γ μ k o A → (VanishesAfterConvolutions γ μ k o B ↔ VanishesAfterConvolutions γ μ k o C)) ∧ (VanishesAfterConvolutions γ μ k o B → VanishesAfterConvolutions γ μ k o C → VanishesAfterConvolutions γ μ k o A) := by
  induction k generalizing o b A B C with
  | zero =>
    have m : Regular o 𝔷 ⟨fun x => Rep.image (u x)⟩ := .right (fun x => seq_image (u x)) t.regular a
    have s' : A.Small b 𝔷 := Small.of_le_add (A := ⟨fun x => Rep.ker (u x)⟩) (t.mono fun _ => h.le _) s fun x g => by linarith [dim_ker_of_exact (ex x) g, dim_nonneg (C x) g]
    have add {A B C : Family X R (D × ℕ)} (q : ∀ x, Seq (A x) (B x) (C x)) (a : A.Regular o 𝔷) (c : C.Regular o 𝔷) (s : B.Small b 𝔷) :
        ∀ᶠ g in atTop, o fun x => |μ x.1 x.2 (B.twist 𝔷 g x) - (μ x.1 x.2 (A.twist 𝔷 g x) + μ x.1 x.2 (C.twist 𝔷 g x))| := by
      obtain ⟨o, b, rfl, rfl, H⟩ := h.out
      exact (eventually_forall_ge_atTop.2 (a.and (c.and s))).mono fun g s d => (G d).add (A := ⟨fun i => A (d, i)⟩) (B := ⟨fun i => B (d, i)⟩) (C := ⟨fun i => C (d, i)⟩)
        (H d).1 (fun _ => q _) (fun j l => (s j l).1 d) (fun j l => (s j l).2.1 d) fun j l => (s j l).2.2 d
    have := (add (A := ⟨fun x => Rep.ker (u x)⟩) (fun x => seq_image (u x)) t.regular m s').and ((add (fun x => ⟨Rep.fromImage _, v x, Subtype.val_injective,
      fun m => ((ex x).1 m).trans (Set.ext_iff.1 Subtype.range_val m).symm, (ex x).2⟩) m c s).and (dies_of_small G (k := 0) h t))
    refine ⟨fun p => ⟨fun q => ?_, fun q => ?_⟩, fun p q => ?_⟩ <;>
      exact (this.and (p.and q)).mono fun g h => o.le (o.add (o.add h.1.1 (o.add h.1.2.1 h.1.2.2)) (o.add h.2.1 h.2.2)) fun x => by
        generalize μ _ _ (A.twist 𝔷 g x) = a, μ _ _ (B.twist 𝔷 g x) = b, μ _ _ (C.twist 𝔷 g x) = c, μ _ _ (Family.twist 𝔷 ⟨fun x => Rep.ker (u x)⟩ g x) = d,
          μ _ _ (Family.twist 𝔷 ⟨fun x => Rep.image (u x)⟩ g x) = f
        clear * -; grind
  | succ k ih =>
    have this (N) (K : Kernel X _ N) := (((K.small_ker ex a t).and (K.regular a)).and ((K.regular c).and (K.small_conv s))).mono fun g p =>
      ih (h.times K.pos) _ _ (K.exact ex g) p.1.1 p.1.2 p.2.1 p.2.2
    exact ⟨fun p => forall₂_congr fun N K => eventually_congr (((this N K).and (p N K)).mono fun _ h => h.1.1 h.2),
      fun p q N K => ((this N K).and ((p N K).and (q N K))).mono fun _ h => h.1.2 h.2.1 h.2.2⟩

theorem VanishesAfterConvolutions.near (d : VanishesAfterConvolutions γ μ k o M) (h : Suits S γ o b) (n : Near o 𝔷 M A) (r : M.Regular o 𝔷) (s : M.Small b 𝔷) : VanishesAfterConvolutions γ μ k o A := by
  refine ((n.iff (P := fun A => (A.Regular o 𝔷 ∧ A.Small b 𝔷) ∧ VanishesAfterConvolutions γ μ k o A) fun A B C t => ?_).1 ⟨⟨r, s⟩, d⟩).2
  have le (x g) := And.intro ((t x).dim g) (And.intro (dim_nonneg (A x) g) (dim_nonneg (C x) g))
  choose u v i ex using id t
  have := dies_two_out_of_three G (k := k) h u v ex (small_of_zero fun x g => by rw [dim_ker, linearMapRealRank_of_injective (Rep.part_injective (i x) g), dim, sub_self])
  refine ⟨fun a => Iff.trans (and_congr_right fun p => (this a.regular (.right t a.regular p.1) p.2).1 (dies_of_small G h a)) (and_congr_left' (and_congr ?_ ?_)),
    fun c => Iff.trans (and_congr_left' (and_congr ?_ ?_)) (and_congr_right fun p => ?_)⟩
  · exact ⟨.right t a.regular, .middle t a.regular⟩
  · exact ⟨(·.of_le fun x g => by linarith [le x g]), (Small.of_le_add (A := A) (a.mono fun _ => h.le _) · fun x g => (le x g).1.le)⟩
  · exact ⟨(.middle t · c.regular), (.left t · c.regular)⟩
  · exact ⟨(·.of_le_add (B := C) (c.mono fun _ => h.le _) fun x g => (le x g).1.le), (·.of_le fun x g => by linarith [le x g])⟩
  · have := this (.left t p.1 c.regular) c.regular p.2
    exact ⟨fun a => (this.1 a).2 (dies_of_small G h c), (this.2 · (dies_of_small G h c))⟩

theorem VanishesAfterConvolutions.of_pow {ι : D × ℕ → Jets.Idx} (d : VanishesAfterConvolutions γ μ k (o.times (card <| ι ·)) (M.pow ι)) (pos : ∀ x, (0 : ℝ) < card (ι x)) (h : Suits S γ o b) (r : M.Regular o 𝔷)
    (s : M.Small b 𝔷) : VanishesAfterConvolutions γ μ k o M := by
  induction k generalizing o b M with
  | zero =>
    refine (d.and (eventually_forall_ge_atTop.2 (r.and s))).mono fun g ⟨d, s⟩ => ?_
    have : o.times (card <| ι ·) fun x => |μ x.1 x.2 ((M.pow ι).twist 𝔷 g x) - card (ι x) * μ x.1 x.2 (M.twist 𝔷 g x)| := by
      obtain ⟨o, b, rfl, rfl, H⟩ := h.out
      rw [Order.pi_times]
      exact fun d => (G d).pow (M := ⟨fun i => M (d, i)⟩) (H d).1 (fun j l => (s j l).1 d) (fun j l => (s j l).2 d) fun i => ι (d, i)
    refine o.le ((o.times_iff pos).1 (Order.add _ d this)) fun x => (le_div_iff₀' (pos x)).2 (le_trans ?_ (abs_sub ..))
    rw [sub_sub_cancel, abs_mul, abs_of_pos (pos x)]
  | succ k ih =>
    intro N K
    filter_upwards [d N K, K.regular r, K.small_conv s, K.regular (r.pow ι), K.small_conv (s.pow ι)] with g d r s r' s'
    refine ih ?_ (h.times K.pos) r s
    rw [Order.times_times _ fun x => (pos x).le, mul_comm, ← Order.times_times _ fun x => (K.pos x).le]
    exact d.near G ((h.times pos).times K.pos) (K.near_pow ι (M.twist 𝔷 g)) r' s'

variable (honest : ∀ o b (E : Family X R (D × ℕ)), Suits S γ o b → E.EventuallyRegularSections (axesAt X γ Prod.snd) → E.Small b (axesAt X γ Prod.snd) → VanishesAfterConvolutions γ μ k o E)
include honest

theorem Family.Res.vanishesAfterConvolutions_of_res {m y} (r : Res o 𝔷 m M y) (h : Suits S γ o b) (s : M.Small b 𝔷) : VanishesAfterConvolutions γ μ (k + m) o M := by
  have all (m) : ∀ o b (E : Family X R (D × ℕ)), Suits S γ o b → E.EventuallyRegularSections 𝔷 → E.Small b 𝔷 → VanishesAfterConvolutions γ μ (k + m) o E := by
    induction m with
    | zero => exact honest
    | succ m ih => exact fun o b E h p s N K => ((K.eventually_honest_conv_twist p).and (K.small_conv s)).mono fun _ p => ih _ _ _ (h.times K.pos) p.1 p.2
  induction m generalizing o b M y with
  | zero => obtain ⟨p⟩ := r; exact honest _ _ _ h p s
  | succ m ih =>
    intro N K
    replace h := h.times K.pos
    filter_upwards [K.res r, K.small_free s 1] with g r s
    obtain ⟨A, B, t, a, n⟩ := K.schanuel r
    have sA := (n.mono h.le).small.2 (s.of_le fun x d => by linarith [(t x).dim d, dim_nonneg (K.conv (M.twist 𝔷 g) x) d])
    choose u v i ex using t
    exact ((dies_two_out_of_three G h u v ex (small_of_zero fun x g => by rw [dim_ker, linearMapRealRank_of_injective (Rep.part_injective (i x) g), dim, sub_self])
      (n.regular.1 a.regular) r.regular s).1 ((ih a h sA).near G h n a.regular sA)).1 (all m _ _ _ h (K.free_honest_axes 1) s)

theorem Family.Regular.vanishesAfterConvolutions_of_regular (r : M.Regular o 𝔷) (h : Suits S γ o b) (s : M.Small b 𝔷) : VanishesAfterConvolutions γ μ (k + (Kernel.cutAt R X + truncationMargin R X + 1) + 1) o M := fun _ K =>
  have h := h.times K.pos
  ((K.res_round r).and (K.small_conv s)).mono fun _ ⟨⟨_, r, n⟩, s⟩ =>
    have s := (n.mono h.le).small.2 s
    (r.vanishesAfterConvolutions_of_res G honest h s).near G h n r.regular s

end GaussianVarieties.Class
