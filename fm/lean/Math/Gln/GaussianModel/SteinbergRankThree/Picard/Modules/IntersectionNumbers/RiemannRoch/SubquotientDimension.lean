import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.Subquotients
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TightSubspaces
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TupleHulls
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter

noncomputable section

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {Q C E : ℕ → Pair Ω} {X Y : ℕ → Sys Ω} {x e : ℕ → Four Ω} {S : ℕ → Set Site}
  {N A : ℕ → Ω.Sub Unit}

variable (V) in
structure Four.Over (x : Four Ω) : Prop where
  source : V.const x.source
  kernel : V.field x.kernel
  top : V.const x.top
  bot : V.const x.bot
  pos : 0 < exc x.source x.kernel

theorem Four.Over.upper {x : Four Ω} (h : x.Over V) : V.const x.upper := Class.inf _ h.source h.top

theorem Four.Over.lower {x : Four Ω} (h : x.Over V) : V.const x.lower := Class.inf _ h.upper h.bot

theorem Four.Over.congr {x y : Four Ω} (h : x.Over V) (e : x.pair = y.pair) : y.Over V := by
  obtain ⟨g, rfl⟩ := Quotient.exact e
  obtain ⟨_, _, _, _, _⟩ := h
  constructor <;> simpa

def twist : (ℕ → Sys Ω) →* ℕ → Pair Ω := Pair.of.compLeft ℕ

def whole : (ℕ → Pair Ω) →* ℕ → Sys Ω := Pair.whole.compLeft ℕ

@[simp] theorem twist_apply (n) : twist X n = .of (X n) := rfl

@[simp] theorem whole_apply (n) : whole Q n = Pair.whole (Q n) := rfl

@[simp] theorem whole_twist : whole (twist X) = X := by ext; simp

abbrev pairs (x : ℕ → Four Ω) (n : ℕ) : Pair Ω := (x n).pair

variable (𝓕) in
structure IsMildOverVariety (Q : ℕ → Pair Ω) : Prop where
  «over» (n) {y : Four Ω} : Q n = y.pair → y.Over V
  mild : 𝓕.Mild (whole Q)

theorem fair_twist_of_mild (o : ∀ n, (X n).Over V.const V.field) (m : 𝓕.Mild X) : IsMildOverVariety 𝓕 (twist X) := by
  refine ⟨fun n y => ?_, by simpa⟩
  rw [twist_apply, ← (X n).sys_source]
  exact Four.Over.congr ⟨(o n).source, (o n).kernel, Class.top _, Class.bot _, (o n).pos⟩

theorem IsMildOverVariety.mul (q : IsMildOverVariety 𝓕 Q) (e : IsMildOverVariety 𝓕 E) : IsMildOverVariety 𝓕 (Q * E) := by
  refine ⟨fun n z => ?_, map_mul whole Q E ▸ q.mild.mul e.mild⟩
  obtain ⟨x, y, S, -, a, b, h, k⟩ := Pair.exists_two (Q n) (E n)
  have p := q.over n h.symm; have r := e.over n k.symm
  rw [Pi.mul_apply, ← h, ← k, Pair.pair_mul a b]
  exact Four.Over.congr ⟨Class.inf _ p.1 r.1, Class.sup _ p.2 r.2, Class.inf _ p.3 r.3, Class.sup _ p.4 r.4,
    (mul_pos p.5 r.5).trans_eq (excess_inf_sup_of_on_compl₂ a.1 a.2 b.1 b.2).symm⟩

theorem exists_pairs (Q : ℕ → Pair Ω) (c : ∀ n, (S n).Countable) : ∃ x : ℕ → Four Ω, (∀ n, (x n).SubquotientOn (S n)ᶜ) ∧ pairs x = Q := by
  choose x T _ d o e using fun n => (Q n).exists_off (c n)
  exact ⟨x, fun n => (o n).mono (d n).subset_compl_left, funext e⟩

variable (𝓕) in
def weight (X Y : ℕ → Sys Ω) : ℝ := 𝓕.lim (fun n => (Y n).rank / (X n).rank) * 𝓕.dim Y

variable (𝓕) in
def mass (Q : ℕ → Pair Ω) : ℝ := weight 𝓕 (whole Q) (fun n => Pair.upper (Q n)) - weight 𝓕 (whole Q) fun n => (Q n).lower

theorem weight_mul (y : 𝓕.Over Y) (X Z : ℕ → Sys Ω) : weight 𝓕 (X * Y) (Z * Y) = 𝓕.lim (fun n => (Z n).rank / (X n).rank) * 𝓕.dim (Z * Y) :=
  congrArg (lim · * _) <| Filter.map_congr <| y.mono fun n y => by simp [mul_div_mul_right _ _ y.pos.ne']

variable (𝓕) in
abbrev part (x : ℕ → Four Ω) (N : ℕ → Ω.Sub Unit) (Y : ℕ → Sys Ω := 1) : ℝ := 𝓕.dimOf (fun n => exc (x n).source (x n).kernel) N (fun n => (x n).kernel) Y

variable (V) in
def IsQuot (Q C : ℕ → Pair Ω) : Prop := ∀ n, ∃ (x : Four Ω) (B : _), V.const B ∧ x.pair = Q n ∧ Four.pair { x with bot := x.bot ⊔ B } = C n

theorem IsQuot.mul (h : IsQuot V Q C) (E) : IsQuot V (Q * E) (C * E) := fun n => by
  obtain ⟨x, B, c, p, q⟩ := h n
  obtain ⟨R, r, a⟩ := x.exists_on
  obtain ⟨T, t, b, -⟩ := Sys.exists_sites B B
  obtain ⟨y, U, -, d, o, e⟩ := (E n).exists_off (r.union t)
  replace o := o.mono d.subset_compl_left
  replace a := a.mono (Set.subset_union_left (t := T))
  refine ⟨x * y, B, c, by rw [Pi.mul_apply, ← p, ← e, Pair.pair_mul a o], ?_⟩
  rw [Pi.mul_apply, ← q, ← e, Pair.pair_mul (x := { x with bot := x.bot ⊔ B }) ⟨a.1, a.2, a.3, Class.sup _ a.4 (On.inr b)⟩ o]
  exact congrArg _ (by ext1 <;> simp [sup_right_comm])

theorem IsQuot.isMildOverVariety_of_isQuot (h : IsQuot V Q C) (q : IsMildOverVariety 𝓕 Q) : IsMildOverVariety 𝓕 C := by
  choose x B c a b using h
  obtain rfl := funext a; obtain rfl := funext b
  exact ⟨fun n _ => Four.Over.congr { q.over n rfl with bot := Class.sup _ (q.over n rfl).bot (c n) }, q.mild⟩

variable (𝓕) in
def loss (X : ℕ → Sys Ω) (E Q : ℕ → Pair Ω) : ℝ := mass 𝓕 (Q * E) - mass 𝓕 (Q * twist X) + mass 𝓕 Q

variable (𝓕) in
structure IsCut (X : ℕ → Sys Ω) (E : ℕ → Pair Ω) : Prop where
  fair : IsMildOverVariety 𝓕 E
  whole_eq : whole E = X
  nonneg {P : ℕ → Pair Ω} : IsMildOverVariety 𝓕 P → 0 ≤ loss 𝓕 X E P

variable [Complete Ω] [V.HasWidths]

namespace IsMildOverVariety

variable (q : IsMildOverVariety 𝓕 (pairs x))

include q

theorem tempered (c : ∀ n, V.const (N n)) (l : ∀ n, N n ≤ (x n).source) : 𝓕.Tempered (fun n => exc (x n).source (x n).kernel) N fun n => (x n).kernel :=
  Family.Tempered.mono (Family.Sized.tempered ⟨fun n => (q.over n rfl).pos, fun n => (q.over n rfl).source, fun n => (q.over n rfl).kernel, 1, by simp⟩
    fun _ => q.mild.modest) c l

theorem upper : 𝓕.Tempered (fun n => exc (x n).source (x n).kernel) (fun n => (x n).upper) fun n => (x n).kernel :=
  q.tempered (fun n => (q.over n rfl).upper) fun _ => inf_le_left

theorem lower : 𝓕.Tempered (fun n => exc (x n).source (x n).kernel) (fun n => (x n).lower) fun n => (x n).kernel :=
  q.upper.mono (fun n => (q.over n rfl).lower) fun _ => inf_le_left

theorem mass_twist (y : 𝓕.Over Y) : mass 𝓕 (pairs x * twist Y) = part 𝓕 x (fun n => (x n).upper) Y - part 𝓕 x (fun n => (x n).lower) Y := by
  have a := weight_mul y (whole (pairs x))
  rw [part, part, q.upper.dimOf_eq y, q.lower.dimOf_eq y, mass, map_mul, whole_twist]
  simp only [Pi.mul_apply, twist_apply, map_mul, Pair.upper_of, Pair.lower_mul, Pair.upper_pair, Pair.lower_pair]
  exact (congrArg₂ _ (a _) (a _)).trans (by simp)

theorem mass_eq : mass 𝓕 (pairs x) = part 𝓕 x (fun n => (x n).upper) - part 𝓕 x (fun n => (x n).lower) := by
  simpa only [_root_.map_one, mul_one] using q.mass_twist .one

end IsMildOverVariety

theorem IsMildOverVariety.mass_congr (q : IsMildOverVariety 𝓕 Q) (e : 𝓕.Equivalent X Y) : mass 𝓕 (Q * twist X) = mass 𝓕 (Q * twist Y) := by
  obtain ⟨x, -, rfl⟩ := exists_pairs Q fun _ => Set.countable_empty
  simp only [q.mass_twist e.left, q.mass_twist e.right, part, q.upper.dimOf_congr e, q.lower.dimOf_congr e]

theorem IsQuot.mass_le (h : IsQuot V Q C) (q : IsMildOverVariety 𝓕 Q) : mass 𝓕 C ≤ mass 𝓕 Q := by
  have f := h.isMildOverVariety_of_isQuot q
  choose x B c a b using h
  obtain rfl := funext a; obtain rfl := funext b
  rw [q.mass_eq, f.mass_eq]
  exact sub_le_sub_left (f.lower.dimOf_mono .one q.lower.source fun _ => inf_le_inf_left _ le_sup_left) _

@[simps] def cut (g : Copy V) (N : ℕ → Ω.Sub Unit) (n : ℕ) : Four Ω := ⟨g.source n, g.kernel n, ⊤, N n⟩

theorem IsMildOverVariety.mass_sub (q : IsMildOverVariety 𝓕 (pairs x)) {g : Copy V} (h : IsMildOverVariety 𝓕 (pairs (cut g N))) (a : ∀ n, (x n).SubquotientOn (S n)) (o : g.Off S) (b : ∀ n, On (S n)ᶜ (N n))
    (l : ∀ n, N n ≤ g.source n) : mass 𝓕 (pairs x * twist g.sys) - mass 𝓕 (pairs x * pairs (cut g N)) =
      letI d N := 𝓕.dimOf ((fun n => exc (x n).source (x n).kernel) * g.rank) N fun n => (x n).kernel ⊔ g.kernel n
      d (fun n => (x n).upper ⊓ N n ⊔ (x n).lower ⊓ g.source n) - d fun n => (x n).lower ⊓ g.source n := by
  replace b (n) : (cut g N n).SubquotientOn (S n)ᶜ := ⟨On.compl (g.on_source n) (o.2 n), On.compl (g.on_kernel n) (o.2 n), Class.top _, b n⟩
  have m : pairs x * pairs (cut g N) = pairs (x * cut g N) := funext fun n => Pair.pair_mul (a n) (b n)
  have u : (fun n => exc ((x * cut g N) n).source ((x * cut g N) n).kernel) = (fun n => exc (x n).source (x n).kernel) * g.rank :=
    funext fun n => excess_inf_sup_of_on_compl₂ (a n).1 (a n).2 (b n).1 (b n).2
  have w {N : ℕ → Ω.Sub Unit} (k) := 𝓕.dimOf_mul (N := N) (κ := fun n => exc (x n).source (x n).kernel) (Y := 1) o k fun n => (a n).2
  have up (n) : ((x * cut g N) n).upper = (x n).upper ⊓ g.source n := Four.upper_mul.trans (by simp [Four.upper])
  have lo (n) : ((x * cut g N) n).lower = (x n).upper ⊓ N n ⊔ (x n).lower ⊓ g.source n :=
    (Four.lower_mul (a n) (b n)).trans (by simp [Four.lower, Four.upper, l, sup_comm])
  simp only [pow_unit, mul_one] at w
  have r := m ▸ q.mul h
  rw [m, r.mass_eq, q.mass_twist (Y := g.sys) h.mild.over]
  simp only [part, u, up, lo, ← w fun n => (a n).upper, ← w fun n => (a n).lower]
  exact sub_sub_sub_cancel_left ..

theorem isCut_of_image {f : ℕ → Ω.Map Unit Unit} (h : IsMildOverVariety 𝓕 (pairs e)) (g : Copy V) (o : ∀ n, (e n).SubquotientOn (g.sites n)) (null : 𝓕.Null g.sys)
    (rank : ∀ n, g.rank n = exc (e n).source (e n).kernel) (top : ∀ n, (e n).top = ⊤) (bot : ∀ n, (e n).bot = (f n).image (g.source n))
    (c : Carries V f g.source g.kernel (fun n => (e n).source) fun n => (e n).kernel) (on : ∀ n, On (g.sites n) (f n).graph) :
    IsCut 𝓕 (whole (pairs e)) (pairs e) := by
  refine ⟨h, rfl, fun {Q} q => ?_⟩
  obtain ⟨x, a, rfl⟩ := exists_pairs Q g.countable
  have b (n) : (e n).SubquotientOn (g.sites n)ᶜᶜ := by simpa using o n
  have m : pairs x * pairs e = pairs (x * e) := funext fun n => Pair.pair_mul (a n) (b n)
  have r := m ▸ q.mul h
  let G : Copy V := ⟨_, _, _, g.countable, fun n => (h.over n rfl).1, fun n => (h.over n rfl).2, fun n => (o n).1, fun n => (o n).2⟩
  have O : G.Off fun n => (g.sites n)ᶜ := ⟨fun n => (h.over n rfl).pos, fun _ => disjoint_compl_left⟩
  have off : g.Off fun n => (g.sites n)ᶜ := ⟨fun n => rank n ▸ O.pos n, O.2⟩
  have u : (fun n => exc (x n).source (x n).kernel) * G.rank = fun n => exc ((x * e) n).source ((x * e) n).kernel :=
    funext fun n => (excess_inf_sup_of_on_compl₂ (a n).1 (a n).2 (b n).1 (b n).2).symm
  have w : g.rank = G.rank := funext rank
  have keep {n} {N : Ω.Sub Unit} (k : On (g.sites n)ᶜ N) := image_le_of_off (on n) k disjoint_compl_right
  have take {n} {N : Ω.Sub Unit} (k : On (g.sites n)ᶜ N) : (f n).image (N ⊓ g.source n) ≤ N ⊓ (e n).source :=
    ((f n).gc.monotone_l.map_inf_le ..).trans (inf_le_inf (keep k) (c.source n))
  have t := q.upper.mul_pow off (fun n => (a n).upper) (fun n => (a n).2) null.mild
  have small {N : ℕ → Ω.Sub Unit} (t : 𝓕.Tempered (fun n => exc (x n).source (x n).kernel) N fun n => (x n).kernel) (k) :=
    (𝓕.dimOf_mul (Y := 1) off k fun n => (a n).2).trans (t.dimOf_congr (null.mul .one).equivalent)
  have wide {N : ℕ → Ω.Sub Unit} (k) := 𝓕.dimOf_mul (N := N) (κ := fun n => exc (x n).source (x n).kernel) (Y := 1) O k fun n => (a n).2
  simp only [w, u, pow_unit, mul_one] at t small wide
  simp only [show ∀ n, G.source n = (e n).source from fun _ => rfl, show ∀ n, (x n).kernel ⊔ G.kernel n = ((x * e) n).kernel from fun _ => rfl] at wide
  have up (n) : ((x * e) n).upper = (x n).upper ⊓ (e n).source := Four.upper_mul.trans (by simp [Four.upper, top])
  have t' := r.upper
  simp only [up] at t'
  have D : Inside V (fun n => (x n).lower ⊓ (e n).source) fun n => (x n).upper ⊓ (e n).source :=
    ⟨fun n => Class.inf _ (q.lower.source n) (G.const n), fun _ => inf_le_inf_right _ inf_le_left⟩
  have k := t.dimOf_image_sup_le .one t' (T := fun n => (x n).lower ⊓ g.source n)
    ⟨c.const, fun n => take (a n).upper, fun n => (f n).gc.l_sup.trans_le (sup_le_sup (keep (a n).2) (c.kernel n))⟩ ⟨t.source, fun _ => le_rfl⟩
    ⟨fun n => Class.inf _ (q.lower.source n) (g.const n), fun _ => inf_le_inf_right _ inf_le_left⟩ D
  have l := (t'.mono (N' := (fun n => (f n).image ((x n).upper ⊓ g.source n)) ⊔ _) (fun n => Class.sup _ ((c.const n).image (t.source n)) (D.const n))
    fun n => sup_le (take (a n).upper) (D.le n)).dimOf_mono .one r.lower.source fun n => (Four.lower_mul (a n) (b n)).trans_le <| by
      have := Dims.le_image_inf_pow (on n) (g.on_source n) (a n).upper
      simp only [pow_unit, ← bot, inf_comm (g.source n)] at this
      exact sup_le (le_sup_of_le_right (inf_le_inf_left _ inf_le_left)) (le_sup_of_le_left (le_trans (by unfold Four.lower; order) this))
  rw [(sup_eq_right (a := fun n => (f n).image ((x n).lower ⊓ g.source n))).2 fun n => take (a n).lower, small q.upper fun n => (a n).upper,
    small q.lower fun n => (a n).lower, wide fun n => (a n).lower] at k
  rw [loss, m, r.mass_eq, q.mass_eq, q.mass_twist h.mild.over, show whole (pairs e) = G.sys from rfl]
  simp only [part, up]
  linarith [wide fun n => (a n).upper]

end

end SteinbergRankThree.Picard.Modules.Count
