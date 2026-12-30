import Gln.GaussianModel.Foundations.Laurent.Transport.Compression

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {γ : Type*} [MulAction Sym γ] {z : γ} {X X' Z : Ser F} {d e e' r : ℝ}

inductive Side | left | right

namespace Side

def mul {R : Type*} [Mul R] : Side → R → R → R | left, x, y => x * y | right, x, y => y * x
def flip : Side → Side | left => right | right => left
def sign : Side → ℝ | left => 1 | right => -1

instance instFinite : Finite Side := .of_surjective (cond · left right) (by rintro (_ | _); exacts [⟨true, rfl⟩, ⟨false, rfl⟩])

variable {R R' : Type} [OpField R] [OpField R'] (s : Side) (x y w : R)

@[simp] theorem left_mul : left.mul x y = x * y := rfl
@[simp] theorem right_mul : right.mul x y = y * x := rfl
@[simp] theorem left_sign : left.sign = 1 := rfl
@[simp] theorem right_sign : right.sign = -1 := rfl
@[simp] theorem flip_mul : s.flip.mul x y = s.mul y x := by cases s <;> rfl
@[simp] theorem flip_sign : s.flip.sign = -s.sign := by cases s <;> simp [flip]
@[simp] protected theorem one_mul : s.mul 1 x = x := by cases s <;> simp
@[simp] protected theorem mul_one : s.mul x 1 = x := by cases s <;> simp
@[simp] protected theorem zero_mul : s.mul 0 x = 0 := by cases s <;> simp
@[simp] protected theorem mul_zero : s.mul x 0 = 0 := by cases s <;> simp
theorem assoc : s.mul (s.mul x y) w = s.mul x (s.mul y w) := by cases s <;> simp [mul_assoc]
theorem eq_mul {x y : R} (h : Commute x y) : s.mul x y = x * y := by cases s <;> simp [h.eq]
@[simp] theorem copy (g : Sym) : g • s.mul x y = s.mul (g • x) (g • y) := by cases s <;> simp
@[simp] theorem image (φ : R →ₒ R') : φ (s.mul x y) = s.mul (φ x) (φ y) := by cases s <;> simp

theorem val (h : X ∈ Val d) (k : X' ∈ Val e) (l : r ≤ d + e := by linarith) : s.mul X X' ∈ Val r := by
  cases s; exacts [Val.mul_le h k, Val.mul_le k h]

end Side

theorem val_of_lt (h : ∀ ε > 0, X ∈ Val (r - ε)) : X ∈ Val r :=
  mem_val.2 ⟨Val.series (h 1 one_pos), fun n l => Val.coeff_eq_zero (h ((r - n) / 2) (by linarith)) (by linarith)⟩

variable {T T' W : Type*} [MeasurableSpace T] [MeasurableSpace T'] [MeasurableSpace W] {s : Side} {P : Label (Ser F) T} {f f' : T → ℝ} {B U : Set T}

theorem mul_of_subset (u : MeasurableSet U) (h : B ⊆ U) : P B * P U = P B := by
  by_cases b : MeasurableSet B
  exacts [by rw [P.mul b u, inter_eq_left.2 h], by simp [P.junk b]]

theorem val_of_subset (p : P B ∈ Val d) (u : MeasurableSet U) (h : B ⊆ U) (v : s.mul (P U) X ∈ Val r) : s.mul (P B) X ∈ Val (d + r) := by
  simpa only [← s.assoc, s.eq_mul (P.commute_apply ..), mul_of_subset u h] using s.val p v le_rfl

def Above (s : Side) (P : Label (Ser F) T) (X : Ser F) (f : T → ℝ) (e : ℝ) : Prop :=
  ∀ ⦃B r⦄, (∀ t ∈ B, r ≤ f t) → s.mul (P B) X ∈ Val (r - e)

theorem above_one (p : P.Poles d) : Above s P 1 (fun _ => 0) d := fun B r h => by
  obtain rfl | ⟨t, m⟩ := B.eq_empty_or_nonempty
  exacts [by simp, s.val (p B) Val.one (by linarith [h t m])]

namespace Above
variable (h : Above s P X f e)
include h

theorem mono (l : ∀ t, f' t - e' ≤ f t - e) : Above s P X f' e' := fun B r k =>
  Val.mono (h (r := r - e' + e) fun t m => by linarith [l t, k t m]) (by simp)

theorem val (l : ∀ t, r ≤ f t) : X ∈ Val (r - e) := by simpa using h (B := univ) fun t _ => l t

theorem mul (v : Z ∈ Val (-d)) : Above s P (s.mul X Z) f (e + d) := fun _ _ k => s.assoc _ X Z ▸ s.val (h k) v

theorem copy (g : Sym) : Above s (g • P) (g • X) f e := fun _ _ k => by simpa using Val.copy (g := g) (h k)

theorem image {φ : Ser F →ₒ Ser F'} (c : Scales φ d) : Above s (P.image φ) (φ X) (d * f ·) (d * e) := fun B r k => by
  simpa [mul_sub, mul_div_cancel₀, c.pos.ne'] using c.val (h fun t m => (div_le_iff₀' c.pos).2 (k t m))

theorem near [TopologicalSpace T] (c : Continuous f) {t} (l : r < f t) : ∀ᶠ B in (𝓝 t).smallSets, s.mul (P B) X ∈ Val (r - e) :=
  (eventually_smallSets_forall.2 ((c.tendsto t).eventually (eventually_ge_nhds l))).mono fun _ k => h k

end Above

variable [TopologicalSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T]

theorem val_of_local (s : Side) (h : ∀ t ∈ B, ∀ᶠ A in (𝓝 t).smallSets, MeasurableSet A → s.mul X' (s.mul (P A) X) ∈ Val r) :
    s.mul X' (s.mul (P B) X) ∈ Val r := by
  let φ : Ser F →+ Ser F := .mk' (fun Z => s.mul X' (s.mul Z X)) (by cases s <;> simp [mul_add, add_mul])
  have c : Continuous fun Z => s.mul X' (s.mul Z X) := by cases s <;> dsimp <;> fun_prop
  exact P.mem_of_local (S := (Val r).comap φ) ((isClosed_val r).preimage c) fun t m =>
    (eventually_smallSets.1 (h t m)).imp fun N k => ⟨k.1, fun A l => k.2 A (l.trans inter_subset_right)⟩

theorem above_of_local (p : P.Poles d) (h : ∀ t, ∃ U, IsOpen U ∧ t ∈ U ∧ s.mul (P U) X ∈ Val (f t - e)) : Above s P X f (e + d) := fun B r k => by
  refine s.one_mul (s.mul (P B) X) ▸ val_of_local s fun t m => ?_
  obtain ⟨U, o, u, v⟩ := h t
  filter_upwards [eventually_smallSets_subset.2 (o.mem_nhds u)] with A l _
  exact (s.one_mul (s.mul (P A) X)).symm ▸ Val.mono (val_of_subset (p A) o.measurableSet l v) (by linarith [k t m])

theorem Above.pairing (h : Above s P X f e) (k : Above s.flip P X' f' e') (c : Continuous f) (l : ∀ t, r + e + e' ≤ f t + f' t) :
    s.mul X' X ∈ Val r := val_of_lt fun ε p => by
  suffices s.mul X' (s.mul (P univ) X) ∈ Val (r - ε) by simpa
  refine val_of_local s fun t _ => ?_
  filter_upwards [eventually_smallSets_forall.2 ((c.tendsto t).eventually (eventually_abs_sub_lt _ (half_pos p)))] with A a _
  rw [← P.idem, ← s.eq_mul rfl, s.assoc, ← s.assoc, ← s.flip_mul _ X']
  exact s.val (k (r := r + e + e' - f t - ε / 2) (by grind)) (h (r := f t - ε / 2) (by grind))

theorem Above.glue {Q : Label (Ser F) W} {P' : Label (Ser F) T'} {f' : T' → ℝ} {g m g' m' S} (h : Above s P X f e) (k : Above s P' X' f' e')
    (c : Continuous f) (c' : Measurable f') (q : Q.map g m = P) (q' : Q.map g' m' = P') (a : X ⫫ P') (v : Q S ∈ Val (-d))
    (l : ∀ w ∈ S, r + d + e + e' ≤ f (g w) + f' (g' w)) : s.mul (Q S) (s.mul X X') ∈ Val r := val_of_lt fun ε p => by
  by_cases ms : MeasurableSet S; swap; · simp [Q.junk ms]
  suffices s.mul (Q S) (s.mul (P univ) (s.mul X X')) ∈ Val (r - ε) by simpa
  refine val_of_local s fun t _ => ?_
  filter_upwards [eventually_smallSets_forall.2 ((c.tendsto t).eventually (eventually_abs_sub_lt _ (half_pos p)))] with A n ma
  let B := {u | r + d + e + e' - f t - ε / 2 ≤ f' u}
  have mb : MeasurableSet B := measurableSet_le measurable_const c'
  have := s.val (r := r - ε) v (s.val (h (B := A) (r := f t - ε / 2) (by grind)) (k (B := B) fun _ => id) le_rfl)
  have b : s.mul (s.mul (Q S) (P A)) (P' B) = s.mul (Q S) (P A) := by
    subst q q'
    simp only [map_apply, ma, mb, s.eq_mul (Q.commute_apply ..), Q.mul ms (m ma)]
    exact mul_of_subset (m' mb) fun w i => by have := l w i.1; have := n _ i.2; grind
  have x : Commute X (P' B) := Apart.commute (by apart)
  rwa [s.assoc, ← s.assoc X, s.eq_mul x, x.eq, ← s.eq_mul x.symm, s.assoc, ← s.assoc, ← s.assoc, b, s.assoc] at this

def vl (X : Ser F) : ℝ := sSup {r | X ∈ Val r}

theorem mem_val_iff_le_vl (h : X ∈ series F) (n : X ≠ 0) : X ∈ Val r ↔ r ≤ vl X := by
  obtain ⟨k, -, e⟩ := exists_order h n
  simp only [vl, e, Iic_def, csSup_Iic]

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {l m' n m : Label (Ser F) G} {A A' B B' : Set G}

def Square (l m' n m : Label (Ser F) G) : Prop :=
  ∃ P : Label (Ser F) (G × G × G), P.map (·.1) = l ∧ P.map (·.2.1) = m' ∧ P.map (·.2.2) = n ∧ P.map (fun p => p.1 * p.2.1 * p.2.2) = m

theorem square_of_comp {l m n p q k : Link (Ser F) G} (h₁ : l.Comp m p) (h₂ : m.Comp n q) (h₃ : p.Comp n k) {a b a' b' : Frame} (ab : a ⫫ b)
    (ab' : a' ⫫ b') (h : (a, b) ⫫ (a', b')) : Square (l a a') (m a' b') (n b' b) (k a b) := by
  simp only [prod_apart, apart_prod] at h
  obtain ⟨⟨i, j⟩, u, v⟩ := h
  obtain ⟨P, x, y, z⟩ := exists_triple (h₁ i u ab').commute (Apart.labels (v := n b' b) (by apart)) (h₂ ab' j.symm v.symm).commute
  refine ⟨P, x, y, z, ?_⟩
  rw [← (h₃ u ab v.symm).eq, ← (h₁ i u ab').eq, ← x, ← y, ← z]; simp

theorem square_of_iso {Y Y' : Cover (Ser F) G} {m} (i : Y.IsIso Y' m) {a b a' b' : Frame} (ab : a ⫫ b) (ab' : a' ⫫ b') (h : (a, b) ⫫ (a', b')) :
    Square (Y a a') (m a' b') (Y' b' b) (m a b) := square_of_comp i.left i.right i.right ab ab' h

namespace Square
variable (q : Square l m' n m)
include q

theorem above {f f' k : G → ℝ} {d₁ d₂ d₃} (h : Above s m X f e) (h' : Above s m' X' f' e') (c : Continuous f) (c' : Continuous f') (a : X ⫫ m')
    (p₁ : m.Poles d₁) (p₂ : l.Poles d₂) (p₃ : n.Poles d₃) (w : ∀ x ∈ A, ∀ y ∈ A', ∀ g, k (x * g * y) ≤ f (x * g * y) + f' g) :
    Above s m (s.mul (l A * n A') (s.mul X X')) k (d₁ + d₂ + d₃ + e + e') := fun B r b => by
  by_cases ma : MeasurableSet A; swap; · simp [l.junk ma]
  by_cases ma' : MeasurableSet A'; swap; · simp [n.junk ma']
  by_cases mb : MeasurableSet B; swap; · simp [m.junk mb]
  obtain ⟨P, x, y, z, u⟩ := q
  have v := s.val (r := -(d₁ + d₂ + d₃)) (p₁ B) (Val.mul (p₂ A) (p₃ A'))
  have : s.mul (m B) (l A * n A') = P {p | p.1 * p.2.1 * p.2.2 ∈ B ∧ p.1 ∈ A ∧ p.2.2 ∈ A'} := by
    subst x z u
    simp (disch := measurability) only [map_apply, s.eq_mul (P.commute_apply ..), P.mul]; rfl
  rw [← s.assoc]; rw [this] at v ⊢
  exact h.glue h' c c'.measurable u y a v fun p i => by linarith [b _ i.1, w _ i.2.1 _ i.2.2 p.2.1]

theorem commute : Commute (l A) (m B) ∧ Commute (l A) (m' B') ∧ Commute (n A') (m B) ∧ Commute (n A') (m' B') ∧ Commute (m B) (m' B') := by
  obtain ⟨P, rfl, rfl, rfl, rfl⟩ := q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply commute_map

theorem absorb (o : IsOpen A') (w : ∀ x ∈ A, ∀ g ∈ B', ∀ y, x * g * y ∈ B → y ∈ A') : m B * (l A * n A') * m' B' = m B * l A * m' B' := by
  by_cases ma : MeasurableSet A; swap; · simp [l.junk ma]
  by_cases mb' : MeasurableSet B'; swap; · simp [m'.junk mb']
  by_cases mb : MeasurableSet B; swap; · simp [m.junk mb]
  have := o.measurableSet
  obtain ⟨P, rfl, rfl, rfl, rfl⟩ := q
  simp (disch := measurability) only [map_apply, P.mul]
  congr 1; ext p; grind

end Square
end GaussianFoundations.Laurent.Dirichlet
