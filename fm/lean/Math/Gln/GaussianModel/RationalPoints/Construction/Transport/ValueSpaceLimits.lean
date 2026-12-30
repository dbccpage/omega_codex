import Gln.GaussianModel.RationalPoints.Construction.Transport.Pushforward
import Gln.GaussianModel.RationalPoints.Construction.Transport.GreatestValueSpaces
import Gln.GaussianModel.RationalPoints.Scalars.Matrix

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Lin.Sub Function Filter Topology
variable {k : Type} [Field k] [Ground k] {L K : Lin} [Ranked L] [Module k L.M] [Linear k L] [Ranked K] [Module k K.M] [Linear k K]
  {ι Ω F G : Type} [Finite ι] [Finite Ω] [Finite F] [Finite G] {z : F → tors k} {ξ η : LineBundle (M k)} {t : Fin 2 → ℤ}

def blocks (f : Matrix G F k) (N : L.Sub ((F × Ω) × ι)) : L.Sub ((G × Ω) × ι) := N.scalarMap₂ (kroneckerOneRight ι (kroneckerOneRight Ω f))

omit [Ground k] [Ranked L] in
theorem mem_blocks {f : Matrix G F k} {N : L.Sub ((F × Ω) × ι)} {y} :
    y ∈ blocks f N ↔ ∃ x ∈ N, (fun p => act f (fun a => x ((a, p.1.2), p.2)) p.1.1) = y := by simp [blocks]

theorem Fibres.Many.forget {W : Fibres k L ι} {r δ C : ℝ} {D : Adding L} {P} (h : W.Many t r δ D C) (l : D.Fin ≤ P) :
    W.Many t r δ ⟨P, fun _ => 0, by simp, by simp⟩ 0 := fun _ _ _ _ _ a b c d => (h a b c d).imp fun _ h => ⟨⟨l h.1.1, h.1.2, h.1.3⟩, h.2.1, by simp, h.2.2.2⟩

variable (k L) in
structure Layout where
  J : ℕ → Type
  [fintype : ∀ n, Fintype (J n)]
  (weight size : ∀ n, J n → ℝ)
  nonneg (n j) : 0 ≤ weight n j
  ι : ∀ n, J n → Type
  [finite : ∀ n j, Finite (ι n j)]
  fibres (n j) : Fibres k L (ι n j)
  Subsheaves₂ : ∀ n, J n → Class L
  unit : ℕ → ℕ+
  dvd (q) : ∀ᶠ n in hyperfilter ℕ, q ∣ unit n
  total : Tendsto (fun n => ∑ j, weight n j * size n j) (hyperfilter ℕ) (𝓝 1)

attribute [instance] Layout.fintype Layout.finite

namespace Layout
variable (W : Layout k L)

abbrev Offset (n : ℕ) : Type := offsets k (W.unit n * W.unit n)
abbrev Family (F : Type) : Type := ∀ n j, L.Sub ((F × W.Offset n) × W.ι n j)
abbrev bot : W.Family F := fun n j => (W.fibres n j).bot (·.2)

def sum (n : ℕ) (f : W.J n → ℝ) : ℝ := ∑ j, W.weight n j * f j

def Small (p : ℕ) (δ : ∀ n, W.J n → ℝ) : Prop := Tendsto (fun n => W.sum n (δ n) / W.unit n ^ p) (hyperfilter ℕ) (𝓝 0)

structure Scale (N : ℕ → ℕ+) (s : ℝ) : Prop where
  pos : 0 < s
  eq : ∀ᶠ n in hyperfilter ℕ, (N n : ℝ) = s * W.unit n
  dvd (q) : ∀ᶠ n in hyperfilter ℕ, N n * q ∣ W.unit n * W.unit n

structure Level (t : Fin 2 → ℤ) : Prop where
  one : ∃ j, t j = 1
  existsSmallFibreBound : ∃ δ, W.Small 2 δ ∧ ∀ n j, (W.fibres n j).HasSectionUpperBound t (W.size n j) 0 (δ n j)
  many : ∃ δ, W.Small 2 δ ∧ ∀ n j, 0 ≤ δ n j ∧ ∃ D C, D.Fin ≤ W.Subsheaves₂ n j ∧ (W.fibres n j).Many t (W.size n j) (δ n j) D C

structure Trivial : Prop where
  first : W.Level ![1, 0]
  second : W.Level ![0, 1]
  diff : W.Level ![1, -1]
  surface : ∃ δ, W.Small 2 δ ∧ ∀ n j, (W.fibres n j).Surface ![1, -1] ![0, 1] (W.size n j) (δ n j) (W.unit n ^ 2) (W.Subsheaves₂ n j)

variable (K) in
structure Limit where
  To {F : Type} [Finite F] : W.Family F → K.Sub F → Prop
  exists_lim {F : Type} [Finite F] {X : W.Family F} : (∀ n j, (W.fibres n j).Has (W.Subsheaves₂ n j) (·.2) (X n j)) → ∃ Y, To X Y
  sup {F : Type} [Finite F] {X X' : W.Family F} {Y Y'} : To X Y → To X' Y' → To (fun n j => X n j ⊔ X' n j) (Y ⊔ Y')
  kmap {F G : Type} [Finite F] [Finite G] {X : W.Family F} {Y} (f : Matrix G F k) : To X Y → To (fun n j => blocks f (X n j) ⊔ W.bot n j) (Y.scalarMap₂ f)
  tendsto {F : Type} [Finite F] {X : W.Family F} {Y} : To X Y →
    Tendsto (fun n => W.sum n fun j => exc (X n j) (W.bot n j) / Nat.card (W.Offset n)) (hyperfilter ℕ) (𝓝 (rk Y))

variable {W} {N : ℕ → ℕ+} {s : ℝ}

section
omit [Ranked L] [Module k L.M] [Linear k L]

omit [Ground k] in
theorem sum_mono {n} {f g : W.J n → ℝ} (l : ∀ j, f j ≤ g j) : W.sum n f ≤ W.sum n g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (l j) (W.nonneg n j)

omit [Ground k] in
theorem Small.tendsto {δ} (h : W.Small 2 δ) (a b : ℝ) :
    Tendsto (fun n => W.sum n fun j => W.size n j * a + δ n j / W.unit n ^ 2 * b) (hyperfilter ℕ) (𝓝 a) := by
  simpa [sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc] using (W.total.mul_const a).add (Tendsto.mul_const b h)

omit [Ground k] in
variable (W) in
theorem tendsto_unit : Tendsto (fun n => (W.unit n : ℝ)) (hyperfilter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun q => (W.dvd q.succPNat).mono fun _ d => q.le_succ.trans (PNat.le_of_dvd d))

omit [Ground k] in
variable (W) in
theorem scale_mul (H : ℕ+) : W.Scale (W.unit · * H) H :=
  ⟨by positivity, by simp [mul_comm], fun q => (W.dvd (H * q)).mono fun n h => mul_assoc _ H q ▸ mul_dvd_mul_left _ h⟩

theorem Scale.reach (h : W.Scale N s) (z : F → tors k) : ∀ᶠ n in hyperfilter ℕ, Reach (W.unit n * W.unit n) (N n) z := by
  have le {a b : ℕ+} (d : a ∣ b) : torsion k a ≤ torsion k b := fun x m => by obtain ⟨c, rfl⟩ := d; simp [mul_nsmul, mem_torsion.1 m]
  choose q pos e using fun a => mem_tors.1 (z a).2
  filter_upwards [h.dvd 1, eventually_all.2 fun a => h.dvd ⟨q a, pos a⟩, h.eq, W.tendsto_unit.const_mul_atTop h.pos (Ici_mem_atTop 10)] with n d d' eq big
  refine ⟨by exact_mod_cast (le_of_le_of_eq big eq.symm : (10 : ℝ) ≤ N n), le (by simpa using d), fun a => ?_⟩
  obtain ⟨x, eq⟩ := zsmul_surjective (a := N n) (by simp) (z a).1
  replace eq : (N n : ℕ) • x = z a := by simpa using eq
  exact ⟨⟨x, le (d' a) (mem_torsion.2 ((mul_nsmul ..).trans (eq ▸ e a)))⟩, eq⟩

end

namespace Limit
variable (Λ : W.Limit K) {X : W.Family F} {Y : K.Sub F} {δ : ∀ n, W.J n → ℝ} {a : ℝ}

theorem rk_le (h : Λ.To X Y) (small : W.Small 2 δ) (b : ℝ)
    (l : ∀ᶠ n in hyperfilter ℕ, ∀ j, exc (X n j) (W.bot n j) ≤ (W.size n j * a + δ n j / W.unit n ^ 2 * b) * Nat.card (W.Offset n)) : rk Y ≤ a :=
  le_of_tendsto_of_tendsto (Λ.tendsto h) (small.tendsto a b) (l.mono fun _ l => sum_mono fun j => (div_le_iff₀ (by simp)).2 (l j))

theorem le_rk (h : Λ.To X Y) (small : W.Small 2 δ) (b : ℝ)
    (l : ∀ᶠ n in hyperfilter ℕ, ∀ j, (W.size n j * a + δ n j / W.unit n ^ 2 * b) * Nat.card (W.Offset n) ≤ exc (X n j) (W.bot n j)) : a ≤ rk Y :=
  le_of_tendsto_of_tendsto (small.tendsto a b) (Λ.tendsto h) (l.mono fun _ l => sum_mono fun j => (le_div_iff₀ (by simp)).2 (l j))

protected theorem part (h : Λ.To X Y) (e : G → F) : Λ.To (fun n j => part (Prod.map e id) (X n j) ⊔ W.bot n j) (Y.map (.pull e)) := by
  convert Λ.kmap (scalarMatrixOf k fun x b => x (e b)) h using 4 <;> ext <;> simp [mem_blocks, mem_part, Prod.map]

def Val (t : Fin 2 → ℤ) (N : ℕ → ℕ+) (ξ : LineBundle (M k)) (z : F → tors k) (Y : K.Sub F) : Prop :=
  ∃ X, Λ.To X Y ∧ ∀ᶠ n in hyperfilter ℕ, ∀ j, (W.fibres n j).Pushed t (N n) ξ z (X n j)

variable [CharZero k] [Uncountable k] (sub : ∀ n j (ω : W.Offset n), W.Subsheaves₂ n j ((W.fibres n j).lo ω) ∧ (W.fibres n j).lo ω ≤ (W.fibres n j).hi ω)
include sub

theorem exists_val {D : ∀ n, W.J n → Adding L} {C : ∀ n, W.J n → ℝ} (one : ∃ j, t j = 1) (h : W.Scale N s) (e : Enough ξ z) (small : W.Small 2 δ)
    (many : ∀ n j, (D n j).Fin ≤ W.Subsheaves₂ n j ∧ (W.fibres n j).Many t (W.size n j) (δ n j) (D n j) (C n j))
    (lo : ∀ n j (ω : W.Offset n), (D n j).Fin ((W.fibres n j).lo ω)) :
    ∃ X Y, Λ.To X Y ∧ Λ.Val t N ξ z Y ∧ (∀ {G : Type} [Finite G] {f : G → F}, Injective f → Nat.card G ≤ ξ.deg → Nat.card G ≤ rk (Y.map (.pull f))) ∧
      (∀ n j, (D n j).Fin (X n j)) ∧
      ∀ᶠ n in hyperfilter ℕ, ∀ j, (D n j).deg (W.bot (F := F) n j) - (D n j).deg (X n j) ≤ Nat.card (W.Offset n) / N n ^ 2 * C n j := by
  classical
  choose! X has v deg large using fun n j (r : Reach (W.unit n * W.unit n) (N n) z) => (many n j).2.pushed one r e.inj e.pos e.le (lo n j)
  let X' : W.Family F := fun n j => if Reach (W.unit n * W.unit n) (N n) z then X n j else W.bot n j
  have has' n j : (W.fibres n j).Has (D n j).Fin (·.2) (X' n j) := by
    unfold X'; split
    exacts [has n j ‹_›, ⟨Class.pi _ fun _ => lo .., le_rfl, fun x m => mem_pi.2 fun a => (sub ..).2 (mem_pi.1 m a)⟩]
  obtain ⟨Y, y⟩ := Λ.exists_lim (X := X') fun n j => ⟨(many n j).1 (has' n j).1, (has' n j).2, (has' n j).3⟩
  refine ⟨X', Y, y, ⟨X', y, (h.reach z).mono fun n r j => by simpa [X', r] using v n j r⟩, fun {G} _ f i l => ?_, fun n j => (has' n j).1,
    (h.reach z).mono fun n r j => by simpa [X', r] using deg n j r⟩
  refine Λ.le_rk (Λ.part y f) small (-1 / s ^ 2) ?_
  filter_upwards [h.reach z, h.eq] with n r eq j
  refine le_trans (le_of_eq ?_) ((large n j r i l).trans (excess_mono₃ (by simp [X', r]) le_rfl))
  have := h.pos
  rw [eq]; field_simp; ring

def levelValueSpace (l : W.Level t) (h : W.Scale N s) : SectionValueSpace k K where
  Mem ξ _ _ := Λ.Val t N ξ
  bot {_ F _ _} := by
    obtain ⟨Y, y⟩ := Λ.exists_lim (X := W.bot (F := F)) fun n j =>
      ⟨Class.pi _ fun _ => (sub ..).1, le_rfl, fun x m => mem_pi.2 fun a => (sub ..).2 (mem_pi.1 m a)⟩
    obtain rfl : Y = ⊥ := by simpa [Layout.sum, eq_comm (a := (0 : ℝ))] using Λ.tendsto y
    exact ⟨_, y, .of_forall fun _ _ => Fibres.pushed_lo⟩
  sup := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, Λ.sup a a', by filter_upwards [b, b'] with n b b' j using (b j).sup (b' j)⟩
  map e := fun ⟨_, a, b⟩ => ⟨_, Λ.part a e, b.mono fun n b j => .sup (fun ω => (b j ω).part _ fun _ _ => id) Fibres.pushed_lo⟩
  mul {_ _ _ _ z Y g} := fun ⟨_, a, b⟩ m => by
    classical
    refine ⟨_, ⟨_, Λ.kmap (.diagonal fun a => g (z a)) a, b.mono fun n b j => .sup ((b j).mul m id fun y m => ?_) Fibres.pushed_lo⟩, fun x m => ⟨x, m, by simp⟩⟩
    exact (mem_blocks.1 m).imp fun x q => ⟨q.1, by simp [← q.2]⟩
  rk_le {ξ _ _ z _} := fun ⟨_, a, b⟩ i pos => by
    obtain ⟨δ, small, few⟩ := l.existsSmallFibreBound
    refine Λ.rk_le a small (1 / s ^ 2) ?_
    filter_upwards [h.reach z, h.eq, b] with n r eq b j
    refine ((few n j).pushed l.one r i (b j)).trans_eq ?_
    have := h.pos
    rw [max_eq_left (by positivity), eq]; field_simp; ring
  exists_large i pos le := by
    obtain ⟨δ, small, many⟩ := l.many
    obtain ⟨_, Y, -, v, l, -⟩ := Λ.exists_val sub (D := fun n j => ⟨W.Subsheaves₂ n j, fun _ => 0, by simp, by simp⟩) (C := 0) l.one h ⟨i, pos, le⟩ small
      (fun n j => ⟨le_rfl, let ⟨_, _, l, m⟩ := (many n j).2; m.forget l⟩) fun _ _ _ => (sub ..).1
    exact ⟨Y, v, l⟩

theorem values_le {N' s'} (l : W.Level t) (h : W.Scale N s) (h' : W.Scale N' s') (q : ℕ+) (e : ∀ᶠ n in hyperfilter ℕ, N' n = N n * q) :
    (Λ.levelValueSpace sub l h').values ξ (fun a => (q : ℕ) • z a) ≤ (Λ.levelValueSpace sub l h).values (cover q ξ) z := by
  simp only [SectionValueSpace.values_apply]
  rcases le_or_gt ξ.deg 0 with neg | pos
  · simp [SectionValueSpace.greatest_eq_bot _ neg]
  obtain ⟨G, _, w, f, big, rfl⟩ := exists_enough (ξ := cover q ξ) z (by simpa)
  rw [SectionValueSpace.greatest_comp _ big, SectionValueSpace.map_greatest (z := fun a => (q : ℕ) • w a)]
  obtain ⟨X, a, b⟩ := (Λ.levelValueSpace sub l h').mem_greatest (ξ := ξ) (z := fun a => (q : ℕ) • w a)
  exact map_mono _ (SectionValueSpace.le_full _ big ⟨X, a, by filter_upwards [b, e] with n b e j using .lift (e ▸ b j)⟩)

def tower (l : W.Level t) : Tower k K :=
  ⟨fun H => (Λ.levelValueSpace sub l (W.scale_mul H)).values, fun _ q _ _ _ _ => Λ.values_le sub l _ _ q (by simp [mul_assoc])⟩

def lines (h : W.Trivial) : Lines k K where
  axis := ![Λ.tower sub h.first, Λ.tower sub h.second]
  diff := Λ.tower sub h.diff
  square H ξ η a b F _ z ea eb pa pb i le := by
    classical
    have scale := W.scale_mul H
    obtain ⟨δ, small, surface⟩ := h.surface
    choose! X has large v using fun n j (r : Reach (W.unit n * W.unit n) (W.unit n * H) z) =>
      (surface n j).pushed (ξ := ξ) (η := η) r i (by omega) (by omega) (by omega)
    let X' : W.Family (F × F) := fun n j => if Reach (W.unit n * W.unit n) (W.unit n * H) z then X n j else W.bot n j
    obtain ⟨Y, y⟩ := Λ.exists_lim (X := X') fun n j => by
      unfold X'; split
      exacts [has n j ‹_›, ⟨Class.pi _ fun _ => (sub ..).1, le_rfl, fun x m => mem_pi.2 fun a => (sub ..).2 (mem_pi.1 m a)⟩]
    have key {t ζ} (l : W.Level t) (f : F → F × F) (big : Enough ζ z)
        (v : ∀ n j, Reach (W.unit n * W.unit n) (W.unit n * H) z → (W.fibres n j).Pushed t (W.unit n * H) ζ z (part (Prod.map f id) (X n j))) {x} (m : x ∈ Y) :
        (fun a => x (f a)) ∈ (Λ.levelValueSpace sub l scale).greatest ζ z := by
      rw [SectionValueSpace.greatest_eq _ big]
      exact (Λ.levelValueSpace sub l scale).le_full big (Y := Y.map (.pull f))
        ⟨_, Λ.part y f, (scale.reach z).mono fun n r j => .sup (by simpa [X', r] using v n j r) Fibres.pushed_lo⟩ (mem_map.2 ⟨x, m, by simp⟩)
    refine (Λ.le_rk y small (-((a + b) / H ^ 2 + 1 / H ^ 4)) ?_).trans (rk_mono fun x m => ⟨mem_tens.2 ⟨fun c => ?_, fun c => ?_⟩, mem_comap.2 ?_⟩)
    · filter_upwards [scale.reach z] with n r j
      refine le_trans (le_of_eq ?_) ((large n j r).trans (excess_mono₃ (by simp [X', r]) le_rfl))
      simp only [ea, eb]; push_cast; field_simp; ring
    · exact key h.diff (·, c) ⟨i, by omega, by omega⟩ (fun n j r => (v n j r).1 c) m
    · exact key h.second (c, ·) ⟨i, by omega, by omega⟩ (fun n j r => (v n j r).2.1 c) m
    · rw [Mat.pull_app]
      exact key h.first (fun a => (a, a)) ⟨i, by simp; omega, by simp; omega⟩ (fun n j r => (v n j r).2.2) m

end Limit
end Layout
end GaussianFoundations.Points.Construction.Transport
