import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.StableHulls
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.ClassOrder
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeVolume

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Volume Grand.Count Filter Topology QuaternionForms
open Grand.Toric (points seg mem_points_seg)
open scoped Pointwise

variable {E : Type} [AddCommGroup E] [Module ℚ E] {ψ : E} {s t : ℚ}

def edge (ψ : E) (t : ℚ) : Set E := (· • ψ) '' Set.Icc 0 t

theorem edge_add (p : 0 ≤ s) (q : 0 ≤ t) (ψ : E) : edge ψ s + edge ψ t = edge ψ (s + t) := by
  simpa [edge, Set.Icc_add_Icc p q] using (Set.image_add (LinearMap.toSpanSingleton ℚ E ψ) (s := .Icc 0 s) (t := .Icc 0 t)).symm

theorem nsmul_seg (ψ : E) (j : ℕ) : j • points (seg ψ) = edge ψ j := by
  induction j with
  | zero => ext; simp [edge]
  | succ j e => rw [succ_nsmul, e, Nat.cast_succ, ← edge_add j.cast_nonneg zero_le_one]; exact congrArg _ (Set.ext fun _ => mem_points_seg)

omit [Module ℚ E] in
theorem nsmul_pair (ψ : E) (N : ℕ) : N • ({0, ψ} : Set E) = (· • ψ) '' Set.Iic N := by
  induction N with
  | zero => ext; simp [eq_comm]
  | succ N e =>
    rw [succ_nsmul, e]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨i, o, rfl⟩, _, rfl | rfl, rfl⟩
      exacts [⟨i, Nat.le_succ_of_le o, by simp⟩, ⟨i + 1, Nat.succ_le_succ o, succ_nsmul ..⟩]
    · rintro _ ⟨_ | i, o, rfl⟩
      exacts [⟨_, ⟨0, by simp, rfl⟩, 0, by simp⟩, ⟨_, ⟨i, Nat.le_of_succ_le_succ o, rfl⟩, ψ, by simp [succ_nsmul]⟩]

theorem edge_subset (p : 0 ≤ s) {N : ℕ} {a} (o : t ≤ (N + 1) * s) (l : s ≤ a) : edge ψ t ⊆ N • {0, s • ψ} + edge ψ a := by
  rintro _ ⟨x, ⟨z, m⟩, rfl⟩
  obtain ⟨i, le, lo, hi⟩ : ∃ i ≤ N, i * s ≤ x ∧ x ≤ (i + 1) * s := by
    replace o := m.trans o
    induction N with
    | zero => exact ⟨0, le_rfl, by simpa, o⟩
    | succ N e =>
      obtain c | c := le_total x ((N + 1) * s)
      exacts [(e c).imp fun _ => .imp_left Nat.le_succ_of_le, ⟨_, le_rfl, by simpa, o⟩]
  exact ⟨_, (nsmul_pair ..).ge ⟨i, le, rfl⟩, _, ⟨x - i * s, ⟨by linarith, by linarith⟩, rfl⟩, by dsimp only; module⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {𝒰 : Ultrafilter I} {𝓢 : Counting k 𝒰} {d : ℕ}
  {X Y G : Fam k 𝒰} {A B : Set E} (𝓜 : Monos E 𝓢.counter)

def Holds (X : Fam k 𝒰) (A : Set E) : Prop := ∃ W, (∀ n, Rep k (X.1 n) (W n)) ∧ 1 ≤ W ∧ 𝓜.Fills W A

omit [Module ℚ E] in
theorem exists_pencil (ψ : E) : ∃ G, Holds 𝓜 G {0, ψ} ∧ ∀ n, (G.1 n).size ≤ 2 * (G.1 n).rank := by
  obtain ⟨u, m⟩ := 𝓜.exists_mono ψ
  obtain ⟨v, -, a, b⟩ := 𝓜.inv m
  have (n : I) : ∃ a : Auto Ω, ofMap a.1 = u n :=
    let e := RingEquiv.ofBijective (ofMap (Ω := Ω)) ⟨fun f g e => DFunLike.ext _ _ fun x => funext fun _ => DFunLike.congr_fun e (x ()), ofMap_surjective⟩
    ⟨Units.map e.symm.toMonoidHom ⟨u n, v n, congrFun a n, congrFun b n⟩, e.apply_symm_apply _⟩
  choose a e using this
  have r n := e n ▸ rep_pairSys k (a n)
  exact ⟨⟨_, .of_forall fun n => (r n).over (x := 1) (by simp)⟩, ⟨1 ⊔ single u, r, le_sup_left, Monos.Fills.one.sup (.of_mono m)⟩,
    fun n => by simpa [Lower.cubeSys] using Lower.size_cubeSys (Exact.rich k) (fun (_ : Unit) n => matrixClass (a n)) n⟩

namespace Holds
variable {𝓜}

section
omit [Module ℚ E]

theorem one : Holds 𝓜 1 0 := ⟨1, fun _ => .one, le_rfl, .one⟩
theorem row (x : Holds 𝓜 X A) : X ∈ rows k 𝒰 := x.imp fun _ h => ⟨h.1, h.2.1⟩

theorem mul : Holds 𝓜 X A → Holds 𝓜 Y B → Holds 𝓜 (X * Y) (A + B) := fun ⟨V, r, o, f⟩ ⟨W, s, e, l⟩ => have ⟨g, a⟩ := exists_separatedFamilies_smul W V
  ⟨V * g • W, fun n => (r n).mul ((s n).copy _) (a.symm.1 n), o.trans (le_mul_of_one (one_le_copy e g) _), f.mul (l.copy g) a.symm⟩

theorem pow (x : Holds 𝓜 X A) : ∀ j : ℕ, Holds 𝓜 (X ^ j) (j • A)
  | 0 => by simpa using one
  | j + 1 => by rw [pow_succ, succ_nsmul]; exact (x.pow j).mul x

theorem sets (x : Holds 𝓜 X A) (U) : ∃ W, 𝓢.Spans 1 X W ∧ 1 ≤ W ∧ 𝓜.Fills W A ∧ Apt U W :=
  have ⟨W, r, o, f⟩ := x
  have ⟨g, a⟩ := exists_separatedFamilies_smul W U
  ⟨g • W, 𝓢.spans_of_rep (fun n => (r n).copy _) (one_le_copy o g), one_le_copy o g, f.copy g, a.symm⟩

theorem spans {V} (x : Holds 𝓜 X A) (o : 1 ≤ V) (f : 𝓜.Fills V A) : 𝓢.Spans 1 X V :=
  have ⟨_, s, _, l, _⟩ := x.sets ⊥; s.congr (Counting.share_of_one o) (l.sub f le_rfl) (f.sub l le_rfl)

theorem le (x : Holds 𝓜 X A) (y : Holds 𝓜 Y B) (l : A ⊆ B) : 𝓢.meter.HullLe₂ X Y :=
  have ⟨_, s, _, f, _⟩ := x.sets ⊥
  have ⟨_, t, _, g, _⟩ := y.sets ⊥
  s.le t one_ne_zero (f.sub g l)

end

theorem concave (x : Holds 𝓜 X (edge ψ t)) (p : 0 ≤ t) : 𝓢.meter.Concave X := fun C Λ₀ Λ₁ l₀ l₁ => by
  wlog pos : 0 < Λ₀ ∧ 0 < Λ₁ generalizing Λ₀ Λ₁
  · refine le_of_forall_pos_le_add fun ε e => ?_
    have l {Λ : ℝ} : Λ ≤ Λ + ε / 2 := by linarith
    linarith [this _ _ (l₀.trans l) (l₁.trans l) ⟨by positivity, by positivity⟩, 𝓢.meter.mono C l₀ l, 𝓢.meter.mono (X * (X * C)) l₁ l,
      𝓢.meter.le_add (X * C) (Λ := (Λ₀ + Λ₁) / 2) (Λ' := (Λ₀ + ε / 2 + (Λ₁ + ε / 2)) / 2) (by positivity) (by linarith)]
  obtain ⟨p₀, p₁⟩ := pos
  obtain ⟨W, w, -, f, -⟩ := x.sets ⊥
  obtain ⟨V, v, -, f', -⟩ := (x.mul x).sets ⊥
  obtain ⟨u', m'⟩ := 𝓜.exists_mono (t • ψ)
  obtain ⟨u, m, a⟩ := 𝓜.exists_mono_separatedFamilies_single (t • ψ) (W ⊔ single u')
  obtain ⟨Z, c, o, b⟩ := 𝓢.exists_sets C (W ⊔ V ⊔ single u ⊔ single u')
  obtain ⟨i, -, -, inv⟩ := 𝓜.inv m'
  have unit := 𝓢.counter.tail_single_mul p₀ i (single u' * Z)
  rw [← mul_assoc, ← map_mul, inv, map_one, one_mul] at unit
  have two := (f'.sub (f.sup (f.mono_mul m)) (by
    rw [edge_add p p]; exact (edge_subset p (N := 1) (by push_cast; linarith) le_rfl).trans (by rw [one_nsmul, Set.insert_eq, Set.union_add]; simp)) Z (by apt) (by apt)).tail_le p₁
  rw [sup_mul', mul_assoc] at two
  have := counter_concave (𝓒 := 𝓢.counter) (N := single u' * Z) (M := W * Z) (u := u) (Λ := (Λ₀ + Λ₁) / 2) (by apt) (f.2 _ ⟨t, ⟨p, le_rfl⟩, rfl⟩ _ m' Z (by apt) (by apt))
    (mul_assoc _ W Z ▸ (f.mono_mul m).2 _ ⟨_, rfl, _, ⟨0, ⟨le_rfl, p⟩, rfl⟩, by simp⟩ _ m' Z (by apt) (by apt)) p₀ p₁ (by ring)
  rw [← mul_assoc]
  linear_combination this + Λ₀ * unit + Λ₁ * two + c.tail p₀ + (v.mul c o (by apt)).tail p₁ - 2 * (w.mul c o (by apt)).tail (Λ := (Λ₀ + Λ₁) / 2) (by positivity)

end Holds

structure Cube (d : ℕ) where
  ψ : ℕ → E
  F : ℕ → Fam k 𝒰
  pos : 0 < d
  vol : ℝ
  vol_pos : 0 < vol
  one : ∀ i ≥ d, F i = 1
  holds (i : ℕ) : Holds 𝓜 (F i) (points (seg (ψ i)))
  cube {j : ℕ} {Λ : ℝ} : 0 < j → 0 ≤ Λ → 𝓢.meter ((∏ i ∈ .range d, F i) ^ j) Λ = min (vol * j ^ d) Λ
  𝒱 : Ultrafilter ℕ
  late : (𝒱 : Filter ℕ) ≤ atTop

def Ruled.tame {S : Type} [CommMonoid S] (R : Ruled S d) : Submonoid S := ⟨⟨{X | R.Tame X}, Ruled.Tame.mul⟩, Ruled.Tame.one⟩

namespace Cube
open Ruled
variable {𝓜} (Q : Cube 𝓜 d) {i e N j : ℕ} {δ : ℚ}

theorem pow (i) (j : ℕ) : Holds 𝓜 (Q.F i ^ j) (edge (Q.ψ i) j) := nsmul_seg (Q.ψ i) j ▸ (Q.holds i).pow j

abbrev ruled : Ruled (Fam k 𝒰) d where
  __ := Q
  h := 𝓢.meter
  W := ∏ i ∈ .range d, Q.F i
  prod := rfl
  dvd i := (lt_or_ge i d).elim (fun o => Finset.dvd_prod_of_mem _ (by simpa)) fun o => by simp [Q.one i o]
  concave i j := (Q.pow i j).concave j.cast_nonneg

theorem pencil_le (g : Holds 𝓜 G {0, δ • Q.ψ i}) (p : 0 ≤ δ) (o : N * δ ≤ j) : 𝓢.meter.HullLe₂ (G ^ N) (Q.F i ^ j) := (g.pow N).le (Q.pow i j) <| by
  rw [nsmul_pair]; rintro _ ⟨a, (l : a ≤ N), rfl⟩
  exact ⟨a * δ, ⟨by positivity, o.trans' (by gcongr)⟩, by dsimp only; module⟩

theorem tame_pencil (g : Holds 𝓜 G {0, δ • Q.ψ i}) (p : 0 ≤ δ) : Q.ruled.Tame G :=
  ((Tame.F i).pow ⌈δ⌉₊).of_le (by simpa using Q.pencil_le g p (N := 1) (by simpa using Nat.le_ceil δ))

theorem doubles (i) (j : ℕ) : (model k 𝒰).Doubles 𝓢.meter Q.ruled.tame (Q.F i ^ j) := by
  obtain ⟨G, g, s⟩ := exists_pencil 𝓜 ((j : ℚ) • Q.ψ i)
  have p := j.cast_nonneg (α := ℚ)
  refine ⟨G, Q.tame_pencil g p, by simpa using Q.pencil_le g p (N := 1) (j := j) (by simp), ((Q.pow i j).mul (Q.pow i j)).le ((Q.pow i j).mul g) ?_, .of_forall s⟩
  rw [edge_add p p]; exact (edge_subset p (N := 1) (by push_cast; linarith) le_rfl).trans (by rw [one_nsmul, add_comm])

theorem below_pencil (g : Holds 𝓜 G {0, δ • Q.ψ i}) (p : 0 ≤ δ) (o : N * δ = j) :
    Below e ((N : ℝ) • Q.ruled.cls G) ((j : ℝ) • Q.ruled.ruling i) ∧ Below e ((j : ℝ) • Q.ruled.ruling i) (Q.ruled.cls (G ^ N)) := by
  have x := Q.tame_pencil g p
  have f := Tame.F (R := Q.ruled) i
  refine ⟨((Below.le_pow x N).trans (.of_covers (f.pow j) (Q.pencil_le g p o.le))).trans (.pow_le f j),
    (Below.le_pow f j).trans (.of_ray (f.pow j) (x.pow N) fun t _ => .level (.trans (fine_le_of (.of_forall fun m => ?_)) (mul_one (ray (G ^ N) t) ▸ (f.pow ⌈δ⌉₊).const.mul_left _)))⟩
  simp only [Pi.mul_apply, ray, ← pow_mul, Pi.one_apply, mul_one]
  exact (Q.pow i _).le ((g.pow _).mul (Q.pow i _)) (edge_subset p (by push_cast; rw [← o]; linarith) (Nat.le_ceil δ))

theorem exists_pads (e) : ∃ l, (model k 𝒰).Pads (Q.ruled.hull e) Q.ruled.tame l ∧
    ∀ᶠ T in l, T.sys ∈ rows k 𝒰 ∧ Q.ruled.Tame T.sys ∧ Below e (Q.ruled.cls T.sys) 0 := by
  obtain ⟨l, p, -, a⟩ := Model.exists_pads (𝒜 := Q.ruled.tame) 𝓢.exists_base fun _ x _ => Tame.finite (R := Q.ruled) x
  obtain ⟨l, p, h⟩ := p.level (F := Q.F) (fun i => by simpa using Q.ruled.concave i 1) (Tame.F (R := Q.ruled)) Q.doubles d e
  have mul {X Y} (x : X ∈ rows k 𝒰 ∧ Q.ruled.Tame X ∧ Below e (Q.ruled.cls X) 0) (y : Y ∈ rows k 𝒰 ∧ Q.ruled.Tame Y ∧ Below e (Q.ruled.cls Y) 0) :
      X * Y ∈ rows k 𝒰 ∧ Q.ruled.Tame (X * Y) ∧ Below e (Q.ruled.cls (X * Y)) 0 :=
    ⟨mul_mem x.1 y.1, x.2.1.mul y.2.1, by simpa using (Below.mul_le x.2.1 y.2.1).trans (x.2.2.add y.2.2)⟩
  refine ⟨l, p, h _ fun B m _ => a.mono fun T t => mul ⟨t.2, Tame.one.of_le t.1, (Below.of_covers .one t.1).trans .one⟩ ?_⟩
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨i, m, rfl⟩ := m; exact ⟨(Q.holds i).row, .F i, .frozen (R := Q.ruled) m.1 m.2⟩
  | one => exact ⟨one_mem _, .one, .one⟩
  | mul _ _ _ _ x y => exact mul x y

end Cube
end FormsAsCovers.Blur.Long
