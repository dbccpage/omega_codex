import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.DeepSheafVanishing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.BoundedUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseMajorant
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open Filter Topology Fibres FormsAsCovers.Tests
open Grand (Chain Exponent HasField)
open Grand.Limit (Divisors IsConvex units majorant majorant_pos SizeLE)
open FormsAsCovers.Graph (IsChains)
open FormsAsCovers.Infinity.True (pull)
variable {P Q ι : Type} {n d : ℕ}

inductive Term (α : Type) | zero | of (a : α) | sub (s t : Term α) | sup (s t : Term α)
  deriving Countable

def Term.eval (f : ι → ℝ) : Term ι → ℝ
  | zero => 0
  | of a => f a
  | sub s t => s.eval f - t.eval f
  | sup s t => max (s.eval f) (t.eval f)

theorem Term.eval_zero (t : Term ι) : t.eval 0 = 0 := by induction t <;> simp [eval, *]

def lattice (f : P → ι → ℝ) : AddSubgroup (P → ℝ) := .ofSub (.range fun (t : Term ι) p => t.eval (f p)) ⟨_, .zero, rfl⟩ <| by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨s.sub t, rfl⟩

theorem exists_max {p : (Q → ℝ) → Prop} {b} {f : ι → Q → ℝ} (sup : ∀ {u v}, p u → p v → p (u ⊔ v)) (pb : p b) (s : Finset ι) (h : ∀ i ∈ s, p (f i)) :
    ∃ T, p T ∧ b ≤ T ∧ (∀ i ∈ s, f i ≤ T) ∧ ∀ q, T q = b q ∨ ∃ i ∈ s, T q = f i q := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨b, by simpa⟩
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨T, a, b, c, e⟩ := ih h.2
    exact ⟨_, sup h.1 a, le_sup_of_le_right b, (Finset.forall_mem_cons ..).2 ⟨le_sup_left, fun i m => le_sup_of_le_right (c i m)⟩, fun q => by
      specialize e q; dsimp; clear * - e; grind⟩

variable [Divisors P] {X : Summit.Model P d} {B : (convex P).Convex} {c : P → Chain n} {υ f Z A : P → ℝ} {L : List (P → ℝ)}

theorem exists_doubling (m : A ∈ Deg B) : ∃ k : ℕ, ∀ (n : ℕ) G, (convex P).Dominates (((n + 1) ^ 2 : ℝ) • A) G → (convex P).Dominates ((2 ^ (n + k) : ℝ) • B.1) G := by
  obtain ⟨x, dom⟩ := m
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt x one_lt_two
  have sq (n : ℕ) : ((n + 1) ^ 2 + 2 : ℝ) ≤ 2 ^ n * 4 := by induction n with | zero => norm_num | succ n i => push_cast; rw [pow_succ 2]; nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨k + 2, fun n G h => h.mono ?_⟩
  convert add_mem ((convex P).Convex.smul_mem (sq_nonneg (n + 1 : ℝ)) dom.2) ((convex P).Convex.smul_mem (r := 2 ^ (n + (k + 2)) - (n + 1) ^ 2 * x)
    (by grw [l, (le_add_of_nonneg_right two_pos.le).trans (sq n)]; exact le_of_eq (by ring)) B.2) using 1
  module

variable (X B c υ f L) in
structure Ready [NeZero d] (S : Set (Exponent n)) (v : Exponent n) : Prop where
  spare : Transport.IsSpare X
  lines : ∀ v ∈ υ :: L, v ∈ units P ∧ |v| ∈ Deg B
  fibre : f ∈ Deg B ∧ IsConvex f
  charts : ∀ φ ∈ S, ∃ k ψ, (X.val k · ψ) = fun p => (c p).val φ
  pencil : ∀ φ ∈ S, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ H in polars P, X.IsBig H.1 → IsPencil X H (slow (fun p => (c p).val φ - ε * (c p).val v) υ L) f

theorem Ready.points [NeZero d] {S v} (r : Ready X B c υ f L S v) (w) (m : w ∈ υ :: L) : w ⊔ 0 ∈ Deg B :=
  let ⟨x, y⟩ := r.lines w m; deg_le (H := ⟨_, (dominates_abs x).convex⟩) y ⟨1, by simpa using dominates_abs x⟩

set_option maxHeartbeats 800000 in
theorem exists_stage [HasField n] [Countable ι] (k : IsChains c) (unit : υ ∈ units P) (o : ℕ) {Φ : Chain n → Prop} {F : ι → Chain n → ℝ} (a v : Exponent n)
    (fills : ∀ {Q : Type} [Divisors Q] {c : Q → Chain n}, IsChains c → ∀ i, Fills c {q | Φ (c q)} (F i <| c ·))
    (eZ : ∀ p, Z p = min (max ((c p).val a) 0) (max ((c p).val v) 0)) :
    ∃ B₀, Exact.IsBase o c υ B₀ ∧ ∃ S : Set (Exponent n), S.Countable ∧ ∀ {d} [NeZero d] {X : Summit.Model P d} {B f L}, Ready X B c υ f L S v → B₀ ∈ Deg B → f ⊓ Z = 0 →
      ∃ V, Stage X B V Z υ f L ∧ ∀ i U, (∀ p, 0 < Z p → Φ (c p) ∧ U p = F i (c p) ∧ Z p ≤ U p) → Nears X B V Z U υ f L := by
  classical
  obtain ⟨Q, _, O, ρ, c', υ', pulls, k', unit', same, off, base⟩ := Exact.exists_base k unit o
  have ε0 (j : ℕ) : 0 < ((j.factorial : ℝ) ^ 2)⁻¹ := by positivity
  choose M s below fill using fun i => (fills k' i).imp fun _ h j => h _ (ε0 j)
  let S : Set (Exponent n) := insert a (insert v (⋃ i, ⋃ j, s i j))
  have count : S.Countable := ((Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Finset.countable_toSet _).insert _).insert _
  have := count.to_subtype
  let gen (c : Chain n) (υ : ℝ) (x : Option (S × ℕ)) : ℝ := x.elim υ fun x => c.val x.1 - (x.2 : ℝ)⁻¹ * c.val v
  have val (φ) : (fun q => (c' q).val φ) ∈ (convex Q).Convex := unit_convex (k'.unit φ)
  have div (t : Term _) : (fun q => t.eval (gen (c' q) (υ' q))) ∈ (convex Q).Div := by
    induction t with
    | zero => exact zero_mem _
    | of x => cases x; exacts [Space.mem_div (unit_convex unit'), sub_mem (Space.mem_div (val _)) ((convex Q).Div.smul_mem _ (Space.mem_div (val v)))]
    | sub _ _ a b => exact sub_mem a b
    | sup _ _ a b => exact Space.sup_div a b
  have abs : |fun q => (c' q).val v| ∈ (convex Q).Convex := (dominates_abs (k'.unit v)).convex
  have pt := (convex Q).sup_mem (unit_convex unit') (zero_mem _)
  let b (j : ℕ) : Q → ℝ := ((j.factorial : ℝ) ^ 2)⁻¹ • |fun q => (c' q).val v| + υ' ⊔ 0
  have cb (j) : b j ∈ (convex Q).Convex := add_mem ((convex Q).Convex.smul_mem (ε0 j).le abs) pt
  obtain ⟨C, size⟩ : ∃ C, ∀ j, SizeLE (b j) C := (Divisors.exists_le (add_mem abs pt)).imp fun C l j q => le_trans (abs_le_abs_of_nonneg (by dsimp [b]; positivity)
    (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 j.factorial_pos)))) _)) (l q)
  choose T good low top cases using fun i j => exists_max (p := fun u => IsConvex u ∧ SizeLE u (max C (M i))) (f := fun φ q => (c' q).val φ)
    (fun x y => ⟨Divisors.sup_mem x.1 y.1, fun q => abs_max_le_max_abs_abs.trans (max_le (x.2 q) (y.2 q))⟩) ⟨cb j, (size j).mono (le_max_left ..)⟩ (s i j)
    fun φ m => ⟨val φ, (below i j φ m).1.mono (le_max_right ..)⟩
  choose A big using fun i => FormsAsCovers.Tests.Global.exists_absorb (f := fun j => T i j + b j) (M := max C (M i) + C) (m := 0) (fun j => Divisors.add_mem (good i j).1 (cb j)) fun j q => by
    exact (norm_add_le _ _).trans ((add_le_add ((good i j).2 q) (size j q)).trans (by simp [add_mul]))
  have dom (i) (j : ℕ) : (convex Q).Dominates (((j + 1) ^ 2 : ℝ) • A i) (T i j - b j) :=
    (dominates_add (dominates_self (good i j).1) (dominates_neg (dominates_self (cb j)))).mono (big i j)
  obtain ⟨H, mW, mA, mV⟩ := ((polars_mem (Space.mem_div ((convex Q).Convex.add_mem (x := majorant) Divisors.majorant_mem abs))).and
    ((eventually_countable_forall.2 fun i => polars_mem (u := A i) (Space.mem_div (by simpa using (dom i 0).convex))).and
      (eventually_countable_forall.2 fun t => polars_mem (div t)))).exists
  refine ⟨_, base H H.2, S, count, fun {d _ X B f L} r mB apart => ?_⟩
  have lift {x : ℝ} {A u} (h : (convex Q).Dominates (x • A) u) : (convex P).Dominates (x • pull O ρ A) (pull O ρ u) := by
    refine ⟨Set.mem_of_eq_of_mem ?_ (pulls _ h.1), Set.mem_of_eq_of_mem ?_ (pulls _ h.2)⟩ <;> ext p <;> by_cases m : p ∈ O <;> simp [pull, m]
  have deg {u} (m : u ∈ Deg H) : pull O ρ u ∈ Deg B := deg_le (H := ⟨_, pulls H H.2⟩) mB (m.imp fun _ => lift)
  have mem (φ : S) (j : ℕ) : (fun p => (c p).val φ - (j : ℝ)⁻¹ * (c p).val v) ∈ lattice fun p => gen (c p) (υ p) := ⟨.of (some (φ, j)), rfl⟩
  have leg (φ : S) : (fun p => max ((c p).val φ) 0) ∈ (lattice fun p => gen (c p) (υ p)) ∧ IsLeg X fun p => max ((c p).val φ) 0 :=
    ⟨⟨.sup (.of (some (φ, 0))) .zero, by simp [Term.eval, gen]⟩, let ⟨k, ψ, e⟩ := r.charts φ φ.2; ⟨k, ψ, fun p => (max_comm ..).trans (congrArg _ (congrFun e p).symm)⟩⟩
  refine ⟨lattice fun p => gen (c p) (υ p), ⟨?_, ?_, ⟨_, (leg ⟨a, .inl rfl⟩).1, _, (leg ⟨v, .inr (.inl rfl)⟩).1, (leg _).2, (leg _).2, (funext eZ).symm⟩, ⟨.of none, rfl⟩,
    fun w m => let ⟨x, y⟩ := r.lines w m; ⟨x, y, r.points w m⟩,
    ⟨r.fibre.1, r.fibre.2, apart⟩, r.spare⟩, fun i U hU => ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun p => ?_) (deg (mV t))
    by_cases m : p ∈ O
    · simp [pull, m, same]
    · rw [pull, Set.indicator_of_notMem m]; exact .trans (congrArg t.eval (funext (by rintro (_ | _) <;> simp [gen, off p m]))) t.eval_zero
  · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s.sup t, rfl⟩
  have pW : 0 ≤ pull O ρ (majorant + |fun q => (c' q).val v|) := Set.indicator_nonneg fun p _ => add_nonneg (majorant_pos _).le (abs_nonneg _)
  refine ⟨_, deg mW, pW, (exists_doubling (deg (mA i))).imp fun _ double j => ?_⟩
  have inS (φ : s i j) : φ.1 ∈ S := .inr (.inr (Set.mem_iUnion₂.2 ⟨i, j, φ.2⟩))
  choose e pencil pos small using fun φ : s i j => ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    ((r.pencil φ (inS φ)).and (Ioc_mem_nhdsGT (ε0 j)))).exists
  have pG : 0 ≤ pull O ρ (T i j - b j) := Set.indicator_nonneg fun p _ => sub_nonneg.2 (low i j _)
  refine ⟨Finset.univ.image fun (φ : s i j) p => (c p).val φ - (e φ : ℝ)⁻¹ * (c p).val v, _, Finset.forall_mem_image.2 fun φ _ =>
    ⟨sub_mem (k.unit φ) (Submodule.smul_mem _ (e φ : ℝ)⁻¹ (k.unit v)), mem ⟨φ, inS φ⟩ _, fun p q => ?_, pencil φ⟩, pG, double j _ (lift (dom i j)), fun p => ?_, fun p => ?_⟩
  · have := (below i j φ φ.2).2 (ρ p)
    simp only [Set.mem_ofPred, same, ← (hU p q).2.1] at this
    exact (sub_le_self _ (mul_nonneg (by positivity) ((lt_max_iff.1 (lt_min_iff.1 (q.trans_eq (eZ p))).2).resolve_right (lt_irrefl _)).le)).trans (this (hU p q).1)
  · rw [Finset.sum_apply]
    refine Set.indicator_apply_le' (fun _ => ?_) fun _ => Finset.sum_nonneg fun _ _ => le_sup_right
    obtain z | ⟨φ, m, z⟩ := cases i j (ρ p)
    · exact (sub_eq_zero.2 z).trans_le (Finset.sum_nonneg fun _ _ => le_sup_right)
    refine le_trans (le_sup_of_le_left ?_) (Finset.single_le_sum (f := fun u : P → ℝ => ((u - υ ⊔ 0) ⊔ 0) p) (fun _ _ => le_sup_right)
      (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨φ, m⟩)))
    have : (e ⟨φ, m⟩ : ℝ)⁻¹ * (c p).val v ≤ ((j.factorial : ℝ) ^ 2)⁻¹ * |(c p).val v| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_right (small _) (abs_nonneg _))
    simp only [Function.comp, Pi.sub_apply, z, b, Pi.add_apply, Pi.smul_apply, Pi.abs_apply, Pi.sup_apply, Pi.zero_apply, same, smul_eq_mul]; linarith
  obtain q | q := le_or_gt (Z p) 0
  · exact (sub_nonpos.2 (le_sup_of_le_right q)).trans (add_nonneg (mul_nonneg (ε0 j).le (pW p)) (pG p))
  have m : p ∈ O := by_contra fun m => by simp [eZ, off p m] at q
  obtain ⟨φ, o, l⟩ := fill i j (ρ p) (by simpa [same] using (hU p q).1)
  have := top i j φ o (ρ p)
  simp only [same, ← (hU p q).2.1] at l this
  simp only [pull, Set.indicator_of_mem m, Function.comp, Pi.sub_apply, b, Pi.add_apply, Pi.smul_apply, Pi.abs_apply, Pi.sup_apply, Pi.zero_apply, same, smul_eq_mul]
  linarith [(hU p q).2.2]

end FormsAsCovers.Summit.Hecke
