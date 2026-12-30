import Gln.GaussianModel.SteinbergForms.Descent.Shadows.KernelFunctor
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Lattice

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Lin.Sub Function Kernel

variable {Ω : Lin} {J I Λ : Type} [Preorder J] [DecidableEq I] [DecidableEq Λ] {F : Family Ω J Λ} {l : Λ} {j : Λ → ℤ} {n : ℤ} {S : J} {a v m : ℕ} {N : ℝ}

set_option quotPrecheck false in
local notation:max "time" F:max l:max j:max m:max => Family.twist F (j + Pi.single (M := fun _ => ℤ) l m)

theorem update_add (m : ℤ) : update j l (j l + m) = j + Pi.single l m := by ext k; by_cases e : k = l <;> simp [e]

theorem single_succ (m : ℕ) : j + Pi.single l ((m + 1 : ℕ) : ℤ) = j + Pi.single l (m : ℤ) + Pi.single l 1 := by simp [Pi.single_add, add_assoc]

theorem grow_cycles (m : ℕ) : F.grow l ((time F l j m).cycles n S) ≤ (time F l j (m + 1 : ℕ)).cycles n S := by
  exact sup_le (inf_le_inf_right _ (F.sub_mono (by simp [Pi.single_add]) n S)) ((F.monomial (by simp) (single_succ m).ge).map_cycles n S)

theorem grow_bounds (m : ℕ) : F.grow l ((time F l j m).bounds n S) ≤ (time F l j (m + 1 : ℕ)).bounds n S := by
  exact sup_le (map_mono _ (F.sub_mono (by simp [Pi.single_add]) _ S)) ((F.monomial (by simp) (single_succ m).ge).map_bounds n S)

variable (F l j n S) in
@[ext] structure Ray where
  sub : ℕ → Ω.Sub F.ι
  bounds_le (m : ℕ) : (time F l j m).bounds n S ≤ sub m
  le_cycles (m : ℕ) : sub m ≤ (time F l j m).cycles n S
  grow_le (m : ℕ) : F.grow l (sub m) ≤ sub (m + 1)

variable (F l j N) in
def Window : Prop := ∀ m : ℤ, |(m : ℝ)| ≤ N → F.Exact (j + Pi.single l m) l

theorem Window.triple (w : Window F l j N) {a b c : ℤ} (p : a ≤ b) (q : b ≤ c) (lo : -N ≤ a) (hi : c ≤ N) : F.Triple j l (j l + a) (j l + b) (j l + c) :=
  ⟨by omega, by omega, fun i x y => by
    simpa [← update_add] using w (i - j l) (abs_le.2 ⟨lo.trans (Int.cast_le.2 (by omega)), hi.trans' (Int.cast_le.2 (by omega))⟩)⟩

theorem convex_nat {f : ℕ → ℝ} (le : a ≤ v) (h : ∀ i, 2 * f (i + 1) ≤ f i + f (i + 1 + 1)) : v * f a ≤ (v - a) * f 0 + a * f v := by
  simpa [gap] using gap_nonneg (f := fun i => f i.toNat) (a := 0) (b := a) (c := v) (by omega) (by omega) fun i z _ => by
    lift i to ℕ using z; exact h i

namespace Ray

instance : PartialOrder (Ray F l j n S) := .lift sub fun _ _ => Ray.ext

instance : Lattice (Ray F l j n S) where
  sup U V := ⟨fun m => U.sub m ⊔ V.sub m, fun m => le_sup_of_le_left (U.bounds_le m), fun m => sup_le (U.le_cycles m) (V.le_cycles m),
    fun m => (F.gc l).l_sup.trans_le (sup_le_sup (U.grow_le m) (V.grow_le m))⟩
  inf U V := ⟨fun m => U.sub m ⊓ V.sub m, fun m => le_inf (U.bounds_le m) (V.bounds_le m), fun m => inf_le_of_left_le (U.le_cycles m),
    fun m => ((F.gc l).monotone_l.map_inf_le ..).trans (inf_le_inf (U.grow_le m) (V.grow_le m))⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ a b m := sup_le (a m) (b m)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ a b m := le_inf (a m) (b m)

instance : BoundedOrder (Ray F l j n S) where
  top := ⟨fun m => (time F l j m).cycles n S, fun _ => (F.twist _).bounds_le n S, fun _ => le_rfl, grow_cycles⟩
  bot := ⟨fun m => (time F l j m).bounds n S, fun _ => le_rfl, fun _ => (F.twist _).bounds_le n S, grow_bounds⟩
  le_top := le_cycles
  bot_le := bounds_le

theorem bot_sub (m) : (⊥ : Ray F l j n S).sub m = (time F l j m).bounds n S := rfl

theorem top_sub (m) : (⊤ : Ray F l j n S).sub m = (time F l j m).cycles n S := rfl

variable (U : Ray F l j n S)

theorem iterate_le (m k) : (F.grow l)^[k] (U.sub m) ≤ U.sub (m + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ((F.gc l).monotone_l ih).trans (U.grow_le _)

theorem le_iterate (m k) : U.sub m ≤ (F.shrink l)^[k] (U.sub (m + k)) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans ((F.gc l).monotone_u.iterate k ((F.gc l).le_u (U.grow_le _)))

def span (X : Ω.Sub F.ι) (h : X ≤ (time F l j (0 : ℕ)).cycles n S) : Ray F l j n S where
  sub m := (F.grow l)^[m] X ⊔ (time F l j m).bounds n S
  bounds_le _ := le_sup_right
  le_cycles m := sup_le (((F.gc l).monotone_l.iterate m h).trans (((⊤ : Ray F l j n S).iterate_le 0 m).trans (by rw [zero_add]; rfl)))
    ((F.twist _).bounds_le n S)
  grow_le m := (F.gc l).l_sup.trans_le (sup_le_sup (iterate_succ_apply' ..).ge (grow_bounds m))

variable [Ranked Ω]

def rank (m : ℕ) (U : Ray F l j n S) : ℝ := rk (U.sub m) - rk ((time F l j m).bounds n S)

theorem isRank (m) : IsRank (rank m : Ray F l j n S → ℝ) :=
  ⟨sub_self _, fun l => sub_le_sub_right (rk_mono (l m)) _, fun U V => by
    have : rk ((U ⊔ V).sub m) + rk ((U ⊓ V).sub m) = _ := rk_sup_add_inf (U.sub m) (V.sub m)
    unfold rank; linarith⟩

theorem rank_top (m) : (⊤ : Ray F l j n S).rank m = (time F l j m).h n S := ((time F l j m).h_eq n S).symm

variable (w : Window F l j N)
include w

theorem before (lo : m ≤ N) (hi : a ≤ N) : (a + m) * U.rank 0 - m * U.rank a ≤ a * (time F l j (-m)).h n S ∧
    m * ((⊤ : Ray F l j n S).rank a - U.rank a) - (a + m) * ((⊤ : Ray F l j n S).rank 0 - U.rank 0) ≤ a * (time F l j (-m)).h (n + 1) S := by
  have t := w.triple (a := -m) (b := (0 : ℕ)) (c := a) (by omega) (by omega) (by simpa) (by simpa)
  have key {n} (U : Ray F l j n S) : (a + m) * rk (U.sub 0) ≤ a * rk ((time F l j (-m)).cycles n S) + m * rk (U.sub a) := by
    have := t.cospan n S (Y := U.sub a) (by rw [update_add]; exact U.le_cycles a)
    rw [update_add] at this
    grw [U.le_iterate 0 a]; simpa using this
  have b := t.bounds n S
  have s := t.sub n S
  have e k : rk (F.sub k n S) = rk ((F.twist k).cycles n S) + rk ((F.twist k).bounds (n + 1) S) := by
    rw [Cx.bounds_succ]; exact (rk_exact ..).symm
  have z := key (⊥ : Ray F l j (n + 1) S)
  simp only [bot_sub] at z
  simp only [gap, e] at b s
  rw [update_add, update_add, update_add] at b s
  simp only [rank_top, Cx.h_eq]; unfold rank
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Nat.cast_zero (R := ℝ)] at b s
  constructor <;> linarith [key U]

theorem after (le : a ≤ m) (hi : m ≤ N) : (m - a) * U.rank 0 - m * U.rank a ≤ a * (time F l j m).h (n - 1) S ∧
    m * ((⊤ : Ray F l j n S).rank a - U.rank a) - (m - a) * ((⊤ : Ray F l j n S).rank 0 - U.rank 0) ≤ a * (time F l j m).h n S := by
  have t := w.triple (a := (0 : ℕ)) (b := a) (c := m) (by omega) (by omega) (by simpa using m.cast_nonneg.trans hi) (by simpa)
  have key {n} (U : Ray F l j n S) : (m - a) * rk (U.sub 0) + a * rk ((time F l j m).bounds n S) ≤ m * rk (U.sub a) := by
    have := t.span n S (X := U.sub 0) (by rw [update_add]; exact U.bounds_le 0)
    rw [update_add (m : ℤ)] at this
    grw [← zero_add a, ← U.iterate_le 0 a]; simpa using this
  have b := t.cycles n S
  have s := t.sub (n - 1) S
  have e k : rk (F.sub k (n - 1) S) = rk ((F.twist k).cycles (n - 1) S) + rk ((F.twist k).bounds n S) := (rk_exact ..).symm
  have z := key (⊤ : Ray F l j (n - 1) S)
  simp only [top_sub] at z
  simp only [gap, e] at b s
  rw [update_add, update_add, update_add] at b s
  simp only [rank_top, Cx.h_eq]; unfold rank
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_zero (R := ℝ)] at b s
  constructor <;> linarith [key U]

theorem exists_correction (n S) (le : a ≤ v) (hi : v ≤ N) : ∃ β : ℝ, ∀ U : Ray F l j n S,
    (∃ V ≤ U, V.rank 0 = U.rank 0 ∧ a * V.rank v + (v - a) * U.rank 0 - v * U.rank a ≤ β) ∧
    ∃ V ≥ U, β ≤ a * U.rank v + (v - a) * V.rank 0 - v * V.rank a := by
  have ex (i : ℕ) (h : i ≤ v) := w i (by simpa using (Nat.cast_le.2 h).trans hi)
  refine ⟨v * rk ((time F l j a).bounds n S) - a * rk ((time F l j v).bounds n S) - (v - a) * rk ((time F l j (0 : ℕ)).bounds n S), fun U => ⟨?_, ?_⟩⟩
  · have sub m : (F.grow l)^[m] (U.sub 0) ≤ U.sub m := by simpa using U.iterate_le 0 m
    refine ⟨span _ (U.le_cycles 0), fun m => sup_le (sub m) (U.bounds_le m), congrArg (rk · - _) (sup_eq_left.2 (U.bounds_le 0)), ?_⟩
    have e : (span _ (U.le_cycles 0)).sub v = (F.grow l)^[v] (U.sub 0) := sup_eq_left.2 <| (F.bounds_add n S v fun i h => ex i h.le).trans_le <|
      (F.gc l).monotone_l.iterate v (by simpa [Cx.bounds] using U.bounds_le 0)
    have c := convex_nat (f := fun i => -rk ((F.grow l)^[i] (U.sub 0))) le fun i => by
      simp only [iterate_succ_apply']; linarith [F.rk_grow l ((F.grow l)^[i] (U.sub 0))]
    simp only [rank, e, iterate_zero_apply] at c ⊢
    linarith [mul_le_mul_of_nonneg_left (rk_mono (sub a)) v.cast_nonneg]
  have sub m : U.sub m ≤ (F.shrink l)^[v - m] (U.sub (max m v)) := by convert U.le_iterate m (v - m) using 3; omega
  refine ⟨⟨fun m => (F.shrink l)^[v - m] (U.sub (max m v)), fun m => (U.bounds_le m).trans (sub m), fun m => ?_, fun m => ?_⟩, sub, ?_⟩
  · have e (k : ℕ) : j + Pi.single l (m : ℤ) + Pi.single l (k : ℤ) = j + Pi.single l ((m + k : ℕ) : ℤ) := by simp [Pi.single_add, add_assoc]
    rw [F.cycles_eq (l := l) n S (v - m) fun i h => e i ▸ ex _ (by omega), e, show m + (v - m) = max m v by omega]
    exact (F.gc l).monotone_u.iterate _ (U.le_cycles _)
  · obtain h | h := le_or_gt v m
    · simpa [h, h.trans m.le_succ] using U.grow_le m
    rw [max_eq_right h.le, max_eq_right h, show v - m = v - (m + 1) + 1 by omega, iterate_succ_apply']; exact (F.gc l).l_u_le _
  have c := convex_nat (f := fun i => rk ((F.shrink l)^[i] (U.sub v))) (v.sub_le a) fun i => by
    simp only [iterate_succ_apply']; linarith [F.rk_shrink l ((F.shrink l)^[i] (U.sub v))]
  simp only [rank, max_eq_right le, Nat.zero_max, Nat.sub_zero, Nat.cast_sub le, iterate_zero_apply] at c ⊢; linarith

end Ray

namespace Ray
section
variable {F' : Family Ω J Λ} (f : Map F F')

theorem map_grow (X : Ω.Sub F.ι) : (F.grow l X).map f.mat = F'.grow l (X.map f.mat) := by
  simp only [Family.grow, Lin.Sub.map_sup]; congr 1; ext; simp [f.move]

def push (U : Ray F l j n S) : Ray F' l j n S where
  sub m := (U.sub m).map f.mat ⊔ (time F' l j m).bounds n S
  bounds_le _ := le_sup_right
  le_cycles m := sup_le ((map_mono _ (U.le_cycles m)).trans ((f.twist _).map_cycles n S)) ((F'.twist _).bounds_le n S)
  grow_le m := (F'.gc l).l_sup.trans_le (sup_le_sup ((map_grow f _).ge.trans (map_mono _ (U.grow_le m))) (grow_bounds m))

def pull (U : Ray F' l j n S) : Ray F l j n S where
  sub m := (time F l j m).cycles n S ⊓ (U.sub m).comap f.mat
  bounds_le m := ((f.twist _).bounds_le_inf n S).trans (inf_le_inf_left _ (comap_mono _ (U.bounds_le m)))
  le_cycles _ := inf_le_left
  grow_le m := ((F.gc l).monotone_l.map_inf_le ..).trans <| inf_le_inf (grow_cycles m) <| map_le_iff.1 <|
    (map_grow f _).trans_le (((F'.gc l).monotone_l (map_le_iff.2 le_rfl)).trans (U.grow_le m))

theorem gc : GaloisConnection (push f : Ray F l j n S → _) (pull f) := fun U V => forall_congr' fun m =>
  ⟨fun h => le_inf (U.le_cycles m) (map_le_iff.1 (le_sup_left.trans h)), fun h => sup_le (map_le_iff.2 (h.trans inf_le_right)) (V.bounds_le m)⟩

theorem isLinear [Ranked Ω] (m) : IsLinear (rank m) (rank m) (push f : Ray F l j n S → _) (pull f) := ⟨gc f, fun U V => by
  have a : (push f U ⊔ V).sub m = (U.sub m).map f.mat ⊔ V.sub m := (sup_assoc ..).trans (congrArg _ (sup_eq_right.2 (V.bounds_le m)))
  have b : (U ⊓ pull f V).sub m = U.sub m ⊓ (V.sub m).comap f.mat := (inf_assoc ..).symm.trans (congrArg (· ⊓ _) (inf_eq_left.2 (U.le_cycles m)))
  simp only [rank, a, b]; linarith [rk_push f.mat (U.sub m) (V.sub m)]⟩

theorem push_pull (U : Ray F' l j n S) : push f (pull f U) = push f ⊤ ⊓ U := Ray.ext <| funext fun m => by
  show Lin.Sub.map _ (_ ⊓ _) ⊔ _ = (_ ⊔ _) ⊓ _
  rw [map_inf_comap, sup_comm, ← sup_inf_assoc_of_le _ (U.bounds_le m), sup_comm]; rfl

theorem pull_push (U : Ray F l j n S) : pull f (push f U) = U ⊔ pull f ⊥ := by
  refine le_antisymm (fun m x ⟨c, h⟩ => ?_) (sup_le ((gc f).le_u_l U) ((gc f).monotone_u bot_le))
  obtain ⟨_, ⟨y, u, rfl⟩, z, b, e⟩ := mem_sup.1 (mem_comap.1 h)
  exact mem_sup.2 ⟨y, u, x - y, ⟨sub_mem (H := (time F l j m).cycles n S) c (U.le_cycles m u), mem_comap.2 (by rwa [map_sub, ← e, add_sub_cancel_left])⟩, add_sub_cancel ..⟩

end

variable {K : Kernel Ω I Λ} {A E Q : Cx Ω (Finset I)} {S : Finset I} (f : A.Hom E) (g : E.Hom Q)

theorem pull_comp (U : Ray (value K Q) l j n S) : pull (onMap K (g.comp f)) U = pull (onMap K f) (pull (onMap K g) U) := by
  ext m x
  simp only [pull, mem_inf, mem_comap, onMap_comp]
  exact and_congr_right fun h => (and_iff_right (((onMap K f).twist _).map_cycles n S ⟨x, h, rfl⟩)).symm

theorem push_comp (U : Ray (value K A) l j n S) : push (onMap K (g.comp f)) U = push (onMap K g) (push (onMap K f) U) :=
  (gc (onMap K (g.comp f))).l_unique ((gc (onMap K f)).compose (gc (onMap K g))) (pull_comp f g)

theorem pull_inr : pull (onMap K f.inr) ⊥ = push (onMap K f) (⊤ : Ray _ l j n S) := Ray.ext (funext fun _ => kernel_inr K f _ n S)

theorem push_ofFibre : push (onMap K f.ofFibre) ⊤ = pull (onMap K f) (⊥ : Ray _ l j n S) := Ray.ext (funext fun _ => image_ofFibre K f _ n S)

theorem push_id : push (onMap K (.id E)) ⊤ = (⊤ : Ray _ l j n S) := top_unique fun _ x h => SetLike.le_def.1 le_sup_left ⟨x, h, onMap_id K x⟩

end Ray
end SteinbergForms.Descent.Shadow
