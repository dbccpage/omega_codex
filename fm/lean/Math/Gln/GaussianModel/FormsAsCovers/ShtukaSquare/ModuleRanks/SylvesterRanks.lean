import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule Filter Topology
open scoped ENNReal NNReal
variable {𝔻 𝔼 R R' Λ ι : Type} [AddCommGroup 𝔻] [AddCommGroup 𝔼] [Ring R] [Ring R'] [Ring Λ] {𝓡 𝓡' : Graded 𝔻 R} {𝓢 : Graded 𝔼 R'} {ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞}
  {N N' : SubquotientModule₂ 𝔻 R Λ} {A A' B B' C : 𝔻 → Submodule Λ N.V} {G : Gauge Λ} {f : 𝔻 → N.V →ₗ[Λ] N'.V} {𝓓 : Finset 𝔻}

abbrev SubquotientModule₂.mod (N : SubquotientModule₂ 𝔻 R Λ) (A B : 𝔻 → Submodule Λ N.V) : SubquotientModule₂ 𝔻 R Λ := { N with top := A, bot := B }

theorem SubquotientModule₂.Over.mod (h : N.Over 𝓡) (a : N.Stable 𝓡 A) (b : N.Stable 𝓡 B) : (N.mod A B).Over 𝓡 := ⟨h.1, a, b⟩

theorem SubquotientModule₂.Over.isHom (h : (N.mod A B).Over 𝓡) (k : (N.mod A' B').Over 𝓡) (a : A ≤ A' ⊔ B') (b : A ⊓ B ≤ B') : (N.mod A B).IsHom (N.mod A' B') 𝓡 fun _ => .id :=
  ⟨h, k, fun x => a _ x, fun x y => b _ ⟨x, y⟩, by simp⟩

theorem isRank_sum (Z : Finset ι) {ρ : ι → SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞} (h : ∀ i, IsRank 𝓡 (ρ i)) : IsRank 𝓡 fun N => ∑ i ∈ Z, ρ i N where
  onto a b := Finset.sum_le_sum fun i _ => (h i).onto a b
  iso a b c := Finset.sum_le_sum fun i _ => (h i).iso a b c
  ext a b c := (Finset.sum_le_sum fun i _ => (h i).ext a b c).trans Finset.sum_add_distrib.le
  sum a b := Finset.sum_add_distrib.ge.trans (Finset.sum_le_sum fun i _ => (h i).sum a b)

theorem isRank_lim {l : Filter ι} [l.NeBot] {σ : ι → SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞} (h : ∀ i, IsRank 𝓡 (σ i)) (k : ∀ N, Tendsto (σ · N) l (𝓝 (ρ N))) : IsRank 𝓡 ρ where
  onto a b := le_of_tendsto_of_tendsto' (k _) (k _) fun i => (h i).onto a b
  iso a b c := le_of_tendsto_of_tendsto' (k _) (k _) fun i => (h i).iso a b c
  ext a b c := le_of_tendsto_of_tendsto' (k _) ((k _).add (k _)) fun i => (h i).ext a b c
  sum a b := le_of_tendsto_of_tendsto' ((k _).add (k _)) (k _) fun i => (h i).sum a b

namespace IsRank
variable (r : IsRank 𝓡 ρ)
include r

theorem mono (l : 𝓡 ≤ 𝓡') : IsRank 𝓡' ρ :=
  ⟨fun h => r.onto (h.mono l), fun h => r.iso (h.mono l), fun h k => r.ext (h.mono l) (k.mono l), fun h k => r.sum (h.mono l) (k.mono l)⟩

theorem const_mul (c : ℝ≥0∞) : IsRank 𝓡 (c * ρ ·) :=
  ⟨fun a b => by grw [r.onto a b], fun a b i => by grw [r.iso a b i], fun a b l => by grw [← mul_add, ← r.ext a b l], fun a b => by grw [← mul_add, r.sum a b]⟩

theorem pull {p Φ} (k : 𝓡.Maps 𝓢 p Φ) : IsRank 𝓢 fun N : SubquotientModule₂ 𝔼 R' Λ => ρ (N.pull p Φ) where
  onto h o := r.onto (h.pull k) (h.onto_pull k o)
  iso h o i := r.iso (h.pull k) (h.onto_pull k o) (h.into_pull k i)
  ext h a l := r.ext (h.pull k) (a.pull k) fun _ => l _
  sum h h' := r.sum (h.pull k) (h'.pull k)

theorem mod_le (h : N.Over 𝓡) (a : N.Stable 𝓡 A) (b : N.Stable 𝓡 B) (x : N.top ≤ A ⊔ B) (y : A ≤ N.top ⊔ B) (z : N.top ⊓ N.bot ≤ B) : ρ (N.mod A B) ≤ ρ N :=
  r.onto (SubquotientModule₂.Over.isHom (N := N) h (h.mod a b) x z) fun t => (h.mod a b).part_le.trans (by simpa using y t)

theorem mod_eq (h : N.Over 𝓡) (a : N.Stable 𝓡 A) (b : N.Stable 𝓡 B) (x : N.top ≤ A ⊔ B) (y : A ≤ N.top ⊔ B) (z : N.top ⊓ N.bot ≤ B) (w : N.top ⊓ B ≤ N.bot) :
    ρ (N.mod A B) = ρ N := (r.mod_le h a b x y z).antisymm <|
  r.iso (SubquotientModule₂.Over.isHom (N := N) h (h.mod a b) x z) (fun t => (h.mod a b).part_le.trans (by simpa using y t)) fun t _ i j => w t ⟨h.part_le i, j⟩

theorem quot_le (h : N.Over 𝓡) (a : N.Stable 𝓡 A) : ρ (N.quot A) ≤ ρ N := r.mod_le h h.top (h.bot.sup a) le_sup_left le_sup_left (inf_le_right.trans le_sup_left)

theorem sup_bot (h : N.Over 𝓡) : ρ (N.sub (N.top ⊔ N.bot)) = ρ N :=
  r.mod_eq h (h.top.sup h.bot) h.bot (le_sup_left.trans le_sup_left) le_rfl inf_le_right inf_le_right

theorem congr (h : N.Over 𝓡) {act} (e : ∀ {a b s}, s ∈ 𝓡.sec (b - a) → act a b s = N.act a b s) : ρ { N with act } = ρ N := by
  have k : SubquotientModule₂.Over { N with act } 𝓡 := ⟨⟨fun x y => by simp only [e x, e y, e (add_mem x y), h.add x y],
    fun x y => by simp only [e x, e y, e (Graded.mul_mem' x y), h.mul x y]⟩, fun _ _ _ m => by simpa only [e m] using h.top m, fun _ _ _ m => by simpa only [e m] using h.bot m⟩
  have hom : N.IsHom { N with act } 𝓡 fun _ => .id := ⟨h, k, mem_sup_left, fun _ => id, fun m => by simp [e m]⟩
  have onto : N.Onto { N with act } fun _ => .id := fun t => k.part_le.trans (by simp)
  exact (r.onto hom onto).antisymm (r.iso hom onto fun _ _ _ => id)

theorem cut {𝔞} (i : 𝓡.IsIdeal 𝔞) : IsRank 𝓡 fun N => ρ (N.cut 𝔞) where
  onto h o := r.onto (h.cut i) o.cut
  iso h o j := r.iso (h.cut i) o.cut (h.into_cut i.subset o j)
  ext {N A} h a l := (r.ext (h.cut i) a l).trans <| add_le_add
    (r.mod_le ((h.sub a).cut i) a (h.cut i).bot le_sup_left le_sup_left (inf_le_right.trans (sup_le_sup_left (fun _ => SubquotientModule₂.ideal_mono (N := N) le_rfl l) _)))
    (congrArg (fun B => ρ (N.mod N.top B)) (sup_right_comm ..)).le
  sum h k := (r.sum (h.cut i) (k.cut i)).trans (congrArg ρ SubquotientModule₂.cut_prod).ge

theorem triangle (h : N.Over 𝓡) (a : N.Stable 𝓡 A) (l : A ≤ N.top ⊔ N.bot) : ρ N ≤ ρ (N.sub A) + ρ (N.quot A) := by
  rw [← r.sup_bot h]
  exact (r.ext (h.sub (h.top.sup h.bot)) a l).trans (add_le_add le_rfl
    (r.mod_le (h.quot a) (h.top.sup h.bot) (h.bot.sup a) (le_sup_left.trans le_sup_left) (sup_le_sup_left le_sup_left _) inf_le_right))

theorem le_hom (h : N.IsHom N' 𝓡 f) : ρ N' ≤ ρ N + ρ (N'.quot (N.range N' f)) :=
  (r.triangle h.tgt h.stable fun _ => sup_le (map_le_iff_le_comap.2 fun _ => h.top) le_sup_right).trans <| add_le_add
    (r.onto (N' := N'.sub _) (f := f) ⟨h.src, h.tgt.sub h.stable, fun x => mem_sup_left (mem_sup_left ⟨_, x, rfl⟩), h.bot, h.comm⟩ fun _ => (h.tgt.sub h.stable).part_le) le_rfl

theorem chain (h : N.Over 𝓡) {X : ℕ → 𝔻 → Submodule Λ N.V} (x : ∀ j, N.Stable 𝓡 (X j)) (anti : Antitone X) (n) :
    ρ (N.mod (X 0) (X (n + 1))) ≤ ∑ j ∈ .range (n + 1), ρ (N.mod (X j) (X (j + 1))) := by
  induction n with
  | zero => simp
  | succ n k =>
    grw [Finset.sum_range_succ, ← k, add_comm (ρ _)]
    refine (r.ext (h.mod (x 0) (x _)) (x (n + 1)) (anti bot_le)).trans (add_le_add le_rfl ?_)
    exact (congrArg (fun B => ρ (N.mod (X 0) B)) (sup_eq_right.2 (anti (Nat.le_succ _)))).le

theorem sup_le (h : N.Over 𝓡) (a : N.Stable 𝓡 A) (b : N.Stable 𝓡 B) : ρ (N.sub (A ⊔ B)) ≤ ρ (N.sub A) + ρ (N.sub B) :=
  (r.ext (h.sub (a.sup b)) a le_sup_left).trans <| add_le_add le_rfl <| r.mod_le (h.sub b) (a.sup b) (h.bot.sup a) (le_sup_right.trans le_sup_left)
    (_root_.sup_le (le_sup_right.trans le_sup_right) le_sup_left) (inf_le_right.trans le_sup_left)

theorem le_sup (h : N.Over 𝓡) (a : N.Stable 𝓡 A) (b : N.Stable 𝓡 B) (d : A ⊓ (B ⊔ N.bot) ≤ N.bot) : ρ (N.sub A) + ρ (N.sub B) ≤ ρ (N.sub (A ⊔ B)) := by
  have k := (h.sub a).prod (h.sub b)
  refine (r.sum (h.sub a) (h.sub b)).trans (r.iso (N' := N.sub _) (f := fun _ => .coprod .id .id)
    ⟨k, h.sub (a.sup b), fun x => mem_sup_left (add_mem_sup x.1 x.2), fun _ y => add_mem y.1 y.2, by simp⟩
    (fun t => (h.sub (a.sup b)).part_le.trans (le_sup_of_le_left (by simp [LinearMap.map_coprod_prod]))) fun t ξ x (y : ξ.1 + ξ.2 ∈ N.bot t) => ?_)
  have := d t ⟨(k.part_le x).1, mem_sup.2 ⟨_, neg_mem (k.part_le x).2, _, y, by simp⟩⟩
  exact ⟨this, ((N.bot t).add_mem_iff_right this).1 y⟩

end IsRank
end FormsAsCovers.Blur.ModuleRanks
