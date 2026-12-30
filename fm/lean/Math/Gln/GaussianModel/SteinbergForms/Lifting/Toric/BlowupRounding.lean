import Gln.GaussianModel.SteinbergForms.Lifting.Toric.StratumModules
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.LocallySplitSequence

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme
open scoped NNRat

variable {n r : ℕ} {Y : Scheme n} {C : LenCat ℚ} {s : Y.B}

variable (Y r) in
structure Window where
  Ω : Set (Class n)
  H : Class n
  w : Weight
  signed_w : signed w = H.1
  x : Fin r → Exp n
  mem (k) : Y.mono (x k) ∈ rees Y H
  base : Class n → Weight
  base_eq {α β} : α ∈ Ω → β ∈ Ω → signed (base β) - signed (base α) = (β - α).1
  generates {α β} (d : ℕ) : α ∈ Ω ∧ β ∈ Ω ∨ α = β → rees Y (β - α + (d + 1 + 1) • H) ≤ multiples x (rees Y (β - α + (d + 1) • H))

namespace Window
variable (E : Window r Y)

def sec (α β : Class n) (d : ℕ) : Submodule ℚ Y.B := ⨆ (_ : α ∈ E.Ω ∧ β ∈ E.Ω ∨ α = β), rees Y (β - α + d • E.H)

theorem sec_eq {α β d} (h : α ∈ E.Ω ∧ β ∈ E.Ω ∨ α = β) : E.sec α β d = rees Y (β - α + d • E.H) := iSup_pos h

theorem sec_cases {α β d} (m : s ∈ E.sec α β d) : s = 0 ∨ (α ∈ E.Ω ∧ β ∈ E.Ω ∨ α = β) ∧ s ∈ rees Y (β - α + d • E.H) := by
  by_cases h : α ∈ E.Ω ∧ β ∈ E.Ω ∨ α = β
  exacts [.inr ⟨h, (E.sec_eq h).le m⟩, .inl (by simpa [sec, h] using m)]

theorem base_add {α β d w} (h : α ∈ E.Ω ∧ β ∈ E.Ω ∨ α = β) (e : signed w = (β - α + d • E.H).1) (l : ℕ) :
    E.base α + l • E.w + w = E.base β + (l + d) • E.w := signed_injective <| by
  have : signed (E.base β) - signed (E.base α) = (β - α).1 := h.elim (fun h => E.base_eq h.1 h.2) (by simp +contextual)
  simp only [map_add, map_nsmul, e, Prod.fst_add, Prod.smul_fst, ← this, E.signed_w]; module

abbrev levels : Levels (Class n) r where
  B := Y.B
  sec := E.sec
  one_mem _ := (E.sec_eq (.inr rfl)).ge (rees_congr (one_rees Y))
  mul_mem p q := by
    obtain rfl | ⟨h, p⟩ := E.sec_cases p; · simp
    obtain rfl | ⟨k, q⟩ := E.sec_cases q; · simp
    exact (E.sec_eq (by clear * - h k; grind)).ge (rees_congr (rees_mul p q))
  x k := Y.mono (E.x k)
  x_mem _ k := (E.sec_eq (.inr rfl)).ge (rees_congr (E.mem k))
  x_comm _ := Y.mono_comm _
  generates {α β d} p s m := by
    obtain rfl | ⟨h, m⟩ := E.sec_cases m; · exact ⟨0, by simp⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.2 p
    rw [E.sec_eq h]; exact mem_multiples.1 (E.generates d h m)

abbrev mod (N : Y.forms.Mod C) : E.levels.Mod C := N.comap _ (.id _) (fun α => E.base α.1 + α.2 • E.w) fun {α β s} m => by
  by_cases z : s = 0; · simp [z]
  obtain ⟨d, e, m⟩ := (Levels.hom_cases (a := α.2) (b := β.2) m).resolve_left z
  obtain ⟨h, m⟩ := (E.sec_cases m).resolve_left z; obtain ⟨w, p⟩ := (rees_cases m).resolve_left z
  exact Forms.mem_hom (rees_le Y p m) (e ▸ E.base_add h p _)

variable {E} {N : Y.forms.Mod C} {w : ℕ} {K : ℝ} {c : ℕ → ℝ} (R : E.levels.Rounding w K c (E.mod N))

theorem regular {m} {y : Fin m → Exp n} {g} (mem : ∀ k, Y.mono (y k) ∈ rees Y g) (gen : ∀ i, ∃ k e, E.x i = y k + e ∧ Y.mono e ∈ rees Y (E.H - g))
    {γ : ℕ → Class n} (step : ∀ j, γ (j + 1) = γ j + g) (h : ∀ j ≤ m, γ j ∈ E.Ω) :
    E.levels.base.IsChain γ (fun k => Y.mono (y k)) ∧ R.M.homology γ (fun k => Y.mono (y k)) = 0 := by
  suffices net : E.levels.IsNet γ fun k => Y.mono (y k) from ⟨⟨net.mem, net.comm⟩, R.regular net⟩
  refine isNet_of (fun _ => Y.mono_comm _) (fun k j l => (E.sec_eq (.inl ⟨h j l.le, h _ l⟩)).ge (rees_congr (mem k) (by simp [step]))) fun i => ?_
  obtain ⟨k, e, p, q⟩ := gen i
  exact ⟨k, Y.mono e, by rw [← Y.mono_add, ← p], fun j l => (E.sec_eq (.inl ⟨h _ l, h j l.le⟩)).ge (rees_congr q (by rw [step]; module))⟩

theorem act_eq {α β t w} (a : α ∈ E.Ω) (b : β ∈ E.Ω) (p : s ∈ E.sec α β 0) (q : t ∈ E.sec α β 0) (z : s - t ∈ ann N w) (e : signed w = (β - α).1) :
    R.M.act α β s = R.M.act α β t := sub_eq_zero.1 <| (R.M.act_sub p q).symm.trans <| R.kills (sub_mem p q) fun l => by
  have := z.2 (E.base α + l • E.w); rwa [E.base_add (d := 0) (.inl ⟨a, b⟩) (by simpa using e)] at this

theorem len_near (p : 0 ≤ K) (α) : |len (R.M.obj α) - ∑ l ∈ range w, c l * len (N.obj (E.base α + l • E.w))| ≤
    2 * K * ∑ l ∈ range w, N.homology (fun j => E.base α + (l + j) • E.w) fun k => Y.mono (E.x k) := by
  have d : poly.defect w (E.levels.ray (E.mod N) α) = ∑ l ∈ range w, N.homology (fun j => E.base α + (l + j) • E.w) fun k => E.levels.eval (.X k) := rfl
  simp only [E.levels.eval_X] at d
  have u := R.len_near (E.levels.ray (E.mod N) α); have v := R.near α
  have x := abs_len_sub_le (R.p.app α); have y := abs_len_sub_le (R.q.app α)
  simp only [abs_le, ← d] at u x y ⊢; constructor <;> linarith [u.1, u.2, x.1, x.2, y.1, y.2]

theorem rules [NeZero n] {q κ k S ε} [NeZero q] (st : Stratum N q κ S ε) {F : Fan S} {p : Fin (k + 1) → Exp n} (hp : ∀ j, p j ∈ F.P)
    (gen : ∀ i, ∃ j e, E.x i = ((κ + 1) * ε) • p j + e ∧ Y.mono e ∈ rees Y (E.H - ((κ + 1) * ε) • F.g)) {o}
    (ins : ∀ {g}, F.Has g → ∀ l : ℤ, |l| ≤ 2 * (k + 1) → o + ε • g + l • ((κ + 1) * ε) • F.g ∈ E.Ω) : F.Rules q fun g => len (R.M.obj (o + ε • g)) := by
  let pos (g : Class n) (l : ℤ) := o + ε • g + l • ((κ + 1) * ε) • F.g
  rw [show (fun g => len (R.M.obj (o + ε • g))) = fun g => len (R.M.obj (pos g 0)) by simp only [pos, zero_smul, add_zero]]
  have low j (t : ℚ≥0) := mono_smul_rees (Y := Y) (F.gives.deg (hp j)) (F.gives.le (hp j)) t
  have line {g} (h : F.Has g) : Line R.M (fun j => Y.mono (((κ + 1) * ε) • p j)) (pos g) :=
    have this (l : ℤ) (b : |l| ≤ (k + 1 : ℕ)) := regular R (low · _) gen (γ := fun j => pos g (l + j)) (fun _ => by simp only [pos]; classes)
      fun j _ => ins h _ (by rw [abs_le] at b ⊢; omega)
    .of k.succ_pos (fun l b => (this l b).1) fun l b => (this l b).2
  have near {l : ℤ} (m : l ∈ Icc (-1) 1) : |l| ≤ 2 * (k + 1) ∧ |l + 1| ≤ 2 * (k + 1) := by simp only [mem_Icc, abs_le] at m ⊢; omega
  have same {g g' s x l} (a : F.Has g) (b : F.Has g') (m : l ∈ Icc (-1) 1) (h : s ∈ rees Y x) (e : x = ε • (g' - g)) : s ∈ E.sec (pos g l) (pos g' l) 0 :=
    (E.sec_eq (.inl ⟨ins a _ (near m).1, ins b _ (near m).1⟩)).ge (rees_congr h (e.trans (by classes)))
  have next {g g' s x l} (a : F.Has g) (b : F.Has g') (m : l ∈ Icc (-1) 1) (h : s ∈ rees Y x) (e : x = ε • (g' - g) + ((κ + 1) * ε) • F.g) :
      s ∈ E.sec (pos g l) (pos g' (l + 1)) 0 := (E.sec_eq (.inl ⟨ins a _ (near m).1, ins b _ (near m).2⟩)).ge (rees_congr h (e.trans (by classes)))
  have one {f : Val n → ℝ} (h : 0 ≤ f) : 1 ∈ rees Y (-(ε • (0, f))) :=
    rees_anti (one_rees Y) (by simp) fun v => by simpa [NNRat.smul_def] using mul_nonneg ε.cast_nonneg (h v)
  refine ⟨fun {g m} h a b => ((line a).len_eq (line b) (fun l i => same a b i (mono_rees Y (ε • m)) (by classes)) fun j => ?_).symm,
    fun {g f} z h a b => (line b).len_eq (line a) (fun l i => same b a i (one z) (by classes)) fun j => ?_, fun {g f f'} z z' h a b b' c => ?_⟩
  · obtain ⟨e, he⟩ := exists_add_of_le (h _ (hp j))
    have mem := rees_mul (low j (κ * ε)) (mono_smul_rees (e := e) (g := F.g - cls m) (by simp [← F.gives.deg (hp j), he, cls_apply])
      (fun v => by simpa [he, cls_apply, add_comm] using F.gives.le (hp j) v) ε)
    refine ⟨_, fun l i => ⟨next b a i mem (by classes), ?_, ?_⟩⟩ <;> simp only [← Y.mono_add, he] <;> congr 2 <;> module
  · obtain ⟨s, m, d⟩ := st.deep (F.gives.deg (hp j)) z (h _ (hp j))
    have eq {g l} (a : F.Has g) (i : l ∈ Icc (-1) 1) m := act_eq R (ins a l (near i).1) (ins a _ (near i).2) ((line a).mem j l i) m d
      (by rw [deg_smul, map_smul, F.gives.deg (hp j), ← Prod.smul_fst]; congr 1; classes)
    refine ⟨s, fun l i => ?_⟩
    have u := next a b i m (by classes)
    have v : s ∈ rees Y (((κ + 1) * ε) • F.g) := rees_anti m (by simp) fun v => le_add_of_nonneg_right (by
      simpa [NNRat.smul_def] using mul_nonneg ε.cast_nonneg (z v))
    rw [mul_one, one_mul]; exact ⟨u, eq b i (next b b i v (by classes)), eq a i (next a a i v (by classes))⟩
  refine (line c).square (b := fun t => pos (cond t (g + (0, f)) (g + (0, f')))) (Bool.rec (line b') (line b)) (line a) ?_ fun j => ?_
  · rintro (_ | _) l i
    exacts [⟨same c b' i (one z) (by classes), same b' a i (one z') (by classes)⟩, ⟨same c b i (one z') (by classes), same b a i (one z) (by classes)⟩]
  obtain h | h := h _ (hp j)
  · have m := mono_deep (Y := Y) (κ := κ) (ε := ε) (F.gives.deg (hp j)) z h
    exact ⟨false, fun l i => ⟨next b' c i m (by classes), next a b i m (by classes)⟩⟩
  · have m := mono_deep (Y := Y) (κ := κ) (ε := ε) (F.gives.deg (hp j)) z' h
    exact ⟨true, fun l i => ⟨next b c i m (by classes), next a b' i m (by classes)⟩⟩

end Window
end SteinbergForms.Lifting.Toric
