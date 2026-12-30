import Gln.GaussianModel.SteinbergForms.Lifting.Statements
import Gln.GaussianModel.SteinbergForms.Lifting.Basic.AbelianCategory

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees

theorem homology_near {B B' J J' : Type} [Ring B] [Algebra ℚ B] [Ring B'] [Algebra ℚ B'] {A : Degrees B J} {A' : Degrees B' J'} {C : Type*}
    [Category* C] [Abelian C] [SemiLength C] (N : A.Mod C) (N' : A'.Mod C) (a : ℕ → J) (a' : ℕ → J') {r} (x : Fin r → B) (x' : Fin r → B')
    (μ : ∀ I : Finset (Fin r), N.obj (a #I) ⟶ N'.obj (a' #I)) (h : ∀ K, ∀ i ∈ K, N.act _ _ (x i) ≫ μ K = μ (K.erase i) ≫ N'.act _ _ (x' i)) :
    |N'.homology a' x' - N.homology a x| ≤ ∑ I, isoError (μ I) := by
  have e : N.koszul a x ≫ biproduct.map μ = biproduct.map μ ≫ N'.koszul a' x' := by
    simp only [Mod.koszul, biproduct.matrix_map, biproduct.map_matrix, Preadditive.sum_comp, Preadditive.comp_sum]
    congr! 4 with I K i m; split_ifs with e
    · subst e; simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h K i m]
    · simp
  have p := rank_sylvester (N.koszul a x) (biproduct.map μ); have q := rank_sylvester (biproduct.map μ) (N'.koszul a' x')
  have u := rank_comp_le_left (N.koszul a x) (biproduct.map μ); have v := rank_comp_le_right (biproduct.map μ) (N'.koszul a' x')
  simp only [e, rank_biproduct_map, len_biproduct] at p q u
  simp only [Mod.homology, isoError_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, abs_le]; constructor <;> linarith

theorem rounding_coker {J r w K c} {A : Levels J r} {C : LenCat ℚ} {N : A.Mod C} (R : A.Rounding w K c N) {α β s} (m : s ∈ A.sec α β 0)
    (_ : IsIso (R.p.app α)) (_ : IsIso (R.p.app β)) :
    len (R.M.obj β) - rank (R.M.act α β s) ≤ K * ∑ j ∈ range w, (len (N.obj (β, j)) - rank (N.act (α, j) (β, j) s)) := by
  have a := (R.exact (A.rayMap N m) (cokernel.π (A.rayMap N m)) fun a =>
    ⟨inferInstance, _, (Mod.exact_iff _).1 (ShortComplex.exact_cokernel (A.rayMap N m)) a⟩).2
  have b := R.len_le (cokernel (A.rayMap N m)); simp only [Mod.len_cokernel, Levels.rayMap_app] at b
  have p := congr(rank $(R.p.comm m)); rw [rank_comp_mono, rank_epi_comp] at p
  have := R.epi α; have := R.epi β
  have : Epi (cokernel.map _ _ _ _ (R.q.comm m)) := epi_of_epi_fac (cokernel.π_desc ..)
  have q := len_le_of_epi (cokernel.map _ _ _ _ (R.q.comm m))
  simp only [len_cokernel, p, len_congr (asIso (R.p.app β)), m, ↓reduceDIte] at q; linarith

variable {G : Type} [AddCancelCommMonoid G] {A : Forms G} {r : ℕ} {C : LenCat ℚ} {N : A.Mod C}

variable (A) in
structure Steps where
  I : ℕ → ℕ → G → Submodule ℚ A.B
  le {i j d} : I i j d ≤ A.sec d
  back {i j d} : j ≤ i → A.sec d ≤ I i j d
  mul_mem {i j k d e s t} : s ∈ I j k d → t ∈ I i j e → s * t ∈ I i k (d + e)

namespace Steps

structure Chain (T : Steps A) (N : A.Mod C) where
  Q : ℕ → G → C
  π (i a) : N.obj a ⟶ Q i a
  epi (i a) : Epi (π i a)
  desc {i j d s} (a) : s ∈ T.I i j d → ∃ f, π i a ≫ f = N.act a (a + d) s ≫ π j _

attribute [instance] Chain.epi
variable {T : Steps A} (X : T.Chain N)

open Classical in
def Chain.act (i j a b) (s : A.B) : X.Q i a ⟶ X.Q j b := if h : ∃ f, X.π i a ≫ f = N.act a b s ≫ X.π j b then h.choose else 0

theorem Chain.π_act {i j a b s} (h : ∃ f, X.π i a ≫ f = N.act a b s ≫ X.π j b) : X.π i a ≫ X.act i j a b s = N.act a b s ≫ X.π j b := by
  simpa only [act, h, ↓reduceDIte] using h.choose_spec

variable [PartialOrder G] [CanonicallyOrderedAdd G] [IsOrderedCancelAddMonoid G]

variable (T r) in
structure Net where
  (W H : G)
  x : Fin r → A.B
  le : W ≤ H
  mem (k) : x k ∈ A.sec H
  comm (k s) : Commute (x k) s
  generates {i j d} : H ≤ W + d → ∀ s ∈ T.I i j (d + H), ∃ t : Fin r → A.B, (∀ k, t k ∈ T.I i j d) ∧ s = ∑ k, x k * t k

namespace Net
variable (E : T.Net r)

def sec (α β : ℕ × G) (l : ℕ) : Submodule ℚ A.B := ⨆ (d) (_ : α.2 + d = β.2 + l • E.H) (_ : α.2 ≤ E.W ∨ α.2 ≤ β.2), T.I α.1 β.1 d

omit [CanonicallyOrderedAdd G] [IsOrderedCancelAddMonoid G] in
theorem sec_eq {α β l d} (e : α.2 + d = β.2 + l • E.H) (o : α.2 ≤ E.W ∨ α.2 ≤ β.2) : E.sec α β l = T.I α.1 β.1 d := by simp [sec, ← e, o]

omit [CanonicallyOrderedAdd G] [IsOrderedCancelAddMonoid G] in
theorem sec_cases {α β l s} (m : s ∈ E.sec α β l) : s = 0 ∨ ∃ d, α.2 + d = β.2 + l • E.H ∧ (α.2 ≤ E.W ∨ α.2 ≤ β.2) ∧ s ∈ T.I α.1 β.1 d := by
  by_cases h : ∃ d, α.2 + d = β.2 + l • E.H ∧ (α.2 ≤ E.W ∨ α.2 ≤ β.2)
  · obtain ⟨d, e, o⟩ := h; exact .inr ⟨d, e, o, E.sec_eq e o ▸ m⟩
  · exact .inl ((iSup₂_le fun d e => iSup_le fun o => (h ⟨d, e, o⟩).elim : E.sec α β l ≤ ⊥) m)

theorem mem_sec {i j a b d s} (m : s ∈ T.I i j d) (e : a + d = b) : s ∈ E.sec (i, a) (j, b) 0 :=
  (E.sec_eq (d := d) (by simpa) (.inr (by simp [← e]))).ge m

theorem mem_of_hom {i j a b s} (m : s ∈ A.hom a b) (l : j ≤ i := by omega) : s ∈ E.sec (i, a) (j, b) 0 := by
  obtain rfl | ⟨d, e, m⟩ := Forms.hom_cases m
  exacts [zero_mem _, E.mem_sec (T.back l m) e]

abbrev levels : Levels (ℕ × G) r where
  B := A.B
  sec := E.sec
  one_mem _ := E.mem_of_hom (A.degrees.one_mem _)
  mul_mem p q := by
    obtain rfl | ⟨d, e, o, p⟩ := E.sec_cases p; · simp
    obtain rfl | ⟨d', e', o', q⟩ := E.sec_cases q; · simp
    exact (E.sec_eq (by rw [add_comm d, ← add_assoc, e', add_right_comm, e, add_smul, add_assoc])
      (o'.elim .inl fun l => o.imp l.trans l.trans)).ge (T.mul_mem p q)
  x := E.x
  x_mem _ k := (E.sec_eq (by simp) (.inr le_rfl)).ge (T.back le_rfl (E.mem k))
  x_comm := E.comm
  generates {α β l} p s m := by
    obtain rfl | ⟨-, -, o, -⟩ := E.sec_cases m; · exact ⟨0, by simp⟩
    have big : E.H ≤ β.2 + l • E.H := le_add_left (le_self_nsmul zero_le p.ne')
    obtain ⟨d, e⟩ := exists_add_of_le (o.elim (·.trans (E.le.trans big)) le_add_right)
    rw [E.sec_eq e.symm o]; rw [E.sec_eq (d := d + E.H) (by rw [succ_nsmul, ← add_assoc, ← e, add_assoc]) o] at m
    refine E.generates (o.elim (fun h => by grw [big, e, h]) fun h => le_add_left ?_) s m
    exact (le_self_nsmul zero_le p.ne').trans (le_of_add_le_add_left (a := β.2) (by grw [e, h]))

theorem π_act {α β s} (m : s ∈ E.levels.hom α β) : s ∈ A.hom (α.1.2 + α.2 • E.H) (β.1.2 + β.2 • E.H) ∧
    X.π α.1.1 (α.1.2 + α.2 • E.H) ≫ X.act _ _ _ _ s = N.act _ _ s ≫ X.π β.1.1 (β.1.2 + β.2 • E.H) := by
  by_cases z : s = 0; · exact ⟨by simp [z], X.π_act ⟨0, by simp [z]⟩⟩
  obtain ⟨l, e, m⟩ := (Levels.hom_cases (a := α.2) (b := β.2) m).resolve_left z
  obtain ⟨d, f, -, m⟩ := (E.sec_cases m).resolve_left z
  rw [← e, add_comm α.2, add_smul, ← add_assoc, ← f, add_right_comm]
  exact ⟨Forms.mem_hom (T.le m), X.π_act (X.desc _ m)⟩

abbrev mod : E.levels.Mod C where
  obj α := X.Q α.1.1 (α.1.2 + α.2 • E.H)
  act _ _ := X.act _ _ _ _
  act_one α := (cancel_epi (X.π ..)).1 (by simp [(E.π_act X (E.levels.degrees.one_mem α)).2])
  act_add h k := (cancel_epi (X.π ..)).1 (by
    simp [(E.π_act X (add_mem h k)).2, (E.π_act X h).2, (E.π_act X k).2, N.act_add (E.π_act X h).1 (E.π_act X k).1])
  act_mul h k := (cancel_epi (X.π ..)).1 (by
    simp [(E.π_act X (E.levels.degrees.mul_mem h k)).2, (E.π_act X h).2, reassoc_of% (E.π_act X k).2, N.act_mul (E.π_act X h).1 (E.π_act X k).1])

variable {E X} {w : ℕ} {K : ℝ} {c : ℕ → ℝ} (R : E.levels.Rounding w K c (E.mod X))

abbrev step (i : ℕ) : A.Mod R.D := R.M.comap _ (.id _) (i, ·) fun m => E.mem_of_hom m

def down (i : ℕ) : step R (i + 1) ⟶ step R i where
  app a := R.M.act (i + 1, a) (i, a) 1
  comm m := R.M.act_comm (.one_right _) (E.mem_of_hom m) (E.mem_of_hom (A.degrees.one_mem _)) (E.mem_of_hom (A.degrees.one_mem _)) (E.mem_of_hom m)

def piece (i : ℕ) : A.Mod R.D := kernel (down R i)

theorem step_kills (i) {d s} (m : s ∈ A.sec d) (z : ∀ a, N.act a (a + d) s = 0) (a) : (step R i).act a (a + d) s = 0 := by
  have m : s ∈ E.levels.sec (i, a) (i, a + d) 0 := E.mem_of_hom (Forms.mem_hom m)
  refine R.kills m fun l => (cancel_epi (X.π ..)).1 ((E.π_act X (Levels.mem_hom (a := l) (b := l) m)).2.trans ?_)
  simp [show N.act (a + l • E.H) (a + d + l • E.H) s = 0 by rw [add_right_comm, z]]

theorem piece_kills (i) : (piece R i).Kills (T.I i (i + 1)) := fun a d s m => by
  have e := R.M.act_mul (E.mem_sec (a := a) m rfl) (E.mem_of_hom (i := i + 1) (A.degrees.one_mem a))
  have z : (kernel.ι (down R i)).app a ≫ R.M.act (i + 1, a) (i, a) 1 = 0 := congr($(kernel.condition (down R i)).app a)
  refine zero_of_comp_mono ((kernel.ι (down R i)).app _) (((kernel.ι (down R i)).comm (Forms.mem_hom (T.le m))).trans ?_)
  rw [mul_one] at e; simp [e, reassoc_of% z]; rfl

variable (E N w) in
def Onto : Prop := ∀ a ≤ E.W, ∀ l < w, r ≤ l + 1 → Epi (biproduct.desc fun k => N.act (a + l • E.H) (a + (l + 1) • E.H) (E.x k))

theorem isIso (h : E.Onto N w) (i) {a} (le : a ≤ E.W) : IsIso (R.p.app (i, a)) := R.isIso fun l p q => by
  have := h a le l p q
  refine epi_of_epi_fac (f := biproduct.map fun _ => X.π i (a + l • E.H))
    (h := (biproduct.desc fun k => N.act (a + l • E.H) (a + (l + 1) • E.H) (E.x k)) ≫ X.π i _) ?_
  ext k; simpa using (E.π_act X (Levels.mem_hom (a := l) (E.levels.x_mem (i, a) k) rfl)).2

theorem coker_le (h : E.Onto N w) {i j a b s} (m : s ∈ E.sec (i, a) (j, b) 0) (p : a ≤ E.W) (q : b ≤ E.W) :
    len (R.M.obj (j, b)) - rank (R.M.act (i, a) (j, b) s) ≤
      K * ∑ l ∈ range w, (len (X.Q j (b + l • E.H)) - rank (N.act (a + l • E.H) _ s ≫ X.π j (b + l • E.H))) := by
  refine (rounding_coker R m (isIso R h i p) (isIso R h j q)).trans_eq (congrArg _ (sum_congr rfl fun l _ => ?_))
  rw [← (E.π_act X (Levels.mem_hom (A := E.levels) (a := l) (b := l) m)).2, rank_epi_comp]

theorem epi_down (h : E.Onto N w) (i) {a} (p : a ≤ E.W) : Epi ((down R i).app a) :=
  (epi_iff_rank _).2 (le_antisymm (rank_le_tgt _) (by
    simpa [rank_of_epi, down] using coker_le R h (E.mem_of_hom (i := i + 1) (j := i) (A.degrees.one_mem a)) p p))

theorem len_step (p : 0 ≤ K) {L} (m : ∀ a, Mono (X.π L a)) (a) : |len ((step R L).obj a) - ∑ l ∈ range w, c l * len (N.obj (a + l • E.H))| ≤
    2 * K * ∑ l ∈ range w, N.homology (fun j => a + (l + j) • E.H) E.x := by
  have i a := isIso_of_mono_of_epi (X.π L a)
  have d : poly.defect w (E.levels.ray (E.mod X) (L, a)) ≤ ∑ l ∈ range w, N.homology (fun j => a + (l + j) • E.H) E.x := sum_le_sum fun l _ => by
    simpa using le_of_abs_le (homology_near N (E.levels.ray (E.mod X) (L, a)) (fun j => a + (l + j) • E.H) (l + ·) E.x .X (fun _ => X.π L _)
      fun K k m => by
        change _ = _ ≫ X.act _ _ _ _ (E.levels.eval _); rw [E.levels.eval_X]
        exact (E.π_act X (Levels.mem_hom (a := l + #(K.erase k)) (b := l + #K) (E.levels.x_mem (L, a) k)
          (by rw [add_assoc, card_erase_add_one m]))).2.symm)
  have u := R.len_near (E.levels.ray (E.mod X) (L, a)); have v := R.near (L, a)
  have x := abs_len_sub_le (R.p.app (L, a)); have y := abs_len_sub_le (R.q.app (L, a))
  simp only [fun a => len_congr (asIso (X.π L a)), abs_le] at u x y ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left d p, u.1, u.2, x.1, x.2, y.1, y.2]

end Net
end Steps
end SteinbergForms.Lifting.Toric
