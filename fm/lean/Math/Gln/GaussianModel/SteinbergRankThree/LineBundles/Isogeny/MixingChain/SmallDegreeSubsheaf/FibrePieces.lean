import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SignChanges
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Place
open GaussianFoundations Lin.Sub Matrix
variable {K : Lin} [Scalars K] {A ι κ μ : Type} [Fintype A] [DecidableEq A] [Fintype ι] [Fintype κ] [Fintype μ] {n : ℕ}

theorem sum_cons {M : Type} [AddCommMonoid M] (F : (Fin (n + 1) → κ) → M) : ∑ ε, F ε = ∑ s, ∑ ε, F (Fin.cons s ε) := by
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]; rfl

theorem sum_units {M : Type} [AddCommMonoid M] (F : ℤˣ → M) : ∑ s, F s = F 1 + F (-1) := by simp [UnitsInt.univ]

theorem mem_signs {L : Lin} {ι : Type} [Finite ι] {S : Set ι} {W : L.Sub ι} {v} : v ∈ W.map (signs S) ↔ (signs S).app v ∈ W :=
  ⟨by rintro ⟨v, m, rfl⟩; simpa using m, fun m => ⟨_, m, by simp⟩⟩

theorem pi_signs {L : Lin} (S : Set ι) (W : κ → L.Sub ι) : (pi W).map (signs (Prod.snd ⁻¹' S)) = pi fun k => (W k).map (signs S) := by
  classical
  ext; simp only [mem_signs, mem_pi]; congr! 2; ext; simp

theorem width_pi {L : Lin} [Ranked L] (S : Set ι) (W : κ → L.Sub ι) : width (Prod.snd ⁻¹' S) (pi W) = ∑ k, width S (W k) := by
  simp only [width, excess_eq_rank_sub_rank_inf₂, pi_signs, Finset.sum_sub_distrib, ← rk_pi]; congr 2; ext; simp only [mem_inf, mem_pi, forall_and]

section
variable (y : A → Fin 2 → ℂ) (s : ℤˣ) (U : K.Sub A)

def into : Matrix (Fin 2 × A) A ℂ := of fun k a => if k.2 = a then y a k.1 else 0

def onto : Matrix A (Fin 2 × A) ℂ := of fun a k => if k.2 = a then ![-y a 1, y a 0] k.1 else 0

@[simp high] theorem into_act (v : A → K.M) : matAct (into y) v = fun k => y k.2 k.1 • v k.2 := by ext; simp [into]

@[simp high] theorem onto_act (v : Fin 2 × A → K.M) : matAct (onto y) v = fun a => y a 0 • v (1, a) - y a 1 • v (0, a) := by
  ext; simp [onto, Fintype.sum_prod_type, neg_add_eq_sub]

def fibrePiece : K.Sub A := if s = 1 then mapC (onto y) (U.right _) else comapC (into y) (U.right _)

theorem fibrePiece_mono : Monotone (fibrePiece (K := K) y s) := fun U U' l v => by
  unfold fibrePiece; split
  · simp only [mem_mapC, mem_right]; exact fun ⟨w, h, e⟩ => ⟨w, fun k => l (h k), e⟩
  · simp only [mem_comapC, mem_right]; exact fun h k => l (h k)

theorem fibrePiece_map_signs (S : Set A) : fibrePiece y s (U.map (signs S)) = (fibrePiece y s U).map (signs S) := by
  classical
  have twice (U : K.Sub A) : (U.map (signs S)).map (signs S) = U := by ext; simp
  have le (U : K.Sub A) : (fibrePiece y s U).map (signs S) ≤ fibrePiece y s (U.map (signs S)) := by
    rw [map_le_iff]; intro v; unfold fibrePiece; split
    · simp only [mem_comap, mem_mapC, mem_right]
      rintro ⟨w, h, rfl⟩
      refine ⟨fun k => (signs S).app (fun a => w (k.1, a)) k.2, fun k => ⟨_, h k, rfl⟩, ?_⟩
      ext a; by_cases m : a ∈ S <;> simp [m, neg_add_eq_sub]
    · simp only [mem_comap, mem_comapC, mem_right]
      exact fun h k => ⟨_, h k, by ext a; by_cases m : a ∈ S <;> simp [m]⟩
  exact le_antisymm (by simpa only [twice] using map_mono (signs S) (le (U.map (signs S)))) (le U)

variable {y}

theorem koszul (h : ∀ a, ∃ k, y a k ≠ 0) (W : K.Sub (Fin 2 × A)) : W ⊓ comapC (onto y) ⊥ = mapC (into y) (comapC (into y) W) := by
  ext w
  simp only [mem_inf, mem_comapC, mem_bot, mem_mapC]
  refine ⟨fun ⟨m, e⟩ => ?_, ?_⟩
  · choose k h using h
    have : matAct (into y) (fun a => (y a (k a))⁻¹ • w (k a, a)) = w := by
      ext ⟨j, a⟩
      have e : y a 0 • w (1, a) = y a 1 • w (0, a) := by simpa [sub_eq_zero] using congrFun e a
      rw [into_act]; dsimp only; rw [smul_comm, inv_smul_eq_iff₀ (h a)]
      generalize k a = i; fin_cases i <;> fin_cases j <;> simp [e]
    exact ⟨_, this.symm ▸ m, this⟩
  · rintro ⟨v, m, rfl⟩; exact ⟨m, by ext a; simp [smul_comm (y a 0)]⟩

theorem rk_fibrePiece_add [Ranked K] (h : ∀ a, ∃ k, y a k ≠ 0) : rk (fibrePiece y 1 U) + rk (fibrePiece y (-1) U) = 2 * rk U := by
  have e := rk_inf_comapC_add_rk_mapC (onto y) (U.right _)
  have e' := rk_inf_comapC_add_rk_mapC (into y) (comapC (into y) (U.right _))
  have : comapC (into y) (⊥ : K.Sub _) = ⊥ := le_bot_iff.1 fun v m => mem_bot.2 <| funext fun a => by
    obtain ⟨k, h⟩ := h a
    simpa [h] using congrFun (mem_bot.1 ((mem_comapC _).1 m)) (k, a)
  rw [koszul h] at e
  simp [this, rk_bot, fibrePiece] at e e' ⊢; linarith

end
variable (y : Fin n → A → Fin 2 → ℂ) (ε : Fin n → ℤˣ) (U Y : K.Sub A)

def pieceC : K.Sub A := Fin.foldl n (fun U p => fibrePiece (y p) (ε p) U) U

@[simp] theorem pieceC_zero (y : Fin 0 → _) (ε) : pieceC y ε U = U := Fin.foldl_zero ..

@[simp] theorem pieceC_succ (y : Fin (n + 1) → _) (ε) : pieceC y ε U = pieceC (y ·.succ) (ε ·.succ) (fibrePiece (y 0) (ε 0) U) := Fin.foldl_succ ..

theorem pieceC_mono : Monotone (pieceC (K := K) y ε) := by
  induction n with intro U U' l
  | zero => simpa
  | succ n ih => simpa using ih _ _ (fibrePiece_mono _ _ l)

theorem pieceC_signs (S : Set A) : pieceC y ε (U.map (signs S)) = (pieceC y ε U).map (signs S) := by
  induction n generalizing U <;> simp [fibrePiece_map_signs, *]

variable [Ranked K]

theorem sum_rk_pieceC (h : ∀ p a, ∃ k, y p a k ≠ 0) : ∑ ε, rk (pieceC y ε U) = 2 ^ n * rk U := by
  induction n generalizing U with
  | zero => simp
  | succ n ih =>
    simp only [sum_cons, sum_units, pieceC_succ, Fin.cons_succ, Fin.cons_zero, ih _ _ (h ·.succ)]
    rw [← mul_add, rk_fibrePiece_add _ (h 0)]; ring

omit [Scalars K] in
theorem exc_add_exc_le_of_graded (f g : Mat ι κ) {Z W : K.Sub ι} {Z₀ Z₁ Y : K.Sub κ} (a : Z₁ ≤ Z.map f) (b : Z₀ ≤ (Z ⊓ ker f).map g) (c : W.map f ≤ Y)
    (d : W.map g ≤ Y) : exc Z₁ Y + exc Z₀ Y ≤ exc Z W := by
  have l : rk ((Z ⊓ W).map f) ≤ rk (Z.map f ⊓ W.map f) := rk_mono (le_inf (map_mono _ inf_le_left) (map_mono _ inf_le_right))
  grw [excess_mono₃ a c, excess_mono₃ b d, excess_map_le₃ g]
  simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm Z (ker f)]
  linarith [rk_exact f Z, rk_exact f (Z ⊓ W)]

theorem exists_near (c : A → ℂ) (hc : ∀ a, c a ≠ 0) (h : ∀ p a, y p a 0 ≠ 0) : ∃ d : (Fin n → ℤˣ) → A → ℂ, (∀ ε a, d ε a ≠ 0) ∧
    ∑ ε, exc (mapC (diagonal (d ε)) (pieceC y ε U)) Y ≤ lag (fun a => c a • splitting (y · a)) U Y := by
  have act {κ : Type} [Fintype κ] (T : A → Matrix κ κ ℂ) (v : κ × A → K.M) (k) : matAct (blockDiagonal T) v k = ∑ m, T k.2 k.1 m • v (m, k.2) := by
    simp [Fintype.sum_prod_type, blockDiagonal_apply]
  have ne : (-1 : ℤˣ) ≠ 1 := by decide
  induction n generalizing U c with
  | zero =>
    refine ⟨fun _ => c, fun _ => hc, ?_⟩
    rw [Fintype.sum_unique, pieceC_zero]
    refine (excess_mono₃ (fun w mw => ?_) (map_le_iff.2 fun v m => ?_)).trans (excess_map_le₃ (.pull (default, ·)) _ _)
    · obtain ⟨v, m, rfl⟩ := (mem_mapC _).1 mw
      refine ⟨_, (mem_mapC _).2 ⟨(v ·.2), mem_right.2 fun _ => m, rfl⟩, ?_⟩
      ext a; simp only [Mat.pull_app, act]; simp [splitting, diagonal_apply]
    · simpa using mem_right.1 m _
  | succ n ih =>
    obtain ⟨d, hd, l⟩ := ih (y ·.succ) (fibrePiece (y 0) 1 U) c hc (h ·.succ)
    obtain ⟨d', hd', l'⟩ := ih (y ·.succ) (fibrePiece (y 0) (-1) U) (fun a => c a * y 0 a 0 ^ 2) (by simp [hc, h]) (h ·.succ)
    refine ⟨fun ε => (if ε 0 = 1 then d else d') (ε ·.succ), fun ε a => by dsimp only; split <;> simp [hd, hd'], ?_⟩
    simp only [sum_cons, sum_units, pieceC_succ, Fin.cons_succ, Fin.cons_zero, ne, ↓reduceIte]
    grw [l, l']
    have split (a i j r s) : splitting (y · a) (Fin.cons i r) (Fin.cons j s) = !![y 0 a 0, 0; -y 0 a 1, y 0 a 0] i j * splitting (y ·.succ a) r s := by
      simp only [splitting, of_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine exc_add_exc_le_of_graded (.pull fun k => (Fin.cons 1 k.1, k.2)) (.pull fun k => (Fin.cons 0 k.1, k.2)) (fun w mw => ?_) (fun w mw => ?_)
      (map_le_iff.2 fun v m => by simp [mem_right.1 m]) (map_le_iff.2 fun v m => by simp [mem_right.1 m])
    all_goals obtain ⟨v, m, rfl⟩ := (mem_mapC _).1 mw
    · simp only [mem_right, fibrePiece, ↓reduceIte, mem_mapC, onto_act, funext_iff] at m
      choose w m e using m
      refine ⟨_, (mem_mapC _).2 ⟨fun k => w (Fin.tail k.1) (k.1 0, k.2), mem_right.2 fun k => m (Fin.tail k) (k 0), rfl⟩, ?_⟩
      ext k; simp only [Mat.pull_app, act, sum_cons, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      congr! 1; simp [split, ← e]; module
    · simp only [mem_right, fibrePiece, ne, ↓reduceIte, mem_comapC, into_act] at m
      refine ⟨_, mem_inf.2 ⟨(mem_mapC _).2 ⟨fun k => y 0 k.2 (k.1 0) • v (Fin.tail k.1, k.2), mem_right.2 fun k => m (Fin.tail k) (k 0), rfl⟩,
        mem_comap.2 (mem_bot.2 ?_)⟩, ?_⟩
      all_goals ext k; simp only [Mat.pull_app, act, sum_cons, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      · refine Finset.sum_eq_zero fun _ _ => ?_; simp [split]; module
      · congr! 1; simp [split]; module

theorem pieces_near (c : A → ℂ) (hc : ∀ a, c a ≠ 0) (h : ∀ p a, y p a 0 ≠ 0) :
    ∑ ε, |rk (pieceC y ε U) - rk U| ≤ 2 * lag (fun a => c a • splitting (y · a)) U U ∧
    ∀ S, ∑ ε, (width S U - width S (pieceC y ε U)) ≤ 2 * lag (fun a => c a • splitting (y · a)) U U := by
  classical
  obtain ⟨d, hd, l⟩ := exists_near y U U c hc h
  have mem (ε) (W : K.Sub A) (w) : w ∈ mapC (diagonal (d ε)) W ↔ (fun a => (d ε a)⁻¹ • w a) ∈ W := by
    have (v : A → K.M) : matAct (diagonal (d ε)) v = w ↔ v = fun a => (d ε a)⁻¹ • w a := by simp [funext_iff, diagonal_apply, eq_inv_smul_iff₀ (hd _ _)]
    simp only [mem_mapC, this, exists_eq_right]
  have r (ε) (W : K.Sub A) : rk (mapC (diagonal (d ε)) W) = rk W := by
    have : comapC (diagonal (d ε)) (⊥ : K.Sub A) = ⊥ := by ext; simp [funext_iff, diagonal_apply, hd]
    simpa [this, rk_bot] using rk_inf_comapC_add_rk_mapC (diagonal (d ε)) W
  have w (ε S) (W : K.Sub A) : width S (mapC (diagonal (d ε)) W) = width S W := by
    simp only [width, excess_eq_rank_sub_rank_inf₂, r]; rw [← r ε (W ⊓ _)]; congr 2; ext v
    simp only [mem_inf, mem, mem_signs]; congr! 2; ext a; by_cases m : a ∈ S <;> simp [m]
  have near : ∑ ε, dist (mapC (diagonal (d ε)) (pieceC y ε U)) U ≤ 2 * lag (fun a => c a • splitting (y · a)) U U := by
    simpa [dist_eq_two_mul_excess, Finset.sum_add_distrib, r, ← Finset.mul_sum, sum_rk_pieceC y U fun p a => ⟨0, h p a⟩] using l
  refine ⟨(Finset.sum_le_sum fun ε _ => ?_).trans near, fun S => (Finset.sum_le_sum fun ε _ => ?_).trans near⟩
  · rw [← r ε (pieceC ..)]; exact abs_rk_sub_le ..
  · rw [← w ε S (pieceC ..)]; generalize mapC (diagonal (d ε)) (pieceC y ε U) = W
    simp only [width, dist_eq_excess_add_excess]
    linarith [excess_triangle₄ U W (U.map (signs S)), excess_triangle₄ W (W.map (signs S)) (U.map (signs S)), excess_map_le₃ (signs S) W U]
