import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Coordinates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SlowlyGrowingDiagonals

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Matrix
open Fintype (card)

variable {K F α β γ ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {v : ℝ × ℝ} {r n : ℝ} {k : ℕ}

local notation "𝐞" => emb (Up K) (Up F)

variable (K F) in
structure Order where
  ring : Subring (Up F)
  const (c : Up K) : 𝐞 c ∈ ring
  smul (g : 𝔖) {x : Up F} : x ∈ ring → g • x ∈ ring
  along {x : ℕ → Up F} : (∀ᶠ l in atTop, x l ∈ ring) → ∀ᶠ ℓ in slow, along ℓ x ∈ ring
  bezout {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β (Up F)) :
    ∃ (c : Matrix β β (Up K)) (u : Matrix β β (Up F)), (∀ a b, u a b ∈ ring) ∧ Mx.rk c ≤ Mx.rk x ∧ x * c.map 𝐞 * u = x

theorem rk_hom {A : Type} [OpField A] (φ : K →ₒ A) (c : Matrix α β K) : Mx.rk (c.map φ) = Mx.rk c := Mx.rk_map φ.rank_map c

theorem eq_zero_of_rk {x : Matrix α β K} (h : ∀ ε > 0, Mx.rk x ≤ ε) : x = 0 :=
  Mx.rk_eq_zero.1 ((le_of_forall_gt_imp_ge_of_dense h).antisymm (Mx.rk_nonneg _))

def Twin.IsConst (S : Twin K F) (z : Up F) : Prop := ∃ c : _ → K, (∀ q, Lies S.Aᶜ (c q)) ∧ 𝐞 (mk₃ c) = z

theorem Twin.IsConst.poly {S : Twin K F} {z} : S.IsConst z → S.IsPoly 0 z | ⟨_, o, e⟩ => e ▸ S.isPoly_const o

namespace Letters
variable {R : Letters K F} {S : Twin K F} {G : R.Λ → ι → Up F}

theorem IsCoords.exists_frame (c : R.IsCoords S G) (h : R.IsRow S) (𝒪 : Order K F) (e : α → R.Λ) (l : Mx.rk (mx G e) ≤ k) :
    ∃ (w : Matrix α (Fin k) (Up F)) (p : Matrix (Fin k) (Fin k) (Up K)) (u : Matrix (Fin k) α (Up F)), (∀ a b, S.IsConst (w a b)) ∧ (∀ a b, u a b ∈ 𝒪.ring) ∧
      Mx.rk p ≤ Mx.rk (mx G e) ∧ w * p.map 𝐞 = w ∧ mx G e * w * u = mx G e := by
  classical
  obtain ⟨C, u, mem, rk, eq⟩ := 𝒪.bezout (mx G e)
  obtain ⟨D, reg, -⟩ := Mx.regular C
  obtain ⟨U, V, comp⟩ := exists_compress (E := D * C) (n := k) (by rw [mul_assoc, ← mul_assoc C, reg]) ((Mx.rk_mul_le_right ..).trans (rk.trans l))
  obtain ⟨g, off, copy⟩ := c.exists_copy h e fun a b => rep ((C * V) a b)
  obtain ⟨w, ew⟩ : ∃ w, (C * V).map (MulSemiringAction.toRingHom 𝔖 (Up K) g) = w := ⟨_, rfl⟩
  obtain ⟨W, same, -⟩ := Mx.regular w
  refine ⟨w.map 𝐞, W * w, (U.map 𝐞 * u).map (MulSemiringAction.toRingHom 𝔖 (Up F) g), fun a b => ?_, fun a b => 𝒪.smul g (sum_mem fun _ _ => mul_mem (𝒪.const _) (mem ..)),
    ?_, by rw [← Matrix.map_mul, ← Matrix.mul_assoc, same], ?_⟩
  · rw [← ew, map_apply, map_apply, ← mk_rep ((C * V) a b), MulSemiringAction.toRingHom_apply, smul_mk₃]; exact ⟨_, ((off.apply a).apply b).apply, rfl⟩
  · grw [Mx.rk_mul_le_right, ← ew, Mx.rk_map_le, Mx.rk_mul_le_left, rk]
  specialize copy (C.map 𝐞 * u - 1) (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, eq, Matrix.mul_one, sub_self])
  rw [Matrix.map_sub _ (RingHom.map_sub _), Matrix.map_one _ (RingHom.map_zero _) (RingHom.map_one _), Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at copy
  rwa [show w.map 𝐞 = ((C * V).map 𝐞).map (MulSemiringAction.toRingHom 𝔖 (Up F) g) from ew ▸ Matrix.ext fun _ _ => OpHom.map_smul' .., Matrix.mul_assoc, ← Matrix.map_mul,
    ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc C, comp, ← mul_assoc C, reg]

section
variable (o : R.Obeys S G) (h : R.IsRow S) [Serves K F] {w : Matrix α β (Up F)} (p : ∀ a b, S.IsPoly 0 (w a b)) (e : α → R.Λ) {f : γ → R.Λ}
include p

omit [Fintype ι] [Serves K F] in
theorem image_mul (y : Matrix ι α (Up F)) (v) : S.image (y * w) v ≤ S.image y v := by
  rintro _ ⟨x, m, rfl⟩; exact ⟨_, S.image_le p ⟨x, by rwa [sub_zero], rfl⟩, (lin_mul ..).symm⟩

include o h

theorem Obeys.frac (l : Rk ⊤ (R.image S f v) < .ofReal (r * area v)) : S.Frac v r (mx G e * w) (mx G f) :=
  S.exists_fraction (lt_of_le_of_lt ((Rk.mono_left (image_mul p ..)).trans ((o.Rk_le h ..).trans (Rk.mono_left le_top))) l)

theorem Obeys.frac_frame {u : Matrix γ (Fin k) (Up F)} (q : ∀ a b, S.IsPoly 0 (u a b))
    (l : Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (R.M v)) ⊥ < .ofReal ((r + Mx.rk (mx G f * u)) * area v)) : S.Frac v r (mx G e * w) (mx G f * u) := by
  refine S.exists_fraction (lt_of_add_lt_add_right (lt_of_le_of_lt ?_ (l.trans_le ((add_mul r _ (area v)).symm ▸ ENNReal.ofReal_add_le))))
  grw [S.le_Rk_image, ← Rk.sup_self, Rk.add_of_le le_sup_right bot_le, image_mul p, image_mul q, ← Rk.add_of_le le_sup_right bot_le, Rk.sup_self, o.Rk_le h, o.Rk_image_le h,
    le_top (a := R.image S e v), Rk.add_of_le le_top bot_le]

omit p in
theorem Obeys.frac_self (l : Rk ⊤ (R.image S f v) < .ofReal (r * area v)) : S.Frac v r (mx G e) (mx G f) := by
  exact S.exists_fraction (((o.Rk_le h ..).trans (Rk.mono_left le_top)).trans_lt l)

end

variable (R S) in
structure Basis (𝒪 : Order K F) (Q : R.Λ → Prop) (k : ℕ) where
  G : R.Λ → Fin k → Up F
  P : Matrix (Fin k) (Fin k) (Up K)
  coords : R.IsCoords S G
  idem : P * P = P
  fix (e : R.Λ) : P.map 𝐞 *ᵥ G e = G e
  base : Set R.Λ
  countable : base.Countable
  mem {e : R.Λ} : e ∈ base → Q e ∧ ∀ i, G e i ∈ 𝒪.ring
  narrow {t : ℚ} {ε : ℝ} : 0 < t → 0 < ε → ∃ (r : ℕ) (e : Fin r → R.Λ), (∀ j, e j ∈ base) ∧ Rk ⊤ (R.image S e (t, t)) < .ofReal (ε * area (t, t)) ∧
    S.Frac (t, t) ε (P.map 𝐞) (mx G e)
  low {n ρ : ℚ} : Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (R.M (n, n))) ⊥ < .ofReal ((ρ + Mx.rk P) * area (n, n)) → ∃ (α : Type) (_ : Fintype α) (e : α → R.Λ) (w : Matrix α (Fin k) (Up F)),
    (∀ j, e j ∈ base) ∧ (∀ a b, S.IsConst (w a b)) ∧ Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (R.M (n, n))) ⊥ < .ofReal ((ρ + Mx.rk (mx G e * w)) * area (n, n)) ∧
      S.Frac (n, n) ρ (P.map 𝐞) (mx G e * w) ∧ S.Frac (n, n) ρ (mx G e * w) (P.map 𝐞)

theorem exists_inverse {D : Matrix ι β (Up F)} {p : Matrix β β (Up K)} (e : D * p.map 𝐞 = D) (l : Mx.rk p ≤ Mx.rk D) :
    ∃ (P : Matrix β β (Up K)) (B : Matrix β ι (Up F)), P * P = P ∧ Mx.rk P ≤ Mx.rk p ∧ B * D = P.map 𝐞 ∧ D * P.map 𝐞 = D ∧ P.map 𝐞 * B = B := by
  classical
  obtain ⟨⟨q, a, -⟩, B, b, -⟩ := And.intro (Mx.regular p) (Mx.regular D)
  have i : q * p * (q * p) = q * p := by rw [mul_assoc, ← mul_assoc p, a]
  have f : D * (q * p).map 𝐞 = D := by rw [← e, Matrix.mul_assoc, ← Matrix.map_mul, ← mul_assoc, a]
  have k := rk_add_rk_le (y := D) (z := (q * p).map 𝐞) (p := 1 - B * D) (by rw [← Matrix.mul_assoc, f, Matrix.mul_sub, ← Matrix.mul_assoc, b, Matrix.mul_one, sub_self])
  rw [f, rk_hom, mul_one_sub, ← Matrix.mul_assoc] at k
  exact ⟨_, (q * p).map 𝐞 * B, i, Mx.rk_mul_le_right .., (sub_eq_zero.1 (eq_zero_of_rk fun ε z => by linarith [Mx.rk_mul_le_right q p])).symm, f,
    by rw [← Matrix.mul_assoc, ← Matrix.map_mul, i]⟩

theorem IsCoords.change (c : R.IsCoords S G) {B : Matrix β ι (Up F)} {D : Matrix ι β (Up F)} (back : ∀ x, D *ᵥ B *ᵥ G x = G x) : R.IsCoords S (B *ᵥ G ·) :=
  ⟨fun α _ e z k => (mulVec_mulVec z B (mx G e)).symm.trans (by rw [c.obeys k, mulVec_zero]), fun o => let ⟨A, e⟩ := c.univ o; ⟨A * D, fun x => by rw [← mulVec_mulVec, back, e]⟩,
    fun e r l => c.large e (lt_of_le_of_lt ((congrArg Mx.rk (Matrix.ext fun i j => congrFun (back (e j)) i)).ge.trans (Mx.rk_mul_le_right D (mx (B *ᵥ G ·) e))) l)⟩

theorem IsCoords.nonempty_basis [Serves K F] (c : R.IsCoords S G) (h : R.IsRow S) (𝒪 : Order K F) {Q}
    (gen : ∀ {t : ℚ} {ε : ℝ}, 0 < t → 0 < ε → ∃ (r : ℕ) (e : Fin r → R.Λ), (∀ j, Q (e j)) ∧ Rk ⊤ (R.image S e (t, t)) < .ofReal (ε * area (t, t)))
    (le : ∀ (α : Type) [Fintype α] (e : α → R.Λ), Mx.rk (mx G e) ≤ k) : Nonempty (R.Basis S 𝒪 Q k) := by
  classical
  choose r e plain small using fun i : Set.Ioi (0 : ℚ) × Set.Ioi (0 : ℚ) => gen i.1.2 (Rat.cast_pos.2 i.2.2)
  obtain ⟨s, t⟩ := exists_seq_tendsto (atTop : Filter (Finset (Σ i, Fin (r i))))
  let f (l) (z : s l) := e z.1.1 z.1.2
  choose w p u poly mem rk src eq using fun l => c.exists_frame h 𝒪 (f l) (le ..)
  obtain ⟨y, ey⟩ : ∃ y : ℕ → Matrix ι (Fin k) (Up F), ∀ l, mx G (f l) * w l = y l := ⟨_, fun _ => rfl⟩
  have inside (s : Finset (Σ i, Fin (r i))) : ∀ᶠ l in atTop, ∃ u : Matrix (Fin k) s (Up F), (∀ a b, u a b ∈ 𝒪.ring) ∧ y l * u = mx G fun z : s => e z.1.1 z.1.2 :=
    (t.eventually_ge_atTop s).mono fun l sub => ⟨(u l).submatrix id fun z => ⟨z, sub z.2⟩, fun _ _ => mem .., ey l ▸ Matrix.ext fun a z => congrFun₂ (eq l) a ⟨z, sub z.2⟩⟩
  choose U spec using fun s => (inside s).choice
  have grows (l) : ∀ᶠ j in atTop, Mx.rk (y l) ≤ Mx.rk (y j) := (spec (s l)).mono fun j k =>
    ey l ▸ (Mx.rk_mul_le_left ..).trans ((congrArg Mx.rk k.2).ge.trans (Mx.rk_mul_le_left ..))
  have bdd : BddAbove (.range (Mx.rk <| y ·)) := ⟨_, Set.forall_mem_range.2 fun _ => Mx.rk_le_rows _⟩
  let Low := {x : ℕ × ℚ × ℚ // Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (R.M (x.2.1, x.2.1))) ⊥ < .ofReal ((x.2.2 + Mx.rk (y x.1)) * area (x.2.1, x.2.1))}
  have frac (x : Low) (i j) (l : Mx.rk (y x.1.1) ≤ Mx.rk (y j)) : S.Frac (x.1.2.1, x.1.2.1) x.1.2.2 (y i) (y j) := by
    rw [← ey, ← ey]; exact c.obeys.frac_frame h (poly i · · |>.poly) _ (poly j · · |>.poly) (x.2.trans_le (by rw [ey]; gcongr; exact area_nonneg _))
  obtain ⟨ℓ, int, spans, narrow, low, fixes, const, rank⟩ := Eventually.exists (f := slow) <|
    (eventually_countable_forall.2 fun s => eventually_all.2 fun a => eventually_all.2 fun b => 𝒪.along ((spec s).mono fun _ k => k.1 a b)).and <|
    (eventually_countable_forall.2 fun s => matrixSeqDiagonal_mul ((spec s).mono fun _ k => k.2)).and <|
    (eventually_countable_forall.2 fun i => Pads.Frac.along (y := y) (.of_forall fun l => ey l ▸ c.obeys.frac h (poly l · · |>.poly) _ (small i))).and <|
    (eventually_countable_forall.2 fun x : Low => (Pads.Frac.along (.of_forall (frac x · _ le_rfl))).and (Pads.Frac.along ((grows _).mono (frac x x.1.1)))).and <|
    (matrixSeqDiagonal_mul (x := y) (y := fun l => (p l).map 𝐞) (z := y) (.of_forall fun l => by rw [← ey, Matrix.mul_assoc, src])).and <| (matrixSeqDiagonal_emb (F := F) p).and <|
    rk_matrixSeqDiagonal (x := p) (.of_forall fun l => (rk l).trans (le_ciSup_of_le bdd l (by rw [← eq, ey]; exact Mx.rk_mul_le_left ..)))
  simp only [matrixSeqDiagonal_const] at spans narrow low
  rw [const] at fixes
  generalize matrixSeqDiagonal ℓ y = D at *
  obtain ⟨P, B, idem, le, inv, right, left⟩ := exists_inverse fixes <| rank.trans <| ciSup_le fun l =>
    ey l ▸ (Mx.rk_mul_le_left ..).trans ((congrArg Mx.rk (spans (s l))).ge.trans (Mx.rk_mul_le_left ..))
  have back (x) : D *ᵥ B *ᵥ G x = G x := by
    have : (D * B - 1) * mx G (fun _ : Unit => x) = 0 := eq_zero_of_rk fun ε z => by
      obtain ⟨q, z, l⟩ := exists_pos_rat_lt z
      have k (z : Σ i, Fin (r i)) : (D * B - 1) *ᵥ G (e z.1 z.2) = 0 := by
        have := congrArg ((D * B - 1) * ·) (spans {z})
        simp only [← Matrix.mul_assoc] at this
        rw [Matrix.sub_mul _ _ D, Matrix.mul_assoc, inv, right, Matrix.one_mul, sub_self, Matrix.zero_mul] at this
        exact funext fun i => (congrFun₂ this i ⟨z, by simp⟩).symm
      replace k (n) : Mx.rk ((D * B - 1) * mx G (e n)) = 0 := Mx.rk_eq_zero.2 (Matrix.ext fun i j => congrFun (k ⟨n, j⟩) i)
      exact ((c.obeys.frac_self h _ (small (⟨q, z⟩, ⟨q, z⟩))).mul _).rk_le.trans (add_le_of_nonpos_of_le (k _).le l.le)
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    rw [mulVec_mulVec]; exact funext (congrFun₂ this · ())
  refine ⟨(B *ᵥ G ·), P, c.change back, idem,
    fun _ => by rw [mulVec_mulVec, left], .range fun z : Σ i, Fin (r i) => e z.1 z.2, Set.countable_range _, ?_, fun {t ε} a b => ?_, fun {n ρ} l => ?_⟩
  · rintro _ ⟨z, rfl⟩
    have := congrArg (B * ·) (spans {z})
    simp only [← Matrix.mul_assoc, inv] at this
    exact ⟨plain .., fun i => Set.mem_of_eq_of_mem (congrFun₂ this i ⟨z, by simp⟩).symm (by rw [mul_apply]; exact 𝒪.ring.sum_mem fun _ _ => 𝒪.ring.mul_mem (𝒪.const _) (int ..))⟩
  · obtain ⟨q, z, l⟩ := exists_pos_rat_lt b
    exact ⟨_, e (⟨t, a⟩, ⟨q, z⟩), fun j => ⟨⟨_, j⟩, rfl⟩, (small (⟨t, a⟩, ⟨q, z⟩)).trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right l.le (area_nonneg _))), inv ▸ ((narrow (⟨t, a⟩, ⟨q, z⟩)).mul B).mono l.le⟩
  obtain ⟨x, big, lt⟩ := ((ENNReal.tendsto_ofReal ((tendsto_id.const_add (ρ : ℝ)).mul_const (area (n, n)))).eventually_const_lt l).exists_lt
  obtain ⟨j, big⟩ := exists_lt_of_lt_ciSup (big.trans_le (le.trans rank))
  let x : Low := ⟨(j, n, ρ), lt.trans_le (by gcongr; exacts [area_nonneg _, big.le])⟩
  refine ⟨_, inferInstance, f j, w j, fun z => ⟨z, rfl⟩, poly j, ?_⟩
  rw [show mx (B *ᵥ G ·) (f j) = B * mx G (f j) from rfl, Matrix.mul_assoc, ← inv]
  refine ⟨x.2.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_trans (le_of_eq ?_) (Mx.rk_mul_le_right D _))) (area_nonneg _))),
    ey j ▸ ⟨(low x).1.mul B, (low x).2.mul B⟩⟩
  rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc D, show D * (B * mx G (f j)) = mx G (f j) from Matrix.ext fun i z => congrFun (back _) i, ey]

end FormsAsCovers.Summit.Prime.Yoneda.Letters
