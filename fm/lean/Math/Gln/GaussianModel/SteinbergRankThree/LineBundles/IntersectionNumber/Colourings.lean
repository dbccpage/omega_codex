import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.ClassProduct
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Tiling
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.SectionRing

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Lam Set Filter MeasureTheory Function

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {V : Type} [MulAction Γ V] {α β Λ : Type*} [AddCommGroup Λ] {p : Polarisation P Γ}

variable (Γ) in
structure IsColour (c : H → V → α) : Prop where
  smul (γ : Γ) (g v) : c (γ • g) (γ • v) = c g v
  step (v) : IsStep (c · v)

omit [Datum] in
theorem IsColour.map {c : H → V → α} (h : IsColour Γ c) (f : α → β) : IsColour Γ fun g v => f (c g v) :=
  ⟨by simp [h.smul], fun v => (h.step v).map f⟩

omit [Datum] in
theorem IsColour.prod {c : H → V → α} {d : H → V → β} (h : IsColour Γ c) (k : IsColour Γ d) : IsColour Γ fun g v => (c g v, d g v) :=
  ⟨by simp [h.smul, k.smul], fun v => (h.step v).map₂ (k.step v) Prod.mk⟩

omit [Datum] in
theorem isColour_col (T : Tiling Γ H V) : IsColour Γ T.col := ⟨T.col_smul, T.step⟩

variable (M : Mesh P Γ V) [IsLamination P Γ H]

theorem IsColour.exists_tiling (M : Mesh P Γ V) [Nonempty α] {c : H → V → α} (h : IsColour Γ c) {p : V → Set H → Prop} (k : ∀ v, ∀ᶠ Z in fine H, p v Z) :
    ∃ (T : Tiling Γ H V) (e : Fin T.n → α), (∀ g v, c g v = e (T.col g v)) ∧ ∀ j, p (T.v j) (T.Z j) := by
  obtain ⟨T, t⟩ := M.exists_tiling fun v => (h.step v).fine.and (k v)
  suffices ∀ j, ∃ a, ∀ g ∈ T.Z j, c g (T.v j) = a by
    choose e k using this
    exact ⟨T, e, fun g v => let ⟨γ, a, b⟩ := (T.col_eq (g := g) (w := v)).1 rfl; by rw [← k _ _ a, ← b, h.smul], fun j => (t j).2⟩
  intro j
  obtain e | ⟨g, m⟩ := (T.Z j).eq_empty_or_nonempty
  exacts [by simp [e], ⟨_, fun x k => (t j).1 x k g m⟩]

def cell (T : Tiling Γ H V) (j : Fin T.n) : verticalFunctions P Γ H := ⟨T.hat M j, T.isVertical M j⟩

omit [IsLamination P Γ H] in
theorem sum_cell (T : Tiling Γ H V) (n : Fin T.n → ℤ) (g z) : (∑ j, n j • cell M T j).1 g z = M.interp (fun w => n (T.col g w)) z := by
  simpa [cell] using T.sum_hat M (n ·) g z

structure Form.IsLocal {wt : verticalFunctions P Γ H →+ Λ} (B : Form wt) (ι : Line.tame H p →+ Λ) (A : Set (H × P)) : Prop where
  wt (δ : verticalFunctions P Γ H) (t) : wt δ = ι ⟨vert Γ δ, t⟩
  support {δ : verticalFunctions P Γ H} : 0 ≤ δ.1 → (∀ p ∈ A, δ.1 p.1 p.2 = 0) → B.map δ = 0
  apart {δ : Fin 5 → verticalFunctions P Γ H} : (∀ i, 0 ≤ (δ i).1) → (∀ g z, ∃ i, (δ i).1 g z = 0) → B.weight id δ = 0
  trivial {a b c : verticalFunctions P Γ H} {ν : Line.tame H p} (s t) : 0 ≤ a.1 → 0 ≤ b.1 → 0 ≤ c.1 →
    ν.1.TrivialOn p {p | 0 < a.1 p.1 p.2 ∧ 0 < b.1 p.1 p.2 ∧ 0 < c.1 p.1 p.2} → B.map a (ι ⟨vert Γ b, s⟩) (ι ⟨vert Γ c, t⟩) (ι ν) = 0
  trivial₁ {a : verticalFunctions P Γ H} {ν : Line.tame H p} : 0 ≤ a.1 → ν.1.TrivialOn p {p | 0 < a.1 p.1 p.2} → B.map a (ι ν) = 0

theorem exists_parts (T : Tiling Γ H V) (j) {δ : H → P → ℝ} (d : IsVertical Γ δ) {ν : Line P Γ H} (t : ν.Tame p)
    (h : ∀ g v, T.col g v = j → ∃ l ∈ unitLogs P, ∀ z, 0 < M.hat v z → 0 < δ g z → ν.log g z = l z) :
    ∃ (S : Tiling Γ H V) (s : Finset (Fin S.n)), cell M T j = ∑ i ∈ s, cell M S i ∧
      ∀ i ∈ s, ν.TrivialOn p {x | 0 < S.hat M i x.1 x.2 ∧ 0 < δ x.1 x.2} := by
  choose R r using M.bounded
  have := Nonempty.intro j
  obtain ⟨S, e, c, k⟩ := (isColour_col T).exists_tiling M fun v => (fine_trivialOn H p (R v)).and ((d.step (R v)).fine.and (ν.step (R v)).fine)
  refine ⟨S, Finset.univ.filter (e · = j), ?_, fun i m => ?_⟩
  · ext g z
    have := S.sum_hat M (fun i => if e i = j then 1 else 0) g z
    simp only [← c, boole_mul, ← Finset.sum_filter] at this
    exact this.symm.trans (by simp [cell])
  obtain ⟨l, u, w⟩ : ∃ l ∈ unitLogs P, ∀ g ∈ S.Z i, ∀ z, 0 < M.hat (S.v i) z → 0 < δ g z → ν.log g z = l z := by
    obtain n | ⟨g, n⟩ := (S.Z i).eq_empty_or_nonempty
    · exact ⟨0, zero_mem _, by simp [n]⟩
    obtain ⟨l, u, w⟩ := h g (S.v i) (by simpa [c, S.col_v n] using m)
    refine ⟨l, u, fun x a z y o => ?_⟩
    exact (congrFun ((k i).2.2 x a g n) ⟨z, r _ _ y⟩).trans (w z y (o.trans_eq (congrFun ((k i).2.1 x a g n) ⟨z, r _ _ y⟩)))
  refine ((k i).1 ν t l u).of_orbit fun x ⟨a, b⟩ => ?_
  obtain ⟨v, o, y⟩ := (S.hat_pos M).1 a
  obtain ⟨γ, n, o⟩ := S.col_eq.1 o
  rw [← M.hat_smul γ, o] at y
  exact ⟨γ, n, r _ _ y, w _ n _ y (b.trans_eq (d.smul γ ..).symm)⟩

namespace Form.IsLocal

variable {wt : verticalFunctions P Γ H →+ Λ} {B : Form wt} {ι : Line.tame H p →+ Λ} {A : Set (H × P)} (h : B.IsLocal ι A) {T : Tiling Γ H V}
include h

theorem congr {δ ε : verticalFunctions P Γ H} (e : ∀ x ∈ A, δ.1 x.1 x.2 = ε.1 x.1 x.2) : B.map δ = B.map ε := by
  have a := h.support (δ := δ - δ ⊓ ε) (fun _ _ => sub_nonneg.2 inf_le_left) fun x m => by simp [e x m]
  have b := h.support (δ := ε - δ ⊓ ε) (fun _ _ => sub_nonneg.2 inf_le_right) fun x m => by simp [e x m]
  rw [map_sub, sub_eq_zero] at a b; rw [a, b]

theorem exists_point {δ : Fin 5 → verticalFunctions P Γ H} (n : ∀ i, 0 ≤ (δ i).1) (w : B.weight id δ ≠ 0) : ∃ x ∈ A, ∀ i, 0 < (δ i).1 x.1 x.2 := by
  by_contra! c
  let m : verticalFunctions P Γ H := ⟨_, ((((δ 0).2.inf (δ 1).2).inf (δ 2).2).inf (δ 3).2).inf (δ 4).2⟩
  have l (i g z) : m.1 g z ≤ (δ i).1 g z := by fin_cases i <;> simp [m]
  have e (g z) : ∃ i, (δ i).1 g z = m.1 g z := by simp only [Fin.exists_fin_succ, m]; grind
  have z : B.map m = 0 := h.support (fun g z => let ⟨i, k⟩ := e g z; k ▸ n i g z) fun x a =>
    let ⟨i, k⟩ := c x a; let ⟨j, e⟩ := e x.1 x.2; ((l i ..).trans k).antisymm (e ▸ n j _ _)
  have z₁ (a x y u) : B.map a (wt m) x y u = 0 := by rw [B.swap₀, z]; rfl
  have z₂ (a x y u) : B.map a x (wt m) y u = 0 := by rw [B.swap₁, z₁]
  have z₃ (a x y u) : B.map a x y (wt m) u = 0 := by rw [B.swap₂, z₂]
  have z₄ (a x y u) : B.map a x y u (wt m) = 0 := by rw [B.swap₃, z₃]
  have := h.apart (δ := (δ · - m)) (fun i g z => sub_nonneg.2 (l i g z)) fun g z => (e g z).imp fun _ => sub_eq_zero.2
  exact w (by simpa [weight, z, z₁, z₂, z₃, z₄] using this)

theorem exists_simplex {J} (w : B.weight (cell M T) J ≠ 0) : ∃ x ∈ A, ∃ v : Fin 5 → V, J = (fun i => T.col x.1 (v i)) ∧ ∀ i, 0 < M.hat (v i) x.2 := by
  obtain ⟨x, a, k⟩ := h.exists_point (δ := cell M T ∘ J) (fun _ => T.hat_nonneg M _) w
  choose v c k using fun i => (T.hat_pos M).1 (k i)
  exact ⟨x, a, v, by simp [c], k⟩

theorem unit₁ {j} {ν : Line.tame H p} (k : ∀ g v, T.col g v = j → ∃ l ∈ unitLogs P, ∀ z, 0 < M.hat v z → ν.1.log g z = l z) :
    B.map (cell M T j) (ι ν) = 0 := by
  obtain ⟨S, s, e, t⟩ := exists_parts M T j .one ν.2 (by simpa using k)
  rw [e, map_sum, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_eq_zero fun i m => h.trivial₁ (S.hat_nonneg M i) ((t i m).mono fun _ a => ⟨a, one_pos⟩)

theorem unit {j} {b c : verticalFunctions P Γ H} {ν : Line.tame H p} (x : 0 ≤ b.1) (y : 0 ≤ c.1)
    (k : ∀ g v, T.col g v = j → ∃ l ∈ unitLogs P, ∀ z, 0 < M.hat v z → 0 < b.1 g z → 0 < c.1 g z → ν.1.log g z = l z) :
    B.map (cell M T j) (wt b) (wt c) (ι ν) = 0 := by
  obtain ⟨S, s, e, t⟩ := exists_parts M T j (b.2.inf c.2) ν.2 (by simpa using k)
  simp only [e, map_sum, AddMonoidHom.finsetSum_apply, h.wt b (tame_vert ..), h.wt c (tame_vert ..)]
  exact Finset.sum_eq_zero fun i m => h.trivial _ _ (S.hat_nonneg M i) x y ((t i m).mono fun _ a => ⟨a.1, lt_min a.2.1 a.2.2⟩)

theorem kills {i j k n} (u : ∀ g v, T.col g v = i → ∃ m ∈ M.units, ∀ z, 0 < M.hat v z → 0 < T.hat M j g z → 0 < T.hat M k g z →
    ∀ w, 0 < M.hat w z → n (T.col g w) = m w) : B.Kills (cell M T) i j k n := fun x => by
  let δ := ∑ a, n a • cell M T a
  rw [h.wt δ (tame_vert ..), h.unit M (T.hat_nonneg M j) (T.hat_nonneg M k)]; · rfl
  intro g v c
  obtain ⟨m, u, e⟩ := u g v c
  refine ⟨_, u, fun z a b c => ?_⟩
  simp only [log_vert δ.2]; rw [sum_cell]; exact M.interp_congr fun w d => by rw [e z a b c w d]

end Form.IsLocal

end SteinbergRankThree.Bundles.Number
