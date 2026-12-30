import Gln.GaussianModel.SteinbergForms.Canonical.Forms.FormComplexes

noncomputable section
namespace SteinbergForms.Canonical.Forms
open CategoryTheory Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent Round Move Cx Theory
open Langton (cells arrow arrow₁ mat_arrow)

set_option linter.unusedSectionVars false

variable {m : ℕ} [NeZero m] {A B : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] [Ring B] [Sited B] [Filtered B] [Space B m]
  {w : Width} {δ ε r : ℝ}

variable (A) in
structure Cut where
  (ϖ ϖ' : A)
  const : ϖ ∈ const
  fixed (g : Laurent.Sym) : g • ϖ = ϖ
  nil : IsNilpotent ϖ
  kills : ϖ' * ϖ = 0
  exact : 1 ≤ γ ϖ + γ ϖ'
  eqn : Bool → A
  rat (p) : ∃ q, eqn p ∈ ratio 1 q
  stable {p x} (y) (g : Laurent.Sym) : eqn p * x = 0 → eqn p * (y * g • x) = 0
  cover {x y} : eqn true * x = 0 → eqn false * y = 0 → ϖ' * (x * y) = 0

theorem mem_plain {x : B} {u v} (h : x ∈ form w) (l : w ≤ v - u := by widths) : x ∈ (plain B).bundles.Hom ((plain B).bundles.O u) ((plain B).bundles.O v) :=
  widen h (l.trans congr($(width_O (𝔅 := (plain B).bundles) v) - $(width_O (𝔅 := (plain B).bundles) u)).ge)

theorem width_plain (w) : Plain.width ((plain B).bundles.O w).1 = w := width_O (𝔅 := (plain B).bundles) w

theorem mat_plain {x : B} {u v} (h : x ∈ form w) (l : w ≤ v - u := by widths) : mat (arrow₁ (𝔉 := (plain B).bundles) u v x) = of fun _ _ => x :=
  Matrix.ext fun _ _ => mat_arrow (fun _ _ => mem_plain h l) ..

theorem Factor.cells_ρ (P : Factor A B) {a b : Type} [Fintype a] [Fintype b] {u : a → Width} {v : b → Width} (f : cells (plain B).bundles u ⟶ cells _ v)
    (p : ∀ i, 0 ≤ u i + w) (q : ∀ j, 0 ≤ v j + w) : (P.theory.twist 0 w).ρ f = ℓ.len (u · + w) (mat f) :=
  have e u := congrArg (· + w) (width_plain (B := B) u)
  (P.twist_ρ f (fun i => ⟨rfl, (p i).trans (e _).ge⟩) fun i => ⟨rfl, (q i).trans (e _).ge⟩).trans (congrArg (ℓ.len (A := B) · _) (funext fun _ => e _))

theorem Factor.cells_h (P : Factor A B) {a : Type} [Fintype a] {u : a → Width} (p : ∀ i, 0 ≤ u i + w) : (P.theory.twist 0 w).h (cells _ u) = size m (u · + w) := by
  classical exact (P.cells_ρ _ p p).trans (ℓ (A := B)).one

theorem arrow_factors {𝔉 : Bundles (Fin 2)} {F G : Cx 𝔉} [Unique G.ι] (x : F ⟶ G) {a b c z s} {u : F.ι → 𝔉.R} (hz : z ∈ 𝔉.Hom (𝔉.O a) (𝔉.O b)) (hs : s ∈ 𝔉.Hom (𝔉.O b) (𝔉.O c))
    (hu : ∀ i, u i ∈ 𝔉.Hom (𝔉.O a) (F.line i) ∧ F.deg i = 0) (one : ∀ i, 1 ∈ 𝔉.Hom (G.line i) (𝔉.O c) ∧ G.deg i = 0) (d : F.d = 0 ∧ G.d = 0)
    (e : s * z = mat x default ⬝ᵥ u) : ∃ (u : _ ⟶ F) (v : _ ⟶ _), arrow₁ a b z ≫ arrow₁ b c s = u ≫ x ≫ v :=
  ⟨hom (of fun i _ => u i) (fun i _ => ⟨(hu i).1, by simp [hu]⟩) (by simp [d]), hom (of fun _ _ => 1) (fun _ i => ⟨(one i).1, by simp [one]⟩) (by simp [d]), by
    ext; rw [mat_comp, mul_apply, Fintype.sum_unique, mat_arrow fun _ _ => hs, mat_arrow fun _ _ => hz]; simp only [mat_comp, mul_apply, Fintype.sum_unique]
    exact e.trans (sum_congr rfl fun _ _ => congrArg (· * _) (one_mul _).symm)⟩

namespace Cut
variable (Z : Cut A) {p : Bool}

theorem smul {x} (g : Laurent.Sym) (h : Z.eqn p * x = 0) : Z.eqn p * g • x = 0 := by simpa using Z.stable 1 g h

theorem move {x} (g : Move) (h : Z.eqn p * x = 0) : Z.eqn p * g.act x = 0 := have ⟨_, e⟩ := (g.eventually_act x).exists; e ▸ Z.smul _ h

theorem divide {L : Line A} {x} (h : x ∈ Line.Hom L 1) (z : Z.ϖ' * x = 0) : ∃ c ∈ Line.Hom L 1, x = Z.ϖ * c := by
  obtain rfl | n := eq_or_ne x 0; exact ⟨0, by simp⟩
  obtain ⟨c, k, e⟩ := exists_solution (v := 0 - L.width) h.1.1 (fun _ : Unit => Line.unit_one (A := A) ▸ const_ratio Z.const) (h.2 n).1.2 (by simpa using IsLine.one) fun t _ => by
    refine (ℓ.le_null (v := fun _ => 0 - L.width + dg t) (h := of fun _ _ : Unit => Z.ϖ') (fun _ => Option.rec (widen h.1.2 (by simp)) fun _ => widen (const_form Z.const))
      (by ext _ (_ | _) <;> simp [mul_apply, z, Z.kills])).trans ?_
    grw [Len.null, ← Len.row, ← Space.le_row, ← Space.le_row, sub_le_iff_le_add, ← mul_add]
    simpa using le_mul_of_one_le_right (vol_nonneg ..) Z.exact
  exact ⟨_, ⟨by simpa using k (), fun _ => h.2 n⟩, by simpa [dotProduct] using e⟩

def sides (z : 0 ≤ r) : Langton.Sides (placed A).bundles r where
  ϖ := Z.ϖ
  mem {L} h := ⟨⟨by simpa using twist_ratio (S := ∅) (const_ratio Z.const) (.of_fixed Z.fixed) (by simpa using Nominal.lies (Line.unit L)), widen (const_form Z.const)⟩,
    fun _ => and_self_iff.2 (Line.one_mem.1 h)⟩
  fixed g := have ⟨_, e⟩ := (g.eventually_act Z.ϖ).exists; e.trans (Z.fixed _)
  nil := Z.nil
  w := -dg (r / 2)
  abs_le _ := abs_le.2 (by constructor <;> dsimp <;> linarith)
  ideal p L := {x | x ∈ (placed A).bundles.Hom L 1 ∧ Z.eqn p * x = 0}
  smul_mem g h := ⟨by simpa only [smul_one] using (placed A).bundles.smul_mem g h.1, Z.move g h.2⟩
  cover h k := Z.divide (by simpa only [smul_one, mul_one] using! (placed A).bundles.tensor_mem h.1 k.1) (Z.cover (Z.move _ h.2) (Z.move _ k.2))

variable (P : Factor A B)

theorem exists_row (p w) (d : 0 < δ) (e : 0 < ε) {S : Set Site} (c : S.Countable) : ∃ (q : _) (ι : Type) (_ : Fintype ι) (t : ι → A), IsLine q (-w) ∧ Lies Sᶜ t ∧
    (∀ i, t i ∈ ratio q 1 ⊓ form w ∧ Z.eqn p * t i = 0) ∧
      ∀ s ∈ form (w - dg δ), P.π (Z.eqn p) * s = 0 → ∃ z ∈ form (dg δ), ∃ u : ι → B, (∀ i, u i ∈ form (dg δ)) ∧ s * z = (P.π ∘ t) ⬝ᵥ u ∧ 1 - ε ≤ γ z := by
  obtain ⟨Q, rat⟩ := Z.rat p
  obtain ⟨q, -, hq⟩ := exists_line A (-w) Q
  have V : 0 < vol m (dg δ) := vol_pos fun _ => d
  let N v := ℓ.null (fun _ => v) (of fun _ _ : Unit => Z.eqn p)
  obtain ⟨η, n, lt, loss⟩ := ((small (f := fun t => t) (g := fun _ => δ) d).and (small (f := fun t => N (dg t + w) - N w + t) (g := fun _ => vol m (dg δ) * ε) (by simpa [V]))).pos
  obtain ⟨ι, _, t, ht, kills, l⟩ := exists_kernel (r := of fun _ _ : Unit => Z.eqn p) (fun _ _ => rat) (fun _ => .one) hq n
  obtain ⟨g, off, -⟩ := exists_off c (t ()) Q
  simp only [sub_neg_eq_add, zero_add] at ht l
  have mem i : g • t () i ∈ ratio (g • q) 1 ⊓ form w ∧ Z.eqn p * g • t () i = 0 :=
    ⟨⟨by simpa using smul_ratio g (ht () i).1, smul_form g (ht () i).2⟩, Z.smul g (by simpa [mul_apply] using congr($kills () i))⟩
  refine ⟨_, ι, ‹_›, _, hq.smul g, off, mem, fun s hs zero => ?_⟩
  obtain ⟨z, hz, u, hu, eq, k⟩ := Space.solve (dg δ) s (dg η) (P.π ∘ (g • t ()))
  refine ⟨z, hz, u, (widen <| hu ·), eq, le_of_mul_le_mul_left ?_ V⟩
  have i : ℓ.row (dg η) (P.π ∘ (g • t ())) = _ := (P.len_eq (r := g • t) (fun _ i => (mem i).1.1) (hq.smul g) _).trans (len_smul ..)
  have j := ℓ.le_null (u := (Option.elim · (dg δ) fun _ => dg η)) (v := fun _ => dg η + w) (h := (of fun _ _ : Unit => Z.eqn p).map P.π)
    (C := of fun _ j => j.elim s (P.π ∘ (g • t ()))) (fun _ => Option.rec (widen hs) fun i => widen (P.π_mem (mem i).1.2))
    (by ext _ (_ | i) <;> simp [mul_apply, zero, ← map_mul, mem])
  rw [Len.null, P.len_eq (r := of fun _ _ => Z.eqn p) (fun _ _ => rat) .one, ← Len.null] at j; linarith

theorem exists_multiple (p) {y : B} {f v} (hy : y ∈ form f) (lo : ∀ k, v k < w k) (hi : w ≤ f + v) : ∀ᶠ δ in 𝓝[>] 0, ∀ ε > 0, ∃ (q : _) (ι : Type) (_ : Fintype ι) (t : ι → A),
    IsLine q (-w) ∧ (∀ i, t i ∈ ratio q 1 ⊓ form w ∧ Z.eqn p * t i = 0) ∧ ∀ s ∈ form v, P.π (Z.eqn p) * s = 0 →
      ∃ z ∈ form (dg δ), ∃ u : ι → B, (∀ i, u i ∈ form (f + v - w + dg δ)) ∧ y * s * z = (P.π ∘ t) ⬝ᵥ u ∧ 1 - ε ≤ γ z := by
  filter_upwards [eventually_mem_nhdsWithin, eventually_all.2 fun k => small (f := fun t => t) (g := fun _ => w k - v k) (sub_pos.2 (lo k))] with δ (d : 0 < δ) thin ε e
  obtain ⟨_, -, dense⟩ := exists_dense A (w := f + v - w + dg (δ / 2)) (add_nonneg (sub_nonneg.2 hi) (by widths)) Set.countable_empty
  obtain ⟨κ, _, a, ha, k⟩ := dense.exists_sum (v := w - v - dg (δ / 2)) fun k => by dsimp; linarith [thin k]
  obtain ⟨b, hb, eq⟩ := k _ (widen (P.σ_mem hy))
  obtain ⟨S, c, on⟩ := exists_lies a
  obtain ⟨η, n, i, j⟩ := ((small (f := ((Fintype.card κ + 1) * ·)) (g := fun _ => δ / 2) (by simpa)).and (small (f := (Fintype.card κ * ·)) (g := fun _ => ε) (by simpa))).pos
  obtain ⟨q, ι, _, t, hq, off, mem, solve⟩ := Z.exists_row P p w n n c
  refine ⟨q, ι, ‹_›, t, hq, mem, fun s hs zero => ?_⟩
  suffices ∀ T : Finset κ, ∃ z ∈ form (dg (#T * η)), ∃ u : ι → B, (∀ i, u i ∈ form (f + v - w + dg (δ / 2 + #T * η))) ∧
      P.π (∑ k ∈ T, a k * b k) * s * z = (P.π ∘ t) ⬝ᵥ u ∧ 1 - #T * η ≤ γ z by
    obtain ⟨z, hz, u, hu, e, l⟩ := this univ
    rw [card_univ] at hz hu l; rw [← dotProduct, ← eq, P.π_σ] at e
    exact ⟨z, widen hz, u, (widen <| hu ·), e, by linarith⟩
  refine Finset.cons_induction ⟨1, one_form (by simp), 0, by simp⟩ fun k T _ ⟨z, hz, u, hu, e, l⟩ => ?_
  have le : #T * η ≤ Fintype.card κ * η := by grw [card_le_univ]
  have : 0 ≤ #T * η := by positivity
  obtain ⟨z', hz', u', hu', e', l'⟩ := solve (P.π (b k) * s * z) (mul_form (Filtered.mul_mem (P.π_mem (hb k)) hs) hz)
    (by simpa [P.π_σ, mul_assoc] using congrArg (P.π · * z) (Z.stable (b k) 1 (P.ker zero)))
  rw [card_cons, Nat.cast_succ]
  refine ⟨z * z', mul_form hz hz', fun i => P.π (a k) * u' i + u i * z', fun i => add_mem (mul_form (P.π_mem (ha k).2) (hu' i)) (mul_form (hu i) hz'), ?_,
    by linarith [le_γ_mul z z']⟩
  simpa [-map_sum, dotProduct, mul_add, add_mul, mul_assoc, sum_add_distrib, Finset.mul_sum, Finset.sum_mul, ((commute_of (on.apply k) (off.apply _)).map P.π).left_comm]
    using congr(P.π (a k) * $e' + ($e) * z')

theorem _root_.SteinbergForms.Canonical.Forms.Factor.h_cone {z : B} {u v} (h : z ∈ form (v - u)) (l : u ≤ v) (p : 0 ≤ u + w) :
    ∀ j ∈ Icc (-1) 0, (P.theory.twist j w).h (cone (arrow₁ (𝔉 := (plain B).bundles) u v z)) ≤ vol m (v + w) - vol m (u + w) * γ z := by
  have q := p.trans (add_le_add_left l w)
  have ρ := P.cells_ρ (arrow₁ (𝔉 := (plain B).bundles) u v z) (fun _ => p) fun _ => q
  rw [mat_plain h] at ρ
  have one {u} (p : 0 ≤ u + w) : (P.theory.twist 0 w).h (cells _ fun _ : Unit => u) = vol m (u + w) := (P.cells_h fun _ => p).trans (by simp)
  have zero {u j} (p : 0 ≤ u + w) (n : 0 ≠ j) := P.vanishes (F := cells _ fun _ : Unit => u) (w := w) (fun _ => n) fun _ => p.trans (congrArg (· + w) (width_plain u)).ge
  have := Space.le_row (u + w) z; have := vol_mono (m := m) (add_le_add_left l w)
  have nonneg j := (P.theory.twist j w).nonneg (arrow₁ (𝔉 := (plain B).bundles) u v z)
  intro j k
  obtain rfl | rfl : j = -1 ∨ j = 0 := by grind
  all_goals simp only [Theory.h_cone, tw, twist_twist, ← Pi.zero_def, add_zero, zero_add, neg_add_cancel]
  exacts [by linarith [one p, zero (j := -1) q (by simp), nonneg (-1)], by linarith [one q, zero (j := 1) p (by simp), nonneg 1]]

theorem fill (z : 0 ≤ r) (p) {y : B} {f v} (hy : y ∈ form f) (lo : ∀ k, v k < r / 2) (hi : dg (r / 2) ≤ f + v) (R : ℝ) (e : 0 < ε) : ∃ δ ∈ Set.Icc 0 ε, ∃ b : (Z.sides z).Row p,
    ∀ s ∈ form v, P.π (Z.eqn p) * s = 0 → ∃ (z : (cells (plain B).bundles fun (_ : Unit) s => -(f + v) s - δ) ⟶ _) (u : _ ⟶ P.embedding.obj b.A) (o : _ ⟶ _),
      z ≫ arrow₁ (𝔉 := (plain B).bundles) (-(f + v)) 0 (y * s) = u ≫ P.embedding.map b.x ≫ o ∧
        ∀ j ∈ Icc (-1) 0, ∀ w : Width, (∀ s, w s ∈ Set.Icc ((f + v) s + 1 / 2) R) → (P.theory.twist j w).h (cone z) ≤ ε := by
  classical
  have near := (isCompact_Icc (a := f + v) (b := dg R)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun δ w => vol m (-(f + v) + w) - vol m (-(f + v) - dg δ + w) * (1 - δ) < ε) fun w _ =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨δ, d, ⟨-, lt⟩, ⟨-, half⟩, near, h⟩ := (Eventually.and (Ioo_mem_nhdsGT e) <| Eventually.and (Ioo_mem_nhdsGT one_half_pos) <| (near.filter_mono nhdsWithin_le_nhds).and
    (Z.exists_multiple P p (w := dg (r / 2)) hy lo hi)).pos
  obtain ⟨q, ι, _, t, hq, mem, solve⟩ := h δ d
  obtain ⟨L, good, rfl, width, -⟩ := Line.exists_good hq (Nominal.lies _)
  have k i : t i ∈ Line.Hom L 1 := ⟨by simpa [width] using (mem i).1, fun _ => ⟨good, .one⟩⟩
  refine ⟨δ, ⟨d.le, lt.le⟩, ⟨hom (F := free (𝔅 := (placed A).bundles) ⟨L, Line.one_mem.2 good⟩ ι 0) (of fun _ => t) (fun _ i => ⟨k i, fun _ => rfl⟩) (by simp),
    ⟨fun _ => width, fun _ => rfl⟩, fun i => ⟨k i, (mem i).2⟩⟩, fun s hs zero => ?_⟩
  obtain ⟨z, hz, u, hu, eq, l⟩ := solve s hs zero
  simp only [exists_and_right]
  refine ⟨arrow₁ (𝔉 := (plain B).bundles) (-(f + v) - dg δ) _ z, arrow_factors (𝔉 := (plain B).bundles) (u := u) _ (mem_plain hz) (mem_plain (Filtered.mul_mem hy hs))
    (fun i => ⟨widen (hu i) (by rw [width_plain]; change _ ≤ L.width - _; rw [width]; widths), rfl⟩)
    (fun _ => ⟨one_form (A := B) (by rw [width_plain]; exact (sub_self _).ge), rfl⟩) (by simp) eq, fun j k w l' => ?_⟩
  refine (P.h_cone (widen hz) (by widths) (fun s => by have := (l' s).1; dsimp at this ⊢; linarith) j k).trans
    ((sub_le_sub_left (mul_le_mul_of_nonneg_left l (vol_nonneg ..)) _).trans (near w ⟨fun s => by linarith [(l' s).1], (l' · |>.2)⟩).le)

end Cut
end SteinbergForms.Canonical.Forms
