import Gln.GaussianModel.SteinbergForms.Canonical.Forms.RationalPresentation
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ImageModuloPower

noncomputable section
namespace SteinbergForms.Canonical.Forms
open CategoryTheory GaussianFoundations RankTwoForms Filter Topology Finset Matrix Round
open GaussianFoundations.Laurent (Lies)

set_option linter.unusedSectionVars false

variable {m : ℕ} [NeZero m] {ε a b : ℝ} {u w V : Width}

theorem ChartWithDepth.kills {τ ι} [Fintype ι] (C : ChartWithDepth m τ) {y r : C.Form} {s : ι → C.Form} {f} (mem : y ∈ form V ∧ r ∈ form V ∧ ∀ i, s i ∈ form w) (hy : y ∈ form (dg ε)) (z : 0 ≤ ε)
    (l : w ∈ Set.Icc 0 V) (h : C.gauss.row 0 (f * s ·) ≤ a) (k : C.joint (f * y) r ≤ C.norm (f * y) + b) : Kills y r ε (a + b) (V + V) w s := fun v => by
  classical
  let row {R} (s : ι → R) (y : R) := of fun _ : Unit => Sum.elim s fun _ : Unit => y
  have gauss : C.gauss.rel (fun _ => 0) ((row 0 r).map (↑)) ((row s y).map (↑)) ≤ a + b := by
    let M := fromRows (row 0 (f * y)) ((row s y).map (↑))
    have i := C.gauss.rel_le (u := fun _ => 0) (v := fun _ => 0) (f := of fun _ _ : Unit => r.1) (h := of fun _ _ : Unit => f * y) (g := (row 0 r).map (↑)) (k := M) 1 (row 0 1)
      (fromCols 1 0) (by tauto) (by ext _ (_ | _) <;> simp [mul_apply, row]) (by ext _ (_ | _) <;> simp [mul_apply, row, M])
    have j := (C.gauss.le (u := fun _ => 0) (g := M) (fromBlocks (-1) (of fun _ _ => f) 0 1) (fromRows (fromCols 1 0) 1) (by tauto)
      (by ext (_ | _) (_ | _) <;> simp [mul_apply, row, M, one_apply])).trans (C.gauss.blocks (fun _ => 0) (fun _ => 0) (of fun _ : Unit => (f * s ·)) ((row s y).map (↑)) 0).1
    have p := C.gauss.sub (u := fun _ => 0) (v := fun _ => 0) (f := fromRows ((row 0 r).map (↑)) M) (g := fromRows ((row 0 r).map (↑)) ((row s y).map (↑))) (Sum.map id .inr) id
      (by simp [M])
    have q : C.gauss.len (fun _ => 0) (fromRows (of fun _ _ : Unit => r.1) (of fun _ _ : Unit => f * y)) ≤ C.joint (f * y) r := Len.sub _ (Sum.elim 1 0) id (by simp)
    simp only [Len.rel, ChartWithDepth.norm] at *; linarith
  have i := (C.formLen.rel_le (u := Sum.elim (fun _ => v) fun _ => v + w - dg ε) (f := row 0 r) (g := row 0 r) (h := row s y) (k := row s y) 1 1 1
    (.one (Sum.rec (fun _ => le_add_of_nonneg_right (l.1.trans l.2)) fun _ => (sub_le_self _ fun _ => z).trans (add_le_add_right l.2 v))) (by simp) (by simp)).trans <|
      (C.formLen_rel (v + V) (w := V) (by simp [row, mem, widen (mem.2.2 _) l.2])).trans (mul_le_mul_of_nonneg_left gauss (vol_nonneg ..))
  grw [Len.rel, C.formLen.le_target (f := row s y) (u := fun _ => v + w) fun _ => Sum.rec (widen <| mem.2.2 ·) fun _ => widen hy, sub_le_iff_le_add', add_assoc, mul_comm] at i
  exact (i.trans' (C.formLen.sub (f := (row 0 r).fromRows (row s y)) Sum.swap id (by simp [row]))).trans (by simp)

namespace Setting
variable (X : Setting m Bool)

theorem mean {a b : Type} [Fintype a] [Fintype b] (v) (f : Matrix a b X.A) (p) : ℓ.len v (f.map (· p)) + ℓ.len v (f.map (· !p)) = 2 * ℓ.len v f :=
  have e (f : Bool → ℝ) : f p + f (!p) = ∑ p, f p := by cases p <;> simp [add_comm]
  (e _).trans (Fintype.card_mul_expect fun p => ℓ.len v (f.map (· p))).symm

variable {X} {y r : X.A} {f : X.near} {δ : ℝ}

theorem offers (nef : 0 ≤ w) (span : X.Q.SpansAt X.θ w ε a) (hy : y ∈ form (dg δ)) (hr : r ∈ form V) (wide : w + 1 ≤ V) (z : ε ∈ Set.Icc 0 1) (lt : δ < a) (le : δ ≤ ε)
    (close : ∀ p, 1 - δ ≤ γ (y p) ∧ (X.slab p).joint (X.toFn f p * (y p).1) (r p) ≤ min (γ (r p)) (ChartWithDepth.norm _ (X.toFn f p * (y p).1)) + δ) (o) :
    Offers y r ε (ε + ε) (V + V) w (vol m w - (ℓ.row w fun _ : Unit => r o) - ε) := fun S c η ⟨n, _⟩ => by
  obtain ⟨q, off, gives, N, s, hs, l⟩ := fits (f := f) (r := r) nef span n hy lt (fun p => by linarith [(close p).1]) (fun p => by grw [(close p).2, min_le_left]; simpa) S c
  refine ⟨q, off, gives, N, s, hs, (l o).2.trans ((X.factor o).len_eq (r := of fun _ : Unit => s) (fun _ i => (hs i).1) .one _).le, fun v => expect_le univ_nonempty fun p _ =>
    le_of_eq_of_le (congrArg (ℓ.len _) (fromBlocks_map ..)) <| (X.slab p).kills (y := y p) (r := r p) (s := (s · p))
      ⟨widen (hy p) (wide.trans' (le_add_of_nonneg_of_le nef fun _ => le.trans z.2)), hr p, (hs · |>.2 p)⟩ (widen (hy p)) z.1
      ⟨add_nonneg nef fun _ => n.le, wide.trans' (by widths)⟩ (l p).1 (by grw [(close p).2, min_le_right, le]) v⟩

theorem exists_nearly {w : Bool → Width} {R e} (l : ∀ j, (∀ k, 0 < w j k) ∧ w j ≤ u) (le : u ≤ R) (pos : 0 < e) (W) : ∀ᶠ ε in 𝓝[>] 0, ∀ {X : Setting m Bool} {y r : X.A} {V},
    0 ≤ V → y ∈ form (dg ε) → r ∈ form V → (∀ p, 1 - ε ≤ γ (y p)) → (∀ j o, Offers y r ε (ε + ε) W (w j) (vol m (w j) - (ℓ.row (w j) fun _ : Unit => r o) - ε)) →
      ∃ (A B : Cx (placed X.A).bundles) (h : A ⟶ B), Langton.Lines A ∧ B.Pure (u + dg ε) 0 ∧ ∀ p,
        letI β := Langton.arrow₁ (𝔉 := (plain (X.slab p).Form).bundles) u (u + V) (r p); letI E := (X.factor p).embedding; letI K := (X.factor p).theory.twist 0
        ∃ g, (∀ x ≥ 0, u + x ≤ R → (K x).ρ (E.map h ≫ Langton.push g β) ≤ 4 * e) ∧ (K (w p - u)).ρ (Cx.ker (Langton.push g β) ≫ Cx.toMappingCone (E.map h)) ≤ 5 * e ∧
          ∀ x, u + x ∈ Set.Icc 0 R → (K x).h (Langton.cells _ fun _ : Unit => u) + (K x).h (E.obj B) - 2 * (K x).ρ g ≤ 2 * e := by
  have near := (isCompact_Icc (a := 0) (b := R)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε T => vol m (T + dg ε) - vol m T * (1 - ε) + 4 * (ε * vol m (T + dg ε + W)) < e) fun w _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [Ioo_mem_nhdsGT (half_pos pos), nhdsWithin_le_nhds near] with ε ⟨z, lt⟩ near X y r V nef hy hr full h
  choose o least using fun j => Finite.exists_min fun o => ℓ.row (w j) fun _ : Unit => r o
  obtain ⟨N, L, n, s, top, k⟩ := exists_presentation (fun j => h j (o j)) (l · |>.1) z (u + dg ε)
  choose width mem big kills using k
  let f j : Cx.free (L j) (Fin (n j)) 0 ⟶ Cx.free N Unit 0 := Cx.hom (of fun _ => s j) (fun _ i => ⟨mem j i, fun _ => rfl⟩) (by simp)
  have positive j k : 0 < Line.width (L j).1 k := by rw [width]; dsimp; linarith [(l j).2 k]
  refine ⟨_, _, Cx.desc (f true) (f false), ⟨by simp, Sum.rec (fun _ => positive _) fun _ => positive _⟩, ⟨fun _ => top, fun _ => rfl⟩, fun p =>
    (X.factor p).nearly f top width z.le nef (hy p) (hr p) (fun j => ⟨((l j).1 · |>.le), (l j).2⟩) le p ?_ fun T t => ?_⟩
  · exact le_trans (by linarith [big p, least p p]) ((X.factor p).len_eq (r := of fun _ : Unit => s p) (fun _ i => (mem p i).1.1) (Line.one_mem.1 (L p).2).2 (dg ε)).ge
  have i := near T t
  have low p := mul_le_mul_of_nonneg_left (full p) (vol_nonneg m T)
  refine ⟨by linarith [low p, mul_nonneg z.le (vol_nonneg m (T + dg ε + W))], fun j => ?_⟩
  have k := kills j (T + dg ε - w j)
  grw [sub_add_cancel, add_sub_cancel_right, vol_mono (add_le_add_left (sub_le_self (T + dg ε) ((l j).1 · |>.le)) W)] at k
  have sum : jointly (y p) (r p) (s j · p) (T + dg ε - w j) T + jointly (y !p) (r !p) (s j · !p) (T + dg ε - w j) T = 2 * jointly y r (s j) (T + dg ε - w j) T :=
    .trans (by rw [fromBlocks_map, fromBlocks_map]; rfl) (X.mean _ _ p)
  have other : _ ≤ jointly (y !p) (r !p) (s j · !p) (T + dg ε - w j) T := (Space.le_row T (y !p)).trans (ℓ.sub .inl .inr fun _ _ => rfl)
  change jointly (y p) (r p) (s j · p) _ _ ≤ _; linarith [low !p]

end Setting
end SteinbergForms.Canonical.Forms
