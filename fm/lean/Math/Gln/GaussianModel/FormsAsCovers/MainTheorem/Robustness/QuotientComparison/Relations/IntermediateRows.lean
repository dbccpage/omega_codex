import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.RelationRestriction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.KoszulHomology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter RamanujanBound Tests.Filtration Covers Submodule
open Summit.Model Summit.Model.Over
open Summit.Robustness.Exact (projectionDefect)
open scoped ENNReal

noncomputable section

variable {P ι α β : Type} [Divisors P] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c e b' c' p : Deg H} {θ δ : ℝ}

section

variable (N : Y.Mod H) (ξ : α → Subring.center Y.Ring) (ζ : β → Subring.center Y.Ring)

structure Generate (a b : Deg H) : Prop where
  mem (i) : (ξ i).1 ∈ Y.all.sec ↑(b - a)
  top : ⨆ i, (Over.mul N a b (ξ i)).hom.range = ⊤

structure Separate (b c : Deg H) : Prop where
  mem (k) : (ζ k).1 ∈ Y.all.sec ↑(c - b)
  zero (v) : (∀ k, Over.mul N b c (ζ k) v = 0) → v = 0

variable {N}

def above (R : Submodule Y.Cᵐᵒᵖ (N.obj a)) (b : Deg H) : Submodule Y.Cᵐᵒᵖ (N.obj b) := ⨆ i, R.map (Over.mul N a b (ξ i)).hom

def below (R : Submodule Y.Cᵐᵒᵖ (N.obj c)) (b : Deg H) : Submodule Y.Cᵐᵒᵖ (N.obj b) := ⨅ k, R.comap (Over.mul N b c (ζ k)).hom

variable {ξ ζ} {R : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)} {f : Y.Fn}

theorem mul_central {x : Subring.center Y.Ring} {s} (m : x.1 ∈ Y.all.sec ↑(c - a)) (k : s ∈ Y.all.sec ↑(b - a)) (eq : e - b = c - a := by abel) (v) :
    Over.mul N b e x (Over.mul N a b s v) = Over.mul N c e s (Over.mul N a c x v) := by
  rw [mul_mul k (eq ▸ m), mul_mul m (sub_eq_sub_iff_sub_eq_sub.1 eq ▸ k), Subring.mem_center_iff.1 x.2]

theorem Obeys.exact {s} (h : Obeys p R θ δ a c (Y.fn s)) (m : s ∈ Y.all.sec ↑(c - a)) (cv : IsConvex p.1) (z : 0 ≤ θ) : Rk ((R a).map (Over.mul N a c s).hom) (R c) ≤ .ofReal δ := by
  have := h (e := 0) (σ := 1) (q := s) ⟨(convex P).Convex.zero_mem, by rw [sub_zero]; exact Divisors.smul_mem z cv, Y.all.one le_rfl, by rwa [add_zero], by simpa, by simpa⟩
  rwa [sub_zero, Over.mul.eq_def N a a, sub_self, of_one, N.act_one] at this

theorem Rk_above_below {R : Submodule Y.Cᵐᵒᵖ (N.obj a)} {S : Submodule Y.Cᵐᵒᵖ (N.obj c)} {q r} (x : ∀ i, (ξ i).1 ∈ Y.all.sec ↑(b - a)) (m : q ∈ Y.all.sec ↑(b' - b))
    (z : ∀ k, (ζ k).1 ∈ Y.all.sec ↑(c - b')) (h : ∀ i k, Rk (R.map (Over.mul N a c (ζ k * ξ i * q)).hom) S ≤ r) :
    Rk ((above ξ R b).map (Over.mul N b b' q).hom) (below ζ S b') ≤ Fintype.card α * (Fintype.card β * r) := by
  grw [Rk.map_left, above, Rk.iSup_le_sum, Finset.sum_le_card_nsmul _ _ (Fintype.card β * r) fun i _ => ?_, nsmul_eq_mul, Finset.card_univ]
  grw [← Rk.map_left, below, Rk.iInf_le_sum, Finset.sum_le_card_nsmul _ _ r fun k _ => ?_, nsmul_eq_mul, Finset.card_univ]
  grw [← Rk.map_left, ← h i k]
  refine Rk.mono_left ?_
  rintro _ ⟨_, ⟨_, ⟨v, o, rfl⟩, rfl⟩, rfl⟩
  exact ⟨v, o, .symm (((congrArg _ (mul_mul (x i) m v)).trans (mul_mul (Y.all.mul_mem_sub (x i) m) (z k) v)).trans (by rw [Subring.mem_center_iff.1 (ξ i).2 q, mul_assoc]))⟩

theorem Obeys.below {S : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)} (h : Obeys p R θ δ c c' f) (z : ∀ k, (ζ k).1 ∈ Y.all.sec ↑(c - b)) (eq : c' - b' = c - b) (x : S b = below ζ (R c) b)
    (y : S b' = below ζ (R c') b') : Obeys p S θ (Fintype.card β * δ) b b' f := fun e σ q r => by
  grw [x, y, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Link.below.eq_def ζ (R c'), Rk.iInf_le_sum, Finset.sum_le_card_nsmul _ _ (.ofReal δ) fun k _ => ?_, nsmul_eq_mul,
    Finset.card_univ]
  have m : (ζ k).1 ∈ Y.all.sec ↑(c - e - (b - e)) := by simpa using z k
  grw [← h (sub_eq_sub_iff_sub_eq_sub.1 eq ▸ r), Rk.map_left, Rk.map_left]
  exact gauge_le Rk (Over.mul N (b - e) (c - e) (ζ k)).hom fun v o => ⟨Set.mem_of_eq_of_mem (s := R c) (mul_central m (by simpa using r.den) (v := v) (b := b) (e := c)).symm ((mem_iInf _).1 o k),
    Set.mem_of_eq_of_mem (s := R c') (mul_central m (by rw [← sub_add]; exact r.num) (by simpa) v)⟩

theorem obeys_between {S : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)} {ε γ : ℝ} (h : ∀ i k, Obeys p R θ δ a c (Y.fn (ζ k * ξ i) * f)) (x : ∀ i, (ξ i).1 ∈ Y.all.sec ↑(b - a))
    (z : ∀ k, (ζ k).1 ∈ Y.all.sec ↑(c - b')) (low : Rk (S b) (above ξ (R a) b) ≤ .ofReal γ) (high : S b' = below ζ (R c) b') (pos : 0 ≤ δ ∧ 0 ≤ ε ∧ 0 ≤ γ)
    (thick : ∀ ⦃e σ q⦄, IsRatio p θ (b' - b) e f σ q → Rk (Over.mul N (b - e) b σ).hom.ker ⊥ ≤ .ofReal ε ∧ Rk ⊤ (Over.mul N (a - e) a σ).hom.range ≤ .ofReal ε) :
    Obeys p S θ (γ + Fintype.card α * ε + ε + Fintype.card α * (Fintype.card β * δ)) b b' f := fun e σ q r => by
  obtain ⟨_, _, _⟩ := pos
  have m i : (ξ i).1 ∈ Y.all.sec ↑(b - e - (a - e)) := by simpa using x i
  have last := Rk_above_below (R := (R a).comap (Over.mul N (a - e) a σ).hom) (S := R c) (q := q) (r := .ofReal δ) m (by rw [← sub_add]; exact r.num) z fun i k => h i k
    ⟨r.1, r.2, r.3, Y.sec_le (le_of_eq (by push_cast; abel)) (Y.all.mul (Y.all.mul (z k) (x i)) r.num), r.rank, by
      rw [map_mul _ _ q, mul_assoc, ← mul_sub]; exact (rank_mul_le_right ..).trans r.near⟩
  set A := above ξ ((R a).comap (Over.mul N (a - e) a σ).hom) (b - e)
  have next : Rk (above ξ (R a) b) (A.map (Over.mul N (b - e) b σ).hom) ≤ Fintype.card α * .ofReal ε := by
    grw [above.eq_def ξ (R a), Rk.iSup_le_sum, Finset.sum_le_card_nsmul _ _ (.ofReal ε) fun i _ => ?_, nsmul_eq_mul, Finset.card_univ]
    grw [Rk.map_left, ← (thick r).2]
    refine gauge_le Rk .id fun _ o => ⟨trivial, ?_⟩
    rintro ⟨v, rfl⟩
    exact ⟨_, mem_iSup_of_mem i ⟨v, o, rfl⟩, (mul_central (m i) (by simpa using r.den) (v := v) (b := a)).symm⟩
  have first : Rk ((S b).comap (Over.mul N (b - e) b σ).hom) A ≤ .ofReal γ + Fintype.card α * .ofReal ε + .ofReal ε := by
    grw [Rk.triangle _ ((A.map (Over.mul N (b - e) b σ).hom).comap (Over.mul N (b - e) b σ).hom), Rk.comap_le, Rk.triangle (S b) (above ξ (R a) b), low, next, comap_map_eq, Rk.self_sup,
      Rk.anti_right (bot_le (a := A)), (thick r).1]
  grw [Rk.triangle _ (A.map (Over.mul N (b - e) b' q).hom), Rk.map_le, first, high, last]
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_natCast, le_rfl]

end

variable {M : ι → Y.Mod H} {ξ : α → Subring.center Y.Ring} {ζ : β → Subring.center Y.Ring} {R : Submodule Y.Cᵐᵒᵖ ((total M).obj a)} {S : Submodule Y.Cᵐᵒᵖ ((total M).obj c)} {j : ι}

variable (M) in
def side (a : Deg H) (j : ι) : (total M).obj a →ₗ[Y.Cᵐᵒᵖ] (M j).obj a := .proj (φ := fun j => (M j).obj a) j

theorem isoDefect_intermediate_row_le {r} (x : Generate (M j) ξ a b) (z : ∀ j, Separate (M j) ζ b c) (h : ∀ i k, Rk (R.map (Over.mul (total M) a c (ζ k * ξ i)).hom) S ≤ r) :
    projectionDefect (V := fun j => (M j).obj b) Rk j (below ζ S b) ⊔ Rk (below ζ S b) (above ξ R b) ≤
      Fintype.card α * projectionDefect (V := fun j => (M j).obj a) Rk j R + Fintype.card α * (Fintype.card β * r) + Fintype.card β * projectionDefect (V := fun j => (M j).obj c) Rk j S := by
  have gap := Rk_above_below (R := R) (S := S) (r := r) x.mem (Y.all.one_mem_sub b) (z j).mem (by simpa only [mul_one] using h)
  rw [Over.mul, sub_self, of_one, GrMod.act_one, ModuleCat.hom_id, Submodule.map_id] at gap
  have top : Rk ⊤ ((above ξ R b).map (side M b j)) ≤ Fintype.card α * projectionDefect (V := fun j => (M j).obj a) Rk j R := by
    grw [← x.top, Rk.iSup_le_sum, Finset.sum_le_card_nsmul _ _ (projectionDefect (V := fun j => (M j).obj a) Rk j R) fun i _ => le_add_right ?_, nsmul_eq_mul, Finset.card_univ]
    rw [Rk.range_left]
    exact Rk.anti_right (map_le_iff_le_comap.2 fun v m => ⟨_, mem_iSup_of_mem i ⟨v, m, rfl⟩, mul_total v j⟩)
  have ker : Rk (below ζ S b ⊓ (side M b j).ker) ⊥ ≤ Fintype.card β * projectionDefect (V := fun j => (M j).obj c) Rk j S := by
    have : ⨅ k, (Over.mul (total M) b c (ζ k)).hom.ker ≤ ⊥ := fun v m => funext fun i => (z i).zero _ fun k => (mul_total v i).symm.trans (congrFun ((mem_iInf _).1 m k) i)
    grw [Rk.anti_right this, Rk.iInf_le_sum, Finset.sum_le_card_nsmul _ _ (projectionDefect (V := fun j => (M j).obj c) Rk j S) fun k _ => le_add_left ?_, nsmul_eq_mul, Finset.card_univ]
    exact gauge_le Rk (Over.mul (total M) b c (ζ k)).hom fun v m => ⟨⟨(mem_iInf _).1 m.1 k, (mul_total v j).trans ((congrArg _ m.2).trans (map_zero _))⟩, id⟩
  generalize below ζ S b = B, above ξ R b = A at *
  refine le_trans (b := Rk ⊤ ((A ⊓ B).map (side M b j)) + Rk (B ⊓ (side M b j).ker) ⊥) (sup_le (add_le_add (Rk.anti_right (map_mono inf_le_right)) le_rfl) ?_) (add_le_add ?_ ker)
  · refine (Rk.triangle _ (A ⊔ B ⊓ (side M b j).ker) _).trans (add_le_add (gauge_le Rk (side M b j) fun v m => ⟨trivial, fun ⟨w, o, e⟩ =>
      mem_sup.2 ⟨w, o.1, v - w, ⟨B.sub_mem m o.2, (map_sub ..).trans (sub_eq_zero.2 e.symm)⟩, add_sub_cancel ..⟩⟩) ((Rk.self_sup ..).trans_le (Rk.anti_right bot_le)))
  · grw [Rk.triangle _ (A.map (side M b j)), top, Rk.map_le, Rk.self_inf, gap]

end

end FormsAsCovers.Summit.Robustness.Link
