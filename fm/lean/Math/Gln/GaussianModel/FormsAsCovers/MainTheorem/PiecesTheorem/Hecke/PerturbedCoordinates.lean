import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PatchCancellation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.EquivariantTheta

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests Space Filter Finset
open MvPolynomial (X C supported)
variable {P Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {S D F G U V e α : P → ℝ} {c : ℝ} {k : ℕ} {g : P → Λ} {w : Weight Λ} {ζ θ : Poly P}

theorem exists_weighted (h : Y.IsLabel e g) (w : Weight Λ) (m : θ ∈ supported ℝ {u | u ∈ Y.Div ∧ Below u e}) (z : θ.constantCoeff = 0) :
    ∃ ζ ∈ supported ℝ Y.Div, Y.Freezes e g ζ fun x => C (w x) * θ := by
  suffices ∃ ζ ∈ supported ℝ Y.Div, Y.Freezes e g ζ fun x => C (w x) * (θ - C θ.constantCoeff) by simpa [z] using this
  clear z
  induction m using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨u, ⟨d, b⟩, rfl⟩ := m; exact ⟨_, MvPolynomial.X_mem_supported.2 (h.weigh_div w d b), by simpa using h.label_constant_weigh w d b⟩
  | algebraMap => exact ⟨0, zero_mem _, by simpa using Freezes.const⟩
  | add _ _ _ _ a b => obtain ⟨⟨_, x, a⟩, _, y, b⟩ := And.intro a b; exact ⟨_, add_mem x y, by convert a.add b using 2; simp only [map_add]; ring⟩
  | mul f g _ m a b =>
    obtain ⟨⟨_, x, a⟩, _, y, b⟩ := And.intro a b
    exact ⟨_, add_mem (mul_mem x (MvPolynomial.supported_mono (fun _ => And.left) m)) (mul_mem y (Subalgebra.algebraMap_mem _ f.constantCoeff)), by
      convert (a.mul g).add (b.mul (algebraMap ℝ _ f.constantCoeff)) using 2; simp only [map_mul, MvPolynomial.algebraMap_eq]; ring⟩

theorem null_weighted (h : Y.IsLabel e g) (f : Y.Freezes e g ζ fun x => C (w x) * θ) (l : ∀ p, 0 < D p → D p ≤ e p) (z : θ ∈ Y.null G) (pos : 0 < c)
    (b : ∀ p, 0 < D p → w (g p) ≠ 0 → D p ≤ c * G p) : ζ ∈ Y.null D := h.null f l fun x => by
  by_cases o : w x = 0
  · exact ⟨_, univ_mem, by simp [o]⟩
  refine ⟨_, w.continuous.continuousAt.eventually_ne o, Ideal.mul_mem_left _ _ (null_of_le z c fun p q => ?_)⟩
  obtain ⟨m, q⟩ := indicator_pos.1 q
  exact (Set.indicator_of_mem m _).trans_le (b p q m)

theorem weighted_congr {ζ' θ'} (h : Y.IsLabel e g) (f : Y.Freezes e g ζ fun x => C (w x) * θ) (f' : Y.Freezes e g ζ' fun x => C (w x) * θ')
    (l : D ≤ e) (z : Y.toChow D θ = Y.toChow D θ') : ζ - ζ' ∈ Y.null D :=
  null_weighted h (by simpa only [mul_sub] using f.sub f') (fun p _ => l p) (toChow_eq.1 z) one_pos (by simp)

def Moves (e : ℝ) (a a' t : Fin k → ℝ) : Prop := ∃ (A : Fin k → ℝ) (κ : ℝ), ∀ i, a i = min e (A i) ∧ a' i = min e (A i + t i - κ)

variable (Y V e α) in
structure Side (a t : Fin k → P → ℝ) : Prop where
  frame : Y.IsFrame e a
  coordinateMemDivisors (i) : t i ∈ Y.Div
  small (i p) : |t i p| ≤ min (V p) (e p)
  div : α ∈ Y.Div
  min (p) : (∀ i, α p ≤ a i p + t i p) ∧ ∃ i, a i p + t i p = α p

variable {a a' t : Fin k → P → ℝ} {i : Fin k}

theorem exists_side [NeZero k] (f : Y.IsFrame e a) (d : ∀ i, t i ∈ Y.Div) (s : ∀ i p, |t i p| ≤ min (V p) (e p)) : ∃ α, Side Y V e α a t :=
  (exists_min (fun i => add_mem (f.div i) (d i)) univ_nonempty).imp fun _ h => ⟨f, d, s, h.1, by simpa using h.2⟩

namespace Side
variable (h : Side Y V e α a t)
include h

theorem abs_le (p) : |α p| ≤ Min.min (V p) (e p) := by
  obtain ⟨⟨i, x⟩, j, y⟩ := And.intro (h.frame.zero p) (h.min p).2
  exact _root_.abs_le.2 ⟨by linarith [neg_le_of_abs_le (h.small j p), h.frame.nonneg j p], by linarith [le_of_abs_le (h.small i p), (h.min p).1 i]⟩

theorem bounds (i p) : -V p ≤ t i p ∧ t i p ≤ V p ∧ -V p ≤ α p ∧ α p ≤ V p :=
  and_assoc.1 ⟨_root_.abs_le.1 (le_min_iff.1 (h.small i p)).1, _root_.abs_le.1 (le_min_iff.1 (h.abs_le p)).1⟩

theorem below (i) : α - a i ∈ Y.Div ∧ Below (α - a i) e := ⟨sub_mem h.div (h.frame.div i), 2, by simp, fun p => by
  grw [Pi.sub_apply, abs_sub, h.abs_le, min_le_right, abs_of_nonneg (h.frame.nonneg i p), h.frame.le, two_mul]⟩

theorem moves {p} (f : Y.IsFrame e a') (m : Moves (e p) (a · p) (a' · p) (t · p)) (l : a' i p + 4 * V p < e p) : a' i p = a i p + t i p - α p := by
  obtain ⟨A, κ, m⟩ := m
  obtain ⟨⟨r, x⟩, j, y⟩ := And.intro (f.zero p) (h.min p).2
  have := m i; have := m r; have := m j; have := h.bounds i p; have := h.bounds j p; have := (h.min p).1 r; have := f.nonneg j p; have := f.nonneg i p
  clear m; grind

theorem isLow {τ : Fin k → Poly P} (z : ∀ j, X (t j) - τ j ∈ Y.null F) (l : F ≤ D) (s : ∀ p, 0 < D p → 2 * D p ≤ e p - a i p - 2 * V p)
    (c : ∀ j, (∀ p, 0 < F p → a j p - 2 * V p < 2 * D p) ∨ ∀ p, 0 < F p → D p < a j p - 2 * V p) :
    ∃ I, IsLow Y F I (fun j => a j + t j - a i) τ (α - a i) ∧ ∀ p, 0 < F p → ∀ j, a j p - 2 * V p ≤ D p → j ∈ I := by
  classical
  have := h.coordinateMemDivisors; have := h.frame.div
  have m (p) (q : 0 < F p) (j) (l : a j p - 2 * V p ≤ D p) : j ∈ ({j | ∀ p, 0 < F p → a j p - 2 * V p < 2 * D p} : Finset _) :=
    mem_filter.2 ⟨mem_univ _, (c j).resolve_right fun h => (h p q).not_ge l⟩
  refine ⟨_, ⟨(h.below i).1, fun j => by divisor, fun j m => ?_, fun p _ j _ => sub_le_sub_right ((h.min p).1 j) _, fun p q => ?_⟩, m⟩
  · rw [← toChow_eq, ← toChow_eq.2 (z j), mk_X, mk_X, cls_sub, cls_add, h.frame.cls_eq (i := j) (j := i), add_sub_cancel_left]
    intro p q
    obtain ⟨_, _, -⟩ := h.bounds i p
    constructor <;> linarith [(mem_filter.1 m).2 p q, s p (q.trans_le (l p)), h.frame.nonneg i p, l p]
  · obtain ⟨j, z⟩ := (h.min p).2
    obtain ⟨_, _, _, _⟩ := h.bounds j p
    exact ⟨j, m p q j (by linarith [l p]), by simp [z]⟩

end Side

variable {π : Patch Y k Λ} {β : P → ℝ}

theorem slope_null (h : Side Y V π.e α π.a t) (h' : Side Y V π.e β π.b (-t)) (dV : V ∈ Y.Div) (i j) :
    slope univ (X <| t ·) (-X (α - π.a i)) (X (β - π.b j)) ∈ Y.null (π.piece i j ⊓ π.main - (2 : ℝ) • V) := by
  refine null_of_le (D := (2⁻¹ : ℝ) • (π.piece i j ⊓ π.main - (2 : ℝ) • V)) (null_of_div fun D d _ s => ?_) 2 (by simp)
  replace s (p) (q : 0 < D p) : 2 * D p ≤ π.e p - π.a i p - 2 * V p ∧ 2 * D p ≤ π.e p - π.b j p - 2 * V p ∧ 2 * D p ≤ π.main p - 2 * V p := by
    have := s p q; simp only [Patch.piece, Pi.smul_apply, Pi.inf_apply, Pi.sub_apply, Pi.sup_apply, smul_eq_mul] at this; clear s; grind
  refine null_split (fun x => Sum.elim π.a π.b x - (2 : ℝ) • V) (fun x => sub_mem (x.rec π.left.div π.right.div) (Y.Div.smul_mem _ dV)) d fun F l c => ?_
  obtain ⟨I, x, mi⟩ := h.isLow (τ := (X <| t ·)) (by simp) l (fun p q => (s p q).1) fun n => c (.inl n)
  obtain ⟨J, y, mj⟩ := h'.isLow (τ := -(X <| t ·)) (fun n => toChow_eq.1 (by simp [cls_neg (h.coordinateMemDivisors n)])) l (fun p q => (s p q).2.1) fun n => c (.inr n)
  refine x.theta y (subset_univ _) d l fun p q n _ x => ?_
  obtain ⟨s₁, -, s₂⟩ := s p (q.trans_le (l p))
  have := (h.bounds n p).2.2.2; have := (h'.bounds n p).2.2.2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at x ⊢
  obtain ⟨r, ne, y⟩ := π.twice p n (by linarith [l p, π.left.nonneg i p]) (by linarith [l p])
  exact ⟨r, mem_inter.2 ⟨mi p q r (by linarith [π.right.nonneg r p]), mj p q r (by linarith [π.left.nonneg r p])⟩, ne, by linarith⟩

theorem exists_slant (dS : S ∈ Y.Div) (dU : U ∈ Y.Div) (dV : V ∈ Y.Div) (one : 1 ≤ c)
    (adm : ∀ p, 0 < S p → 0 < π.e p → w (π.label p) ≠ 0 → U p ≤ c * (π.e p + π.main p + V p)) (dt : ∀ i, t i ∈ Y.Div) (le : ∀ i p, |t i p| ≤ V p) :
    ∃ s ∈ piecewise Y S (U - (6 * c) • V), ∀ B ∈ Y.Div, (∀ i, X (t i) ∈ Y.null (S ⊓ B)) → ∀ π' : Patch Y k Λ, π'.e = π.e → π'.label = π.label →
      (∀ p, 0 < S p → 0 < B p → 0 < π.e p → Moves (π.e p) (π.a · p) (π'.a · p) (t · p) ∧ Moves (π.e p) (π.b · p) (π'.b · p) (-t · p)) →
      Fits S B U V (6 * c) π' w s := by
  have : NeZero k := ⟨by linarith [π.two_le]⟩
  have de := π.isLabel.div; have := π.piece_div; have := π.left.div; have := π.right.div
  have pe (p) : 0 ≤ π.e p := π.isLabel.nonneg p
  have pV (p) := (abs_nonneg _).trans (le 0 p)
  have cV (p) := le_mul_of_one_le_left (pV p) one
  obtain ⟨u, du, lu, eu⟩ : ∃ u : Fin k → P → ℝ, (∀ i, u i ∈ Y.Div) ∧ (∀ i p, |u i p| ≤ min (V p) (π.e p)) ∧ ∀ p, V p ≤ π.e p → ∀ i, t i p = u i p := by
    refine ⟨fun i => t i ⊓ π.e ⊔ -π.e, fun i => by divisor, fun i p => ?_, fun p _ i => ?_⟩ <;> have a := le i p <;> have b := pe p <;>
      simp only [Pi.sup_apply, Pi.inf_apply, Pi.neg_apply] <;> clear adm cV <;> grind
  obtain ⟨α, h⟩ := exists_side π.left du lu
  obtain ⟨β, h'⟩ := exists_side (t := -u) (V := V) π.right (fun i => neg_mem (du i)) (by simpa only [Pi.neg_apply, abs_neg])
  have := h.div; have := h'.div
  have x {v} (m : v ∈ {u | u ∈ Y.Div ∧ Below u π.e}) := (MvPolynomial.X_mem_supported (R := ℝ)).2 m
  choose ζ mζ fr using fun i j => exists_weighted (θ := slope univ (X <| u ·) (-X (α - π.a i)) (X (β - π.b j))) π.isLabel w
    (sum_mem fun _ _ => mul_mem (prod_mem fun i _ => x ⟨du i, 1, zero_le_one, fun p => by simpa using (le_min_iff.1 (lu i p)).2⟩)
      (sum_mem fun _ _ => mul_mem (pow_mem (neg_mem (x (h.below i))) _) (pow_mem (x (h'.below j)) _))) <| by
    obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' π.two_le
    simp [slope_zero, e, geom_succ]
  clear x
  let F (x : Option (Fin k × Fin k)) := x.elim (U - c • π.e - (3 * c) • V) fun x => π.piece x.1 x.2 - (2 : ℝ) • V
  have dF (x) : F x ∈ Y.Div := by obtain _ | x := x <;> dsimp [F] <;> divisor
  have sub (i j) : F (some (i, j)) ≤ π.piece i j := fun p => sub_le_self _ (mul_nonneg two_pos.le (pV p))
  have wall (i j) : degree (ζ i j) ∈ zero Y S (F (some (i, j)) ⊓ F none) := by
    refine degree_zero dS (by divisor) (null_weighted π.isLabel (fr i j) (fun p _ => inf_le_right.trans (inf_le_left.trans ((sub i j).trans (π.piece_le i j) p)))
      (slope_null h h' dV i j) (one_pos.trans_le one) fun p q o => ?_)
    obtain ⟨s, a, -⟩ := (lt_inf_iff.1 q).imp_right lt_inf_iff.1
    have := adm p s (a.trans_le ((sub i j).trans (π.piece_le i j) p)) o
    change _ ≤ c * (min _ _ - 2 * V p)
    rw [← min_sub_sub_right, mul_min_of_nonneg _ _ (by positivity)]
    exact inf_le_right.trans (min_le_min (le_mul_of_one_le_left a.le one) (by dsimp [F]; linarith))
  obtain ⟨s, pw, es⟩ := exists_glue (B := U - (6 * c) • V) (c := 2 * c) dS F (·.elim 0 fun x => degree (ζ x.1 x.2)) dF
    (Option.rec (by simpa using degree_piecewise (ζ := 0) dS) fun _ => degree_piecewise dS (mζ _ _)) (by
      rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩)
      · simp
      · simpa [inf_comm] using wall i' j'
      · simpa using wall i j
      simp only [Option.elim, ← map_sub]
      have on (p) (q : 0 < (S ⊓ (F (some (i, j)) ⊓ F (some (i', j')))) p) := (lt_inf_iff.1 (lt_inf_iff.1 q).2).imp
        (fun q => π.piece_pos.1 (q.trans_le (sub _ _ p))) fun q => π.piece_pos.1 (q.trans_le (sub _ _ p))
      refine degree_zero dS (by divisor) (weighted_congr π.isLabel (fr i j) (fr i' j') (inf_le_right.trans (inf_le_left.trans ((sub i j).trans (π.piece_le i j)))) ?_)
      simp (disch := divisor) only [map_slope, map_neg, mk_X, cls_sub]
      rw [π.left.cls_eq fun p q => ⟨(on p q).1.1, (on p q).2.1⟩, π.right.cls_eq fun p q => ⟨(on p q).1.2, (on p q).2.2⟩]) (by linarith) fun p q => by
    obtain ⟨i, j, e⟩ := π.exists_piece p
    have l : (S ⊓ (U - (6 * c) • V)) p ≤ U p - 6 * c * V p := inf_le_right
    generalize (S ⊓ (U - (6 * c) • V)) p = x at q l
    obtain b | b := le_total x (2 * c * (π.e p - 2 * V p))
    · exact ⟨some (i, j), by simpa [F, e]⟩
    have : x ≤ 2 * F none p := by dsimp [F]; linarith [cV p, pV p]
    exact ⟨none, by nlinarith⟩
  refine ⟨s, pw, fun B dB null π' e el mv => ⟨pw.1, fun i j => ?_, zero_mono (G := F none) (by simpa using es none) (.of_le fun p => by
    dsimp [F]; rw [e]; nlinarith [cV p, pV p, pe p])⟩⟩
  have := π'.piece_div; have := π'.left.div; have := π'.right.div
  generalize eG : B ⊓ (π'.piece i j - (6 * c) • V) = G
  have dG : G ∈ Y.Div := by rw [← eG]; divisor
  have lG (p) : G p ≤ B p ∧ G p ≤ π.e p - π'.a i p - 6 * V p ∧ G p ≤ π.e p - π'.b j p - 6 * V p := (le_inf_iff.1 (congrFun eG p).ge).imp_right fun l => by
    dsimp [Patch.piece] at l; rw [e] at l
    constructor <;> linarith [le_max_left (π'.a i p) (π'.b j p), le_max_right (π'.a i p) (π'.b j p), cV p]
  have on (p) (q : 0 < (S ⊓ G) p) : (∀ i, t i p = u i p) ∧ π'.a i p = π.a i p + u i p - α p ∧ π'.b j p = π.b j p + -u j p - β p := by
    obtain ⟨⟨s, q⟩, a, b, d⟩ := And.intro (lt_inf_iff.1 q) (lG p)
    have := pV p; have := π'.left.nonneg i p
    have eq := eu p (by linarith)
    replace mv := mv p s (q.trans_le a) (by linarith)
    simp only [eq] at mv
    exact ⟨eq, h.moves (e ▸ π'.left) mv.1 (by linarith), h'.moves (e ▸ π'.right) mv.2 (by linarith)⟩
  rw [← sub_add_sub_cancel _ (degree (ζ i j)), ← map_sub]
  refine add_mem (zero_mono (es (some (i, j))) ⟨1, zero_le_one, fun p s q => ?_⟩) (degree_zero dS dG (weighted_congr π.isLabel (fr i j)
    (e ▸ el ▸ π'.freezes_form w i j) (inf_le_right.trans fun p => by linarith [(lG p).2.1, pV p, π'.left.nonneg i p]) ?_))
  · have a := (on p (lt_inf_iff.2 ⟨s, q⟩)).2; have b := (lG p).2; have x := h.bounds i p; have y := h'.bounds j p
    dsimp [F, Patch.piece] at y ⊢; clear * - a b x y; grind
  have z (i) : Y.cls (S ⊓ G) (u i) = 0 :=
    (cls_congr (fun p q => (on p q).1 i) (dt i) (du i)).symm.trans (cls_eq_zero.2 (null_mono (null i) fun p _ => inf_le_inf_left _ (lG p).1))
  simp only [Patch.theta, map_slope, map_geom, map_neg, mk_X, cls_congr (u := π'.a i) (v := π.a i + u i - α) (Y := Y) fun p q => (on p q).2.1,
    cls_congr (u := π'.b j) (v := π.b j + -u j - β) (Y := Y) fun p q => (on p q).2.2]
  simp (disch := divisor) only [cls_sub, cls_add, cls_neg, z, slope_zero]
  simp

end FormsAsCovers.Summit.Hecke
