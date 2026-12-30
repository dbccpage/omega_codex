import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.Lattice
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι]

omit [c.Spectral] [c.spectrum.Growth] in
theorem _root_.GaussianFoundations.Points.Construction.Compare.deg_pow [c.Spectral] {V : Vars c} {x} {X : L.Sub Unit} (h : V.Fin x X) : V.deg x (X.pow ι) = Nat.card ι * V.deg x X := by
  rw [Vars.deg, PHom.map_pow _ h.2.1, ht_pow h.2.2, rk_pow, Vars.deg]; ring

structure CommonGrading (V W₀ W : Stages c U I) where
  over₀ (n) : (W₀ n).J → (V n).J
  over₁ (n) : (W n).J → (V n).J
  part : W₀.Family Unit
  sites₀ : W₀.sites ⊆ W.sites
  sites : V.sites ⊆ W.sites
  on_part (n j) : On W.sites (part n j)
  vars₀ (n j) : (W₀ n j).vars = (V n (over₀ n j)).vars
  vars (n j) : (W n j).vars = (V n (over₁ n j)).vars
  probe_over_base (n j) : Set.range (W₀ n j).probe = Set.range (V n (over₀ n j)).probe
  probe (n j) : Set.range (W n j).probe = Set.range (V n (over₁ n j)).probe
  weight₀ (n j) : (W₀ n).weight j = (V n).weight (over₀ n j)
  weight (n j) : (W n).weight j = (V n).weight (over₁ n j)
  fin_part (n j) : (V n (over₀ n j)).Fin (part n j)
  valid (n) : Regrading.Valid ⟨over₀ n, over₁ n, (V n).weight, (V n · |>.lo), (V n · |>.hi), part n, (W₀ n · |>.lo), (W₀ n · |>.hi), (W n · |>.lo), (W n · |>.hi)⟩

namespace CommonGrading
variable {V W₀ W : Stages c U I} (D : CommonGrading V W₀ W) {X : W₀.Family ι} {n : I}

variable (ι) in
@[reducible] def regrading (n : I) : Regrading (L.Sub ι) (W₀ n).J (W n).J (V n).J :=
  ⟨D.over₀ n, D.over₁ n, (V n).weight, (V n · |>.bot), (V n · |>.top), fun j => (D.part n j).pow ι, (W₀ n · |>.bot), (W₀ n · |>.top), (W n · |>.bot), (W n · |>.top)⟩

theorem valid_pow (n) : (D.regrading ι n).Valid := (D.valid n).map (F := pow ι) pow_inf

def gr (X : W₀.Family ι) : W.Family ι := fun n => (D.regrading ι n).gr fun j => X n j ⊓ (D.part n j).pow ι

theorem in_class (P : Class L) {j} (x : ∀ t, D.over₀ n t = D.over₁ n j → P (X n t) ∧ P (D.part n t)) (b : P (V n (D.over₁ n j)).lo) :
    P ((D.regrading ι n).sum (fun j => X n j ⊓ (D.part n j).pow ι) (D.over₁ n j)) := by
  refine P.sup (P.finsetSup fun t m => ?_) (P.pow b)
  have := x t (by simpa using m)
  exact P.inf this.1 (P.pow this.2)

theorem has_gr (h : W₀.Has X) : W.Has (D.gr X) :=
  W.has_induced (fun n j => D.in_class _ (fun t e => by rw [D.vars, ← e]; exact ⟨D.vars₀ n t ▸ (h.has n t).sh, (D.fin_part n t).sh⟩) (D.vars n j ▸ Piece.sh_lo _))
    fun n j => D.in_class _ (fun t _ => ⟨On.mono (h.on n t) D.sites₀, D.on_part n t⟩) (On.mono (V.on_lo ..) D.sites)

theorem fin₀ {j} {Y : L.Sub ι} (h : (W₀ n j).Fin Y) (x) : (V n (D.over₀ n j)).vars.Fin ((V n (D.over₀ n j)).probe x) Y := by
  obtain ⟨y, e⟩ := (D.probe_over_base n j).ge ⟨x, rfl⟩
  rw [← e, ← D.vars₀]; exact h.fin y

theorem fin₁ {j} {Y : L.Sub ι} (h : (W n j).Fin Y) (x) : (V n (D.over₁ n j)).vars.Fin ((V n (D.over₁ n j)).probe x) Y := by
  obtain ⟨y, e⟩ := (D.probe n j).ge ⟨x, rfl⟩
  rw [← e, ← D.vars]; exact h.fin y

theorem fin_gr (h : W₀.Fin X) : W.Fin (D.gr X) := by
  refine ⟨D.has_gr h.toHas, fun n j => (Piece.fin_induced _ fun x => ?_).fin⟩
  obtain ⟨y, e⟩ := (D.probe n j).le ⟨x, rfl⟩
  rw [← e, D.vars]
  exact D.in_class _ (fun t e => by rw [← e]; exact ⟨D.fin₀ (h.piece n t) y, (D.fin_part n t).fin y⟩) ((Piece.fin_lo _).fin y)

structure Spans (n : I) : Prop where
  sup (j) : D.part n j ⊔ (W₀ n j).lo = (W₀ n j).hi
  deg (j x) : let P := V n (D.over₀ n j); let d : L.Sub Unit → ℝ := P.vars.deg (P.probe x); d (W₀ n j).hi - d (W₀ n j).lo ≤ d (D.part n j) - d P.lo

variable {D}

theorem Spans.sup_pow (s : D.Spans n) (j) : (D.part n j).pow ι ⊔ (W₀ n j).bot = (W₀ n j).top := by rw [← pow_sup, s.sup]

theorem Spans.rk_gr (s : D.Spans n) (h : W₀.Has X) : (W n).rk (D.gr X n) = (W₀ n).rk (X n) := by
  simp only [Stage.rk, Stage.sum, D.weight, D.weight₀]
  refine ((D.valid_pow n).rk_gr (fun t => (D.valid_pow n).bot_le (h.has n t).bot_le) fun _ => inf_le_right).trans (Finset.sum_congr rfl fun t _ => ?_)
  exact congrArg _ ((D.valid_pow n).rk_inf_part (s.sup_pow t) (h.has n t).bot_le (h.has n t).le_top)

theorem Spans.ht_gr (s : D.Spans n) (h : W₀.Fin X) (x : U) (p₀ : (W₀ n).J → U) (p : (W n).J → U)
    (e₀ : ∀ j, (W₀ n j).probe (p₀ j) = (V n (D.over₀ n j)).probe x) (e : ∀ j, (W n j).probe (p j) = (V n (D.over₁ n j)).probe x) :
    (W n).sum (fun j => (W n j).ht (p j) (D.gr X n j) - ((W n j).form (p j) - (V n (D.over₁ n j)).form x) * (W n j).rk (D.gr X n j)) ≤
      (W₀ n).sum fun j => (W₀ n j).ht (p₀ j) (X n j) - ((W₀ n j).form (p₀ j) - (V n (D.over₀ n j)).form x) * (W₀ n j).rk (X n j) := by
  have v := D.valid_pow (ι := ι) n
  have := v.le_gr (P := fun m Y => (V n m).vars.Fin ((V n m).probe x) Y) (d := fun m Y => (V n m).vars.deg ((V n m).probe x) Y - (V n m).form x * rk Y)
    (fun t => v.bot_le (h.has n t).bot_le) (fun _ => inf_le_right)
    (fun m A B a b => ⟨Class.sup _ a b, Class.inf _ a b, by have := Vars.deg_super a b; dsimp only; linear_combination this + (V n m).form x * rk_sup_add_inf A B⟩)
    (V n).nonneg (fun m => (Piece.fin_bot _).fin x) (fun t => Class.inf _ (D.fin₀ (h.piece n t) x) (Class.pow _ ((D.fin_part n t).fin x)))
    (fun j => D.fin₁ (Piece.fin_bot _) x) fun j => D.fin₁ (Piece.fin_top _) x
  rw [← neg_le_neg_iff, ← Stage.sum_neg, ← Stage.sum_neg]
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) (this.trans (Finset.sum_le_sum fun j _ => ?_))
  · rw [D.weight₀]; refine mul_le_mul_of_nonneg_left ?_ ((V n).nonneg _)
    have a := Vars.deg_super (D.fin₀ (h.piece n t) x) (Class.pow _ ((D.fin_part n t).fin x))
    have b := mul_le_mul_of_nonneg_left (s.deg t x) (Nat.cast_nonneg (Nat.card ι))
    have r := v.rk_inf_part (s.sup_pow t) (h.has n t).bot_le (h.has n t).le_top
    rw [show X n t ⊔ (D.part n t).pow ι = (W₀ n t).top by have := s.sup_pow (ι := ι) t; have := (h.has n t).bot_le; have := (h.has n t).le_top; order] at a
    rw [mul_sub, mul_sub, ← Compare.deg_pow (D.fin₀ (Piece.fin_hi _) x), ← Compare.deg_pow (D.fin₀ (Piece.fin_lo _) x),
      ← Compare.deg_pow ((D.fin_part n t).fin x), ← Compare.deg_pow ((Piece.fin_lo _).fin x)] at b
    simp only [Piece.ht, Piece.rk, e₀, D.vars₀, Piece.bot, Piece.top] at a r ⊢
    linear_combination a + b + (V n (D.over₀ n t)).form x * r
  · rw [D.weight]; refine mul_le_mul_of_nonneg_left ?_ ((V n).nonneg _)
    simp only [Piece.ht, Piece.rk, e, D.vars, gr]; linarith

variable (D) {k : Type} [Field k] [Module k L.M] [Scalars k L] {𝒰 : Ultrafilter I} {K₀ K : Lin} [Ranked K₀] [Module k K₀.M] [Linear k K₀] [Ranked K] [Module k K.M]
  [Linear k K] (Λ₀ : W₀.Limit 𝒰 k K₀) (Λ : W.Limit 𝒰 k K)

def IsGr (gr : Spec K₀ K) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : W₀.Family ι⦄ ⦃Y⦄, Λ₀.To X Y → Λ.To (D.gr X) (gr Y)

theorem exists_gr (s : ∀ᶠ n in 𝒰, D.Spans n) : ∃ gr : Spec K₀ K, gr.KeepsScalars k ∧ D.IsGr Λ₀ Λ gr := by
  refine Λ₀.exists_spec Λ (fun X => D.gr X) D.has_gr (fun {ι κ _ _ X Y} f _ _ l n j => ?_) fun h t => t.congr' (s.mono fun n s => (s.rk_gr h).symm)
  have sup {A B : L.Sub ι} {A' B' : L.Sub κ} (a : A ≤ A'.scalarComap f) (b : B ≤ B'.scalarComap f) : A ⊔ B ≤ (A' ⊔ B').scalarComap f := by
    rw [← scalarMap_le_iff_le_scalarComap] at *; rw [scalarMap_sup]; exact sup_le_sup a b
  have inf {A : L.Sub ι} {A' : L.Sub κ} {Q} (a : A ≤ A'.scalarComap f) : A ⊓ pow ι Q ≤ (A' ⊓ pow κ Q).scalarComap f := by
    rw [scalarComap_inf]; exact inf_le_inf a (pow_le_scalarComap f Q)
  refine sup (inf (sup (Finset.sup_le fun t m => ?_) (pow_le_scalarComap f _))) (pow_le_scalarComap f _)
  exact scalarMap_le_iff_le_scalarComap.1 (Finset.le_sup_of_le m (scalarMap_le_iff_le_scalarComap.2 (inf (l n t))))

end CommonGrading
end GaussianFoundations.Points.Construction.Flat.Stages
