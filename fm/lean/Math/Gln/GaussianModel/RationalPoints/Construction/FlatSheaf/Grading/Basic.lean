import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic
import Gln.GaussianModel.RationalPoints.Scalars.Matrix

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub Filter Topology Finset
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ M U : Type} [Finite ι] [Finite κ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K'] {W : FlatSheaf k U K} {x : U} {A A' : K.Sub ι}

namespace Grading
variable (G : W.Grading) (l : ℕ)

theorem pow_le : (G.step l).pow ι ≤ (G.step (l + 1)).pow ι := fun _ m => mem_pow.2 fun i => G.mono l.le_succ (mem_pow.1 m i)
@[simp] theorem step_le : G.step l ≤ G.step (l + 1) := G.mono l.le_succ
theorem le_piece (A : K.Sub ι) : (G.step l).pow ι ≤ G.piece l A := le_sup_right
theorem piece_le (A : K.Sub ι) : G.piece l A ≤ (G.step (l + 1)).pow ι := sup_le inf_le_right (G.pow_le l)
theorem piece_eq_self (h : (G.step l).pow ι ≤ A) (h' : A ≤ (G.step (l + 1)).pow ι) : G.piece l A = A := by simp [piece, h, h']
@[simp] theorem piece_piece : G.piece l (G.piece l A) = G.piece l A := G.piece_eq_self l (G.le_piece ..) (G.piece_le ..)
@[simp] theorem piece_bot : G.piece l ⊥ = (G.step l).pow ι := by simp [piece]
@[simp] theorem piece_top : G.piece l ⊤ = (G.step (l + 1)).pow ι := by simp [piece, G.pow_le]
@[gcongr] theorem piece_mono (h : A ≤ A') : G.piece l A ≤ G.piece l A' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem neutral_pow : W.Neutral x ((G.step l).pow ι) := Class.pow _ (G.neutral l x)
theorem fin_pow : W.Fin x ((G.step l).pow ι) := (G.neutral_pow l).1
theorem fin_piece (h : W.Fin x A) : W.Fin x (G.piece l A) := Class.sup _ (Class.inf _ h (G.fin_pow _)) (G.fin_pow _)
theorem isBundleQuotientAlong_piece (h : W.IsBundleQuotientAlong x A' A) : W.IsBundleQuotientAlong x (G.piece l A') (G.piece l A) := ⟨G.fin_piece l h.1, G.fin_piece l h.2, G.piece_mono l h.3⟩
@[simp] theorem pow_zero : (G.step 0).pow ι = ⊥ := by ext; simp [G.zero, funext_iff]
@[simp] theorem pow_last : (G.step G.n).pow ι = ⊤ := by ext; simp [G.last]

theorem piece_le_scalarComap {f : Matrix κ ι k} {B} (h : A ≤ scalarComap f B) : G.piece l A ≤ (G.piece l B).scalarComap f :=
  sup_le ((inf_le_inf h (pow_le_scalarComap f _)).trans ((scalarComap_inf ..).ge.trans (scalarComap_mono f le_sup_left)))
    ((pow_le_scalarComap f _).trans (scalarComap_mono f le_sup_right))

theorem excess_piece_step : exc (G.piece l A) ((G.step l).pow ι) = rk (A ⊓ (G.step (l + 1)).pow ι) - rk (A ⊓ (G.step l).pow ι) := by
  have := rk_sup_add_inf (A ⊓ (G.step (l + 1)).pow ι) ((G.step l).pow ι)
  rw [inf_assoc, inf_of_le_right (G.pow_le (ι := ι) l)] at this
  rw [excess_of_ge₂ (G.le_piece ..), piece]; linarith

theorem excess_const_bot (A : K.Sub ι) : G.exc (fun _ => A) (fun _ => ⊥) = rk A := by
  simp only [Grading.exc, piece_bot, excess_piece_step]
  rw [sum_range_sub fun l => rk (A ⊓ (G.step l).pow ι)]; simp [rk_bot]

theorem ht_piece_le (h : W.Fin x A) : W.ht x (G.piece l A) ≤ W.ht x (A ⊓ (G.step (l + 1)).pow ι) - W.ht x (A ⊓ (G.step l).pow ι) := by
  have := W.ht_sup_add_inf (Class.inf _ h (G.fin_pow (l + 1))) (G.fin_pow l)
  rw [inf_assoc, inf_of_le_right (G.pow_le (ι := ι) l), W.ht_of_neutral (G.neutral_pow l)] at this
  rw [piece]; linarith

theorem ht_const_le (h : W.Fin x A) : G.ht x (fun _ => A) ≤ W.ht x A :=
  (sum_le_sum fun l _ => G.ht_piece_le l h).trans (by rw [sum_range_sub fun l => W.ht x (A ⊓ (G.step l).pow ι)]; simp)

theorem h0_sub_h1 {X Y : ℕ → K.Sub ι} (h : ∀ l, W.IsBundleQuotientAlong x (X l) (Y l)) (t : ℝ) :
    G.h0 x X Y t - G.h1 x X Y t = G.ht x X - G.ht x Y + t * G.exc Y X := by
  simp only [Grading.h0, Grading.h1, Grading.ht, Grading.exc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by rw [W.h0_sub_h1 (G.isBundleQuotientAlong_piece l (h l)), excess_of_ge₂ (G.piece_mono l (h l).3)]

open Classical in
def splice (B : M → Set ℕ) (X Y : M → ℕ → K.Sub ι) (m : M) (l : ℕ) : K.Sub ι := if l ∈ B m then X m l else Y m l

variable {G : M → W.Grading} {𝒱 : Ultrafilter M} {X Y : M → ℕ → K.Sub ι}

theorem best_of_neutral (h : ∀ m l, W.Neutral x (X m l)) : Best G 𝒱 x X := by
  have n (m l) : W.Neutral x ((G m).piece l (X m l)) := Class.sup _ (Class.inf _ (h m l) (neutral_pow ..)) (neutral_pow ..)
  refine ⟨fun m l => (h m l).1, fun ε p => ⟨0, .of_forall fun m => ?_⟩⟩
  rw [Grading.h0, Grading.h1, sum_eq_zero, sum_eq_zero, add_zero]
  · exact p.le
  · exact fun l _ => W.h1_of_nonneg (isBundleQuotientAlong_piece _ l (W.isBundleQuotientAlong_bot (h m l).1)) (n m l) le_rfl
  · exact fun l _ => W.h0_of_nonpos (isBundleQuotientAlong_piece _ l (W.isBundleQuotientAlong_top (h m l).1)) (n m l) (by simp)

theorem best_bot : Best G 𝒱 x fun _ _ => (⊥ : K.Sub ι) := best_of_neutral fun _ _ => Class.bot _
theorem best_top : Best G 𝒱 x fun _ _ => (⊤ : K.Sub ι) := best_of_neutral fun _ _ => Class.top _

theorem Best.splice (h : Best G 𝒱 x X) (h' : Best G 𝒱 x Y) (B) : Best G 𝒱 x (splice B X Y) := by
  refine ⟨fun m l => by unfold Grading.splice; split; exacts [h.1 m l, h'.1 m l], fun ε p => ?_⟩
  obtain ⟨s, a⟩ := h.2 _ (half_pos p)
  obtain ⟨t, b⟩ := h'.2 _ (half_pos p)
  refine ⟨max s t, (a.and b).mono fun m k => le_trans ?_ ((add_le_add k.1 k.2).trans (add_halves ε).le)⟩
  simp only [Grading.h0, Grading.h1, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  have u {A : K.Sub ι} (f : W.Fin x A) := (G m).isBundleQuotientAlong_piece l (W.isBundleQuotientAlong_top f)
  have d {A : K.Sub ι} (f : W.Fin x A) := (G m).isBundleQuotientAlong_piece l (W.isBundleQuotientAlong_bot f)
  unfold Grading.splice; split
  · exact le_add_of_le_of_nonneg (add_le_add (W.h0_mono (u (h.1 m l)) (by simp)) (W.h1_anti (d (h.1 m l)) (by simp)))
      (add_nonneg (W.h0_nonneg (u (h'.1 m l)) _) (W.h1_nonneg (d (h'.1 m l)) _))
  · exact le_add_of_nonneg_of_le (add_nonneg (W.h0_nonneg (u (h.1 m l)) _) (W.h1_nonneg (d (h.1 m l)) _))
      (add_le_add (W.h0_mono (u (h'.1 m l)) (by simp)) (W.h1_anti (d (h'.1 m l)) (by simp)))

end Grading

namespace Graded
open Grading
variable {G : M → W.Grading} {𝒱 : Ultrafilter M} {W' : FlatSheaf k U K'} (g : Graded G 𝒱 W') {X Y : M → ℕ → K.Sub ι} {B C : M → Set ℕ}

theorem lim_le (h : ∀ᶠ m in 𝒱, ∀ l < (G m).n, (G m).piece l (X m l) ≤ (G m).piece l (Y m l)) : g.lim X ≤ g.lim Y :=
  excess_eq_zero₂.1 <| tendsto_nhds_unique (g.tendsto_excess₂ X Y) <| tendsto_const_nhds.congr' <|
    h.mono fun _ h => (sum_eq_zero fun l n => excess_eq_zero₂.2 (h l (mem_range.1 n))).symm

theorem lim_mono (h : X ≤ Y) : g.lim X ≤ g.lim Y := g.lim_le (.of_forall fun m l _ => piece_mono _ l (h m l))

theorem lim_congr (h : ∀ m l, (G m).piece l (X m l) = (G m).piece l (Y m l)) : g.lim X = g.lim Y :=
  (g.lim_le (.of_forall fun m l _ => (h m l).le)).antisymm (g.lim_le (.of_forall fun m l _ => (h m l).ge))

@[simp] theorem lim_piece : g.lim (fun m l => (G m).piece l (X m l)) = g.lim X := g.lim_congr (by simp)
@[simp] theorem lim_bot : g.lim (fun _ _ => (⊥ : K.Sub ι)) = ⊥ := by simpa using g.lim_scalarMap (0 : Matrix ι ι k) ⊥
@[simp] theorem lim_top : g.lim (fun _ _ => (⊤ : K.Sub ι)) = ⊤ := by simpa using g.lim_scalarComap (0 : Matrix ι ι k) ⊥

theorem tendsto_rk (X : M → ℕ → K.Sub ι) : Tendsto (fun m => (G m).exc (X m) fun _ => ⊥) 𝒱 (𝓝 (rk (g.lim X))) := by
  simpa using g.tendsto_excess₂ X fun _ _ => ⊥

theorem lim_sup (X Y : M → ℕ → K.Sub ι) : g.lim (fun m l => (G m).piece l (X m l) ⊔ (G m).piece l (Y m l)) = g.lim X ⊔ g.lim Y := by
  set T := fun m l => (G m).piece l (X m l) ⊔ (G m).piece l (Y m l)
  have a : g.lim X ≤ g.lim T := g.lim_piece.ge.trans (g.lim_mono fun _ _ => le_sup_left)
  have b : g.lim Y ≤ g.lim T := g.lim_piece.ge.trans (g.lim_mono fun _ _ => le_sup_right)
  have e := tendsto_nhds_unique (g.tendsto_excess₂ X Y) <| (g.tendsto_excess₂ T Y).congr fun m => sum_congr rfl fun l _ => by
    rw [piece_eq_self _ _ (le_sup_of_le_left (le_piece ..)) (sup_le (piece_le ..) (piece_le ..))]; simp [exc, T]
  rw [excess_of_ge₂ b, exc] at e
  exact (eq_of_le_of_rk_le (sup_le a b) (by linarith)).symm

theorem fin_lim (a : Best G 𝒱 x X) : W'.Fin x (g.lim X) := by
  obtain ⟨t, h⟩ := a.2 1 one_pos
  refine (g.ht_le (C := t * rk (g.lim X) + 2) a.1 ?_).1
  filter_upwards [h, ((g.tendsto_rk X).const_mul t).eventually_le_const (lt_add_one _)] with m h r
  have u : 0 ≤ (G m).h0 x (X m) (fun _ => ⊤) (-t) := sum_nonneg fun l _ => W.h0_nonneg (isBundleQuotientAlong_piece _ l (W.isBundleQuotientAlong_top (a.1 m l))) _
  have d : 0 ≤ (G m).h0 x (fun _ => ⊥) (X m) t := sum_nonneg fun l _ => W.h0_nonneg (isBundleQuotientAlong_piece _ l (W.isBundleQuotientAlong_bot (a.1 m l))) _
  have z : (G m).ht x (fun _ => (⊥ : K.Sub ι)) = 0 := sum_eq_zero fun l _ => by simpa using W.ht_of_neutral (neutral_pow ..)
  linarith [(G m).h0_sub_h1 (fun l => W.isBundleQuotientAlong_bot (a.1 m l)) t]

theorem tendsto_h1 (a : Best G 𝒱 x X) (b : Best G 𝒱 x Y) (l : X ≤ Y) (t : ℝ) :
    Tendsto (fun m => (G m).h1 x (X m) (Y m) t) 𝒱 (𝓝 (W'.h1 x (g.lim X) (g.lim Y) t)) := by
  convert (g.tendsto_h0 a b l t).sub (((g.tendsto_ht a).sub (g.tendsto_ht b)).add ((g.tendsto_excess₂ Y X).const_mul t)) using 2 with m
  · linarith [(G m).h0_sub_h1 (fun n => ⟨a.1 m n, b.1 m n, l m n⟩) t]
  · rw [excess_of_ge₂ (g.lim_mono l)]; linarith [W'.h0_sub_h1 ⟨g.fin_lim a, g.fin_lim b, g.lim_mono l⟩ t]

def gr : Spec K K' where
  toFun A := g.lim fun _ _ => A
  map_top := g.lim_top
  map_bot := g.lim_bot
  le_comap {_ _ _ _ f _ _} h := by
    rw [← scalarComap_toK (k := k)] at h ⊢
    exact g.lim_piece.ge.trans ((g.lim_mono fun m l => piece_le_scalarComap _ l h).trans (g.lim_scalarComap ..).le)
  rk_eq A := tendsto_nhds_unique (g.tendsto_rk _) (by simp [excess_const_bot])

theorem gr_apply (A : K.Sub ι) : g.gr A = g.lim fun _ _ => A := rfl

instance : g.gr.KeepsScalars k := ⟨fun h => g.lim_piece.ge.trans ((g.lim_mono fun _ l => piece_le_scalarComap _ l h).trans (g.lim_scalarComap ..).le)⟩

theorem fin_gr (h : W.Fin x A) : W'.Fin x (g.gr A) := (g.ht_le (fun _ _ => h) (.of_forall fun _ => ht_const_le _ h)).1
theorem ht_gr_le (h : W.Fin x A) : W'.ht x (g.gr A) ≤ W.ht x A := (g.ht_le (fun _ _ => h) (.of_forall fun _ => ht_const_le _ h)).2

theorem neutral_gr (h : W.Neutral x A) : W'.Neutral x (g.gr A) :=
  W'.neutral_iff_le.2 ⟨g.fin_gr h.1, (g.ht_gr_le h.1).trans (W.ht_of_neutral h).le⟩

theorem neutral_lim (h : ∀ m l, W.Neutral x (X m l)) : W'.Neutral x (g.lim X) :=
  W'.neutral_iff_le.2 <| g.ht_le (fun m l => (h m l).1) <| .of_forall fun m => (sum_eq_zero fun l _ =>
    W.ht_of_neutral (Class.sup _ (Class.inf _ (h m l) (neutral_pow ..)) (neutral_pow ..))).le

def event (B : M → Set ℕ) : K'.Sub Unit := g.lim (splice B (fun _ _ => ⊤) fun _ _ => ⊥)

theorem neutral_event (B) : W'.Neutral x (g.event B) := g.neutral_lim fun m l => by unfold splice; split <;> simp

open Classical in
theorem tendsto_rk_splice (B : M → Set ℕ) (X : M → ℕ → K.Sub ι) : Tendsto (fun m => ∑ l ∈ range (G m).n with l ∈ B m,
    (rk ((G m).piece l (X m l)) - Nat.card ι * rk ((G m).step l))) 𝒱 (𝓝 (rk (g.lim (splice B X fun _ _ => ⊥)))) :=
  (g.tendsto_rk _).congr fun m => by
    rw [sum_filter]; refine sum_congr rfl fun l _ => ?_
    by_cases h : l ∈ B m <;> simp [splice, h, excess_of_ge₂ (le_piece (G m) l (X m l))]

open Classical in
theorem tendsto_rk_event (B : M → Set ℕ) :
    Tendsto (fun m => ∑ l ∈ range (G m).n with l ∈ B m, (rk ((G m).step (l + 1)) - rk ((G m).step l))) 𝒱 (𝓝 (rk (g.event B))) := by
  simpa [event] using g.tendsto_rk_splice (ι := Unit) B fun _ _ => ⊤

theorem pow_event (B) : (g.event B).pow ι = g.lim (splice B (fun _ _ => ⊤) fun _ _ => ⊥) := by
  refine (eq_of_le_of_rk_le (fun y h => Lin.Sub.mem_pow.2 fun i => ?_) ?_).symm
  · have : g.lim (splice B (fun _ _ => ⊤) fun _ _ => ⊥) ≤ (g.event B).scalarComap ((Mat.pull fun _ => i).toK k) := by
      rw [event, ← g.lim_scalarComap]
      exact g.lim_piece.ge.trans (g.lim_mono fun m l => piece_le_scalarComap _ l (by by_cases h : l ∈ B m <;> simp [splice, h]))
    simpa using this h
  · rw [rk_pow]
    refine (tendsto_nhds_unique ((g.tendsto_rk_event B).const_mul _) ((g.tendsto_rk_splice B _).congr fun m => ?_)).le
    rw [mul_sum]; exact sum_congr rfl (by simp [mul_sub])

theorem lim_inf_event (X : M → ℕ → K.Sub ι) (B) : g.lim X ⊓ (g.event B).pow ι = g.lim (splice B X fun _ _ => ⊥) := by
  rw [pow_event, ← g.lim_inf]
  exact g.lim_congr fun m l => by by_cases h : l ∈ B m <;> simp [splice, h, le_piece, piece_le, piece_eq_self _ _ le_rfl (pow_le ..)]

theorem lim_sup_event (X : M → ℕ → K.Sub ι) (B) : g.lim X ⊔ (g.event B).pow ι = g.lim (splice B (fun _ _ => ⊤) X) := by
  rw [pow_event, ← g.lim_sup]
  exact g.lim_congr fun m l => by by_cases h : l ∈ B m <;> simp [splice, h, le_piece, piece_le, piece_eq_self _ _ (pow_le ..) le_rfl]

theorem event_inter (B C : M → Set ℕ) : g.event (fun m => B m ∩ C m) = g.event B ⊓ g.event C := by
  rw [event, event, event, ← g.lim_inf, ← g.lim_piece]; congr 1; funext m l
  by_cases b : l ∈ B m <;> by_cases c : l ∈ C m <;> simp [splice, b, c, pow_le]

theorem event_union (B C : M → Set ℕ) : g.event (fun m => B m ∪ C m) = g.event B ⊔ g.event C := by
  rw [event, event, event, ← g.lim_sup, ← g.lim_piece]; congr 1; funext m l
  by_cases b : l ∈ B m <;> by_cases c : l ∈ C m <;> simp [splice, b, c, pow_le]

@[simp] theorem event_empty : g.event (fun _ => ∅) = ⊥ := (g.lim_congr (by simp [splice])).trans g.lim_bot
@[simp] theorem event_univ : g.event (fun _ => .univ) = ⊤ := (g.lim_congr (by simp [splice])).trans g.lim_top

theorem event_mono (h : ∀ᶠ m in 𝒱, B m ⊆ C m) : g.event B ≤ g.event C :=
  g.lim_le <| h.mono fun m h l _ => piece_mono _ l <| by by_cases b : l ∈ B m; exacts [by simp [splice, h b], by simp [splice, b]]

theorem isCompl_event (B : M → Set ℕ) : IsCompl (g.event B) (g.event fun m => (B m)ᶜ) :=
  .of_eq (by simp [← event_inter]) (by simp [← event_union])

theorem lim_split (X : M → ℕ → K.Sub ι) (B : M → Set ℕ) : g.lim X ⊓ (g.event B).pow ι ⊔ g.lim X ⊓ (g.event fun m => (B m)ᶜ).pow ι = g.lim X := by
  rw [lim_inf_event, lim_inf_event, ← g.lim_sup]
  exact g.lim_congr fun m l => by by_cases h : l ∈ B m <;> simp [splice, h, le_piece]

end Graded
end GaussianFoundations.Points.Construction.FlatSheaf
