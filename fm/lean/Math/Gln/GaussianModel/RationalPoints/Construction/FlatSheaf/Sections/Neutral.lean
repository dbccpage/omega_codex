import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.NeutralLimit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ExceptionalDegree
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ExactWidth
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Ranks

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Function
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} (ι : Type) [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] {a A : ℝ}

namespace Spot
variable {σ : Spot c U} (m : σ.P.Moderate) (e : σ.w = σ.width a) (θ : ShiftEquivariantMap U c.spectrum.N) (s : Finset ℕ)
include e

theorem Ψ_exact (X : L.Sub ι) : σ.Ψ s a X = σ.induce s (σ.sec X) := by
  rw [Ψ, van_eq_top e, inf_eq_left.2 fun _ _ => mem_pow.2 fun _ => mem_top]

include m

theorem fin_exact : (σ.piece N θ s).Fin (σ.Ψ s a (σ.P.top : L.Sub ι)) := by
  rw [Ψ_exact ι e, induce, ← pow_Φ_hi, ← pow_Φ_lo]
  exact (σ.piece N θ s).fin_induced fun p => by rw [testMap_eq_update]; exact (σ.subquotient_sections_bot_top ι _ _ m).right

theorem ht_exact_le (p : U × N) : let u := update (σ.P.probe p.1) σ.F (p.2 - θ p.1)
    2 * σ.F.width * (σ.piece N θ s).ht p (σ.Ψ s a (σ.P.top : L.Sub ι)) ≤ σ.centredSectionsH1 ι p.1 (p.2 - θ p.1) 0 + 2 * σ.F.width *
      (σ.vars.h0 u (σ.Φ s (σ.P.top : L.Sub ι)) (σ.Φ s σ.P.top ⊔ σ.sec σ.P.top) (-σ.P.form p.1) +
        σ.vars.h1 u (σ.sec σ.P.bot ⊓ σ.Φ s (σ.P.bot : L.Sub ι)) (σ.sec σ.P.bot) (-σ.P.form p.1)) := by
  intro u
  rw [centredSectionsH1, zero_sub, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos two_pos σ.F.width_pos).le
  have q := σ.subquotient_sections_bot_top ι p.1 (p.2 - θ p.1) m
  have r : σ.vars.IsFiniteDegreeSubquotient u (σ.Φ s (σ.P.bot : L.Sub ι)) (σ.Φ s σ.P.top) := subquotient_values (fun _ => σ.has_bot) (fun _ => σ.has_top) (fun _ => σ.P.isSubbundlePair_bot_top ι p.1) _
  simp only [Ψ_exact ι e, induce, Piece.ht, Piece.rk, testMap_eq_update, Form.comap_apply, ShiftEquivariantMap.fst_apply,
    show ((σ.piece N θ s).bot : L.Sub ι) = σ.Φ s σ.P.bot from pow_Φ_lo, u] at r ⊢
  generalize σ.Φ s (σ.P.bot : L.Sub ι) = B, σ.Φ s (σ.P.top : L.Sub ι) = T, σ.sec (σ.P.bot : L.Sub ι) = X, σ.sec (σ.P.top : L.Sub ι) = Y,
    update (σ.P.probe p.1) σ.F (p.2 - θ p.1) = v, σ.P.form p.1 = f at q r ⊢
  let d (X : L.Sub ι) := σ.vars.deg v X - f * rk X
  have super {X Y : L.Sub ι} (x : σ.vars.Fin v X) (y : σ.vars.Fin v Y) : d X + d Y ≤ d (X ⊔ Y) + d (X ⊓ Y) := by
    linear_combination Vars.deg_super x y + f * rk_sup_add_inf X Y
  have low {X E Y : L.Sub ι} (q : σ.vars.IsFiniteDegreeSubquotient v X Y) (e : σ.vars.Fin v E) (l : X ≤ E) (l' : E ≤ Y) : d E - d Y ≤ σ.vars.h1 v X Y (-f) := by
    linarith [Vars.le_h0 q e l l' (-f), Vars.h0_sub_h1 (x := v) q.left.1 q.right.1 (-f)]
  have k := Class.inf _ q.right r.left
  have t := Class.sup _ r.right q.right
  have b := Class.inf _ q.left r.left
  have h₁ := super r.right (Class.sup _ q.right r.left)
  have h₂ := super q.left k
  rw [sup_comm Y, ← sup_assoc, sup_eq_left.2 r.le, sup_comm B, ← inf_sup_assoc_of_le _ r.le, inf_comm T] at h₁
  rw [← inf_assoc, inf_eq_left.2 q.le] at h₂
  linarith [super q.right r.left, low q (Class.sup _ q.left k) le_sup_left (sup_le q.le inf_le_left), low ⟨b, q.left, inf_le_left, q.le.trans q.le_ambient_pow⟩ b le_rfl inf_le_left,
    Vars.le_h0 ⟨r.right, t, le_sup_left, sup_le r.le_ambient_pow q.le_ambient_pow⟩ t le_sup_left le_rfl (-f)]

end Spot

variable (k : Type) [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [FiniteDimensional ℝ U] {W : Stages c U I} {𝒰 : Ultrafilter I} {B : ℝ≥0∞}
include k

theorem Master.exists_neutral (M : Master W) (h : W.IsFlat 𝒰 B) (r : W.Rounds 𝒰 M.round) {s : M.Part} (d : M.HasDegree s A) (pos : 0 < A) (l : 0 ≤ a)
    (free : ∀ i j, (M.spot i j).Free (s i j) a) : ∃ X : (M.stages N s).Family ι, (M.stages N s).Fin X ∧ (∀ᶠ i in M.ultra 𝒰, X i = M.Ψ s a W.top i) ∧
      ∀ p : U × N, ∀ ε > 0, ∀ᶠ i in M.ultra 𝒰, A * (M.stages N s i).ht p (X i) ≤ Nat.card ι * ‖p.2.1‖ ^ 2 + ε := by
  classical
  have fin {i j} (m : (W i.1 j).Moderate) (n : (M.spot i j).Narrows (s i j) ((M.spot i j).width a)) :
      ((M.change N s a).piece i j).Fin (M.exactΨ s a (W.top : W.Family ι) i j) := Spot.fin_exact ι N (σ := M.exactSpot s a i j) m n.exactWidth_eq ..
  let X (i j) : L.Sub ι := if (M.stages N s i j).Fin (M.Ψ s a (W.top : W.Family ι) i j) then M.Ψ s a W.top i j else (M.stages N s i j).bot
  have e : ∀ᶠ i in M.ultra 𝒰, X i = M.Ψ s a W.top i := M.eventually <| h.moderate.mono fun n mod => (d.eventually_narrows free n).mono fun m h =>
    h.mono fun γ h => funext fun j => ite_eq_left (M.iso_Ψ (N := N) (k := k) (s := s) (a := a) (W.fin_top (ι := ι)) (n, m, γ) j ▸
      have f := fin (i := (n, m, γ)) (mod j) (h j); ⟨(M.iso N k s a _ j).has f.1, fun p => ((M.iso N k s a _ j).fin_iff p f.1).2 (f.fin p)⟩)
  refine ⟨X, .of (fun i j => ?_) fun i j => ?_, e, fun p ε q => ?_⟩
  · unfold X; split_ifs with h; exacts [h, Piece.fin_bot _]
  · unfold X; split_ifs; exacts [(M.has_Ψ N s W.fin_top a).on i j, (M.stages N s).has_bot.on i j]
  refine e.mp (M.eventually ?_)
  filter_upwards [h.moderate, h.sections ι r l M.x p.1 p.2 (half_pos q)] with n mod ⟨_, f, _, sum, h⟩
  choose order h using h
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt (half_pos q) ((W n).sum fun _ => 2)
  filter_upwards [d.eventually_narrows free n, eventually_all.2 fun j => M.order.eventually_ge_atTop (order j)] with m narrow large
  have w := (M.F m).width_pos
  obtain ⟨γ₀⟩ := nonempty_of_neBot (M.𝒱 : Filter M.Γ)
  filter_upwards [narrow, eventually_all.2 fun j => M.thin.eventually (Spot.eventually_close ι (W n j, M.x, M.F m, M.pole m, (M.spot (n, m, γ₀) j).width a)
      p.1 (p.2 - (M.round n j).kappa M.x p.1) (-(W n j).form p.1) (A + 1) (δ := δ / (4 * (M.F m).width)) (by positivity)),
    eventually_all.2 fun j => (d.tendsto_degree n m j).eventually_le_const (lt_add_one A),
    eventually_all.2 fun j => (((d.tendsto_degree n m j).inv₀ pos.ne' |>.const_mul A).mul_const (f j + δ)).eventually_le_const (u := f j + 2 * δ)
      (by rw [mul_inv_cancel₀ pos.ne']; linarith)] with γ narrow close card near e
  refine le_trans (b := (W n).sum fun j => f j + 2 * δ) ?_ (by rw [Stage.sum_add, Stage.sum_mul_const]; linarith)
  rw [e, Stage.ht, Stage.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_left (near j) ((W n).nonneg j))
  have exact := (narrow j).exactWidth_eq
  obtain ⟨c₀, c₁⟩ := close j (M.exactSpot s a (n, m, γ) j) (by rw [Spot.key]; congr) rfl (mod j) _ (card j) ((narrow j).room.trans_eq exact.symm)
  have le := (Spot.ht_exact_le ι N (σ := M.exactSpot s a (n, m, γ) j) (mod j) exact ((M.round n j).kappaMap M.x) (s (n, m, γ) j) p).trans
    (add_le_add (h j _ rfl rfl (large j) exact).2 ((mul_le_mul_of_nonneg_left (add_le_add c₀ c₁) (by positivity)).trans_eq
      (show 2 * (M.F m).width * _ = δ by field_simp; ring)))
  have := (W n).nonneg j
  have := (M.good γ).pos
  grw [← le, ← M.iso_Ψ (N := N) (k := k) W.fin_top, (M.iso N k s a _ j).ht p (fin (i := (n, m, γ)) (mod j) (narrow j))]
  exact le_of_eq (by dsimp only; ring)

end GaussianFoundations.Points.Construction.Flat
