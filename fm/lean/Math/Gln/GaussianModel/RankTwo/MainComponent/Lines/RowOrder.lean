import Gln.GaussianModel.RankTwo.MainComponent.Lines.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Basic
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Multiplication
import Gln.GaussianModel.RankTwo.MainComponent.Local.HilbertFunction

noncomputable section
namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Finset Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N V : Fam K P I} {Y J : I → K.Mod Unit}
  {S : I → Set Site} {E : I → K.Sub Unit} {a b c k n ε τ Θ : ℝ}

variable (𝓢 𝒰 N Y) in
def RowLe (Θ c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.filter, ∃ r, 𝓢.grids.mean (C.rowLen (N.ker i) (Y i) Θ r) ≤ (c + ε) * 𝓢.w (N.familySample i).rank

theorem RowLe.raise [Rows 𝓢 𝒰] (h : 𝓢.RowLe 𝒰 N Y τ c) (r : 𝓢.Rect 𝒰 N.familySample a b) (y : 𝓢.Has 𝒰 N Y 0 k) (p : 0 ≤ k) (q : 0 ≤ τ) (l : τ ≤ Θ) :
    𝓢.RowLe 𝒰 N Y Θ (c + ∫ σ in τ..Θ, (σ + b - k)⁺) := fun ε e => by
  filter_upwards [h _ (half_pos e), Grids.rowLen_le_add (d := b - k) y.le l (fun σ s => add_sub_assoc σ b k ▸ Rows.rows r y p (q.trans s.1)) _ (half_pos e)]
    with i h u
  filter_upwards [h, u] with C ⟨r, h⟩ u
  exact ⟨r, by simp only [add_sub_assoc]; linarith [u r]⟩

theorem Order.rowLe (h : 𝓢.Order 𝒰 N Y b k τ) (q : 0 ≤ τ) (o : N.IsSupportedOn S) (y : ∀ i, Lies (S i) (Y i)) (v : V.IsSupportedOn Sᶜ) (e : 𝓢.Spans 𝒰 V Sᶜ E n)
    (r : 𝓢.Rect 𝒰 (N * V).familySample a b) (j : 𝓢.Has 𝒰 (N * V) J 0 k) : 𝓢.RowLe 𝒰 (N * V) ((Y ⊓ fun i => lat (E i)) ⊔ J) τ (∫ σ in 0..τ, (σ + b - k)⁺) :=
  h V S E n a J o y v e r j q

theorem order_zero : 𝓢.Order 𝒰 N Y b k 0 := fun V S E n a J _ _ _ _ r j _ ε e => .of_forall fun i => (𝓢.grids.long 1).mono fun C l => by
  obtain ⟨x, -⟩ : (univ : Finset C.ρ).Nonempty := nonempty_iff_ne_empty.2 fun h => by norm_num [h] at l
  use x; unfold Grid.rowLen Grid.len
  simpa [len_of_le ((sup_le (inf_le_right.trans (lat_le_ball _)) ((j.le i).trans (lat_le_ball _))).trans C.ball_le_van)] using (mul_pos e (r.rank_pos i)).le

theorem Rect.mul_lenShare_le (h : 𝓢.Rect 𝒰 N.familySample a b) (l : Y ≤ N.lat) (p : 0 ≤ k) (q : 0 ≤ Θ) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.filter, ∀ r, Θ * 𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) (Y i) ≤
      (𝓢.grids.mean fun ω => C.len (Y i) (twist k (N.lat i) ⊔ C.van (N.ker i) ω {r} univ Θ)) + (4 * k * (b + 1 + k) + ε) * 𝓢.w (N.familySample i).rank := by
  filter_upwards [h.sees] with i s
  obtain ⟨g, x, z : (N.familySample i).kernel = fun z => perm g (N.ker i z)⟩ := Samp.exists_perm (N.source i) (N.kernel i)
  replace x : lat (N.familySample i).source = move g (N.lat i) := (congrArg lat x).trans (move_lat ..).symm
  filter_upwards [s k p Θ q _ (mul_pos e (h.rank_pos i)) _ (x ▸ (move g).mono (l i)), 𝓢.grids.len_move g (N.ker i) (Y i) (twist k (N.lat i)), 𝓢.gauss.law]
    with C s m law r
  have w : Y i ≲ N.lat i := by within [l i]
  have d := bdd_len (Y i) (vanish (N.lat i) (N.ker i) fun _ => k)
  have d' := (WithinEach.of_ball (Z := fun ω => twist k (N.lat i) ⊔ C.van (N.ker i) ω {r} univ Θ) (fun _ => (l i).trans (lat_le_ball _))
    fun _ => C.ball_le_van.trans le_sup_right).bdd
  specialize s r
  simp only [x, z, Grid.len, ← move_twist, m, ← move_sub, ← Hom.map_sup, len_move] at s
  have d' := ((Bdd.const (C.γ.ε / C.μ)).mul d').sub ((Bdd.const Θ).mul (d.comp (𝓢.gauss.pt C · r)))
  have := (abs_le.1 ((𝓢.grids.mean.abs_le d').trans s)).1
  rw [Weight.map_sub, Weight.const_mul _ _ Θ, law r _ d] at this
  rw [← Fam.lenShare_ker w]; unfold Weight.lenShare Grid.len; linarith

theorem Order.gaussShare_le (h : 𝓢.Order 𝒰 N Y b k Θ) (r : 𝓢.Rect 𝒰 N.familySample a b) (l : Y ≤ N.lat) (p : 0 ≤ k) (q : k ≤ Θ) :
    Θ * 𝓢.gaussShare 𝒰 N Y k ≤ b ^ 2 / 2 + 4 * k * (b + 1 + k) + 3 := by
  have one : N * .constantFactorSystem P ⊤ = N := by rw [← Fam.times_eq_mul]; simp [Fam.times]
  have h := h.rowLe (S := ⊤) (V := .constantFactorSystem P ⊤) (E := fun _ => ⊤) (n := 1) (p.trans q) ⟨fun _ => on_univ _, fun _ _ => on_univ _⟩ (fun _ => lies_univ _)
    (Fam.on_constantFactorSystem fun _ => Class.top _) ⟨le_rfl, fun _ => Class.top _, by simp, by simp [mean_rank_spectator]⟩ (one.symm ▸ r)
    (has_twist_lat p (fun _ => p) le_rfl)
  rw [one, inf_of_le_left (a := Y) fun i => (l i).trans (lat_mono le_top)] at h
  have int : ∫ σ in 0..Θ, (σ + b - k)⁺ ≤ (Θ + b - k) ^ 2 / 2 := by
    have i (s t) := (monotone_line (b - k)).intervalIntegrable (μ := MeasureTheory.volume) (a := s) (b := t)
    simp only [add_sub_assoc]
    obtain c | c := le_total k b
    · rw [integral_line (p.trans q) (by linarith)]; linarith [sq_nonneg (0 + (b - k))]
    rw [← intervalIntegral.integral_add_adjacent_intervals (i _ (k - b)) (i ..), integral_line (β := Θ) (by linarith [r.snd_nonneg]) (by simp)]
    simpa using (integral_slice (monotone_line (b - k)) (sub_nonneg.2 c)).2
  refine le_of_tendsto ((r.tendsto_gaussShare l k).const_mul Θ) ?_
  filter_upwards [h 1 one_pos, r.plain.le_rowLen (sub_nonneg.2 q) 1 one_pos, r.mul_lenShare_le l p (p.trans q) one_pos] with i h u s
  obtain ⟨C, ⟨x, h⟩, u, s⟩ := (h.and (u.and s)).exists
  have : C.rowLen (N.ker i) (Y i ⊔ twist k (N.lat i)) Θ x = fun ω =>
      C.len (Y i) (twist k (N.lat i) ⊔ C.van (N.ker i) ω {x} univ Θ) + C.rowLen (N.ker i) (N.lat i) (Θ - k) x ω := by
    ext ω; unfold Grid.rowLen Grid.len
    have := N.lat_le_ball i; have := l i
    rw [len_sup_eq _ _ _ (C.within_van (by within)), ← len_twist k (N.lat i) _ (C.within_van (by within)), C.twist_van, add_sub_cancel, mul_add]
  rw [Pi.sup_apply, this, Weight.map_add] at h
  rw [mul_div_assoc', div_le_iff₀ (r.rank_pos i)]
  linarith [u x, s x, mul_le_mul_of_nonneg_right int (r.rank_pos i).le]

end RankTwoForms.Component.Surface
