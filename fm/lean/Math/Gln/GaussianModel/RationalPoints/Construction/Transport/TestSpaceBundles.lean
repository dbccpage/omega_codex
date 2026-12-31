import Gln.GaussianModel.RationalPoints.Construction.Transport.ReadingHeights
import Gln.GaussianModel.RationalPoints.Construction.Transport.RescalingLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset SlopeInstability Plane Topology Herm

theorem effective_of_norm_le {N : Herm (Fin 2)} {n : ℤ} (h : ∀ a b, 3 * ‖(N a b : ℂ)‖ ≤ n) : Effective (n • 1 + N) := by
  have re a b : 3 * |(N a b).re| ≤ n := by have := h a b; grw [← Complex.abs_re_le_norm, ← GaussianInt.intCast_re] at this; exact_mod_cast this
  have im : 3 * |(N 0 1).im| ≤ n := by have := h 0 1; grw [← Complex.abs_im_le_norm, ← GaussianInt.intCast_im] at this; exact_mod_cast this
  have sign (x : ℤ) : ∃ σ : ℤ, σ * σ = 1 ∧ |x| * σ = x := (abs_choice x).elim (fun e => ⟨1, rfl, by omega⟩) fun e => ⟨-1, rfl, by omega⟩
  obtain ⟨σ, s, u⟩ := sign (N 0 1).re
  obtain ⟨τ, t, v⟩ := sign (N 0 1).im
  have sq {x : ℤ} (l : 0 ≤ x) (a : Fin 2 → GaussianInt) : Effective (x • square a) := by lift x to ℕ using l; simpa using (Effective.square a).nsmul x
  have rest a : 0 ≤ n + (N a a).re - |(N 0 1).re| - |(N 0 1).im| := by linarith [re 0 1, re a a, neg_abs_le (N a a).re]
  have real a : (N a a).im = 0 := by have := congrArg Zsqrtd.im (N.star_eq a a); rw [Zsqrtd.im_star] at this; omega
  convert (((sq (rest 0) ![1, 0]).add (sq (rest 1) ![0, 1])).add (sq (abs_nonneg (N 0 1).re) ![1, ⟨σ, 0⟩])).add (sq (abs_nonneg (N 0 1).im) ![1, ⟨0, τ⟩]) using 1
  have := Zsqrtd.ext_iff.1 (N.star_eq 0 1)
  rw [Zsqrtd.re_star, Zsqrtd.im_star] at this
  generalize |(N 0 1).re| = x, |(N 0 1).im| = y at u v
  refine ext' fun a b => ?_
  fin_cases a <;> fin_cases b <;> ext <;> simp [s, t, u, v, real, ← this.1, ← this.2] <;> ring

variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {D s : ℝ}
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {N : ℕ → ℕ+} {ℓ r : ℕ} [NeZero ℓ] {Q Q₀ : Herm (Fin 2)} {ξ η : LineBundle (Torus k)}

def PackedEnsembleMember.outer {unit sites} (s : PackedEnsembleMember k e unit sites) : LineBundle (Torus k) := centringLineBundle k ((unit ^ 2 : ℝ) • s.centre.2).1

def Near (s : ℝ) (Q₀ Q : Herm (Fin 2)) (r : ℕ) (g : Forms e (Fin 2)) : Prop := ∀ a b, ‖2 * ((Q a b : ℂ) - Q₀ a b) - (mat .M g a b / s ^ 2 : ℝ)‖ ≤ r / 2

namespace Scene
variable (S : Scene k e D) (Λ : S.stages.Limit (hyperfilter ℕ) k K) {W : FlatSheaf k (Fin 2 → e.ideal) K} {A : ∀ n, Set (S.J n)} {E : K.Sub Unit}

abbrev outer : S.layout.Twists := fun n j => (S.seat n j.1).outer

variable (N ℓ ξ) in
def testSpace (i : Fin 2) : K.Sub (Mesh k ℓ) := ((S.limit Λ).exists_isGreatest_testSpaceLimit N ℓ i ξ S.outer S.sub (·.1)).choose

theorem isGreatest_testSpace (i) : IsGreatest {P | (S.limit Λ).IsTestSpaceLimit S.outer i N ξ P} (S.testSpace N ℓ ξ Λ i) := Exists.choose_spec _

instance (n j) : (S.layout.Subsheaves₂ n j).HasScalars k := ⟨fun a => ⟨Class.scalar _ a, Class.scalar _ a⟩⟩

theorem to_top {F : Type} [Finite F] : (S.limit Λ).To S.layout.top (⊤ : K.Sub F) :=
  ⟨fun n j => ⟨Class.pi _ fun p => ⟨((S.seat n j.1).fair p.2).on _, (((S.seat n j.1).fair p.2).fin _ 0).1⟩,
    fun _ m => Lin.Sub.mem_pi.2 fun p => (S.sub n j p.2).2 (Lin.Sub.mem_pi.1 m p), le_rfl⟩, Λ.to_top.of_eq fun _ _ => (PackedEnsembleMember.packed_step ..).symm⟩

variable {S Λ}

open Classical in
theorem event (h : Λ.To (fun n j => if j ∈ A n then (S.stages n j).hi else (S.stages n j).lo) E) : (S.limit Λ).Event A E where
  only {F _ X _} x := by
    refine ⟨fun n j => ?_, (x.2.inf h.pow).of_eq fun n j => ?_⟩ <;> simp only [Layout.only, packed] <;> split
    · exact x.1 n j
    · exact ⟨Class.pi _ fun _ => (S.sub ..).1, le_rfl, (x.1 n j).2.trans (x.1 n j).3⟩
    · exact inf_eq_left.2 (x.2.has.has n j).le_top
    · exact (inf_eq_right.2 (x.2.has.has n j).bot_le).trans (PackedEnsembleMember.packed_step ..).symm
  tendsto := h.tendsto_rk.congr fun n => Eq.trans (congrArg _ (funext fun j => by by_cases m : j ∈ A n <;> simp [Flat.Piece.rk, Flat.Piece.size, m]))
    ((S.sum_size n fun j => if j ∈ A n then 1 else 0).trans (sum_congr rfl fun j _ => by simp [Set.indicator_apply]))

theorem eventually_effective (scale : S.layout.Scale N s) (pos : 0 < r) : ∀ᶠ n in hyperfilter ℕ, ∀ j : S.J n, Near s Q₀ Q r ((S.seat n j.1).chern j.2) →
    ∃ C C', (S.outer n j).HasMatrix C ∧ (S.layout.fibres n j).twist.HasMatrix C' ∧ Effective ((N n : ℕ) ^ 2 • (Q + r • 1 - Q₀) + (C' - C) - 1) ∧
      Effective ((N n : ℕ) ^ 2 • (Q₀ - (Q - r • 1)) + (C - C') - 1) := by
  filter_upwards [scale.eq, S.layout.tendsto_unit.const_mul_atTop scale.pos (Ici_mem_atTop 20)] with n eq large j near
  obtain ⟨C, m, c⟩ := exists_matrix_centringLineBundle k ((S.unit n ^ 2 : ℝ) • (S.seat n j.1).centre.2).2
  obtain ⟨C', m', c'⟩ := exists_matrix_centringLineBundle k ((S.seat n j.1).setting.slope_mem j.2)
  have small a b : 3 * ‖(((N n : ℕ) ^ 2 • (Q - Q₀) + (C' - C)) a b : ℂ)‖ ≤ ((N n : ℕ) ^ 2 * r - 1 : ℤ) := by
    let g := mat .M ((S.seat n j.1).chern j.2) a b
    have sum : IntForm.matrix ((S.seat n j.1).setting.slope j.2) a b = N n ^ 2 * (g / s ^ 2) + IntForm.matrix ((S.unit n ^ 2 : ℝ) • (S.seat n j.1).centre.2).1 a b := by
      have := scale.pos
      rw [show (S.seat n j.1).setting.slope j.2 = (S.unit n ^ 2 : ℝ) • ((S.seat n j.1).chern j.2).2.1 + ((S.unit n ^ 2 : ℝ) • (S.seat n j.1).centre.2).1 from
        funext fun t => (PackedEnsembleMember.slope_eq ..).trans (mul_add ..), map_add, map_smul, Matrix.add_apply, eq, add_left_inj]
      change _ * g = _; field_simp
    have close : ‖((2 * (C' a b).re - 2 * (C a b).re + N n ^ 2 * (g / s ^ 2) : ℝ) : ℂ)‖ ≤ 24 := by
      rw [Complex.norm_real]; exact abs_le.2 (by constructor <;> linarith [abs_le.1 (c a b).2, abs_le.1 (c' a b).2])
    have := norm_add_le_of_le (norm_mul_le_of_le (le_of_eq (show ‖(N n ^ 2 : ℂ)‖ = N n ^ 2 by simp)) (near a b)) close
    rw [show _ + _ = 2 * (((N n : ℕ) ^ 2 • (Q - Q₀) + (C' - C)) a b : ℂ) by
      simp only [Herm.add_apply, Herm.sub_apply, Herm.nsmul_apply, map_add, map_sub, map_mul, map_natCast, GaussianInt.toComplex_def (C a b),
        GaussianInt.toComplex_def (C' a b), (c a b).1, (c' a b).1, g]
      push_cast; ring, norm_mul, Complex.norm_two] at this
    have one : (1 : ℝ) ≤ r := mod_cast pos
    have big : (20 : ℝ) ≤ N n := le_of_le_of_eq large eq.symm
    push_cast; nlinarith [show (400 : ℝ) ≤ N n ^ 2 by nlinarith]
  refine ⟨C, C', m, m', ?_, ?_⟩
  · convert effective_of_norm_le small using 1; module
  · convert effective_of_norm_le (N := -_) fun a b => (congrArg _ (by rw [Herm.neg_apply, map_neg, norm_neg])).trans_le (small a b) using 1; module

theorem neutral_turn (g : Λ.Gives W) {F : Type} [Finite F] {α} {θ : K.Map F F} (h : (S.limit Λ).Turns α θ) (x) : W.Neutral x θ.graph := by
  have fin {G : Type} [Finite G] n m j v : (S.seat n m).ω.vars.Fin ((S.seat n m).probe v)
      (.pi fun p : G × S.layout.Offset n => ((S.seat n m).chain j).1.fibre (place (S.seat n m).A (S.seat n m).point p.2)) :=
    Class.pi _ fun p => ((S.seat n m).fair p.2).fin ..
  refine W.neutral_iff_le.2 (S.ht_le g h.graph tendsto_const_nhds (fun n j v => Class.kmap _ (Class.sup _ (Class.map _ (fin ..)) (fin ..)))
    (.of_forall fun n => sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (S.layout.nonneg n j) (div_nonpos_of_nonpos_of_nonneg ?_ (by simp))))
  let β (p : (F ⊕ F) × S.layout.Offset n) : kˣ := Sum.elim 1 (fun a => α n j (a, p.2)) p.1
  let f := scalarMatrixOf k (fun x (p : _ × (S.seat n j.1).ω.ι) => (β p.1 : k) • x (Prod.map (Sum.elim id id) id p.1, p.2)) (by simp)
  have eq : Layout.graph α S.layout.top n j = (S.layout.top n j).scalarMap₂ f ⊔ S.layout.bot n j := by
    rw [Layout.graph, rescale_sup, rescale_pi]; congr 1; ext; simp only [mem_rescale, mem_part, exists_exists_and_eq_and, Lin.Sub.mem_scalarMap, f, act_scalarMatrix_of_formula, β]
  have pre : (S.layout.bot n j).scalarComap f = S.layout.bot n j := by
    ext y; simp only [Lin.Sub.mem_scalarComap, f, act_scalarMatrix_of_formula, Lin.Sub.mem_pi]
    exact ⟨fun m p => by simpa [β] using m (.inl p.1, p.2), fun m p => Lin.Sub.smul_mem _ _ (m (Prod.map (Sum.elim id id) id p))⟩
  have le := ((S.to_top (F := F) Λ).1 n j).2
  have deg := Vars.deg_fibre (Y := S.layout.top n j) (X := S.layout.bot n j) (Class.hasMap_ofMatrix _ f) (fin n j.1 _ x) (fin n j.1 _ x)
  have rank := excess_scalarMap_eq_excess_scalarComap f (S.layout.top n j) (S.layout.bot n j)
  rw [Lin.Map.image_ofMatrix, Lin.Map.preimage_ofMatrix, pre, inf_eq_right.2 le] at deg
  rw [pre, excess_of_ge₂ le, S.rk_top, exc] at rank
  have top : (S.seat n j.1).ω.vars.deg ((S.seat n j.1).probe x) (S.layout.top (F := F) n j) - (S.seat n j.1).ω.vars.deg ((S.seat n j.1).probe x)
      (S.layout.bot (F := F) n j) = Nat.card F * Nat.card (S.layout.Offset n) * (S.layout.size n j * ((S.seat n j.1).chern j.2 + (S.seat n j.1).centre).1 x) := by
    let := Fintype.ofFinite (F × S.layout.Offset n)
    have sum i := Vars.deg_pi (x := (S.seat n j.1).probe x) fun p : F × S.layout.Offset n => ((S.seat n j.1).fair p.2).fin i _
    rw [show (S.seat n j.1).ω.vars.deg _ (S.layout.top n j) = _ from sum (j.2 + 1), show (S.seat n j.1).ω.vars.deg _ (S.layout.bot n j) = _ from sum j.2,
      ← sum_sub_distrib, ← Nat.cast_mul, ← Nat.card_prod, Nat.card_eq_fintype_card, ← nsmul_eq_mul]
    exact sum_eq_card_nsmul fun p _ => (congrArg₂ _ (((S.seat n j.1).fair p.2).deg_eq ..) (((S.seat n j.1).fair p.2).deg_eq ..)).trans (PackedEnsembleMember.famDeg_sub ..)
  change (S.seat n j.1).ω.vars.deg ((S.seat n j.1).probe x) _ - ((S.seat n j.1).chern j.2 + (S.seat n j.1).centre).1 x * _ -
    ((S.seat n j.1).ω.vars.deg ((S.seat n j.1).probe x) _ - ((S.seat n j.1).chern j.2 + (S.seat n j.1).centre).1 x * _) ≤ _
  rw [eq]; linear_combination deg - top + ((S.seat n j.1).chern j.2 + (S.seat n j.1).centre).1 x * rank

theorem exists_turn {τ τ' : S.layout.Twists} (ev : (S.limit Λ).Event A E) (m : ξ.HasMatrix Q₀) (m' : η.HasMatrix Q)
    (eff : ∀ᶠ n in hyperfilter ℕ, ∀ j ∈ A n, ∃ C C', (τ n j).HasMatrix C ∧ (τ' n j).HasMatrix C' ∧ Effective ((N n : ℕ) ^ 2 • (Q - Q₀) + (C' - C) - 1)) :
    ∃ α, ∃ θ : K.Map (Mesh k ℓ) _, (S.limit Λ).Turns α θ ∧ ∀ {i} {P : K.Sub (Mesh k ℓ)}, (S.limit Λ).IsTestSpaceLimit τ i N ξ P →
      (S.limit Λ).IsTestSpaceLimit τ' i N η (θ.image (P ⊓ E.pow _)) ∧ θ.image (P ⊓ E.pow _) ≤ E.pow _ := by
  obtain ⟨T, mem, eff⟩ := eff.exists_mem
  have key n (t : n ∈ T) j (a : j ∈ A n) : ∃ α : Mesh k ℓ × S.layout.Offset n → kˣ,
      ∀ i X, (τ.fibres n j).Rows i (N n) ξ X → (τ'.fibres n j).Rows i (N n) η (rescale α X) := by
    obtain ⟨_, _, c, c', e⟩ := eff n t j a
    exact (Fibres.exists_rounding (W := τ'.fibres n j) (lo := (S.layout.fibres n j).lo) _ ℓ m m' c c' e fun _ _ _ _ => le_rfl).imp fun _ h => @h
  choose! α r using key
  obtain ⟨θ, t⟩ := (S.limit Λ).exists_turns (·.1) (S.to_top Λ) α
  refine ⟨α, θ, t, fun p => ⟨p.round _ ev t (mem_of_superset mem fun n m j a => r n m j a _), ?_⟩⟩
  obtain ⟨X, x, -⟩ := p
  refine le_trans ((S.limit Λ).mono (t.image (ev.only x)) (ev.only (t.image x)) fun n j => ?_) inf_le_right
  unfold Layout.only; split
  exacts [le_rfl, (rescale_pi ..).le]

namespace General
variable (h : S.General)

include h in
theorem level_axis (i) : S.layout.Level (axis i) := h.level (by fin_cases i <;> simp [axis]) (axis_one i)

open Classical in
theorem exists_round (g : Λ.Gives W) (scale : S.layout.Scale N s) (ev : Λ.To (fun n j => if j ∈ A n then (S.stages n j).hi else (S.stages n j).lo) E)
    (near : ∀ᶠ n in hyperfilter ℕ, ∀ j ∈ A n, Near s Q₀ Q r ((S.seat n j.1).chern j.2)) (pos : 0 < r) (low : ∀ i, r < (Q i i).re)
    (high : ∀ i, 2 * ((Q i i).re + r) ≤ ℓ ^ 2) (m : ξ.HasMatrix Q₀) (m' : η.HasMatrix (Q + r • 1)) :
    ∃ θ : K.Map (Mesh k ℓ) (Mesh k ℓ), Function.Bijective θ ∧ (∀ x, W.Neutral x θ.graph) ∧ ∀ i,
      θ.image (S.testSpace N ℓ ξ Λ i ⊓ E.pow _) ≤ (S.limit Λ).rows S.sub (h.level_axis i) scale η ⊓ E.pow _ ∧
      rk ((S.limit Λ).rows S.sub (h.level_axis i) scale η ⊓ E.pow (Mesh k ℓ)) ≤ rk (S.testSpace N ℓ ξ Λ i ⊓ E.pow _) + 4 * r * ℓ ^ 2 * rk E := by
  replace ev := event ev
  have eff := eventually_effective (Q₀ := Q₀) (Q := Q) scale pos
  have m₂ := LineBundle.HasMatrix.of_cls (Pic.cls_out (Pic.L k (Q - r • 1)))
  obtain ⟨α, θ, t, up⟩ := exists_turn (N := N) (ℓ := ℓ) (τ := S.outer) (τ' := fun n j => (S.layout.fibres n j).twist) ev m m' <| by
    filter_upwards [near, eff] with n near eff j a using let ⟨C, C', c, c', e, _⟩ := eff j (near j a); ⟨C, C', c, c', e⟩
  obtain ⟨_, θ', t', down⟩ := exists_turn (N := N) (ℓ := ℓ) (τ' := S.outer) (τ := fun n j => (S.layout.fibres n j).twist) ev m₂ m <| by
    filter_upwards [near, eff] with n near eff j a using let ⟨C, C', c, c', _, e⟩ := eff j (near j a); ⟨C', C, c', c, e⟩
  refine ⟨θ, t.bijective, neutral_turn g t, fun i => ?_⟩
  have low := low i
  have high := high i
  have p : 0 < ((Q + r • 1) i i).re := by simp; omega
  replace up := up (S.isGreatest_testSpace (N := N) (ℓ := ℓ) (ξ := ξ) Λ i).1
  refine ⟨le_inf ((S.limit Λ).le_rows S.sub (h.level_axis i) scale m' p (by simpa using high) up.1) up.2, ?_⟩
  obtain ⟨P, v, large⟩ := (S.limit Λ).exists_testSpace_rk_ge ℓ S.sub (h.level_axis i) scale m₂ (by simpa using low) (by simp; omega) ev
  have le := rk_mono (le_inf ((S.isGreatest_testSpace (N := N) (ℓ := ℓ) (ξ := ξ) Λ i).2 (down v).1) (down v).2)
  have few := (S.limit Λ).rk_rows_le (ℓ := ℓ) S.sub (h.level_axis i) scale m' p ev
  rw [Lin.Map.rk_image_eq _ _ t'.bijective.1] at le
  rw [show ((Q + r • 1) i i).re = (Q i i).re + r by simp] at few
  rw [show ((Q - r • 1) i i).re = (Q i i).re - r by simp] at large
  push_cast at few large; linarith

end General
end Scene
end GaussianFoundations.Points.Construction.Transport
