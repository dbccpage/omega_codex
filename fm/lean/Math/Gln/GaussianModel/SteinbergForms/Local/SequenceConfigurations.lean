import Gln.GaussianModel.SteinbergForms.Local.CountableTests
import Gln.GaussianModel.SteinbergForms.Local.GenericPointRanks

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Set Theta
open scoped Topology
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka Roots)
open Real (exp)
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type}

class Unbounded (𝒱 : Ultrafilter I) : Prop where
  out : ∃ D : I → ℝ, Tendsto D 𝒱 atTop

variable (n) in
abbrev ConfigurationLabel (H : Type) := H × GL (Fin n) ℚ_[ℓ] × ℝ × ℝ

private abbrev Par (Λ : Type) (m : ℕ) := (Λ × ℝ) × (Fin m → ℝ)

namespace Sections
variable {σ : Scale} {H Δ A ι α Λ : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat)
  {k K : Lin} [Tensor k] [Tensor K] [ValuedField K] [AdicField σ K] {𝒱 : Ultrafilter I} (V : ValuedPow 𝒱 1 K) {ε η : ℝ}

theorem below [Finite α] (a : α → A) (p : 0 < ε) : ∃ h > 0, ∃ N ∈ 𝓝 (1 : H), ∀ {g g' U U' x x'} {w w' c : ℝ} {ν ν' : α → ℝ}, 𝒮.Converges V g U x → 𝒮.Converges V g' U' x' →
    0 < w → w ≤ (1 + h) * w' → w' ≤ (1 + h) * w → 1 ≤ c → (∀ j, ν' j ≤ 0 ∨ ν' j < ν j / c) →
    (∀ᶠ C in atTop, ∀ m, ∃ δ, (∃ u ∈ N, g' m = toH δ * g m * u) ∧ ∀ s ≥ 0, U' m (c * (s + C)) ⊆ act (mat δ).1 '' U m s) →
    ((x w).comap fun j => (a j, ν j)).Below ((x' w').comap fun j => (a j, ν' j)) ε := by
  have q : 0 < ε / 4 := by positivity
  refine (𝒮.cong_div _ q).imp fun h => .imp_right fun N => ⟨_, N a, fun {g g' U U' x x' w w' c ν ν'} X X' w0 w1 w2 c1 gap cov Y => ?_⟩
  obtain ⟨⟨A, M, i, G, L⟩, A', M', i', G', L'⟩ := And.intro (X w) (X' w')
  obtain ⟨C, cov, l, l', C1, B⟩ := (cov.and ((eventually_ge_atTop A).and ((eventually_ge_atTop A').and ((eventually_ge_atTop 1).and
    (eventually_all.2 fun j => (eventually_ge_atTop (ν j)).and (eventually_ge_atTop (ν' j))))))).exists
  choose Z _ e using fun j => V.exists_lim (Y j)
  rw [← funext e, L _ fun m j => Z j m, L' _ fun m j => Z j m, sub_add, sub_le_sub_iff_left, sub_le_iff_le_add, limTest_le_iff]
  intro θ θ0 s o
  obtain ⟨Θ, le, sm⟩ := ((eventually_ge_atTop θ).and ((tendsto_const_nhds.div_atTop tendsto_id (a := 6 * C * C)).eventually_le_const q)).exists
  have Θ0 := θ0.trans_le le
  obtain ⟨D, d, E⟩ := ((eventually_ge_atTop (Θ + 6 * C * C)).and (eventually_all.2 fun j => eventually_or_distrib_left.2
    ((gap j).imp_right fun l => (tendsto_id.const_mul_atTop (sub_pos.2 l)).eventually_ge_atTop (Θ + 6 * C * C)))).exists
  filter_upwards [G D, G' D, limTest_le_iff.1 le_rfl Θ Θ0 _ (lt_sub_iff_add_lt.2 o)] with m G G' T
  replace G := G.mono l le_rfl; replace G' := G'.mono l' le_rfl
  obtain ⟨δ, ⟨u, mu, e⟩, S⟩ := cov m
  generalize M' m = R at G'; generalize g' m = f at R G' e; subst e
  have c0 := one_pos.trans_le c1
  have := (mu _ δ w0 w1 w2 C1 c1 (fun j => G.reads (a j, ν j)) (fun j => G'.reads (a j, ν' j)) (fun r ⟨i, j⟩ =>
    ⟨G'.periodic r j, G'.bdd.imp fun _ => .imp_right fun k x m => k x (G'.anti (by nlinarith) m), by
      simpa only [sub_add_cancel, mul_div_cancel₀ _ c0.ne'] using S (r / c - C) (sub_nonneg.2 ((le_div_iff₀ c0).2 (by nlinarith)))⟩)
    Θ0 d fun j => (E j).imp_right fun e => ⟨(B j).1, (B j).2, e⟩).test_le (Z · m) (fun _ => (G.reads _).int) (fun _ => (G'.reads _).int) Θ0 (by positivity)
  refine (test_mono _ _ θ0 le).trans (this.trans ?_)
  grw [test_add_le _ _ Θ0 (by positivity), T]; rw [id] at sm; linarith

variable {𝒮 V} in
theorem count_le_near (T : Test k ι A) (j : SitedFieldEmbedding k V.K) {g : I → ι → H} {U : I → ι → Tubes n} {x} (h : ∀ l, 𝒮.Converges V (g · l) (U · l) (x l)) (o : η ∈ Ioc 0 1) (p : 0 < ε) :
    ∃ N ∈ 𝓝 (1 : H), ∀ᶠ C in atTop, ∃ D, ∀ {g' : I → ι → H} {U' : I → ι → Tubes n} {x'}, (∀ l, 𝒮.Converges V (g' · l) (U' · l) (x' l)) →
      (∀ᶠ m in 𝒱, ∀ l, 𝒮.Readable (U' m l) C ∧ Covers toH mat N C D (g' m l) (U' m l) (g m l) (U m l)) → T.count j x' ≤ T.count j (lower η x) + ε := by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨⟨N, i, cmp⟩, M, G, e⟩ := And.intro (𝒮.compare K T q) (exists_count T h)
  choose Z _ E using fun a => V.exists_lim (j (T.mark a))
  specialize e η fun m a => Z a m
  obtain ⟨θ, θ0, L⟩ := le_limTest_iff.1 e.le _ (sub_lt_self _ q)
  refine ⟨N, i, G.mono fun C G => ?_⟩
  obtain ⟨Θ, a, l⟩ := ((cmp C).and (eventually_ge_atTop θ)).exists
  refine ⟨4 * Θ / (η - η / 2), fun {g' U' x'} h' cov => ?_⟩
  obtain ⟨M', G', e'⟩ := exists_count T h'
  obtain ⟨C', G', c, c0⟩ := (G'.and ((eventually_ge_atTop C).and (eventually_ge_atTop 0))).exists
  obtain ⟨Θ', b, l'⟩ := ((cmp C').and (eventually_ge_atTop Θ)).exists
  specialize e' 0 fun m a => Z a m
  simp only [E, lower_zero] at e' L
  rw [← sub_le_sub_iff_left 1, Test.count, Test.count, e', le_limTest_iff]
  refine fun s k => ⟨Θ', by linarith, ?_⟩
  filter_upwards [L, G (4 * Θ / (η - η / 2)), G' (4 * Θ' / (η / 2 - 0)), cov] with m L G G' cov
  obtain ⟨Q, F⟩ := 𝒮.exists_model T (cov · |>.1) (g' m) (max (4 * Θ / (η - η / 2)) (4 * Θ' / (η / 2 - 0)))
  have u := (L.trans (test_mono _ _ θ0 l)).trans (a (by linarith [o.1]) (half_lt_self o.1) o.2 le_rfl (F.mono le_rfl (le_max_left ..)) G (cov · |>.2) (Z · m))
  have v := (test_mono _ _ (θ0.trans_le l) l').trans (b (by simp) (half_pos o.1) (by linarith [o.2]) le_rfl G' (F.mono c (le_max_right ..))
    (fun l => (Shift.refl (cov l).1.anti c0).covers i) (Z · m))
  unfold Model.test at u v; linarith

variable [NeZero n] (g : I → H) (z : I → Shtuka Cl n)

def limit (r : ℝ) : Family V.K A := open Classical in
  if h : ∃ x, 𝒮.Converges V g (fun m => tube (z m) r) x then h.choose else fun _ => ⟨∅, countable_empty, fun _ => ⊤, fun _ => Class.top _⟩

def family (l : ConfigurationLabel n H) : Family V.K A := (𝒮.limit V (g · * l.1) (fun m => (z m).translate l.2.1) (exp l.2.2.1)).scale l.2.2.2

theorem family_translate (h : H) (b : GL (Fin n) ℚ_[ℓ]) (l) :
    𝒮.family V (g · * h) (fun m => (z m).translate b) l = 𝒮.family V g z (h * l.1, b * l.2.1, l.2.2) := by
  simp only [family, mul_assoc, Units.val_mul, Shtuka.translate_mul]

variable [Unbounded 𝒱] {z} (t : Tame (range z))
include t

theorem converges_limit {r} (p : 0 < r) : 𝒮.Converges V g (fun m => tube (z m) r) (𝒮.limit V g z r) := by
  obtain ⟨⟨D, d⟩, C, R⟩ := And.intro (Unbounded.out (𝒱 := 𝒱)) (𝒮.readable_tame t p).exists
  have := 𝒮.exists_converges V d g fun m => R _ ⟨m, rfl⟩
  rw [limit, dite_eq_left this]; exact this.choose_spec

theorem _root_.SteinbergForms.Local.Tame.range_translate (b : GL (Fin n) ℚ_[ℓ]) : Tame (range fun m => (z m).translate b) := (t.translate b.det_ne_zero).mono (range_subset_iff.2 fun m => ⟨_, ⟨m, rfl⟩, rfl⟩)
theorem _root_.SteinbergForms.Local.Tame.range_smul (b : GL (Fin n) ℚ_[ℓ]) : Tame (range fun m => b.1 • z m) := (t.smul b.det_ne_zero).mono (range_subset_iff.2 fun m => ⟨_, ⟨m, rfl⟩, rfl⟩)

theorem semi_family [IsTopologicalGroup H] [TopologicalSpace Λ] {e : Λ → ConfigurationLabel n H} (ce : Continuous e) : Family.Semi fun l => 𝒮.family V g z (e l) := fun {m} l a ν ν' lt ε p => by
  obtain ⟨h, h0, N, i, B⟩ := 𝒮.below V a p
  obtain ⟨c, gap, c1⟩ := ((eventually_all.2 fun j => (tendsto_const_nhds.div (tendsto_id (x := 𝓝 1)) one_ne_zero (a := ν j)).eventually_const_lt
    (u := ν' j) (by simpa using lt j)).filter_mono (nhdsWithin_le_nhds (s := Ioi 1)) |>.and self_mem_nhdsWithin).exists
  replace c1 : 1 < c := c1
  have L {f f' : Par Λ m × Par Λ m → ℝ} (a : Continuous f) (b : Continuous f') (o : f ((l, ν), l, ν') < f' ((l, ν), l, ν')) := a.continuousAt.eventually_lt b.continuousAt o
  let W (q : Par Λ m) := exp (e q.1.1).2.2.2 * exp q.1.2
  have W0 (q) : 0 < W q := by positivity
  filter_upwards [L (f := (W ·.1)) (f' := ((1 + h) * W ·.2)) (by fun_prop) (by fun_prop) (lt_mul_of_one_lt_left (W0 _) (by simpa)),
    L (f := (W ·.2)) (f' := ((1 + h) * W ·.1)) (by fun_prop) (by fun_prop) (lt_mul_of_one_lt_left (W0 _) (by simpa)),
    L (f := fun q => exp (e q.2.1.1).2.2.1) (f' := fun q => c * exp (e q.1.1.1).2.2.1) (by fun_prop) (by fun_prop) (lt_mul_of_one_lt_left (Real.exp_pos _) c1),
    eventually_all.2 fun j => L (f := fun q => exp (e q.2.1.1).2.2.2 * q.2.2 j) (f' := fun q => exp (e q.1.1.1).2.2.2 * q.1.2 j / c) (by fun_prop) (by fun_prop)
      (by rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left (gap j) (Real.exp_pos _)),
    (by fun_prop : Continuous fun q : Par Λ m × Par Λ m => (e q.1.1.1).1⁻¹ * (e q.2.1.1).1).tendsto' ((l, ν), l, ν') 1 (by simp) i,
    (isOpen_integral.preimage (by fun_prop : Continuous fun q : Par Λ m × Par Λ m => (e q.1.1.1).2.1⁻¹ * (e q.2.1.1).2.1)).mem_nhds (x := ((l, ν), l, ν')) (by simp)] with q w1 w2 r o u b
  simp only [family, Theta.Family.scale, Config.comap_comap]
  refine B (𝒮.converges_limit V _ (t.range_translate _) (Real.exp_pos _)) (𝒮.converges_limit V _ (t.range_translate _) (Real.exp_pos _)) (W0 _) w1.le w2.le c1.le (.inr <| o ·) ?_
  filter_upwards [eventually_ge_atTop 0] with C C0 m
  refine ⟨1, ⟨_, u, by simp [mul_assoc]⟩, fun s s0 x I => ⟨x, ?_, by simp⟩⟩
  rw [← tube_integral ((t.range_translate _).base_ne ⟨m, rfl⟩) b, ← Shtuka.translate_mul, ← Units.val_mul, mul_inv_cancel_left]
  refine ⟨I.1, I.2.mono (p_rpow_le.2 (by nlinarith)) (p_rpow_le.2 (neg_le_neg ?_))⟩
  grw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), r, ← C0]; linarith

theorem count_le_smul (δ : Δ) (T : Test k Λ A) (j : SitedFieldEmbedding k V.K) (e : Λ → ConfigurationLabel n H) (p : 0 < η) : T.count j (fun l => 𝒮.family V g z (e l)) ≤ T.count j (lower η fun l =>
    𝒮.family V (toH δ * g ·) ((mat δ).1 • z ·) ((e l).1, (e l).2.1, (e l).2.2.1 + Real.log ‖(mat δ).1.det‖, (e l).2.2.2)) := le_of_forall_pos_le_add fun ε q => by
  grw [← sum_share_le T.n q.le, Fin.sum_const, nsmul_eq_mul]
  refine T.count_le_add j fun b => ?_
  obtain ⟨h, h0, N, i, B⟩ := 𝒮.below V T.site (ε := ε / (T.n + 1)) (by positivity)
  have w := mul_pos (Real.exp_pos (e (T.label b)).2.2.2) (T.degree_pos b)
  have w1 := le_mul_of_one_le_left w.le (le_add_of_nonneg_right h0.le)
  have u := (t.range_smul (mat δ)).range_translate (e (T.label b)).2.1
  simp only [Test.part, lower, family, Theta.Family.scale, Config.comap_comap]
  refine B (𝒮.converges_limit V _ (t.range_translate _) (Real.exp_pos _)) (𝒮.converges_limit V _ u (Real.exp_pos _)) w w1 w1 le_rfl (fun _ => .inr (by simpa [Real.exp_pos])) ?_
  filter_upwards [u.tube_smul (mat δ)⁻¹.det_ne_zero (Real.exp_pos ((e (T.label b)).2.2.1 + Real.log ‖(mat δ).1.det‖))] with C S m
  refine ⟨δ, ⟨1, mem_of_mem_nhds i, by simp [mul_assoc]⟩, fun s s0 x I => ⟨_, ?_, act_act_inv _ x⟩⟩
  have d := (mat δ).det_ne_zero
  simpa [Shtuka.translate_smul, smul_smul, d, Real.exp_add, Real.exp_log] using S _ ⟨m, rfl⟩ s s0 x (by simpa only [one_mul] using I)

variable (T : Test k Λ A) (e : Λ → ConfigurationLabel n H)

omit [Unbounded 𝒱] t in
abbrev _root_.SteinbergForms.Theta.Test.flat : Test k (Fin T.n) A := (T.scale fun l => (e l).2.2.2).split

omit [Unbounded 𝒱] t in
variable (z) in
abbrev flats (b : Fin T.n) : Family V.K A :=
  𝒮.limit V (g · * (e (T.label b)).1) (fun m => (z m).translate (e (T.label b)).2.1) (exp (e (T.label b)).2.2.1)

omit [Unbounded 𝒱] t in
theorem count_flat (j : SitedFieldEmbedding k V.K) : (T.flat e).count j (𝒮.flats V g z T e) = T.count j fun l => 𝒮.family V g z (e l) := rfl

theorem count_flat_le (j : SitedFieldEmbedding k V.K) (p : 0 < η) : ∃ η' ∈ Ioc (0 : ℝ) 1,
    (T.flat e).count j (lower η' (𝒮.flats V g z T e)) ≤ T.count j (lower η fun l => 𝒮.family V g z (e l)) := by
  obtain ⟨η', o, l⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (eventually_all.2 fun b => Ioo_mem_nhdsGT (mul_pos (Real.exp_pos (e (T.label b)).2.2.2) p))).exists
  refine ⟨η', o, le_of_forall_pos_le_add fun ε q => ?_⟩
  let s (b) := exp (e (T.label b)).2.2.2
  suffices B : ∀ b, ((𝒮.flats V g z T e b (s b * T.degree b)).comap fun a => (T.site a, s b * T.order a - η')).Below
      ((𝒮.flats V g z T e b (s b * T.degree b)).comap fun a => (T.site a, s b * (T.order a - η))) (ε / (T.n + 1)) from
    ((Config.Below.tensor B).mono (sum_share_le _ q.le)).comap (fun a => (T.factor a, a)) _
  intro b
  obtain ⟨h, h0, N, i, B⟩ := 𝒮.below V T.site (ε := ε / (T.n + 1)) (by positivity)
  have w := mul_pos (Real.exp_pos (e (T.label b)).2.2.2) (T.degree_pos b)
  have w1 := le_mul_of_one_le_left w.le (le_add_of_nonneg_right h0.le)
  refine B (𝒮.converges_limit V _ (t.range_translate _) (Real.exp_pos _)) (𝒮.converges_limit V _ (t.range_translate _) (Real.exp_pos _)) w w1 w1 le_rfl
    (fun _ => .inr (by linarith [(l b).2])) ?_
  filter_upwards [eventually_ge_atTop 0] with C C0 m
  exact ⟨1, ⟨1, mem_of_mem_nhds i, by simp⟩, fun s _ => by simpa using antitone_tube _ (Real.exp_pos _) (le_add_of_nonneg_right C0)⟩

end Sections
end SteinbergForms.Local
