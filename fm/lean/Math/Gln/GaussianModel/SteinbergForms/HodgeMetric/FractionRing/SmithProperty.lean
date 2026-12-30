import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.PolesSmithForm
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.FractionValuations
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.RingStructure

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Levels
open SteinbergRankThree (Bop)
open Filling.Divisor (poles volume)

def fast (𝒰 : Ultrafilter ℕ) : Filter (ℕ → ℝ) where
  sets := {s | ∃ f : ℕ → ℝ, ∀ Θ, 1 ≤ Θ → f ≤ᶠ[(𝒰 : Filter ℕ)] Θ → Θ ∈ s}
  univ_sets := ⟨0, by simp⟩
  sets_of_superset h s := h.imp fun _ h _ a b => s (h _ a b)
  inter_sets := fun ⟨f, h⟩ ⟨g, k⟩ => ⟨f ⊔ g, fun _ a b => ⟨h _ a (b.mono fun _ => le_sup_left.trans), k _ a (b.mono fun _ => le_sup_right.trans)⟩⟩

section
variable {𝒰 : Ultrafilter ℕ}

instance : (fast 𝒰).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨f, h⟩ => ⟨f ⊔ 1, h _ le_sup_right (.of_forall fun _ => le_sup_left)⟩

theorem fast_ge : ∀ᶠ Θ in fast 𝒰, ∀ i, 1 ≤ Θ i := ⟨0, fun _ h _ => h⟩

theorem fast_pos : ∀ᶠ Θ in fast 𝒰, ∀ i, 0 < Θ i := fast_ge.mono fun _ h i => one_pos.trans_le (h i)

theorem eventually_fast {p : ℕ → ℝ → Prop} (h : ∀ i, ∀ᶠ θ in atTop, p i θ) : ∀ᶠ Θ in fast 𝒰, ∀ᶠ i in 𝒰, p i (Θ i) := by
  choose f h using fun i => eventually_atTop.1 (h i)
  exact ⟨f, fun _ _ l => l.mono fun i => h i _⟩

instance [u : Unbounded (𝒰 : Filter ℕ)] : CountableInterFilter (fast 𝒰) := ⟨fun S c h => by
  obtain rfl | ne := S.eq_empty_or_nonempty
  · simp
  obtain ⟨s, rfl⟩ := c.exists_eq_range ne
  obtain ⟨N, t⟩ := u.out
  choose f m using fun j => h (s j) ⟨j, rfl⟩
  filter_upwards [fast_ge, eventually_fast fun i => (eventually_all_finset (.Iic (N i))).2 fun j _ => eventually_ge_atTop (f j i)] with Θ a b
  rintro _ ⟨j, rfl⟩
  exact m j Θ a (by filter_upwards [b, t.eventually_ge_atTop j] with i b l using b j (by simpa))⟩
end

namespace Frac
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (𝒰 : Ultrafilter ℕ) [Unbounded (𝒰 : Filter ℕ)]
  {Γ κ : Type} [Group Γ] [Fintype κ] (T : Y.Toric Γ) {ε γ : ℝ}

set_option maxHeartbeats 400000 in
open ValuedField in
theorem smith_family {I : Type} (y : I → κ → ℕ → Y.ring) {B E : Width} {P : κ → Width} (j : κ) (h : ∀ m k i, Y.Acts (poles n E) (poles n B) (y m k i).1)
    (nn : 0 ≤ B) (lt : ∀ k s, P k s < B s) (e : 0 < ε) (g : 0 < γ) : ∀ᶠ Θ in fast 𝒰, ∀ m, IsUnit (of 𝒰 (y m j)) →
    (∀ k s, ∀ c ∈ exact Y 𝒰 (poles n E), of 𝒰 (y m j) * c ∈ above 𝒰 (fun _ => Y.gauss) Θ 0 →
      count (toward T s <| Θ ·) ((3 * γ - P k s) * Θ ·) (of 𝒰 (y m k) * c) ≤ 0) →
    ∃ (u : Finset I) (c : u → exact Y 𝒰 (poles n E)), (∀ k, ∑ m : u, of 𝒰 (y m k) * (c m).1 ∈ exact Y 𝒰 (poles n (P k))) ∧
      volume (poles n E) - 3 * ε ≤ volume (poles n (P j)) * ‖∑ m : u, of 𝒰 (y m j) * (c m).1‖ := by
  classical
  replace e := mul_pos Y.unit_pos e
  let f (i m) := Lin.Map.tuple fun k => Y.act (poles n E) (poles n B) (y m k i).1
  let ρ (u : Finset I) := ultrafilterLimitMean 𝒰 fun i => rk (u.sup (f i · |>.range))
  obtain ⟨u, big⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ u, ρ u) e)
  have near (m) : (ultrafilterLimitMean 𝒰 fun i => exc (f i m).range (u.sup (f i · |>.range))) ≤ Y.unit * ε := by
    have := le_ciSup (f := ρ) ⟨_, Set.forall_mem_range.2 fun _ => (ultrafilterLimitMean 𝒰).le_const fun _ => rk_le_card _⟩ (insert m u)
    generalize ⨆ u, ρ u = r at *
    simp only [ρ, exc, Weight.map_sub, Finset.sup_insert] at this big ⊢; linarith
  choose c z eq r using fun i => exists_low (y := fun (m : u) k => (y m k i).1) (P := (poles n <| P ·)) (fun _ _ => h ..) (fun k => poles_mono (lt k · |>.le)) j
  filter_upwards [fast_pos, eventually_fast fun i => (tendsto_id.const_mul_atTop g).eventually
    (eventually_rk_le (u.sup (f i · |>.range)) (fun k s => Y.part (poles n B) (.single (.pole n s) ((B - P k) s))) j e),
    eventually_countable_forall.2 fun N : ℕ => eventually_fast fun _ => eventually_ge_atTop (N : ℝ)] with Θ pos smith large m unit low
  choose M X b im full using fun i => exists_lat (Y.act (poles n E) (poles n B) (y m j i).1) (Y.gauss.lattice _) e
  choose d md int test using fun (p : κ × Fin 2) i => exists_test T p.2 (h m j i) (h m p.1 i) (b i) (by simp [im]) (nn _) (pos i) g (sub_pos.2 (lt p.1 p.2))
  have sum (k) : ∑ m : u, of 𝒰 (y m k) * of 𝒰 (fun i => ⟨_, _, (c i m).2⟩) = of 𝒰 fun i => ⟨_, _, (z i k).2⟩ := by
    simp only [← map_mul, ← map_sum]; exact of_congr (.of_forall fun i => by simpa using (eq i k).symm)
  refine ⟨u, fun m => ⟨_, fun i => ⟨_, _, (c i m).2⟩, fun i => (c i m).2, rfl⟩, fun k => ⟨_, fun i => (z i k).2, (sum k).symm⟩, ?_⟩
  have zero (p : κ × Fin 2) : Tendsto (fun i => Flags.share (toward T p.2 (Θ i)) ((3 * γ - P p.1 p.2) * Θ i) ((y m p.1 i).1 * d p i)) 𝒰 (𝓝 0) := by
    obtain ⟨a, ea⟩ := exists_coe (md p)
    have := low p.1 p.2 _ ⟨a, fun i => ea i ▸ md p i, rfl⟩ fun r l => by
      obtain ⟨N, k⟩ := exists_nat_gt (-1 / r)
      rw [← map_mul]
      exact ((Deep.of_lattice (t := fun _ => -1) (.of_forall (by simpa [ea] using int p))).count_eq ((large N).mono fun i m => (div_lt_iff_of_neg' l).1 (k.trans_le m))).le
    simpa only [ea, this.antisymm (count_nonneg ..)] using tendsto_count_mul 𝒰 (toward T p.2 <| Θ ·) ((3 * γ - P p.1 p.2) * Θ ·) (y m p.1) a
  have := le_of_tendsto_of_tendsto (((tendsto_rank 𝒰 (y m j)).const_mul (rk (Y.frame (poles n E)))).sub_const (2 * (Y.unit * ε)))
    ((((tendsto_rank 𝒰 fun i => ⟨_, _, (z i j).2⟩).const_mul (rk (Y.frame (poles n (P j))))).add
      (tendsto_ultrafilterLimitMean 𝒰 fun i => exc (f i m).range (u.sup (f i · |>.range)))).add (tendsto_finsetSum .univ fun p _ => (zero p).const_mul (rk (Y.frame (poles n B)))))
    (smith.mono fun i smith => ?_)
  · simp only [sum, norm_unit unit, Y.rk_frame, mul_zero, Finset.sum_const_zero] at this ⊢
    exact le_of_mul_le_mul_left (by linarith [near m]) Y.unit_pos
  have proj (k M) : ((f i m).act M).map (.pull (k, ·)) = (Y.act (poles n E) (poles n B) (y m k i).1).act M := by
    rw [← act_ofMat, ← act_comp]; congr 1; ext1; simp [f]
  replace smith := smith ((f i m).act (M i)) (X i) (((b i).act _).trans (by
    rw [← pi_ball]
    refine LE.le.trans_within (fun x h => Lin.Sub.mem_pi.2 fun k => ?_) (Within.pi fun k => (Y.gauss.act_within (h m k i)).trans (Y.gauss.bounded _))
    exact (proj k _).le (Lin.Sub.mem_map.2 ⟨x, h, by simp⟩))) ((proj j _).trans (im i))
  have a := Y.gauss.le_rk_act (h m j i)
  have full := full i
  rw [Y.gauss.span_lattice, (h m j i).image_frame] at full
  refine le_trans (by dsimp only; linarith) (sub_le_iff_le_add.2 smith |>.trans (add_le_add (add_le_add (.trans (rk_mono ?_) (r i)) ?_) (Finset.sum_le_sum fun p _ => ?_)))
  · refine Lin.Sub.map_mono _ (inf_le_inf (Finset.sup_attach ..).ge fun x m => Lin.Sub.mem_pi.2 fun k => ?_)
    rw [← Y.part_eq (E := poles n (B - P k)) (by simp)]; exact part_inf (fun s => (sub_pos.2 (lt k s)).le) _ (Lin.Sub.mem_pi.1 m k)
  · rw [span_act]; exact excess_mono₃ (Lin.Map.image_mono _ le_top) le_rfl
  · rw [proj]; exact (test p i).trans_eq (by congr 3; ring)

def Smith (Θ : ℕ → ℝ) {κ : Type} (j : κ) (t : Finset (Frac Y 𝒰)) (f : κ → Frac Y 𝒰) : Prop := ∀ {a Φ} {o : κ → Width} {δ η : ℝ}, f j = 1 → IsUnit a →
  a ∈ Submodule.span ℤ t * S Y 𝒰 (poles n Φ) → (∀ k, ∃ B, f k * a ∈ S Y 𝒰 (poles n B)) →
  (∀ k, ∀ c ∈ S Y 𝒰 (poles n (both δ)), a * c ∈ above 𝒰 (fun _ => Y.gauss) Θ 0 → ∀ s, f k * a * c ∈ above 𝒰 (toward T s <| Θ ·) Θ (-(o k s + δ))) →
  0 < δ → 0 < η → (∀ s, o j s < η) → ∃ x ∈ Submodule.span ℤ t * S Y 𝒰 (poles n (Φ + both (2 * δ))),
    (δ / (δ + η)) ^ (2 * (n - 1)) ≤ ‖x‖ ∧ ∀ k, f k * x ∈ S Y 𝒰 (poles n (o k + both (2 * δ)))

theorem smith (j : κ) (t f) : ∀ᶠ Θ in fast 𝒰, Smith 𝒰 T Θ j t f := by
  obtain ⟨U, sites⟩ := exists_frame Y.countable
  obtain ⟨π, apart⟩ := exists_apart_copy U ((fun x : t => x.1), f)
  let N (Φ : Width) := Submodule.span ℤ (t : Set (Frac Y 𝒰)) * S Y 𝒰 (poles n Φ)
  have right {x c Φ Ψ} (Ξ : Width) (m : x ∈ N Φ) (k : c ∈ exact Y 𝒰 (poles n Ψ)) (l : ∀ s, Φ s + Ψ s ≤ Ξ s) : x * c ∈ N Ξ := by
    simpa using mul_mem_of m 1 c fun _ p _ q => Submodule.mul_mem_mul (by simpa using p) (S_mono (mul_S q (exact_le k) (map_add ..).symm) (poles_mono l))
  have all (Φ : Fin 2 → ℚ) (P : κ → Fin 2 → ℚ) (B : ℕ) (E ε γ : ℚ) := eventually_imp_distrib_left.2 fun h : _ ∧ _ ∧ _ ∧ _ =>
    smith_family 𝒰 T (ε := ε) (γ := γ) (B := both B + both E) (E := both E) (P := (P · ·))
      (fun y : {y : κ → ℕ → Y.ring // (∀ k i, (y k i).1 ∈ Y.forms (poles n (both B))) ∧ U ⫫ y ∧ ∃ x ∈ N (Φ ·), ∀ k, π • of 𝒰 (y k) = f k * x} => y.1) j
      (fun y k i => .of_mem (y.2.1 k i) (on_of_lies ((((Frame.apart_iff.1 y.2.2.1).apply k).apply i).mono (Set.compl_subset_compl.2 sites))) (by simp)) h.1 h.2.1 h.2.2.1 h.2.2.2
  simp only [← eventually_countable_forall] at all
  filter_upwards [all, fast_pos] with Θ all pos a Φ o δ η one unit mem forms low hδ hη lt
  choose C forms using forms
  obtain ⟨η', l, p', lt⟩ := ((eventually_gt_nhds hη).and (eventually_all.2 fun s => eventually_gt_nhds (lt s))).exists_lt
  obtain ⟨τ, t₀, t₁, t₂⟩ := ((eventually_lt_nhds hδ).and (eventually_all.2 fun s => eventually_lt_nhds (sub_pos.2 (lt s)))).exists_gt
  obtain ⟨γ, g₀, g₁⟩ := exists_rat_btwn (show 0 < τ / 4 by positivity)
  obtain ⟨E, e₀, e₁⟩ := exists_rat_btwn (show δ / (δ + η) * (δ + η') < δ by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; gcongr)
  have e₂ : (0 : ℝ) < E := .trans (by positivity) e₀
  obtain ⟨ε, s₀, s₁⟩ := exists_rat_btwn (div_pos (sub_pos.2 (pow_lt_pow_left₀ e₀ (by positivity) (n := 2 * (n - 1)) (by have := Nat.AtLeastTwo.prop (n := n); omega))) three_pos)
  choose P p₀ p₁ using fun k s => exists_rat_btwn (show o k s + δ + 3 * γ < o k s + δ + τ by linarith)
  choose Ψ q₀ q₁ using fun s => exists_rat_btwn (show Φ s + (δ - E) < Φ s + δ by linarith)
  obtain ⟨B, big⟩ := (tendsto_natCast_atTop_atTop.eventually (eventually_all.2 fun k => eventually_all.2 fun s =>
    (eventually_ge_atTop (C k s + (δ - E))).and (eventually_ge_atTop (P k s : ℝ)))).exists
  obtain ⟨d, md, ud, m⟩ := exists_common (s := .univ) (fun k _ => forms k) (E := poles n (both (δ - E))) (by simpa [Divisor.Ample])
  choose y my ey using fun k => exact_mono (m k (by simp)) ((map_add ..).ge.trans (poles_mono (b := both B) (big k · |>.1)))
  obtain ⟨ρ, fix, away⟩ := apart.symm.exists_copy y
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply, Subtype.forall] at fix
  have copy : ρ • a ∈ N Φ := by
    refine Submodule.mul_induction_on mem (fun x p _ q => ?_) fun _ _ p q => by rw [smul_add]; exact add_mem p q
    rw [smul_mul', show ρ • x = x from LinearMap.eqOn_span' (f := (DistribSMul.toAddMonoidHom _ ρ).toIntLinearMap) (g := .id) fix.1 p]
    exact Submodule.mul_mem_mul p (smul_S ρ q)
  obtain ⟨u, c, m, r⟩ := all Ψ P B E ε γ ⟨fun _ => by dsimp [both]; positivity, fun k s => by dsimp [both]; linarith [(big k s).2], s₀, g₀⟩
    ⟨π⁻¹ • ρ • y, fun k i => Y.perm_mem _ (Y.perm_mem _ (my k i)), by simpa using away.symm.smul π⁻¹, ρ • a * ρ • d,
      right _ copy (smul_exact ρ md) (q₀ · |>.le),
      fun k => by simp [← smul_of, ey, fix.2, mul_assoc]⟩
    (by simpa [← smul_of, ey, one, -smul_mul'] using unit.mul ud) fun k s c mc i => by
      have := low k (d * ρ⁻¹ • π • c) (exact_le (mul_exact md (smul_exact _ (smul_exact _ mc)) (by rw [← map_add]; congr; ext; simp)))
        (by simpa [← smul_of, ey, one, mul_assoc] using smul_above ρ⁻¹ (smul_above π i pos) pos) s
      simpa [← smul_of, ey, mul_assoc] using smul_above π⁻¹ (smul_above ρ this pos) pos (3 * γ - P k s) (by linarith [p₀ k s])
  choose x mx ex using fun m : u => m.1.2.2.2
  have eq (k) : f k * ∑ m, x m * π • (c m).1 = π • ∑ m : u, of 𝒰 (m.1.1 k) * (c m).1 := by simp only [Finset.mul_sum, Finset.smul_sum, smul_mul', ex, mul_assoc]
  refine ⟨∑ m, x m * π • (c m).1, sum_mem fun m _ => right _ (mx m) (smul_exact π (c m).2) fun s => by dsimp [both]; linarith [q₁ s], ?_,
    fun k => eq k ▸ S_mono (exact_le (smul_exact π (m k))) (poles_mono fun s => by dsimp [both]; linarith [p₁ k s])⟩
  have vol {x : ℝ} (p : 0 ≤ x) : volume (poles n (both x)) = x ^ (2 * (n - 1)) := by simp [Divisor.volume, both, p, pow_mul]
  rw [← norm_perm π, ← eq, one, one_mul, vol e₂.le] at r
  grw [Divisor.volume_le (E := poles n (both (δ + η'))) fun s => by simp [both]; linarith [p₁ j s, t₂ s], vol (by positivity)] at r
  exact le_of_mul_le_mul_right (a := (δ + η') ^ (2 * (n - 1))) (by rw [← mul_pow]; linarith) (by positivity)

theorem smith_all {Z : Set (Frac Y 𝒰)} (c : Z.Countable) :
    ∀ᶠ Θ in fast 𝒰, ∀ {κ : Type} [Finite κ] (j : κ) {t : Finset _} {f}, ↑t ⊆ Z → (∀ k, f k ∈ Z) → Smith 𝒰 T Θ j t f := by
  classical
  have := c.to_subtype
  have all (N : ℕ) (j : Fin N) (t : Finset Z) (f : Fin N → Z) := smith 𝒰 T j (t.map (.subtype _)) (f ·)
  simp only [← eventually_countable_forall] at all
  filter_upwards [all] with Θ all κ _ j t f mt mf a Φ o δ η one unit mem forms low hδ hη lt
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have := @all N (e j) (t.subtype _) fun k => ⟨_, mf (e.symm k)⟩
  rw [Finset.subtype_map_of_mem mt] at this
  obtain ⟨x, m, r, k⟩ := this (by simpa) unit mem (fun _ => forms _) (fun _ => low _) hδ hη (by simpa only [Equiv.symm_apply_apply])
  exact ⟨x, m, r, e.symm.surjective.forall.2 k⟩

end Frac
end SteinbergForms.Cover
