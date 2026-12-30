import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.UnipotentConjugation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {l : Filter ι} {H : P → ℝ} {E : ι → P → ℝ} {h : ι → (convex P).Convex} {A : ι → Native X}
  {Γ : ∀ i, Deg (h i) → (A i).Sub} {N : Bool → ∀ i, Deg (h i) → (A i).Sub} {B : (P → ℝ) → Set X.self.Fn} {𝓣 : Finset ℝ} {δ η : ℝ≥0} {w τ μ : ℝ} {Φ : ℝ → ℝ → ∀ i, (A i).Sub}

local notation "𝔽" => X.self.Fn

variable (l H A Γ N η w τ) in
structure IsPair : Prop where
  top : IsRay l H A Γ
  bot (k) : IsRay l H A (N k)
  steady : ∀ L ∈ insert Γ (Set.range N), ∀ t ∈ Set.Icc w τ, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, 𝔤 (ray L (t + θ) i) (ray L (t - θ) i) ≤ η

theorem IsPair.all (k : IsPair l H A Γ N η w τ) : ∀ L ∈ insert Γ (Set.range N), IsRay l H A L := Set.forall_mem_insert.2 ⟨k.1, Set.forall_mem_range.2 k.2⟩

variable (l H E A Γ N B η w τ) in
structure IsTied (Z : ∀ i, ℝ × ℝ → (A i).Sub) : Prop where
  slow : ∃ m, IsSlowFamily B H l E h A τ m Z
  joint : IsJoint l H A τ Z
  le (i p) : Z i p ≤ ray Γ (p.2 + (τ + 1)) i
  ties : ∀ᶠ i in l, ∀ t ∈ Set.Icc w τ, IsNearIsoToQuotients (ray Γ t i) (Z i (t, t)) (fun k => ray (N k) t i) η

set_option maxHeartbeats 800000 in
theorem IsKept.exists_tied [l.NeBot] {F L} (g : IsKept l H E A Γ B 𝓣 δ Φ F) (k : IsPair l H A Γ N η w τ) (T : Turns L F) (base : IsBase E h B) (sub : ∀ D, B D ⊆ L) (pos : 0 < δ) (z : 0 ≤ τ)
    (small : 𝓣.card * (δ + δ) + δ ≤ η) (ties : ∀ t ∈ 𝓣, t ∈ Set.Icc w τ ∧ ∀ᶠ i in l, IsNearIsoToQuotients (ray Γ t i) (Φ t t i) (fun k => ray (N k) t i) η)
    (dense : ∀ᶠ i in l, ∀ t ∈ Set.Icc w τ, ∃ a ∈ 𝓣, ∃ b ∈ 𝓣, t ∈ Set.Icc a b ∧ ∀ k, 𝔤 (ray Γ t i) (ray Γ a i ⊔ ray (N k) t i) ≤ η ∧ 𝔤 (ray Γ t i ⊓ ray (N k) b i) (ray (N k) t i) ≤ η)
    (le : ∀ k, N k ≤ Γ) : ∃ (κ : Type) (𝓚 : Filter κ) (σ : κ → T.κ × ι) (Z : _), 𝓚.NeBot ∧ Tendsto σ 𝓚 (T.l.curry l) ∧
      IsTied 𝓚 H (fun j => E (σ j).2) (fun j => along (along (A (σ j).2) (T.θ (σ j).1).fn) ev) (fun j => Γ (σ j).2) (fun k j => N k (σ j).2) B (14 * η) w τ Z := by
  have snd : Tendsto Prod.snd (T.l.curry l) l := tendsto_snd.mono_left curry_le_prod
  obtain ⟨κ, 𝓚, σ, m, Z, ne, lim, slow, joint, inside, near⟩ := (g.turn k.top T base sub).exists_slow (k.top.comp snd) { base with mem := (base.mem ·.2) } (T.θ ·.1 |>.isTwist.exact) pos z
  have level := snd.comp lim
  have moves {u : T.κ → 𝔽} (f : AreFractions T.l 0 u) (L) (m : L ∈ insert Γ (Set.range N)) (t) (x : t ∈ 𝓣) : ∀ᶠ j in 𝓚, 𝔤 ((ray L t (σ j).2).map ((A _).y (u (σ j).1))) (ray L t _) ≤ 2 * η := by
    obtain ⟨θ, steady, (p : 0 < θ)⟩ := ((k.steady L m t (ties t x).1).and eventually_mem_nhdsWithin).exists
    have keeps := ((k.all L m).comp level).keeps (t := 0) (a := t) (b := t + θ) (z := fun j => u (σ j).1)
      (fun ε p => by rw [zero_smul]; exact ((tendsto_fst.mono_left curry_le_prod).comp lim).eventually (f ε p)) le_rfl (by simpa)
    filter_upwards [level.eventually steady, keeps.eventually_le_const (ENNReal.coe_pos.2 (pos.trans_le (le_add_self.trans small)))] with j a b
    exact (Gauge.triangle ..).trans ((add_le_add b ((Gauge.anti_right _ ((k.all L m).mono (sub_le_self t p.le) _)).trans a)).trans_eq (two_mul _).symm)
  have both (L m t x) := (moves T.narrow L m t x).and <| (moves T.narrow.inv L m t x).mono fun j a =>
    show 𝔤 (ray L t (σ j).2) ((ray L t _).map ((A _).y (T.u (σ j).1))) ≤ 2 * η by
      simpa only [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one, Module.End.one_eq_id, Submodule.map_id] using
        (Gauge.map_le _ ((A _).y (T.u (σ j).1)) ..).trans a
  have grid (t) (x : t ∈ 𝓣) : ∀ᶠ j in 𝓚, IsNearIsoToQuotients (ray Γ t (σ j).2) (Z j (t, t)) (fun k => ray (N k) t _) (η + 4 * (2 * η + η)) := by
    filter_upwards [level.eventually (ties t x).2, near, both Γ (.inl rfl) t x, eventually_all.2 fun k => both _ (.inr ⟨k, rfl⟩) t x] with j ties near top bot
    have small : (𝓣.card * (δ + δ) + δ : ℝ≥0∞) ≤ η := mod_cast small
    refine (ties.map ((Module.End.isUnit_iff _).1 ((T.u (σ j).1).isUnit.map (A _).y)).1).near (top.imp le_add_right le_add_right)
      ⟨(Gauge.triangle ..).trans (add_le_add ?_ ((near t x).1.trans (le_trans (by gcongr; exact le_self_add) small))), le_add_left ((near t x).2.trans small)⟩
      fun k => (bot k).imp le_add_right le_add_right
    exact (Gauge.inf_inf ..).trans ((add_le_add (Gauge.self ..).le top.1).trans_eq (zero_add _))
  refine ⟨κ, 𝓚, σ, Z, ne, lim, ⟨m, slow⟩, joint, inside, ?_⟩
  filter_upwards [𝓣.eventually_all.2 grid, level.eventually dense] with j grid dense t m
  obtain ⟨a, x, b, y, ⟨p, q⟩, close⟩ := dense t m
  refine IsNearIsoToQuotients.mono (η := η + (η + 4 * (2 * η + η))) (fun c => ⟨(Gauge.triangle ..).trans (add_le_add (close c).1 ((Gauge.sup_le_add ..).trans ?_)), fun e =>
    (Gauge.triangle ..).trans ((add_le_add ((Gauge.inf_le_add ..).trans ?_) (close e).2).trans_eq (add_comm ..))⟩) (le_of_eq (by push_cast; ring))
  · exact (add_le_add ((Gauge.anti_right _ (sup_le_sup (inf_le_inf (slow.mono j (Prod.mk_le_mk.2 ⟨p, p⟩)) (k.top.mono p _)) ((k.bot c).mono p _))).trans (grid a x c).1)
      (Gauge.eq_zero _ le_sup_right).le).trans_eq (add_zero _)
  exact (add_le_add (Gauge.eq_zero _ (inf_le_right.trans (le c _ _))).le
    ((Gauge.mono_left _ (inf_le_inf (slow.mono j (Prod.mk_le_mk.2 ⟨q, q⟩)) ((k.bot c).mono q _))).trans ((grid b y c).2 e))).trans_eq (zero_add _)

def twistComparisonConstantCost (d : ℕ) : ℕ := (Ray.changeCostConstant d (d + 1) + 1) ^ 2 * (1 + 9 * 2 ^ (d + 1) * (d + 5))

abbrev beyond (d K : ℕ) : ℕ := K + (d + 3) * (d + 1 + 3)

set_option maxHeartbeats 1000000 in
theorem IsTied.regular [NeZero d] {φ : ι → Twister X} {Z} {K : ℕ} {c : ℝ} (g : IsTied l H E (fun i => along (along (A i) (φ i).fn) ev) Γ N B η w τ Z) (k : IsPair l H A Γ N η w τ)
    (toric : ∀ i, (h i).1 = H + E i ∧ IsConvex (E i) ∧ 0 ≤ E i ∧ IsToric B (E i)) (pos : 0 < η) (low : w ∈ Set.Ico 0 c) (high : c + beyond d (beyond d K) ≤ τ) :
    ∀ᶠ i in l, ∀ ⦃x⦄, Generate (h i) x → letI M k := rowsFrom (ray Γ · i) (ray (N k) · i) c
      ∀ ⦃j⦄, (M j).IsRegular (beyond d (beyond d K)) ((A i).y <| x ·) η → ∀ k, (M k).IsRegular K ((A i).y <| x ·) (twistComparisonConstantCost d * η) := by
  set n := beyond d K + d + 2
  have room : n + 1 ≤ beyond d (beyond d K) := by unfold n beyond; nlinarith
  have row {a : ℕ} (o : a ≤ beyond d (beyond d K)) : c + a ∈ Set.Icc w τ := ⟨le_add_of_le_of_nonneg low.2.le a.cast_nonneg, by grw [o, high]⟩
  obtain ⟨t, steady, pt, tiny⟩ := ((((Set.finite_range N).insert Γ).eventually_all.2 fun L m => (Set.finite_Iic (beyond d (beyond d K))).eventually_all.2 fun a o => k.steady L m _ (row o)).and
    (Ioc_mem_nhdsGT (lt_min one_pos (sub_pos.2 low.2)))).exists
  rw [le_min_iff] at tiny
  replace steady := ((Set.finite_range N).insert Γ).eventually_all.2 fun L m => (Set.finite_Iic _).eventually_all.2 (steady L m)
  obtain ⟨θ, eq⟩ : ∃ θ, (d + 3) * θ = t := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have pθ : 0 < θ := pos_of_mul_pos_right (eq ▸ pt) (by positivity)
  have one : θ ≤ 1 := by nlinarith [d.cast_nonneg (α := ℝ)]
  obtain ⟨⟨m, bound⟩, _, slow⟩ := And.intro (k.top.bounded (τ + (τ + 1))) g.slow
  obtain ⟨e, pe, narrow⟩ := exists_pos_mul_lt pt n
  have next {a} (o : a ≤ n) : c + a - t + (1 - θ + θ) ≤ τ := by have := (row (show a + 1 ≤ _ by lia)).2; push_cast at this; linarith
  obtain ⟨ν, joint, ⟨pν, thin⟩, -, thin'⟩ := (((Set.finite_Iic n).eventually_all.2 fun a o => g.joint (c + a - t, c + a - t) (sub_nonneg.2 one) pθ (next o) η (mod_cast pos)).and
    ((eventually_narrow (X := X) k.top.large pθ).and (eventually_narrow (X := X) k.top.large pe))).exists
  obtain ⟨s, σ, den, num, axes⟩ := exists_axes k.top.nef k.top.large.nonneg ⟨pθ, one⟩ (X.isBig_first.smul pν) thin
  obtain ⟨r, pr, share⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 pos) (m * Fintype.card (Fin (d + 1) × s))
  choose! U large takes using fun a o => joint a o σ den
  filter_upwards [g.ties, slow.base, steady, bound, (Set.finite_Iic n).eventually_all.2 large, (Set.finite_Iic n).eventually_all.2 fun a o => s.eventually_all.2 fun z m =>
    takes a o (r := r) (c := z.1) (num z m) (by simpa) (η / Fintype.card (Fin (d + 1) × s)) (ENNReal.div_pos (by positivity) (by finiteness))] with i ties base steady bound large takes x gen j reg k'
  obtain ⟨sum, cv, nn, toric⟩ := toric i
  obtain ⟨y, axes, f, less, comb⟩ := axes cv nn toric
  rw [eq, ← sum] at axes
  let A' := along (along (A i) (φ i).fn) ev
  have exact {D s} (m : s ∈ X.self.secs D) : (φ i).fn (ev s) ∈ X.self.secs D := (φ i).isTwist.exact _ (ev s) (Model.Over.move_mem_sections_of_mem _ m)
  have plain (L) (m : L ∈ insert Γ (Set.range N)) : Climbs (A i) (h i) (ray L · i) := fun _ _ _ _ a b c => (k.all L m).maps a b le_rfl c
  have climbs (L) (m : L ∈ insert Γ (Set.range N)) : Climbs A' (h i) (ray L · i) := fun _ _ _ _ a b c _ v => Submodule.mem_comap.1 (plain L m (exact a) b c v)
  have fin (L) (m : L ∈ insert Γ (Set.range N)) (a : ℝ) : 𝔤 (ray L a i) ⊥ ≠ ∞ := ((k.all L m).lattice i).finite _
  have top := Set.mem_insert Γ (.range N); have bot (k) : N k ∈ insert Γ (Set.range N) := .inr ⟨k, rfl⟩
  have twisted := gen.twist (plain _ top) (plain _ (bot j)) (φ i).isTwist (fin _ top) reg
  have first := gen.trade (K := beyond d K) (c := c) (η := η) (climbs _ top) (climbs _ (bot j)) axes pt.le (fun a => ⟨fin _ top a, fin _ (bot j) a⟩) twisted fun a o => by
    have this (L m) := (Gauge.anti_right _ ((k.all L m).mono (sub_le_self _ pt.le) i)).trans (steady L m a o)
    rw [add_right_comm]; exact ⟨this _ top, this _ (bot j)⟩
  have up : (η : ℝ≥0∞) ≤ Ray.changeCostConstant d (d + 1) * η + η := le_add_self
  have each (L m) := And.intro (climbs L m) <| And.intro (fin L m) fun a (o : a ≤ n) =>
    (Gauge.mono_left _ ((k.all L m).mono (le_add_of_nonneg_right pt.le) i)).trans ((steady L m a (show a ≤ _ by lia)).trans up)
  have second := axes.cross (A := A') (K := beyond d K) (c := c) (t := t) (j := j) (η := Ray.changeCostConstant d (d + 1) * η + η) (b := τ + (τ + 1)) (m := m)
    (G := (ray Γ · i)) (N := fun k => (ray (N k) · i)) (Z := fun a => Z i (c + a - t, c + a - t)) (r := Fintype.card (Fin (d + 1) × s) * r)
    (mem_sections_of_le₂ (thin'.trans (smul_le_smul_of_nonneg_left (k.top.le i) pe.le)) den) pe.le narrow.le (by linarith [(row (show n ≤ _ by lia)).2, slow.pos]) bound
    (le_add_left (by rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul' m.coe_nonneg, ENNReal.ofReal_le_coe]; linarith))
    (Set.forall_mem_insert.2 ⟨each _ top, Set.forall_mem_range.2 (each _ <| bot ·)⟩)
    (fun a o => ⟨(ties _ ⟨by linarith [a.cast_nonneg (α := ℝ)], by linarith [next o]⟩).mono up, (g.le i _).trans (k.top.mono (by dsimp; linarith [(row (show a ≤ _ by lia)).2]) i),
      _, (large a o).trans up, ?_⟩) (fun a p q o => le_add_right (first a p q o)) k'
  · exact fun a p q o => (gen.back (plain _ top) (plain _ (bot k')) (exact <| axes.mem ·)
      (fun a b => (((Commute.mul_left rfl (axes.central a _)).mul_right (axes.central b _).symm).map ev).map _) second a p q o).trans
      ((mul_le_mul_left (le_self_add (b := 1)) _).trans_eq (by unfold twistComparisonConstantCost; push_cast; ring))
  choose b mem sum using comb
  have into (p z) : 𝔤 ((Z i (c + a - t + (1 - θ + θ), c + a - t)).map (A'.y (b p z))) (Z i (c + ↑(a + 1) - t, c + ↑(a + 1) - t)) = 0 := by
    have := next o; have := a.cast_nonneg (α := ℝ); have := low.1
    rw [show c + ↑(a + 1) - t = c + a - t + (1 - θ + θ) by push_cast; ring]
    exact base ⟨by linarith, next o⟩ (by linarith) less.1 (by linarith [less.2]) (next o) _ (mem p z)
  refine ((Within.iSup fun p : Fin (d + 1) × s => ((takes a o _ p.2.2).map (b p.1 p.2)).mono le_rfl (into ..)).mono (iSup_le fun p => ?_) (Gauge.self ..)).imp
    fun _ => .imp_right (·.trans (ENNReal.mul_div_le.trans up))
  rintro _ ⟨v, m, rfl⟩
  rw [← sum, map_sum, LinearMap.sum_apply]
  exact sum_mem fun z _ => Submodule.mem_iSup_of_mem (p, z) ⟨_, ⟨v, m, rfl⟩, (LinearMap.congr_fun (map_mul A'.y ..) v).symm⟩

end FormsAsCovers.Summit.Robustness.Compare
