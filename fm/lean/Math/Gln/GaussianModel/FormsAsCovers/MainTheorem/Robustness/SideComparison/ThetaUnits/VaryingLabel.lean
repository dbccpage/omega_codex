import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.Defs

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Topology Diagonal Far.Halves.Kept
open Set hiding seq
open Filter hiding seq
open Grand.Variety (emb late)
open FormsAsCovers.Blur.ModuleRanks (Setup sections)
open Robustness.Bridge.Terms (seq good)
open scoped ENNReal Pointwise
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {P P' I M : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {c : Setup L n} [Variety.Consts (Op (Blur.True.ground c.𝓖).k.lin) X'.self.Fn] {flag : Bool} {Z : Robustness.Bridge.Widths X' flag} {Q : ℕ → P' → ℝ}
  {f : c.M.X.F →ₒ X'.self.Fn} {F : Op (Sht (matrices L) n) →ₒ X.F} {r t e e₀ η : ℚ} {ε : ℝ} {δ : ℝ≥0∞}

local notation "𝕊" => Op (Sht (matrices L) n)
local notation "𝔽" => X'.self.Fn
local notation "𝐥" => Robustness.Bridge.Terms.lim f
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

abbrev onShtukas (g : c.𝔾) : 𝕊 →ₒ 𝕊 := OpHom.ofFEmb (Sht.act _ g.1)

theorem emb_onShtukas (g : c.𝔾) (a : 𝕊) : emb 𝕊 c.M.X.F (onShtukas g a) = c.M.acts.hom g (emb 𝕊 c.M.X.F a) := (c.M.hom_emb g a).symm

variable (c F) in
def fresh (T : Set Site) : Set 𝕊 := {a | (∃ b, emb (Op (Blur.True.ground c.𝓖).k.lin) 𝕊 b = a) ∧ F a ∈ range (emb X.k X.F) ∧ Lies Tᶜ a}

variable (holds : Z.Holds f c.M.X.tower Q) (const : ∀ a, F a ∈ range (emb X.k X.F) → f (emb _ c.M.X.F a) ∈ X'.self.secs 0)
include holds const

set_option maxHeartbeats 1600000 in
theorem exists_shares (g : c.𝔾) {S : Set 𝕊} {T : Set Site} (fin : S.Finite) (count : T.Countable) (narrow : e ∈ Ioc 0 e₀) (le : η ≤ e) (lt : η < ε)
    (joint : ∀ T : Set Site, T.Countable → ∃ σ ∈ (sections c.R).sec e, IsUnit σ ∧ Lies Tᶜ σ ∧ ∃ y : c.R, ‖y‖ ≤ η ∧
      ∀ a ∈ S, ∃ q ∈ (sections c.R).sec (t - r + e), y ∣ Robustness.origin c (t - r) * fam c a * σ - q) :
    ∃ T₀ : Set Site, T₀.Countable ∧ T ⊆ T₀ᶜ ∧ ∃ w w' : ℕ → 𝔽, (∀ᶠ j in late, ‖w j‖ ≤ ε ∧ ‖w' j‖ ≤ ε) ∧ ∀ a ∈ AddSubmonoid.closure (S * fresh c F T₀),
      ∀ ⦃𝓐⦄ ⦃l : Filter I⦄ ⦃A : I → Native X⦄ ⦃φ term U W⦄, HasRatios (A := A) Z Q f g 𝓐 e₀ l φ term δ (t - r) U W → (∃ x ∈ 𝓐, ‖a - x‖ ≤ e₀) → ∀ᶠ i in l,
        𝔤 ((centred f g φ r U i).map (φ i (f (c.M.acts.hom g (emb 𝕊 _ a)), f (emb 𝕊 _ a)))) (centred f g φ t W i ⊔ (φ i (w' (term i), w (term i))).range) ≤ δ := by
  have := fin.fintype
  obtain ⟨V, cV, on⟩ := exists_sites fin.countable
  obtain ⟨σ, den, unit, off, y, small, clears⟩ := joint _ (count.union cV)
  have few := small.trans_lt lt
  let γ := UltraPower.map late (c.M.acts.hom g)
  have moved {e s} (m : s ∈ (sections c.R).sec e) : γ s ∈ (sections c.R).sec e := (c.act_mem g).2 m
  obtain ⟨s, ms, ls, os⟩ := exists_terms_off holds den off (count.union cV)
  obtain ⟨s', ms', ls', os'⟩ := exists_terms_off holds (moved den) ((OpHom.lies_iff _).2 off) (count.union cV)
  obtain ⟨T₀, out, c₀, lies⟩ := (lies_prod.2 ⟨os, os'⟩ : Lies _ (seq f s, seq f s')).exists_countable
  choose q num dvd using fun a : S => clears a a.2
  choose u mu lu using (holds.exists_good <| num ·)
  choose u' mu' lu' using (holds.exists_good <| moved <| num ·)
  let err (x : c.M.X.F) (s u) : ℕ → 𝔽 := (fun _ => f x) * seq f s - seq f u
  have mk (x s u) : .mk late (err x s u) = UltraPower.map late f (UltraPower.diag late x * 𝐥 s - 𝐥 u) := by
    simp only [err, map_sub, map_mul, Robustness.Bridge.Terms.mk_seq, UltraPower.map_diag]; rfl
  have diag (a : 𝕊) : UltraPower.diag late (letter (c := c) (t - r) a) = Robustness.origin c (t - r) * fam c a := map_mul ..
  obtain ⟨w, dw, nw⟩ := exists_divisors (z := fun a : S => err (letter (t - r) a) s (u a)) (fun a => by rw [mk, diag, ls, lu]; exact map_dvd _ (dvd a))
    (((UltraPower.map late f).rank_map y).trans_lt few)
  obtain ⟨w', dw', nw'⟩ := exists_divisors (z := fun a : S => err (c.M.acts.hom g (letter (t - r) a)) s' (u' a)) (fun a => by
    rw [mk, ← UltraPower.map_diag, diag, ls', lu', ← map_mul, ← map_sub]; exact map_dvd (UltraPower.map late f) (map_dvd γ (dvd a)))
    ((((UltraPower.map late f).comp γ).rank_map y).trans_lt few)
  refine ⟨T₀, c₀, fun _ m i => out i (.inl m), w, w', nw.and nw', fun a m 𝓐 l A φ term U W h close => ?_⟩
  obtain ⟨comm, v, mv, v', mv', eq, near, terms⟩ : Commute σ (fam c a) ∧ ∃ v ∈ (good Z Q f).sec (t - r + e), ∃ v' ∈ (good Z Q f).sec (t - r + e), 𝐥 v' = γ (𝐥 v) ∧
      y ∣ Robustness.origin c (t - r) * fam c a * σ - 𝐥 v ∧ ∀ n, w n ∣ err (letter (t - r) a) s v n ∧ w' n ∣ err (c.M.acts.hom g (letter (t - r) a)) s' v' n := by
    clear close
    induction m using AddSubmonoid.closure_induction with
    | zero => exact ⟨by simp, 0, zero_mem _, 0, zero_mem _, by simp [err, letter]⟩
    | add a b _ _ h k =>
      obtain ⟨⟨ca, u, i, u', i', e, p, h⟩, cb, v, j, v', j', e', q, k⟩ := And.intro h k
      refine ⟨map_add (fam c) a b ▸ ca.add_right cb, _, add_mem i j, _, add_mem i' j', by simp only [map_add, e, e'], ?_, fun n => ?_⟩
      · simpa only [map_add, mul_add, add_mul, add_sub_add_comm] using p.add q
      simpa only [err, letter, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, map_add, mul_add, add_mul, add_sub_add_comm] using And.intro ((h n).1.add (k n).1) ((h n).2.add (k n).2)
    | mem _ m =>
    obtain ⟨a, i, _, ⟨⟨b, rfl⟩, ground, fresh⟩, rfl⟩ := m
    lift a to S using i
    let κ := emb 𝕊 c.M.X.F (emb _ 𝕊 b)
    have fix : c.M.acts.hom g κ = κ := by rw [show κ = _ from c.M.adjoins.tower b, c.M.acts.const]
    let K : Robustness.Bridge.Terms f := ⟨(fun _ => f κ, fam c (emb _ 𝕊 b)), (UltraPower.map_diag ..).symm⟩
    have mem : K ∈ (good Z Q f).sec 0 := ⟨fam_const c b, fun _ _ _ _ _ _ _ _ ℓ _ _ L t => bot_unique (Robustness.Bridge.ultralimit_le (.of_forall fun q =>
      ((ℓ q).eq_zero (Submodule.map_le_iff_le_comap.2 fun ξ m => by simpa only [zero_add] using! L.maps (const _ ground) ξ m)).le))⟩
    have commute {z : ℕ → 𝔽} (l : Lies T₀ z) (n) : Commute (z n) (f κ) := ((l.apply n).apart ((OpHom.lies_iff _).2 ((OpHom.lies_iff _).2 fresh)) disjoint_compl_right).commute
    have comm : Commute σ (fam c (emb _ 𝕊 b)) := .of_map (UltraPower.map late f).injective <| by
      rw [← ls, ← Robustness.Bridge.Terms.mk_seq, ← show _ = UltraPower.map late f (fam c (emb _ 𝕊 b)) from Robustness.Bridge.Terms.mk_seq f K]
      exact Commute.map (funext (commute (lies_prod.1 lies).1)) _
    dsimp only
    refine ⟨map_mul (fam c) .. ▸ (off.apart ((OpHom.lies_iff _).2 (on a a.2)) (disjoint_compl_left.mono_right subset_union_right)).commute.mul_right comm,
      u a * K, add_zero (t - r + e) ▸ (good Z Q f).mul_mem (mu a) mem, u' a * K, add_zero (t - r + e) ▸ (good Z Q f).mul_mem (mu' a) mem, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
    · rw [map_mul, map_mul, map_mul, lu, lu']; exact congrArg _ ((UltraPower.map_diag ..).trans (congrArg _ fix)).symm
    · rw [map_mul, map_mul, lu, ← mul_assoc, comm.symm.right_comm]; exact ((dvd a).mul_right _).trans (dvd_of_eq (sub_mul ..))
    · refine ((dw a n).mul_right (f κ)).trans (dvd_of_eq ((sub_mul ..).trans (congrArg (· - _) (((commute (lies_prod.1 lies).1 n).right_comm _).trans ?_))))
      simp only [letter, κ, Pi.mul_apply, map_mul, mul_assoc]
    refine ((dw' a n).mul_right (f κ)).trans (dvd_of_eq ((sub_mul ..).trans (congrArg (· - _) (((commute (lies_prod.1 lies).2 n).right_comm _).trans ?_))))
    rw [← fix]; simp only [letter, κ, Pi.mul_apply, map_mul, mul_assoc]
  filter_upwards [h e narrow a close s ms s' ms' v mv v' mv' (ls ▸ near.elim fun _ e => (congrArg _ e).trans_le ((rank_mul_le_left ..).trans (small.trans (Rat.cast_le.2 le))))
    (ls ▸ unit) (ls ▸ comm) (ls ▸ ls') eq] with i h
  refine le_trans (le_trans (QuaternionForms.Gauge.mono _ (le_of_eq ?_) ?_) (QuaternionForms.Gauge.map_le _ (φ i (f (c.M.acts.hom g (letter (-t) 1)), f (letter (-t) 1))) ..)) h
  · have : emb 𝕊 c.M.X.F a * letter (-r) 1 = letter (-t) 1 * letter (t - r) a := by
      simp only [letter, map_one, mul_one, ← mul_assoc, ← AddChar.map_add_eq_mul, ← add_smul, neg_add_eq_sub, sub_sub_cancel_left]
      exact (Apart.of_fixed (c.M.scalar _).2).commute.symm
    simp only [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, Prod.mk_mul_mk, this]
  rw [Submodule.map_sup, ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← map_mul]
  have central (p : c.M.X.F →ₒ 𝔽) {w b} (h : w ∣ b) : w ∣ p (letter (-t) 1) * b :=
    (h.mul_right _).trans (dvd_of_eq (Apart.of_fixed fun g => by simp only [letter, map_one, mul_one, ← map_smul p, (c.M.scalar _).2 g]).commute.symm)
  obtain ⟨_, e⟩ := (prod_dvd_iff (x := (w' (term i), w (term i))) (y := (_, _))).2 ⟨central (f.comp (c.M.acts.hom g)) (terms (term i)).2, central f (terms (term i)).1⟩
  exact sup_le_sup_left ((congrArg (fun a => (φ i a).range) e).trans_le (map_mul (φ i) .. ▸ LinearMap.range_comp_le_range ..)) _

omit holds const

def IsClose (o : c.V) (e D : ℚ) (g : c.𝔾) : Prop := ∃ v w o' : c.V, c.M.acts.hom g (c.M.x (D • o)) = c.M.x o' ∧ D • c.γ 0 + v = o' + w ∧
  power c v ∈ (sections c.R).sec e ∧ power c w ∈ (sections c.R).sec e

theorem isUnit_power (v) : IsUnit (power c v) := (c.M.x.val_isUnit v).map _

theorem IsClose.joint {o D g S} (h : IsClose (c := c) o e D g) (joint : IsJoint c η D S o) (T : Set Site) (count : T.Countable) : ∃ σ ∈ (sections c.R).sec (η + e),
    IsUnit σ ∧ Lies Tᶜ σ ∧ ∃ y : c.R, ‖y‖ ≤ η ∧ ∀ a ∈ onShtukas g '' S, ∃ q ∈ (sections c.R).sec (D + (η + e)), y ∣ Robustness.origin c D * fam c a * σ - q := by
  obtain ⟨⟨v, w, o', act, sum, mv, mw⟩, σ, den, unit, off, y, small, clears⟩ := And.intro h (joint.2 T count)
  let γ := UltraPower.map late (c.M.acts.hom g)
  have moved {e s} (m : s ∈ (sections c.R).sec e) : γ s ∈ (sections c.R).sec e := (c.act_mem g).2 m
  refine ⟨_, (sections c.R).mul_mem (moved den) mv, (unit.map γ).mul (isUnit_power v), (lying c.R _).mul_mem ((OpHom.lies_iff _).2 off) (Lies.of_fixed (smul_power c · _)),
    γ y, (γ.rank_map y).trans_le small, forall_mem_image.2 fun a m => ?_⟩
  obtain ⟨q, num, dvd⟩ := clears a m
  refine ⟨_, add_assoc D η e ▸ (sections c.R).mul_mem (moved num) mw, ((map_dvd γ dvd).mul_right (power c w)).trans (dvd_of_eq ?_)⟩
  have pass (u v) (a b : c.R) : power c u * a * (b * power c v) = power c (u + v) * (a * b) := by
    simpa only [mul_one, mul_assoc] using power_mul c u v (a * b) 1
  rw [map_sub, sub_mul, map_mul, map_mul, show γ (power c (D • o)) = power c o' from (UltraPower.map_diag ..).trans (congrArg _ act),
    show γ (fam c a) = fam c (onShtukas g a) from (UltraPower.map_diag ..).trans (congrArg _ (c.M.hom_emb g a)), mul_assoc _ (γ σ), pass, ← sum, ← pass]
  rfl

include holds const in
set_option maxHeartbeats 800000 in
theorem follows {𝒱 : Filter M} {l : Filter I} {A : M × I → Native X} {φ : ∀ i, 𝔽 × 𝔽 →+* Module.End (A i).R (A i).N} {U W : ∀ i, (A i).Sub} {g : M → c.𝔾} {𝓐 : M → Finset 𝕊} {term o}
    (h : ∀ᶠ m in 𝒱, HasRatios Z Q f (g m) (𝓐 m) e₀ l (A := (A ⟨m, ·⟩)) (φ ⟨m, ·⟩) term δ (t - r) (U ⟨m, ·⟩) (W ⟨m, ·⟩)) (pos : 0 < e₀) (runs : Tendsto term l late)
    (close : ∀ᶠ m in 𝒱, IsClose o (e₀ / 2) (t - r) (g m)⁻¹) (near : ∀ a, ∀ᶠ m in 𝒱, ∃ x ∈ 𝓐 m, ‖onShtukas (g m)⁻¹ a - x‖ ≤ e₀)
    (below : range (emb X.k X.F) ⊆ range (F <| emb (Op (Blur.True.ground c.𝓖).k.lin) 𝕊 ·)) {p : c.𝔾 → X.self.Fn →ₒ 𝔽} {p' : X.self.Fn →ₒ 𝔽}
    (onto : ∀ g, Function.Surjective (p g)) (onto' : Function.Surjective p') (acts : ∀ i s, (A i).y s = φ i (p' s, p (g i.1) s))
    (same : ∀ g a, p' (X.self.embed (F a)) = f (emb 𝕊 c.M.X.F a) ∧ p g (X.self.embed (F a)) = f (c.M.acts.hom g⁻¹ (emb 𝕊 c.M.X.F a))) :
    Follows c F (𝒱.curry l) A δ (t - r) (fun i => centred f (g i.1) φ r U i) (fun i => centred f (g i.1) φ t W i) o := fun ε z => by
  obtain ⟨ρ, ρ0, half⟩ := exists_rat_btwn (half_pos z)
  filter_upwards [Ioo_mem_nhdsGT (Rat.cast_pos.1 ρ0), Ioo_mem_nhdsGT (half_pos pos)] with η small narrow S joint T count
  choose! T₀ few off w w' size bound using fun γ (k : IsClose o (e₀ / 2) (t - r) γ⁻¹) => exists_shares (I := I) (δ := δ) (e₀ := e₀) holds const γ (joint.1.image _) count
    ⟨add_pos small.1 (half_pos pos), by linarith [narrow.2]⟩ (le_add_of_nonneg_right (half_pos pos).le) ((Rat.cast_lt.2 small.2).trans half) (k.joint joint)
  choose v right using fun γ j => onto γ (w γ j)
  choose v' left using fun γ j => onto' (w' γ j)
  choose x first second le using fun γ j => exists_share X (v' γ j) (v γ j)
  refine ⟨⋃ (γ) (_ : IsClose o (e₀ / 2) (t - r) γ⁻¹), T₀ γ, countable_iUnion fun γ => countable_iUnion (few γ), fun s m k => let ⟨γ, a, b⟩ := mem_iUnion₂.1 k; off γ a m b,
    fun i => x (g i.1) (term i.2), (countable_range x.uncurry).mono (range_comp_subset_range (fun i : M × I => (g i.1, term i.2)) x.uncurry),
    eventually_curry_iff.2 (close.mono fun m k => (runs.eventually (size _ k)).mono fun i h => ?_), fun b sum => ?_⟩
  · rw [← left, ← right, OpHom.rank_map, OpHom.rank_map] at h; exact (le ..).trans (by linarith [h.1, h.2])
  obtain ⟨a, rfl, mem⟩ : ∃ a, F a = b ∧ ∀ γ, IsClose o (e₀ / 2) (t - r) γ⁻¹ → onShtukas γ⁻¹ a ∈ AddSubmonoid.closure (onShtukas γ⁻¹ '' S * fresh c F (T₀ γ)) := by
    induction sum using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, map_zero F, fun _ _ => by rw [map_zero]; exact zero_mem _⟩
    | add _ _ _ _ h' k' =>
      obtain ⟨⟨a, rfl, h⟩, b, rfl, k⟩ := And.intro h' k'
      exact ⟨a + b, map_add .., fun γ m => by rw [map_add]; exact add_mem (h γ m) (k γ m)⟩
    | mem _ m =>
    obtain ⟨_, ⟨a, i, rfl⟩, _, ⟨k, lies, rfl⟩, rfl⟩ := m
    obtain ⟨b, eq : F _ = _⟩ := below ⟨k, rfl⟩
    refine ⟨a * emb _ 𝕊 b, by rw [map_mul, eq], fun γ m => AddSubmonoid.subset_closure ⟨_, ⟨a, i, rfl⟩, _, ⟨⟨b, rfl⟩, ⟨k, eq.symm⟩,
      (OpHom.lies_iff F).1 (eq ▸ (OpHom.lies_iff _).2 (Lies.mono lies (compl_subset_compl.2 (subset_iUnion₂_of_subset γ m le_rfl))))⟩, ?_⟩⟩
    rw [map_mul]
    exact congrArg _ ((emb 𝕊 c.M.X.F).injective (by rw [emb_onShtukas, c.M.adjoins.tower b, c.M.acts.const]))
  refine eventually_curry_iff.2 ?_
  filter_upwards [h, close, near a] with m h close near
  filter_upwards [bound _ close _ (mem _ close) h near] with i k
  rw [emb_onShtukas, ← c.M.acts.mul, mul_inv_cancel, c.M.acts.one] at k
  rw [acts, acts, (same (g m) a).1, (same _ a).2]
  obtain ⟨_, e⟩ := (prod_dvd_iff (x := (p' (x (g m) (term i)), p (g m) (x (g m) (term i)))) (y := (w' (g m) (term i), w (g m) (term i)))).2
    ⟨left .. ▸ map_dvd p' (first ..), right .. ▸ map_dvd (p _) (second ..)⟩
  exact (QuaternionForms.Gauge.anti_right _ (sup_le_sup_left ((congrArg (fun a => (φ (m, i) a).range) e).trans_le (map_mul (φ (m, i)) .. ▸ LinearMap.range_comp_le_range ..)) _)).trans k

end FormsAsCovers.Summit.Robustness.Join
