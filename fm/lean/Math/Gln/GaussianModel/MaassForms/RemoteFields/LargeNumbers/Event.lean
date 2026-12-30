import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Grading
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Pairings
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Existence.Flags.Basic
import Gln.GaussianModel.Foundations.Sites.Binomial
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction

noncomputable section
namespace Maass.Remote.Good
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Filter Topology Set
variable {L M : Lin} [Tensor L] [Tensor M] [Complete M] {P : Spins} {d e : ℕ} {ρ : RankOneConstantFlag M} {Z W : L.Sub Unit} {s ε η : ℝ}

def chance (P : Spins) (φ : Point L M) (ρ : RankOneConstantFlag M) (d : ℕ) (Z : L.Sub Unit) : ℝ := (P.statePower ρ d).meanOn (φ Z)

theorem chance_mem (h : IsState (P.sites {0}) ρ) (φ : Point L M) (d Z) : chance P φ ρ d Z ∈ Icc 0 1 := by
  have x := P.isState_statePower h d
  have l {X Y : M.Sub Unit} (l : X ≤ Y) := Shadow.le_meanOn_sub (y := P.statePower ρ d) (s := 0) l (by simp [IsWeight.eq_top x.bounded])
  exact ⟨by simpa [chance] using l (bot_le (a := φ Z)), by simpa [chance, x.mean] using l (le_top (a := φ Z))⟩

theorem exists_next {F : ℕ → L.Sub Unit} (f : ∀ k, On (P.sites (Ici e))ᶜ (F k)) (z : On (P.sites (Ici d))ᶜ Z) :
    ∃ Z', On (P.sites (Ici (e + d)))ᶜ Z' ∧ ∀ {M : Lin} [Tensor M] [Complete M] (φ : Point L M) {ρ}, IsState (P.sites {0}) ρ →
      ∀ {k l}, F k ≤ F l → chance P φ ρ (e + d) (F k ⊔ F l ⊓ Z') =
        chance P φ ρ e (F k) + (chance P φ ρ e (F l) - chance P φ ρ e (F k)) * chance P φ ρ d Z := by
  obtain ⟨τ, hτ, fix⟩ : ∃ τ : Equiv.Perm ℕ, (∀ n < d, τ n = e + n) ∧ ∀ n, τ n < d + e ↔ n < d + e :=
    ⟨Spins.ofFin (finAddFlip.trans (finCongr (add_comm e d))), fun n l => by
      rw [Spins.ofFin_of_lt _ (by omega)]; simp [finAddFlip_apply_mk_left l], fun _ => Spins.ofFin_lt _⟩
  obtain ⟨T, l, c, o⟩ := On.exists_countable_family f
  have dj : Disjoint (P.sites (Ici e)) (T ∪ P.sites (Iio e)) := .union_right (disjoint_compl_right.mono_right l) (P.disjoint_sites (by grind))
  obtain ⟨g, keep, off⟩ := Site.exists_move_off (P.countable_sites _) (exists_on (perm (P.move τ) Z)).choose_spec.1
    (c.union (P.countable_sites _)) dj
  have oZ : On (T ∪ P.sites (Iio e))ᶜ (perm g (perm (P.move τ) Z)) := On.compl (On.image (exists_on _).choose_spec.2 g) off
  refine ⟨perm g (perm (P.move τ) Z), ?_, fun {M} _ _ φ ρ h k l le => ?_⟩
  · have := On.image (P.off_move («π» := τ) (B := Ici (e + d)) z (by grind)) g
    rwa [g.image_compl, Site.image_of_fix fun s m => keep s (P.sites_mono (by grind) m)] at this
  have x := P.isState_statePower h
  have oy t := P.on_move («π» := τ) (B := Ici e) ((x d).on t) (by grind)
  have y : IsState (T ∪ P.sites (Iio e))ᶜ (img (perm (P.move τ)) (P.statePower ρ d)) :=
    ⟨fun t => On.compl (oy t) dj.symm, IsWeight.map (x d).bounded _, ((Map.isEmb_ofEmb _).mean _).trans (x d).mean⟩
  have y' : IsState (T ∪ P.sites (Iio e)) (P.statePower ρ e) := ⟨fun t => On.inr ((x e).on t), (x e).bounded, (x e).mean⟩
  have oF k : On (T ∪ P.sites (Iio e)) (F k) := On.inl (o k)
  have q : (img (perm (P.move τ)) (P.statePower ρ d)).meanOn (φ (perm g (perm (P.move τ) Z))) = chance P φ ρ d Z := by
    rw [φ.map_perm, φ.map_perm]; exact (Shadow.meanOn_perm oy keep _).trans ((Map.isEmb_ofEmb _).meanOn ..)
  have old := pair_times_left (x e).bounded y (Shadow.lawSupportedIn_ind _) y'.on ((isLat_class (On _)).ind (φ.on (oF k)))
  have value := φ.map_sup_inf_pow (On.indep_compl (oF l) oZ) (On.indep_compl (oF k) oZ) le
  have grid := Symmetry.meanOn_layer y' y (φ.on (oF k)) (φ.on (oF l)) (φ.on oZ) (φ.mono le)
  simp only [pair_ind, Lin.Sub.pow_unit] at old value
  rw [q, old, ← value, ← P.statePower_add h hτ] at grid
  exact eq_add_of_sub_eq' grid

theorem exists_counts (w : On (P.sites (Ici e))ᶜ W) (z : On (P.sites (Ici d))ᶜ Z) (r : ℕ) :
    ∃ (N : ℕ) (F : ℕ → L.Sub Unit), Antitone F ∧ (∀ k, On (P.sites (Ici N))ᶜ (F k)) ∧
      ∀ {M : Lin} [Tensor M] [Complete M] (φ : Point L M) {ρ}, IsState (P.sites {0}) ρ →
        ∀ k, chance P φ ρ N (F k) = chance P φ ρ e W * binTail (chance P φ ρ d Z) r k := by
  induction r with
  | zero =>
    refine ⟨e, fun k => if k = 0 then W else ⊥, antitone_nat_of_succ_le (by simp), fun k => ?_, fun φ ρ _ k => ?_⟩ <;> cases k <;> simp [chance, w]
  | succ r ih =>
    obtain ⟨N, F, anti, f, H⟩ := ih
    obtain ⟨Z', z', H'⟩ := exists_next f z
    refine ⟨N + d, fun k => F k ⊔ F (k - 1) ⊓ Z', fun k l h => sup_le_sup (anti h) (inf_le_inf_right _ (anti (by omega))),
      fun k => Class.sup _ (P.off_mono (f _)) (Class.inf _ (P.off_mono (f _)) z'), fun φ ρ h k => ?_⟩
    rw [H' φ h (anti (k.sub_le 1)), H φ h, H φ h]
    cases k; · simp
    rw [binTail_succ, Nat.add_sub_cancel]; ring

variable {α : Type} {Z : α → L.Sub Unit}

theorem exists_all (z : ∀ a, On (P.sites (Ici d))ᶜ (Z a)) (r : ℕ) (k : α → ℕ) (A : Finset α) :
    ∃ (N : ℕ) (W : L.Sub Unit), On (P.sites (Ici N))ᶜ W ∧ ∀ {M : Lin} [Tensor M] [Complete M] (φ : Point L M) {ρ}, IsState (P.sites {0}) ρ →
      chance P φ ρ N W = ∏ a ∈ A, binTail (chance P φ ρ d (Z a)) r (k a) := by
  induction A using Finset.cons_induction with
  | empty => exact ⟨0, ⊤, by simp, by simp [chance]⟩
  | cons a A _ ih =>
    obtain ⟨e, W, w, H⟩ := ih
    obtain ⟨N, F, -, f, H'⟩ := exists_counts w (z a) r
    exact ⟨N, F (k a), f _, fun φ ρ h => by rw [H' φ h, H φ h, Finset.prod_cons, mul_comm]⟩

theorem exists_thresholds [Fintype α] (q : α → ℝ) (e0 : 0 < ε) (h0 : 0 < η) : ∃ (r : ℕ) (k : α → ℕ), ∀ p : α → ℝ, (∀ a, p a ∈ Icc 0 1) →
    ((∀ a, q a ≤ p a) → 1 / 2 < ∏ a, binTail (p a) r (k a)) ∧ (η ≤ ∏ a, binTail (p a) r (k a) → ∀ a, q a - ε ≤ p a) := by
  classical
  have t := tendsto_hoeffding (half_pos e0)
  obtain ⟨r, small, one, big⟩ := ((t.eventually_lt_const h0).and ((t.eventually_le_const one_pos).and
    (((t.const_sub 1).pow (Fintype.card α)).eventually_const_lt (u := 1 / 2) (by norm_num)))).exists
  have r0 := r.cast_nonneg (α := ℝ)
  refine ⟨r, fun a => ⌈(q a - ε / 2) * r⌉₊, fun p m => ⟨fun l => big.trans_le ?_, fun l a => ?_⟩⟩
  · rw [← Finset.card_univ, ← Finset.prod_const]; gcongr with a
    obtain n | n := le_total ((q a - ε / 2) * r) 0
    · simp [Nat.ceil_eq_zero.2 n, Real.exp_nonneg]
    exact sub_le_comm.1 (one_sub_binTail_hoeffding (m a).1 (m a).2 (half_pos e0).le (by nlinarith [Nat.ceil_lt_add_one n, l a]))
  by_contra! n
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)] at l
  refine small.not_ge (l.trans ((mul_le_of_le_one_right (binTail_nonneg (m a).1 (m a).2 ..) ?_).trans ?_))
  · exact Finset.prod_le_one₀ (fun a _ => binTail_nonneg (m a).1 (m a).2 ..) fun a _ => binTail_le_one (m a).1 (m a).2 ..
  · exact binTail_hoeffding (m a).1 (m a).2 (half_pos e0).le (le_trans (by nlinarith) (Nat.le_ceil _))

theorem statePower_smul (h : IsWeight ρ) (s0 : 0 < s) (d) : P.statePower (s • ρ) d = s ^ d • P.statePower ρ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [P.statePower_succ, ih, img, Flag.map_smul]
    exact Existence.Flags.smul_times_smul (P.isWeight_statePower h d) (h.map _) (pow_pos s0 d) s0

theorem statePower_ind (Y : M.Sub Unit) (d) : P.statePower (ind Y) d = ind (P.power Y d) := by
  induction d with
  | zero => ext1 t; simp only [P.statePower_zero, P.power_zero, ind_apply, const_apply]; grind
  | succ d ih =>
    rw [P.statePower_succ, ih, img, map_ind, P.power_succ]; ext1 t
    obtain l | l := le_or_gt t 0
    · rw [((IsWeight.ind _).times (.ind _)).eq_top l, (IsWeight.ind _).eq_top l]
    rw [times_ind_apply (.ind _) _ l]; simp only [ind_apply, l.not_ge, ite_false]; split <;> simp

theorem exists_event [Finite α] (z : ∀ a, On (P.sites (Ici d))ᶜ (Z a)) (θ : α → ℝ) (s0 : 0 < s) (e0 : 0 < ε) (h0 : 0 < η) :
    ∃ (N : ℕ) (W : L.Sub Unit), On (P.sites (Ici N))ᶜ W ∧
      ∀ {M : Lin} [Tensor M] [Complete M] (φ : Point L M) {ρ : RankOneConstantFlag M}, IsWeight ρ → (∀ t, On (P.sites {0}) (ρ t)) → ρ.mean = s →
        ((∀ a, θ a ≤ chance P φ ρ d (Z a)) → s ^ N / 2 < chance P φ ρ N W) ∧
          (η * s ^ N ≤ chance P φ ρ N W → ∀ a, θ a - ε ≤ chance P φ ρ d (Z a)) := by
  have := Fintype.ofFinite α
  obtain ⟨r, k, law⟩ := exists_thresholds (fun a => θ a / s ^ d) (div_pos e0 (pow_pos s0 d)) h0
  obtain ⟨N, W, w, H⟩ := exists_all z r k .univ
  refine ⟨N, W, w, fun φ ρ h o m => ?_⟩
  have st : IsState (P.sites {0}) (s⁻¹ • ρ) :=
    ⟨In.smul o (isLat_class (On _)) _, h.smul _, by rw [mean_smul _ (by positivity), m, inv_mul_cancel₀ s0.ne']⟩
  have scale d Z : chance P φ (s⁻¹ • ρ) d Z = chance P φ ρ d Z / s ^ d := by
    rw [chance, statePower_smul h (by positivity), ← pair_ind, pair_smul_left _ _ (by positivity), pair_ind, inv_pow, inv_mul_eq_div, chance]
  have := law _ fun a => chance_mem st φ d (Z a)
  rw [← H φ st] at this
  simpa only [scale, ← sub_div, div_le_div_iff_of_pos_right (pow_pos s0 d), lt_div_iff₀ (pow_pos s0 N), le_div_iff₀ (pow_pos s0 N),
    one_div_mul_eq_div] using this

end Maass.Remote.Good
