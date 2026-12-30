import Gln.GaussianModel.MaassForms.Variety.Volume.Bogomolov
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture

namespace Maass.Varieties.Volume
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X : ∀ n, Sys (Ω n)} {ξ : 𝓕.Cl} {a : ι → ℝ} {ε η v v' Λ : ℝ} {l : List ι} {α : Type} {J : Finset α} {c L : α → ℝ}

theorem tendsto_mul_nhdsGT (p : 0 < v) : Tendsto (v * ·) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa using TendstoNhdsWithinIoi.const_mul (c := 0) p tendsto_id

theorem hasVolume_unique (h : 𝓕.HasVolume X v) (h' : 𝓕.HasVolume X v') : v = v' := eq_of_forall_dist_le fun ε e => by
  have p : 0 ≤ max (max v v') 0 := le_max_right ..
  obtain ⟨η, h, h'⟩ := ((h _ p _ (half_pos e)).and (h' _ p _ (half_pos e))).exists
  obtain ⟨m, h, h'⟩ := (h.and h').exists
  rw [min_eq_left (by simp), abs_le] at h h'
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem term_hull_mem (x : 𝓕.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).hull (X n) (fun i => a i * 𝓕.unit n)
    (Λ * 𝓕.unit n ^ Fintype.card ι) / 𝓕.unit n ^ Fintype.card ι ∈ Set.Icc 0 Λ := Eventually.mono x fun n o => by
  have u := pow_pos (𝓕.unit_pos n) (Fintype.card ι)
  rw [Set.mem_Icc, le_div_iff₀ u, div_le_iff₀ u, zero_mul, ← Set.mem_Icc, Metric.mem_of_closed' isClosed_Icc]
  intro ε e
  obtain ⟨V, κ, b, k, h⟩ := (𝓕.term n).exists_pad {(X n, Λ * 𝓕.unit n ^ Fintype.card ι)} (fun i => mul_pos (p i) (𝓕.unit_pos n)) (half_pos e)
  exact ⟨_, ⟨div_nonneg (Sys.hull_nonneg (by positivity)) k.le, (div_le_iff₀ k).2 (((Sys.Over.prod fun i _ => b.over i).mul o).hull_le (by positivity))⟩,
    (abs_sub_comm ..).trans_lt ((h _ (Finset.mem_singleton_self _) o (by positivity)).trans_lt (half_lt_self e))⟩

theorem tendsto_term_hull (x : 𝓕.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : Tendsto (fun n => (𝓕.term n).hull (X n) (fun i => a i * 𝓕.unit n)
    (Λ * 𝓕.unit n ^ Fintype.card ι) / 𝓕.unit n ^ Fintype.card ι) 𝓕.𝒰 (𝓝 (𝓕.hullAt X a Λ)) := 𝓕.tendsto_lim (term_hull_mem x p l)

theorem price_hullAt_le_parameter (x : 𝓕.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : 𝓕.hullAt X a Λ ≤ Λ := (𝓕.lim_mem (term_hull_mem x p l)).2

theorem exists_fraction (x : 𝓕.Rational X) (p : 0 ≤ v) (le : v ≤ 1) : ∃ Y, 𝓕.Rational Y ∧ 𝓕.cls Y = v • 𝓕.cls X ∧ ∀ i, 𝓕.deg Y i = v * 𝓕.deg X i := by
  have y : ∀ j, 𝓕.Rational (![X, 1] j) := by simp [x]
  obtain ⟨Y, h⟩ := Filter.skolem.1 ((eventually_all.2 fun j => (y j).over).mono fun n o =>
    Sys.exists_isMix (p := ![v, 1 - v]) (𝓕.term n).packings (fun j => (o j).pos) (by simp [p, le]) (by simp))
  have r := Rational.mix y h tendsto_const_nhds
  exact ⟨Y, r.1, by simpa using cls_mix y h tendsto_const_nhds, by simpa using r.2⟩

theorem le_hullAt_pow (x : 𝓕.Over X) (p : 0 < η) (l : 0 ≤ Λ) (h : ∀ᶠ k in 𝓕.slow, v < (𝓕.scale k).hull (fun n => X n ^ k n) Λ) :
    ∀ᶠ m : ℕ in atTop, v ≤ 𝓕.hullAt (X ^ m) (fun _ => η * m) (Λ * m ^ Fintype.card ι) / m ^ Fintype.card ι := by
  have := eventually_of_slow (𝒰 := 𝓕.𝒰) (p := fun m n => v ≤ (𝓕.term n).hull (X n ^ m) (fun _ => η * m * 𝓕.unit n)
      (Λ * m ^ Fintype.card ι * 𝓕.unit n ^ Fintype.card ι) / 𝓕.unit n ^ Fintype.card ι / m ^ Fintype.card ι) <| by
    filter_upwards [h, slow_pos] with k h k0
    filter_upwards [(tendsto_term_hull (𝓕 := 𝓕.scale k) (x.pows k) (fun _ => p) l).eventually_const_le
      (h.trans_le (hull_le_hullAt (𝓕 := 𝓕.scale k) (x.pows k) (fun _ => p) l))] with n h
    simpa only [𝓕.unit_scale k0, scale_term, mul_pow, div_div, mul_assoc, mul_comm (k n : ℝ), mul_comm ((k n : ℝ) ^ _)] using h
  filter_upwards [this, eventually_gt_atTop 0] with m h m0
  exact ge_of_tendsto ((tendsto_term_hull (x.pow m) (fun _ => by positivity) (by positivity)).div_const _) h

theorem hull_slow_le (x : 𝓕.Over X) (p : 0 < η) (l : 0 ≤ Λ)
    (h : ∀ᶠ m : ℕ in atTop, 𝓕.hullAt (X ^ m) (fun _ => η * m) (Λ * m ^ Fintype.card ι) / m ^ Fintype.card ι < v) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).hull (fun n => X n ^ k n) Λ ≤ v := by
  filter_upwards [slow_pos, slow_of_eventually (l := (𝓕.𝒰 : Filter I)) ((h.and (eventually_gt_atTop 0)).mono fun m h =>
    ((tendsto_term_hull (x.pow m) (fun _ => mul_pos p (Nat.cast_pos.2 h.2)) (by positivity)).div_const _).eventually_le_const h.1)] with k k0 h
  refine (hull_le_hullAt (𝓕 := 𝓕.scale k) (x.pows k) (fun _ => p) l).trans
    (le_of_tendsto (tendsto_term_hull (𝓕 := 𝓕.scale k) (x.pows k) (fun _ => p) l) (h.mono fun n h => ?_))
  simpa only [𝓕.unit_scale k0, scale_term, Pi.pow_apply, mul_pow, div_div, mul_assoc, mul_comm (k n : ℝ), mul_comm ((k n : ℝ) ^ _)] using h

variable [DecidableEq ι]

structure Lists (l : List ι) : Prop where
  nodup : l.Nodup
  all : l.toFinset = .univ

theorem lists_univ : Lists (Finset.univ : Finset ι).toList := ⟨Finset.nodup_toList _, by simp⟩
theorem Lists.length (h : Lists l) : l.length = Fintype.card ι := by rw [← List.toFinset_card_of_nodup h.nodup, h.all, Finset.card_univ]

def edge (l : List ι) (ξ : 𝓕.Cl) : ℝ := sInf ((fun η : ℝ => root l (ξ + η • 𝓕.rulings)) '' .Ioi 0)

theorem tendsto_edge (n : l.Nodup) (x : Nef ξ) : Tendsto (fun η : ℝ => root l (ξ + η • 𝓕.rulings)) (𝓝[>] 0) (𝓝 (edge l ξ)) :=
  MonotoneOn.tendsto_nhdsGT (fun _ _ _ p le => root_mono n (nef_ample x (le_of_lt p))
    ((Below.of_le (𝓕.nef_rulings.smul (sub_nonneg.2 le)).nonneg).congr (by module))) ⟨0, Set.forall_mem_image.2 fun _ _ => root_nonneg ..⟩

theorem edge_nonneg (l) (ξ : 𝓕.Cl) : 0 ≤ edge l ξ := Real.sInf_nonneg (Set.forall_mem_image.2 fun _ _ => root_nonneg ..)

theorem edge_mono {ξ'} (n : l.Nodup) (x : Nef ξ) (y : Nef ξ') (le : ξ ≤ ξ') : edge l ξ ≤ edge l ξ' :=
  le_of_tendsto_of_tendsto (tendsto_edge n x) (tendsto_edge n y)
    (eventually_mem_nhdsWithin.mono fun _ p => root_mono n (nef_ample y (le_of_lt p)) (.of_le (add_le_add le le_rfl)))

variable [Nonempty ι]

theorem Lists.ne (h : Lists l) : l ≠ [] := List.ne_nil_of_length_pos (h.length ▸ Fintype.card_pos)

theorem Lists.edge_smul {t : ℝ} (h : Lists l) (x : Nef ξ) (p : 0 ≤ t) : edge l (t • ξ) = t * edge l ξ := by
  have k {ξ : 𝓕.Cl} {t : ℝ} (x : Nef ξ) (p : 0 < t) : edge l (t • ξ) = t * edge l ξ := by
    refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_edge h.nodup (x.smul p.le)).comp (tendsto_mul_nhdsGT p)) ((tendsto_edge h.nodup x).const_mul t) ?_
    exact eventually_mem_nhdsWithin.mono fun η e => by simpa [mul_smul] using root_smul h.nodup h.ne (nef_ample x (le_of_lt e)) p.le
  obtain rfl | p := p.eq_or_lt
  exacts [by simpa [two_mul] using k .zero two_pos, k x p]

theorem Lists.edge_add {ξ'} (h : Lists l) (x : Nef ξ) (y : Nef ξ') : edge l ξ + edge l ξ' ≤ edge l (ξ + ξ') := by
  refine le_of_tendsto_of_tendsto ((tendsto_edge h.nodup x).add (tendsto_edge h.nodup y)) ((tendsto_edge h.nodup (x.add y)).comp (tendsto_mul_nhdsGT two_pos)) ?_
  exact eventually_mem_nhdsWithin.mono fun η e => (root_add h.nodup h.ne (nef_ample x (le_of_lt e)) (nef_ample y (le_of_lt e))).trans_eq (congrArg (root l) (by module))

theorem Lists.sum_le (h : Lists l) (u : Under (Fintype.card ι) J c L) (x : 𝓕.Rational X) : ∑ j ∈ J, c j * 𝓕.hull X (L j) ≤ edge l (𝓕.cls X) := by
  refine ge_of_tendsto (tendsto_edge h.nodup (.cls X)) (eventually_mem_nhdsWithin.mono fun η p => (sum_le_root h.nodup h.ne p (h.length ▸ u) x).trans_eq' ?_)
  exact Finset.sum_congr rfl fun j m => by rw [h.all, hullOver_univ x.over (u.1 j m).2]

omit [Nonempty ι] in
theorem cls_mul_box {V} (x : 𝓕.Rational X) (v : 𝓕.Box V fun _ => η) : 𝓕.cls (X * V) = 𝓕.cls X + η • 𝓕.rulings := by
  rw [cls_mul x v.even.rational, v.cls_eq, rulings, Finset.smul_sum]

theorem Lists.le_hull (h : Lists l) (x : 𝓕.Rational X) :
    ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → min (edge l (𝓕.cls X) ^ Fintype.card ι) Λ ≤ (𝓕.scale k).hull (fun n => X n ^ k n) Λ := by
  obtain ⟨η, -, p, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose V v using fun m => 𝓕.exists_box (a := fun _ => η m) fun _ => (p m).le
  filter_upwards [eventually_countable_forall.2 fun m => (v m).slow.and (full_w h.nodup (x.mul (v m).even.rational))] with k f Λ l0
  rw [← hullOver_univ (𝓕 := 𝓕.scale k) (x.over.pows k) l0]
  refine le_of_tendsto_of_tendsto' ((((tendsto_edge h.nodup (.cls X)).comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall p⟩)).pow _).min tendsto_const_nhds)
    (tendsto_hullOver_mul (𝓕 := 𝓕.scale k) (x.over.pows k) (.of_forall fun m => (f m).1.even.rational) (fun i _ => by simpa [fun m => (f m).1.even.deg_eq]) l0) fun m => ?_
  have := (f m).2 Λ l0
  rw [cls_mul_box x (v m), ← root_pow h.ne, h.length, h.all] at this
  simpa only [Function.comp, Pi.mul_def, mul_pow] using this

theorem Lists.sum_hullAt_le (h : Lists l) (u : Under (Fintype.card ι) J c L) (x : 𝓕.Rational X) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ m : ℕ, 0 < m →
    ∑ j ∈ J, c j * (𝓕.hullAt (X ^ m) (fun _ => η * m) (L j * m ^ Fintype.card ι) / m ^ Fintype.card ι) ≤ edge l (𝓕.cls X) + ε := by
  obtain ⟨a, (a0 : 0 < a), near⟩ := (eventually_mem_nhdsWithin.and ((tendsto_edge h.nodup (.cls (𝓕 := 𝓕) X)).eventually_le_const
    (lt_add_of_pos_right _ (half_pos e)))).exists
  obtain ⟨V, v⟩ := 𝓕.exists_box (a := fun _ => a / 2) fun _ => (half_pos a0).le
  obtain ⟨ζ, z, small⟩ := exists_pos_mul_lt (half_pos e) (∑ j ∈ J, c j * L j)
  obtain ⟨δ, d0, petridis⟩ := 𝓕.hullAt_le_hull_mul z
  filter_upwards [Ioc_mem_nhdsGT (mul_pos d0 (half_pos a0))] with η ⟨p, le⟩ m m0
  have y := x.mul v.even.rational
  have b : 𝓕.Box (V ^ m) fun _ => a / 2 * m := by
    clear m0
    induction m with
    | zero => simpa [Pi.zero_def] using Box.one (𝓕 := 𝓕)
    | succ m b => simpa [pow_succ, mul_add, Pi.add_def] using b.mul v
  have u' : Under l.length J (fun j => m * c j / m ^ Fintype.card ι) fun j => L j * m ^ Fintype.card ι := by
    refine ⟨fun j mem => have ⟨_, _⟩ := u.1 j mem; ⟨by positivity, by positivity⟩, fun r r0 => ((le_div_iff₀' (by positivity)).1 (u.2 (r / m) (by positivity))).trans_eq' ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, ← min_div_div_right (by positivity), div_pow, mul_div_cancel_right₀ _ (by positivity), mul_assoc, h.length]
  have s := sum_le_root (η := m * (a / 2)) h.nodup h.ne (by positivity) u' (y.pow m)
  rw [cls_pow y, cls_mul_box x v, mul_smul, ← smul_add, add_assoc, ← add_smul, add_halves, root_smul h.nodup h.ne (nef_ample (.cls X) a0.le) m.cast_nonneg] at s
  simp only [mul_div_assoc, mul_assoc, ← Finset.mul_sum] at s
  refine le_trans ?_ ((add_le_add ((le_of_mul_le_mul_left s (by positivity)).trans near) small.le).trans_eq (by ring))
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j mem => ?_
  have ⟨_, _⟩ := u.1 j mem
  grw [petridis (x.over.pow m) b (fun _ => ⟨by positivity, by rw [← mul_assoc]; gcongr⟩) (by positivity)]
  rw [h.all, hullOver_univ (y.over.pow m) (by positivity), mul_pow]
  exact le_of_eq (by field_simp)

theorem Lists.hasVolume (h : Lists l) (x : 𝓕.Rational X) : 𝓕.HasVolume X (edge l (𝓕.cls X) ^ Fintype.card ι) := fun Λ l0 ε e => by
  have r0 := edge_nonneg l (𝓕.cls X)
  have low {η Λ ε : ℝ} (p : 0 < η) (l0 : 0 ≤ Λ) (e : 0 < ε) := le_hullAt_pow x.over p l0 ((h.le_hull x).mono fun _ h => (sub_lt_self _ e).trans_le (h Λ l0))
  obtain o | o := le_or_gt Λ (edge l (𝓕.cls X) ^ Fintype.card ι)
  · filter_upwards [eventually_mem_nhdsWithin] with η (p : 0 < η)
    filter_upwards [low p l0 e, eventually_gt_atTop 0] with m low m0
    have := (div_le_iff₀ (by positivity)).2 (price_hullAt_le_parameter (a := fun _ => η * m) (Λ := Λ * m ^ Fintype.card ι) (x.over.pow m) (fun _ => by positivity) (by positivity))
    exact abs_le.2 ⟨by linarith, by linarith [min_eq_right o]⟩
  obtain ⟨b, b0, rfl⟩ : ∃ b, 0 ≤ b ∧ b ^ Fintype.card ι = Λ := ⟨_, Real.rpow_nonneg l0 _, Real.rpow_inv_natCast_pow l0 Fintype.card_ne_zero⟩
  obtain ⟨k, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
  obtain ⟨c, d, c0, d0, u, at₁, -⟩ := exists_chord k r0 (lt_of_pow_lt_pow_left₀ _ b0 o)
  rw [← card] at u at₁
  obtain ⟨ζ, z, small⟩ := exists_pos_mul_lt (mul_pos d0 e) (c + 1)
  filter_upwards [eventually_mem_nhdsWithin, h.sum_hullAt_le u x z] with η (p : 0 < η) high
  filter_upwards [low p l0 e, low p (pow_nonneg r0 (Fintype.card ι)) z, eventually_gt_atTop 0] with m low low' m0
  have high := high m m0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, min_self, min_eq_left o.le] at high low low' ⊢
  exact abs_le.2 ⟨by linarith, le_of_mul_le_mul_left (by linear_combination high + c * low' + small - at₁) d0⟩

theorem Lists.volume_eq (h : Lists l) (n : Nef ξ) : 𝓕.volume ξ = edge l ξ ^ Fintype.card ι := by
  obtain ⟨X, x, e⟩ := n.exists_cls
  obtain ⟨Y, y, f, v⟩ := Classical.epsilon_spec (p := fun v => ∃ X, 𝓕.Rational X ∧ 𝓕.cls X = ξ ∧ 𝓕.HasVolume X v) ⟨_, X, x, e, h.hasVolume x⟩
  exact hasVolume_unique v (f ▸ h.hasVolume y)

theorem Lists.edge_ample (h : Lists l) (n : Nef ξ) (p : 0 < η) : edge l (ξ + η • 𝓕.rulings) ≤ root l (ξ + η • 𝓕.rulings) :=
  le_of_tendsto_of_tendsto (tendsto_edge h.nodup (nef_ample n p.le))
    ((Continuous.tendsto' (f := fun δ => root l (ξ + η • 𝓕.rulings) + root l (ξ + η • 𝓕.rulings) * (η⁻¹ * δ)) (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ d => root_shift h.nodup h.ne n p (le_of_lt d))

end
end Maass.Varieties.Volume
