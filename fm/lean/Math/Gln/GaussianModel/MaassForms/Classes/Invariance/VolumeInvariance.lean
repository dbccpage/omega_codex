import Gln.GaussianModel.MaassForms.Classes.Invariance.Basic
import Gln.GaussianModel.MaassForms.Classes.Hull.StableHulls

noncomputable section
namespace Maass.Invariance
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Products Finset
open scoped Nat

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {ι ι' κ α : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] {𝓥 : Products Ω ι} {𝓦 : Products Ω' ι'} {t : κ ↪ ι} {e : κ ↪ ι'} {s : κ → ℝ} {a : ι → ℝ}
  {X R : ∀ n, Sys (Ω n)} {Λ Λ' : ℝ}

theorem hull_congr {𝓕 : Varieties Ω ι} (h : ∀ᶠ n in 𝓕.𝒰, X n = R n) (Λ) : 𝓕.hull X Λ = 𝓕.hull R Λ :=
  iInf_congr fun _ => 𝓕.lim_congr (h.mono fun _ h => by rw [h])

theorem rational_of_const (h : 𝓥.From ∅ X) : 𝓥.out.Rational X ∧ ∀ i, 𝓥.out.deg X i = 0 :=
  ⟨⟨Eventually.mono h fun _ x => x.mono le_rfl (Product.fieldOn_le ..), by simp [h.tilt_eq]⟩, by simp [Varieties.deg, h.tilt_eq]⟩

variable (f : (𝓥.overOthers t).Hom 𝓦 e s)

theorem exists_sharp [Fintype α] (p : ∀ i, 0 < a i) {δ : I → ℝ} (z : ∀ n, 0 < δ n) (d : Tendsto δ 𝓥.𝒰 (𝓝 0)) (Y : α → ∀ n, Sys (Ω n)) (L : α → ℝ) :
    ∃ (E : ∀ n, ι → Sys (Ω n)) (m : I → ι → ℝ) (k : I → ℝ), (∀ n, 0 < k n) ∧ (∀ n i, 0 < m n i) ∧ (∀ n, ∏ i, m n i = (∏ i, a i) * k n) ∧
      (∀ n i, Sharp (𝓥.term n) i (E n i) (a i * 𝓥.unit n) (m n i) (δ n)) ∧
      (∀ n b, Sharp (𝓦.term n) (e b) ((f.term n).sys (E n (t b))) (s b * a (t b) * 𝓦.unit n) (m n (t b)) (δ n)) ∧
      ∀ j, 𝓥.out.Over (Y j) → 0 ≤ L j →
        Tendsto (fun n => ((∏ i, E n i) * Y j n).hull (𝓥.term n).const (L j * k n) / k n) 𝓥.𝒰 (𝓝 (𝓥.out.hullAt (Y j) a (L j))) := by
  classical
  have u := 𝓥.unit_pos
  choose T m w _ using fun n i => (𝓥.term n).exists_frame i (a i * 𝓥.unit n) Set.countable_empty
  have w0 n i : 0 < (T n i).width := w n i ▸ mul_pos (p i) (u n)
  have far n i b : ∀ᶠ β : Profile _ in thin _, t b = i →
      Sharp (𝓦.term n) (e b) ((f.term n).sys ((𝓥.term n).cell i (T n i) β)) (f.scale n b * (T n i).width) ((T n i).width / β.mass) (δ n) :=
    eventually_imp_distrib_left.2 <| by
      rintro rfl; exact sharp_cell (i := b) (f.term n) (Axis.frames_mono _ (Product.const_le_fieldOn ..) (m n (t b))) (w0 n (t b)) (z n)
  choose β h l using fun n => Product.exists_cells (m n) (w0 n) (fun i => (thin_mass_pos.and
    ((sharp_cell (.id (𝓥.term n)) (m n i) (w0 n i) (z n)).and (eventually_all.2 (far n i)))).frequently)
    (univ.image fun j => (Y j n, L j * 𝓥.unit n ^ Fintype.card ι)) (mul_pos (z n) (pow_pos (u n) (Fintype.card ι)))
  have M n : 0 < ∏ i, (β n i).mass := prod_pos fun i _ => (h n i).1
  refine ⟨fun n i => (𝓥.term n).cell i (T n i) (β n i), fun n i => (T n i).width / (β n i).mass, fun n => 𝓥.unit n ^ Fintype.card ι / ∏ i, (β n i).mass,
    fun n => div_pos (pow_pos (u n) _) (M n), fun n i => div_pos (w0 n i) (h n i).1, fun n => by simp [w, prod_mul_distrib, ← mul_div_assoc],
    fun n i => by simpa [w] using (h n i).2.1, fun n b => ?_, fun j y q => (Products.tendsto_hullAt y q a).congr_dist ?_⟩
  · have := (h n _).2.2 b rfl
    rwa [show f.scale n b * (T n (t b)).width = s b * a (t b) * 𝓦.unit n by
      rw [w, mul_right_comm, ← f.scale_eq, mul_right_comm, mul_assoc]; rfl] at this
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (Eventually.mono y fun n y => ?_) d
  have U := pow_pos (u n) (Fintype.card ι)
  rw [dist_comm, Real.dist_eq, div_div_eq_mul_div, ← sub_div, abs_div, abs_of_pos U, div_le_iff₀ U, mul_comm, ← mul_div_assoc]
  simpa only [w] using l n _ (mem_image_of_mem _ (mem_univ j)) y (mul_nonneg q U.le)

variable [DecidableEq ι] (onto : Function.Surjective e)
include onto

theorem hull_le_of_isSub (p : ∀ i, 0 < a i) (x : 𝓥.out.Over X) (r : 𝓥.out.Over R) (sub : ∀ᶠ n in 𝓥.𝒰, (X n).IsSub (𝓥.term n).const (R n))
    (share : Tendsto (fun n => (X n).rank / (R n).rank) 𝓥.𝒰 (𝓝 1)) (l : 0 < Λ) (flat : 𝓥.out.hullAt R a (2 * Λ) = 𝓥.out.hullAt R a Λ) (l' : 0 ≤ Λ')
    {C} (lt : (∏ b, s b) / (∏ i ∈ (univ.map t)ᶜ, a i) * (𝓥.out.hullAt R a Λ - 𝓥.out.hullAt X a Λ) < C) :
    ∃ Z, 𝓦.out.Rational Z ∧ (∀ b, 𝓦.out.deg Z (e b) = s b * a (t b)) ∧ 𝓦.out.hull (f.sys R) Λ' ≤ 𝓦.out.hull (f.sys X * Z) Λ' + C := by
  obtain ⟨δ, z, d, d'⟩ : ∃ δ : I → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ 𝓥.𝒰 (𝓝 0) ∧ Tendsto (fun n => δ n * ((R n).size / (R n).rank)) 𝓥.𝒰 (𝓝 0) := by
    obtain ⟨g, h⟩ := 𝓥.unbounded.out
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h
    refine ⟨fun n => 1 / (g n + 1) / (1 + |(R n).size / (R n).rank|), fun n => by positivity, squeeze_zero (fun n => by positivity)
      (fun n => div_le_self (by positivity) (by simp)) h, squeeze_zero_norm (fun n => ?_) h⟩
    rw [norm_mul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  obtain ⟨E, m, k, k0, m0, mk, h, h', lim⟩ := exists_sharp f p z d ![R, R, X] ![2 * Λ, Λ, Λ]
  have l₂ := lim 0 r (by simpa using l.le); have l₁ := lim 1 r l.le; have l₀ := lim 2 x l.le
  simp only [Matrix.cons_val, flat, mul_assoc] at l₂ l₁ l₀
  have U : 𝓦.out.𝒰 = 𝓥.𝒰 := f.filter_eq
  have split {M : Type} [CommMonoid M] (g : ι → M) : ∏ i, g i = (∏ i ∈ (univ.map t)ᶜ, g i) * ∏ b, g (t b) := by rw [← prod_map, prod_compl_mul_prod]
  have range : (↑(univ.map t)ᶜ : Set ι) = (Set.range t)ᶜ := by simp
  generalize (univ.map t)ᶜ = F at *
  have up {n} {Y : Sys (Ω n)} {S} (y : Y.Over (𝓥.term n).const ((𝓥.term n).fieldOn S)) : Y.Over ((𝓥.overOthers t).term n).const ((𝓥.overOthers t).term n).field :=
    y.mono (Product.const_le_fieldOn ..) ((Product.fieldOn_le ..).trans ((𝓥.term n).fibre_field t).ge)
  have frozen n := Sharp.prod (s := F) fun i _ => h n i
  have free n := Sharp.prod (s := univ.map t) fun i _ => h n i
  simp only [prod_map] at free
  have s0 : 0 < ∏ b, s b := prod_pos fun b _ => f.pos b
  have a0 : 0 < ∏ b, a (t b) := prod_pos fun _ _ => p _
  have M0 n : 0 < ∏ b, m n (t b) := prod_pos fun _ _ => m0 ..
  let q := Equiv.ofBijective e ⟨e.injective, onto⟩
  have pad := isPad_of_sharp (𝓥 := 𝓦) (κ := fun n => (∏ b, m n (t b)) / ((∏ b, s b) * ∏ b, a (t b))) (δ := δ)
    (E := fun n j => (f.term n).sys (E n (t (q.symm j)))) (m := fun n j => m n (t (q.symm j))) (fun j => mul_pos (f.pos (q.symm j)) (p (t (q.symm j))))
    (fun n => by have := M0 n; positivity) (fun n => q.surjective.forall.2 fun b => by rw [q.symm_apply_apply]; exact h' n b)
    (fun n => by simp only [← q.prod_comp, q.symm_apply_apply, prod_mul_distrib]; field_simp) (f.filter_eq ▸ d)
  rw [show (fun n => ∏ j, (f.term n).sys (E n (t (q.symm j)))) = f.sys fun n => ∏ b, E n (t b) from funext fun n => by
    simp only [← q.prod_comp, q.symm_apply_apply]; exact ((f.term n).sys_prod fun b _ => up (h n _).over).symm] at pad
  obtain ⟨c, c0⟩ := rational_of_const (f.from_sys (R := ∅) (X := fun n => ∏ i ∈ F, E n i) (.of_forall fun n =>
    (frozen n).1.mono (Product.const_le_fieldOn ..) (by simp [range])) |> (Set.image_empty e ▸ ·))
  have T := pad.box.even.rational
  refine ⟨_, c.mul T, fun b => by rw [deg_mul c T, c0, pad.box.even.deg_eq, show e b = q b from rfl]; simp, ?_⟩
  refine ((covers_mul (f.over_sys (over_overOthers t r)) c.over).hull_le ((f.over_sys (over_overOthers t r)).mul c.over)
    (f.over_sys (over_overOthers t r)) l').trans ?_
  let H (Y : ∀ n, Sys (Ω n)) n L := ((∏ i, E n i) * Y n).hull (𝓥.term n).const L
  refine hull_le_of_lacks pad ((f.over_sys (over_overOthers t r)).mul c.over) ((f.over_sys (over_overOthers t x)).mul (c.mul T).over) l'
    (c := fun n => (H R n (2 * (Λ * k n)) - (X n).rank / (R n).rank * H X n (Λ * k n)) / ∏ i ∈ F, m n i + #F * δ n * ((∏ b, m n (t b)) * ((R n).size / (R n).rank)))
    (θ := fun n => (H R n (2 * (Λ * k n)) - H R n (Λ * k n)) / (Λ * k n)) ?_ ?_ ?_ ?_ <;> rw [U]
  · filter_upwards [x, r, sub] with n x r sub
    have o := (frozen n).1.mono le_rfl (Product.fieldOn_le ..); have o' := (free n).1.mono le_rfl (Product.fieldOn_le ..)
    have := ((lacks_of_isSub ((sub.mul_left o'.source).mul_left o.source) (o.mul (o'.mul r)) (mul_pos l (k0 n))).freeze
      ((frozen n).2.2.mono (Product.const_le_fieldOn ..) le_rfl) (Product.const_le_fieldOn ..) (range ▸ (frozen n).1) (o'.mul r)).map
      (f.term n).emb ((𝓥.term n).fibre t).const_le (fun _ => (f.term n).const) (up (o.mul (o'.mul r)))
    refine cast (congr (congr (congrArg₂ (Lacks _) ?_ ?_) ?_) ?_).symm this
    · exact (mul_rotate' ..).trans (((f.term n).sys_mul (up o) (up (o'.mul x))).trans (congrArg _ ((f.term n).sys_mul (up o') (up x)))).symm
    · exact (mul_rotate' ..).symm.trans (((f.term n).sys_mul (up o) (up (o'.mul r))).trans (congrArg _ ((f.term n).sys_mul (up o') (up r)))).symm
    · simp only [H, split (E n), mul_assoc, Sys.rank_mul, Sys.size_mul, mul_div_mul_comm, div_self o.pos.ne', div_self o'.pos.ne', one_mul,
        (frozen n).2.1, (free n).2.1]
    · simp only [H, split (E n), mul_assoc]
  · filter_upwards [(((l₂.sub (share.mul l₀)).const_mul ((∏ b, s b) / ∏ i ∈ F, a i)).add
      (d'.const_mul (#F * ((∏ b, s b) * ∏ b, a (t b))))).eventually_le_const (u := C) (by simpa using lt)] with n le
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right le (pad.unit_pos n).le)
    have := M0 n; have := k0 n; have : 0 < ∏ i ∈ F, a i := prod_pos fun _ _ => p _
    rw [eq_div_of_mul_eq (M0 n).ne' ((split (m n)).symm.trans (mk n)), split a]
    simp only [H]; field_simp
  · simpa [H, ← sub_div, div_div, mul_comm] using (l₂.sub l₁).div_const Λ
  · refine share.congr' ?_
    filter_upwards [x, r, Eventually.filter_mono (f₁ := 𝓥.𝒰) (by rw [U]) (c.mul T).over] with n x r o
    have := o.pos
    simp only [Pi.mul_apply, Sys.rank_mul] at this ⊢
    rw [← (f.term n).rank_sys (up x), ← (f.term n).rank_sys (up r), ← mul_div_mul_right _ _ this.ne']; unfold Products.Hom.sys; ring

omit onto in
def loss (X : ∀ n, Sys (Ω n)) : ℝ :=
  (∏ b, s b) * (𝓥.out.inter (𝓥.out.otherRulings (.range t) * (𝓥.out.cls X : 𝓥.out.Chow) ^ Fintype.card κ) / (Fintype.card κ)!) -
    𝓦.out.vol (𝓦.out.cls (f.sys X))

variable [Nonempty κ] [Nonempty ι] [Nonempty ι']

theorem loss_le_of_isSub (x : 𝓥.out.Rational X) (r : 𝓥.out.Rational R) (sub : ∀ᶠ n in 𝓥.𝒰, (X n).IsSub (𝓥.term n).const (R n))
    (share : Tendsto (fun n => (X n).rank / (R n).rank) 𝓥.𝒰 (𝓝 1)) : loss f X ≤ loss f R := by
  let F := (univ.map t)ᶜ
  let v Y (D η : ℝ) := 𝓥.out.vol (𝓥.out.cls Y + D • ∑ i ∈ F, 𝓥.out.ruling i + η • ∑ i ∈ Fᶜ, 𝓥.out.ruling i)
  have big Y : Tendsto (fun D => (∏ b, s b) * (v Y D 0 / D ^ #F) - 𝓦.out.vol (𝓦.out.cls (f.sys Y))) atTop (𝓝 (loss f Y)) := by
    refine (Tendsto.const_mul _ ?_).sub_const _
    have := tendsto_add_sum_pow (num_ruling_sq (𝓕 := 𝓥.out)) F 𝓥.out.number (𝓥.out.num (𝓥.out.cls Y)) (Fintype.card κ)
    rw [show Fintype.card κ + #F = Fintype.card ι by simpa using card_add_card_compl (univ.map t)] at this
    simpa [v, Varieties.vol, ← number_num, otherRulings_eq _ F (R := .range t) (by simp [F])] using this
  refine le_of_tendsto_of_tendsto (big X) (big R) ((eventually_gt_atTop 0).mono fun D D0 => le_of_forall_pos_le_add fun ε z => ?_)
  let a (j : ℕ) i := if i ∈ F then D else 1 / (j + 1)
  have p j i : 0 < a j i := by simp only [a]; split <;> positivity
  have va Y j : 𝓥.out.vol (𝓥.out.cls Y + ∑ i, a j i • 𝓥.out.ruling i) = v Y D (1 / (j + 1)) := by
    rw [← sum_add_sum_compl F, sum_congr (s₁ := Fᶜ) rfl fun i m => by rw [show a j i = _ from ite_eq_right (mem_compl.1 m)]]
    simp +contextual [v, a, smul_sum, add_assoc]
  have small Y : Tendsto (fun j : ℕ => v Y D (1 / (j + 1))) atTop (𝓝 (v Y D 0)) := by
    refine (Continuous.tendsto (f := v Y D) ?_ 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [v, Varieties.vol, Cl.coe_add, Cl.coe_smul] using (continuous_pow ..).div_const _
  have x' := rational_overOthers t x; have r' := rational_overOthers t r
  obtain ⟨k, ⟨hx, hr⟩, A, B, sh⟩ := (Eventually.and (f := 𝓥.out.slow) (by simpa only [f.slow_eq] using! (hull_slow (f.rational x')).and (hull_slow (f.rational r')))
    ((eventually_countable_forall.2 fun j => hullAt_slow x (p j)).and ((eventually_countable_forall.2 fun j => hullAt_slow r (p j)).and
      (slow_tendsto.and (slow_of_eventually (.of_forall fun j : ℕ => Metric.tendsto_nhds.1 (share.pow j) (1 / (j + 1)) (by positivity)))))) |>.exists :
      ∃ k, ((∀ Λ, 0 ≤ Λ → (𝓦.out.scale k).hull (fun n => f.sys X n ^ k n) Λ = min (𝓦.out.volume (𝓦.out.cls (f.sys X))) Λ) ∧
        ∀ Λ, 0 ≤ Λ → (𝓦.out.scale k).hull (fun n => f.sys R n ^ k n) Λ = min (𝓦.out.volume (𝓦.out.cls (f.sys R))) Λ) ∧ _)
  have w := volume_nonneg (𝓕 := 𝓦.out) (.cls (f.sys R))
  obtain ⟨δ, δ0, near⟩ := hull_mul_le ((f.rescale k).over_sys (x'.over.pows k)) w (half_pos z)
  refine le_of_tendsto_of_tendsto ((((small X).div_const _).const_mul _).sub_const _) (((((small R).div_const _).const_mul _).sub_const _).add_const ε) ?_
  filter_upwards [eventually_all.2 fun b => (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (s b)).eventually_le_const (u := δ) (by simpa)] with j le
  obtain ⟨Λ, l, lx, lr⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (v X D (1 / (j + 1)))).and (eventually_ge_atTop (v R D (1 / (j + 1)))))).exists
  have A := A j Λ l.le; have B₁ := B j Λ l.le; have B₂ := B j (2 * Λ) (by positivity)
  rw [va, min_eq_left (by linarith)] at A B₁ B₂
  obtain ⟨Z, rz, dz, h⟩ := hull_le_of_isSub (𝓥 := 𝓥.scale k) (t := t) (f.rescale k) onto (p j) (x.over.pows k) (r.over.pows k)
    (by filter_upwards [sub, r.over] with n h o using h.pow o.source _)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (sh.2.mono fun _ h => by simpa [div_pow] using h.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp sh.1))) l (B₂.trans B₁.symm) w (lt_add_of_pos_right _ (half_pos z))
  replace h := h.trans (add_le_add_left (near Z rz (onto.forall.2 fun b => (dz b).trans_le (by simpa [a, F] using le b))) _)
  have e₁ := (hull_congr (𝓕 := 𝓦.out.scale k) (f.sys_pows x'.over k) _).trans (hx _ w) |>.trans_le inf_le_left
  have e₂ := (hull_congr (𝓕 := 𝓦.out.scale k) (f.sys_pows r'.over k) _).trans (hr _ w)
  replace h := e₂.symm.trans_le (h.trans (add_le_add_left (add_le_add_left e₁ _) _))
  rw [out_scale, A, B₁, min_self, volume_eq_vol (.cls _), volume_eq_vol (.cls _), prod_eq_pow_card (s := F) fun i m => ite_eq_left m] at h
  linear_combination h

end Maass.Invariance
