import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology

namespace Height
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) (X : Sys Ω) {Λ Λ' ε : ℝ}

theorem tilt_le_of_le (p : 0 < Λ) (l : Λ ≤ Λ') (t : h.tilt X Λ ≤ ε * Λ) : h.tilt X Λ' ≤ ε * Λ' := by
  have q := p.trans_le l
  have (A : h.L.Sub Unit) : tiltHt Λ' A * (Λ / Λ') ≤ tiltHt Λ A := le_tiltHt fun B b => by
    rw [← mul_div_assoc, div_le_iff₀ q]; linarith [mul_le_mul_of_nonneg_right (tiltHt_le q.le b A) p.le, mul_le_mul_of_nonneg_left l (ht_nonneg b)]
  have := (div_le_div_of_nonneg_right (this _) X.rank_nonneg).trans t
  rw [mul_div_right_comm, ← le_div_iff₀ (div_pos p q)] at this
  exact this.trans_eq (by field_simp)

theorem eventually_tilt_lt (e : 0 < ε) : ∀ᶠ Λ in atTop, h.tilt X Λ < ε * Λ := by
  obtain z | p := X.rank_nonneg.eq_or_lt
  · exact (eventually_gt_atTop 0).mono fun _ l => by simpa [tilt, ← z] using mul_pos e l
  obtain ⟨B, b, d⟩ := Degrees.dense.exists_dist_lt (h.emb (X.source ⊓ X.kernel)) (mul_pos e p)
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_mul_const (sub_pos.2 d)).eventually_gt_atTop (ht B)] with Λ l k
  exact (div_lt_iff₀ p).2 ((tiltHt_le l b _).trans_lt (by rw [dist_comm]; dsimp at k; linarith))

end Height

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {B T X Y : ∀ n, Sys (Ω n)} {κ : I → ℝ} {k : I → ℕ} {a : Fin 2 → ℝ} {Λ : ℝ}

variable (𝓕) in
def FineBox (k : I → ℕ) (B : ∀ n, Sys (Ω n)) : Prop := ∀ j : ℕ, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰,
  ∃ V, Height.IsBox (𝓕.term n).height V (fun _ => k n * 𝓕.unit n) (ε / k n ^ j * 𝓕.unit n) (ε / k n ^ j) ∧ ∏ i, V i = B n

variable (𝓕) in
def Swallows (X : ∀ n, Sys (Ω n)) (κ : I → ℝ) : Prop :=
  ∃ k B, (∀ n, 0 < k n) ∧ 𝓕.FineBox k B ∧ ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (X * B) (fun n => κ n * k n ^ 2) Λ ≤ 1

theorem FineBox.box (b : 𝓕.FineBox k B) (p : ∀ n, 0 < k n) : (𝓕.scale k).Box B 1 := fun ε e => (b 0 ε e).mono fun n => .imp fun V => .imp_left fun h => by
  rw [𝓕.unit_scale p, mul_comm (𝓕.unit n)]
  simp only [pow_zero, div_one] at h
  simpa using! h.mono (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (𝓕.unit_pos n).le (Nat.one_le_cast.2 (p n))) e.le) le_rfl

theorem exists_fineBox (𝓕 : Varieties Ω (Fin 2)) (p : ∀ n, 0 < k n) : ∃ B, 𝓕.FineBox k B := by
  obtain ⟨f, t⟩ := 𝓕.unbounded.out
  choose V _ h _ using fun n => Stable.exists_near (𝓕 := 𝓕) (α := Unit) (a := fun _ => k n) (ε := 1 / (f n + 1) / k n ^ f n) n ∅ 1 1 1 (fun _ => Nat.cast_pos.2 (p n))
    (by have := p n; positivity) fun _ => one_pos
  refine ⟨fun n => ∏ i, V n i, fun j ε e => ?_⟩
  filter_upwards [t.eventually_ge_atTop j, (Stable.tendsto_inv t).eventually_le_const e] with n l m
  have : 1 / (f n + 1 : ℝ) / k n ^ f n ≤ ε / k n ^ j := by have := p n; gcongr; exact Nat.one_le_cast.2 this
  exact ⟨_, (h n).mono (mul_le_mul_of_nonneg_right this (𝓕.unit_pos n).le) this, rfl⟩

theorem Over.even_scale (x : 𝓕.Over X) (p : ∀ n, 0 < k n)
    (h : ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ Λ > 0, Λ ≤ 𝓕.unit n * k n ∧ ((𝓕.term n).height i).tilt (X n) Λ ≤ ε * Λ) : (𝓕.scale k).Even X 0 := by
  have o : (𝓕.scale k).Over X := x
  have ⟨r, d⟩ := o.rational (a := 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε (e : 0 < ε) =>
    (o.tilt_mono (Λ' := Λ + 1) i Λ.cast_nonneg (by simp)).trans <| o.tilt_le (by positivity) <| (h i (ε / (Λ + 1)) (by positivity)).mono fun n ⟨L, z, l, h⟩ => by
      rw [𝓕.unit_scale p]
      exact (Height.tilt_le_of_le _ _ z (l.trans (le_mul_of_one_le_left (z.le.trans l) (by simp))) h).trans_eq (by field_simp)
  exact r.even_zero fun i => (d i).antisymm (deg_nonneg ..)

theorem Over.even_of_tilt (x : 𝓕.Over X) (p : ∀ n, 0 < k n) (t : Tendsto k 𝓕.𝒰 atTop) (h : ∀ i, ∀ ε > 0, ∃ Λ > 0, 𝓕.tilt X i Λ < ε * Λ) : (𝓕.scale k).Even X 0 :=
  x.even_scale p fun i ε e => by
    obtain ⟨Λ, l, h⟩ := h i ε e
    filter_upwards [x.eventually_tilt_le l.le h, (tendsto_natCast_atTop_atTop.comp t).eventually_ge_atTop Λ] with n h b
    exact ⟨_, mul_pos l (𝓕.unit_pos n), mul_comm Λ _ ▸ mul_le_mul_of_nonneg_left b (𝓕.unit_pos n).le, by rwa [← mul_assoc]⟩

theorem Rational.exists_tilt_lt (x : 𝓕.Rational X) (i ε) (e : 0 < ε) : ∃ Λ > 0, 𝓕.tilt X i Λ < ε * Λ :=
  have ⟨m, l⟩ := exists_nat_gt (𝓕.deg X i / ε)
  ⟨m, (div_nonneg (deg_nonneg ..) e.le).trans_lt l, (x.tilt_le i m).trans_lt ((div_lt_iff₀' e).1 l)⟩

theorem Over.exists_even_scale (x : 𝓕.Over X) : ∃ k, (∀ n, 0 < k n) ∧ Tendsto k 𝓕.𝒰 atTop ∧ (𝓕.scale k).Even X 0 := by
  obtain ⟨f, t⟩ := 𝓕.unbounded.out
  choose k l h using fun n => ((eventually_gt_atTop (f n)).and ((tendsto_natCast_atTop_atTop.const_mul_atTop (𝓕.unit_pos n)).eventually
    (eventually_all.2 fun i => ((𝓕.term n).height i).eventually_tilt_lt (X n) (ε := 1 / (f n + 1)) (by positivity)))).exists
  have p n : 0 < k n := (l n).bot_lt
  refine ⟨k, p, tendsto_atTop_mono (fun n => (l n).le) t, x.even_scale p fun i ε e => ((Stable.tendsto_inv t).eventually_le_const e).mono fun n m => ?_⟩
  have z := mul_pos (𝓕.unit_pos n) (Nat.cast_pos.2 (p n))
  exact ⟨_, z, le_rfl, (h n i).le.trans (by gcongr)⟩

variable [∀ n, Complete (Ω n)]

theorem Absorbed.hullIn_le_one (h : 𝓕.Absorbed (X * B) κ) (p : ∀ n, 0 < κ n) (z : ∀ n, 0 < k n) (x : (𝓕.scale k).Even X 0) (b : (𝓕.scale k).Box B 1) (l : 0 ≤ Λ) :
    𝓕.hullIn (X * B) (fun n => κ n * k n ^ 2) Λ ≤ 1 := by
  have q n : 0 < κ n * k n ^ 2 := by have := p n; have := z n; positivity
  have ab : (𝓕.scale k).Absorbed (X * B * 1) fun n => κ n * k n ^ 2 := fun ε e => (h ε e).mono fun n ⟨V, s, s0, box, h⟩ => by
    have := z n
    refine ⟨V, fun i => s i / k n, fun i => div_pos (s0 i) (mod_cast this), ?_, ?_⟩
    · rw [𝓕.unit_scale z, show (fun i => s i / k n * (𝓕.unit n * k n)) = fun i => s i * 𝓕.unit n by ext; field_simp]
      exact box.mono (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (𝓕.unit_pos n).le (Nat.one_le_cast.2 this)) e.le) le_rfl
    · rwa [mul_one, show κ n * k n ^ 2 * ∏ i, s i / k n = κ n * ∏ i, s i by simp; field_simp]
  obtain rfl | l := l.eq_or_lt
  · simp
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, few⟩ := Stable.exists_hullIn_lt_one_add_mul_prod (𝓕.scale k) l e
  simpa using (few (b := 1) ab q (x.mul b.even) .one (by simp [d.le])).le

theorem Swallows.of_mul (h : 𝓕.Swallows (X * Y) κ) (x : 𝓕.Over X) (y : 𝓕.Over Y) (p : ∀ n, 0 < κ n) : 𝓕.Swallows X κ :=
  have ⟨k, B, z, b, h⟩ := h
  ⟨k, B, z, b, fun Λ l => (hullIn_le_mul (x.mul (b.box z).even.over) y (fun n => by have := p n; have := z n; positivity) l).trans (mul_right_comm X Y B ▸ h Λ l)⟩

theorem Swallows.absorbed (h : 𝓕.Swallows (T * X) κ) (v : 𝓕.Box T a) (a0 : ∀ i, 0 < a i) (p : ∀ n, 0 < κ n) (full : 𝓕.hullIn T κ (∏ i, a i) = ∏ i, a i) (x : 𝓕.Over X) :
    𝓕.Absorbed (T * X) κ := absorbed_of_mean v a0 p full x fun Λ l ε e => by
  obtain ⟨k, B, z, b, h⟩ := h
  filter_upwards [b 0 ε e, Stable.eventually_hull_le ((v.even.over.mul x).mul (b.box z).even.over) (fun n => by have := p n; have := z n; positivity) l.le
    ((h Λ l.le).trans_lt (lt_add_of_pos_right _ e))] with n ⟨V, v, e⟩ h
  exact ⟨V, fun _ => k n, fun _ => Nat.cast_pos.2 (z n), by simpa using v, by simpa [e] using h⟩

theorem IsPad.absorbed_of_swallows (t : 𝓕.IsPad T κ a) (x : 𝓕.Over X) (h : 𝓕.Swallows (T * X) κ) : 𝓕.Absorbed (T * X) κ := h.absorbed t.box t.pos t.unit_pos t.full x

theorem exists_swallows (x : 𝓕.Over X) : ∃ Z, 𝓕.Over Z ∧ ∀ {T κ a}, 𝓕.IsPad T κ a → 𝓕.Absorbed (T * (X * Z)) κ → 𝓕.Swallows (T * X) κ := by
  obtain ⟨k, z, l, e⟩ := x.exists_even_scale
  obtain ⟨B, b⟩ := 𝓕.exists_fineBox z
  refine ⟨B, (b.box z).even.over, fun t h => ⟨k, B, z, b, fun _ => (mul_assoc _ X B ▸ h).hullIn_le_one t.unit_pos z ?_ (b.box z)⟩⟩
  simpa using (t.box.even.over.even_of_tilt z l t.box.even.rational.exists_tilt_lt).mul e

theorem eventually_swallows_sys_mul (s) (x : 𝓕.Over X) : ∀ᶠ T : 𝓕.Pad in 𝓕.late s, 𝓕.Swallows (T.sys * X) T.κ :=
  have ⟨_, z, h⟩ := exists_swallows x
  (eventually_absorbed_sys_mul s (x.mul z)).mono fun T => h T.isPad

end Varieties
end Maass
