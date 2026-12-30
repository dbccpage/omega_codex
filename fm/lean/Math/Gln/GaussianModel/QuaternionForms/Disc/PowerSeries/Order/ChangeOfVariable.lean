import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Order.Action
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Order.SaturatedIdeals

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function SeriesOrder
open PowerSeries (X C coeff)
open scoped PowerSeries

namespace SeriesOrder
open Gauge.Build (up Down)
variable {B : Type} [Ring B] {η u : B⟦X⟧}

theorem contracts {m : ℕ} (d : X ∣ η ^ m) : Contracts (AddMonoidHom.mulLeft η) := by
  refine .of_chain (fun n => (img (X ^ n : B⟦X⟧)).toAddSubgroup) ?_ ?_ ?_ ?_ <;> simp only [Submodule.mem_toAddSubgroup, mem_img]
  · exact fun f h => PowerSeries.ext fun n => PowerSeries.X_pow_dvd_iff.1 (h _) n n.lt_succ_self
  · simp only [PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]
    refine fun a h => ⟨.mk fun i => coeff i (a (i + 1)), fun n i l => ?_⟩
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l e => rw [e, h n i l]
  · exact fun n _ ⟨f, e⟩ => ⟨η * f, e ▸ (PowerSeries.commute_X_pow η n).left_comm f⟩
  · obtain ⟨f, e⟩ := d
    exact fun n => ⟨m * n, fun g => by simp [pow_mul, e, (PowerSeries.commute_X f).symm.mul_pow, mul_assoc]⟩

theorem exists_expansion (c : Contracts (AddMonoidHom.mulLeft η)) (r : ∀ f, η * f = 0 → f = 0) (o : ∀ f, ∃ a, f - u * C a ∈ img η)
    (z : ∀ a, u * C a ∈ img η → a = 0) : ∃ Φ : B⟦X⟧ ≃+ B⟦X⟧, (∀ a, Φ (C a) = u * C a) ∧ ∀ f, Φ (X * f) = η * Φ f := by
  obtain ⟨Φ, p, q⟩ : ∃ Φ : B⟦X⟧ →+ B⟦X⟧, (∀ a, Φ (C a) = u * C a) ∧ ∀ f, Φ (X * f) = η * Φ f :=
    (c.existsUnique_eval ((AddMonoidHom.mulLeft u).comp (C (R := B)).toAddMonoidHom)).exists
  have t (n f) : Φ (Series.tail n f) = u * C (coeff n f) + η * Φ (Series.tail (n + 1) f) := by rw [Series.tail_eq, map_add, p, q]
  refine ⟨.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun f e => ?_, fun f => ?_⟩, p, q⟩
  · have k (n) (e : Φ (Series.tail n f) = 0) : coeff n f = 0 := z _ (by rw [t] at e; simp [eq_neg_of_add_eq_zero_left e])
    refine PowerSeries.ext fun n => k n ?_
    induction n with
    | zero => simpa
    | succ n i => exact r _ (by simpa [k n i] using (t n f).symm.trans i)
  · choose a h using o
    choose g h using fun f => mem_img.1 (h f)
    refine ⟨.mk fun n => a (g^[n] f), ?_⟩
    simpa [sub_eq_zero] using c.eq_zero (q := fun n => Φ (Series.tail n (.mk fun n => a (g^[n] f))) - g^[n] f)
      (fun n => by rw [t n, iterate_succ_apply']; simp only [AddMonoidHom.coe_mulLeft, mul_sub, ← h, PowerSeries.coeff_mk]; abel) 0

theorem along_congr (G : Gauge Bᵐᵒᵖ) (Φ : B⟦X⟧ ≃+ B⟦X⟧) (l : ∀ f a, Φ (f * C a) = Φ f * C a) (h : ∀ f, Φ (η * f) = u * Φ f) :
    G.along C ⊤ (img η) = G.along C ⊤ (img u) := by
  let φ : Down (C (R := B)).op B⟦X⟧ →ₗ[Bᵐᵒᵖ] Down (C (R := B)).op B⟦X⟧ := ⟨Φ.toAddHom, fun a f => l f a.unop⟩
  have k (f) : f ∈ img η ↔ Φ f ∈ img u := by
    simp only [mem_img, dvd_def]; rw [Φ.surjective.exists (p := (Φ f = u * ·))]; simp [← h]
  have e : (img η).comap (up (C (R := B)).op) = ((img u).comap (up (C (R := B)).op)).comap φ := Submodule.ext k
  simpa only [Gauge.along, Gauge.comap, e, Submodule.comap_top] using G.comap_eq (f := φ) Φ.surjective ⊤ ((img u).comap (up (C (R := B)).op))

end SeriesOrder

variable {F : Type} [VField F]

theorem SeriesSpace.exists_near (T : SeriesSpace F) {ε : ℝ} (h : 0 < ε) : ∃ T' : SeriesSpace F, ∀ (a : 𝒪 F) (n : ℕ), a ⫫ T'.frame →
    ((n * (1 + ε) : ℝ) ≤ v (a : F) → X ^ n ∣ T'.act a) ∧ (Within 0 (n * (1 - ε)) (a : F) → T'.act a ∣ X ^ n) := by
  obtain ⟨s, pos, one⟩ := exists_between (max_lt one_pos (sub_lt_self 1 h))
  obtain ⟨pos, low⟩ := max_lt_iff.1 pos
  obtain ⟨ξ, d, w, l⟩ : ∃ ξ : 𝒪 F, ξ ⫫ T.frame ∧ Within s (1 + ε) (ξ : F) ∧ len (ξ : F) = 1 := by
    obtain ⟨ξ, w, m⟩ := exists_within_mean F one (lt_add_of_pos_right 1 h)
    lift ξ to 𝒪 F using le_v_of_le w.le pos.le
    obtain ⟨g, d⟩ := exists_apart_copy ξ T.frame
    exact ⟨_, d, w.smul g, by simpa [mean_eq_len, ENNReal.toReal_eq_one_iff] using m⟩
  have c : Contracts (AddMonoidHom.mulLeft (T.act ξ)) := by
    obtain ⟨M, -, k⟩ := T.exists_cofinal
    obtain ⟨m, l⟩ := exists_nat_ge (M / s)
    have := (k (ξ ^ m) 1 (by apart)).1 (le_v_of_le (w.pow m).le (by simpa [div_le_iff₀ pos] using l))
    exact contracts (m := m) (by rwa [pow_one, ← Act.coe_toRingHom, map_pow] at this)
  obtain ⟨_, k⟩ := T.act_dvd_X_pow d (w.mono pos.le le_rfl)
  obtain ⟨_, -, -, k⟩ := exists_division (z := ()) k apart_unit
  obtain ⟨u, o, z⟩ := exists_free k.1 ((T.rk_eq d ⟨_, w.mono pos.le le_rfl⟩).trans l)
  obtain ⟨Φ, p, q⟩ := exists_expansion c (fun _ => k.regular) o z
  have lin (f a) : Φ (f * C a) = Φ f * C a := c.eval_ext (Φ.toAddMonoidHom.comp (.mulRight (C a))) (.comp (.mulRight (C a)) Φ.toAddMonoidHom)
    (fun b => by simpa [p, mul_assoc] using p (b * a)) (by simp [mul_assoc, q]) (by simp [mul_assoc, q]) f
  let ρ (a : 𝒪 F) := Φ.symm (T.act a * u)
  have val (a) : Φ (ρ a) = T.act a * u := Φ.apply_symm_apply _
  have key {a} (h : a ⫫ ξ) (f) : Φ (ρ a * f) = T.act a * Φ f := c.eval_ext (Φ.toAddMonoidHom.comp (.mulLeft (ρ a))) (.comp (.mulLeft (T.act a)) Φ.toAddMonoidHom)
    (by simp [lin, val, p, mul_assoc]) (by simp [(PowerSeries.commute_X (ρ a)).left_comm, q]) (by simp [q, (h.comm.map T.act).left_comm]) f
  obtain ⟨τ, -, unit, eq, -⟩ := Act.exists_of_partial ρ (w := (ξ, T.act, u)) (z := ()) apart_unit (fun g e a _ => by
    simp only [Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff] at e
    have : g • Φ (ρ a) = Φ (g • ρ a) := c.eval_ext (.comp (DistribSMul.toAddMonoidHom _ g) Φ.toAddMonoidHom)
      (Φ.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ g)) (by simp [p, e.2.2]) (by simp [q, ← e.2.1, e.1]) (by simp [q]) _
    exact Φ.injective (by simp [← this, val, e.2])) (by simp [ρ, add_mul]) fun a b h _ => Φ.injective (by simp [key (apart_prod.1 h).1, val, mul_assoc])
  have top : Φ 1 = u := by simpa using p 1
  have : τ.Unital := ⟨Φ.injective (by simp [unit, val, top])⟩
  obtain ⟨f, lie⟩ := exists_frame (τ, T.frame, ξ, T.act, u)
  have act {a} (h : a ⫫ f) (g) : Φ (τ a * g) = T.act a * Φ g := by
    obtain ⟨x, y⟩ := apart_prod.1 (lie.of_frame h)
    rw [eq a (apart_prod.1 y).2 x, key (apart_prod.1 (apart_prod.1 y).2).1]
  have pow (n : ℕ) (g) : Φ (X ^ n * g) = T.act (ξ ^ n) * Φ g := by induction n <;> simp [pow_succ', mul_assoc, q, *]
  have dvd {x y a b} (h : ∀ g, Φ (x * g) = T.act a * Φ g) (k : ∀ g, Φ (y * g) = T.act b * Φ g) : a ∣ b → x ∣ y := fun ⟨e, d⟩ =>
    ⟨ρ e, Φ.injective (by rw [← mul_one y, h, k, top, val, d, map_mul, mul_assoc])⟩
  have up {a : 𝒪 F} {n : ℕ} (h : a ⫫ f) (l : (n * (1 + ε) : ℝ) ≤ v (a : F)) := dvd (pow n) (act h) (dvd_of_within (a := ξ ^ n) (w.pow n) l)
  have down {a : 𝒪 F} {n : ℕ} (h : a ⫫ f) (l : Within 0 (n * s) (a : F)) := dvd (act h) (pow n) (dvd_of_within l (w.pow n).le)
  refine ⟨⟨f, τ, (lies_prod.1 lie).1, fun {a} h => Φ.injective ?_, fun h w => ?_, ?_⟩, fun a n h => ⟨up h, fun w => down h (w.mono le_rfl (by gcongr))⟩⟩
  · have x := lie.of_frame h
    simp only [apart_prod] at x
    rw [← mul_one (τ _), act (NHom.apart _ h), top, p, T.const x.2.1]; exact (Series.C_apart₁ x.2.2.2.2).comm
  · exact (along_congr _ Φ lin (act h)).trans (T.rk_eq (apart_prod.1 (apart_prod.1 (lie.of_frame h)).2).1 w)
  · obtain ⟨a, x, w⟩ := exists_pure F (by positivity) (lt_add_one (1 + ε)) f
    obtain ⟨n, l⟩ := exists_nat_ge ((1 + ε + 1) / s)
    rw [div_le_iff₀ pos] at l
    exact ⟨a, _, _, n + 1, x, by positivity, w, dvd_pow (by simpa using up (n := 1) x (le_v_of_le w.le (by simp))) n.succ_ne_zero,
      down x (w.mono (by positivity) (by push_cast; linarith))⟩

end QuaternionForms
