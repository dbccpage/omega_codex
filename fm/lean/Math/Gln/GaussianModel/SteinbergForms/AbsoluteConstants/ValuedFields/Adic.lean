import Gln.GaussianModel.SteinbergForms.Minors.Modules.AdicField
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

namespace SteinbergForms.Absolute.Valued
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Picard
variable [SteinbergRankThree.Datum] {K K' F : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor F] {σ : SitedFieldEmbedding K K'} {τ : SitedFieldEmbedding K' F} {c : ℝ}

omit [SteinbergRankThree.Datum] in
theorem divisible_map (h : IsScalingEmbedding σ c) {t a} (d : Divisible t a) : Divisible (t / c) (σ.onMap a) := by
  have := h.mod_le_iff.2 d
  rwa [act_eq_relImage, h.mod_relImage, h.mod_ball, Hom.map_graph, ← act_eq_relImage] at this

theorem norm_le_one {a : Bop K} : ‖a‖ ≤ 1 ↔ Divisible 0 (Bop.val a) := by simpa using Bop.norm_le_iff (a := a) (t := 0)

theorem exists_integersHom (h : IsScalingEmbedding σ c) (S) : ∃ f : Picard.integers K S →+* Picard.integers K' S, ∀ a, Bop.val (f a).1 = σ.onMap (Bop.val a.1) := by
  obtain ⟨e, q⟩ : ∃ e : Bop K →+* Bop K', ∀ a, Bop.val (e a) = σ.onMap (Bop.val a) :=
    ⟨.mk' ⟨⟨fun a => .mk (σ.onMap (Bop.val a)) (a.exists_divisible.elim fun _ d => ⟨_, divisible_map h d⟩), Bop.ext (by simp)⟩,
      fun _ _ => Bop.ext (by simp)⟩ fun _ _ => Bop.ext (by simp), fun _ => Bop.val_mk ..⟩
  exact ⟨e.restrict _ _ fun a m => ⟨norm_le_one.2 (by simpa [q] using divisible_map h (norm_le_one.1 m.1)),
    by rw [Bop.On, q, ← Hom.map_graph]; exact σ.on m.2⟩, fun a => q a⟩

theorem adic_comp (h : IsScalingEmbedding σ c) (adic : Picard.Adic τ) : Picard.Adic (τ.comp σ) := by
  intro S U count sub ι α β _ _ _ X b Y o
  obtain ⟨f, e⟩ := exists_integersHom h S
  have m := adic count sub X (f <| b ·) o
  simp only [e, ← Hom.map_graph] at m
  simp only [SitedFieldEmbedding.comp_apply]
  refine closure_mono ?_ m
  rintro _ ⟨T, X, Y, t, rfl⟩
  refine ⟨⟨T.L, T.act.comp f, ?_⟩, X, Y, fun a m => t (f a) (show (f a).1.On U by rw [Bop.On, e, ← Hom.map_graph]; exact σ.on m), rfl⟩
  have deep (n : ℕ) : Divisible (n * (1 / c)) (Bop.val (f (Picard.uniformiser K S) ^ n).1) := by
    induction n with
    | zero => simpa using .one
    | succ n k =>
      rw [Nat.cast_succ, add_one_mul, pow_succ, Subring.coe_mul, map_mul, e]
      exact k.mul (divisible_map h (Bop.norm_le_iff.1 (Bop.norm_power 1).le))
  obtain ⟨n, l⟩ := exists_nat_ge c
  have inv : Divisible (-1) (Bop.val (Bop.power K' 1)⁻¹.1) := by
    rw [Divisible, ← act_le_act_iff (scalarMap_bijective (K := K') (ι := Unit) 1).1, ← act_mul, act_scalarMap, ← Bop.val_power, ← map_mul, Units.mul_inv]; simp
  have lies : (Bop.power K' 1)⁻¹.1.On S :=
    ⟨∅, by simp, by simp, fun g _ => by
      rw [Hom.map_graph, ← Bop.val_perm, ← Units.inv_eq_of_mul_eq_one_right (u := Bop.power K' 1) (a := g • (Bop.power K' 1)⁻¹.1)]
      rw [← (Bop.on_power (K := K') ∅ 1).fixed (g := g) (by simp), ← smul_mul', Units.mul_inv, smul_one]⟩
  obtain ⟨q, eq⟩ : ∃ q, f (Picard.uniformiser K S) ^ n = Picard.uniformiser K' S * q := ⟨⟨(Bop.power K' 1)⁻¹.1 * (f (Picard.uniformiser K S) ^ n).1,
    norm_le_one.2 (by rw [map_mul]; exact (inv.mul (deep n)).mono (by simpa [← div_eq_mul_inv, one_le_div h.pos])),
    lies.mul (f (Picard.uniformiser K S) ^ n).2.2⟩, Subtype.ext (Units.mul_inv_cancel_left ..).symm⟩
  refine .of_pow (m := n) ?_
  rw [RingHom.comp_apply, ← map_pow, eq, map_mul]
  have : Commute (Picard.uniformiser K' S).1 q.1 := Bop.On.commute (S := ∅) (by simp [Picard.uniformiser]) q.2.2 (by simp)
  exact (Commute.map (show Commute (Picard.uniformiser K' S) q from Subtype.ext this) T.act).isNilpotent_mul_right T.nilpotent

theorem adic_of_valued (h : IsScalingEmbedding σ c) : Picard.Adic σ :=
  (show (SitedFieldEmbedding.id K').comp σ = σ from SitedFieldEmbedding.ext (by simp)) ▸ adic_comp h (Minors.Modules.adic_self K')

end SteinbergForms.Absolute.Valued
