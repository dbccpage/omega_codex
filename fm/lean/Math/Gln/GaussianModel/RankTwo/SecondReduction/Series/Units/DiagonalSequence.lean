import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.IntegralOperatorRing

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Cells

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {Φ : HugePrime Q W} {S : Set Site} {p : RayPrime} {ι κ : Type} [Finite ι] [Finite κ] {D : ℝ} {a : Φ.Star.Map ι κ} {X : ℕ → Φ.K.Sub (ι ⊕ κ)}

variable (Φ S p) in
def NearlyIntegral (D : ℝ) (X : Φ.K.Sub (ι ⊕ κ)) : Prop := ∃ (A : Φ.K.Mod _) (Z : Posn → _), (∀ u, Φ.Near S u D A (Z u)) ∧
  len A (lat X ⊔ ball D) ≤ D⁻¹ ∧ len (lat X) (A ⊔ ball D) ≤ D⁻¹ ∧
    ∀ u, ∀ᶠ s in cells Q S, ∀ x : Local Φ p, Φ.weight u s * exc ⊤ ((x.red D⁻¹ (Z u s)).map .fst) ≤ D⁻¹

theorem limRed_le_iff {A B : ℕ → Φ.K.Mod ι} (d : 0 < D) (l : ∀ n, A n ≤ ball 0) :
    Φ.limRed D A ≤ Φ.limRed D B ↔ Tendsto (fun n => len (A n) (B n ⊔ ball D)) (hyperfilter ℕ) (𝓝 0) := by
  have t := ValuedProd.tendsto_len_limMod Φ.pow (.of_forall fun _ => one_pos) A B d
  simp only [mul_one, div_one, fun n => inf_eq_left.2 (l n)] at t
  rw [← excess_eq_zero₂, limRed, limRed, excess_fibMod _ _, inf_eq_left.2 (by simp), div_eq_zero_iff, or_iff_left d.ne']
  exact ⟨(· ▸ t), tendsto_nhds_unique t⟩

theorem IntegralOn.nearly (h : Φ.IntegralOn S p a) (e : Φ.pow.lim X = a.graph) (d : 0 < D) : ∀ᶠ n in hyperfilter ℕ, Φ.NearlyIntegral S p D (X n) := by
  obtain ⟨Z, z⟩ := h.germs d; obtain ⟨_, v⟩ := exists_redMod h.act d
  have i := inv_pos.2 d
  have k := (h.keeps d).top_le d z (by rw [v]; simp) i
  obtain ⟨A, r, z⟩ := z
  rw [← e, ← limRed_lat] at r
  filter_upwards [((limRed_le_iff d fun n => (z n 0).le).1 r.le).eventually_le_const i, ((limRed_le_iff d fun _ => lat_le_ball _).1 r.ge).eventually_le_const i,
    eventually_gauge.1 (Tendsto.eventually_le_const i k)] with n a b c using ⟨_, _, z n, a, b, c⟩

theorem IntegralOn.of_nearly (h : ∀ᶠ n : ℕ in atTop, Φ.NearlyIntegral S p n (X n)) (e : Φ.pow.lim X = a.graph) (i : a.act (ball 0) ≤ ball 0) :
    Φ.IntegralOn S p a := by
  refine ⟨i, fun {D} d => ?_⟩
  have k (n : ℕ) : ∃ (A : Φ.K.Mod _) (Z : Posn → _), (∀ u, Φ.Near S u D A (Z u)) ∧ (Φ.NearlyIntegral S p n (X n) ∧ D ≤ n →
      len A (lat (X n) ⊔ ball D) ≤ (n : ℝ)⁻¹ ∧ len (lat (X n)) (A ⊔ ball D) ≤ (n : ℝ)⁻¹ ∧
        ∀ θ ≥ (n : ℝ)⁻¹, ∀ u, ∀ᶠ s in cells Q S, ∀ x : Local Φ p, Φ.weight u s * exc ⊤ ((x.red θ (Z u s)).map .fst) ≤ (n : ℝ)⁻¹) := by
    by_cases h : Φ.NearlyIntegral S p n (X n) ∧ D ≤ n; swap
    · exact ⟨_, _, near_ball le_rfl d.le, (absurd · h)⟩
    obtain ⟨⟨A, Z, z, a, b, c⟩, l⟩ := h
    have := (z 0).le; have pos := inv_pos.2 (d.trans_le l)
    refine ⟨A, _, fun u => (z u).shallower d.le l, fun _ => ⟨le_trans (by gcongr) a, le_trans (by gcongr) b, fun θ t u => (c u).mono fun s c x => le_trans ?_ (c x)⟩⟩
    refine mul_le_mul_of_nonneg_left ?_ (Φ.weight_nonneg ..)
    simp only [excess_of_ge₂ le_top, rk_top, x.red_apply, ← test_eq_rk _ _ pos, ← test_eq_rk _ _ (pos.trans_le t)]
    exact sub_le_sub_left (test_le_test _ pos t (x.point.mono le_sup_left)) _
  choose A Z z k using k
  replace k := ((h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop D)).mono k).filter_mono Nat.hyperfilter_le_atTop
  have t := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  refine Germ.keeps (Z := fun s => Z s.1 s.2.1 s.2.2) ⟨A, ?_, z⟩ fun θ q => .of_forall fun ε r => eventually_gauge.2 ?_
  · rw [← e, ← limRed_lat]
    exact le_antisymm ((limRed_le_iff d fun n => (z n 0).le).2 (squeeze_zero' (.of_forall fun _ => len_nonneg ..) (k.mono fun _ h => h.1) t))
      ((limRed_le_iff d fun _ => lat_le_ball _).2 (squeeze_zero' (.of_forall fun _ => len_nonneg ..) (k.mono fun _ h => h.2.1) t))
  filter_upwards [k, t.eventually_le_const q, t.eventually_le_const r] with n k q r u using (k.2.2 θ q u).mono fun _ h x => (h x).trans r

end RankTwoForms.Integers.HugePrime
