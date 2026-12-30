import Gln.GaussianModel.RankTwo.Points.Rows.Mean
import Gln.GaussianModel.RankTwo.Points.Rows.LengthLimits

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Lin.Sub ValuedField Rows Finset Lattices
open GaussianFoundations.Motives (Qbar on_redAt)
variable {κ α Ω : Type} [Finite κ] {Θ d ε : ℝ}

namespace Rows
variable {K : Lin} [Tensor K] [ValuedField K] {Y Z : K.Mod κ}

theorem length_le_excess (p : 0 < Θ) (y : Y ≤ ball 0) (s : Finset α) (A B : α → K.Sub κ) : len Y (Z ⊔ s.inf fun a => ball Θ ⊔ sub (B a)) ≤
    Θ * (exc (fibMod Θ Y) (fibMod Θ Z ⊔ s.inf fun a => redMod Θ (A a)) + ∑ a ∈ s, exc (A a) (B a)) := by
  have b : ball Θ ≤ s.inf fun a => ball Θ ⊔ sub (B a) := by simp
  have : exc (s.inf fun a => redMod Θ (A a)) (fibMod Θ (s.inf fun a => ball Θ ⊔ sub (B a))) ≤ ∑ a ∈ s, exc (A a) (B a) := by
    clear b
    induction s using cons_induction with
    | empty => simp
    | cons a s _ k =>
      rw [inf_cons, inf_cons, sum_cons, fibMod_inf le_sup_left, sup_comm, fibMod_sup_ball .., fibMod_sub]
      exact (excess_inf_inf ..).trans (add_le_add ((redMod Θ).excess_spec_le ..) k)
  rw [← div_le_iff₀' p, ← sup_of_le_left (le_sup_of_le_right (a := Z) b)]
  nth_rw 1 [← inf_of_le_left y, ← excess_fibMod ..]
  refine (excess_triangle₄ ..).trans (add_le_add_right (le_trans ?_ this) _)
  grw [← excess_sup_right_le (s.inf _) _ (fibMod Θ Z), sup_comm]
  exact excess_mono₃ le_rfl (sup_le (Lax.mono _ le_sup_right) (Lax.mono _ le_sup_left))

theorem excess_le_length (p : 0 < Θ) (y : Y ≤ ball 0) (z : Z ≤ ball 0) (w : Y ≲ Z) (A B : K.Sub κ) :
    Θ * (exc (fibMod Θ Y) (fibMod Θ Z ⊔ redMod Θ A) - exc B A) ≤ len Y (Z ⊔ sub B) := by
  refine le_trans ?_ (len_mono_right Y (le_sup_left (b := ball Θ)))
  rw [← le_div_iff₀' p, sub_le_iff_le_add]
  nth_rw 2 [← inf_of_le_left y]
  rw [← excess_fibMod .., fibMod_sup z, fibMod_sub]
  grw [← (redMod Θ).excess_spec_le B A, ← excess_sup_right_le (redMod Θ B) _ (fibMod Θ Z)]
  simp only [sup_comm (fibMod Θ Z)]; exact excess_triangle₄ ..

theorem excess_sup_pow_right {K : Lin} [Tensor K] {S} {X : K.Sub κ} {A B : K.Sub Unit} (x : On S X) (a : On Sᶜ A) (b : On Sᶜ B) :
    exc (X ⊔ A.pow κ) (X ⊔ B.pow κ) = (Nat.card κ - rk X) * exc A B := by
  rw [exc, ← sup_sup_distrib_left, ← pow_sup, rk_sup_pow (by sites), rk_sup_pow (by sites), exc]; ring

theorem Depth.zeros_le {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (D : Depth W) {Q : Width τ} [Q.Linear] {Φ : Frame W Q}
    {s : Finset α} {c} {A : α → L.Sub Unit} (e : 0 ≤ ε) (l : ε ≤ Nat.card κ) (h : ∀ j, OnRow D.p (c j)) (a : ∀ j, On Φ.sitesᶜ (A j)) :
    zeros κ (D.acts Φ) ε s c (fun j => D.red (A j)) ≤ s.inf fun j => D.red ((Φ.jet κ (c j) ε).ker ⊔ (A j).pow κ) := inf_mono_fun fun j _ => by
  have p : Powers (IntegralAtPrime W D.p) (c j) := let ⟨_, k, e⟩ := (h j).exists_powers (W := W); e ▸ (powers_intEmb _).mul k
  have := (D.acts Φ).polys_inf_preimage (κ := κ) p e (Nat.card κ).cast_nonneg (D.stable Φ (on_redAt (a j)))
  simp only [Acts.kernel, Acts.polys_eq_top _ le_rfl, top_inf_eq] at this
  rw [this, Depth.acts, ← Φ.redAt_ker_jet _ _ _ p e l, ← Lax.map_pow]
  exact sup_le (Lax.mono _ le_sup_left) (Lax.mono _ le_sup_right)

theorem Depth.IsBound.error {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {D : Depth W} {Q : Width τ} [Q.Linear] {Φ : Frame W Q}
    {A Y Z t n φ} {P : Prop} {z : ℕ → Qbar} (h : D.IsBound Φ A Y Z ε t n φ) (c : ∀ z, Continuous (A · z)) (p : 0 ≤ Θ) (k : P) :
    let ψ (x j) := (Q.scale * φ x - Θ * exc Y (Z ⊔ D.red (A (basis x.1) (z j))))⁺
    (∀ j, Measurable (ψ · j)) ∧ (∀ x j, |ψ x j| ≤ Q.scale * t) ∧ P := by
  refine ⟨fun j => ((h.measurable.const_mul _).sub (.const_mul ?_ _)).posPart, fun x j => ?_, k⟩
  · exact (continuous_excess₃ continuous_const (continuous_const.sup (D.red.continuous.comp (c _)))).measurable.comp (measurable_basis.comp measurable_fst)
  have := Q.scale_nonneg
  rw [abs_of_nonneg (posPart_nonneg _)]
  exact sup_le ((sub_le_self _ (mul_nonneg p (exc_nonneg ..))).trans (by grw [(h.mem x).2])) (mul_nonneg this ((h.mem x).1.trans (h.mem x).2))

end Rows

namespace Far
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {l : Filter F.Pt} {B : F.Pt → F.K.Sub Unit} {Q : Width τ}

theorem valueOf_gaussPt (A : F.I → G → Qbar → L.Sub κ) (g n) :
    F.valueOf A (F.gaussPt g n) = F.limit.lim fun i => A i (basis (farLine (F.p i) (g i))) (gaussRoot (F.p i) ^ n i) :=
  congrArg (F.limit.lim ·) (funext fun _ => onFar_gaussAt ..)

theorem IsRandomRow.mean_le {w : Weight Ω} {g} (h : F.IsRandomRow w g) {u : Ω × (F.I → ℕ) → ℝ} {ψ : F.I → _ → ℕ → ℝ} {C c : ℝ}
    (k : ∀ᶠ i in F.𝒰, (∀ j, Measurable (ψ i · j)) ∧ (∀ x j, |ψ i x j| ≤ C) ∧ (edgeMean (F.p i) fun x => slopes (F.p i) (ψ i x)) ≤ c)
    (le : ∀ᶠ x in (w.prod F.index).ae, ∀ᶠ i in F.𝒰, u x ≤ ψ i (farLine (F.p i) (g x.1 i), g x.1 i) (x.2 i)) (b : Bdd u) : w.prod F.index u ≤ c := by
  obtain ⟨φ, m, a, e⟩ : ∃ φ : F.I → _ → ℕ → ℝ, (∀ i j, Measurable (φ i · j)) ∧ (∀ i x j, |φ i x j| ≤ C) ∧ ∀ᶠ i in F.𝒰, φ i = ψ i := by
    classical
    obtain ⟨s, m, k⟩ := k.exists_mem
    obtain ⟨j, n⟩ := nonempty_of_mem m
    have := fun i => k (if i ∈ s then i else j) (by split <;> assumption)
    exact ⟨_, fun i => (this i).1, fun i => (this i).2.1, mem_of_superset m fun i m => by simp [m]⟩
  refine le_trans ?_ (le_of_tendsto (h (fun i x => slopes (F.p i) (φ i x)) (fun i => ?_) C fun i x => Weight.abs_le_const _ (a i x))
    ((k.and e).mono fun i h => by rw [h.2]; exact h.1.2.2))
  · refine ((w.prod F.index).mono_ae (g := fun x : Ω × (F.I → ℕ) => ultrafilterLimitMean F.𝒰 fun i => φ i (farLine (F.p i) (g x.1 i), g x.1 i) (x.2 i)) (le.mono fun x le => ?_) b
      ⟨C, fun _ => Weight.abs_le_const _ fun _ => a ..⟩).trans_eq 
      (by rw [Weight.prod_apply]; exact w.congr fun ω => Weight.ulim_ultrafilterLimitMean_comm (fun i => slopes (F.p i)) (.of_forall fun i => a i (farLine (F.p i) (g ω i), g ω i)))
    exact ge_of_tendsto (tendsto_ultrafilterLimitMean_of_le (.of_forall fun _ => a ..)) ((le.and e).mono fun i h => by rw [h.2]; exact h.1)
  · simp only [slopes, Weight.map_apply, Weight.uniform_apply]; exact (measurable_sum _ fun _ _ => m ..).div_const _

theorem Row.len_le [Fintype α] (ρ : F.Row l Ω α) (Φ : Frame W Q) {Y Z : F.K.Mod κ} (y : Y ≤ ball 0) (p : 0 ≤ Θ) (ω) :
    len Y (Z ⊔ ρ.van Φ κ ε B Θ ω) ≤ Θ * Nat.card κ :=
  len_le_mul_card p (le_sup_of_le_right (Finset.le_inf fun _ _ => le_sup_of_le_left (by simpa using (twist Θ).mono y)))

instance [Q.Linear] (Φ : Frame W Q) (c : F.I → Qbar) : HasLim fun i => (Φ.jet κ (c i) ε).ker := .of_on Φ.finite.countable fun _ => Φ.on_jet.preimage (Class.bot _)

theorem excess_explicit_le [Q.Linear] (Φ : Frame W Q) (e : 0 ≤ ε) (l : ε ≤ Nat.card κ) (c) {X : F.I → L.Sub Unit} [HasLim X] {B} (x : ∀ i, On Φ.sitesᶜ (X i))
    (b : On Φ.sitesᶜ B) : exc (F.limit.lim fun i => (Φ.jet κ (c i) ε).ker ⊔ (X i).pow κ) (F.explicit Φ κ ε c ⊔ B.pow κ) ≤ ε * dist B (F.limit.lim X) := by
  have on : ∀ᶠ i in F.𝒰, On Φ.sites (Φ.jet κ (c i) ε).ker := .of_forall fun _ => Φ.on_jet.preimage (Class.bot _)
  rw [F.limit.lim_sup_pow disjoint_compl_right on (.of_forall x), explicit, excess_sup_pow_right (F.limit.on_lim on) (F.limit.on_lim (.of_forall x)) b,
    F.limit.rk_lim_eq (c := Nat.card κ - ε) (tendsto_const_nhds.congr fun i => by
      simpa [Acts.kernel, Acts.polys_eq_top] using (Φ.rk_kernel (κ := κ) (.adm (c i)) e l le_rfl).symm), sub_sub_cancel, dist_comm]
  grw [excess_le_dist₂]

theorem Algebraic.nonneg (h : F.Algebraic l B d) : 0 ≤ d :=
  le_of_forall_pos_le_add fun δ p => let ⟨_, _, t, _⟩ := h 1 one_pos δ p; t.nonneg zero_le_one fun i => (F.p i).2.pos

theorem Algebraic.bezout [b : HasLim B] (h : F.Algebraic l B d) : F.Bezout l B d := by
  intro Θ hΘ M η hη k hk Y y Z z kill
  obtain ⟨δ, o, small⟩ := exists_pos_mul_lt hη (k + Θ * (M + Θ + 2))
  obtain ⟨Λ, hΛ, main⟩ := price_exists_exc_red_bezout_bound W F.tendsto hΘ M (div_nonneg hk hΘ.le) o
  obtain ⟨A, formula, tilt, near⟩ := h Λ hΛ δ o
  obtain ⟨e, he, main⟩ := main (add_nonneg h.nonneg o.le) formula tilt
  obtain ⟨T⟩ := F.nonempty_atDepth hΘ
  obtain ⟨Y', Z', S₁, s₁, ty, tz, pair⟩ := T.exists_pair y z hk kill
  obtain ⟨⟨S₂, s₂, a⟩, S₃, s₃, b⟩ := And.intro formula.on b.out
  refine ⟨S₁ ∪ S₂ ∪ S₃, (s₁.union s₂).union s₃, e ⊓ 1, by positivity, fun {Q} _ Φ dis κ _ card ε hε thin Ω α _ ρ mass => ?_⟩
  simp only [Set.disjoint_union_right, le_inf_iff] at dis thin
  have σ : 0 < Q.scale := pos_of_mul_pos_right (by linarith : 0 < Nat.card κ * Q.scale) (by simp)
  have hM : 0 ≤ M := le_trans (by positivity) mass
  have a (i B z) := On.compl (a i B z) dis.1.2
  have fits : ε + Θ / Q.scale ≤ Nat.card κ := by field_simp; linarith
  have fits' : ε ≤ Nat.card κ := le_trans (le_add_of_nonneg_right (by positivity)) fits
  obtain ⟨φ, main⟩ := (((main Φ σ a ε hε thin.1 _ mass).and T.eq).mono fun i h => h.1 (T.D i) (congrArg _ h.2.1) (Y' i) (Z' i)
    (On.compl (pair i).1 dis.1.1) (On.compl (pair i).2.1 dis.1.1) (by rw [h.2.2.2, div_mul_cancel₀ _ hΘ.ne']; exact (pair i).2.2 Φ σ)).choice
  suffices (ρ.mean.prod F.index fun x => (Q.scale * len (Y.pow κ) (Z.pow κ ⊔ ρ.van Φ κ ε B Θ x.1) -
      Θ * len Y (Z ⊔ sub (B (F.gaussPt (ρ.basis x.1) x.2))))⁺ / Θ - (M + Θ + 1) * δ) ≤ k / Θ * (d + δ) + δ by
    simp only [Weight.prod_apply, Weight.map_sub, Weight.div_const, Weight.const, Weight.IsMean.mass_eq, one_mul] at this
    field_simp at this; linarith
  refine ρ.random.mean_le (ψ := fun i x j => (Q.scale * φ i x - Θ * exc (Y' i) (Z' i ⊔ (T.D i).red (A i (basis x.1) (gaussRoot (F.p i) ^ j))))⁺)
    (C := Q.scale * (ε + Θ / Q.scale)) ?_ ?_ (((Bdd.of_le (g := fun _ => Q.scale * (Θ * Nat.card κ)) (fun _ => posPart_nonneg _) fun x =>
      sup_le ((sub_le_self _ (mul_nonneg hΘ.le (len_nonneg ..))).trans ?_) (by positivity)).div_const _).sub (.const _))
  · exact (main.and T.eq).mono fun i h => h.2.1 ▸ h.1.1.error (formula.continuous i) hΘ.le h.1.2
  swap
  · grw [ρ.len_le Φ (by grw [y, ball_pow]) hΘ.le]
  have fst : Tendsto Prod.fst (ρ.mean.prod F.index).ae ρ.mean.ae := by rw [Tendsto, ← Weight.ae_map, Weight.prod_fst]
  filter_upwards [fst.eventually (eventually_all.2 ρ.onRow), fst.eventually (eventually_all.2 fun a => (ρ.mem a).eventually near), ρ.gauss.eventually near]
    with ⟨ω, n⟩ row close gauss
  dsimp only at row close gauss ⊢
  let X (j i) := onFar (F.p i) (A i) (ρ.basis ω i) (ρ.dir ω j i)
  let E (j i) := (Φ.jet κ (ρ.dir ω j i) ε).ker
  have := formula.hasLim
  have t₁ := (ty.pow κ).exc ((tz.pow κ).sup (.finsetInf (X := fun i j => (T.D i).red (E j i ⊔ (X j i).pow κ)) univ fun j => T.tends_red _))
  have t₂ := ty.exc (tz.sup (T.tends_red fun i => A i (basis (farLine (F.p i) (ρ.basis ω i))) (gaussRoot (F.p i) ^ n i)))
  have l₁ := length_le_excess (Y := Y.pow κ) (Z := Z.pow κ) hΘ (by grw [y, ball_pow]) univ (fun j => F.limit.lim fun i => E j i ⊔ (X j i).pow κ)
    fun j => F.explicit Φ κ ε (ρ.dir ω j) ⊔ (B fun i => (ρ.basis ω i, ρ.dir ω j i)).pow κ
  grw [sum_le_card_nsmul _ _ (ε * δ) fun j _ => ?_] at l₁
  · have l₂ := excess_le_length hΘ y z ⟨k, kill⟩ (F.valueOf A (F.gaussPt (ρ.basis ω) n)) (B (F.gaussPt (ρ.basis ω) n))
    grw [excess_le_dist₂ (B _), gauss] at l₂
    rw [valueOf_gaussPt] at l₂
    rw [Lax.map_pow, Lax.map_pow, card_univ, nsmul_eq_mul, ← Row.van] at l₁
    filter_upwards [((t₁.const_mul Q.scale).sub (t₂.const_mul Θ)).eventually_const_le (sub_lt_self _ o), main, T.eq, eventually_all.2 row,
      formula.basis] with i t h e row inv
    have l₃ := h.1.zeros_le (a i) (On.compl (pair i).1 dis.1.1) (On.compl (pair i).2.1 dis.1.1) hε.le (by positivity) inv
      (e.2.2.trans (div_mul_cancel₀ _ σ.ne').symm).le (ρ.basis ω i) κ (s := univ) (c := (ρ.dir ω · i)) fits le_rfl fun j => e.1 ▸ row j
    grw [(T.D i).zeros_le hε.le fits' (fun j => e.1 ▸ row j) fun _ => a ..] at l₃
    rw [congrArg farMat e.1, congrArg farDir e.1, congrArg farLine e.1] at l₃
    grw [l₃] at t
    rw [sub_le_iff_le_add, div_le_iff₀ hΘ]
    refine sup_le ?_ (by positivity)
    grw [← le_posPart, ← t, l₁, ← l₂, ← mass]; linarith
  exact (excess_explicit_le Φ hε.le fits' _ (fun _ => a ..) (On.compl (b _) dis.2)).trans (mul_le_mul_of_nonneg_left (close j) hε.le)

end Far
end RankTwoForms.Points
