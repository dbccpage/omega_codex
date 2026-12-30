import Gln.GaussianModel.SteinbergForms.Local.Residue.BallCoordinates

noncomputable section
namespace SteinbergForms.Local
open Maass SteinbergRankThree SteinbergRankThree.Half Filter
open Fintype (card)

variable [SteinbergRankThree.Datum] {σ : Scale} {ι α S : Type} [Fintype ι] {Y : Set S} {u : α → S → Cl} {U : S → ℝ → Set (Pt ι)} {C : ℝ}

namespace Residue
open MvPolynomial Topology
open SteinbergRankThree.Datum (ℓ)

omit [Fintype ι] in
theorem eventually_descends (P : MvPolynomial (ι ⊕ α) Cl) : ∀ᶠ z : Finset α × Coef × ℕ in atTop ×ˢ atTop ×ˢ atTop,
    ∃ Φ : MvPolynomial ι (MvPolynomial z.1 z.2.1.int), ∀ (w : α → Cl) (x : ι → ℂ_[ℓ]),
      aeval x (MvPolynomial.map (aeval fun a : z.1 => w a).toRingHom Φ) = ℓ ^ z.2.2 * aeval (Sum.elim x fun a => (w a : ℂ_[ℓ])) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have l : ∀ᶠ m : ℕ in atTop, ‖(ℓ : Cl) ^ m * c‖ ≤ 1 :=
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_p Cl).trans_lt inv_p_lt)).mul_const c).norm.eventually_le_const (by simp)
    filter_upwards [((Coef.eventually_mem c).prod_mk l).prod_inr _] with z ⟨m, l⟩
    exact ⟨MvPolynomial.C (MvPolynomial.C ⟨_, mul_mem (pow_mem (natCast_mem _ _) _) m, l⟩), fun w x => by simp [Algebra.algebraMap_ofSubsemiring_apply]⟩
  | add _ _ a b => filter_upwards [a, b] with z ⟨f, a⟩ ⟨g, b⟩ using ⟨f + g, by simp only [map_add, a, b, mul_add, implies_true]⟩
  | mul_X _ j h =>
    obtain j | a := j
    · filter_upwards [h] with z ⟨f, h⟩ using ⟨f * X j, fun w x => by simp only [map_mul, h]; simp [mul_assoc]⟩
    filter_upwards [h, (eventually_ge_atTop ({a} : Finset α)).prod_inl _] with z ⟨f, h⟩ m
    exact ⟨f * MvPolynomial.C (X ⟨a, by simpa using m⟩), fun w x => by simp only [map_mul, h]; simp [mul_assoc, PadicComplex.coe_eq]⟩

theorem eventually_family {φ : Type} [Fintype φ] (sat : Saturated Y u) (P : ι ⊕ φ → MvPolynomial (ι ⊕ α) Cl)
    (H : ∀ y ∈ Y, ∀ x ∈ cube ι, (∀ j, ‖aeval (Sum.elim x fun a => (u a y : ℂ_[ℓ])) (P j)‖ ≤ 1) →
      (∀ j, ‖x j‖ < 1) ∧ ∀ j, ‖aeval (Sum.elim x fun a => (u a y : ℂ_[ℓ])) (P (.inr j))‖ < 1) :
    ∀ᶠ t : Finset α in atTop, ∀ᶠ 𝕜 : Coef in atTop, ∃ n ≠ 0, ∃ Φ : ι ⊕ φ → MvPolynomial ι (MvPolynomial t 𝕜.int),
      Nonempty (Family ℓ n {q | ∀ y ∈ Y, aeval (fun a : t => u a y) q = 0} Φ) ∧ ∀ j (w : α → Cl) (x : ι → ℂ_[ℓ]),
        aeval x (MvPolynomial.map (aeval fun a : t => w a).toRingHom (Φ j)) / n = aeval (Sum.elim x fun a => (w a : ℂ_[ℓ])) (P j) := by
  have near (j) : ∀ᶠ z : Finset α × ℝ in atTop ×ˢ 𝓝[>] 0, ∀ (x : ι → Cl) (v w : α → Cl), (∀ j, ‖x j‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) → (∀ a, ‖w a‖ ≤ 1) →
      (∀ a ∈ z.1, ‖v a - w a‖ ≤ z.2) → ‖aeval (Sum.elim (fun j => (x j : ℂ_[ℓ])) fun a => (v a : ℂ_[ℓ])) (P j) -
        aeval (Sum.elim (fun j => (x j : ℂ_[ℓ])) fun a => (w a : ℂ_[ℓ])) (P j)‖ < 1 := by
    obtain ⟨s, L, p, h⟩ := exists_lipschitz (P j)
    filter_upwards [(eventually_ge_atTop s.toRight).prod_mk (Ioo_mem_nhdsGT (one_div_pos.2 p))] with z ⟨l, o⟩ x v w a b c d
    have e (w : α → Cl) : aeval (Sum.elim (fun j => (x j : ℂ_[ℓ])) fun a => (w a : ℂ_[ℓ])) (P j) = algebraMap Cl _ (eval (Sum.elim x w) (P j)) :=
      Eq.trans (by rw [Sum.comp_elim]; rfl) (aeval_algebraMap_apply ℂ_[ℓ] (Sum.elim x w) (P j))
    rw [e, e, ← map_sub, norm_algebraMap']
    exact ((h _ (Sum.rec a c)).2 _ (Sum.rec a b) _ o.1.le (Sum.rec (by simp [o.1.le]) fun a m => d a (l (by simpa)))).trans_lt ((lt_div_iff₀' p).1 o.2)
  obtain ⟨⟨s, δ⟩, near, p⟩ := ((eventually_all.2 near).and (eventually_mem_nhdsWithin.prod_inr _)).exists
  obtain ⟨Q, zero, h⟩ := sat.near s δ p
  refine ((eventually_all.2 fun j => eventually_descends (P j)).and (Q.eventually_all.2 fun q _ => eventually_descends (ι := ι) (rename .inr q))).curry.mono
    fun t k => k.curry.mono fun 𝕜 k => ?_
  obtain ⟨m, a, b⟩ := k.exists
  dsimp only at a b
  choose Φ a using a
  have z : (ℓ : ℂ_[ℓ]) ^ m ≠ 0 := mod_cast NeZero.ne (ℓ ^ m)
  replace a (j w x) := div_eq_of_eq_mul z ((a j w x).trans (mul_comm ..))
  simp only [← Nat.cast_pow] at a
  refine ⟨ℓ ^ m, NeZero.ne _, Φ, Family.nonempty 𝕜 (NeZero.ne _) fun ψ l o x int le => ?_, a⟩
  classical
  obtain ⟨w, hw, rfl⟩ : ∃ w : α → Cl, (∀ a, ‖w a‖ ≤ 1) ∧ (aeval fun a : t => w a) = ψ :=
    ⟨fun a => if m : a ∈ t then ψ (X ⟨a, m⟩) else 0, fun a => by dsimp only; split <;> simp [l], by ext; simp⟩
  have up (Φ : MvPolynomial ι (MvPolynomial t 𝕜.int)) (χ : _ →+* Cl) (x : ι → Cl) :
      aeval (fun j => (x j : ℂ_[ℓ])) (MvPolynomial.map χ Φ) = algebraMap Cl _ (Φ.eval₂ χ x) := by
    rw [← eval_map]; exact aeval_algebraMap_apply ℂ_[ℓ] x _
  obtain ⟨y, mem, d⟩ := h w hw fun q mem => by
    obtain ⟨Ψ, b⟩ := b q mem
    have e (w : α → Cl) : aeval (fun a : t => w a) (constantCoeff Ψ) = 0 ↔ eval w q = 0 := by
      have := b w fun _ => (0 : Cl)
      rw [up, eval₂_zero'_apply, aeval_rename, Sum.elim_comp_inr, show aeval (fun a => (w a : ℂ_[ℓ])) q = _ from aeval_algebraMap_apply ℂ_[ℓ] w q] at this
      rw [← map_eq_zero (algebraMap Cl ℂ_[ℓ]), show algebraMap Cl ℂ_[ℓ] (aeval _ (constantCoeff Ψ)) = _ from this, mul_eq_zero_iff_left z, map_eq_zero]; rfl
    exact (e w).1 (o _ fun y m => (e (u · y)).2 (zero q mem y m))
  have e (j) := congrArg norm (a j w fun j => x j)
  simp only [up, ← map_natCast (algebraMap Cl ℂ_[ℓ]), ← map_div₀, norm_algebraMap'] at e
  simp only [e] at le ⊢
  replace near (j) := near j x (u · y) w int (sat.le · y mem) hw d
  obtain ⟨p, q⟩ := H y mem (fun j => x j) (fun j => by simpa using int j) fun j => LocalThetaSections.le_of_near (near j).le (le j)
  exact ⟨by simpa using p, fun j => (LocalThetaSections.le_of_near ((norm_sub_rev ..).trans_le (le_max_left ..)) (le_max_right ..)).trans_lt (max_lt (near _) (q j))⟩

end Residue

open Residue in
open SteinbergRankThree.Datum (ℓ) in
variable (σ) in
theorem Presented.exists_reads (h : Presented Y u U C) (s : Saturated Y u) (p : 0 ≤ C) (_ : ∀ y ∈ Y, Antitone (U y)) (K : ℝ) :
    ∀ᶠ k in atTop, ∀ {κ : σ → Type} [∀ i, Fintype (κ i)] {b : ∀ i, κ i → Pt ι → ℂ_[ℓ]}, IsSystem k b → ∀ ν : ℝ,
      ∀ᶠ t : Finset α in atTop, ∃ (R : σ → ℕ) (a : PolyMat σ t (fun i => Fin (R i)) κ), (∃ c : ℝ, ∀ᶠ i in σ.𝒰, R i ≤ c * card (κ i)) ∧
        a.IsInt ∧ a.SlowOn ((fun y j => u j.1 y) '' Y) K ∧ ReadsOn Y U (C + 1) K ν b fun y => a.eval fun j => u j.1 y := by
  obtain ⟨Z, F, e, r, r', hZ, hF, r₀, r₁, r₂, V⟩ := h (K + C)
  have pos (j) := (hZ j).2
  let Ψ : ι ⊕ F → S × Pt ι → ℂ_[ℓ] := Sum.elim Z Subtype.val
  filter_upwards [eventually_radius (ι := ι) r₀ r₁ r₂, eventually_all.2 fun j => eventually_limits s.le (f := Ψ j) (j.rec (hZ · |>.1) (hF _ ·.2))]
    with k ⟨ϱ, ϱ₀, ϱ₁, ball⟩ lim κ _ b ⟨⟨τ, co, 𝕜₀, ser⟩, many⟩ ν
  rw [← PadicComplex.norm_extends] at ϱ₀ ϱ₁ ball
  choose P near using fun j => (lim j _ (polys_le_limits ϱ₀ ϱ₁ co)).2 _ (lt_min one_half_pos (zero_lt_negPower (Sum.elim e 0 j * (K + C))))
  have inside {x} (m : ((ϱ : ℂ_[ℓ])⁻¹ • τ) x ∈ Residue.cube ι) : ‖x‖ ≤ r := (ball x).1 (by rwa [Residue.mem_cube, norm_shrink co, div_le_one ϱ₀] at m)
  have strict {x} (l : ‖x‖ ≤ r') (j) : ‖((ϱ : ℂ_[ℓ])⁻¹ • τ) x j‖ < 1 :=
    (norm_le_pi_norm _ j).trans_lt (by rw [norm_shrink co, div_lt_one ϱ₀]; exact (ball x).2 l)
  refine (eventually_family s P fun y m x mem le => ?_).mono fun t k => ?_
  · obtain ⟨x, rfl⟩ := onto_cube ϱ₀ ϱ₁ co mem
    replace near (j) := ((near j (y, x) ⟨m, mem⟩).trans (min_le_left ..)).trans_lt one_half_lt_one
    replace le (j) := LocalThetaSections.le_of_near (near j).le (le j)
    obtain ⟨a, b⟩ := (V y m).1 x ⟨inside mem, fun f m => le (.inr ⟨f, m⟩), fun j => (le (.inl j)).trans (by simp)⟩
    exact ⟨strict a, fun j => (LocalThetaSections.le_of_near ((norm_sub_rev ..).trans_le (le_max_left ..)) (le_max_right ..)).trans_lt (max_lt (near (.inr j)) (b _ j.2))⟩
  obtain ⟨𝕜, ⟨n, n₀, Φ, ⟨G⟩, E⟩, le, mem⟩ := (k.and ((eventually_ge_atTop 𝕜₀).and (Coef.eventually_mem ϱ))).exists
  obtain ⟨L, hL⟩ := exists_nat_ge (max (K + 1) (K + ν * (K + C + 1)))
  obtain ⟨H, hH⟩ := exists_nat_ge (2 * G.a / ν)
  have cut (i : σ) (j : κ i) : ∃ f : MvPolynomial ι 𝕜.int, ∀ x, ((ϱ : ℂ_[ℓ])⁻¹ • τ) x ∈ Residue.cube ι →
      ‖b i j x - (f.map (algebraMap _ Cl)).aeval (((ϱ : ℂ_[ℓ])⁻¹ • τ) x)‖ ≤ pw (L * σ.N i) := by
    obtain ⟨f, m, h⟩ := ser i j
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact exists_truncation ϱ₀ ϱ₁ ((algebraMap Cl ℂ_[ℓ]).comp (algebraMap 𝕜.int Cl)) (fun c => (norm_algebraMap' ℂ_[ℓ] c.1).trans_le c.2.2)
      ⟨ϱ, mem, ((PadicComplex.norm_extends ℓ ϱ).ge.trans ϱ₁.le :)⟩ rfl (fun d => ⟨f d, le (m d).1, (m d).2⟩) h (zero_lt_negPower _)
  choose f hf using cut
  refine ⟨_, G.mat e ν (H + 1) L f, G.card_idx pos many, G.isInt_mat, G.slowOn_mat pos many n₀ H.succ_pos (le_of_max_le_left hL) ?_,
    G.readsOn hf (chart ϱ₀ ϱ₁ co) pos n₀ p (fun o => ?_) (le_of_max_le_right hL) (fun y m => ⟨(s.le · y m), fun _ h => h y m⟩) fun y m c o => ?_⟩
  · rintro _ ⟨y, m, rfl⟩; exact ⟨(s.le · y m), fun _ h => h y m⟩
  · push_cast; linarith [(div_le_iff₀ o).1 hH]
  replace near (j x mem) := ((near j (y, x) ⟨m, mem⟩).trans (min_le_right ..)).trans
    (negPower_le_negPower_iff.2 (mul_le_mul_of_nonneg_left o.2 (by cases j <;> simp [(pos _).le] : 0 ≤ Sum.elim e (0 : F → ℝ) j)))
  simp only [Residue.tube, E _ (u · y)]
  refine ⟨fun x i => ?_, fun x ⟨mem, l⟩ => ((V y m).2 c o).2 ?_⟩
  · obtain ⟨a, b, d⟩ := ((V y m).2 c o).1 i
    have mem (j) := (strict ((V y m).1 x ⟨a, b, fun j => (d j).trans (negPower_le_negPower_iff.2 (mul_le_mul_of_nonneg_left o.1 (pos j).le))⟩).1 j).le
    exact ⟨mem, fun j => LocalThetaSections.le_of_near ((norm_sub_rev ..).trans_le (near j x mem)) (j.rec d fun f => (b _ f.2).trans (by simp))⟩
  · replace l (j) := LocalThetaSections.le_of_near (near j x mem) (l j)
    exact ⟨inside mem, fun f m => (l (.inr ⟨f, m⟩)).trans (by simp), fun j => l (.inl j)⟩

end SteinbergForms.Local
