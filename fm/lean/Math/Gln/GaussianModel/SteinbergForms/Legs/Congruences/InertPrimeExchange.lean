import Gln.GaussianModel.SteinbergForms.Legs.Congruences.InertPartialFrobenius
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Embeddings

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology Matrix NumberField
open Filter hiding Germ map
open Heights (large large_iff)
open scoped ComplexOrder MatrixOrder

section
variable {V W ι α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] {A : Torus V ι} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]
  {G H : Matrix ι ι ℂ}

theorem vol_mono (p : G.PosDef) (l : (H - G).PosSemidef) : A.vol Λ G ≤ A.vol Λ H := by
  classical
  obtain ⟨S, u, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 p.isStrictlyPositive
  lift S to (Matrix ι ι ℂ)ˣ using u
  obtain ⟨T, t, rfl⟩ : ∃ T, 1 ≤ T ∧ star S.1 * T * S = H := ⟨star S⁻¹.1 * H * S⁻¹.1, by simpa [← mul_assoc, ← star_mul, -coe_units_inv] using star_left_conjugate_le_conjugate (Matrix.le_iff.2 l) S⁻¹.1,
    by simp [← mul_assoc, ← star_mul, -coe_units_inv]⟩
  have h : T.IsHermitian := (zero_le_one.trans t).isSelfAdjoint
  have : 1 ≤ T.det := h.det_eq_prod_eigenvalues ▸ Finset.one_le_prod₀ fun i _ => Complex.real_le_real.2 ((CFC.one_le_iff (R := ℝ) T h).1 t _ (h.eigenvalues_mem_spectrum_real i))
  refine mul_le_mul_of_nonneg_left (Complex.re_le_re ((le_mul_of_one_le_right p.det_pos.le this).trans_eq ?_)) ENNReal.toReal_nonneg
  simp only [det_mul]; ring

theorem cls_le [A.HasCM] {p R} [CommRing R] {X : Scheme A Λ p R} (d : X.State) (g : A.Ample Λ G) (h : A.Ample Λ H) {t : ℝ} (l : (t • H - G).PosSemidef) :
    d.cls G ≤ t * d.cls H := le_of_not_gt fun k => by
  obtain ⟨u, a, b⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (near_lt (f := (· * d.cls H)) k)
  obtain ⟨q, m⟩ := exists_rat_btwn (show t < u from a)
  have := d.cls_nonneg ((h.rational.smul q).sub g.rational) (by convert (h.posDef.posSemidef.smul (sub_nonneg.2 m.1.le)).add l using 1; module)
  rw [Rat.cast_smul_eq_qsmul, map_sub, map_smul, sub_nonneg, Rat.smul_def] at this
  exact this.not_gt (b m)

abbrev reweight (y : Problem W ι α) {t : ℝ} (p : 0 < t) : Problem W ι α :=
  { y with weight i := t * y.weight i, weight_pos i := mul_pos p (y.weight_pos i), order a := t * y.order a }

theorem of_reweight {x : Problem V ι α} {y : Problem W ι α} {P σ Δ δ c t} (p : 0 < t) (h : (reweight y p).Specialises P σ x Δ δ c) : y.Specialises P σ x Δ δ c :=
  let ⟨K, m, m', C, z, h⟩ := h
  ⟨K, m, m', C, z, h.mono fun _ ⟨n, a, b, g, r, ρ, c, d, e⟩ => ⟨n, a, b, g, r, ρ, c, d, fun F i => let ⟨a, b, c⟩ := e F i
    ⟨a, b, fun a s v => c a s fun k => (v k).imp fun G h => ⟨h.1, fun d l => h.2.1 d (lt_of_mul_lt_mul_left (by
      simpa only [Finsupp.weight_apply, Finsupp.mul_sum, mul_smul_comm, mul_assoc] using l) p.le), h.2.2⟩⟩⟩⟩

end

variable [Datum] {α : Type} [Finite α] {s s' : Set Col} {δ : ℝ}

theorem exists_inertField : ∃ K, ∀ᶠ P in large, let Q : QPlace := { P with K }; Q.Unramified ∧
    (∀ s (Λ : Submodule ℤ D) [Λ.IsLattice ℚ], Standard P.p Λ → Nonempty (Abelian.Model (point s) Λ Q)) ∧
    ∀ φ, P.Frobenius 1 φ → (∀ σ : M →+* Qbar, φ.comp σ = σ.comp (IsCMField.complexConj M : M →+* M)) → ∀ s s', Nonempty (Inert s s' Q) := by
  choose K h using fun s => (point s).exists_model Abelian.order
  obtain ⟨K', h'⟩ := exists_inert
  obtain ⟨L, a, b⟩ := ((eventually_all.2 fun s => eventually_ge_atTop (K s)).and (eventually_ge_atTop K')).exists
  obtain ⟨N, u⟩ := QPlace.eventually_unramified L
  obtain ⟨N', e⟩ := QPlace.eventually_separates M
  exact ⟨L, large_iff.2 ⟨N + N' + 2, fun P l => ⟨u _ le_rfl (show N < P.p by omega), fun s Λ _ k => h s _ (a s) Λ k.1 k.2, 
    fun φ => h' { P with K := L } φ b (show P.p ≠ 2 by omega) (e P (by omega))⟩⟩⟩

def inertField : Finset Qbar := exists_inertField.choose

theorem eventually_inert : ∀ᶠ P in large, ∀ φ, P.Frobenius 1 φ → (∀ σ : M →+* Qbar, φ.comp σ = σ.comp (IsCMField.complexConj M : M →+* M)) →
    ∀ s s', Nonempty (Inert s s' { P with K := inertField }) := exists_inertField.choose_spec.mono fun _ h => h.2.2

open Classical in
structure Exchange {P : QPlace} (I : Inert s s' P) (t ε : ℝ) (y x : Problem D Ix α) : Prop where
  torus : y.A = point s
  frame : y.frame = 1
  source : Standard P.p y.Λ
  target : Standard P.p x.Λ
  carries : Carries y.Λ x.Λ P.p I.twist.1
  back : Carries x.Λ y.Λ P.p I.twist⁻¹.1
  tame (a : α) : y.Λ.mkQ (y.site a) ∈ tame y.Λ P.p
  site (a : α) : ∀ᶠ d in near I.twist.1, toTame x.Λ P.p (y.site a * d) = toTame x.Λ P.p (x.site a)
  weight (i : Ix) : y.weight i = if i.1 ∈ symmDiff s s' then x.weight i / P.p else x.weight i
  order (a : α) : y.order a = x.order a / t
  lower (a : Mats) : quad s' x.H (a * realMat I.twist.1) ≤ t * quad s y.H a
  upper (a : Mats) : t * quad s y.H a ≤ (1 + ε) * quad s' x.H (a * realMat I.twist.1)

set_option maxHeartbeats 400000 in
open Classical in
theorem Exchange.exists_partial {P} {I : Inert s s' P} {t ε} {y x : Problem D Ix α} (E : Exchange I t ε y x) (p : 0 < t) (torus : x.A = point s') (frame : x.frame = 1)
    (col : Columns x.H) (two : ∀ i j, i.1 = j.1 → x.weight i = x.weight j) (tm : ∀ a, x.Λ.mkQ (x.site a) ∈ Abelian.tame x.Λ P.p)
    (mod : ∀ s (Λ : Submodule ℤ D) [Λ.IsLattice ℚ], Standard P.p Λ → Nonempty (Abelian.Model (point s) Λ P)) :
    ∃ (Y : Abelian.Model y.A y.Λ P) (X : Abelian.Model x.A x.Λ P) (φ : Y.fibre.Hom X.fibre) (q u : _),
      IsPartial (y := reweight y p) φ q t ∧ Related P q t (reweight y p) x u ∧ 1 ≤ u ∧ u ≤ (1 + ε) ^ Fintype.card Ix := by
  obtain @⟨A', _, Λ', _, H', amp', _, _, w', pw', site', _⟩ := x
  obtain @⟨A, _, Λ, _, H₁, amp, _, _, w, pw, site, _⟩ := y
  have eA := E.torus
  have ew := E.weight
  dsimp only at torus frame eA ew two
  subst torus eA
  obtain ⟨X⟩ := mod s Λ E.source
  obtain ⟨Y⟩ := mod s' Λ' E.target
  obtain ⟨φ, mul, bij, fin, len, cls, η, η', ψ, ⟨a, sa⟩, ⟨b, sb⟩, e, as⟩ := I.exists_hom X Y E.source E.target E.carries E.back
  obtain ⟨G, k, k0, aG, -, qG, vG, dG⟩ := cls H' amp' col
  have qs (s) (r : ℝ) (H a) : quad s (r • H) a = r * quad s H a := by simp [quad, herm, smul_mulVec]
  rw [← Nat.cast_smul_eq_nsmul ℝ] at qG
  have psd {G H} {r r' : ℝ} (g : (point s).Ample Λ G) (h : (point s).Ample Λ H) (l : ∀ a, r * quad s G a ≤ r' * quad s H a) : (r' • H - r • G).PosSemidef :=
    have i := (h.posDef.1.smul (.all r')).sub (g.posDef.1.smul (.all r))
    .of_dotProduct_mulVec_nonneg i ((coords s).surjective.forall.2 fun a => Complex.nonneg_iff.2 ⟨by simpa [quad, herm, sub_mulVec, smul_mulVec] using l a, (im_herm_self i _).symm⟩)
  have lo := psd (r := 1) (r' := k * t) aG amp fun a => by rw [qG, qs]; linear_combination (k : ℝ) * E.lower a
  have hi := psd (r := k * t) (r' := 1 + ε) amp aG fun a => by rw [qG, qs]; linear_combination (k : ℝ) * E.upper a
  rw [one_smul] at lo
  let S : Finset Ix := (symmDiff s s').toFinset ×ˢ .univ
  have q (i) : (powers P S i : ℕ) = if i.1 ∈ symmDiff s s' then P.p else 1 := by simp [coe_powers, S, -Set.toFinset_symmDiff]
  rw [len, show P.p ^ _ = Fintype.card (Box (powers P S)) by rw [card_powers, Finset.card_product, Set.ncard_eq_toFinset_card', Finset.card_fin, mul_comm],
    Torus.vol_nsmul, mul_left_comm] at vG
  have v0 := mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := Box (powers P S)))) ((point s').vol_pos (Λ := Λ') amp'.posDef)
  have ad {L : Germ Ix Ix Qbar} {w : Ix → ℝ} (p : ∀ i, 0 < w i) (two : ∀ i j, i.1 = j.1 → w i = w j) (h : ∀ i d, coeff d (L i) ≠ 0 → ∀ j ∈ d.support, j.1 = i.1) : Adapted w L :=
    adapted_of p fun i d n => (Finsupp.ne_iff.1 fun e : d = 0 => n (by simp [e])).imp fun j k => ⟨k, (two _ _ (h i d n j (Finsupp.mem_support_iff.2 k))).ge⟩
  refine ⟨X, Y, φ, powers P S, _, ⟨bij.1, fun a h => ?_, fin, fun d => ?_, E.frame, frame,
    η, η', ψ, a, b, e, by simpa only [q] using as, ad (fun i => mul_pos p (pw i)) (fun i j e => congrArg (t * ·) (by simp only [ew, e, two i j e])) sa,
      ad pw' two sb⟩,
    ⟨p, funext fun a => (congrArg (t * ·) (E.order a)).trans (mul_div_cancel₀ _ p.ne'), fun i => ?_, (div_mul_cancel₀ _ v0.ne').symm, tm, E.tame⟩,
    (one_le_div v0).2 ?_, (div_le_iff₀ v0).2 ?_⟩
  · obtain ⟨d, a, b⟩ := ((mul (site a)).and (E.site a)).exists
    rw [← toTame_eq h, a.trans b, toTame_eq (tm _)]
  · have := cls_le d aG amp lo
    rw [← d.Θ_eq aG, ← d.Θ_eq amp, ← dG, mul_assoc] at this
    exact le_of_mul_le_mul_left (((d.push φ).Θ_nsmul amp' k0).ge.trans this) (by positivity)
  · simp only [q, mul_assoc, ew]; split_ifs <;> simp [P.prime.ne_zero]
  · have := vol_mono (A := point s) (Λ := Λ) aG.posDef lo
    rw [vG, Torus.vol_smul, mul_pow, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by positivity)
  · have := vol_mono (A := point s) (Λ := Λ) (amp.posDef.smul (by positivity)) hi
    rw [Torus.vol_smul, Torus.vol_smul, vG, mul_pow, mul_assoc, mul_left_comm ((1 + ε) ^ _)] at this
    exact le_of_mul_le_mul_left this (by positivity)

open Classical in
theorem Exchange.specialises (α : Type) [Finite α] (s') (δ0 : 0 < δ) (δ1 : δ ≤ 1) : ∀ᶠ ε in 𝓝[>] 0, ∀ x : Problem D Ix α, x.A = point s' → x.frame = 1 → Columns x.H →
    (∀ i j, i.1 = j.1 → x.weight i = x.weight j) → ∀ t₀ > 0, ∃ h > 0, ∀ᶠ P in large,
      ∀ s (I : Inert s s' { P with K := inertField }) t y, t₀ ≤ t → Exchange I t ε y x → y.Specialises P (.id _) x h δ t := by
  obtain ⟨u, u1, H⟩ := specialises_of_partial D D Ix α δ0 δ1
  filter_upwards [near_lt (f := fun ε => (1 + ε) ^ Fintype.card Ix) (a := 0) (b := u) (by simpa)] with ε small x torus frame col two t₀ p
  obtain ⟨h, h0, N, H⟩ := H x t₀ p
  refine ⟨h, h0, ?_⟩
  filter_upwards [exists_inertField.choose_spec, tendsto_comap.eventually_gt_atTop N, eventually_all.2 fun a => Heights.eventually_tame x.Λ (x.site a)]
    with P ⟨un, mod, _⟩ big tm s I t y le E
  obtain ⟨_, _, _, _, _, a, b, c, d⟩ := E.exists_partial (p.trans_le le) torus frame col two tm mod
  exact of_reweight (P := { P with K := inertField }) _ (H (P := { P with K := inertField }) big un le a b c (d.trans small.le))

end SteinbergForms.Legs.Congr
