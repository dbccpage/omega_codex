import Gln.GaussianModel.SteinbergForms.Canonical.Twins.SectionsInLattice
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.SingleFibreBounds

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology

theorem cauchy {γ : ℝ} (γ₀ : 0 < γ) (γ₁ : γ ≤ 1) : ∃ e > 0, ∀ {α : Type*} (Good : ℝ → α → Prop) (x m g h : α → ℝ), (∃ Z, x Z = 1) →
    (∀ Z, 0 ≤ x Z ∧ x Z ≤ m Z + e ∧ g Z ∈ Set.Icc 0 (1 + e) ∧ h Z ∈ Set.Icc 0 (1 + e)) → (∀ Z, Good 0 Z → m Z ≤ e) →
    (∀ Z, ∀ ρ ≥ 0, ∃ Y, Good ρ Y ∧ x Y ≤ x Z ∧ ρ * (x Z - x Y) ≤ h Z - h Y ∧ ∀ ρ, Good ρ Z → m Z - m Y ≤ ρ * (g Z - g Y) + e) →
      ∃ Y, Good (1 + γ) Y ∧ 1 - γ ≤ m Y := by
  obtain ⟨k, k₀, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (1 + γ)).eventually_lt_const (show 0 < γ ^ 3 / 2 by positivity))).exists
  have eq : k * ((1 + γ) / k) = 1 + γ := by field_simp
  have s₀ : 0 < (1 + γ) / k := by positivity
  generalize (1 + γ) / k = s at *
  obtain ⟨e, e₀, small⟩ := ((Continuous.tendsto (f := fun e => s + 6 * e + (3 * k + 2) * e / s + γ ^ 2 / 2 * e) (by fun_prop) 0).eventually_le_const
    (by simpa using small)).exists_gt
  refine ⟨e, e₀, fun Good x m g h ⟨Z, top⟩ bound base step => ?_⟩
  have claim (j : ℕ) : ∀ Z, Good (j * s) Z → ∃ t ≤ x Z, (k ≤ j → ∃ Y, Good (1 + γ) Y ∧ t ≤ x Y) ∧
      (2 - s) * x Z + γ ^ 2 / 2 * (x Z - t) + (m Z - x Z + e) / ((j + 1) * s) ≤ g Z + h Z + (j + 2) * e / s + 4 * e := by
    induction j with
    | zero =>
      refine fun Z z => ⟨_, le_rfl, by omega, ?_⟩
      have b := base Z (by simpa using z); have ⟨p, l, g, h⟩ := bound Z
      push_cast; rw [zero_add, one_mul]; linear_combination (2 + 1 / s) * b + 2 * l + (s + 1 / s) * p + g.1 + h.1
    | succ j ih =>
      intro Z z
      obtain ⟨Y, y, le, a, b⟩ := step Z (j * s) (by positivity)
      obtain ⟨t, l, ex, c⟩ := ih Y y
      have ρ₀ : 0 < (j + 1) * s := by positivity
      replace b : (m Z - m Y - e) / ((j + 1) * s) ≤ g Z - g Y := (div_le_iff₀ ρ₀).2 (by have := b _ z; push_cast at this; linarith)
      have d : (m Z - x Z + e) / ((j + 1 + 1) * s) ≤ (m Z - x Z + e) / ((j + 1) * s) := by gcongr <;> linarith [bound Z]
      have sq : ((j + 1) * s - 1) ^ 2 / ((j + 1) * s) = (j + 1) * s + 1 / ((j + 1) * s) - 2 := by field_simp; ring
      replace d := add_le_add d (show e / ((j + 1) * s) ≤ e / s by gcongr; exact le_mul_of_one_le_left s₀.le (by simp))
      obtain lt | ge := lt_or_ge j k
      · refine ⟨_, le_rfl, fun l => ⟨Z, by rwa [← eq, show k = j + 1 by omega], le_rfl⟩, ?_⟩
        push_cast; linear_combination a + b + c + d + γ ^ 2 / 2 * l + mul_nonneg (le_of_le_of_eq (by positivity) sq) (sub_nonneg.2 le)
      refine ⟨t, l.trans le, fun _ => ex ge, ?_⟩
      have big : 1 + γ ≤ (j + 1) * s := by rw [← eq]; gcongr; norm_cast; omega
      have : γ ^ 2 / 2 ≤ ((j + 1) * s - 1) ^ 2 / ((j + 1) * s) := (le_div_iff₀ ρ₀).2 (by
        generalize (j + 1) * s = ρ at big; nlinarith only [big, γ₀, γ₁, mul_nonneg (mul_nonneg γ₀.le (sub_nonneg.2 γ₁)) (show 0 ≤ ρ - 1 by linarith)])
      push_cast; linear_combination a + b + c + d + mul_le_mul_of_nonneg_right (this.trans_eq sq) (sub_nonneg.2 le)
  obtain ⟨Y, y, le, a, -⟩ := step Z ((3 * k : ℕ) * s) (by positivity)
  obtain ⟨t, -, ex, c⟩ := claim _ Y y
  obtain ⟨W, w, l⟩ := ex (by omega)
  refine ⟨W, w, le_of_mul_le_mul_left ?_ (show 0 < γ ^ 2 / 2 by positivity)⟩
  push_cast at a c
  rw [mul_assoc 3, eq, top] at a
  have d : 0 ≤ (m Y - x Y + e) / ((3 * k + 1) * s) := div_nonneg (by linarith [bound Y]) (by positivity)
  have f : 0 ≤ (1 + 3 * γ + s - γ ^ 2 / 2) * (1 - x Y) := mul_nonneg (by nlinarith only [γ₀, γ₁, s₀]) (by linarith)
  linear_combination a + c + d + f + small + γ ^ 2 / 2 * (l + (bound W).2.1) + (bound Y).2.2.1.2 + (bound Z).2.2.2.2

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {T U V R : Set Site} {θ ε ρ γ : ℝ} {M N : K.Mod ι} {S : K.Mod Unit}

theorem dep_smul_le (i : S ≤ ball 0) (j : M ≤ ball 0) (l : frk S ≤ ρ) (a : Apart S M := by sites) (b : Apart S N := by sites) :
    dep θ (S • M) (S • N) ≤ ρ * dep θ M N := by
  have := dep_nonneg θ M N
  grw [← l, dep_eq j, ← len_smul_right _ _ _]
  exact len_mono inf_le_left (by grw [smul_sup_eq, smul_le_self (Y := ball θ) i]) (Within.smul .rfl (by within))

theorem petridis (θ) (cT : T.Countable) (cR : R.Countable) (iS : S ≤ ball 0) (iM : M ≤ ball 0) (oS : Lies T S) (oM : Lies U M) (oN : Lies (T ∪ U) N)
    (ρ₀ : 0 ≤ ρ) (ε₀ : 0 < ε) (d : Disjoint T R := by sites) (l : U ⊆ R := by sites) : ∃ G ≤ S, Lies Rᶜ G ∧ frk G ≤ ρ ∧ ∃ Y ≤ M, Lies U Y ∧
      dep θ (S • Y) (G • Y ⊔ N) ≤ ε ∧ ρ * dep θ M Y + dep θ (S • Y) N ≤ dep θ (S • M) N := by
  have z {κ} [Finite κ] {A B : K.Mod κ} (l : A ≤ B) : dep θ A B = 0 := dep_of_le (inf_le_of_left_le (le_sup_of_le_right l))
  obtain h | h := le_total (rk (span S)) ρ
  · exact ⟨S, le_rfl, by sites, (frk_eq_rk_of_within_ball S).trans_le h, M, le_rfl, oM, by simp [z, ε₀.le], by simp [z]⟩
  have i := (smul_le_self iS).trans iM
  obtain ⟨G, Q, Y, s, off, -, -, min, -, near⟩ := IsPencil.exists_hall (S := S) (X := M) (J := ball θ ⊔ N) ⟨cT, by within, oS, by sites⟩ cR h ε₀
  have oY := min.lies oM (by sites)
  have j := (smul_le_right min.le).trans i
  refine ⟨G, s.le, by sites [s.on_sites], ((frk_eq_rk_of_within_ball G (s.le.trans iS).within).trans s.rk_eq).le, Y, min.le, oY, by rwa [dep_eq j, sup_left_comm], ?_⟩
  grw [dep_eq iM, dep_eq i, dep_eq j, len_mono_right M (le_sup_right (b := Y)) min.within, min.eq, min.pencil.hallLen_le_len _]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} (X : Target Y)

theorem pure (γ₀ : 0 < γ) (γ₁ : γ ≤ 1) : ∃ e > 0, ∀ {r : Reader X} {U V R Λ A B G Γ S μ ν b θ ε}, Balanced Y.gauss.mean V Λ A μ θ e → Fam Y V A → Fam Y U B →
    U.Countable → Set.Countable R → Disjoint r.R.sites R → U ∪ V ⊆ R → Disjoint U V → 0 < r.size * b → 0 < ν → 0 < ε → (∀ y, exc ⊤ (B y) ≤ b) → On R G →
    On (r.R.sites ∪ V) Γ → G ⊔ Γ ≤ r.null (fun y => B y ⊔ A y) → ν * exc ⊤ G ≤ (1 + e) * (r.size * b * μ) → exc ⊤ Γ ≤ (1 + e) * (ν * rk Λ) → S ≤ ball 0 →
    Lies r.R.sites S → (1 - e) * (r.size * b * θ) ≤ r.length θ B S → ∃ W ≤ S, Lies Rᶜ W ∧ frk W ≤ (1 + γ) * ν ∧ ∃ Z ≤ ball 0, Lies V Z ∧
      dep θ (S • Z) (W ⊔ sub Γ) ≤ ε ∧ (1 - γ) * (θ * μ) ≤ Y.gauss.mean fun y => dep θ Z (sub (A y)) := by
  obtain ⟨e, e₀, cauchy⟩ := cauchy γ₀ γ₁
  refine ⟨_, half_pos e₀, fun {r U V R Λ A B G Γ S μ ν b θ ε} bal a k cU cR dR sub d s₀ ν₀ ε₀ rB oG oΓ null rG rΓ iS oS full => ?_⟩
  obtain ⟨μ₀, θ₀, Λ₀, -⟩ := bal.pos
  have := a.on; have := k.on; have := r.subset
  let α := {Z : K.Mod Unit // Z ≤ lat Λ ∧ Lies V Z}
  have i (Z : α) := Z.2.1.trans (lat_le_ball _)
  have ap (Z : α) : Apart S Z.1 := by sites [Z.2.2]
  have j (Z : α) := (smul_le_self iS (ap Z)).trans (i Z)
  let m (Z : α) := Y.gauss.mean fun y => dep θ Z.1 (ValuedField.sub (A y))
  let Good ρ (Z : α) := ∃ W ≤ S, Lies Rᶜ W ∧ frk W ≤ ρ * ν ∧ dep θ (S • Z.1) (W • Z.1 ⊔ ValuedField.sub Γ) ≤ min ε (e / 2 * (r.size * b) * (θ * μ))
  have grow {ρ} {Z Z' : α} (l : Z'.1 ≤ Z.1) : Good ρ Z →
      r.size * b * (m Z - m Z') ≤ ρ * ν * (dep θ Z.1 (ValuedField.sub G) - dep θ Z'.1 (ValuedField.sub G)) + e * (r.size * b) * (θ * μ) := by
    rintro ⟨W, le, oW, rW, near⟩
    have := Z.2.2; have := Z'.2.2; have w := le.trans iS
    have x := r.le_length_smul θ₀ bal.countable cU (by sites) (by sites) a k Z.2.2 (i Z) iS (bal.exc_eq · |>.le) rB
    have y := r.length_le θ₀ (.const (M := Z'.1) (by sites)) (k.inl.sup a.inr) (i Z') r.jet_le_left
    have q y : dep θ Z'.1 (ValuedField.sub (B y ⊔ A y)) ≤ b * dep θ Z'.1 (ValuedField.sub (A y)) := by
      have := dep_nonneg θ Z'.1 (ValuedField.sub (A y)); grw [sup_comm, ← pow_unit (B y), dep_pad θ₀.le (k.on y), rB]
    have := r.size_nonneg
    grw [Y.gauss.mean.mono q, Weight.const_mul, r.length_eq (i Z')] at y
    simp only [pow_unit, show Z.1 • S = S • Z.1 from mul_comm Z.1 S, r.length_eq (j Z)] at x
    have ker := (ValuedField.sub.mono null).trans (r.null_le θ _)
    rw [Hom.map_sup, sup_le_iff] at ker
    generalize (r.kernel θ fun y => B y ⊔ A y) = N at x y ker
    have z : dep θ (S • Z.1) N ≤ dep θ (S • Z.1) (W • Z.1 ⊔ ValuedField.sub Γ) + (dep θ (W • Z.1) (W • (Z'.1 ⊔ ValuedField.sub G)) + dep θ Z'.1 N) := by
      refine (dep_triangle θ₀.le _ _ _).trans (add_le_add le_rfl ((dep_le_of_le (by grw [ker.2]; gcongr; simp) ((smul_le_self w).trans (i Z))).trans
        ((dep_triangle θ₀.le _ _ _).trans (add_le_add le_rfl (dep_le_of_le ((smul_le_self w).trans (by grw [ker.1]; gcongr; simp)) (i Z'))))))
    grw [near, min_le_right, dep_smul_le w (i Z) rW] at z
    rw [dep_split l (i Z')]; linear_combination x + y + z + μ * full
  have zero (N : K.Mod Unit) : dep θ ⊥ N = 0 := dep_of_le (by simp)
  refine (cauchy Good (fun Z => dep θ Z.1 ⊥ / (θ * rk Λ)) (fun Z => m Z / (θ * μ)) (fun Z => ν * dep θ Z.1 (ValuedField.sub G) / (r.size * b * (θ * μ)))
    (fun Z => dep θ (S • Z.1) (ValuedField.sub Γ) / (ν * (θ * rk Λ))) ⟨⟨_, le_rfl, lies_lat.2 bal.on_space⟩, ?_⟩ (fun Z => ?_) (fun Z z => ?_) fun Z ρ ρ₀ => ?_).elim
    fun Z ⟨⟨W, le, oW, rW, near⟩, big⟩ => ⟨W, le, oW, rW, Z, i Z, Z.2.2, le_trans (dep_mono le_rfl (sup_le_sup_right
      ((smul_le_pow (i Z) (by sites [Z.2.2])).trans (by simp)) _)) (near.trans inf_le_left), (le_div_iff₀ (by positivity)).1 big⟩
  · dsimp only; rw [dep_eq (lat_le_ball _), sup_bot_eq, len_lat_ball _ θ₀.le]; field_simp
  · have := dep_nonneg θ Z.1 ⊥; have := dep_nonneg θ Z.1 (ValuedField.sub G); have := dep_nonneg θ (S • Z.1) (ValuedField.sub Γ)
    refine ⟨by positivity, ?_, ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩, by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    · simp only [m, dep_eq (i Z), sup_bot_eq]; grw [bal.le _ Z.2.1]; field_simp; linear_combination θ * μ * e₀.le
    · linear_combination ν * dep_le θ₀.le Z.1 G + θ * rG + r.size * b * (θ * μ / 2) * e₀.le
    · linear_combination dep_le θ₀.le (S • Z.1) Γ + θ * rΓ + ν * θ * rk Λ / 2 * e₀.le
  · have := grow (Z' := ⟨⊥, bot_le, Class.bot _⟩) bot_le z
    simp only [m, zero, mean_const] at this
    exact (div_le_iff₀ (by positivity)).2 (le_of_mul_le_mul_left (by linarith) s₀)
  obtain ⟨W, le, oW, rW, Z', l, o, near, min⟩ := petridis (N := ValuedField.sub Γ) (ρ := ρ * ν) θ r.R.countable cR iS (i Z) oS Z.2.2 (by simpa) (by positivity)
    (show 0 < min ε (e / 2 * (r.size * b) * (θ * μ)) by positivity)
  refine ⟨⟨Z', l.trans Z.2.1, o⟩, ⟨W, le, oW, rW, near⟩, by dsimp only; gcongr, ?_, fun ρ z => ?_⟩
  · dsimp only; rw [dep_split l (l.trans (i Z)), sup_bot_eq]; field_simp; linarith
  · have := grow (Z' := ⟨Z', l.trans Z.2.1, o⟩) l z
    dsimp only at this ⊢; generalize r.size * b = s at s₀ this ⊢; field_simp; linarith

end SteinbergForms.Canonical.PairedFactors
