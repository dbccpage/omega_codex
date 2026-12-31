import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ComplexOnLine

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link Robustness.Link.Wide
open GaussianFoundations.Laurent (OpField)
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors)
open GenericFibreTheory.Rational (Spaces)

variable {P L : Type} [Divisors P] [OpField L] {d n k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {η : ℝ}

theorem joins_of_near {κ} {M T M' : GrMod (Y.all.deg H) (Spaces Lᵐᵒᵖ)} {Q : (Y.all.axes H).Mod Lᵐᵒᵖ} (near : Generic.IsNear κ h n M Q η) (le : k ≤ n) (η0 : 0 ≤ η) (u : M ⟶ T) (v : M' ⟶ T)
    (l : ∀ j ∈ Set.Icc 1 k, isoError (u.app (j • h)) ≤ η ∧ isoError (v.app (j • h)) ≤ η) : Joins ((rowModuleFunctor _ _).obj M') (rowsOf Q) (ray h k) (2 * η) := by
  obtain ⟨_, f, g, roof⟩ := near.roof
  have key {M M' : GrMod (Y.all.deg H) (Spaces Lᵐᵒᵖ)} (f : M ⟶ M') {a} (l : isoError (f.app a) ≤ η) := (off_map_app_eq_isoError f a).trans_le (ENNReal.ofReal_le_ofReal l)
  refine .across ((rowModuleFunctor _ _).map u) ((rowModuleFunctor _ _).map v) (Set.forall_mem_image.2 fun j m => ?_) η0 ⟨_, (rowModuleFunctor _ _).map f, (rowModuleFunctor _ _).map g, Set.forall_mem_image.2 fun j m => ?_⟩
  exacts [(l j m).imp (key u) (key v), (roof j (Finset.mem_Icc.2 ⟨m.1, m.2.trans le⟩)).2.imp (key f) (key g)]

theorem exists_has (κ : Ranks.Kind (Y.all.deg H)) (h) (E : (Y.all.axes H).Mod Lᵐᵒᵖ) : ∃ E', κ.Has h E' ∧ (κ.Has h E → E' = E) := by
  by_cases has : κ.Has h E; exact ⟨E, has, fun _ => rfl⟩
  obtain ⟨Z, z⟩ := Limits.HasZeroObject.zero (C := (Y.all.axes H).Mod Lᵐᵒᵖ)
  exact ⟨Z, ⟨by simp only [(Transport.isSize_thin _ _ _).iso z.isoZero, (Transport.isSize_thin _ _ _).zero, tendsto_const_nhds], fun _ _ => z.eq_of_src .., fun _ _ => z.isIso (Functor.map_isZero _ z) _⟩, (has · |>.elim)⟩

theorem has_of_kind {Q : Y.Cx H} {𝒵} (s : Suits n h 𝒵 ∅) (k : (Values.kind Y H (Subtype.val '' 𝒵)).Has h Q) : (kindOf Y.all 𝒵 ∅).Has h Q :=
  ⟨k.thick, Set.forall_mem_image.2 fun z m => k.kill _ ⟨⟨z, m, by simp⟩, Subtype.ext ((form_eq (s.kill z m).1).2.trans (by rw [Tests.Cox.form_g]; rfl))⟩, Set.forall_mem_image.2 nofun⟩

theorem gauge_back [NeZero d] {Q : Y.Cx H} {𝒵 𝒱 θ} (c : Covers.Cvx h) (n : ℕ) (p : 0 ≤ θ) :
    (kindOf Y.all 𝒵 𝒱).gauge h θ Q ≤ Transport.cost d n * Hodge.gaugeOf h θ ((tw _ _ (-(n • h))).obj Q) := by
  let e := Shear.twAdd (neg_add_cancel (n • h)) Q ≪≫ Shear.twZero rfl Q
  rw [Ranks.Kind.gauge, ← (Transport.isSize_size h).iso e, ← (Transport.isSize_thin _ _ _).iso e]
  exact (add_le_add (Transport.thin_tw (A := Y.all.rich H) c (in_nsmul c n) ..) (mul_le_mul_of_nonneg_left (Transport.size_tw (A := Y.all.rich H) c (in_nsmul c n) _) p)).trans_eq
    (by rw [mul_left_comm, ← mul_add]; rfl)

theorem chi_shift (Q : Y.Cx H) {a b g : Deg H} (e : a + g = b) : ((tw _ _ g).obj Q).obj.chi a = Q.obj.chi b := by simp [← e, Axes.Large.chi]

theorem twist_none (M : GrMod (Y.all.deg H) (Spaces Lᵐᵒᵖ)) : Nonempty (M.twist (0 • h) ≅ M) := ⟨GrMod.isoMk (fun g => eqToIso (congrArg M.obj (by simp))) fun a b x => by
  have k {a' b'} (p : a' = a) (q : b' = b) : M.act a' b' x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a b x := by subst p q; simp
  exact k (by simp) (by simp)⟩

theorem exists_axes_kos_le_on_ray {𝕋 : Summit.Near.EvenSiteBaseChange Y} {Γ : Values.Bed H 𝕋} {D M δ} (c : Values.Covers Γ D h n δ M) (le : k ≤ n) (l : δ ≤ η) :
    ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h ∧ ∀ a ∈ ray h k, kos Rk ((rowModuleFunctor _ _).obj M) 𝔸.cen h a ≤ .ofReal η := by
  obtain ⟨𝔸, rfl, reg⟩ := c.flaw
  refine ⟨𝔸, rfl, Set.forall_mem_image.2 fun j m => ?_⟩
  rw [kos_eq, Products.Rough.koszulDefect_top_rowModule]; exact ENNReal.ofReal_le_ofReal ((reg j ⟨m.1, m.2.trans le⟩).trans l)

set_option maxHeartbeats 800000 in
theorem second_of {H'} [Fact (X.line.IsBig (Subtype.val H'))] {T : PolarisedCircleProduct Y H H'} {F : Y.Sheaf H} {S : Products.GradedSubmodules F.M} {p : Deg H'} {N 𝒵 u M M' Γ Q δ} (s : Suits N p 𝒵 ∅) (e : M = twistedQuotientProduct T S u)
    (iso : Nonempty (M.twist (k • p) ≅ M')) (l : δ ≤ η) (c : Values.IsConverted (𝕋 := rooted Y.line) Γ p (Subtype.val '' 𝒵) n δ M' Q) :
    ∃ x : (Σ F : (rooted Y.line).base.flat.Sheaf H', Products.GradedSubmodules F.M) × _,
      Second T u p n k η S M' x.1.2 x.2 ∧ Q = (tw _ _ (-((2 * (d + 1) + 3) • p))).obj x.2 ∧ (kindOf _ 𝒵 ∅).Has p x.2 :=
  c.elim fun F o => o.elim fun S o => o.elim fun Q o => ⟨(⟨F, S⟩, Q),
    ⟨e ▸ iso, o.2.2.2.1.imp fun _ => .imp l.trans' And.left, o.2.2.2.2.imp fun _ => .imp l.trans' And.left⟩, o.1, has_of_kind s o.2.2.1⟩

set_option maxHeartbeats 2000000 in
theorem exists_value (d k : ℕ) [NeZero d] : ∃ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} [Fact (X.IsBig H.1)] [Fact (X.line.IsBig H'.1)]
    {D₀ : Scales ι (X.self.all.rich H)} {D₁ : Scales ι (X.line.self.all.rich H')} {N J t l₀ l₁ ε η₀ η₁ η₂ η m} (Λ : Lined Y D₀ D₁ N k t l₀ l₁) (s : ∀ i, SmallSlopeLinePolarisation (D₀.h i) (D₁.h i) N ε)
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, ShiftRepresentation (𝕋 i).base.flat} (w : ∀ i, Wheel (T i)) {M : Values.Ground (fun _ => H) 𝕋} {E : ∀ i, (Y.all.axes H).Mod (𝕋 i).base.Cᵐᵒᵖ}
    {Q : ∀ i, (lines 𝕋 i).base.flat.Cx H'}, n ≤ N → n ≤ J → 0 < η → η₀ ≤ η → η₁ ≤ η → η₂ ≤ η → ε * m ≤ η →
    Hodge.HasDeepSizeBound (Y := fun i => (lines 𝕋 i).base.flat) (H := fun _ => H') D₀.𝒰 D₁.h Q →
    (∀ᶠ i in D₀.𝒰, ∃ M' M'' Γ', Nonempty (GrMod.twist M' (k • D₁.h i) ≅ M'') ∧ IsProduct ((s i).toCircleProduct (T i)) (D₀.h i) J η₁ m (M i) M' ∧
      Values.IsConverted (𝕋 := lines 𝕋 i) Γ' (D₁.h i) (Subtype.val '' Λ.𝒵₁ i) n η₂ M'' (Q i)) →
    (∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in D₀.𝒰, (Generic.kind Y Λ.z (Λ.B i)).Has (D₀.h i) (E i) ∧ (Generic.kind Y Λ.z (Λ.B i)).gauge (D₀.h i) θ (E i) ≤ δ) →
    (∀ᶠ i in D₀.𝒰, ∃ Γ D, Values.Covers (𝕋 := 𝕋 i) Γ D (D₀.h i) N η₀ (M i)) →
    (∀ᶠ i in D₀.𝒰, Joins ((rowModuleFunctor _ _).obj (M i)) (rowsOf (E i)) (ray (D₀.h i) N) η₀ ∧ ∀ a ∈ ray (D₀.h i) N, irreg (E i) a ≤ η₀) →
    ∀ᶠ i in D₀.𝒰, |t i (fun c => (Q i).obj.chi (c - k • D₁.h i)) -
      l₀ * (width (s i).L (slopes (Λ.a i)) * D₀.t i ((root Y H).cx ((tw _ _ ((2 * d + 3) • D₀.h i)).obj (E i))))| ≤ (|l₀| + |l₁|) * (C * η) := by
  obtain ⟨n, C, C0, link⟩ := exists_link d k
  refine ⟨n, C, C0, fun {P ι} _ X Y H H' _ _ D₀ D₁ N J t l₀ l₁ ε η₀ η₁ η₂ η m Λ s 𝕋 T w M E Q le low pos r₂ r₁ r₃ slight deeply conv deep cover joins => ?_⟩
  choose E' has same using fun i => exists_has (Generic.kind Y Λ.z (Λ.B i)) (D₀.h i) (E i)
  replace same : ∀ᶠ i in D₀.𝒰, E' i = E i := (deep 1 one_pos).exists.choose_spec.mono fun i k => same i k.1
  replace has i := has_more (Λ.low.suits i) (Λ.supportCondition i).1 (Λ.supportCondition i).2.2 (has i)
  have each : ∀ᶠ i in D₀.𝒰, ∃ x : (Σ F : (𝕋 i).base.flat.Sheaf H, Products.GradedSubmodules F.M) × _ × (Σ F : (rooted (𝕋 i).base.flat.line).base.flat.Sheaf H', Products.GradedSubmodules F.M) × _,
      Chain ((s i).toCircleProduct (T i)) (D₀.h i) (D₁.h i) n k η m (E' i) (M i) x.1.2 x.2.1 x.2.2.1.2 x.2.2.2 ∧
        Q i = (tw _ _ (-((2 * (d + 1) + 3) • D₁.h i))).obj x.2.2.2 ∧ (kindOf _ (Λ.𝒵₁ i) ∅).Has (D₁.h i) x.2.2.2 := by
    filter_upwards [conv, cover, joins, same] with i conv cover joins same
    refine conv.elim fun _ o => o.elim fun M' o => o.elim fun _ o => o.2.1.elim fun F p => p.elim fun S p =>
      (second_of (Y := (𝕋 i).base.flat) (Λ.high.suits i) p.1 o.1 r₃ o.2.2).elim fun x q => ⟨(⟨F, S⟩, M', x), ?_, q.2⟩
    rw [same]; dsimp only
    exact ⟨fun a m => (joins.2 a (ray_mono le m)).trans r₂, ⟨p.2.2.imp fun _ => .imp r₁.trans' (·.mono low), joins.1.mono (ray_mono le) r₂,
      cover.elim fun _ c => c.elim fun _ c => exists_axes_kos_le_on_ray c le r₂⟩, p.2.1.imp fun _ => .imp fun _ => .imp fun _ => .imp r₁.trans' (·.mono low le_rfl), q.1⟩
  have _ {P : Type} [Divisors P] {d} {X : Summit.Model P d} (Y : X.Over) (H) [Fact (X.IsBig (Subtype.val H))] : Nonempty (Σ F : Y.flat.Sheaf H, Products.GradedSubmodules F.M) := ⟨Free.sheaf _ one_pos _, ⊥⟩
  have _ i : Nonempty ((rooted (𝕋 i).base.flat.line).base.flat.Cx H') := ⟨Q i⟩
  have _ i : Nonempty (GrMod (X.line.self.all.deg H') (Spaces (𝕋 i).base.flat.line.Cᵐᵒᵖ)) := ⟨twistedQuotientProduct ((s i).toCircleProduct (T i)) (E := Free.sheaf _ one_pos _) ⊥ 0⟩
  obtain ⟨x, each⟩ := Filter.skolem.1 each
  refine ((link Λ s w (each.mono fun _ => And.left) le pos slight has
    (fun δ p => (deep δ p).mono fun _ k => (k.and same).mono fun i k => ⟨has i, k.2.symm ▸ k.1.2⟩) fun δ p => ?_).and (each.and same)).mono fun i k => ?_
  · filter_upwards [deeply _ (div_pos p (Transport.cost_twist_constant_pos (d + 1) (2 * (d + 1) + 3 : ℕ))), self_mem_nhdsWithin] with θ k z
    exact (k.and each).mono fun i k => ⟨k.2.2.2, (gauge_back (s i).nef (2 * (d + 1) + 3) (le_of_lt z)).trans (k.2.2.1 ▸ (le_div_iff₀' (Transport.cost_twist_constant_pos ..)).1 k.1)⟩
  rw [← k.2.2, k.2.1.2.1]
  exact le_of_eq_of_le (congrArg (|t i · - _|) (funext fun c => chi_shift _ (by module))) k.1

set_option maxHeartbeats 800000 in
theorem exists_close (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} [Fact (X.IsBig H.1)] [Fact (X.line.IsBig H'.1)]
    {D₀ : Scales ι (X.self.all.rich H)} {D₁ : Scales ι (X.line.self.all.rich H')} {t l₀ l₁ ε} (Λ : Lined Y D₀ D₁ N 0 t l₀ l₁) (s : ∀ i, SmallSlopeLinePolarisation (D₀.h i) (D₁.h i) N ε)
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, ShiftRepresentation (𝕋 i).base.flat} (_ : ∀ i, Wheel (T i)) (κ : ι → Ranks.Kind (Y.all.deg H)), ε ∈ Set.Icc 0 1 →
    (∀ᶠ i in D₀.𝒰, (∃ δ > (0 : ℝ), δ • H'.1 ≤ (D₁.h i).1) ∧ Transport.AreSmall X.line.self (Subtype.val '' Λ.𝒵₁ i) ((N : ℝ)⁻¹ • D₁.h i)) →
    (∀ e : ℤˣ, Transport.Deep X.line D₀.𝒰 (H := fun _ => H') (((e : ℤ) : ℝ) • t) (Subtype.val '' Λ.𝒵₁ ·) D₁.h 1) →
    ∃ τ : ℤˣ → Values.Ground (fun _ => H) 𝕋 → ℝ, (∀ e, Ranks.IsRank D₀.𝒰 (L := fun i => Values.stage (𝕋 i) (D₀.ample i) (κ i)) N (τ e)) ∧
      ∀ ⦃M : Values.Ground (fun _ => H) 𝕋⦄ ⦃Γ⦄ ⦃E : ∀ i, (Y.all.axes H).Mod (𝕋 i).base.Cᵐᵒᵖ⦄ ⦃η m⦄, 0 < η → Values.IsUniform D₀.𝒰 D₀.h N Γ →
      (∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in D₀.𝒰, (Generic.kind Y Λ.z (Λ.B i)).Has (D₀.h i) (E i) ∧ (Generic.kind Y Λ.z (Λ.B i)).gauge (D₀.h i) θ (E i) ≤ δ) →
      (∀ᶠ i in D₀.𝒰, Values.Covers (Γ i) (zeroSlices (Subtype.val '' Λ.𝒵₁ i)) (D₀.h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • D₀.h i)) + η ≤ m) →
      (∀ᶠ i in D₀.𝒰, Joins ((rowModuleFunctor _ _).obj (M i)) (rowsOf (E i)) (ray (D₀.h i) N) η ∧ ∀ a ∈ ray (D₀.h i) N, irreg (E i) a ≤ η) →
      |τ 1 M + τ (-1) M| ≤ 2 * N ^ 2 * (η + ε * m) ∧ ∀ e : ℤˣ, ∀ᶠ i in D₀.𝒰, |τ e M - (e : ℤ) *
        (l₀ * (width (s i).L (slopes (Λ.a i)) * D₀.t i ((root Y H).cx ((tw _ _ ((2 * d + 3) • D₀.h i)).obj (E i)))))| ≤ (N ^ 2 + (|l₀| + |l₁|) * C) * (η + ε * m) := by
  obtain ⟨n, C, C0, link⟩ := exists_value d 0
  filter_upwards [exists_meter d n, eventually_gt_atTop n] with N main lt
  refine ⟨C * N ^ 2, by positivity, fun {P ι} _ X Y H H' _ _ D₀ D₁ t l₀ l₁ ε Λ s 𝕋 T w κ mem small norm => ?_⟩
  obtain ⟨σ, rank, near⟩ := main D₀.𝒰 (H := fun _ => H) (H' := fun _ => H') 𝕋 s T D₀.ample κ mem D₁.ample small
  refine ⟨fun e => σ (((e : ℤ) : ℝ) • t), fun e => rank _ (norm e), fun M Γ E η m pos uniform deep cover joins => ?_⟩
  obtain ⟨Q, value, J, ⟨low, high⟩, q, conv⟩ := near pos uniform cover
  clear main near rank
  replace value (e : ℤˣ) : ∀ᶠ i in D₀.𝒰, |σ (((e : ℤ) : ℝ) • t) M - (e : ℤ) * t i (Q i).obj.chi| ≤ N ^ 2 * (η + ε * m) := value _ (norm e)
  refine ⟨?_, fun e => ?_⟩
  · obtain ⟨i, x, y⟩ := ((value 1).and (value (-1))).exists
    rw [abs_le] at x y ⊢; push_cast at x y ⊢; constructor <;> linarith only [x.1, x.2, y.1, y.2]
  have m0 : 0 ≤ ε * m := mul_nonneg mem.1 (cover.exists.elim fun _ k => (add_nonneg (len_nonneg _) pos.le).trans (k.2 1 ⟨le_rfl, lt.pos⟩))
  have one : (1 : ℝ) ≤ N := Nat.one_le_cast.2 lt.pos
  have r₀ : N * (η + ε * m) ≤ N * (N * (η + ε * m)) := le_mul_of_one_le_left (by positivity) one
  have r₁ : N * η ≤ _ := r₀.trans' (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right m0) N.cast_nonneg)
  have r₂ := (le_mul_of_one_le_left pos.le one).trans r₁
  have r₃ : J * (N * (η + ε * m)) ≤ N * (N * (η + ε * m)) := by gcongr
  filter_upwards [link (m := N * m) Λ s w lt.le low (pos.trans_le r₂) r₂ r₁ r₃ (r₀.trans' (by nlinarith only [pos, one])) q.deep
    (conv.mono fun _ => .imp fun M' k => ⟨M', k.imp fun _ => .intro (twist_none M')⟩) deep (cover.mono fun _ k => ⟨_, _, k.1⟩) joins, value e] with i x y
  simp only [zero_smul, sub_zero] at x
  grw [abs_sub_le _ ((e : ℤ) * t i (Q i).obj.chi), y, ← mul_sub, abs_mul, x, abs_unit_intCast]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Prime.StrongRankDescent
