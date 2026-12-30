import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.LayerDomination
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.AuxiliaryFactorChange
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.SmallHeightLayer

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Square Maass Finset
open Real hiding pi
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι α β : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {F : Q.Factor} {P : SubField L}
  {χ : Posn → ℝ} {δ ε η ℓ ℓ' r v M : ℝ} {ξ : Posn} {U : L.Sub ι} {A : Posn → L.Sub ι} {N : ℕ} {a : Fin N → Posn}

theorem Fills.perm (u : Fills F P M r ε U A) {g : Equiv.Perm Site} (f : ∀ s ∈ F.sites, g s = s) : Fills F P M r ε (perm g U) fun t => perm g (A t) :=
  have c := u.copy g
  ⟨u.field, u.pos, u.wide, c.mem, by simpa only [F.copy_sites, Site.image_of_fix f] using c.off, by simpa only [Factor.Follows, F.jets_perm f] using u.follows,
    c.rank, by simpa only [F.copy_K, F.copy_width, fun φ => On.fixed (F.on_K φ) f] using @c.layers⟩

theorem Fills.pi [Fintype α] [Nonempty α] {r : α → ℝ} {U : α → L.Sub ι} {A : α → Posn → L.Sub ι} (u : ∀ a, Fills F P M (r a) ε (U a) (A a)) :
    Fills F P M (∑ a, r a) (Nat.card α * ε) (pi U) fun t => pi (A · t) := by
  have v := u Classical.ofNonempty
  refine ⟨v.field, mul_pos (mod_cast Nat.card_pos) v.pos, v.wide, P.pi fun a => (u a).mem, fun t => (On _).pi fun a => (u a).off t, ?_, ?_, fun c p m => ?_⟩
  · filter_upwards [eventually_all.2 fun a => (u a).follows] with φ h
    filter_upwards [eventually_all.2 h] with t h
    simpa [Factor.jets, pow_eq_pi, ← pi_sup, mul_sum, sum_div] using sum_le_sum (s := univ) fun a _ => h a
  · filter_upwards [eventually_all.2 fun a => (u a).rank] with t h
    simpa [sum_add_distrib] using sum_le_sum (s := univ) fun a _ => h a
  · simpa [pow_eq_pi, ← pi_inf, mul_sum, sum_mul] using sum_le_sum (s := univ) fun a _ => (u a).layers c p m

variable [Q.Crossings] [Q.Taylor]

theorem Fills.imitates (u : Fills F P M r ε U A) {S : Set Site} (cS : S.Countable) (oS : ∀ t, On S (A t)) (c : Profile χ) (l : 0 < ℓ) (l' : sideOf ℓ ≤ 2⁻¹) (p : 0 < δ)
    (m : mass χ + ℓ * δ ≤ M) (s : Spectator P F.sites (F.K (χ + strip ξ ℓ δ)) (F.K χ) η v) (o : On (s.T ∪ s.c.new)ᶜ U) (e : 0 ≤ η) (small : Nat.card ι * η ≤ ε)
    (n : Tiling ℓ ℓ' a) (h : ∀ᶠ t in cocompact Posn, ∀ s, ‖s - t‖ ≤ sideOf ℓ' → dist (A s) (A t) ≤ ε) :
    Imitates Q P (F.sites ∪ s.T ∪ s.c.new) (δ * exp (ξ.1 + sideOf ℓ)) ξ a (21 * ε) (s.down (U ⊓ (F.K χ).pow ι)) A := by
  have wide := u.wide; have pm := mul_pos l p; have pos := u.pos; have w := F.width_pos
  have rank := F.width_mul_excess_kernel_add c (profile_strip (ξ := ξ) (ℓ := ℓ) p.le) (by rw [mass_strip l.le]; linarith)
  rw [mass_strip l.le] at rank
  obtain ⟨o₁, o₂⟩ : On s.Tᶜ (U ⊓ (F.K χ).pow ι) ∧ On s.c.newᶜ (U ⊓ (F.K χ).pow ι) := by
    have := F.on_K χ; have := s.disjoint; have := s.c.disjoint; constructor <;> sites
  have one := (sideOf_mono ((le_mul_of_one_le_left n.pos.le (Nat.one_le_cast.2 (Nat.cast_pos.1 (card_pos n l)))).trans_eq n.card_mul)).trans l'
  refine ⟨fun {P' Z} le mz z => ?_, fun {θ} t => ?_⟩
  · obtain ⟨_, _, _, k, b⟩ := exists_cells n.pos one (eventually_rankModulo_le_meanRankModulo (ξ := ξ) u.follows u.off c (by linarith) p l (u.field.trans le) (le u.mem) mz (by sites) pos le_rfl)
    filter_upwards [b (n.comp k), meanRankModulo_refine h l n k ξ] with x b near
    refine le_of_mul_le_mul_left ?_ pm
    rw [← rank] at b pm ⊢
    linear_combination b + F.width * s.excess_mul_excess_down_le o₁ o₂ z e + mul_le_mul_of_nonneg_left (add_le_add (add_le_add (abs_le.1 (near (δ * exp (ξ.1 + sideOf ℓ)) Z)).2 small)
      (by positivity : 0 ≤ 17 * ε)) pm.le
  · obtain ⟨_, _, _, k, b⟩ := exists_cells n.pos one (u.dominates cS oS c l l' p m t ξ)
    filter_upwards [b (n.comp k), meanRankModulo_refine h l n k ξ, s.reductionRankModulo_down Q o₁ o₂ (P.inf u.mem (P.pow (u.field (F.K_mem χ)))) inf_le_right t pos] with x b near down Z z
    have : ℓ * (θ / exp ξ.1) * Nat.card ι ≤ ℓ * δ * (3 * Nat.card ι * θ / (δ * exp (ξ.1 + sideOf ℓ))) := by
      grw [exp_add, show exp (sideOf ℓ) ≤ 3 by grw [show sideOf ℓ ≤ 1 by linarith, exp_one_lt_three]]; exact le_of_eq (by field_simp)
    specialize b Z (by sites)
    grw [down Z z, ← mul_assoc, rank] at b
    refine le_of_mul_le_mul_left ?_ pm
    linear_combination b + this + ℓ * δ * ((abs_le.1 (near θ Z)).1 + small)

variable [Q.Margins] [Q.Interpolation] [HasCopies L]

instance : Imitations Q := by
  refine ⟨fun ι β _ _ R ε e => ?_⟩
  have := Fintype.ofFinite β
  obtain ⟨g, gentle, one⟩ : ∃ g, Gentle (R + 2) 1 g ∧ ∀ σ : Posn, σ.1 ∈ Set.Icc (-R) (R + 1) → g σ = 1 :=
    ⟨_, by simpa using gentle_plateau (a := -R) (b := R + 1) (R := R + 2) one_pos (by linarith) (by linarith), fun _ => plateau_eq_one one_pos⟩
  obtain ⟨C₀, -, margin⟩ := Q.exists_margin (R + 2 + 1)
  obtain ⟨C₁, c₁, strips⟩ := Q.exists_E_strip
  obtain ⟨C, c, c₀, energy, c₂⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop C₀).and <| (eventually_ge_atTop √(Q.E g)).and <|
    eventually_ge_atTop √(C₁ * exp R)).exists
  replace margin {M φ} (h : Gentle (R + 2 + 1) M φ) : Q.Margin φ (C * M) (C * M) :=
    have := mul_le_mul_of_nonneg_right c₀ h.zero_le; (margin h).mono this this
  obtain ⟨n, interpolate⟩ := Interpolation.out (Q := Q)
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (lt_min one_pos (by positivity : 0 < ε / 21)) (Nat.card ι + 2)
  obtain ⟨η₁, η₂⟩ := lt_min_iff.1 small
  have card : 0 ≤ Nat.card ι * η := by positivity
  refine ⟨(3 * C * exp |R| / η ^ n + 1) * (2 * (Nat.card β / η ^ n + 5 * Nat.card (β × ι) * C) + 6 * Nat.card (β × ι) + 1), by positivity,
    fun P A H δ ℓ S k f p le big l l' cS => ?_⟩
  choose SA cA oA using fun b => (f b).1.sites
  obtain ⟨F, width, d⟩ := Q.exists_factor_eq (cS.union (Set.countable_iUnion cA)) (Nat.ceil_pos.2 (by positivity : 0 < 3 * (C * (exp |R| * H)) / η ^ n))
  obtain ⟨dS, dA⟩ := Set.disjoint_union_left.1 d
  have w := F.width_pos
  have w₁ : 3 * (C * (exp |R| * H)) ≤ η ^ n * F.width := (div_le_iff₀' (by positivity)).1 (width ▸ Nat.le_ceil _)
  have w₂ := w₁.trans (mul_le_of_le_one_left w.le (pow_le_one₀ pos.le (by linarith)))
  have w₃ : F.width ≤ (3 * C * exp |R| / η ^ n + 1) * H := by grw [width, Nat.ceil_lt_add_one (by positivity)]; linear_combination big
  have w₄ : H ≤ C * (exp |R| * H) := by grw [← c, ← one_le_exp (abs_nonneg R)]; simp
  have off (b t) : On F.sitesᶜ (A b t) := On.compl (oA b t) (Set.disjoint_iUnion_left.1 dA b).symm
  choose U mem bdl low _ uniform follows using fun b => interpolate ι P (A b) H H η F k (f b).1 (f b).2 (by linarith) pos (by linarith) (by linarith) (off b)
  have fills (b) : Fills F P (2 * (C * (exp |R| * H))) (grk (A b) - η) (ε / 21) (U b) (A b) :=
    ⟨k, by positivity, by linarith, mem b, off b, (follows b).weaken (by linarith), (f b).1.tendsto_rk.eventually_le_const (by linarith),
      fun c p m => by linarith [(abs_le.1 (uniform b _ _ c p (by linarith))).1]⟩
  obtain ⟨T, cT, dT, oU⟩ := exists_on_union F.sites (pi U)
  choose ρ hρ near using fun b => (f b).1.uniform (fills b).pos
  obtain ⟨_, _, _, hN, fine⟩ := exists_cells l l' (eventually_all.2 fun b => (tendsto_sideOf.mono_right nhdsWithin_le_nhds).eventually_le_const (hρ b))
  refine ⟨_, _, _, hN, fun ξ hξ => ?_⟩
  have short : ℓ ≤ 1 := by linarith [le_sideOf ℓ]
  have := sideOf_pos l
  obtain ⟨δ, rfl⟩ : ∃ δ', δ' * exp (ξ.1 + sideOf ℓ) = δ := ⟨_, div_mul_cancel₀ δ (exp_ne_zero _)⟩
  replace p := pos_of_mul_pos_left p (exp_pos _).le; replace hξ := abs_le.1 hξ
  replace le : δ ≤ exp |R| * H := by grw [← le, mul_left_comm, ← exp_add, ← one_le_exp (by linarith [le_abs_self R]), mul_one]
  have tame : Q.Tame (strip ξ ℓ δ) := Q.tame_strip p.le
  have gentle (τ : ℝ) (n : 0 ≤ τ) : Gentle (R + 2) τ (τ • g) := by simpa using gentle.smul n
  have m (τ) (n) := margin ((gentle τ n).widen (by linarith))
  have under : strip ξ ℓ δ ≤ δ • g := fun σ => by
    rw [strip_apply]; split_ifs
    exacts [by simp [one σ ⟨by linarith, by linarith⟩], (gentle δ p.le).1 σ]
  obtain ⟨τ, ⟨hτ, b⟩, layer⟩ := exists_low_layer F m energy p le w₂ tame under
    (by grw [strips ξ ℓ δ l.le short p.le, sqrt_mul' _ (sq_nonneg _), sqrt_sq p.le, hξ.2, c₂]) (Bdl.pi bdl)
  have χ := (gentle τ hτ).profile
  have total : mass (τ • g) + ℓ * δ ≤ 2 * (C * (exp |R| * H)) := by
    grw [← mass_strip (ξ := ξ) l.le, mass_mono tame.profile (gentle δ p.le).profile under, (m τ hτ).mass_le, (m δ p.le).mass_le, b, le, two_mul]
  have rank := F.width_mul_excess_kernel_add χ tame.profile (by rw [mass_strip l.le]; linarith)
  rw [mass_strip l.le] at rank
  have wide : C * τ < F.width := by grw [b]; linarith
  obtain ⟨s, cs, d₁, d₂⟩ := exists_spectator F margin (gentle τ hτ) wide k ((m τ hτ).tame.add tame)
    ((F.K_add_le_left χ tame.profile).lt_of_ne fun e => by simp [e, l.ne', p.ne'] at rank) (cS.union cT) (dS.union_left dT.symm) pos (by linarith)
  have o : On (s.T ∪ s.c.new)ᶜ (pi U) := by have a := s.disjoint; have b := s.c.disjoint; clear * - a b d₁ d₂ oU; sites
  refine ⟨F.sites ∪ s.T ∪ s.c.new, fun b => s.down (U b ⊓ (F.K (τ • g)).pow ι), (F.countable.union cs).union s.c.countable, by clear * - dS d₁ d₂; sites,
    fun b => ⟨s.down_mem (P.inf (mem b) (P.pow (k (F.K_mem _)))), s.down_mem_class₂ (Bdl.inf (bdl b) (Bdl.pow s.bdl.2.1)), ?_⟩, fun α _ i γ fix => ?_⟩
  · have x := Bdl.inf (Bdl.pi bdl) (Bdl.pow s.bdl.2.1)
    have slopes := ((m τ hτ).mono wide.le wide.le).slopes F le_rfl le_rfl; rw [F.T_width, inf_top_eq] at slopes
    obtain ⟨o₁, o₂⟩ : On s.Tᶜ (pi U ⊓ (F.K (τ • g)).pow _) ∧ On s.c.newᶜ (pi U ⊓ (F.K (τ • g)).pow _) := by
      have a := s.disjoint; have b := s.c.disjoint; have c := s.on.2.1; clear * - a b c o; constructor <;> sites
    have h := s.ht_down o₁ o₂ x inf_le_right slopes w.le (by linarith)
    have part := ht_map_le (.pull (b, ·)) (s.down_mem_class₂ x)
    conv_lhs at part => rw [pow_eq_pi, ← pi_inf, s.down_pi, map_pull_pi]
    have sum : ht (pi U) / (exp |R| * H) ≤ Nat.card β / η ^ n := by
      have := ht_nonneg (Bdl.pi bdl)
      grw [← one_le_exp (abs_nonneg R), one_mul, div_le_div_iff₀ (by linarith) (by positivity), ht_pi bdl, mul_comm, mul_sum]; simpa using sum_le_sum (s := univ) fun b _ => low b
    grw [layer, sum] at h
    rw [le_div_iff₀ l, mul_right_comm]; grw [← w₃, part]
    refine le_of_mul_le_mul_left ?_ p
    linear_combination F.width * h + (6 * (Nat.card (β × ι) : ℝ) * F.width - ht (s.down (pi U ⊓ (F.K (τ • g)).pow _))) * rank +
      6 * (Nat.card (β × ι) : ℝ) * F.width * δ * short + δ * w.le
  · obtain _ | _ := isEmpty_or_nonempty α
    · have this (x θ) (X Z : L.Sub (α × ι)) : Q.reductionRankModulo x θ X Z = 0 := le_antisymm (by simpa using Q.reductionRankModulo_le_card x θ X Z) (by simp)
      have z (X Z : L.Sub (α × ι)) : exc X Z ≤ 0 := (excess_le_rk₂ ..).trans (by simpa using rk_mono (le_top (a := X)))
      constructor <;> simp [meanRankModulo, this, z]
    have := Fintype.ofFinite α
    have fixF (a) : ∀ x ∈ F.sites, γ a x = x := fun x m => fix a x (.inl (.inl m))
    convert (Fills.pi fun a => (fills (i a)).perm (fixF a)).imitates (Set.countable_iUnion fun a => (cA (i a)).image (γ a))
      (fun t => (On _).pi fun a => On.mono (On.image (oA _ t) _) (Set.subset_iUnion_of_subset a le_rfl)) χ l l' p total s ((On _).pi fun a => ?_) pos.le ?_ hN ?_ using 1
    · ring
    · simp only [tuple, s.perm_down (fix _), pow_eq_pi, ← pi_inf, s.down_pi, Hom.map_inf, Lax.map_pow, On.fixed (F.on_K _) (fixF _)]
    · rfl
    · simpa only [map_pull_pi, Set.image_compl_eq (γ a).bijective, Site.image_of_fix (S := s.T ∪ s.c.new) fun x m => fix a x (m.imp_left .inr)] using
        On.image ((On _).map (f := .pull (i a, ·)) o) (γ a)
    · rw [Nat.card_prod, Nat.cast_mul, mul_assoc]; gcongr; linarith
    · filter_upwards [eventually_all.2 near] with t h σ le
      simpa using sum_le_sum (s := univ) fun a _ => h (i a) σ (le.trans (fine _))

end RankTwoForms.Heights.Thick
