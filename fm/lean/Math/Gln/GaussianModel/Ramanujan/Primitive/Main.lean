import Gln.GaussianModel.Ramanujan.Primitive.Component
import Gln.GaussianModel.Ramanujan.Primitive.LatticeBasisAverage

noncomputable section

namespace RamanujanBound.Primitive

open Variety Tube RamanujanBound.Lat Module Finset
open scoped MatrixGroups Classical

variable {𝔖 : Setup} {Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K)} (C : 𝔖.Carrier Γ) {I : Finset 𝔖.N} (P : 𝔖.Part I)

variable (𝔖) in
abbrev Rational := Submodule 𝔖.F.𝔽 (Fin (𝔖.m + 1) → 𝔖.F.𝔽)

variable {d : Rational 𝔖 ⊕ Rational 𝔖} {W : Rational 𝔖}

def lo : Rational 𝔖 ⊕ Rational 𝔖 → Rational 𝔖 := Sum.elim ⊥ id

@[inherit_doc lo] def hi : Rational 𝔖 ⊕ Rational 𝔖 → Rational 𝔖 := Sum.elim id ⊤

variable (I) in
def divisors : Finset (Rational 𝔖 ⊕ Rational 𝔖) :=
  {d | finrank 𝔖.F.𝔽 (hi d) = finrank 𝔖.F.𝔽 (lo d) + 𝔖.m ∧ finrank 𝔖.F.𝔽 (lo d) ≤ #I ∧ #I < finrank 𝔖.F.𝔽 (hi d)}

theorem mem_divisors : d ∈ divisors I ↔ IsBoundary (P.g • std ..) (ofSub _ P.g (lo d)) (ofSub _ P.g (hi d)) := by
  have := P.level
  have := level_ofSub (O := 𝔖.F.O) (g := P.g) (U := lo d)
  have := level_ofSub (O := 𝔖.F.O) (g := P.g) (U := hi d)
  rw [divisors, mem_filter_univ]
  refine ⟨fun h => ⟨⟨by cases d <;> simp [lo, hi, -ofSub_bot, -ofSub_top], (scale_le_scale.2 ofSub_le).trans le_ofSub, by omega, by omega⟩,
    le_ofSub, ofSub_le, by omega⟩, ?_⟩
  rintro ⟨⟨-, -, _, _⟩, -, -, _⟩; omega

theorem between_congr (P' : 𝔖.Part I) (w) (V W : Rational 𝔖) :
    (P.pair w).Between (ofSub _ P.g V) (ofSub _ P.g W) ↔ (P'.pair w).Between (ofSub _ P'.g V) (ofSub _ P'.g W) := by
  simp only [Pair.Between, Setup.Part.pair_lower, Setup.Part.pair_upper, extend_ofSub, ofSub_le_ofSub]

theorem exists_pluecker {J : Finset (Fin (𝔖.m + 1))} (dim : finrank 𝔖.F.𝔽 W + #J = 𝔖.m + 1) :
    ∃ E, ∀ w (M : Matrix (Fin (𝔖.m + 1)) (Fin (𝔖.m + 1)) 𝔖.k) (L : 𝔖.F.WLat 𝔖.k _),
    L = ofSub _ (𝔖.F.extendGL 𝔖.k P.g) (colSpan M J) → (P.pair w).lower ≤ L → L ≤ (P.pair w).upper → L.level + #I = #J →
      (pluecker J E M = 0 ↔ ∃ d ∈ divisors I, W ∈ Set.Icc (lo d) (hi d) ∧ (P.pair w).Between (ofSub _ P.g (lo d)) (ofSub _ P.g (hi d))) := by
  obtain ⟨E, e⟩ := exists_colSpan (k := 𝔖.k) (J := Jᶜ) (W := W) (by rw [card_compl, Fintype.card_fin]; omega)
  refine ⟨E, fun w M L hL a b lev => ?_⟩
  have := P.level
  have level (V : Rational 𝔖) := level_ofSub (O := 𝔖.F.O) (g := P.g) (U := V)
  refine .trans ?_ (((on_pair P w).meets_iff (W := ofSub _ P.g W) le_ofSub ofSub_le a b (by rw [level]; omega)).trans ⟨?_, ?_⟩)
  · rw [pluecker_eq_zero, hL, extend_ofSub, ← e, ← ofSub_sup, level_ofSub, ← extend_smul_std, level_map, Ne, Submodule.eq_top_iff_finrank_eq]
    have := (colSpan M J ⊔ colSpan E Jᶜ).finrank_le
    rw [finrank_fin_fun] at this ⊢; omega
  · rintro (⟨B, e, l, l', b⟩ | ⟨B, e, l, l', b⟩)
    · obtain ⟨V, rfl⟩ := exists_ofSub 𝔖.F.𝔽 (le_ofSub.trans l) l'
      refine ⟨.inl V, (mem_divisors P).2 ?_, ⟨bot_le, ofSub_le_ofSub.1 l⟩, by simpa [lo, hi]⟩
      simpa [lo, hi] using IsBoundary.mk (window_of_between b (scale_le_scale.2 l')) le_rfl l' (by rw [level_scale]; omega)
    · obtain ⟨V, rfl⟩ := exists_ofSub 𝔖.F.𝔽 l' (l.trans ofSub_le)
      refine ⟨.inr V, (mem_divisors P).2 ?_, ⟨ofSub_le_ofSub.1 l, le_top⟩, by simpa [lo, hi]⟩
      simpa [lo, hi] using IsBoundary.mk (window_of_between b l') l' le_rfl (by omega)
  · rintro ⟨V | V, m, l, b⟩ <;> have e := ((mem_divisors P).1 m).level <;>
      simp only [lo, hi, Sum.elim_inl, Sum.elim_inr, Pi.bot_apply, Pi.top_apply, id, ofSub_bot, ofSub_top, level_scale] at e b l
    exacts [.inl ⟨ofSub _ P.g V, by omega, ofSub_le_ofSub.2 l.2, ofSub_le, b⟩, .inr ⟨ofSub _ P.g V, by omega, ofSub_le_ofSub.2 l.1, le_ofSub, b⟩]

variable {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) [IsSmallLattice Γ]

def total (n : Rational 𝔖 ⊕ Rational 𝔖 → ℕ) : M →ₗ[ℂ] C.unif.cover.Test ρ :=
  ∑ d ∈ divisors I, n d • C.cycle ρ (ofSub _ P.g (lo d)) (ofSub _ P.g (hi d))

variable (I) in
def Fits (e : ℕ) (n : Rational 𝔖 → Rational 𝔖 ⊕ Rational 𝔖 → ℕ) : Prop :=
  ∀ W : Rational 𝔖, finrank 𝔖.F.𝔽 W = e → ∀ d ∈ divisors I, (n W d ≠ 0 ↔ W ∈ Set.Icc (lo d) (hi d))

include P in
theorem exists_multiplicities {i : ℕ} (hi' : i + #I = 𝔖.m) : ∃ (g : C.X.G) (n n' : _), C.weight g ≠ 0 ∧ Fits I (i + 1) n ∧ Fits I i n' ∧
    ∀ (P : 𝔖.Part I) (W W' : Rational 𝔖), finrank 𝔖.F.𝔽 W = i + 1 → finrank 𝔖.F.𝔽 W' = i →
      Test.chern g ∘ₗ C.cycle ρ ((P.g • std ..).scale 1) (P.g • std ..) = total C P ρ (n W) + total C P ρ (n' W') := by
  have := Frame.isDomain_functionRing (k := 𝔖.k) 𝔖.F 𝔖.p_mul_r' P.zero
  have : C.unif.cover.Smooth := ⟨C.isCarrier.smooth⟩
  let y (P : 𝔖.Part I) (d) := C.generic (ofSub _ P.g (lo d)) (ofSub _ P.g (hi d))
  let R := proper (C.placing P) (C.generic ((P.g • std ..).scale 1) (P.g • std ..))
  have bd (P : 𝔖.Part I) {d} (m : d ∈ divisors I) := (mem_divisors P).1 m
  have inj (P : 𝔖.Part I) {d d'} (m : d ∈ divisors I) (m' : d' ∈ divisors I) (l : y P d' ≤ y P d) : d = d' := by
    obtain ⟨a, b⟩ := (bd P m).eq C P (bd P m') l
    have e := (bd P m).level
    rw [ofSub_inj] at a b
    rcases d with V | V <;> rcases d' with V' | V' <;> dsimp [lo, hi] at a b e <;> subst_vars <;> first | rfl | (simp at e; omega)
  choose! ord mul zero order using fun d (m : d ∈ divisors I) => (covers C P).exists_orders ((bd P m).covBy C P)
  have pow {d} (m : d ∈ divisors I) (φ : R) (n : ℕ) : ord d (φ ^ n) = n * ord d φ := by
    induction n with
    | zero => simpa using mul d m 1 1
    | succ n ih => rw [pow_succ, mul d m, ih, add_one_mul]
  let Z (φ : 𝔖.Frames I 𝔖.k → 𝔖.k) := ∀ w, φ w = 0 → ∃ d ∈ divisors I, (P.pair w).Between (ofSub _ P.g (lo d)) (ofSub _ P.g (hi d))
  have key {φ} (reg : φ ∈ Frame.funs 𝔖.k 𝔖.F.p 𝔖.r' I) (S : _ → Prop)
      (h : ∀ w, φ w = 0 ↔ ∃ d ∈ divisors I, S d ∧ (P.pair w).Between (ofSub _ P.g (lo d)) (ofSub _ P.g (hi d))) :
      ∃ ψ : R, ψ.1 = φ ∧ Z ψ ∧ ∀ d ∈ divisors I, (ord d ψ ≠ 0 ↔ S d) := by
    have z : Z φ := fun w z => ((h w).1 z).imp fun _ h => ⟨h.1, h.2.2⟩
    have h (w) : φ w = 0 ↔ ∃ d ∈ divisors I, S d ∧ y P d ≤ (C.placing P).pt w :=
      (h w).trans (exists_congr fun d => and_congr_right fun m => and_congr_right' ((bd P m).le_pt C P).symm)
    refine ⟨⟨φ, reg, ⋃ d ∈ (divisors I).filter S, Set.Ici (y P d), isClosed_biUnion_finset fun _ _ => isClosed_Ici, fun m => ?_,
      by simp [h, and_assoc]⟩, rfl, z, fun d m => (zero d m _).not.trans ?_⟩
    · obtain ⟨d, m, l⟩ := Set.mem_iUnion₂.1 m
      exact ((bd P (mem_filter.1 m).1).covBy C P).lt.not_ge l
    refine Iff.intro (a := ¬∃ w, y P d ≤ (C.placing P).pt w ∧ φ w ≠ 0) (fun n => ?_) fun s ⟨w, l, n⟩ => n ((h w).2 ⟨d, m, s, l⟩)
    obtain ⟨w, l, out, -⟩ := (covers C P).exists_notMem ((bd P m).covBy C P).le
      (isClosed_biUnion_finset (s := (divisors I).erase d) fun d _ => isClosed_Ici (a := y P d))
      (fun z => let ⟨_, m', l⟩ := Set.mem_iUnion₂.1 z; ne_of_mem_erase m' (inj P m (mem_of_mem_erase m') l).symm) (Ideal.one_notMem _)
    obtain ⟨d', m', s, l'⟩ := (h w).1 (not_not.1 fun z => n ⟨w, l, z⟩)
    rwa [← not_not.1 fun ne : d' ≠ d => out (Set.mem_iUnion₂.2 ⟨d', mem_erase.2 ⟨ne, m'⟩, l'⟩)]
  have card := card_insert_of_notMem P.zero
  have lower (W : Rational 𝔖) (dim : finrank 𝔖.F.𝔽 W = i + 1) : ∃ E, ∃ ψ : R, ψ.1 = (fun w => pluecker I E w.A.1) ∧
      Z ψ ∧ ∀ d ∈ divisors I, (ord d ψ ≠ 0 ↔ W ∈ Set.Icc (lo d) (hi d)) :=
    (exists_pluecker P (W := W) (J := I) (by omega)).imp fun E h => key (pluecker_mem fun i j => (Frame.mem_funs i j).1) _
      fun w => h w _ _ (P.pair_lower w) le_rfl (P.pair w).le (by rw [Pair.level_lower, zero_add])
  have upper (W : Rational 𝔖) (dim : finrank 𝔖.F.𝔽 W = i) : ∃ E, ∃ ψ : R, ψ.1 = (fun w => pluecker (insert 0 I) E (w.A.1.map (· ^ 𝔖.F.q))) ∧
      Z ψ ∧ ∀ d ∈ divisors I, (ord d ψ ≠ 0 ↔ W ∈ Set.Icc (lo d) (hi d)) :=
    (exists_pluecker P (W := W) (J := insert 0 I) (by omega)).imp fun E h => key (pluecker_mem fun i j => pow_mem (Frame.mem_funs i j).1 _) _
      fun w => h w _ _ (P.pair_upper w) (P.pair w).le le_rfl (by rw [Pair.level_upper]; omega)
  choose! E φ eφ zφ fit using lower
  choose! E' ψ eψ zψ fit' using upper
  obtain ⟨a, b, ha, hb, u, reg, u0, weight⟩ := Frame.exists_unit 𝔖.k 𝔖.F 𝔖.p_mul_r' P.zero
  obtain ⟨u, rfl, -, unit⟩ := key reg (fun _ => False) (by simpa)
  obtain ⟨H, pos⟩ := C.exists_pos
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le pos.le
  have p := 𝔖.F.p_prime.one_lt
  have q : 𝔖.F.p < 𝔖.F.q := 𝔖.p_mul_r' ▸ lt_mul_right (by omega) (one_lt_pow₀ p (by omega))
  obtain ⟨a0, b0, N0, q0⟩ : a ≠ 0 ∧ b ≠ 0 ∧ N ≠ 0 ∧ 𝔖.F.q ≠ 0 := by omega
  refine ⟨𝔖.F.q • H, fun W d => (𝔖.m + 1) * N * (a * ord d (φ W)), fun W d => (𝔖.m + 1) * N * (b * ord d (ψ W)), by simp [q0, pos.ne'],
    fun W e d m => .trans (by simp [a0, N0]) (fit W e d m), fun W e d m => .trans (by simp [b0, N0]) (fit' W e d m), fun P' W W' e e' => ?_⟩
  let s := (u * φ W ^ a * ψ W' ^ b) ^ ((𝔖.m + 1) * N)
  have wt (P' : 𝔖.Part I) : HasWeight (C.placing P') (𝔖.F.q • H) s := (hasWeight_iff C P').2 ⟨s.2.1, fun w w' h => by
    simp only [s, SubmonoidClass.coe_pow, Submonoid.coe_mul, Pi.pow_apply, Pi.mul_apply, eφ W e, eψ W' e', weight _ _ w w' h]
    rw [mul_pow, map_nsmul, hN, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast, ← pow_mul, ← pow_mul, mul_left_comm 𝔖.F.q]⟩
  ext m
  rw [LinearMap.comp_apply, C.cycle_apply ρ (window_part P'), (covers C P').chern_eq_sum (C := C.unif.cover) (S := divisors I) (y := y P')
    (n := (ord · s)) (C.unif.image_subset ((C.generic_le_iff (window_part P')).1 le_rfl)) (wt P') (fun _ m _ m' e => inj P' m m' e.ge)
    (fun _ m => (bd P' m).covBy C P'), total, total, ← sum_add_distrib, LinearMap.sum_apply]
  · refine sum_congr rfl fun d m => ?_
    rw [← add_smul, LinearMap.smul_apply, C.cycle_eq_spread ρ (window_part P') (bd P' m).toWindow le_ofSub ofSub_le]
    simp only [s, pow m, mul d m, not_not.1 (unit d m).1, zero_add, mul_add, y]
  · refine fun d m => (order d m _ s (wt P)).transfer (covers C P) (covers C P') ((bd P m).covBy C P).le ((bd P' m).covBy C P').le
      (by ext; simp only [hasWeight_iff]) (fun w => ?_) (wt P')
    rw [(bd P m).le_pt C P, (bd P' m).le_pt C P', between_congr P P']
  intro w z
  obtain ⟨d, m, b⟩ := (show (φ W).1 w = 0 ∨ (ψ W').1 w = 0 by simpa [s, u0, a0, b0, N0] using z).elim (zφ W e w) (zψ W' e' w)
  exact ⟨d, m, ((bd P' m).le_pt C P').2 ((between_congr P P' ..).1 b)⟩

theorem Fits.isPluecker {e i n} (h : Fits I e n) (zero : 0 ∉ I) (card : i + #I = 𝔖.m) {z : GL 𝔖.N 𝔖.F.K → M →ₗ[ℂ] C.unif.cover.Test ρ}
    (eq : ∀ (P : 𝔖.Part I) (W : Rational 𝔖), finrank 𝔖.F.𝔽 W = e → z P.g = total C P ρ (n W)) :
    IsPluecker 𝔖.F.𝔽 (fun B A => C.cycle ρ (A.scale 1) B) (i + 1) e z := fun W dim => by
  refine ⟨fun V => (max 1 (n W (.inl V)) : ℕ), fun V => (max 1 (n W (.inr V)) : ℕ), by simp, by simp, fun g l => ?_⟩
  let P : 𝔖.Part I := ⟨g, zero, by omega⟩
  have : total C P ρ (n W) =
      ∑ d with finrank 𝔖.F.𝔽 (hi d) = finrank 𝔖.F.𝔽 (lo d) + 𝔖.m ∧ W ∈ Set.Icc (lo d) (hi d),
        max 1 (n W d) • C.cycle ρ (ofSub _ g (lo d)) (ofSub _ g (hi d)) := by
    rw [total, ← Fintype.sum_extend_by_zero, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases m : d ∈ divisors I
    · by_cases z : n W d = 0 <;> simp [m, ← h W dim d m, z, (mem_filter.1 m).2.1, Nat.one_le_iff_ne_zero, -Set.mem_Icc, P]
    · simp only [m, ite_false, right_eq_ite_iff]
      refine fun e => (smul_eq_zero_of_right _ (C.cycle_eq_zero ρ fun w => m ((mem_divisors P).2 ⟨w, le_ofSub, ofSub_le, ?_⟩))).symm
      simp only [level_ofSub]; omega
  rw [show z g = _ from eq P W dim, this]
  simp only [sum_filter, Fintype.sum_sum_type, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
  congr 1 <;> refine sum_congr rfl fun V _ => if_congr (and_congr ?_ (by simp [lo, hi])) (by simp [lo, hi]) rfl
  · change finrank 𝔖.F.𝔽 V = finrank 𝔖.F.𝔽 (⊥ : Rational 𝔖) + _ ↔ _
    rw [finrank_bot]; omega
  · change finrank 𝔖.F.𝔽 (⊤ : Rational 𝔖) = finrank 𝔖.F.𝔽 V + _ ↔ _
    rw [finrank_top, finrank_fin_fun]; omega

end RamanujanBound.Primitive

namespace RamanujanBound.Tube.Setup.Carrier

open Variety Primitive Module Finset
open scoped MatrixGroups

variable {𝔖 : Setup} {Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K)} (C : 𝔖.Carrier Γ) {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M)
  [IsSmallLattice Γ]

theorem sections (pos : 0 < 𝔖.m) (H : C.X.G) :
    Sections (fun B A => C.cycle ρ (A.scale 1) B) fun A => Test.chern H ∘ₗ C.cycle ρ (A.scale 1) A := by
  refine .of_isPluecker (κ := 𝔖.F.𝔽) (by omega) (fun A e B m => C.cycle_eq_zero ρ fun w => ?_) (fun A e B m => C.cycle_eq_zero ρ fun w => ?_)
    fun i lt => ?_
  · have := w.high; have := (mem_down_iff.1 m).2.2; omega
  · have := Lat.level_scale.symm.trans_le w.low; have := (Lat.mem_up_one.1 m).2; omega
  obtain ⟨I, sub, card⟩ := exists_subset_card_eq (s := ({0}ᶜ : Finset 𝔖.N)) (n := 𝔖.m - i) (by simp [card_compl])
  have zero : 0 ∉ I := by simpa using sub
  replace card : i + #I = 𝔖.m := by omega
  obtain ⟨G, n, n', ne, fit, fit', e⟩ := exists_multiplicities C
    ⟨_, zero, show (Lat.diag 𝔖.F.O 𝔖.F.K (Pi.single (0 : 𝔖.N) (-(i + 1) : ℤ))).level + _ = _ by simp; omega⟩ ρ card
  have (d) (l : d ≤ 𝔖.m + 1) : ∃ W : Rational 𝔖, finrank 𝔖.F.𝔽 W = d :=
    let ⟨v, h⟩ := exists_linearIndependent_of_le_finrank (R := 𝔖.F.𝔽) (M := 𝔖.N → 𝔖.F.𝔽) (n := d) (by simpa)
    ⟨_, by simpa using finrank_span_eq_card h⟩
  obtain ⟨W, d⟩ := this (i + 1) lt
  obtain ⟨W', d'⟩ := this i lt.le
  let z (n : _ → ℕ) (g) := ∑ d ∈ divisors I, n d • C.cycle ρ (.ofSub _ g (lo d)) (.ofSub _ g (hi d))
  refine ⟨z (n' W'), z (n W), C.weight H / C.weight G, C.weight H / C.weight G,
    fit'.isPluecker C ρ zero card fun P V h => add_left_cancel ((e P W W' d d').symm.trans (e P W V d h)),
    fit.isPluecker C ρ zero card fun P V h => add_right_cancel ((e P W W' d d').symm.trans (e P V W' h d')), fun g l => ?_⟩
  have : (Test.chern H : Module.End ℂ (C.unif.cover.Test ρ)) = (C.weight H / C.weight G : ℂ) • Test.chern G := by
    rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (by simpa), ← Test.chern_zsmul, ← Test.chern_zsmul]
    exact congrArg _ (C.weight_injective (by simp [mul_comm]))
  rw [this, LinearMap.smul_comp, ← smul_add, add_comm (z ..)]
  exact congrArg _ (e ⟨g, zero, by omega⟩ W W' d d')

theorem primitive (pos : 0 < 𝔖.m) {α : Fin (𝔖.m + 1) → ℂ} {f : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) → M} (eigen : Lat.IsEigen α f)
    (gen : IsGeneric 𝔖.F.q α) (inv : ∀ (γ : Γ) A, f (γ • A) = ρ γ (f A)) {i : ℕ} (le : i ≤ 𝔖.m) {R}
    (reps : IsReps Γ (fun A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) => A.level = i + 1) R) (H : C.X.G) :
    Test.chern H (∑ A ∈ R, C.cycle ρ (A.scale 1) A (f A)) = 0 := by
  have (l : ℤ) : ∃ S, IsReps Γ (fun A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) => A.level = l) S ∧ (l = i + 1 → S = R) :=
    if e : l = i + 1 then ⟨R, e ▸ reps, fun _ => rfl⟩ else (IsSmallLattice.exists_isReps Γ l).imp fun _ h => ⟨h, (absurd · e)⟩
  choose S reps e using this
  rw [map_sum, ← e _ rfl]
  refine (C.sections ρ pos H).sum_eq_zero reps eigen gen (fun γ B A D => ?_) (Nat.lt_succ_of_le le)
  rw [inv, ← C.cycle_smul ρ γ (f D), Lat.sl_smul_scale]; rfl

end RamanujanBound.Tube.Setup.Carrier
