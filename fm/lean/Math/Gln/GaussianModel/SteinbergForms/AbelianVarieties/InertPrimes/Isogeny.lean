import Gln.GaussianModel.SteinbergForms.AbelianVarieties.InertPrimes.ReflectionLattices
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.ConjugatingClasses

noncomputable section
namespace SteinbergForms.Abelian
open Module Function Filter Topology Scheme Scheme.Hom NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false

variable [Datum] {s s' : Set Col} {P : QPlace} {p : ℕ} [Fact p.Prime] {Λ Λ' : Submodule ℤ D} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ]

local notation "bar" => IsCMField.complexConj M

theorem mul_mem_order {a} (m : a ∈ order) {x : M} (i : IsIntegral ℤ x) : a * ofM x ∈ order := by
  obtain ⟨a, rfl⟩ := ofParts.surjective a
  rw [ofParts_mul]; exact mem_order.2 fun k => i.mul (mem_order.1 m k)

theorem ofM_mem_order {x : M} : (ofM x : D) ∈ order ↔ IsIntegral ℤ x := by
  rw [show (ofM x : D) = ofParts (Pi.single 0 x) by simp [ofParts_single], mem_order, Fin.forall_fin_succ]; simp [isIntegral_zero]

theorem one_mem_order : (1 : D) ∈ order := by simpa using ofM_mem_order.2 isIntegral_one

theorem Intertwines.of_mem_span {f : tame Λ p →+ tame Λ' p} {t : Set (End ℚ D)} (h : ∀ e ∈ t, Intertwines f e e) {e} (m : e ∈ Submodule.span ℚ t) :
    Intertwines f e e := by
  induction m using Submodule.span_induction with
  | mem e m => exact h e m
  | zero => exact ⟨1, one_pos, by simp⟩
  | add _ _ _ _ x y =>
    obtain ⟨k, z, x⟩ := x; obtain ⟨l, w, y⟩ := y
    exact ⟨k * l, mul_pos z w, fun a b e => by simp only [LinearMap.add_apply, map_add]; linear_combination (norm := module) l • x a b e + k • y a b e⟩
  | smul q e _ x =>
    obtain ⟨k, z, x⟩ := x
    obtain ⟨l, w, m⟩ := Tame.exists_nsmul_map Λ' Λ' (q • e)
    obtain ⟨g, t⟩ := Tame.exists_lift (Λ := Λ') (l • (toTame Λ' p).comp (q • e).toAddMonoidHom) fun a h => (map_nsmul (toTame Λ' p) l _).symm.trans (toTame_of_mem (m a h))
    refine ⟨k * l, mul_pos z w, fun a b u => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ b, q.den • b = a := ⟨_, Tame.nsmul_div q.pos a⟩
    obtain ⟨c, v⟩ := toTame_surjective (f (toTame Λ p a))
    rw [map_nsmul, map_nsmul, ← v, ← map_nsmul] at u
    have u : l • toTame Λ' p ((q • e) (q.den • c)) = l • toTame Λ' p ((q • e) b) := (t _).symm.trans ((congrArg g u).trans (t b))
    have d (a) : (q • e) (q.den • a) = q.num • e a := by rw [LinearMap.smul_apply, map_nsmul]; match_scalars; simp
    simp only [d, map_zsmul] at u ⊢
    linear_combination (norm := module) k • u + (l * q.num) • x a c v.symm

theorem exists_generators : ∃ t : Finset (End ℚ D), (∀ e ∈ t, e ∈ commutingEndomorphisms ∧ Surjective e ∧ ∀ a ∈ order, e a ∈ order) ∧ ∀ e ∈ commutingEndomorphisms, e ∈ Submodule.span ℚ t := by
  have := (point ∅).finite
  obtain ⟨t, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℚ) {e : End ℚ D | e ∈ commutingEndomorphisms ∧ Surjective e ∧ ∀ a ∈ order, e a ∈ order}).1 (IsNoetherian.noetherian _)
  refine ⟨t, l, fun u m => e.le ?_⟩
  obtain ⟨q, i⟩ := u.finite_spectrum.exists_notMem
  obtain ⟨k, z, h⟩ := Tame.exists_nsmul_map order order (algebraMap ℚ _ q - u)
  rw [← Submodule.sub_mem_iff_right _ (Submodule.smul_mem _ q (Submodule.subset_span (R := ℚ) (s := {e : End ℚ D | e ∈ commutingEndomorphisms ∧ Surjective e ∧ ∀ a ∈ order, e a ∈ order}) (a := 1)
    ⟨one_mem _, surjective_id, fun _ => id⟩)),
    ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 z.ne'), Nat.cast_smul_eq_nsmul]
  exact Submodule.subset_span ⟨nsmul_mem (sub_mem (commutingEndomorphisms.algebraMap_mem q) m) k,
    Surjective.comp (g := (k • ·)) (fun a => ⟨_, Tame.nsmul_div z a⟩) ((End.isUnit_iff _).1 (spectrum.notMem_iff.1 i)).2, h⟩

variable (s s') in
theorem exists_signed : ∃ η, IsIntegral ℤ η ∧ bar η = η ∧ ∀ c, 0 < signed s s' η c := by
  classical
  obtain ⟨ξ, h⟩ := (dense_type s').exists_mem_open (isOpen_iInter_of_finite fun c => isOpen_lt (f := fun _ => 0)
    (g := fun z : Col → ℂ => if (c ∈ s ↔ c ∈ s') then (z c).re else -(z c).re) (by fun_prop) (by split <;> fun_prop))
    ⟨fun c => if (c ∈ s ↔ c ∈ s') then 1 else -1, Set.mem_iInter.2 fun c => by by_cases h : c ∈ s ↔ c ∈ s' <;> simp [h]⟩
  obtain ⟨k, z, m⟩ := Tame.exists_nsmul_mem order (ofM (ξ + bar ξ) : D)
  refine ⟨k • (ξ + bar ξ), ofM_mem_order.1 (by rwa [map_nsmul]), by simp [add_comm], fun c => ?_⟩
  convert mul_pos (Nat.cast_pos.2 (Nat.add_pos_left z k)) (Set.mem_iInter.1 h c).out
  simp [signed, toComplex_complexConj, add_mul]

theorem exists_conic {η : M} (i : IsIntegral ℤ η) (r : bar η = η) (z : η ≠ 0) : ∃ (C S : ℕ → M) (m : ℕ → ℕ),
    (∀ j, (m j).Coprime p ∧ IsIntegral ℤ (C j) ∧ IsIntegral ℤ (S j) ∧ bar (C j) = C j ∧ bar (S j) = S j ∧ S j ≠ 0 ∧ C j ^ 2 + η * S j ^ 2 = m j ^ 2) ∧
      ∀ σ : M →+* ℂ, Tendsto (fun j => σ (S j / m j)) atTop (𝓝 0) := by
  have hp : p.Prime := Fact.out
  have (j : ℕ) : ∃ (m : ℕ) (μ : 𝓞 M), m.Coprime p ∧ (1 + (p * (j + 1)) ^ 2 * η) * μ = m := by
    let w : 𝓞 M := 1 + (p * (j + 1)) ^ 2 * (show 𝓞 M from ⟨η, i⟩)
    have c : IsCoprime w p := ⟨1, -(p * (j + 1) ^ 2 * (show 𝓞 M from ⟨η, i⟩)), by ring⟩
    have n : w ≠ 0 := fun e => by
      have := ((isCoprime_zero_left (x := (p : 𝓞 M))).1 (e ▸ c)).map (Algebra.norm ℤ (S := 𝓞 M))
      rw [← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, isUnit_pow_iff finrank_pos.ne'] at this
      exact hp.not_isUnit (Int.ofNat_isUnit.1 this)
    obtain ⟨a, m, d, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := (Ideal.span {w}).absNorm) (by simpa) p hp.ne_one
    obtain ⟨μ, h⟩ := (c.pow_right (n := a)).dvd_of_dvd_mul_left (z := (m : 𝓞 M)) (by exact_mod_cast e ▸ Ideal.mem_span_singleton.1 (Ideal.span {w}).absNorm_mem)
    exact ⟨m, μ, (hp.coprime_iff_not_dvd.2 d).symm, congr(($h).1).symm⟩
  choose m μ c e using this
  have pos (j) : (m j : M) ≠ 0 := Nat.cast_ne_zero.2 (Tame.pos_of_coprime (c j)).ne'
  have nz (j) := mul_ne_zero_iff.1 ((e j).trans_ne (pos j))
  have real (j) : bar (μ j) = μ j := mul_left_cancel₀ (nz j).1 (by rw [e]; simpa [r] using congr(bar $(e j)))
  have t (j : ℕ) : IsIntegral ℤ (p * (j + 1) : M) := mod_cast isIntegral_natCast _
  refine ⟨fun j => (1 - (p * (j + 1)) ^ 2 * η) * μ j, fun j => 2 • (p * (j + 1) * μ j), m, fun j => ⟨c j, (isIntegral_one.sub (((t j).pow 2).mul i)).mul (μ j).2,
    ((t j).mul (μ j).2).nsmul 2, by simp [r, real], by simp [real, map_ofNat], by simp [(nz j).2, hp.ne_zero, Nat.cast_add_one_ne_zero], by rw [← e]; ring⟩, fun σ => ?_⟩
  have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).div_const (p : ℂ)
  convert (l.const_mul 2).div ((l.pow 2).add_const (σ η)) (by simpa) using 2 with j
  · have := Nat.cast_add_one_ne_zero (R := ℂ) j
    have := Nat.cast_ne_zero (R := ℂ).2 hp.ne_zero
    have := (map_ne_zero σ).2 (nz j).2
    simp [← e, map_ofNat]; field_simp
  · simp

variable (s s') in
theorem exists_both {e} (m : e ∈ commutingEndomorphisms) : ∃ u : ((point s).prod (point s')).Hom ((point s).prod (point s')), u.map = e.prodMap e := by
  obtain ⟨u, a⟩ := exists_linear s m; obtain ⟨w, b⟩ := exists_linear s' m
  exact ⟨((Torus.Hom.inl ..).comp (u.comp (.fst ..))).add ((Torus.Hom.inr ..).comp (w.comp (.snd ..))), by ext1 <;> ext1 <;> simp [a, b]⟩

set_option maxHeartbeats 800000 in
theorem exists_scales (X : Model (point s) order P) (Y : Model (point s') order P) (odd : P.p ≠ 2) {fr} (f : P.Frobenius 1 fr)
    (cj : ∀ σ : M →+* Qbar, fr.comp σ = σ.comp (bar : M →+* M)) (models : ∀ (L : Submodule ℤ (D × D)) [L.IsLattice ℚ], LeAt P.p (order.prod order) L →
      LeAt P.p L (order.prod order) → Nonempty (Model ((point s).prod (point s')) L P)) : ∃ (φ : X.fibre.Hom Y.fibre) (r : _), Scales φ r := by
  classical
  have refl : LeAt P.p (order.prod order) (order.prod order) := fun _ m => Tame.mem_iff.2 ⟨1, by simp, by rwa [one_smul]⟩
  obtain ⟨Z⟩ := models _ refl refl
  obtain ⟨_, sc⟩ := (X.exists_scalar _ (action_pure s) f cj).choose_spec.prod (Y.exists_scalar _ (action_pure s') f cj).choose_spec Z
  obtain ⟨H', dg, amp'⟩ := exists_ample_diag s' order
  have col : Columns H' := fun _ _ z => dg fun e => z (e ▸ rfl)
  obtain ⟨η, iη, rη, pos⟩ := exists_signed s s'
  have nη : η ≠ 0 := fun e => by simpa [signed, e] using pos (Classical.arbitrary _)
  have fH := col.form_transfer (s := s) (s' := s') rη
  have amp : (point s).Ample order (transfer s s' (signed s s' η) H') := ⟨col.posDef amp'.1 pos, fun a x b y => fH a b ▸ amp'.2 _ (mul_mem_order x iη) _ y⟩
  have dH : (transfer s s' (signed s s' η) H').IsDiag := fun _ _ z => by simp [transfer, dg z]
  generalize transfer s s' (signed s s' η) H' = H at fH amp dH
  obtain ⟨G, eG⟩ : ∃ G, G = (Torus.Hom.fst (point s) (point s')).cls H + (Torus.Hom.snd (point s) (point s')).cls H' := ⟨_, rfl⟩
  have fG (a b) : ((point s).prod (point s')).form G a b = (point s).form H a.1 b.1 + (point s').form H' a.2 b.2 := by simp [eG, Torus.Hom.form_cls]
  have ampG : ((point s).prod (point s')).Ample (order.prod order) G := by
    refine ⟨?_, fun a x b y => ?_⟩
    · rw [((point s).prod (point s')).ext_form (H := G) (G := .fromBlocks H 0 0 H') fun a b => (fG a b).trans (by simp [Torus.form, herm_fromBlocks])]
      have := amp.1.isUnit.invertible
      exact (Matrix.PosSemidef.posDef_iff_isUnit (by simpa using (amp.1.fromBlocks₁₁ 0 H').2 (by simpa using amp'.1.posSemidef))).2
        (Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨amp.1.isUnit, amp'.1.isUnit⟩)
    · obtain ⟨k, u⟩ := amp.2 _ x.1 _ y.1; obtain ⟨l, v⟩ := amp'.2 _ x.2 _ y.2
      exact ⟨k + l, by rw [fG, u, v, Int.cast_add, mul_add]⟩
  obtain ⟨C, S, m, h, lim⟩ := exists_conic (p := P.p) iη rη nη
  choose co iC iS rC rS nS eq using h
  obtain ⟨t, gen, span⟩ := exists_generators
  choose e he using fun k : t => exists_both s s' (gen k k.2).1
  obtain ⟨T, hT⟩ : ∃ T : ℕ → End ℚ (D × D), ∀ j a, T j a = (a.1 * ofM (C j) + a.2 * ofM (S j), a.1 * ofM (η * S j) - a.2 * ofM (C j)) :=
    ⟨fun j => (AddMonoidHom.mk' _ fun _ _ => by simp [add_mul, add_add_add_comm, add_sub_add_comm]).toRatLinearMap, fun _ _ => rfl⟩
  obtain ⟨i, fr⟩ := sc.exists_frequently odd models ampG T m co
    (fun j a => by
      let : Module M D := .compHom D (action s).act
      simp only [hT, show ∀ (a : D) (x : M), a * ofM x = x • a from fun _ _ => rfl]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> match_scalars <;> first | linear_combination eq j | ring1)
    (fun j a m => hT j a ▸ ⟨add_mem (mul_mem_order m.1 (iC j)) (mul_mem_order m.2 (iS j)), sub_mem (mul_mem_order m.1 (iη.mul (iS j))) (mul_mem_order m.2 (iC j))⟩)
    (fun j a b => by
      have x := congr((point s').form H' (a.1 * ofM (η * $(eq j))) b.1 + (point s').form H' (a.2 * ofM $(eq j)) b.2)
      simp only [← Nat.cast_pow, map_mul ofM η (Nat.cast _), map_natCast, ← mul_assoc a.1, ← nsmul_eq_mul', Torus.form_nsmul_left, mul_add, map_add, Torus.form_add_left,
        map_nsmul, mul_smul_comm] at x
      simp only [fG, fH, hT, add_mul, sub_mul, Torus.form_add_left, Torus.form_add_right, Torus.form_sub_left, Torus.form_sub_right, col.form_mul, mul_assoc, ← map_mul ofM,
        map_mul bar, rC, rS, rη]
      push_cast at x; ring_nf at x ⊢; linarith) e
    (fun k a m => he k ▸ ⟨(gen k k.2).2.2 _ m.1, (gen k k.2).2.2 _ m.2⟩) (fun k => he k ▸ (gen k k.2).2.1.prodMap (gen k k.2).2.1)
    fun j k a => by simp only [he, hT, LinearMap.prodMap_apply, map_add, map_sub, mem_linears.1 (gen k k.2).1]
  obtain ⟨j, ⟨γ, st, rel⟩, small⟩ := (fr.and_eventually (eventually_all.2 fun σ =>
    (((lim σ).const_mul (σ η)).norm.const_mul (m i : ℝ)).eventually_lt_const (u := 1) (by simp))).exists
  obtain ⟨ι, hι⟩ := X.exists_is Z (.inl ..) (by simp)
  obtain ⟨p₁, h₁⟩ := Z.exists_is X (.fst ..) fun _ => And.left
  obtain ⟨p₂, h₂⟩ := Z.exists_is Y (.snd ..) fun _ => And.right
  choose g hg using fun a : D => toTame_surjective (γ.addr (toTame _ _ (a, 0)))
  have lin {s} {Y : Model (point s) order P} {q : Z.fibre.Hom Y.fibre} {u : D × D → D} (h : q.Is u) (c : ∀ (e : End ℚ D) a, u (e.prodMap e a) = e (u a)) (w) (m : w ∈ commutingEndomorphisms) :
      Intertwines (q.comp (γ.comp ι)).addr w w := .of_mem_span (fun w m => ⟨1, one_pos, fun a b k => by
    obtain ⟨l, x⟩ := Tame.exists_lift (Λ := order) ((toTame order P.p).comp w.toAddMonoidHom) fun a h => toTame_of_mem ((gen w m).2.2 a h)
    have y := (rel _ _ (hg a).symm).1 ⟨w, m⟩
    rw [he, LinearMap.prodMap_apply, map_zero] at y
    simpa [-LinearMap.prodMap_apply, hι.eq, ← hg a, h.eq, x, y, c] using congrArg l k⟩) (span w m)
  obtain ⟨x, ix, is⟩ := X.exists_is_ofM _ (lin h₁ fun _ _ => rfl)
  have z := mul_pos (Tame.pos_of_coprime (co i)) (Tame.pos_of_coprime (co j))
  have sum (d : X.fibre.State) : (d.push (p₁.comp (γ.comp ι))).cls H + (d.push (p₂.comp (γ.comp ι))).cls H' = ((m i * m j) ^ 2 : ℕ) * d.cls H := by
    rw [d.push_comp, d.push_comp p₂, h₁.cls amp.rational, h₂.cls amp'.rational, ← map_add, ← eG, d.push_comp, st, hι.cls ampG.rational,
      (point s).ext_form (H := (Torus.Hom.inl ..).cls G) (G := H) (by simp [Torus.Hom.form_cls, fG])]
    simp
  have le (c) : ‖toC (type s c x)‖ ^ 2 ≤ ((m i * m j) ^ 2 : ℕ) := Model.norm_le_of_states (action s) is amp dH (pow_pos z 2)
    (fun d => (sum d).le.trans' (le_add_of_nonneg_right (State.cls_nonneg _ amp'.rational amp'.1.posSemidef))) (c, 0)
  have le (σ : M →+* Qbar) : ‖toC (σ x)‖ ^ 2 ≤ ((m i * m j) ^ 2 : ℕ) := by
    obtain ⟨c | c, rfl⟩ := (type_bijective s).2 σ
    exacts [le c, by simpa [toComplex_complexConj] using le c]
  obtain ⟨h, eh⟩ : ∃ h, h = ((m i * m j) ^ 2 : ℕ) - x * bar x := ⟨_, rfl⟩
  have rh : bar (h * η) = h * η := by simp [eh, rη, mul_comm]
  have pull : Pull (p₂.comp (γ.comp ι)) H' (transfer s s' (signed s s' (h * η)) H') := fun d => by
    rw [eq_sub_of_add_eq' (sum d), Is.cls (u := (action s).toHom x) is amp.rational, ← nsmul_eq_mul, ← map_nsmul, ← map_sub]
    refine congrArg _ ((point s).ext_form fun a b => ?_)
    rw [col.form_transfer rh, show h * η = (m i * m j) ^ 2 • η - x * η * bar x by rw [eh]; simp; ring]
    simp only [Torus.sub_form, Torus.nsmul_form, Torus.Hom.form_cls, fH, Torus.Action.toHom_map, action_act, col.form_mul, map_sub, map_nsmul, map_mul, mul_sub,
      mul_smul_comm, Torus.form_sub_left, Torus.form_nsmul_left, mul_assoc]
  suffices n : h ≠ 0 from ⟨_, _, pull.scales rh col amp'.rational amp'.1 (fun c => by
    have e : toC (type s' c h) = (((m i * m j) ^ 2 : ℕ) - ‖toC (type s' c x)‖ ^ 2 : ℝ) := by simp [eh, toComplex_complexConj, Complex.mul_conj']
    convert mul_pos ((sub_nonneg.2 (le (type s' c))).lt_of_ne' fun k => n (by rw [k] at e; simpa using e)) (pos c)
    simp only [signed, map_mul, e, Complex.re_ofReal_mul, mul_ite, mul_neg]) (lin h₂ fun _ _ => rfl)⟩
  rintro rfl
  obtain ⟨c, w, disc⟩ := exists_discrete X.fibre Y.fibre amp amp'
  have zero := disc (p₂.comp (γ.comp ι)) fun d => by
    rw [d.sys_eq _ amp', pull, show transfer s s' (signed s s' (0 * η)) H' = 0 by ext; simp [transfer, signed], map_zero]
    exact mul_nonneg w.le (d.nonneg (X.fibre.regular amp))
  have γis (a : D) : γ.addr (toTame _ _ (a, 0)) = toTame _ _ (a * ofM x, 0) := by
    obtain ⟨κ, hκ⟩ := Y.exists_is Z (.inr ..) (by simp)
    have := congr(ι.addr $(is a) + κ.addr (($zero).addr (toTame _ _ a)))
    simpa [hι.eq, hκ.eq, ← hg, h₁.eq, h₂.eq, ← map_add] using this
  have mj := Tame.pos_of_coprime (co j)
  have k := congrArg p₂.addr ((rel _ _ (γis (((m j ^ 2 : ℕ) : ℚ)⁻¹ • 1))).2 ⟨(Tame.nsmul_div (pow_pos mj 2) (1 : D)).symm.subst one_mem_order, by simp⟩)
  rw [h₂.eq, hT, map_zero] at k
  simp only [Torus.Hom.snd_map, LinearMap.snd_apply, zero_mul, sub_zero, smul_mul_assoc, one_mul, ← map_mul] at k
  rw [Tame.div_eq_zero ((co j).pow_left 2) (ofM_mem_order.2 (ix.mul (iη.mul (iS j)))), ← map_rat_smul, ofM_mem_order] at k
  have nx : x ≠ 0 := fun e => by simp [e, -Nat.cast_mul, eq_comm (a := (0 : M)), z.ne'] at eh
  obtain ⟨σ, big⟩ := exists_conjugate_one_le_norm (α := ⟨_, k⟩) (RingOfIntegers.coe_ne_zero_iff.1 (show ((m j ^ 2 : ℕ) : ℚ)⁻¹ • (x * (η * S j)) ≠ 0 by simp [nx, nη, nS, mj.ne']))
  refine (small σ).not_ge (big.trans ?_)
  obtain ⟨σ, rfl⟩ := exists_toComplex_comp σ
  have := le_of_sq_le_sq (b := (m i * m j : ℝ)) (mod_cast le σ) (by positivity)
  show ‖toC (σ (((m j ^ 2 : ℕ) : ℚ)⁻¹ • (x * (η * S j))))‖ ≤ _
  simp [Rat.smul_def]
  grw [this]; exact le_of_eq (by field_simp)

end SteinbergForms.Abelian
