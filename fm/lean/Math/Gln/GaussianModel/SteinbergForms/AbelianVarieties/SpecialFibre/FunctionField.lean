import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.HomomorphismDivision

noncomputable section
namespace SteinbergForms.Abelian.Scheme
open MvPowerSeries Module Function
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {V W U ι κ μ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ] [Fintype μ]
  {K : Type} [Field K] {p : ℕ} {A : Torus V ι} {B : Torus W κ} {C : Torus U μ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {Λ'' : Submodule ℤ U}
  {X : Scheme A Λ p K} {Y : Scheme B Λ' p K} {Z : Scheme C Λ'' p K} {H G : Matrix ι ι ℂ} {H' : Matrix κ κ ℂ} {L : Type} [Field L]
  [A.HasCM] [Λ.IsLattice ℚ] {ρ : MvPowerSeries ι K →+* L} (i : Injective ρ) {x : tame Λ p → L}

variable (X) in
def functions : Subring (tame Λ p → L) :=
  have _ := i
  have o := Submodule.one_le.1 (le_refl (1 : Submodule K (tame Λ p → MvPowerSeries ι K)))
  { carrier := {x | ∃ S, X.Regular S ∧ ∃ f ∈ S, ∃ g ∈ S, ∀ a, g a ≠ 0 ∧ ρ (f a) = x a * ρ (g a)}
    zero_mem' := ⟨1, X.regular_one, 0, zero_mem _, 1, o, by simp⟩
    one_mem' := ⟨1, X.regular_one, 1, o, 1, o, by simp⟩
    neg_mem' := fun ⟨S, r, f, m, g, n, e⟩ => ⟨S, r, -f, neg_mem m, g, n, fun a => by simpa using e a⟩
    add_mem' := fun ⟨_, r, _, m, _, n, e⟩ ⟨_, s, _, k, _, l, h⟩ => ⟨_, r.mul s, _, add_mem (Submodule.mul_mem_mul m l) (Submodule.mul_mem_mul n k),
      _, Submodule.mul_mem_mul n l, fun a => ⟨mul_ne_zero (e a).1 (h a).1, by simp [e, h]; ring⟩⟩
    mul_mem' := fun ⟨_, r, _, m, _, n, e⟩ ⟨_, s, _, k, _, l, h⟩ => ⟨_, r.mul s, _, Submodule.mul_mem_mul m k,
      _, Submodule.mul_mem_mul n l, fun a => ⟨mul_ne_zero (e a).1 (h a).1, by simp [e, h]; ring⟩⟩ }

theorem Regular.ratio_mem {S} (r : X.Regular S) {f g} (m : f ∈ S) (n : g ∈ S) (z : g ≠ 0) : (fun a => ρ (f a) / ρ (g a)) ∈ X.functions i :=
  ⟨S, r, f, m, g, n, fun a => ⟨r.ne_zero n z a, (div_mul_cancel₀ _ ((map_ne_zero_iff ρ i).2 (r.ne_zero n z a))).symm⟩⟩

variable {i}

theorem functions_ext {y} (m : x ∈ X.functions i) (n : y ∈ X.functions i) {a} (h : x a = y a) : x = y := by
  obtain ⟨S, r, f, m, g, -, e⟩ := sub_mem m n
  obtain rfl := not_imp_not.1 (r.ne_zero m · a) (i (by simp [e, h]))
  exact funext fun b => by simpa [map_eq_zero_iff ρ i, (e b).1, sub_eq_zero] using (e b).2

theorem functions_translate (m : x ∈ X.functions i) (c) : (fun a => x (a + c)) ∈ X.functions i :=
  let ⟨_, r, _, m, _, n, e⟩ := m
  ⟨_, r.translate c, _, Submodule.mem_map_of_mem m, _, Submodule.mem_map_of_mem n, fun a => by simpa using e (a + c)⟩

theorem functions_separate {a b} (h : ∀ x ∈ X.functions i, x a = x b) : a = b := by
  by_contra z
  obtain ⟨H, k⟩ := A.exists_ample Λ
  obtain ⟨f, m, e, u⟩ := X.separates k a b z
  obtain ⟨g, n, -, v⟩ := X.separates k b a (.symm z)
  have z : g ≠ 0 := fun e => v.ne_zero (congrFun e a)
  have w (a) := (map_ne_zero_iff ρ i).2 ((X.regular k).ne_zero n z a)
  have := h _ ((X.regular k).ratio_mem i m n z)
  rw [div_eq_div_iff (w a) (w b), ← map_mul, ← map_mul] at this
  exact ((u.mul v).map constantCoeff).ne_zero (by rw [← i this]; simp [e])

theorem exists_denominator (s : Finset (X.functions i)) : ∃ S, X.Regular S ∧ ∃ g ∈ S, (∀ a, g a ≠ 0) ∧ ∀ x ∈ s, ∃ f ∈ S, ∀ a, ρ (f a) = x.1 a * ρ (g a) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, X.regular_one, 1, Submodule.one_le.1 le_rfl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨S, r, g, m, z, e⟩ := ih
    obtain ⟨T, t, f, a, h, b, k⟩ := x.2
    exact ⟨_, r.mul t, _, Submodule.mul_mem_mul m b, fun a => mul_ne_zero (z a) (k a).1, (Finset.forall_mem_insert ..).2
      ⟨⟨_, Submodule.mul_mem_mul m a, fun a => by simp [k]; ring⟩, fun y n => let ⟨_, a, e⟩ := e y n
        ⟨_, Submodule.mul_mem_mul a b, fun a => by simp [e, mul_assoc]⟩⟩⟩

theorem Hom.Full.exists_point {φ : X.Hom X} (h : φ.Full (Nat.card φ.addr.ker)) (χ : X.functions i →+* L)
    (e : ∀ H, A.Ample Λ H → ∀ f ∈ X.Θ H, ∀ g ∈ X.Θ H, g ≠ 0 → ∀ m, χ ⟨fun a => ρ (φ.pull f a) / ρ (φ.pull g a), m⟩ = ρ (φ.pull f 0) / ρ (φ.pull g 0)) :
    ∃ b, ∀ x, χ x = x.1 b := by
  classical
  by_contra z
  have pos := h.degree.1
  have := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero pos.ne')
  let σ (b : Option φ.addr.ker) : X.functions i →+* L := b.elim χ fun b => (Pi.evalRingHom (fun _ : tame Λ p => L) b.1).comp (X.functions i).subtype
  have inj : Injective fun b => (σ b : X.functions i →* L) := by
    rintro (_ | a) (_ | b) k
    exacts [rfl, (z ⟨b, DFunLike.congr_fun k⟩).elim, (z ⟨a, DFunLike.congr_fun k.symm⟩).elim,
      congrArg _ (Subtype.ext (functions_separate (X := X) (i := i) fun x m => congr($k ⟨x, m⟩)))]
  obtain ⟨s, top⟩ : ∃ s : Finset (X.functions i), Submodule.span L ((fun x b => σ b x) '' s) = ⊤ := by
    have t := span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom (X.functions i) L).comp _ inj)
    obtain ⟨s, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (t ▸ Module.Finite.fg_top)
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (l.trans Set.image_univ.ge)
    exact ⟨s, by rw [← t, e, Finset.coe_image]; rfl⟩
  obtain ⟨S, r, g, m, n, d⟩ := exists_denominator s
  obtain ⟨G, a, E, -, l⟩ := h.exists_conductor
  obtain ⟨H, b, v, v', nv, nv', l⟩ := l S r
  obtain ⟨e₀, me, ne⟩ := (X.regular a).exists_ne
  obtain ⟨c₀, mc, nc⟩ := (X.regular b).exists_ne
  have nz (a) : φ.pull c₀ a ≠ 0 := (map_ne_zero_iff _ h.injective).2 ((X.regular b).ne_zero mc nc _)
  let ε (k) : X.functions i := ⟨_, (X.regular a).ratio_mem i (E k).2 me ne⟩
  let N := Submodule.span L (Set.range fun k b => σ b (ε k))
  have key (f) (m : f ∈ S) : ∃ y : X.functions i, (fun b => σ b y) ∈ N ∧ ∀ a, y.1 a = ρ (f a) * (ρ (v a) / ρ (v' a * e₀ a * φ.pull c₀ a)) := by
    obtain ⟨c, t⟩ := l f m
    let γ (k) : X.functions i := ⟨_, (φ.regular_sys b).ratio_mem i (f := φ.pull (c k)) (g := φ.pull c₀) ⟨_, (c k).2, rfl⟩ ⟨_, mc, rfl⟩ fun e => nz 0 (congrFun e 0)⟩
    have q (k) : ∀ b, σ b (γ k) = (γ k).1 0
      | none => e H b _ (c k).2 _ mc nc _
      | some b => by simp [σ, γ, AddMonoidHom.mem_ker.1 b.2]
    refine ⟨∑ k, γ k * ε k, (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => (γ k).1 0, by ext1; simp [q]⟩, fun a => ?_⟩
    rw [← mul_div_assoc, ← map_mul, mul_comm (f a), ← Pi.mul_apply v, t]
    have := (map_ne_zero_iff ρ i).2 (nv' a)
    simp [γ, ε, Finset.mul_sum, Finset.sum_div]
    exact Fintype.sum_congr _ _ fun k => by field_simp
  obtain ⟨y, -, hy⟩ := key g m
  have ny (b) : σ b y ≠ 0 := by
    have w (a) : y.1 a ≠ 0 := by
      rw [hy]; simp [-pullJets_apply, map_eq_zero_iff ρ i, n, nv, nv', nz, (X.regular ‹A.Ample Λ G›).ne_zero me ne]
    obtain ⟨T, t, f, m, g, n, e⟩ := y.2
    exact ((IsUnit.of_mul_eq_one (a := y) ⟨y.1⁻¹, T, t, g, n, f, m, fun a => ⟨(map_ne_zero_iff ρ i).1 (by simp [e, w, map_eq_zero_iff ρ i]), by simp [e, w]⟩⟩
      (Subtype.ext (funext fun a => mul_inv_cancel₀ (w a)))).map (σ b)).ne_zero
  have le : ⊤ ≤ N.comap (.mulRight L fun b => σ b y) := top ▸ Submodule.span_le.2 (by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨f, m, e⟩ := d x m
    obtain ⟨w, m, k⟩ := key f m
    obtain rfl : w = x * y := Subtype.ext (funext fun a => by rw [k, e, mul_assoc, ← hy]; rfl)
    simp only [map_mul] at m; exact m)
  have := finrank_le_of_span_eq_top (show N = ⊤ from Submodule.eq_top_iff'.2 fun x => by
    simpa [Pi.mul_def, ny] using le (x := fun b => x b / σ b y) trivial)
  rw [finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin, Nat.card_eq_fintype_card] at this; omega

variable [Infinite K] [Fact p.Prime] [CharP K p] [B.HasCM] [Λ'.IsLattice ℚ]

private theorem exists_field (R : Type) [CommRing R] [NoZeroDivisors R] [Nontrivial R] : ∃ (L : Type) (_ : Field L) (ρ : R →+* L), Injective ρ :=
  have := NoZeroDivisors.to_isDomain R; ⟨FractionRing R, inferInstance, algebraMap R _, IsFractionRing.injective R _⟩

set_option maxHeartbeats 800000 in
theorem exists_hom_of_germ (h : A.Ample Λ H) (h' : B.Ample Λ' H') (gen : ∀ j : ℕ, Y.Θ (2 ^ j • H') ≤ Y.Θ H' ^ 2 ^ j) {ψ : Germ ι κ K}
    (hom : X.law.IsHom Y.law ψ) (inj : Injective ψ.pull) {u : MvPowerSeries ι K} (nu : u ≠ 0)
    (l : ∀ g ∈ Y.Θ H', ∃ f ∈ X.Θ H, f 0 = u * ψ.pull (g 0)) (l' : ∀ f ∈ X.Θ H, ∃ g ∈ Y.Θ H', f 0 = u * ψ.pull (g 0)) :
    ∃ φ : X.Hom Y, φ.germ = ψ ∧ ∀ d : X.State, d (φ.sys H') = d (X.Θ H) := by
  obtain ⟨L, _, ρ, i⟩ := exists_field (MvPowerSeries ι K)
  let ρ' := ρ.comp ψ.pull.toRingHom
  have i' : Injective ρ' := i.comp inj
  have big {S} (r : Y.Regular S) : ∃ j : ℕ, Below S (Y.Θ H' ^ j) :=
    let ⟨j, b⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (r.eventually h')).exists; ⟨_, b.trans (.of_le (gen j))⟩
  have lp (j) : ∀ g ∈ Y.Θ H' ^ j, ∃ f ∈ X.Θ H ^ j, f 0 = u ^ j * ψ.pull (g 0) := fun g m => by
    induction m using Submodule.pow_induction_on_right' with
    | algebraMap r => exact ⟨algebraMap _ _ r, (pow_zero (X.Θ H)).ge (Submodule.algebraMap_mem r), by simp⟩
    | add _ _ _ _ _ a b => obtain ⟨f, m, a⟩ := a; obtain ⟨g, n, b⟩ := b; exact ⟨_, add_mem m n, by simp [a, b, mul_add]⟩
    | mul_mem j _ _ a g n =>
      obtain ⟨f, m, a⟩ := a; obtain ⟨g, n, b⟩ := l g n
      exact ⟨_, (pow_succ (X.Θ H) j).ge (Submodule.mul_mem_mul m n), by simp [a, b]; ring⟩
  have rel {S} (r : Y.Regular S) : ∃ T, X.Regular T ∧ ∃ v ≠ 0, ∀ g ∈ S, ∃ f ∈ T, f 0 = v * ψ.pull (g 0) := by
    obtain ⟨j, b⟩ := big r
    obtain ⟨v, w, b⟩ := b {0}
    exact ⟨_, (X.regular h).pow j, _, mul_ne_zero (pow_ne_zero j nu) ((w 0 (by simp)).map ψ.pull).ne_zero, fun g m => by
      simpa [mul_assoc] using lp j _ (b g m)⟩
  have ex (y : Y.functions i') : ∃ x : X.functions i, x.1 0 = y.1 0 := by
    obtain ⟨S, r, f, m, g, n, e⟩ := y.2
    obtain ⟨T, t, v, z, k⟩ := rel r
    obtain ⟨f', m, a⟩ := k f m; obtain ⟨g', n, b⟩ := k g n
    have w : g' 0 ≠ 0 := b ▸ mul_ne_zero z ((map_ne_zero_iff _ inj).2 (e 0).1)
    refine ⟨⟨_, t.ratio_mem i m n fun e => w (congrFun e 0)⟩, div_eq_of_eq_mul ((map_ne_zero_iff ρ i).2 w) ?_⟩
    rw [a, b, map_mul, map_mul, mul_left_comm]; exact congrArg _ (e 0).2
  choose θ t using ex
  have ext {x y : X.functions i} (e : x.1 0 = y.1 0) : x = y := Subtype.ext (functions_ext x.2 y.2 e)
  let Θ : Y.functions i' →+* X.functions i := .mk' ⟨⟨θ, ext (t 1)⟩, fun _ _ => ext (by simp [t])⟩ fun _ _ => ext (by simp [t])
  have pt (a) : ∃ b, ∀ y, (θ y).1 a = y.1 b := by
    obtain ⟨k, c, z⟩ := Tame.exists_order a
    have full := Hom.full_nsmul Y c
    rw [← Tame.card_ker (Λ := Λ') c, show nsmulAddMonoidHom k = (k • Hom.id Y).addr by ext1; simp] at full
    refine full.exists_point ((Pi.evalRingHom (fun _ : tame Λ p => L) a).comp ((X.functions i).subtype.comp Θ)) fun G w f m g n ng mem => ?_
    obtain ⟨T, r, v, nv, e⟩ := rel (Y.regular w)
    obtain ⟨f', m', x⟩ := e f m; obtain ⟨g', n', y⟩ := e g n
    have comm (f) : (k • Hom.id X).germ.pull (ψ.pull f) = ψ.pull ((k • Hom.id Y).germ.pull f) := by
      simp only [← Germ.comp_pull, Hom.nsmul_germ, Hom.id_germ, Germ.comp_id]
      rw [Y.law.mul_comp, Law.mul, ← hom.pt_apply_germ, map_zsmul]; congr; ext1; simp
    have j := (Hom.full_nsmul X c).injective
    have q := functions_ext (θ ⟨_, mem⟩).2 (((k • Hom.id X).regular_pull r).ratio_mem i (Submodule.mem_map_of_mem m') (Submodule.mem_map_of_mem n') fun e =>
      by simpa [y, map_eq_zero_iff _ j, map_eq_zero_iff _ inj, nv, (Y.regular w).ne_zero n ng] using congrFun e 0) (a := 0)
      (by rw [t]; simp [x, y, comm, ρ', mul_div_mul_left, map_eq_zero_iff _ j, map_eq_zero_iff _ i, nv])
    refine Eq.trans (b := (θ ⟨_, mem⟩).1 0) (show (θ ⟨_, mem⟩).1 a = _ from ?_) (t _)
    rw [q]; simp [z]
  choose φ e using pt
  have add (a b) : φ (a + b) = φ a + φ b := functions_separate (X := Y) (i := i') fun y m => by
    have := functions_ext (functions_translate (θ ⟨y, m⟩).2 b) (θ ⟨_, functions_translate m (φ b)⟩).2 (a := 0) (by rw [t]; simp [e])
    simpa [e] using congrFun this a
  choose c m k using fun g : Y.Θ H' => l g g.2
  have cross (f g : Y.Θ H') (z : g.1 ≠ 0) (a) : c f a * ψ.pull (g.1 (φ a)) = c g a * ψ.pull (f.1 (φ a)) := by
    have n := (Y.regular h').ne_zero g.2 z
    have w : c g ≠ 0 := fun e => by simpa [k, nu, n, map_eq_zero_iff _ inj] using congrFun e 0
    have := congrFun (functions_ext ((X.regular h).ratio_mem i (m f) (m g) w) (θ ⟨_, (Y.regular h').ratio_mem i' f.2 g.2 z⟩).2 (a := 0)
      (by rw [t]; simp [k, ρ', mul_div_mul_left, map_eq_zero_iff _ i, nu])) a
    rw [e, div_eq_div_iff ((map_ne_zero_iff ρ i).2 ((X.regular h).ne_zero (m g) w a)) ((map_ne_zero_iff ρ' i').2 (n _))] at this
    exact i (by rw [map_mul, map_mul, mul_comm (ρ (c g a))]; exact this)
  obtain ⟨v, r⟩ : ∃ v, ∀ f, c f = v * pullJets φ ψ f := by
    choose g n j using fun a => Y.exists_unit h' {φ a}
    have j (a) := j a (φ a) (by simp)
    choose v k using fun a => ((j a).map ψ.pull).exists_right_inv
    refine ⟨fun a => c ⟨_, n a⟩ a * v a, fun f => funext fun a => ?_⟩
    simp only [Pi.mul_apply, pullJets_apply]
    linear_combination v a * cross f ⟨_, n a⟩ (fun e => (j a).ne_zero (congrFun e _)) a - c f a * k a
  have eq : X.Θ H = v • pullSys φ ψ (Y.Θ H') := Submodule.ext fun f => by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun n => ?_, by rintro ⟨_, ⟨g, n, rfl⟩, rfl⟩; exact (r ⟨g, n⟩).subst (m _)⟩
    obtain ⟨g, o, e⟩ := l' f n
    exact ⟨_, ⟨g, o, rfl⟩, (r ⟨g, o⟩).symm.trans (sub_eq_zero.1 (X.eq_zero_of_jet h (sub_mem (m _) n) (a := 0) (by simp [k, e])))⟩
  have un : IsUnit v := Pi.isUnit_iff.2 fun a => by
    obtain ⟨f, n, j⟩ := X.exists_unit h {a}
    obtain ⟨g, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 (eq.le n)
    exact isUnit_of_mul_isUnit_left (j a (by simp))
  let Φ : X.Hom Y := ⟨.mk' φ add, ψ, hom, fun a => by
    obtain ⟨j, b⟩ := big (Y.regular a)
    exact (((X.regular h).pow j).of_below ((Y.one_below a).one_pull _ _) ((b.pull φ ψ).trans (by rw [pullSys_pow]; exact .pow (.of_smul_le un eq.ge) j))).2⟩
  exact ⟨Φ, rfl, fun d => eq ▸ (d.smul (Φ.regular_sys h') un).2.symm⟩

end SteinbergForms.Abelian.Scheme
