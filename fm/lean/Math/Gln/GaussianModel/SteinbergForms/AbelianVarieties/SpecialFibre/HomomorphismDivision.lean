import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.IsogenyDegree
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.TameTorsion

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module Function Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {V W U ι κ μ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ] [Fintype μ]
  {K : Type} [Field K] {p : ℕ} {A : Torus V ι} {B : Torus W κ} {C : Torus U μ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {Λ'' : Submodule ℤ U}
  {X : Scheme A Λ p K} {Y : Scheme B Λ' p K} {Z : Scheme C Λ'' p K} {H G : Matrix ι ι ℂ} {H' : Matrix κ κ ℂ}

theorem Below.of_forall [Infinite K] {T : Type} {S S' : Submodule K (T → MvPowerSeries ι K)} (h : ∀ a, ∃ u : T → _, IsUnit (u a) ∧ ∀ f ∈ S, u * f ∈ S') :
    Below S S' := fun s => by
  obtain ⟨u, e⟩ := exists_det_ne (K := K) (E := ↥(S' / S)) (I := Unit) (fun a => ⟨⟨fun u => .of fun _ _ => constantCoeff (u.1 a), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (fun a => let ⟨u, i, l⟩ := h a; ⟨⟨u, l⟩, by rw [Matrix.det_unique]; exact (i.map constantCoeff).ne_zero⟩) s
  exact ⟨u, fun a m => isUnit_iff_constantCoeff.2 ((Matrix.det_unique _).symm.trans_ne (e a m)).isUnit, u.2⟩

theorem Below.exists_ratio {T : Type} {S : Submodule K (T → MvPowerSeries ι K)} (h : Below 1 S) {c : S → T → MvPowerSeries ι K}
    (e : ∀ f g : S, c f * g = c g * f) : ∃ u : T → MvPowerSeries ι K, ∀ f : S, c f = u * f.1 := by
  choose g m i using fun a => Below.one_iff.1 h {a}
  choose v k using fun a => (i a a (by simp)).exists_right_inv
  exact ⟨fun a => c ⟨_, m a⟩ a * v a, fun f => funext fun a => by
    have := congrFun (e f ⟨_, m a⟩) a
    simp only [Pi.mul_apply] at this ⊢; linear_combination v a * this - c f a * k a⟩

theorem Germ.pow_injective (q : ℕ) [NeZero q] : Injective (Germ.pow q : Germ ι ι K).pull := fun f g h => by
  ext d; simpa [Germ.pow_pull] using congrArg (coeff (q • d)) h

theorem Law.jacobian_mul_nat [DecidableEq ι] {R : Type} [CommRing R] (G : Law ι R) (k : ℕ) : jacobian (G.mul k) = k := by
  have a (x y : Germ ι ι R) : jacobian (G.sum x y) = jacobian (G.sum x 0) + jacobian (G.sum 0 y) := by
    simp only [Law.sum, Germ.jacobian_comp, ← Matrix.mul_add]; congr 1; ext (_ | _) _ <;> simp [jacobian]
  rw [Law.mul, natCast_zsmul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Law.Pt.germ_add, a, ← Law.Pt.germ_zero (G := G), ← Law.Pt.germ_add, ← Law.Pt.germ_add, add_zero, zero_add, ih]; simp

namespace Scheme
variable {S : Submodule K (tame Λ p → MvPowerSeries ι K)}

theorem exists_ne_of_below (h : A.Ample Λ H) (f : Below 1 S) (b : Below S (X.Θ H)) : ∃ u : tame Λ p → _, (∀ a, u a ≠ 0) ∧ ∀ f ∈ S, u * f ∈ X.Θ H :=
  let ⟨u, i, l⟩ := b {0}; let ⟨f, n, v⟩ := Below.one_iff.1 f {0}
  ⟨u, fun x z => ((i 0 (by simp)).mul (v 0 (by simp))).ne_zero (congrFun (X.eq_zero_of_jet h (l f n) (a := x) (by simp [z])) 0), l⟩

theorem Regular.ne_zero (r : X.Regular S) {f} (m : f ∈ S) (z : f ≠ 0) (a) : f a ≠ 0 := fun e =>
  let ⟨_, h, b⟩ := r.2; let ⟨u, i, l⟩ := exists_ne_of_below h r.1 b
  z (funext fun x => by simpa [i] using congrFun (X.eq_zero_of_jet h (l f m) (a := a) (by simp [e])) x)

theorem Regular.exists_ne (r : X.Regular S) : ∃ f ∈ S, f ≠ 0 :=
  let ⟨f, n, v⟩ := Below.one_iff.1 r.1 {0}; ⟨f, n, fun z => (v 0 (by simp)).ne_zero (congrFun z 0)⟩

theorem below_translate {R : Type} [CommRing R] (X : Scheme A Λ p R) (h : A.Ample Λ H) (c) : Below (pullSys (· + c) .id (X.Θ H)) (X.Θ (2 • H)) := by
  have := (((X.one_below h).one_pull _ _).mul_right _).trans ((X.below_square h id (fun _ => c) ⟨.id⟩ 0).trans (.mul (.refl _) (.pull_zero _ c)))
  rw [add_zero, mul_one] at this
  exact this.trans (.of_le (pullSys_id _).le)

theorem Regular.translate (r : X.Regular S) (c) : X.Regular (pullSys (· + c) .id S) :=
  let ⟨_, h, b⟩ := r.2; ⟨r.1.one_pull _ _, _, h.nsmul two_pos, (b.pull _ _).trans (X.below_translate h c)⟩

namespace Hom

structure Full (φ : X.Hom Y) (r : ℕ) : Prop where
  card : Fintype.card κ = Fintype.card ι
  degree : φ.Degree r
  surjective : Surjective φ.addr
  exists_section : ∃ (q : ℕ) (_ : NeZero q) (s : Germ κ ι K), φ.germ.comp s = .pow q
  exists_class : ∃ H' H, B.Ample Λ' H' ∧ A.Ample Λ H ∧ A.vol Λ H = r * B.vol Λ' H' ∧
    ∀ j : ℕ, 0 < j → ∃ u : tame Λ p → MvPowerSeries ι K, IsUnit u ∧ u • φ.sys (j • H') ≤ X.Θ (j • H)

variable {φ : X.Hom Y} {r : ℕ}

theorem Full.exists_conductor (h : φ.Full r) : ∃ G, A.Ample Λ G ∧ ∃ e : Fin r → X.Θ G, φ.IsBasis (fun i => e i) 0 ∧ ∀ S, X.Regular S → ∃ H', B.Ample Λ' H' ∧
    ∃ v v' : tame Λ p → MvPowerSeries ι K, (∀ a, v a ≠ 0) ∧ (∀ a, v' a ≠ 0) ∧ ∀ f ∈ S, ∃ c : Fin r → Y.Θ H', v * f = v' * ∑ i, e i * φ.pull (c i) := by
  obtain ⟨z, G, g, d⟩ := h.degree
  obtain ⟨e, m, b⟩ := d {0}
  refine ⟨G, g, fun i => ⟨_, m i⟩, b 0 (by simp), fun S s => ?_⟩
  obtain ⟨H', H, a, k, vol, u⟩ := h.exists_class
  obtain ⟨c, x, y, w⟩ := ((s.eventually k).and (((X.regular g).eventually k).and (eventually_gt_atTop 0))).exists
  obtain ⟨v, n, x⟩ := exists_ne_of_below (k.nsmul w) s.1 x
  obtain ⟨v', n', y⟩ := exists_ne_of_below (k.nsmul w) (X.one_below g) y
  have pos : 0 < B.vol Λ' H' := by
    have := Y.finite_Θ a
    obtain ⟨f, m, z⟩ := (Y.regular a).exists_ne
    rw [← Y.finrank_Θ a, Nat.cast_pos]; exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, m⟩, by simpa⟩
  obtain ⟨j, l, o⟩ := ((((((tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).add_const 1).pow (Fintype.card ι)).sub_const 1).const_mul
    (A.vol Λ (c • H) * A.vol Λ H)).eventually_lt_const (u := B.vol Λ' H') (by simpa)).and (eventually_gt_atTop 0) |>.exists
  obtain ⟨u, i, t⟩ := u j o
  have big := (k.nsmul w).add (k.nsmul o)
  have := X.finite_Θ big; have := X.finite_Θ (k.nsmul w); have := Y.finite_Θ (a.nsmul o)
  have mem (f : Y.Θ (j • H')) {g} (m : g ∈ X.Θ (c • H)) : g * (u * φ.pull f) ∈ X.Θ (c • H + j • H) :=
    X.mul_mem (k.nsmul w) (k.nsmul o) m (t (Submodule.smul_mem_pointwise_smul _ _ _ ⟨_, f.2, rfl⟩))
  have le : (φ.combine e (v' * u) (j • H')).range ≤ X.Θ (c • H + j • H) := by
    rintro _ ⟨c, rfl⟩
    exact sum_mem (t := .univ) (f := fun i => v' * u * (e i * φ.pull (c i))) fun i _ => mul_mul_mul_comm v' (e i) .. ▸ mem (c i) (y _ (m i))
  let N := (φ.combine e (v' * u) (j • H')).range.comap (X.Θ (c • H + j • H)).subtype
  have dim : finrank K N = r * B.vol Λ' (j • H') := by
    rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq]
    exact (b 0 (by simp)).finrank_combine (a.nsmul o) fun a => mul_ne_zero (n' a) (i.apply a).ne_zero
  let Φ : Y.Θ (j • H') →ₗ[K] X.Θ (c • H) →ₗ[K] X.Θ (c • H + j • H) := .mk₂ K (fun f g => ⟨_, mem f g.2⟩)
    (by simp [mul_add]) (by simp) (by simp [add_mul]) (by simp)
  obtain ⟨f, q, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| LinearMap.ker_ne_bot_of_finrank_lt (f := Φ.compr₂ N.mkQ) <| by
    rw [finrank_linearMap, N.finrank_quotient, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_sub N.finrank_le, dim, X.finrank_Θ big,
      X.finrank_Θ (k.nsmul w), Y.finrank_Θ (a.nsmul o), ← add_nsmul, Torus.vol_nsmul (c + j), Torus.vol_nsmul j, h.card, mul_left_comm (r : ℝ), ← vol]
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left l (by positivity))
    rw [div_add_one (by positivity), div_pow]; push_cast; field_simp
  refine ⟨_, a.nsmul o, v * φ.pull f, v', fun x => mul_ne_zero (n x) fun z => ?_, n', fun g m => ?_⟩
  · obtain ⟨q, _, s, e⟩ := h.exists_section
    refine (Y.regular (a.nsmul o)).ne_zero f.2 (by simpa) (φ.addr x) (Germ.pow_injective q ?_)
    rw [← e, Germ.comp_pull]; simpa using congrArg s.pull z
  · obtain ⟨c, e⟩ := (Submodule.Quotient.mk_eq_zero N).1 (LinearMap.congr_fun (LinearMap.mem_ker.1 q) ⟨_, x g m⟩)
    simp only [combine, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum, Φ, LinearMap.mk₂_apply, Submodule.subtype_apply] at e
    exact ⟨c, i.mul_left_cancel (by linear_combination -e)⟩

theorem Full.injective (h : φ.Full r) : Injective φ.germ.pull := fun f g e => by
  obtain ⟨q, _, s, k⟩ := h.exists_section
  exact Germ.pow_injective q (by rw [← k, Germ.comp_pull, Germ.comp_pull, e])

theorem Full.rational (h : φ.Full r) {S} (o : Below 1 S) (s : X.Regular (pullSys φ.addr φ.germ S)) :
    ∃ H', B.Ample Λ' H' ∧ ∃ (u : tame Λ' p → _) (b : _), IsUnit (u b) ∧ ∀ f ∈ S, u * f ∈ Y.Θ H' := by
  obtain ⟨G, -, e, b, l⟩ := h.exists_conductor
  obtain ⟨H', a, v, v', n, n', l⟩ := l _ s
  choose c l using fun f : S => l (φ.pull f) ⟨_, f.2, rfl⟩
  obtain ⟨_, ⟨g, m, rfl⟩, z⟩ := s.exists_ne
  obtain ⟨i, z⟩ : ∃ i, (c ⟨g, m⟩ i).1 ≠ 0 := by
    contrapose! z; exact funext fun a => by simpa [z, n] using congrFun (l ⟨g, m⟩) a
  obtain ⟨u, k⟩ := o.exists_ratio (c := fun f => c f i) fun f g => by
    have z := congrFun (b.eq_zero (c := fun i => ((c f i).1 * g.1 - (c g i).1 * f.1) 0) fun x t => mul_left_cancel₀ (n' x) <| by
      have y := congrFun (l f) x
      have z := congrFun (l g) x
      simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, pullJets_apply, t, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
        ← Finset.sum_mul] at y z ⊢
      rw [← y, ← z]; ring) i
    have m : φ.pull ((c f i).1 * g - c g i * f) ∈ φ.sys H' * pullSys φ.addr φ.germ S := by
      rw [← pullSys_mul]; exact Submodule.mem_map_of_mem (sub_mem (Submodule.mul_mem_mul (c f i).2 g.2) (Submodule.mul_mem_mul (c g i).2 f.2))
    have := not_imp_not.1 (((φ.regular_sys a).mul s).ne_zero m · 0) (by rw [pullJets_apply, map_zero, z]; simp)
    exact sub_eq_zero.1 (funext (h.surjective.forall.2 fun x => h.injective ((congrFun this x).trans (map_zero _).symm)))
  obtain ⟨x, z⟩ := not_forall.1 (mt (Y.eq_zero_of_values a (Subtype.prop _)) z)
  exact ⟨H', a, u, x, isUnit_iff_constantCoeff.2 (Ne.isUnit fun e => z (by simp [k, e])), fun f m => k ⟨f, m⟩ ▸ Subtype.prop _⟩

variable [Infinite K]

theorem Full.divide (h : φ.Full r) (χ : X.Hom Z) {ψ : Germ κ μ K} (l : φ.addr.ker ≤ χ.addr.ker) (e : ψ.comp φ.germ = χ.germ) :
    ∃ ω : Y.Hom Z, ω.comp φ = χ ∧ ω.germ = ψ := by
  obtain ⟨f, k⟩ : ∃ f : tame Λ' p →+ tame Λ'' p, f.comp φ.addr = χ.addr := ⟨_, φ.addr.liftOfRightInverse_comp _ (rightInverse_surjInv h.surjective) ⟨_, l⟩⟩
  refine ⟨⟨f, ψ, ?_, fun {G} g => ?_⟩, Hom.ext k e, rfl⟩
  · obtain ⟨q, _, s, t⟩ := h.exists_section
    have a (j : κ → κ ⊕ κ) : (Germ.proj j).comp (.pow q) = φ.germ.comp (s.comp (.proj j)) := by rw [← Germ.comp_assoc, t]; ext1; simp
    have : (ψ.comp (Y.law.sum (.proj .inl) (.proj .inr))).comp (.pow q) = (Z.law.sum (ψ.comp (.proj .inl)) (ψ.comp (.proj (σ := κ ⊕ κ) .inr))).comp (.pow q) := by
      simp only [Law.sum_comp, Germ.comp_assoc, a, ← φ.isHom.sum]
      simp only [← Germ.comp_assoc ψ, e, χ.isHom.sum]
    rw [Law.sum, show Germ.pair (.proj .inl) (.proj .inr) = (.id : Germ (κ ⊕ κ) _ K) by ext1 i; cases i <;> rfl, Germ.comp_id] at this
    exact Germ.ext fun i => Germ.pow_injective q congr($this i)
  obtain ⟨H', a, u, b, i, l⟩ := h.rational ((Z.one_below (g.nsmul two_pos)).one_pull f ψ)
    (by rw [pullSys_pullSys, e]; have := χ.regular_sys (g.nsmul two_pos); rwa [sys, ← k] at this)
  refine ⟨_, a.nsmul two_pos, .of_forall fun x => ?_⟩
  obtain ⟨v, j, s⟩ := (Z.below_translate g (-f (b - x))).pull (fun a => f (a + (b - x))) ψ {x}
  obtain ⟨w, o, t⟩ := Y.below_translate a (b - x) {x}
  refine ⟨w * (fun a => u (a + (b - x))) * v, ((o x (by simp)).mul (by simpa)).mul (j x (by simp)), fun y m => ?_⟩
  obtain ⟨z, m, e⟩ := s y (by simpa only [pullSys_pullSys, map_add, add_neg_cancel_right, Germ.id_comp])
  rw [mul_assoc, mul_assoc, ← e]
  exact t _ ⟨_, l _ ⟨z, m, rfl⟩, by ext1; simp⟩

variable [A.HasCM] [Λ.IsLattice ℚ] [hp : Fact p.Prime] [CharP K p] {k : ℕ}

theorem nsmul_germ {R : Type} [CommRing R] {X : Scheme A Λ p R} {Y : Scheme B Λ' p R} (φ : X.Hom Y) (k : ℕ) : (k • φ).germ = (Y.law.mul k).comp φ.germ := by
  rw [← natCast_zsmul, zsmul_germ]

theorem _root_.SteinbergForms.Abelian.Law.isUnit_mul_nat [DecidableEq ι] (G : Law ι K) (c : k.Coprime p) : IsUnit (jacobian (G.mul k)) := by
  simpa [Law.jacobian_mul_nat] using ((CharP.isUnit_natCast_iff (R := K) hp.1).2 (hp.1.coprime_iff_not_dvd.1 c.symm)).map (algebraMap K (Matrix ι ι K))

variable (X) in
theorem full_nsmul (c : k.Coprime p) : (k • Hom.id X).Full (k ^ finrank ℚ V) := by
  classical
  have z := Tame.pos_of_coprime c
  have u : IsUnit (jacobian (k • Hom.id X).germ) := by simpa only [nsmul_germ, id_germ, Germ.comp_id] using X.law.isUnit_mul_nat c
  have e : (k • Hom.id X).addr = nsmulAddMonoidHom k := by ext1; simp
  have n := e ▸ Tame.card_ker (Λ := Λ) c
  have := Nat.finite_of_card_ne_zero (n.trans_ne (by positivity))
  have s : Surjective (k • Hom.id X).addr := e ▸ Tame.divisible z
  obtain ⟨H, h⟩ := A.exists_ample Λ
  refine ⟨rfl, by simpa only [n, Germ.length_of_isUnit u, mul_one] using degree _ rfl ⟨1, (Germ.ideal_of_isUnit u).ge⟩ s, s,
    ⟨1, inferInstance, _, (Germ.comp_inv u).trans (by ext1; simp)⟩, H, _, h, h.nsmul (pow_pos z 2), ?_, fun j w => ?_⟩
  · rw [Torus.vol_nsmul, A.finrank_eq, pow_mul]; simp
  · obtain ⟨u, i, l, -⟩ := X.pulls_nsmul (h.nsmul w) z
    exact ⟨u, i, smul_comm (k ^ 2) j H ▸ l ((h.nsmul w).nsmul (pow_pos z 2))⟩

theorem exists_nsmul_eq [B.HasCM] [Λ'.IsLattice ℚ] (φ : X.Hom Y) (c : k.Coprime p) (h : ∀ a, k • a = 0 → φ.addr a = 0) : ∃ ψ, k • ψ = φ := by
  classical
  obtain ⟨ψ, e, -⟩ := (full_nsmul X c).divide φ (ψ := φ.germ.comp (X.law.mul k).inv) (fun a m => h a (by simpa using m))
    (by simp [nsmul_germ, Germ.comp_assoc, Germ.inv_comp (X.law.isUnit_mul_nat c)])
  exact ⟨ψ, ext_addr (by simp [← e])⟩

instance {R : Type} [CommRing R] {X : Scheme A Λ p R} {Y : Scheme B Λ' p R} [B.HasCM] [Λ'.IsLattice ℚ] : IsAddTorsionFree (X.Hom Y) :=
  ⟨fun k z φ ψ e => ext_addr fun a => by obtain ⟨a, rfl⟩ := Tame.divisible (Nat.pos_of_ne_zero z) a; simpa using congr(($e).addr a)⟩

end Hom
end Scheme
end SteinbergForms.Abelian
