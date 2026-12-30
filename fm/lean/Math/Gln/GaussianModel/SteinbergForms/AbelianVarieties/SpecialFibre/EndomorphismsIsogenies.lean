import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.FrobeniusIsogeny

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module Function Filter
open scoped ComplexOrder
set_option linter.unusedSectionVars false

variable {V W U ι κ μ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ] [Fintype μ]
  {K : Type} [Field K] {p : ℕ} {A : Torus V ι} {B : Torus W κ} {C : Torus U μ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {Λ'' : Submodule ℤ U}
  {X : Scheme A Λ p K} {Y : Scheme B Λ' p K} {Z : Scheme C Λ'' p K} {H G : Matrix ι ι ℂ} {H' : Matrix κ κ ℂ} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ]
  [Λ''.IsLattice ℚ]

namespace Torus

@[simps] def Hom.clsMap (φ : A.Hom B) : Matrix κ κ ℂ →ₗ[ℚ] Matrix ι ι ℂ :=
  ⟨⟨φ.cls, by simp [cls, Matrix.mul_add, Matrix.add_mul]⟩, by simp [cls]⟩

variable (Λ) in
theorem Rational.eq_of_ample [A.HasCM] (r : A.Rational H) {f g : Matrix ι ι ℂ →ₗ[ℚ] ℝ} (h : ∀ H, A.Ample Λ H → f H = g H) : f H = g H := by
  obtain ⟨k, z, d⟩ := r.exists_divisible Λ 24 (by simp)
  obtain ⟨G, a⟩ := A.exists_ample Λ
  obtain ⟨j, b⟩ := (a.eventually_sub (nsmul_mem (S := selfAdjoint _) r.1 k) d).exists
  have := h _ b
  simp only [map_sub, map_nsmul, h G a, sub_right_inj] at this
  exact nsmul_right_injective z.ne' this

theorem ext_form (A : Torus V ι) (h : ∀ a b, A.form H a b = A.form G a b) : H = G :=
  herm_ext (A.denseRange_emb.induction_on₂ (isClosed_eq (by unfold herm; fun_prop) (by unfold herm; fun_prop)) h)

theorem nontrivial_of (A : Torus V ι) [Nonempty ι] : Nontrivial V := nontrivial_of_finrank_pos (R := ℚ) (by simp [A.finrank_eq, Fintype.card_pos])

open Classical in
@[simps] def Action.toHom {M : Type} [Field M] (α : A.Action M) (x : M) : A.Hom A :=
  ⟨α.act x, .diagonal fun i => α.type i x, fun a => by ext; simp [α.emb_act, Matrix.mulVec_diagonal]⟩

end Torus

namespace Scheme
variable [A.HasCM] [B.HasCM] [C.HasCM] [Fact p.Prime]

namespace Hom
variable {φ φ' : X.Hom Y} {ψ : Y.Hom Z}

theorem ext_germ (h : φ.germ = φ'.germ) : φ = φ' := by
  have z : (φ - φ').germ = 0 := congr($((map_sub pt φ φ').trans (sub_eq_zero.2 (Law.Pt.ext h))).germ)
  rw [← sub_eq_zero]; generalize φ - φ' = ψ at z
  obtain ⟨H, a⟩ := B.exists_ample Λ'
  refine ext_addr fun x => by_contra fun n => ?_
  obtain ⟨f, m, e, i⟩ := Y.separates a 0 (ψ.addr x) (.symm n)
  exact (ψ.regular_sys a).ne_zero (Submodule.mem_map_of_mem m) (fun k => (i.map ψ.germ.pull).ne_zero (congrFun k x)) 0 (by simp [z, e])

def Is (φ : X.Hom Y) (u : V → W) : Prop := ∀ a, φ.addr (toTame Λ p a) = toTame Λ' p (u a)

theorem Is.eq {u} (h : φ.Is u) (a) : φ.addr (toTame Λ p a) = toTame Λ' p (u a) := h a
theorem ext_tame (h : ∀ a, φ.addr (toTame Λ p a) = φ'.addr (toTame Λ p a)) : φ = φ' := ext_addr (toTame_surjective.forall.2 h)
theorem Is.unique {u} (a : φ.Is u) (b : φ'.Is u) : φ = φ' := ext_tame fun x => (a x).trans (b x).symm
theorem Is.comp {u w} (b : ψ.Is w) (a : φ.Is u) : (ψ.comp φ).Is fun x => w (u x) := by simp [Is, a.eq, b.eq]

instance instRing : Ring (X.Hom X) where
  mul := comp
  one := .id X
  mul_assoc _ _ _ := ext_addr fun _ => rfl
  one_mul _ := ext_addr fun _ => rfl
  mul_one _ := ext_addr fun _ => rfl
  zero_mul _ := ext_addr fun _ => rfl
  mul_zero φ := ext_addr fun _ => map_zero φ.addr
  left_distrib φ _ _ := ext_addr fun _ => map_add φ.addr ..
  right_distrib _ _ _ := ext_addr fun _ => rfl

@[simp] theorem mul_def (φ ψ : X.Hom X) : φ * ψ = φ.comp ψ := rfl
@[simp] theorem one_def : (1 : X.Hom X) = .id X := rfl

@[simp] theorem natCast_addr (k : ℕ) (a) : (k : X.Hom X).addr a = k • a := by rw [← nsmul_one, nsmul_addr]; rfl
@[simp] theorem intCast_addr (k : ℤ) (a) : (k : X.Hom X).addr a = k • a := by rw [← zsmul_one, zsmul_addr]; rfl

theorem Is.pow {φ : X.Hom X} {u : End ℚ V} (h : φ.Is u) (k : ℕ) : (φ ^ k).Is ⇑(u ^ k) := by
  induction k with
  | zero => simp [Is]
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.comp h

theorem pow_germ {φ : X.Hom X} {s : ℕ} (h : φ.germ = .pow (p ^ s)) (k : ℕ) : (φ ^ k).germ = .pow (p ^ (s * k)) := by
  induction k with
  | zero => ext1; simp
  | succ k ih => ext1; simp [pow_succ, ih, h, ← pow_mul, ← pow_add, Nat.mul_succ, add_comm]

def deg (φ : X.Hom Y) : ℕ := Nat.card φ.addr.ker * φ.germ.length

structure Isogeny (φ : X.Hom Y) : Prop where
  germ : φ.germ.IsFinite
  surjective : Surjective φ.addr
  finite : Finite φ.addr.ker

variable (X) in
theorem isogeny_nsmul {k : ℕ} (z : 0 < k) : (k • Hom.id X).Isogeny := by
  obtain ⟨H, h⟩ := A.exists_ample Λ
  refine ⟨(X.pulls_nsmul h z).isFinite (h.nsmul (pow_pos z 2)), fun a => by simpa using Tame.divisible z a, ?_⟩
  obtain ⟨j, l, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' p (Fact.out : p.Prime).ne_one
  have c := ((Fact.out : p.Prime).coprime_iff_not_dvd.2 d).symm
  rw [show ((p ^ j * l) • Hom.id X).addr.ker = (nsmulAddMonoidHom l).ker from AddSubgroup.ext fun a => by
    rw [nsmul_addr]; simpa [mul_nsmul'] using (Tame.pow_injective j).eq_iff (a := l • a) (b := 0)]
  exact Nat.finite_of_card_ne_zero (Tame.card_ker (Λ := Λ) c ▸ pow_ne_zero _ (Tame.pos_of_coprime c).ne')

theorem Isogeny.of_comp {ψ : Y.Hom X} (a : (ψ.comp φ).Isogeny) (b : (φ.comp ψ).Isogeny) : φ.Isogeny :=
  have := a.finite
  ⟨a.germ.of_comp, b.surjective.of_comp (g := ψ.addr), .of_injective _ (AddSubgroup.inclusion_injective (K := (ψ.comp φ).addr.ker) fun _ h => by simp_all)⟩

theorem Isogeny.deg_comp (h : φ.Isogeny) (c : Fintype.card κ = Fintype.card ι) (ψ : Y.Hom Z) : (ψ.comp φ).deg = ψ.deg * φ.deg := by
  have : Nat.card (ψ.comp φ).addr.ker = Nat.card φ.addr.ker * Nat.card ψ.addr.ker := by
    simp only [← AddSubgroup.relIndex_bot_left]
    rw [← AddSubgroup.relIndex_mul_relIndex ⊥ φ.addr.ker (ψ.comp φ).addr.ker bot_le fun _ h => by simp_all, AddSubgroup.relIndex_ker, comp_addr,
      ← AddMonoidHom.comap_ker, AddSubgroup.map_comap_eq_self_of_surjective h.surjective, AddSubgroup.relIndex_bot_left ψ.addr.ker]
  rw [deg, this, comp_germ, h.germ.length_comp c, deg, deg]; ring

theorem Isogeny.degree [Infinite K] (h : φ.Isogeny) (c : Fintype.card κ = Fintype.card ι) : φ.Degree φ.deg :=
  have := h.finite; φ.degree c h.germ h.surjective

end Hom

theorem State.push_comp (d : X.State) (ψ : Y.Hom Z) (φ : X.Hom Y) : d.push (ψ.comp φ) = (d.push φ).push ψ := by
  simp only [State.push, pullSys_pullSys]; rfl

theorem State.push_nsmul (d : X.State) (φ : X.Hom Y) (k : ℕ) (r : B.Rational H') : (d.push (k • φ)).cls H' = k ^ 2 * (d.push φ).cls H' :=
  r.eq_of_ample Λ' (g := (k ^ 2 : ℝ) • (d.push φ).cls) fun H a => by
    rw [LinearMap.smul_apply, ← d.sys_eq _ a, ← d.sys_eq _ a, ← d.pair_self a, ← d.pair_self a]; simp [sq, mul_assoc]

variable (X) in
theorem exists_state_pos [Nonempty ι] (r : A.Rational H) (h : H.PosDef) : ∃ d : X.State, 0 < d.cls H := by
  obtain ⟨k, z, v⟩ := r.exists_divisible Λ 24 (by simp)
  have a : A.Ample Λ (k • H) := ⟨Nat.cast_smul_eq_nsmul ℝ k H ▸ h.smul (Nat.cast_pos.2 z), v⟩
  obtain ⟨c, w, e⟩ := exists_discrete X X a a
  by_contra! l
  have := A.nontrivial_of
  have e := e (.id X) fun d => le_trans (by rw [Hom.id_sys, d.Θ_eq a, map_nsmul]; exact nsmul_nonpos (l d) k) (mul_nonneg w.le (d.nonneg (X.regular a)))
  exact one_ne_zero (α := End ℚ V) (Tame.map_ext p Λ fun a => by simpa using congr(($e).addr (toTame Λ p a)))

end Scheme

namespace Model
open Scheme Scheme.Hom
variable [A.Algebraic] [B.Algebraic] {P : QPlace} {X : Model A Λ P} {Y : Model B Λ' P} {u : A.Hom B} {φ : X.fibre.Hom Y.fibre}

theorem Extends.is {ψ} (h : X.Extends Y u ψ) : (ψ.map P.res).Is u.map := DFunLike.congr_fun <|
  Tame.hom_ext (Λ := Λ) (f := ψ.addr.comp (toTame Λ P.p)) (g := (toTame Λ' P.p).comp u.map.toAddMonoidHom) fun a m => by
    have e := h.addr a m
    show ψ.addr _ = toTame _ _ (u.map a)
    rw [toTame_eq m, toTame_eq (e ▸ Subtype.prop _)]; exact Subtype.ext e

variable (X Y) in
theorem exists_is (u : A.Hom B) (h : ∀ a ∈ Λ, u.map a ∈ Λ') : ∃ φ : X.fibre.Hom Y.fibre, φ.Is u.map := let ⟨_, e⟩ := X.exists_extends Y u h; ⟨_, e.is⟩

variable (X Y) in
theorem exists_nsmul_is (u : A.Hom B) : ∃ (k : ℕ) (φ : X.fibre.Hom Y.fibre), 0 < k ∧ φ.Is fun a => k • u.map a := by
  obtain ⟨k, z, h⟩ := Tame.exists_nsmul_map Λ Λ' u.map
  obtain ⟨φ, e⟩ := X.exists_is Y ((Torus.Hom.scalar B k).comp u) (by simpa [Nat.cast_smul_eq_nsmul])
  exact ⟨k, φ, z, by simpa [Is, Nat.cast_smul_eq_nsmul] using e⟩

theorem _root_.SteinbergForms.Abelian.Scheme.Hom.Is.state (h : φ.Is u.map) (a : B.Ample Λ' H') (d : X.fibre.State) : d (φ.sys H') = d.cls (u.cls H') := by
  obtain ⟨k, z, l⟩ := Tame.exists_nsmul_map Λ Λ' u.map
  obtain ⟨ψ, e⟩ := X.exists_extends Y ((Torus.Hom.scalar B k).comp u) (by simpa [Nat.cast_smul_eq_nsmul])
  have := d.pulls ((e.pulls a).map P.res) a
  rw [e.is.unique (φ' := k • φ) (by simp [Is, h.eq, Nat.cast_smul_eq_nsmul]), ← d.pair_self a,
    show ((Torus.Hom.scalar B k).comp u).cls H' = k • k • u.cls H' by
      have m : (((Torus.Hom.scalar B k).comp u).mat).map toC = (k : ℂ) • u.mat.map toC := by ext; simp
      simp only [Torus.Hom.cls, m]; simp [← Nat.cast_smul_eq_nsmul ℂ]] at this
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, d.pair_self] at this
  exact nsmul_right_injective z.ne' (nsmul_right_injective z.ne' this)

theorem _root_.SteinbergForms.Abelian.Scheme.Hom.Is.cls (h : φ.Is u.map) (r : B.Rational H') (d : X.fibre.State) : (d.push φ).cls H' = d.cls (u.cls H') :=
  r.eq_of_ample Λ' (g := d.cls ∘ₗ u.clsMap) fun _ a => (d.sys_eq φ a).symm.trans (h.state a d)

theorem _root_.SteinbergForms.Abelian.Scheme.Hom.Is.nsmul_cls {k : ℕ} (h : φ.Is fun a => k • u.map a) (r : B.Rational H') (d : X.fibre.State) :
    (d.push φ).cls H' = k ^ 2 * d.cls (u.cls H') := by
  rw [Is.cls (u := (Torus.Hom.scalar B k).comp u) (by simpa [Is, Nat.cast_smul_eq_nsmul] using h) r, ← Nat.cast_pow, ← nsmul_eq_mul, ← map_nsmul]
  exact congrArg _ (A.ext_form fun a b => by rw [Torus.nsmul_form]; simp [Torus.Hom.form_cls, sq, mul_assoc])

theorem _root_.SteinbergForms.Abelian.Scheme.Hom.Is.isogeny (h : φ.Is u.map) (w : B.Hom A) (a : LeftInverse w.map u.map) (b : LeftInverse u.map w.map) : φ.Isogeny := by
  obtain ⟨k, ψ, z, e⟩ := Y.exists_nsmul_is X w
  refine .of_comp (ψ := ψ) ?_ ?_
  · convert isogeny_nsmul X.fibre z; exact ext_tame (by simp [h.eq, e.eq, a _])
  · convert isogeny_nsmul Y.fibre z; exact ext_tame (by simp [h.eq, e.eq, b _])

theorem _root_.SteinbergForms.Abelian.Scheme.Hom.Is.deg_le {L : Submodule ℤ V} [L.IsLattice ℚ] {Y : Model A L P} {φ : X.fibre.Hom Y.fibre} (h : φ.Is id) (l : Λ ≤ L) :
    φ.Isogeny ∧ φ.deg ≤ Λ.toAddSubgroup.relIndex L.toAddSubgroup := by
  have i := Is.isogeny (u := .id A) h (.id A) (fun _ => rfl) fun _ => rfl
  obtain ⟨H, a⟩ := A.exists_ample L
  refine ⟨i, (Nat.cast_le (α := ℝ)).1 (le_of_mul_le_mul_right (((i.degree rfl).mul_vol_le rfl (a.mono l) a fun d => ?_).trans_eq ?_) (Torus.vol_pos a.1))⟩
  · classical simp [Is.state (u := .id A) h a, d.Θ_eq (a.mono l), Torus.Hom.cls, -map_Θ]
  · rw [Torus.vol, Torus.covol_of_le l, mul_assoc]; rfl

variable {M : Type} [Field M] [NumberField M]

variable (X) in
theorem exists_central [Nonempty ι] (α : A.Action M) (pure : α.Pure) : ∃ (r : ℕ) (e : Fin r → A.Hom A), (∀ i x, Commute (α.act x) (e i).map) ∧
    (∀ i, ∀ a ∈ Λ, (e i).map a ∈ Λ) ∧ ∀ φ : X.fibre.Hom X.fibre, (∀ i ψ, Is ψ (e i).map → Commute φ ψ) → ∃ x, IsIntegral ℤ x ∧ φ.Is (α.act x) := by
  have := A.nontrivial_of
  obtain ⟨r, g, top⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.IsLattice.fg (A := ℚ) (M := Λ))
  obtain ⟨b, mb, l, lb, lin⟩ : ∃ b ∈ Λ, ∃ l : V →+ M, l b = 1 ∧ ∀ x a, l (α.act x a) = x * l a := by
    obtain ⟨b, n⟩ := exists_ne (0 : V)
    obtain ⟨k, z, m⟩ := Tame.exists_nsmul_mem Λ b
    have n : k • b ≠ 0 := by simp [← Nat.cast_smul_eq_nsmul ℚ, z.ne', n]
    let : Module M V := .compHom V α.act
    obtain ⟨l, e⟩ := Projective.exists_dual_eq_one M n
    exact ⟨_, m, l, e, l.map_smul⟩
  let w (i) : End ℚ V := (AddMonoidHom.mk' (fun a => α.act (l a) (g i)) (by simp)).toRatLinearMap
  obtain ⟨N, pos, mem⟩ : ∃ N > 0, ∀ i, ∀ a ∈ Λ, N • w i a ∈ Λ := by
    choose k z h using fun i => Tame.exists_nsmul_map Λ Λ (w i)
    exact ⟨∏ i, k i, Finset.prod_pos fun i _ => z i, fun i a m => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_nsmul]; exact nsmul_mem (h i a m) _⟩
  have comm (i x) : Commute (α.act x) (N • w i) := .smul_right (LinearMap.ext fun a => by simp [w, lin]) N
  choose e he using fun i => α.exists_hom α pure subset_rfl (N • w i) fun x a => congr($((comm i x).eq) a).symm
  have st (i) : ∀ a ∈ Λ, (e i).map a ∈ Λ := he i ▸ mem i
  refine ⟨r, e, by simpa only [he], st, fun φ c => ?_⟩
  let ev (a) : M →ₗ[ℤ] V := (AddMonoidHom.mk' (α.act · a) (by simp)).toIntLinearMap
  let O := ⨅ i, Λ.comap (ev (g i))
  have o {x} (m : x ∈ O) : ∀ a ∈ Λ, α.act x a ∈ Λ :=
    top.ge.trans (c := Λ.comap ((α.act x).restrictScalars ℤ)) (Submodule.span_le.2 (Set.range_subset_iff.2 ((Submodule.mem_iInf _).1 m)))
  have fg : O.FG := Submodule.fg_of_fg_map_injective (ev b) (LeftInverse.injective (g := l) fun x => by simp [ev, lin, lb])
    ((Submodule.IsLattice.fg (A := ℚ) (M := Λ)).of_le (Submodule.map_le_iff_le_comap.2 fun _ m => o m b mb))
  obtain ⟨s, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  choose η hη using fun j => X.exists_is X (α.toHom (y j)) (o (hy.le (Submodule.subset_span ⟨j, rfl⟩)))
  have sum (c : Fin s → ℤ) : (∑ j, c j • η j).Is (α.act (∑ j, c j • y j)) := fun a => by simp [(hη _).eq]
  have loc {k : ℕ} (z : 0 < k) : ∃ c : Fin s → ℤ, ∀ a : tame Λ P.p, k • a = 0 → (N • φ - ∑ j, c j • η j).addr a = 0 := by
    obtain ⟨v, m, t⟩ := Tame.exists_div z (t := φ.addr (toTame Λ P.p ((k : ℚ)⁻¹ • b))) (by rw [← map_nsmul, ← map_nsmul, Tame.nsmul_div z, toTame_of_mem mb, map_zero])
    obtain ⟨q, f⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hy.ge (x := N • l v) ((Submodule.mem_iInf _).2 fun i => by simpa [ev, w] using mem i v m))
    refine ⟨q, fun a h => ?_⟩
    obtain ⟨a, m, rfl⟩ := Tame.exists_div z h
    have gen (i) : (N • φ - ∑ j, q j • η j).addr (toTame Λ P.p ((k : ℚ)⁻¹ • g i)) = 0 := by
      obtain ⟨ψ, h⟩ := X.exists_is X (e i) (st i)
      have := congr(($((c i ψ h).eq)).addr (toTame Λ P.p ((k : ℚ)⁻¹ • b)))
      simp only [mul_def, comp_addr, AddMonoidHom.comp_apply, ← t, h.eq, he, map_smul] at this
      rw [sub_addr, AddMonoidHom.sub_apply, sum, f, sub_eq_zero]
      simpa [w, lb, smul_comm _ N] using this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (top.ge m)
    simp only [Finset.smul_sum, smul_comm _ (c _), map_sum, map_zsmul, gen, smul_zero, Finset.sum_const_zero]
  obtain ⟨j, z, c, eq⟩ : ∃ j : ℤ, j ≠ 0 ∧ ∃ c : Fin s → ℤ, j • φ = ∑ j, c j • η j := by
    obtain ⟨L, z, sat⟩ := X.fibre.exists_saturation X.fibre (Option.elim' (N • φ) η)
    have co : (L * P.p + 1).Coprime P.p := by simp
    obtain ⟨c, h⟩ := loc (L * P.p).succ_pos
    obtain ⟨ψ, e⟩ := exists_nsmul_eq _ co h
    obtain ⟨t, f⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (sat ψ _ (L * P.p).succ_pos
      ((Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨Option.elim' 1 (-c), .trans (by simp only [Fintype.sum_option, Option.elim', one_smul, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]) e.symm⟩))
    refine ⟨(L - (L * P.p + 1 : ℕ) * t none) * N, mul_ne_zero (sub_ne_zero.2 fun h => ?_) (by positivity), fun j => L * c j + (L * P.p + 1 : ℕ) * t j, ?_⟩
    · exact (Nat.le_of_dvd z (Int.natCast_dvd_natCast.1 ⟨_, h⟩)).not_gt (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ P.prime.pos))
    simp only [Fintype.sum_option, Option.elim'] at f
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    linear_combination (norm := module) -(L • e) - (L * P.p + 1) • f
  obtain ⟨x, hx⟩ : ∃ x, φ.Is (α.act x) := ⟨(∑ j, c j • y j) / j, fun a => by
    obtain ⟨a, rfl⟩ : ∃ b, α.act j b = a := ⟨α.act (j : M)⁻¹ a, by rw [← End.mul_apply, ← map_mul]; simp [z]⟩
    rw [← End.mul_apply, ← map_mul, div_mul_cancel₀ _ (by simpa), ← sum, ← eq, zsmul_addr]; simp⟩
  obtain ⟨L, z, sat⟩ := X.fibre.exists_saturation X.fibre η
  refine ⟨x, .of_mem_of_fg (Algebra.adjoin ℤ {x}) ((fg.map (LinearMap.mulLeft ℤ (L : M)⁻¹)).of_le ?_) x (Algebra.self_mem_adjoin_singleton ℤ x), hx⟩
  rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
  rintro _ ⟨j, rfl⟩
  obtain ⟨k, w, m⟩ := Tame.exists_nsmul_map Λ Λ (α.act (x ^ j))
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hy.ge (x := k • x ^ j) ((Submodule.mem_iInf _).2 fun i => by
    simpa [ev] using m _ (top.le (Submodule.subset_span ⟨i, rfl⟩))))
  obtain ⟨t, f⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (sat (φ ^ j) k w ((Submodule.mem_span_range_iff_exists_fun ℤ).2
    ⟨c, (sum c).unique fun a => by rw [nsmul_addr, e]; simp [(hx.pow j).eq]⟩))
  refine ⟨∑ j, t j • y j, hy.le ((Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨t, rfl⟩), ?_⟩
  rw [α.act.injective (a₁ := ∑ j, t j • y j) (a₂ := L * x ^ j) (Tame.map_ext P.p Λ fun a => by rw [← sum, f, nsmul_addr]; simp [(hx.pow j).eq])]
  simp [z.ne']

end Model
end SteinbergForms.Abelian
