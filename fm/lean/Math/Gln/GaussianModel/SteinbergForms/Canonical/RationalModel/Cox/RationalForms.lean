import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.RationalSolutions

namespace SteinbergForms.Canonical.Model.Rationals

open GaussianFoundations Maass RankTwoForms ValuedField Filling Filter Lifting Cox Poles
open SteinbergRankThree (Bop)
open Exp (order term)
open scoped NNReal NNRat

noncomputable section

variable [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S T : Set Site} (R : Rationals Y)

theorem exists_commuting (c : S.Countable) {X : Set (R.forms S)} (x : X.Countable) {J : Type} [Countable J] {D : J → Divisor n} {f : J → Y.Pt → Bop K}
    (h : ∀ j, f j ∈ R.ring ∧ Y.Integral (D j) (f j)) : ∃ (g : Equiv.Perm Site) (a : J → R.forms S), ∀ j, (a j).1.1 = ↑(g • f j) ∧ (a j).1.1 ∈ Y.sec S (D j) ∧ a j ∈ X.centralizer := by
  obtain ⟨T, l, t, comm⟩ := Y.exists_fresh c (x.image Subtype.val)
  obtain ⟨g, o⟩ := Y.exists_off_family t fun j => ⟨_, (h j).2.mem⟩
  have m (j) : _ ∈ Y.sec T _ := ⟨_, (h j).2.perm g, o j, rfl⟩
  exact ⟨g, fun j => ⟨⟨_, Y.mem_germs (Y.sec_anti l (m j))⟩, _, R.smul_mem g (h j).1, rfl⟩, fun j => ⟨rfl, Y.sec_anti l (m j),
    fun z i => Subtype.ext (Subtype.ext (comm _ ⟨z, i, rfl⟩ _ (Y.mem_germs (m j))))⟩⟩

theorem roomy (c : S.Countable) : Roomy fun D => (Y.sec S D).comap ((Y.germs S).subtype.comp (R.forms S).val.toRingHom).toAddMonoidHom where
  one_mem := Y.one_mem_sec
  mul_mem h k := Y.mul_mem_sec h k
  packing k X x := by
    obtain ⟨P, h⟩ := R.packing k
    obtain ⟨g, a, m⟩ := R.exists_commuting c x (D := 0) (f := Sum.elim (fun i _ => P.u i) fun i _ => P.w i)
      (Sum.rec (fun i => ⟨(h i).1, .const (P.norm_u i)⟩) fun i => ⟨(h i).2, .const (P.norm_w i)⟩)
    let f : Bop K →+* Y.Germ := ((Germ.coeRingHom _).comp (Pi.constRingHom _ _)).comp (MulSemiringAction.toRingHom _ _ g)
    have u (i) : (a (.inl i)).1.1 = f (P.u i) := (m _).1
    have w (i) : (a (.inr i)).1.1 = f (P.w i) := (m _).1
    refine ⟨_, _, fun i => (m (.inl i)).2, fun i => (m (.inr i)).2, fun l i j => Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext (by simpa [u, w] using congr(f $P.sum)))⟩
    obtain rfl | e := eq_or_ne i j
    · simp [u, w, ← map_mul, P.w_u, P.u_q]
    · simp [u, w, ← map_mul, P.w_u_ne e, e]

theorem exists_monomials (c : S.Countable) : ∃ u : Y.Monomials, Disjoint S u.sites ∧ ∀ D, u.unit D ∈ R.germs := by
  let f := (Poles.gap (n := n)).toRatLinearMap ∘ₗ (LinearEquiv.curry ℚ ℚ (Fin 2) (Fin n)).toLinearMap
  obtain ⟨φ, m⟩ := (R.roomy c).exists_char (fun i => f fun j => if i = j then 1 else 0) fun i q X x => by
    rw [← map_smul]; generalize q • (fun j => if i = j then (1 : ℚ) else 0) = D
    obtain ⟨E, e⟩ := Poles.exists_div 0 (-Function.curry D)
    replace e : E.div = f D := e.trans (by simp; rfl)
    obtain ⟨a, ra, b, rb, ia, ib, inv⟩ := R.unit (D := E) (funext fun k => Rat.cast_injective (α := ℝ) (by
      rw [← deg_div, e]; exact (congrFun (deg_gap _) k).trans (by simp)))
    rw [map_neg] at ib; rw [e] at ia ib
    obtain ⟨g, u, m⟩ := R.exists_commuting c x (D := (cond · (f D) (-f D))) (f := (cond · a b)) (Bool.rec ⟨rb, ib⟩ ⟨ra, ia⟩)
    have one (p) : u p * u (!p) = 1 := Subtype.ext <| Subtype.ext <| (congrArg₂ (· * ·) (m p).1 (m !p).1).trans <| Germ.coe_eq.2 <| inv.mono fun y e => by
      cases p <;> simp [← smul_mul', e, mul_eq_one_comm.1 e]
    exact ⟨⟨_, _, one true, one false⟩, (m true).2.1, (m false).2.1, (m true).2.2⟩
  have m (D : Poles n) : (φ D.uncurry).1.1 ∈ Y.sec S D.gap := (f.pi_apply_eq_sum_univ D.uncurry ▸ m _ :)
  obtain ⟨T, t, h⟩ := Site.exists_large (eventually_countable_forall.2 fun D => Y.eventually_sec.mono fun _ h => h (m D))
  exact ⟨⟨T \ S, t.mono (by simp), ⟨fun D => (φ (Function.uncurry D)).1.1, congrArg (·.1.1) φ.2, fun D E => congrArg (·.1.1) (φ.3 (Function.uncurry D) (Function.uncurry E))⟩, h⟩,
    Set.disjoint_sdiff_right, fun _ => (φ _).2⟩

namespace Sees

variable {R} (sees : R.Sees Z) (c : S.Countable)

abbrev cox : Cox n where
  R := R.forms S
  sec := R.sec c
  one_mem := (Y.cox c).one_mem
  mul_mem h k := (Y.cox c).mul_mem h k
  generates {D k δ} p d l a m := by
    obtain ⟨x, h, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 ((Y.cox c).generates p d l m)
    rw [Finsupp.sum_fintype _ _ (by simp)] at e
    have pos (i) : 0 ≤ Poles.deg (D - Pi.single k (Pi.single i δ)) := fun j => by
      obtain rfl | e := eq_or_ne j k
      exacts [by simpa using (le_mul_of_one_le_left p.le (Nat.one_le_cast.2 (NeZero.pos n))).trans l, by simpa [e] using d j]
    obtain ⟨x, h, rfl⟩ := sees.exists_closure c .univ _ 0 (fun _ => true) 0 a (low_zero m) pos fun κ =>
      ⟨x, fun j => ⟨by rw [Pi.zero_apply, smul_zero]; exact le_above_zero (pos j) (h j), low_side _ (h j)⟩, e⟩
    exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j (closure_le (R.monotone c) (h j).1)

variable (R S) in
def low (ψ : Y.Pt → ℝ) : Submodule ℚ (R.forms S) where
  carrier := {a | Y.Low ψ a.1.1}
  zero_mem' := Fibre.Low.zero
  add_mem' := Fibre.Low.add
  smul_mem' x _ h := zero_add ψ ▸ Fibre.Low.mul (ψ := 0) ⟨_, rfl, .of_forall fun _ => (HasRationals.out.choose_spec x).trans (by simp)⟩ h

theorem exists_sides [NeZero q] (C : Cutting q Y Z S) : ∃ γ : (sees.cox c).Sides q, γ.ϖ.1.1 = (pw C.δ : Y.Pt → Bop K) ∧
    ∀ p t, γ.low p t = low S R (if Z · = p then t * C.δ else 0) := by
  obtain ⟨N, inc⟩ := C.incidence c
  have := C.pos
  refine ⟨⟨R.monotone c, fun {N _} P Q d w D hP hQ hD a m => ?_, fun p t => low S R (if Z · = p then t * C.δ else 0), fun _ _ _ m => (low_zero m).mono fun _ => by simp,
    fun _ _ _ l _ m => Fibre.Low.mono m fun _ => by dsimp only; split <;> gcongr, fun h k => (Fibre.Low.mul h k).mono fun _ => by dsimp; split <;> simp [add_mul],
    ⟨Free.power Y c C.δ, _, R.scalar_mem C.δ _ rfl, rfl⟩, by simpa using! Y.pw_mem_sections_of_nonneg (S := S) this.le,
    fun a => Subtype.ext (Subtype.ext (a.1.1.inductionOn (p := fun g => _ * g = g * _) fun f => congrArg Germ.ofFun (power_comm₂ C.δ f))), ?_, N,
    fun ε p => (inc ε p).imp fun δ h => ⟨h.1, h.2.1, fun i => ?_⟩⟩, rfl, fun _ _ => rfl⟩
  · refine (sees.exists_closure c .univ (fun j => D - ofExp (P j)) (fun _ => order Q + (N + 1) • order P) (fun _ => true) 0 a (low_zero (closure_le (R.monotone c) m))
      (fun j k => ?_) fun κ => ?_).imp fun _ h => ⟨(h.1 · |>.1), h.2⟩
    · simp [hD, hP]; nlinarith [(w k).coe_nonneg, (d k).coe_nonneg]
    · exact (exists_above (A := Y.cox c) P Q hP hQ hD (map_closure (R.forms S).val.toAddMonoidHom (fun _ _ => id) m) κ).imp fun _ h =>
        ⟨fun j => ⟨h.1 j, low_side _ (above_le (sec_mono c) (h.1 j))⟩, h.2⟩
  · rintro D a ⟨f, i, o, (e : _ = a.1.1)⟩ l
    let u : Y.Pt → Bop K := fun _ => (Bop.power K C.δ)⁻¹.1
    have k : pw C.δ * (u * f) = f := funext fun _ => Units.mul_inv_cancel_left ..
    have deep := (eventually_all.2 fun p => Y.low_coe.1 (e ▸ show Y.Low _ a.1.1 from l p)).mono fun y h => h (Z y)
    have m : ↑(u * f) ∈ Y.sec S D.div := ⟨_, Fibre.integral_iff.1 (Frames.List.Vanishes.vanishes_of_power_mul (s := C.δ) (k.symm ▸ Y.gauss.vanishes_of_ae i.mem
      (by simpa [Limit.height_div] using! deep)) (Y.mul_mem' (Y.const_mem _) i.mem)).integral, .mul (fun _ => on_power_inv _ _) o, rfl⟩
    exact ⟨⟨⟨_, Y.mem_germs m⟩, R.germs.mul_mem (y := (f : Y.Germ)) (R.inv_power_mem C.δ) (e ▸ a.2)⟩, m, Subtype.ext (Subtype.ext ((congrArg Germ.ofFun k).trans e))⟩
  · have pos : 0 ≤ Poles.deg (ofExp (((N + 1) * δ) • term q i)) := fun _ => by rw [deg_ofExp]; exact NNRat.coe_nonneg _
    obtain ⟨x, m, e⟩ := sees.exists_closure c (Finset.disjSum {i}ᶜ .univ) (Sum.elim (fun k => ofExp (((N + 1) * δ) • term q i) - ofExp (δ • term q k)) fun _ : Bool => _)
      (Sum.elim (fun _ => order fun j => (N * δ) • term q j) 0) (Sum.elim (fun _ => true) id) (Sum.elim 0 fun _ => (q * (N + 1) * δ : ℚ≥0) * C.δ) 1 (low_zero (Y.cox c).one_mem)
      (Sum.rec (fun k l => by simp only [Sum.elim_inl, map_sub, Pi.sub_apply, deg_ofExp, deg_term, add_mul, one_mul, add_smul (_ * δ) δ ![(q : ℚ≥0), 1]]
                              rw [Pi.add_apply, NNRat.coe_add, add_sub_cancel_right]; exact NNRat.coe_nonneg _) fun _ => pos) fun κ => by
        obtain ⟨x, σ, m, k, e⟩ := h.2.2 i κ
        exact ⟨Sum.elim x σ, Sum.rec (fun j => ⟨m j, low_side _ (above_le (sec_mono c) (m j))⟩) fun p =>
          ⟨above_anti (smul_zero _).le (le_above_zero pos (k p).1), (k p).2⟩, (Finset.sum_disjSum ..).trans e⟩
    exact ⟨(x <| .inl ·), (x <| .inr ·), fun k => (m (.inl k)).1, fun p => (m (.inr p)).imp_left (closure_le (R.monotone c) ·), (Finset.sum_disjSum ..).symm.trans e⟩

include sees c in
theorem exists_cutting [NeZero q] (has : Y.HasScheme Z q) (le : Y.sites ⊆ S) : ∃ U : Set Site, U.Countable ∧ U.Nonempty ∧ Disjoint S U ∧
    ∃ C : Cutting q Y Z Uᶜ, Countable C.scheme.B ∧ ∀ s, C.φ s ∈ R.germs := by
  suffices ∃ C : Cutting q Y Z S, ∀ s, C.φ s ∈ R.germs by
    obtain ⟨C, h⟩ := this
    obtain ⟨U, u, z, d, C', k, l⟩ := C.exists_countable c
    exact ⟨U, u, z, d, C', k, fun s => (l ⟨s, rfl⟩).elim fun t e => e ▸ h t⟩
  obtain ⟨u, d, rat⟩ := R.exists_monomials c
  have t := c.union u.countable
  obtain ⟨C⟩ := has _ t
  obtain ⟨γ, scalar, low⟩ := sees.exists_sides t C
  let ρ : (sees.cox t).Action Y S := (Y.action u t le le_rfl d).comap ⟨(R.forms _).val.toRingHom, id⟩
  have mem (s) : ρ.eval s ∈ Y.germs S ⊓ R.germs := by
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | single D g => rw [ρ.eval_single]; exact mul_mem ⟨Y.germs_anti Set.subset_union_left g.1.2, g.2⟩ ⟨Y.mem_germs (ρ.unit_mem D), rat D⟩
  refine ⟨⟨γ.scheme, γ.cut, ρ.eval, _, C.pos, (mem · |>.1), (ρ.eval_single ..).trans (by rw [AddChar.map_zero_eq_one, mul_one]; exact scalar),
    fun {p r w s} m => ⟨ρ.eval_mem ((γ.sec_eq w).le ((γ.cut.isIdeal p r).le w m)), ?_⟩, fun e => ⟨ρ.unit.toMonoidHom.toHomUnits (.ofAdd (ofExp e)),
      ((ρ.eval_single ..).trans (by rw [map_one, one_mul]; rfl)).symm, ρ.unit_mem _, by simpa using! ρ.unit_mem (-ofExp e)⟩⟩, (mem · |>.2)⟩
  refine graded_induction m (by rw [map_zero]; exact .zero) (fun _ _ => by rw [map_add]; exact .add) fun D a m => ?_
  rw [ρ.eval_single]
  simpa only [add_zero] using! Fibre.Low.mul ((low p r).le m.2) (Y.low_of_mem (a := 0) (D := -D) (by simpa using ρ.unit_mem D))

end Sees

end

end SteinbergForms.Canonical.Model.Rationals
