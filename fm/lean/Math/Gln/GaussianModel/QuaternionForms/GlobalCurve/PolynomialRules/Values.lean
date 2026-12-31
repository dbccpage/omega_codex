import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Generators

noncomputable section
namespace QuaternionForms.Global.Polys
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L E : Type} [CField L] [OpField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {j : ℕ → Entire L} {T : Kernels α}
  (R : Rules α κ) {φ ψ : Poly (Const L)} {g : 𝔖} {r ε : ℝ}

theorem takes_copy {a} (h : T.Takes a φ ψ) (e : g • T.frame = T.frame) : T.Takes (g • a) (g • φ) (g • ψ) :=
  (congrArg T.Vanishes (by ext; simp [smul_sub])).mp (Kernels.Vanishes.copy h e)

theorem mem_dom {a} : φ ∈ T.dom a ↔ ∃ ψ, T.Takes a φ ψ := by
  refine ⟨fun m => ?_, (Submodule.subset_span ·)⟩
  induction m using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, (congrArg T.Vanishes (by ext; simp)).mp T.vanishing.zero_mem⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨x, h⟩, y, k⟩ := And.intro h k
    exact ⟨x + y, (congrArg T.Vanishes (by ext; simp [mul_add, add_sub_add_comm])).mp (T.vanishing.add_mem h k)⟩
  | smul q _ _ h =>
    obtain ⟨x, h⟩ := h
    exact ⟨q • x, (congrArg T.Vanishes (by ext; simp [sub_mul, mul_assoc])).mp (T.vanishing.smul_mem (op (q.unop : L)) h)⟩

def jet (j : ℕ → Entire L) : Poly (Const L) →+ Entire L :=
  .mk' (fun φ => pairing (.id L) (.id L) j (toEnt φ)) fun _ _ => by rw [← map_add]; congr 1; ext; simp

theorem jet_mul (q) : jet j (op q • φ) = jet j φ * (entire L).ofConst q :=
  Eq.trans (congrArg (pairing _ _ j) (by ext; simp)) (pairing_mul (v := toEnt φ) (.id L) (.id L) ((entire L).ofConst q))

theorem copy_jet : g • jet j φ = jet (g • j) (g • φ) := (copy_pairing ..).trans (congrArg (pairing _ _ _) (by ext; simp))

theorem exists_dvd_jet (X : Submodule (Const L)ᵐᵒᵖ (Poly (Const L))) (φ ψ : X) : ∃ χ : X, jet j χ ∣ jet j φ ∧ jet j χ ∣ jet j ψ := by
  obtain ⟨p, q, x, y, a, b, -⟩ := Special.Place.exists_row (jet j φ : L) (jet j ψ)
  exact ⟨op p • φ + op q • ψ, ⟨x, by ext; simpa [jet_mul]⟩, y, by ext; simpa [jet_mul]⟩

theorem exists_mem_dom {a : Entire L} (t : (a : L) ∈ R.tame) (p : a ⫫ (R.frame, j)) (z : Entire L →ᵣ E) (l : r < ‖z (jet j φ)‖) :
    ∃ ψ : R.T.dom a, r < ‖z (jet j ψ)‖ := by
  by_contra! h
  let U (X : Submodule (Const L)ᵐᵒᵖ (Poly (Const L))) := ⨆ φ : X, img (z (jet j φ))
  have mem {X φ} (m : φ ∈ X) : z (jet j φ) ∈ U X := Submodule.mem_iSup_of_mem ⟨φ, m⟩ (self_mem_img _)
  have add {X Y} (h : Rk ⊤ (X ⊔ Y) = 0) : Rk (U (X ⊓ Y)) ⊥ + Rk (U ⊤) ⊥ ≤ Rk (U X) ⊥ + Rk (U Y) ⊥ := by
    rw [← Rk.sup_add_inf (X := U X) bot_le, add_comm]
    refine add_le_add ((Rk.triangle _ (U X ⊔ U Y) _).trans_eq ?_) (Rk.mono_left (iSup_le fun φ => img_le.2 ⟨mem φ.2.1, mem φ.2.2⟩))
    rw [Rk.iSup_eq_zero.2 fun φ => nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε o _ => ?_), zero_add]
    obtain ⟨q, m, l⟩ := exists_of_rk (x := φ.1) (ε := ε) ((Rk.mono_left le_top).trans_lt (h.trans_lt (by simpa)))
    obtain ⟨x, m, y, n, e⟩ := Submodule.mem_sup.1 m
    rw [img, Rk_span]
    refine iInf₂_le_of_le (z.comp (entire L).ofConst q) ?_ (by rw [rkOf_field, NHom.rank_map]; simpa using ENNReal.ofReal_le_ofReal l.le)
    simpa [← map_add, e, jet_mul] using Submodule.add_mem_sup (mem m) (mem n)
  have all (n : ℕ) : ∃ b : Fin n → L, (∀ i, b i ∈ R.tame ∧ b i ⫫ R.frame) ∧ Rk (U (⨅ i, R.T.dom (b i))) ⊥ + n * Rk (U ⊤) ⊥ ≤ 1 + n * .ofReal r := by
    induction n with
    | zero => exact ⟨0, by simp, by simpa using Rk.mono_left (Y := ⊥) (le_top (a := U _))⟩
    | succ n i =>
      obtain ⟨b, k, l⟩ := i
      obtain ⟨g, e, d⟩ := p.exists_away b
      have f : g • a ⫫ R.frame := (apart_prod.1 (e ▸ p.smul g)).1
      rw [Prod.smul_mk, Prod.mk.injEq, ← eq_inv_smul_iff, ← eq_inv_smul_iff] at e
      have small : Rk (U (R.T.dom (g • a : Entire L))) ⊥ ≤ .ofReal r := by
        rw [Rk.iSup_left fun φ ψ => (exists_dvd_jet _ φ ψ).imp fun _ h => ⟨img_le_img.2 (map_dvd z h.1), img_le_img.2 (map_dvd z h.2)⟩]
        refine iSup_le fun φ => (Rk_img _).trans_le (ENNReal.ofReal_le_ofReal ?_)
        obtain ⟨ψ, k⟩ := mem_dom.1 φ.2
        have : ‖z (jet j (g⁻¹ • φ.1))‖ ≤ r := h ⟨g⁻¹ • φ.1, mem_dom.2 ⟨_, by simpa using takes_copy k e.1.symm⟩⟩
        rw [e.2, ← copy_jet] at this; simpa using this
      have := add (R.hidden (a := fun _ : Fin 1 => g • a) (by simpa) (k · |>.1) (pi_apart_frame.2 fun _ => f) (pi_apart_frame.2 (k · |>.2))
        (d.of fun _ e => funext fun _ => e))
      refine ⟨Fin.cons (g • a : Entire L) b, Fin.cases ⟨by simpa, CSubring.Ty.coe_apart f⟩ k, ?_⟩
      rw [iInf_const] at this
      rw [show ⨅ i, R.T.dom (Fin.cons (α := fun _ => L) _ b i) = R.T.dom (g • a : Entire L) ⊓ ⨅ i, R.T.dom (b i) by ext; simp [Fin.forall_fin_succ]]
      grw [Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, add_right_comm, this, add_assoc, l, small, add_comm, add_assoc]
  have o := (norm_nonneg _).trans (h 0)
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) 1
  obtain ⟨b, -, h⟩ := all n
  have := (mul_le_mul_right (Rk.mono_left (img_le.2 (mem (X := ⊤) (φ := φ) trivial))) _).trans (le_add_self.trans h)
  have := ENNReal.toReal_mono (by finiteness) this
  simp [ENNReal.toReal_add, ENNReal.mul_eq_top, o] at this k; linarith

theorem rank_const (τ : RankType (Entire L)) (q) : τ.rank ((entire L).ofConst q) = ‖q‖ := by
  obtain ⟨E, _, x, rfl⟩ := τ.exists_eq_type; exact (x.comp (entire L).ofConst).rank_map q

theorem exists_generates {a : Entire L} {e : Const L} (t : (a : L) ∈ R.tame) (p : a ⫫ (R.frame, j)) (i : e * e = e) (h : ∀ n, (e * j n : L) = j n)
    (near : ‖(e - jet j φ : L)‖ < ε) (one : ε ≤ 1) : ∃ φ ∈ R.T.dom a, ∃ b, Small (entire L).ofConst ε ((entire L).ofConst e - jet j φ * b) := by
  obtain ⟨ψ, l⟩ := isCompact_univ.elim_directed_cover (fun ψ : R.T.dom a => {τ : RankType (Entire L) | ‖e‖ - ε < τ.rank (jet j ψ)})
    (fun _ => isOpen_lt continuous_const (by fun_prop)) (fun τ _ => mem_iUnion.2 <| by
      have := lt_of_abs_lt ((τ.abs_rank_sub_le ((entire L).ofConst e) (jet j φ)).trans_lt near)
      rw [rank_const, sub_lt_comm] at this
      obtain ⟨E, _, z, rfl⟩ := τ.exists_eq_type
      exact exists_mem_dom R t p z this)
    fun φ ψ => (exists_dvd_jet (j := j) _ φ ψ).imp fun _ ⟨⟨x, h⟩, y, k⟩ => by
      constructor <;> intro τ l <;> obtain ⟨E, _, z, rfl⟩ := τ.exists_eq_type <;> refine lt_of_lt_of_le (α := ℝ) l.out ?_ <;> simp [h, k, rank_mul_le_left]
  obtain ⟨s, s', x, y, hx, hy, -⟩ := Special.Place.exists_row (jet j ψ : L) (1 - e)
  obtain ⟨q, -, r⟩ := exists_idempotent (Const L) ((norm_nonneg _).trans near.le) one
  set c := (entire L).ofConst
  set d := jet j ψ * c s + c ((1 - e) * s')
  have em : c e * jet j ψ = jet j ψ := by
    have this n : c e * j n = j n := CSubring.Ty.ext (h n)
    simp [jet, pairing, Finsupp.mul_sum, ← mul_assoc, this]
  obtain ⟨u, w, k⟩ := exists_rank_add (entire L).serves d (c q)
  obtain ⟨b, inv⟩ := IsUnit.exists_right_inv <| Entire.isUnit_iff.2 fun τ => (τ.rank_le_one _).antisymm <| le_trans (by
    replace l := l (mem_univ τ)
    rw [rank_const]
    obtain ⟨E, _, z, rfl⟩ := τ.exists_eq_type
    have := rank_one_sub_mul (y := z y) (x := z d) ((IsIdempotentElem.one_sub i).map (z.comp c)).eq
      (by rw [← map_mul]; exact congrArg z (CSubring.Ty.ext hy.symm))
    rw [NHom.rank_map, rank_one_sub i] at this
    have m : z (jet j ψ) = (1 - z.comp c (1 - e)) * z d * z x := by rw [← em, show jet j ψ = d * x from CSubring.Ty.ext hx]; simp [mul_assoc]
    exact le_min le_rfl (by linarith! [l.out.trans_le (m ▸ rank_mul_le_left .. : ‖z (jet j ψ)‖ ≤ ‖(1 - z.comp c (1 - e)) * z d‖)])) (k τ)
  refine ⟨ψ, ψ.2, c s * b, q, c e * u, w * b, r.le, ?_⟩
  have ed : c e * d = jet j ψ * c s := by rw [mul_add, ← map_mul, ← mul_assoc, ← mul_assoc, em]; simp [mul_sub, i]
  nth_rw 1 [← mul_one (c e), ← inv, ← mul_assoc, mul_add, ed]; noncomm_ring

theorem exists_sum_eq (e : E) (n : ℕ) : ∀ f : E, f * f = f → ‖f‖ ≤ n * ‖e‖ → ∃ l r : Fin n → E, ∑ i, l i * e * r i = f := by
  induction n with
  | zero => simp +contextual
  | succ n h =>
    intro f i l
    obtain ⟨p, j, a, b, r⟩ := exists_part i (le_min (norm_nonneg f) (norm_nonneg e)) (min_le_left ..)
    obtain ⟨x, y, k⟩ := exists_factor (r.trans_le (min_le_right ..))
    have := rank_one_sub_mul j a
    rw [one_sub_mul, b] at this
    obtain ⟨u, w, s⟩ := h (f - p) (by simp [mul_sub, sub_mul, i, j, a, b]) (by
      have : 0 ≤ n * ‖e‖ := by positivity
      push_cast at l; grind)
    exact ⟨Fin.cons x u, Fin.cons y w, by simp [Fin.sum_univ_succ, k, s]⟩

theorem values_tame {a : Entire L} (t : (a : L) ∈ R.tame) (p : a ⫫ R.frame) (o : 0 < ε) (one : ε ≤ 1) :
    ∃ P, 0 < P 1 ∧ ∃ f ∈ R.T.ideal P, Small (Two.base L) (6 * ε) (Two.x L a - Two.y L a - f) := by
  obtain ⟨γ, thin, pos, le⟩ := ((R.thin t (CSubring.Ty.coe_apart p) (half_pos o)).and ((Profile.tendsto_mass_thin 1).eventually (Ioo_mem_nhdsGT one_pos))).exists
  obtain ⟨β, inside, half⟩ := γ.exists_mass_inside (half_lt_self pos)
  obtain ⟨P, centre, fits⟩ := ((Profile.frequently_thin_pos 1).and_eventually inside.thin_right).exists
  replace pos := (half_pos pos).trans half
  replace le := (Profile.mass_mono inside.le).trans le.le
  obtain ⟨e, i, r⟩ := exists_idempotent (Const L) pos.le le
  obtain ⟨j, w, φ, ex, ej, near⟩ := exists_exact R i r.le le (half_pos (mul_pos o pos))
  obtain ⟨l, l', sum⟩ := exists_sum_eq e ⌈1 / β.mass⌉₊ 1 (by simp) (by simpa [r] using (div_le_iff₀ pos).1 (Nat.le_ceil (1 / β.mass)))
  obtain ⟨g, fix, d⟩ := p.exists_away ((R.frame, j), l)
  rw [apart_prod] at d
  obtain ⟨φ, m, b, s⟩ := exists_generates R (a := g • a) (ε := ε * β.mass) (φ := ∑ n ∈ .range w, .single n (φ n)) (by simpa) d.1 i ej (by
    refine lt_of_eq_of_lt ?_ (near.trans_lt (half_lt_self (mul_pos o pos)))
    rw [← (entire L).incl_apply, map_sum, map_sum]; simp [jet, toEnt, pairing]) (by nlinarith)
  obtain ⟨ψ, k⟩ := mem_dom.1 m
  replace k := takes_copy k (inv_smul_eq_iff.2 fix.symm)
  rw [CSubring.Ty.coe_smul, inv_smul_smul] at k
  obtain ⟨x, m, n⟩ := exists_of_rk (ε := ε * β.mass) (((Rk.mono_left (Submodule.span_mono (singleton_subset_iff.2 (by exact ⟨_, _, k, rfl⟩)))).trans thin).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos o pos)).2 (by nlinarith)))
  obtain ⟨q, -, qx, ⟨y, xy⟩, -⟩ := exists_projection (g • x)
  have sq : Small (entire L).ofConst (ε * β.mass) (1 - q) := small_iff.2 <| by
    rw [xy] at qx; simpa [xy, rank_one_sub (show g • x * y * (g • x * y) = g • x * y by rw [← mul_assoc, qx]), rank_mul_quasi qx] using n.le
  set v := toEnt ψ - (g • a) • toEnt φ with hv
  replace m : op q • v ∈ entPart (R.K γ) :=
    (congrArg (· ∈ R.K γ) (by ext; simp [v, xy, mul_assoc, smul_sub])).mp (Submodule.smul_mem _ (op y) (R.smul_mem fix m))
  set Δ := Two.x L (g • a) - Two.y L (g • a) with hΔ
  have eq : Δ * Two.x L (jet j φ) = entry j v - pairing (Two.x L) (Two.x L) j v := by
    obtain ⟨w, m, n⟩ := ((eventually_width v).and (eventually_width (toEnt φ))).exists
    have comm n : Δ ⫫ Two.x L (j n) := by have := NHom.apart (Two.x L).hom ((apart_prod.1 d.1).2.symm.apply n); rw [hΔ]; apart
    simp only [jet, AddMonoidHom.mk'_apply, pairing_eq _ _ m, pairing_eq _ _ n, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [(comm n).comm.left_comm]; simp [Δ, v, mul_sub, sub_mul]
  have main : Small (Two.base L) (3 * (ε * β.mass)) (Δ * Two.base L e - entry j (op q • v) * Two.x L b) := by
    have z := ex.pairing_self (Two.x L) (R.T.anti inside.le m)
    convert ((s.map _ (Two.x L).const).mul_left Δ).add ((((sq.map _ (Two.y L).const).mul_left (entry j v)).sub
      ((sq.map _ (Two.x L).const).mul_left (pairing (Two.x L) (Two.x L) j v))).mul_right (Two.x L b)) using 1
    · ring
    rw [pairing_mul] at z ⊢
    simp only [map_sub, map_mul, map_one, Var.const, mul_sub, ← mul_assoc, eq, z]; noncomm_ring
  refine ⟨P, centre, g⁻¹ • ∑ i, Two.base L (l i) * (entry j (op q • v) * Two.x L b) * Two.base L (l' i),
    copy_mem_ideal _ (sum_mem fun _ _ => RIdeal.mul_mem (mul_mem_ideal _ (RIdeal.mul_mem (mem_ideal fits (ex.entry_mem m)) _)) _), ?_⟩
  have comm i : Two.base L (l i) ⫫ Δ := by have := NHom.apart (Two.base L) (d.2.symm.apply i); refine .symm ?_; rw [hΔ]; apart
  convert ((Small.sum (s := .univ) fun i _ => (main.mul_left (Two.base L (l i))).mul_right (Two.base L (l' i))).smul g⁻¹).mono (δ := 6 * ε) ?_ using 1
  · simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, (comm _).comm.left_comm, mul_assoc Δ, ← map_mul, ← Finset.mul_sum, ← map_sum, sum]
    simp [Δ, smul_sub]
  · have := (Nat.ceil_lt_add_one (one_div_nonneg.2 pos.le)).le
    rw [div_add_one pos.ne', le_div_iff₀ pos] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith

theorem values (a : Entire L) (o : 0 < ε) : ∃ P, 0 < P 1 ∧ ∃ f ∈ R.T.ideal P, Small (Two.base L) ε (Two.x L a - Two.y L a - f) := by
  obtain ⟨g, -, d⟩ := (apart_unit (z := R.frame)).symm.exists_copy a
  have z : 0 < min (ε / 8) 1 := by positivity
  obtain ⟨b, t, l, p⟩ := R.T.exists_tame z d
  obtain ⟨P, c, f, m, s⟩ := values_tame R t p z (min_le_right ..)
  replace l := (small_iff (a := g • a - b)).2 l.le
  refine ⟨P, c, _, copy_mem_ideal g⁻¹ m, ?_⟩
  convert ((s.add ((l.map _ (Two.x L).const).sub (l.map _ (Two.y L).const))).smul g⁻¹).mono (δ := ε) (by linarith [min_le_left (ε / 8) 1]) using 1
  simp [smul_sub]; abel

end QuaternionForms.Global.Polys

namespace QuaternionForms.Global.Rules
open Polys
variable {L : Type} [CField L] {Z : GaussianFoundations.Flow} {α : Translations L Z} {κ : MeasureTheory.Measure Z} (R : Rules α κ)

def ideals : Ideals α where
  I := R.T.ideal
  mul_mem := mul_mem_ideal
  smul_mem := copy_mem_ideal
  anti _ _ l := hull_mono (Submodule.span_mono fun _ ⟨β, P, r, g, h, k⟩ => ⟨β, P, r, g, h.mono le_rfl l le_rfl, k⟩)
  zero := ideal_zero R
  closed _ := hull_ideal.le
  countable P := by
    obtain ⟨ι, _, s, h, l⟩ := exists_gens R (P := P) (p := fun _ _ => True) (by simp)
    obtain ⟨t, e⟩ := ((Set.countable_range s).insert 0).exists_eq_range (by simp)
    refine ⟨t, Set.forall_mem_range.1 (e ▸ Set.forall_mem_insert.2 ⟨zero_mem _, Set.forall_mem_range.2 fun i => ?_⟩), l.trans (hull_mono (iSup_mono' fun i => ?_))⟩
    · obtain ⟨_, _, _, _, f, -, x, m, e⟩ := h i
      exact e ▸ mem_ideal f (x.entry_mem m)
    · exact (e.le (.inr ⟨i, rfl⟩)).imp fun _ e => by rw [e]
  shift_mem := Polys.shift_mem
  adj_mem := adj_mem R
  binomial h m n _ _ _ _ x₁ x₂ y := Polys.binomial x₁ y R h m n x₂
  diagonal := diagonal
  values a _ := values R a

@[simp] theorem ideals_I : R.ideals.I = R.T.ideal := rfl

end QuaternionForms.Global.Rules
