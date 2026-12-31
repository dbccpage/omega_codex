import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Action
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.RationalSymbols
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.OperatorColours
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Main

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory Filter TensorProduct Variety Covering GrMod LeafTransversalData

theorem exists_reduced {A : Type} [CommRing A] {G : ℕ → Type} [∀ e, Ring (G e)] [∀ e, Algebra A (G e)] (N : ∀ e, Submodule A (G e))
    (h : ∀ e, ∀ x ∈ N e, ∀ y, x * y ∈ N e ∧ y * x ∈ N e) : ∃ (S : Type) (_ : Ring S) (_ : Algebra A S) (q : (∀ e, G e) →ₐ[A] S),
      (∀ (a : ℕ → A) s, Commute (q fun e => algebraMap A _ (a e)) s) ∧ (∀ (a : ℕ → A) φ, q (fun e => algebraMap A _ (a e)) * q φ = q fun e => a e • φ e) ∧
        ∀ φ ψ, q φ = q ψ ↔ ∀ᶠ e in atTop, φ e - ψ e ∈ N e := by
  let I : TwoSidedIdeal (∀ e, G e) := .mk' {φ | ∀ᶠ e in atTop, φ e ∈ N e} (by simp) (fun a b => (a.and b).mono fun _ h => add_mem h.1 h.2)
    (by simp) (fun a => a.mono fun e z => (h e _ z _).2) fun a => a.mono fun e z => (h e _ z _).1
  refine ⟨I.ringCon.Quotient, _, _, I.ringCon.mkₐ A, fun a s => ?_, fun a φ => ?_,
    fun φ ψ => I.ringCon.eq.trans ((I.rel_iff ..).trans (TwoSidedIdeal.mem_mk' ..))⟩
  · obtain ⟨φ, rfl⟩ := I.ringCon.mkₐ_surjective (α := A) s
    exact Commute.map (funext fun e => Algebra.commutes (a e) (φ e)) _
  · simp only [← map_mul, Algebra.smul_def]; rfl

namespace Coefficients

variable {k : Type} [Field k] [PerfectField k] {X : Variety k} [X.Projective] [X.Integral] {p : ℕ} [Fact p.Prime] [CharP k p] {D : ℕ → Type}
  [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)] {Γ : Type} [Group Γ] {C : X.Covering Γ} (sm : X.SmoothAlong C.I)
  {T : C.Piece} {J : Ideal X.A} [X.Homog J] {N : X.Mod}

omit [PerfectField k] [X.Projective] [X.Integral] in
theorem exists_deep_form (y : X.Point) (n : ℕ) : ∃ s : X.Form, s.val ∈ X.irr ^ n ∧ s.val ∉ y.ideal :=
  exists_form fun h => y.relevant (y.isPrime.le_of_pow_le h)

section
variable {U : Type} [AddCommGroup U] [Module k U] {δ l : X.G} {L : Levels (.id X) U δ p D} {R : ℕ → Type} [∀ e, Ring (R e)] [∀ e, Algebra k (R e)]
  {A : Coefficients L R} {t : X.Form}

omit [PerfectField k] in
theorem Frac.mem_smul {v u} (h : A.Frac l t v u) (H : ∀ᶠ e in atTop, v e ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A _)) :
    u ∈ (J • ⊤ : Submodule X.A _) := by
  obtain ⟨n, s, rfl⟩ := exists_forms (IsNoetherian.noetherian J)
  have key (e) : ∃ b : Fin n → X.A ⊗[k] R e, (∀ i, b i ∈ X.constDeg (R e) (p ^ e • (l - (s i).deg) + t.deg)) ∧
      (v e ∈ ((Ideal.span (.range fun i => (s i).val)).map (X.frobenius p e).ring • ⊤ : Submodule X.A _) → v e = ∑ i, (s i).val ^ p ^ e • b i) := by
    by_cases z : v e ∈ ((Ideal.span (.range fun i => (s i).val)).map (X.frobenius p e).ring • ⊤ : Submodule X.A _)
    swap; exact ⟨0, fun _ => zero_mem _, (absurd · z)⟩
    obtain ⟨b, eq⟩ : ∃ b : Fin n → X.A ⊗[k] R e, ∑ i, (s i).val ^ p ^ e • b i = v e := by
      refine Submodule.smul_induction_on z (fun a h m _ => ?_) fun _ _ ⟨b, h⟩ ⟨c, h'⟩ => ⟨b + c, by simp [← h, ← h', Finset.sum_add_distrib]⟩
      rw [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at h
      obtain ⟨c, rfl⟩ := h
      exact ⟨fun i => c i • m, by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
    refine ⟨fun i => _, fun i => (X.const (R e)).proj_mem _ (b i), fun _ => ?_⟩
    rw [← (X.const (R e)).proj_of_mem (h.mem e), ← eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (X.const (R e)).proj_add_smul (X.pow_mem (s i).mem _)]; congr 2; module
  choose b mem eq using key
  choose w hw using fun i => A.exists_frac h.ne (mem · i)
  rw [h.unique (Frac.sum h.ne .univ fun i => (hw i).smul (s i) (add_sub_cancel ..)) (H.mono fun e z => (eq e z).trans (by
    simp only [Finset.sum_apply, Algebra.smul_def]; rfl))]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial

variable (A T J N) in
structure OnPiece extends A.Seen N where
  q : (∀ e, C.Germs (X.A ⊗[k] R e)) →ₐ[X.A] S
  kill : ∀ a ∈ J, a • (1 : Module.End X.A N) = 0
  q_toGerms (v) : q (fun e => C.toGerms (v e)) = κ v
  eq {x : X.A} {φ : ∀ _, _} {v : ∀ _, _} : (∀ᶠ e in atTop, x ^ p ^ e • φ e - C.toGerms (v e) ∈ C.vanish _ T (J.map (X.frobenius p e).ring)) →
    κ v = κ (powers p R x) * q φ

include sm

theorem exists_onPiece (base : X.zeros J ⊆ T.base) (sat : X.SaturatedOn .univ N) (kill : ∀ a ∈ J, a • (1 : Module.End X.A N) = 0) (Ψ) :
    ∃ V : A.OnPiece T J N, V.Ψ = Ψ := by
  obtain ⟨S, _, _, q, c, mul, eq⟩ := exists_reduced (G := fun e => C.Germs (X.A ⊗[k] R e)) (fun e => C.vanish _ T (J.map (X.frobenius p e).ring))
    fun _ _ h _ => ⟨mul_mem_vanish_left h _, mul_mem_vanish_right _ h⟩
  let i (e) : X.A ⊗[k] R e →ₐ[X.A] C.Germs (X.A ⊗[k] R e) := .ofLinearMap C.toGerms toGerms_one toGerms_mul
  let κ := q.comp (AlgHom.pi fun e => (i e).comp (Pi.evalAlgHom X.A (fun e => X.A ⊗[k] R e) e))
  have pow (x : X.A) : κ (powers p R x) = q fun e => algebraMap X.A _ (x ^ p ^ e) := congrArg q (funext fun e => (i e).commutes _)
  refine ⟨⟨⟨S, κ, Ψ, sat, fun x φ => pow x ▸ c .., fun {l t v u} h z => LinearMap.ext fun m => sat.eq_zero fun y _ => ?_⟩, q, kill, fun _ => rfl,
    fun h => by rw [pow, mul]; exact ((eq ..).2 h).symm⟩, rfl⟩
  obtain ⟨n, H⟩ := C.exists_torsion_frobenius J p sm (base.trans T.base_subset)
  obtain ⟨s, deep, hs⟩ := exists_deep_form y n
  have := (h.smul s rfl).mem_smul (J := J) (((eq _ 0).1 (z.trans (map_zero q).symm)).mono fun e z => by
    rw [Pi.mul_apply, powers_apply, ← Algebra.smul_def]; exact H e _ deep T base _ _ (sub_zero (C.toGerms (v e)) ▸ z))
  have := Submodule.smul_le (P := Ψ.toLinearMap.ker).2 (fun a h z _ => by simpa using congr($(kill a h) * Ψ z)) this
  exact ⟨s, hs, by simpa using congr($(LinearMap.mem_ker.1 this) m)⟩

theorem OnPiece.exists_acts (V : A.OnPiece T J N) (base : X.zeros J ⊆ T.base) (ht : t.val ∉ X.torsion X.A) {φ : ∀ _, _}
    (h : ∀ e, φ e ∈ C.formal (X.const (R e)) t.deg) : ∃ f, V.Acts 0 t (V.q φ) f := Seen.exists_acts ht fun y => by
  obtain ⟨n, H⟩ := C.exists_clears_frobenius J p sm (base.trans T.base_subset) 0
  obtain ⟨s, deep, hs⟩ := exists_deep_form y n
  obtain ⟨v, hv⟩ := Filter.skolem (P := fun e (v : X.constDeg (R e) (p ^ e • (s.deg + 0) + t.deg)) =>
      s.val ^ p ^ e • φ e - C.toGerms v.1 ∈ C.vanish _ T (J.map (X.frobenius p e).ring)).1 ((H t.deg).mono fun e H =>
    (H s deep T (by rwa [zeros_map_frobenius]) _ (φ e) (by simpa using h e)).elim fun v a => ⟨⟨v, by simpa using a.1⟩, a.2⟩)
  exact ⟨s, (v ·), hs, fun e => (v e).2, V.eq hv⟩

end

variable [C.Small] {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {E : C.Coordinates 𝒞} {c c' : X.Form} {d : X.G}
  {ι : ℕ → k →+* k} {w : ℕ → ℝ} {D₀ : LenCat k} {F : Fld p} (S : ∀ e, Standard E c c' d (ι e) (w e) D₀ F)
  {L : Levels (.id X) E.U ((c * c').deg - E.deg) p D} {A : Coefficients L fun e => (S e).R} (hA : ∀ e, A.op e = (S e).op)
  (hc : (c * c').val ∉ X.torsion X.A)

abbrev framed (B : 𝒞) (e : ℕ) : C.Germs (X.A ⊗[k] (S e).R) := (S e).coord * C.toGerms (1 ⊗ₜ (S e).col B) * (S e).frame

namespace OnPiece

variable (V : A.OnPiece T J N) (base : X.zeros J ⊆ T.base) {B : 𝒞} {ε : Module.End X.A N}

include sm base hc in
theorem exists_frame : ∃ (t t' : X.Form) (φ φ' : V.S) (f g : _), V.Acts 0 t φ f ∧ V.Acts 0 t' φ' g ∧ f * g = 1 ∧ g * f = 1 ∧
    ∀ B u, A.Frac 0 1 (fun e => 1 ⊗ₜ (S e).col B) u → V.Acts 0 c' (V.q (framed S B)) (g * V.Ψ u * f) := by
  have ne : c'.val ∉ X.torsion X.A := fun h => hc (Ideal.mul_mem_left _ _ h)
  obtain ⟨a, b, -, ga, -, gb, rfl⟩ := X.exists_ample.choose_spec.exists_sub d
  obtain ⟨x, hx, nx⟩ := ga X.generic
  obtain ⟨y, hy, ny⟩ := gb X.generic
  rw [X.generic_ideal] at nx ny
  obtain ⟨f, hf⟩ := V.exists_acts sm base (t := ⟨a, x, hx⟩) nx (φ := y • fun e => (S e).frame) fun e => smul_mem_formal hy (S e).frame_mem
  obtain ⟨g, hg⟩ := V.exists_acts sm base (mul_ne (t := ⟨b, y, hy⟩) ne ny) (φ := x • fun e => (S e).coord) fun e =>
    smul_mem_formal hx (S e).coord_mem (by simp; abel)
  rw [map_smul] at hf hg
  have one {φ ψ : ∀ e, C.Germs (X.A ⊗[k] (S e).R)} (h : ∀ e, φ e * ψ e = c'.val • 1) : V.q φ * V.q ψ = c'.val • 1 := by
    rw [← map_mul, ← map_one V.q, ← map_smul]; exact congrArg V.q (funext h)
  refine ⟨_, _, _, _, f, g, hf, hg, (hf.mul hg (add_zero 0) rfl).eq (.one ne) ?_, (hg.mul hf (add_zero 0) rfl).eq (.one ne) ?_, fun B u h => ?_⟩
  · rw [smul_mul_smul_comm, one fun e => (S e).frame_coord]; simp only [Form.val_mul]; module
  · rw [smul_mul_smul_comm, one fun e => (S e).coord_frame]; simp only [Form.val_mul]; module
  obtain ⟨ε, hε⟩ := V.exists_acts sm base ne (φ := framed S B) fun e =>
    mul_mem_formal (mul_mem_formal (S e).coord_mem (toGerms_mem (M := X.const _) (tmul_mem_constDeg X.one_mem _)) rfl) (S e).frame_mem
  rwa [((hg.mul (V.acts h) (add_zero 0) rfl).mul hf (add_zero 0) rfl).eq hε]
  rw [smul_mul_assoc, smul_mul_smul_comm, ← V.q_toGerms, ← map_mul, ← map_mul]
  change _ • _ • V.q (framed S B) = _
  simp only [Form.val_mul, Form.val_one]; module

variable (h : V.Acts 0 c' (V.q (framed S B)) ε)

include hA h

omit [C.Small] [X.Homog J] [PerfectField k] [X.Projective] in
theorem commute (x) : Commute (V.Ψ (L.action.ρ x)) ε := by
  induction x using (words E.U ((c * c').deg - E.deg) p).mod.induction with
  | add _ _ a b => rw [map_add, map_add]; exact a.add_left b
  | mem g x hx =>
    obtain ⟨t, v, a, b⟩ := A.exists_frac_action hx
    refine (V.acts a).commute h (V.q_toGerms v ▸ Commute.map (funext fun e => ?_) V.q)
    let i : X.A ⊗[k] (S e).R →ₐ[X.A] C.Germs (X.A ⊗[k] (S e).R) := .ofLinearMap C.toGerms toGerms_one toGerms_mul
    refine (Algebra.adjoin_le (S := (Subalgebra.centralizer X.A {framed S B e}).comap i) ?_ (b e) _ rfl).symm
    rintro _ ⟨u, rfl⟩ _ rfl
    rw [hA]; exact ((S e).op_col u B).symm

include base in
theorem colour {s : X.A} {z} (r : s • (E.operators p sm hc).colour B - C.toGerms z ∈ C.vanish _ T J) : V.Ψ (L.action.ρ z) = s • ε :=
  LinearMap.ext fun m => V.saturated.eq fun y _ => by
  obtain ⟨n, H⟩ := E.exists_colour p sm hc base
  obtain ⟨t, deep, ht⟩ := exists_deep_form y n
  obtain ⟨z', v, fr, mem, rep, r'⟩ := H t deep B
  have a := V.acts (A.frac_action (v := fun e => (A.op e).liftBaseChange X.A (v e)) fr (fun e => constDeg_induction (mem e)
    (fun x hx u => (X.const _).smul_mem' hx (A.op_mem e u)) fun _ _ a b => by rw [map_add]; exact add_mem a b) fun e => by rw [Level.poly_letter, A.word_eq])
  rw [V.eq (x := t.val) (φ := c.val • framed S B) (.of_forall fun e => by
    have := mapGerms_mem_vanish ((S e).op.liftBaseChange X.A) (rep e)
    rwa [map_sub, map_smul, (S e).op_e, mapGerms_toGerms, ← hA] at this), map_smul, mul_smul_comm] at a
  have : t.val • V.Ψ (L.action.ρ z) m = s • V.Ψ (L.action.ρ z') m :=
    rep_agree base V.saturated (.applyₗ m ∘ₗ (V.Ψ.comp L.action.toAlgHom).toLinearMap) (fun a h z => congr($(V.kill a h) _)) r r'
  rw [a.eq (h.smul t) (by rw [smul_smul, mul_comm c'.val]; rfl)] at this
  exact ⟨t, ht, this.trans (smul_comm ..)⟩

end OnPiece

include hA in
theorem exists_conjugate [(L.sheaf 0).RegularNear C.Z] (V : C.Compact) : ∃ i : (L.sheaf 0).sec V.V ≅ (L.sheaf 0).sec V.V,
    ∀ B (u : L.sheaf 0 ⟶ L.sheaf 0), A.Frac 0 1 (fun e => 1 ⊗ₜ (S e).col B) u.el.hom →
      (E.operators p sm hc).ActsAs L.action V B (i.hom ≫ u.sec V.V ≫ i.inv).el.hom ∧
        ∀ x, Commute ((L.sheaf 0).secEnd V.V (L.action.ρ x)) (i.hom ≫ u.sec V.V ≫ i.inv).el.hom := by
  have base := supp_eq_zeros.ge.trans V.supp_le
  obtain ⟨P, e⟩ := A.exists_onPiece sm base (((L.sheaf 0).tensor V.V).saturated .univ) (fun a h => sec_ext fun v m => by
    rw [LinearMap.smul_apply, ← map_smul, ← map_smul, smul_tmul', Module.mem_annihilator.1 h, zero_tmul, map_zero]; rfl) ((L.sheaf 0).secEnd V.V)
  obtain ⟨t, t', φ, φ', f, g, hf, hg, fg, gf, H⟩ := P.exists_frame sm S hc base
  have el {t φ f} (h : P.Acts 0 t φ f) : ∃ u : (L.sheaf 0).sec V.V ⟶ _, u.el.hom = f :=
    (exists_hom_elements_eq ⟨f, h.mem_deg fun l u z => e ▸ secEnd_mem _ _ z⟩ fun r m => by
      have := h.commute_op r
      rw [e, secEnd_op] at this
      exact LinearMap.congr_fun this m).imp fun _ e => by rw [e]
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := el hf, el hg
  refine ⟨⟨f, g, hom_ext_el fun m => ?_, hom_ext_el fun m => ?_⟩, fun B u h => ?_⟩
  · simp only [Hom.el, modMap_comp, modMap_id]; exact LinearMap.congr_fun gf m
  · simp only [Hom.el, modMap_comp, modMap_id]; exact LinearMap.congr_fun fg m
  replace h : P.Acts 0 c' (P.q (framed S B)) (f ≫ u.sec V.V ≫ g).el.hom := by
    convert H B _ h using 1
    rw [e, secEnd_elements]; simp only [Hom.el, modMap_comp]; rfl
  exact ⟨fun s z r => e ▸ P.colour sm S hA hc base h r, e ▸ P.commute S hA h⟩

end Coefficients

end RamanujanBound.Start
