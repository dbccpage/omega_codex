import Gln.GaussianModel.SteinbergForms.Legs.Congruences.MinimalDegreeIsogeny
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.Depth
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.IsogenyDegree
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.TameTorsion

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology
open Filter hiding Germ
open scoped NNReal

variable {V W ι α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [DecidableEq ι] {P : QPlace}

section
variable {A : Torus V ι} [A.Algebraic] {Λ Λ' : Submodule ℤ V} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {Γ : Matrix ι ι Qbar}

omit [DecidableEq ι] in
theorem tends_pull {ψ : ℕ → Germ ι ι Qbar} {χ : Germ ι ι Qbar} (h : ∀ i d, P.Tends atTop (fun n => coeff d (ψ n i)) (coeff d (χ i))) (f e) :
    P.Tends atTop (fun n => coeff e ((ψ n).pull f)) (coeff e (χ.pull f)) := by
  classical
  simp only [Germ.coeff_pull]
  refine .sum _ fun d => .mul .const ?_
  induction d using exponent_induction generalizing e with
  | zero => simpa using .const
  | step d i ih => simpa only [Germ.mono_add, Germ.mono_single, pow_one, coeff_mul] using .sum _ fun _ => (ih _).mul (h i _)

omit [DecidableEq ι] [A.Algebraic] [Λ'.IsLattice ℚ] in
theorem exists_sequence (h : IsLimit P A Λ Λ' Γ) : ∃ γ : ℕ → A.Hom A, (∀ n, ∀ a ∈ Λ, (γ n).map a ∈ Λ') ∧ ∀ i j, P.Tends atTop (fun n => (γ n).mat i j) (Γ i j) := by
  choose γ l near using h
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := Λ)
  choose k c m using fun n (a : s) => l n _ ⟨a, e ▸ Submodule.subset_span a.2, rfl⟩
  choose r r0 o using fun n => P.exists_pow_near (P.v_natCast_eq.2 (Nat.Coprime.prod_left (t := .univ) fun a _ => c n a)) (pow_pos P.v_p_pos n)
  have t := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one P.v_lt
  refine ⟨fun n => (Torus.Hom.scalar A ((∏ a, k n a) ^ r n : ℕ)).comp (γ n), fun n a h => ?_, fun i j => ?_⟩
  · change (((∏ a, k n a) ^ r n : ℕ) : ℚ) • (γ n).map a ∈ Λ'
    rw [Nat.cast_smul_eq_nsmul]
    refine Submodule.span_le (p := Λ'.comap ((∏ a, k n a) ^ r n • (γ n).map.restrictScalars ℤ)).2 (fun a h => ?_) (e.ge h)
    obtain ⟨t, e⟩ := dvd_pow (Finset.dvd_prod_of_mem (k n) (Finset.mem_univ ⟨a, h⟩)) (r0 n).ne'
    rw [e, mul_nsmul]
    exact nsmul_mem ((Submodule.Quotient.mk_eq_zero _).1 (m n ⟨a, h⟩)) t
  · simpa using (QPlace.Tends.of_le t (.of_forall fun n => (o n).le)).mul (.of_le t (.of_forall (near · i j)))

theorem maps_of_tends (X : Abelian.Model A Λ P) (Y : Abelian.Model A Λ' P) (γ : ℕ → A.Hom A) (l : ∀ n, ∀ a ∈ Λ, (γ n).map a ∈ Λ')
    (t : ∀ i j, P.Tends atTop (fun n => (γ n).mat i j) (Γ i j)) : ∃ ψ, Maps P.v 1 1 ψ ∧ Y.log.comp ψ = (Germ.ofMatrix Γ).comp X.log := by
  refine ⟨Y.log.inv.comp ((Germ.ofMatrix Γ).comp X.log), fun i => le_one_iff.2 fun d => (P.mem_ring.1 (QPlace.Tends.mem_ring
    (tends_pull (ψ := fun n => (Germ.ofMatrix (γ n).mat).comp X.log) (fun i d => ?_) _ d) fun n => ?_)).1, by rw [← Germ.comp_assoc, Germ.comp_inv (isUnit_log Y), Germ.id_comp]⟩
  · simpa only [Germ.ofMatrix_comp_apply, map_sum, coeff_smul] using .sum _ fun j => (t i j).mul .const
  obtain ⟨ψ, e⟩ := X.exists_extends Y (γ n) (l n)
  rw [← e.log, ← Germ.comp_apply, ← Germ.comp_assoc, Germ.inv_comp (isUnit_log Y), Germ.id_comp]
  exact Subtype.prop _

theorem exists_aut {Γ'} (X : Abelian.Model A Λ P) (Y : Abelian.Model A Λ' P) (h : IsLimit P A Λ Λ' Γ) (h' : IsLimit P A Λ' Λ Γ') (e : Γ' * Γ = 1) :
    ∃ ψ, IsAut P.v ψ ∧ Y.log.comp ψ = (Germ.ofMatrix Γ).comp X.log := by
  obtain ⟨γ, l, t⟩ := exists_sequence h
  obtain ⟨γ', l', t'⟩ := exists_sequence h'
  obtain ⟨ψ, m, a⟩ := maps_of_tends X Y γ l t
  obtain ⟨ψ', m', b⟩ := maps_of_tends Y X γ' l' t'
  have : ψ'.comp ψ = .id := Germ.comp_cancel (isUnit_log X) (by rw [← Germ.comp_assoc, b, Germ.comp_assoc, a, ← Germ.comp_assoc, Germ.ofMatrix_comp, e]; simp)
  exact ⟨ψ, ⟨m, (IsIntegralGeneralLinear.of_mul m.jacobian_le m'.jacobian_le (by rw [← Germ.jacobian_comp, this]; simp)).det⟩, a⟩

theorem exists_thin (X : Abelian.Model A Λ P) (Y : Abelian.Model A Λ' P) (l : Λ ≤ Λ') {H} (h : A.Ample Λ' H) {N : ℕ} (v : A.vol Λ H = N * A.vol Λ' H) :
    ∃ ψ, Thin P N ψ ∧ Y.log.comp ψ = X.log := by
  obtain ⟨ψ, e⟩ := X.exists_extends Y (.id A) l
  have p : (ψ.map P.res).Pulls H H := by simpa [Torus.Hom.cls] using (e.pulls h).map P.res
  have f := p.isFinite (h.mono l)
  have ad (a) : ψ.addr (toTame Λ P.p a) = toTame Λ' P.p a := DFunLike.congr_fun (Tame.hom_ext (Λ := Λ) (f := ψ.addr.comp (toTame Λ P.p)) fun a t => by
    rw [AddMonoidHom.comp_apply, toTame_eq t]; exact (toTame_eq_iff.2 ⟨0, by simp only [e.addr a t]; simp⟩).symm) a
  have : Finite (Λ'.map Λ.mkQ) := by
    have : Module.Finite ℤ (Λ'.map Λ.mkQ) := .of_fg ((Submodule.IsLattice.fg (A := ℚ)).map _)
    refine Module.finite_of_fg_torsion _ fun ⟨_, a, _, k⟩ => ?_
    obtain ⟨n, z, m⟩ := Tame.exists_nsmul_mem Λ a
    exact ⟨⟨n, by simp [z.ne']⟩, Subtype.ext ((natCast_zsmul ..).trans (k ▸ (Submodule.Quotient.mk_eq_zero _).2 m))⟩
  have : Finite (ψ.map P.res).addr.ker := .of_injective (β := Λ'.map Λ.mkQ) (fun a => ⟨a.1.1, by
    obtain ⟨⟨⟨a⟩, t⟩, z⟩ := a
    exact ⟨a, (Submodule.Quotient.mk_eq_zero _).1 ((e.addr a t).symm.trans (congrArg Subtype.val z)), rfl⟩⟩) fun _ _ k => Subtype.ext (Subtype.ext congr($k.1))
  have d := ((ψ.map P.res).degree rfl f (toTame_surjective.forall.2 fun a => ⟨_, ad a⟩)).mul_vol_le rfl (h.mono l) h fun d => by rw [d.pulls p h, d.Θ_eq (h.mono l)]
  rw [v, mul_le_mul_iff_left₀ (Torus.vol_pos h.posDef), Nat.cast_le] at d
  exact ⟨_, thin_map f ((Nat.le_mul_of_pos_left _ Nat.card_pos).trans d), by simpa using e.log⟩

end

omit [DecidableEq ι] in
theorem Thin.maps {N} {ψ : Germ ι ι Qbar} (h : Thin P N ψ) : Maps P.v 1 1 ψ := by
  obtain ⟨χ, rfl, -⟩ := h; exact fun i => le_one_iff.2 fun d => (coeff d (χ i)).2

omit [DecidableEq ι] in
theorem eventually_model (x : Problem V ι α) : ∀ᶠ K in atTop, ∀ P : QPlace, Nonempty (Abelian.Model x.A x.Λ { P with K }) :=
  let ⟨K, h⟩ := x.A.exists_model x.Λ
  have l {p} : LeAt p x.Λ x.Λ := fun a m => by simp [(Submodule.Quotient.mk_eq_zero _).2 m]
  (eventually_ge_atTop K).mono fun K k P => h { P with K } k _ l l

variable {S : Finset ι} {x y : Problem V ι α}

theorem related {y : Problem W ι α} (h : y.Longer P S x) (t : ∀ a, x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p) : Related P (powers P S) 1 y x :=
  ⟨one_pos, h.order, fun i => by rw [h.weight, coe_powers]; split_ifs <;> simp [P.prime.ne_zero], by rw [card_powers, h.vol]; simp, t, h.tame⟩

theorem tame_mono {Λ Λ' : Submodule ℤ V} (l : Λ ≤ Λ') {a p} (t : Λ.mkQ a ∈ tame Λ p) : Λ'.mkQ a ∈ tame Λ' p :=
  Exists.imp (fun _ h => ⟨h.1, (Submodule.Quotient.mk_eq_zero _).2 (l ((Submodule.Quotient.mk_eq_zero _).1 h.2))⟩) t

variable (h : y.Neighbour P S x)
include h

theorem neighbour_tame (a) : x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p :=
  (show x.Λ.mkQ _ = x.Λ.mkQ _ from (Submodule.Quotient.eq _).2 (h.site a)) ▸ tame_mono h.le (h.tame a)

theorem neighbour_field (K) : y.Neighbour { P with K } S x := ⟨⟨h.two, h.weight, h.order, h.vol, h.tame⟩, h.A, h.H, h.le, h.site⟩

theorem neighbour_thin (Y : Chart P y) (X : Chart P x) : ∃ ψ, Thin P (P.p ^ S.card) ψ ∧ (X.X.log.comp X.η).comp ψ = Y.X.log.comp Y.η := by
  obtain ⟨Y, η, a⟩ := Y
  have v := h.vol
  dsimp only
  revert Y v; rw [h.A, h.H]; intro Y v
  obtain ⟨ψ, t, e⟩ := exists_thin Y X.X h.le x.ample (N := P.p ^ S.card) (by simpa using v)
  refine ⟨X.η.inv.comp (ψ.comp η), by simpa using X.aut.inv.thin.comp (t.comp a.thin), ?_⟩
  rw [Germ.comp_assoc, ← Germ.comp_assoc X.η, Germ.comp_inv X.aut.isUnit, Germ.id_comp, ← Germ.comp_assoc, e]

theorem neighbour_lifts {Y : Chart P y} {X : Chart P x} {ψ q ε} (s : Shape P.v q ε ψ) (l : ∀ i, ε i < 1) (e : (X.X.log.comp X.η).comp ψ = Y.X.log.comp Y.η) :
    Lifts Y X (.id _) q ε (1 * 1) 0 := by
  obtain ⟨K, sp⟩ := (eventually_span X.X).exists
  have I {n F} (f : F ∈ integralSections₂ P x n) : F ∈ integralSections₂ P y n := ⟨by rw [Problem.Θ, h.A, h.H]; exact Torus.Θ_mono h.le f.1, fun a t => f.2 a (tame_mono h.le t)⟩
  refine ⟨fun _ => ψ, K, 0, fun _ => s, ?_⟩
  filter_upwards [sp, eventually_gt_atTop 0] with n sp p k
  have H (a) : ∃ U, Multiplier P q ε 0 k U ∧ ∀ F ∈ x.Θ n, Y.jet n a F = U * ψ.pull (X.jet n a F) := by
    obtain ⟨u, eu⟩ := X.X.triv_unit (n • x.H) (y.site a)
    obtain ⟨u', eu'⟩ := Y.X.triv_unit (n • y.H) (y.site a)
    obtain ⟨U, hU⟩ := (isUnit_iff_constantCoeff (φ := ψ.pull (X.η.pull (X.X.triv (n • x.H) (y.site a)))).2 (by simp [eu, -nsmul_eq_mul])).dvd (a := Y.η.pull (Y.X.triv (n • y.H) (y.site a)))
    have E (F) (f : F ∈ x.Θ n) : Y.jet n a F = U * ψ.pull (X.jet n a F) := by
      rw [X.jet_apply, ← jet_congr X.X p f (tame_mono h.le (h.tame a)) ((Submodule.Quotient.eq _).2 (h.site a))]
      simp only [Chart.jet_apply, jet_apply, map_mul, hU]
      rw [← Germ.comp_pull Y.X.log, ← e, Germ.comp_pull, Germ.comp_pull]; ring
    obtain ⟨f, m, un⟩ := X.X.exists_unit (x.ample.nsmul p) {⟨_, neighbour_tame h a⟩}
    obtain ⟨F, m, r⟩ := exists_mem_ints_rel X.X p m
    obtain ⟨w, ew⟩ := (un _ (Finset.mem_singleton_self _)).exists_right_inv
    have i : IsBoundedOnPolydisc P.v 1 1 U := by
      simpa only [E F m.1, X.jet_apply, jet_rel r (neighbour_tame h a), mul_assoc, ← map_mul, ew, map_one, mul_one] using
        (Y.le_jet p (I m).1 (I m).2 (h.tame a)).mul ((s.integral l).pull (X.aut.maps.pull (le_map w)))
    refine ⟨U, fun ρ r R _ _ _ => ⟨i, fun f l => ?_⟩, E⟩
    obtain ⟨θ, a, t⟩ := (R.eventually.and self_mem_nhdsWithin).exists
    refine l.cancel i f a t (by simp) (d := 0) (le_of_eq ?_)
    simpa [eu, eu', -nsmul_eq_mul, P.isUnit_iff.1 (Units.isUnit _)] using congr(P.v (constantCoeff $hU))
  choose U m E using H
  exact ⟨n, U, p, by simp, m, sp.trans (Submodule.span_mono fun F f => ⟨f, F, ⟨I f.1, f.2⟩, fun a => by simpa [E a F f.1.1] using IsBoundedOnPolydisc.zero⟩)⟩

end SteinbergForms.Legs.Congr
