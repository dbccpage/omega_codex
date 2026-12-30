import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Defs
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.FamilyRing
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Kronecker
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

namespace RamanujanBound.Average

open Polynomial Finset Function Variety
open scoped Classical

noncomputable section

variable {k : Type} [Field k] {P : Variety k} (B : P.Params) {S : Type} [CommRing S]

namespace Stage.Cover

theorem deg_injective : Injective (π B).deg := LeftInverse.injective (retract_deg B)

theorem π_lead (v) : (π B).ring (B.lead (B.block v)) = ∏ u ∈ blk B (B.block v), x B u 0 := by
  rw [← form_zero, ← coeff_map, map_form, coeff_zero_prod]; simp [lin]

theorem exists_x (y : (Q B).Point) (v) : ∃ σ, x B v σ ∉ y.ideal := by
  by_contra! h
  have z : (form B (B.block v)).map ((Ideal.Quotient.mk y.ideal).comp (π B).ring) = 0 := by
    rw [← Polynomial.map_map, map_form, Polynomial.map_prod]
    exact prod_eq_zero (i := v) (by simp) (by simp [lin, Ideal.Quotient.eq_zero_iff_mem.2 (h _)])
  have m (d) : (form B (B.block v)).coeff d ∈ ((π B).pt y).ideal :=
    (Map.mem_pt _ (form_mem B d)).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using congr(($z).coeff d)))
  obtain ⟨u, e, n⟩ := B.free _ (B.block v) (form_zero B ▸ m 0)
  exact n (by rw [← form_idx, e]; exact m _)

def line (v : B.τ) : (Q B).System (Fin 2) :=
  ⟨degree B v, x B v, x_mem B v, (irr_le_radical_span fun σ => ⟨_, _, x_mem B v σ⟩).2 (exists_x B · v)⟩

instance : Algebra P.A (Q B).A := (π B).ring.toAlgebra

theorem exists_finite : ∃ V : Subalgebra P.A (Q B).A, V.toSubmodule.FG ∧ ∀ g, ∀ a ∈ (Q B).deg ((π B).deg g), a ∈ V :=
  let V := Algebra.adjoin P.A (.range fun p : B.τ × (B.τ → Fin 2) => ∏ u ∈ blk B (B.block p.1), x B u (p.2 u))
  ⟨V, fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 fun _ =>
    isIntegral_monomial _ _ (fun d => by rw [← map_form, coeff_map]; exact ⟨_, rfl⟩) _),
    fun _ _ => mem_of_blocks B (V := V.toSubring) V.algebraMap_mem fun v σ => Algebra.subset_adjoin ⟨(v, σ), rfl⟩⟩

theorem ample {h} (hh : P.Ample h) : (Q B).Ample ((π B).deg h) := fun y g => by
  have mem (v) : degree B v ∈ y.cone := let ⟨σ, n⟩ := exists_x B y v; ⟨_, x_mem B v σ, n⟩
  obtain ⟨l, m⟩ : ∃ l, g + (π B).deg l ∈ y.cone := by
    induction (degrees B).ge (AddSubgroup.mem_top g) using AddSubgroup.closure_induction'' with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨l, a⟩, l', b⟩ := a, b
      exact ⟨l + l', by rw [map_add, add_add_add_comm]; exact add_mem a b⟩
    | mem _ m =>
      obtain ⟨l, rfl⟩ | ⟨v, rfl⟩ := m
      exacts [⟨-l, by simp⟩, ⟨0, by simpa using mem v⟩]
    | neg_mem _ m =>
      obtain ⟨l, rfl⟩ | ⟨v, rfl⟩ := m
      · exact ⟨l, by simp⟩
      refine ⟨B.deg (B.block v), ?_⟩
      rw [← sum_degree, ← add_sum_erase _ _ ((mem_blk B).2 rfl), neg_add_cancel_left]
      exact sum_mem fun u _ => mem u
  refine (hh ((π B).pt y) (-l)).mono fun n ⟨a, ha, ne⟩ => ?_
  simpa [add_assoc] using y.cone.add_mem m ⟨_, (π B).map_mem ha, mt (Map.mem_pt _ ha).2 ne⟩

theorem proj_π (g a) : (Q B).O.proj ((π B).deg g) ((π B).ring a) = (π B).ring (P.O.proj g a) :=
  P.O.proj_comm (Q B).O (π B).ring (deg_injective B) (fun _ _ => (π B).map_mem) g a

theorem polarises {h} (hh : P.Polarises h) : (Q B).Polarises ((π B).deg h) := by
  refine ⟨ample B hh.ample, fun {n a} pos ha => ?_⟩
  obtain ⟨V, fg, m⟩ := exists_finite B
  rw [← map_nsmul] at ha
  obtain ⟨p, monic, e⟩ := IsIntegral.of_mem_of_fg V fg a (m _ a ha)
  rw [eval₂_eq_sum_range, sum_range_succ, monic.coeff_natDegree, map_one, one_mul] at e
  refine Ideal.mem_radical_of_pow_mem (m := p.natDegree) ?_
  rw [← (Q B).O.proj_of_mem ((Q B).pow_mem ha p.natDegree), eq_neg_of_add_eq_zero_right e, map_neg, map_sum]
  refine neg_mem (sum_mem fun i l => ?_)
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_lt (mem_range.1 l)
  rw [← smul_eq_mul, (Q B).O.proj_smul_right ((Q B).pow_mem ha i), e, add_assoc, add_smul, add_sub_cancel_left, ← map_nsmul, smul_smul, irr_eq]
  exact Ideal.mul_mem_right _ _ <| Set.mem_of_eq_of_mem (proj_π ..) <|
    Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ (hh.irrelevant (by positivity) (P.O.proj_mem (((d + 1) * n) • h) _)))

instance [P.Projective] : (Q B).Projective := by
  refine ⟨inferInstance, finiteType B, ?_, inferInstance, (Projective.exists_polarises (X := P)).elim fun _ h => ⟨_, polarises B h⟩⟩
  obtain ⟨V, fg, m⟩ := exists_finite B
  have := Module.Finite.iff_fg.2 fg
  let u : (π B).push (Q B).O →ₗ[P.A] (Q B).A := ⟨((π B).fromPush (Q B).O).toAddHom, ((π B).fromPush (Q B).O).map_smulₛₗ⟩
  have : Module.Finite P.A ((π B).push (Q B).O) := .of_injective
    (u.codRestrict V.toSubmodule (Mod.induction _ (fun g _ h => m g _ ((π B).fromPush_mem h)) fun _ _ a b => by rw [map_add]; exact add_mem a b))
    fun _ _ e => (π B).fromPush_injective (Q B).O (deg_injective B) congr($(e).1)
  exact map_zero (π B).deg ▸ Module.Finite.iff_fg.1 (.equiv ((π B).pushLinearEquiv (Q B).O 0))

theorem flat [Infinite k] : (π B).FlatOn .univ := Map.flatOn_of_stalks fun y _ => by
  have bad (v) : {c : k | x B v 0 + x B v 1 * algebraMap k _ c ∈ y.ideal}.Subsingleton := fun c hc d hd => by
    by_contra n
    have m : x B v 1 ∈ y.ideal := (y.ideal.mul_unit_mem_iff_mem ((sub_ne_zero.2 n).isUnit.map (algebraMap k _))).1 <| by
      simpa [mul_sub] using y.ideal.sub_mem hc hd
    exact not_forall.2 (exists_x B y v) (Fin.forall_fin_two.2 ⟨(y.ideal.add_mem_iff_left (y.ideal.mul_mem_right _ m)).1 hc, m⟩)
  obtain ⟨c, hc⟩ := (Set.finite_iUnion fun v => (bad v).finite).exists_notMem
  let b := Set.rangeFactorization B.block
  have e (j) : ({u | b u = j} : Finset _) = blk B j := by ext; simp [b, Subtype.ext_iff]
  obtain ⟨E, _, α, β, z, flat, comp, hz, eq⟩ := lift_factors b Set.rangeFactorization_surjective ((algebraMap _ y.Ring).comp (π B).ring)
    (fun v σ => algebraMap _ _ (x B v σ)) (algebraMap k _ c)
    (fun v => by
      rw [RingHom.comp_apply, ← map_mul, ← map_add]
      exact IsLocalization.map_units _ (⟨_, fun m => hc (Set.mem_iUnion_of_mem v m)⟩ : y.ideal.primeCompl))
    (fun j => form B j) (fun j => by rw [e]; exact natDegree_form B) <| by
      rintro ⟨_, v, rfl⟩
      simp only [e, ← Polynomial.map_map, map_form, Polynomial.map_prod, map_lin]
  obtain ⟨ψ, rfl, h⟩ := exists_lift B α z fun v => by simpa only [e] using eq ⟨_, v, rfl⟩
  exact flat_of_factor _ _ ψ β flat <| mem_of_x B (V := (β.comp ψ).eqLocus (algebraMap ..)) (RingHom.congr_fun comp)
    fun v σ => (congrArg β (h v σ)).trans (hz v σ)

variable {ι : Type} (e : ι ≃ B.τ)

def sym (v : B.τ) : MvPolynomial ι k := (∏ u ∈ blk B (B.block v), lin ![1, .X (e.symm u)]).coeff (idx B v + 1)

theorem coeff_sym (φ : k →+* S) (a : ι → S) (y : B.τ → Fin 2 → S) (h : ∀ u, y u 1 = a (e.symm u) * y u 0) (v) :
    (∏ u ∈ blk B (B.block v), lin (y u)).coeff (idx B v + 1) = (sym B e v).eval₂ φ a * ∏ u ∈ blk B (B.block v), y u 0 := by
  rw [sym, ← MvPolynomial.coe_eval₂Hom, ← coeff_map, ← coeff_mul_C, Polynomial.map_prod, map_prod, ← prod_mul_distrib]
  exact congrArg (coeff · _) (prod_congr rfl fun u _ => by simp [lin, h]; ring)

theorem isIntegral_X (i : ι) : IsIntegral (Algebra.adjoin k (.range (sym B e))) (MvPolynomial.X (R := k) i) := by
  convert isIntegral_monomial (A := Algebra.adjoin k (.range (sym B e))) (blk B (B.block (e i))) (fun u => ![1, MvPolynomial.X (R := k) (e.symm u)])
    (fun d => ?_) (Pi.single (e i) 1)
  · rw [prod_eq_single (e i)] <;> simp +contextual
  obtain rfl | ⟨v, eq, rfl⟩ | l := idx_cases B (B.block (e i)) d
  · exact ⟨1, by simp [coeff_zero_prod, lin]⟩
  · exact eq ▸ ⟨⟨_, Algebra.subset_adjoin ⟨v, rfl⟩⟩, rfl⟩
  · exact ⟨0, (coeff_eq_zero_of_natDegree_lt ((natDegree_twistedLinearizations ..).trans_lt l)).symm⟩

theorem horizontal_iff (w : (Q B).Point) : (Family.lines fun i => line B (e i)).Horizontal w ↔ (family B).Horizontal ((π B).pt w) := by
  have eq : ((π B).pt w).ideal = w.ideal.comap (π B).alg := le_antisymm core_le fun a m =>
    P.O.mem_of_proj_mem fun g => (Map.mem_pt _ (P.O.proj_mem g a)).2 (proj_π B g a ▸ (Q B).O.proj_mem_of_mem (S := w.ideal) m _)
  let φ := Ideal.ResidueField.mapₐ _ _ _ eq
  let y (v σ) := algebraMap _ w.ideal.ResidueField (x B v σ)
  have c : φ ∘ (family B).coord ((π B).pt w) = fun v => (∏ u ∈ blk B (B.block v), lin (y u)).coeff (idx B v + 1) / ∏ u ∈ blk B (B.block v), y u 0 := by
    have map (a) : φ (algebraMap P.A _ a) = algebraMap _ _ ((π B).ring a) := Ideal.ResidueField.map_algebraMap ..
    ext v
    simp only [comp_apply, Family.coord, map_div₀, map, family_num, family_den, π_lead, map_prod]
    simp only [← form_idx, ← coeff_map, map_form, Polynomial.map_prod, map_lin, y]
  refine Iff.trans ?_ (φ.algebraicIndependent_iff φ.toRingHom.injective)
  change AlgebraicIndependent k (fun i => y (e i) 1 / y (e i) 0) ↔ _
  rw [c]
  by_cases! z : ∃ v, y v 0 = 0
  · obtain ⟨v, z⟩ := z
    exact iff_of_false (·.ne_zero (e.symm v) (by simp [z])) (·.ne_zero v (by rw [prod_eq_zero (f := (y · 0)) (by simp) z, div_zero]))
  rw [← independent_iff e (isIntegral_X B e)]
  congr! 2 with v
  exact eq_div_of_mul_eq (prod_ne_zero_iff.2 fun u _ => z u) (coeff_sym B e _ _ y (by simp [z]) v).symm

end Stage.Cover

open Stage Cover in
theorem nonempty_roots [P.Projective] [Infinite k] : Nonempty (Roots B) :=
  let e := (Fintype.equivFin B.τ).symm
  let first (v) := if rep B v = v then B.lead (B.block v) else 1
  ⟨{Q := Q B
    π := π B
    affine := ⟨(irr_eq B).ge.trans Ideal.le_radical⟩
    flat := flat B
    polarises := polarises B
    s := _
    L i := line B (e i)
    e
    deg_eq v := ((finsum_comp_equiv e (f := fun u => ∑ᶠ _ : B.block u = B.block v, degree B u)).trans
      ((finsum_cond_eq_sum_of_cond_iff (degree B) fun _ => (mem_blk B).symm).trans (sum_degree B v))).symm
    sym := sym B e
    independent := independent_of_integral e (isIntegral_X B e)
    constantCoeff v := by simpa [lin, coeff_one] using (coeff_sym B e (.id k) 0 (fun _ => ![1, 0]) (by simp) v).symm
    generic_iff w := (Family.horizontal_lines fun i => line B (e i)).symm.trans (horizontal_iff B e w)
    lead_eq v := (π_lead B v).trans ((finprod_comp_equiv e (f := fun u => ∏ᶠ _ : B.block u = B.block v, x B u 0)).trans
      (finprod_cond_eq_prod_of_cond_iff (x B · 0) fun _ => (mem_blk B).symm)).symm
    retract := retract B
    retract_deg := retract_deg B
    first i := first (e i)
    first_mem i := by
      simp only [line, retract_degree, first]
      split_ifs
      exacts [B.lead_mem _, P.one_mem]
    first_dvd i := by simp only [first]; split_ifs <;> simp
    degrees := by rw [← degrees B, ← e.surjective.range_comp (degree B)]; rfl
    generate := top_unique fun a _ => mem_of_x B (fun a => Subring.subset_closure (.inl ⟨a, rfl⟩))
      (fun v σ => Subring.subset_closure (.inr ⟨(e.symm v, σ), by simp [line]⟩)) a
    lift φ a h := by
      have lead (v) : ∏ u ∈ blk B (B.block v), φ (first u) = φ (B.lead (B.block v)) := by rw [← map_prod, prod_rep]
      obtain ⟨ψ, c, eq⟩ := exists_lift B φ (fun u => ![φ (first u), a (e.symm u) * φ (first u)]) fun v => Polynomial.ext fun d => by
        rw [coeff_map]
        obtain rfl | ⟨u, eq, rfl⟩ | l := idx_cases B (B.block v) d
        · simp [coeff_zero_prod, lin, form_zero, lead]
        · rw [← eq, form_idx, h, ← lead, coeff_sym B e (φ.comp (algebraMap k _)) a _ fun _ => rfl]; rfl
        · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_form B).trans_lt l), coeff_eq_zero_of_natDegree_lt ((natDegree_twistedLinearizations ..).trans_lt l), map_zero]
      exact ⟨ψ, RingHom.congr_fun c, by simp [line, eq]⟩ }⟩

end

end RamanujanBound.Average
