import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.UniquePrime

noncomputable section
namespace SteinbergRankThree.Special
open GaussianFoundations Module Function
open GaussianFoundations.Ideles (Place Idele Adele ev arch inorm atFin)

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Place K}

theorem proj_eq_iff {s t : Adele K} : Away.proj v s = Away.proj v t ↔ arch s = arch t ∧ ∀ w ≠ v, ev w s = ev w t := by
  simp +contextual [Away.ext_iff, Away.ev_proj]

theorem proj_adeleNorm {f : K →+* L} {w : Place L} (h : primeUnder f w = v) (t) :
    Away.proj v (adeleNorm f (Away.proj w t).adele) = Away.proj v (adeleNorm f t) :=
  proj_eq_iff.2 ⟨arch_adeleNorm_congr _ (by simp), fun _ n => ev_adeleNorm_congr _ fun _ e => Away.ev_proj (by grind) _⟩

@[simp] theorem proj_atFin (u) : Away.proj v (atFin v u) = 1 :=
  (proj_eq_iff.2 ⟨by rw [arch_atFin, map_one], fun w n => by rw [ev_atFin_ne n, map_one]⟩).trans (map_one _)

theorem val_awayIdele (u : (Away v)ˣ) : (Away.idele u).1 = u.1.adele + adeleAt v 1 := rfl
@[simp] theorem proj_awayIdele (u : (Away v)ˣ) : Away.proj v (Away.idele u) = u := by simp [val_awayIdele]

theorem awayIdele_mul {u : (Away v)ˣ} {t : Idele K} (h : Away.proj v t = u) : Away.idele u * atFin v (Ideles.fin v t) = t := by
  obtain ⟨a, b⟩ := proj_eq_iff.1 (show Away.proj v (Away.idele u * atFin v (Ideles.fin v t)).1 = Away.proj v t by
    rw [Units.val_mul, map_mul, proj_atFin]; simp [h])
  refine Units.ext (Ideles.Adele.ext a fun w => (eq_or_ne w v).elim ?_ (b w))
  rintro rfl; rw [Units.val_mul, map_mul, ev_atFin]; simp [val_awayIdele, Ideles.fin_eq_ev]

end

variable [Datum] (x : Special)

theorem exists_coords (b : Basis (Fin 3) E x.F) :
    ∃ e : Away x.prime ≃ₜ (Fin 3 → Scal), ∀ a, e (algebraMap x.F _ a) = fun i => algebraMap E _ (b.repr a i) := by
  have k {s t} : (∀ i, Away.proj lam (adeleCoords b s i) = Away.proj lam (adeleCoords b t i)) ↔ Away.proj x.prime s = Away.proj x.prime t := by
    simp only [proj_eq_iff, forall_and, arch_adeleCoords_eq_iff]
    exact .and .rfl ⟨fun h w n => (ev_adeleCoords_eq_iff b).1 (h · _ (mt x.primeUnder_eq_iff.1 n)) w rfl,
      fun h i v n => (ev_adeleCoords_eq_iff b).2 (fun w e => h w (by rintro rfl; simp_all)) i⟩
  refine ⟨⟨⟨fun u i => Away.proj lam (adeleCoords b u.adele i), fun r => Away.proj _ ((adeleCoords b).symm fun i => (r i).adele),
    fun u => (k.1 (by simp)).trans u.proj_adele, fun r => funext fun i => (k.2 (Away.proj_adele _) i).trans (by simp)⟩,
    by dsimp; fun_prop, by dsimp; fun_prop⟩, fun a => funext fun i => (k (t := algebraMap x.F _ a) |>.2 (by simp) i).trans (by simp)⟩

theorem denseRange_algebraMap : DenseRange (algebraMap x.F (Away x.prime)) := by
  have d : DenseRange (algebraMap E Scal) := .of_comp (g := fun a => basisD.repr a 0) (by
    simpa [comp_def, Alg.coords_apply] using ((surjective_eval 0).comp (Alg.coords (R := Scal)).surjective).denseRange.comp denseRange_addr (by fun_prop))
  let b := finBasisOfFinrankEq E _ x.finrank
  obtain ⟨e, h⟩ := x.exists_coords b
  refine Dense.mono ?_ (e.symm.surjective.denseRange.comp (.piMap fun _ => d) e.symm.continuous)
  rintro _ ⟨r, rfl⟩
  obtain ⟨a, rfl⟩ := b.equivFun.surjective r
  exact ⟨a, e.eq_symm_apply.2 (h a)⟩

theorem extend_field (l : x.F →ₗ[E] D) : ∃ f : Away x.prime → Addr, Continuous f ∧ ∀ a, f (algebraMap x.F _ a) = addr (l a) := by
  let b := finBasisOfFinrankEq E _ x.finrank
  obtain ⟨e, h⟩ := x.exists_coords b
  exact ⟨fun u => ∑ i, e u i • addr (l (b i)), by fun_prop, fun a => by simp only [h, ← Alg.of_smul, ← l.map_smul, ← map_sum, b.sum_repr]⟩

theorem extend_algebra (l : D →ₗ[E] D) : ∃ f : Addr → Addr, Continuous f ∧ ∀ a, f (addr a) = addr (l a) :=
  ⟨fun u => ∑ i, Alg.coords u i • addr (l (basisD i)), by fun_prop, fun a => by
    simp only [Alg.coords_apply, Alg.repr_of, ← Alg.of_smul, ← l.map_smul, ← map_sum, basisD.sum_repr]⟩

theorem extend_toField (l : D →ₗ[E] x.F) : ∃ f : Addr → Away x.prime, Continuous f ∧ ∀ a, f (addr a) = algebraMap x.F _ (l a) := by
  let b := finBasisOfFinrankEq E _ x.finrank
  obtain ⟨e, h⟩ := x.exists_coords b
  choose c k using fun i => exists_eq_divisionReducedTrace (b.coord i ∘ₗ l)
  exact ⟨fun u => e.symm fun i => trd (addr (c i) * u), by fun_prop, fun a => by simp [e.symm_apply_eq, h, ← map_mul, ← k]⟩

theorem exists_away : ∃ f : Away x.prime →+* Addr, Continuous f ∧ ∀ a, f (algebraMap x.F _ a) = addr (x.incl a) := by
  obtain ⟨f, c, h⟩ := x.extend_field x.incl.toLinearMap
  refine ⟨⟨⟨⟨f, by simpa using h 1⟩, ?_⟩, by simpa using h 0, ?_⟩, c, h⟩ <;> dsimp <;>
    refine x.denseRange_algebraMap.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun a b => ?_
  exacts [by simpa [h] using h (a * b), by simpa [h] using h (a + b)]

def away : Away x.prime →+* Addr := x.exists_away.choose

@[fun_prop] theorem continuous_away : Continuous x.away := x.exists_away.choose_spec.1
@[simp] theorem away_algebraMap (a) : x.away (algebraMap x.F _ a) = addr (x.incl a) := x.exists_away.choose_spec.2 a

theorem isHomeomorph_sum {b : Fin 3 → D} (h : Function.Bijective fun a : Fin 3 → x.F => ∑ i, b i * x.incl (a i)) :
    IsHomeomorph fun u : Fin 3 → Away x.prime => ∑ i, addr (b i) * x.away (u i) := by
  obtain ⟨e, k⟩ : ∃ e : (Fin 3 → x.F) ≃ₗ[E] D, ∀ a, ∑ i, addr (b i) * addr (x.incl (a i)) = addr (e a) :=
    ⟨.ofBijective ⟨⟨fun a => ∑ i, b i * x.incl (a i), by simp [mul_add, Finset.sum_add_distrib]⟩,
      by simp [Finset.mul_sum, Algebra.smul_def, Algebra.left_comm]⟩ h, by simp⟩
  choose f c v using fun i => x.extend_toField (.proj i ∘ₗ e.symm.toLinearMap)
  exact isHomeomorph_iff_exists_inverse.2 ⟨by fun_prop, fun u i => f i u,
    fun u => (DenseRange.piMap fun _ : Fin 3 => x.denseRange_algebraMap).induction_on u (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => funext (by simp [k, v]),
    fun u => denseRange_addr.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [k, v]), by fun_prop⟩

theorem isClosedEmbedding_away : Topology.IsClosedEmbedding x.away := by
  obtain ⟨l, e⟩ := x.incl.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 x.incl_injective)
  obtain ⟨f, c, v⟩ := x.extend_toField l
  exact LeftInverse.isClosedEmbedding (fun u => x.denseRange_algebraMap.induction_on u (isClosed_eq (by fun_prop) (by fun_prop))
    fun a => by simpa [v] using LinearMap.congr_fun e a) c x.continuous_away

theorem exists_away_eq {y : Addr} (h : ∀ a, Commute y (addr (x.incl a))) : ∃ u, x.away u = y := by
  obtain ⟨a, i⟩ := x.exists_generator
  let d := LinearMap.mulRight E (x.incl a) - LinearMap.mulLeft E (x.incl a)
  obtain ⟨r, e⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨l, rfl⟩ := r.exists_extend
  obtain ⟨π, k⟩ : ∃ π : D →ₗ[E] x.F, ∀ b, x.incl (π b) = b - l (d b) := by
    refine ⟨(.id - l ∘ₗ d : D →ₗ[E] D).codRestrict x.pt.field.toSubmodule fun b => (x.mem_field_iff (x.incl_mem a) i.1).2 (sub_eq_zero.1 ?_), fun _ => rfl⟩
    exact (d.map_sub b _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e ⟨d b, b, rfl⟩)).symm)
  obtain ⟨f, c, v⟩ := x.extend_toField π
  obtain ⟨g, c', w⟩ := extend_algebra l
  have : x.away (f y) = y - g (y * addr (x.incl a) - addr (x.incl a) * y) :=
    denseRange_addr.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b => by
      rw [v, away_algebraMap, k, ← map_mul, ← map_mul, ← map_sub, w, map_sub]; rfl
  exact ⟨f y, by simpa [(h a).eq, show g 0 = 0 by simpa using w 0] using this⟩

theorem reducedNorm_away_eq_adeleNorm (t : Adele x.F) : reducedNorm₂ (x.away (Away.proj _ t)) = Away.proj lam (adeleNorm (algebraMap E x.F) t) := by
  rw [← proj_adeleNorm x.primeUnder_prime]
  refine x.denseRange_algebraMap.induction_on (Away.proj _ t) (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  rw [away_algebraMap, ← Away.proj_algebraMap, proj_adeleNorm x.primeUnder_prime]; simp [adeleNorm_algebraMap, reducedNorm_incl_eq_norm]

def idele : Idele x.F →* Addrˣ := Units.map (x.away.comp (Away.proj _)).toMonoidHom

@[simp] theorem val_idele (t) : (x.idele t).1 = x.away (Away.proj _ t.1) := rfl
@[fun_prop] theorem continuous_idele : Continuous x.idele := .units_map _ (x.continuous_away.comp Away.continuous_proj)
theorem idele_diag (a) : x.idele (Ideles.diag a) = unitAddr (Units.map x.incl a) := Units.ext (by simp)

theorem modulus_idele (t) : modulus (x.idele t) * ‖Ideles.ev x.prime t.1‖ = Ideles.inorm t := by
  rw [← inorm_ideleNorm (algebraMap E x.F), ← awayIdele_mul (t := ideleNorm _ t) (u := unitReducedNorm₂ (x.idele t)) (x.reducedNorm_away_eq_adeleNorm t).symm, map_mul, inorm_atFin,
    ← norm_ev_lam]; rfl

theorem idele_smul (γ : Dˣ) (t) : (γ • x).idele t = unitAddr γ * x.idele (ideleNorm (x.conj γ : x.F →+* _) t) * (unitAddr γ)⁻¹ := by
  have h : primeUnder (x.conj γ : x.F →+* _) (γ • x).prime = x.prime := by
    rw [← primeUnder_eq_iff, ← primeUnder_comp, ← (γ • x).primeUnder_prime]; exact congrArg (primeUnder · _) (RingHom.ext (x.conj γ).commutes)
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, val_idele, val_idele, val_ideleNorm, ← proj_adeleNorm h]
  refine (γ • x).denseRange_algebraMap.induction_on (Away.proj _ t.1) (isClosed_eq (by fun_prop) (by fun_prop)) ((x.conj γ).surjective.forall.2 fun a => ?_)
  have : adeleNorm (x.conj γ : x.F →+* (γ • x).F) (algebraMap _ _ (x.conj γ a)) = algebraMap x.F _ a := by
    let := (x.conj γ : x.F →+* (γ • x).F).toAlgebra
    refine (adeleNorm_algebraMap (algebraMap x.F (γ • x).F a)).trans ?_
    rw [Algebra.norm_algebraMap, Module.finrank_of_bijective_algebraMap (x.conj γ).bijective, pow_one]
  rw [away_algebraMap, ← Away.proj_algebraMap, proj_adeleNorm h, this, ← map_inv, val_unitAddr]; simp [-map_inv]

end SteinbergRankThree.Special
