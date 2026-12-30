import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.Basic
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.ConjugatingClasses

noncomputable section
namespace SteinbergForms.Legs.Heights
open NumberField Abelian CM Matrix Filter Theta Module
open GaussianFoundations.Ideles (Adele Idele Place ev arch integral)
open scoped Classical ComplexOrder

variable [Datum] {s : Set Col} {g : (Full D)ˣ} {H : Matrix Ix Ix ℂ} {α : Type} [Finite α] {w δ : ℝ} {p : ℕ}

abbrev adeleM : Adele M →+* Full D := adele (ofM : M →ₐ[F] D).toRingHom

theorem exists_adeleM {x : Full D} (h : ∀ m : M, Commute x (Alg.of _ (ofM m))) : ∃ z, adeleM z = x := by
  let G (i : Fin n) := Alg.of FullAdeleRing ((Cyclic.gen : D) ^ i.1)
  have rat (m : M) : adeleM (algebraMap M _ m) = Alg.of _ (ofM m) := adele_algebraMap _ m
  obtain ⟨z, rfl⟩ : ∃ z : Fin n → Adele M, ∑ i, G i * adeleM (z i) = x := by
    clear h
    induction x using Alg.induction with
    | add _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a + b, by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]⟩
    | smul r d =>
      obtain ⟨m, rfl⟩ := ofParts.surjective d
      refine ⟨fun i => SteinbergRankThree.adeleMap₃ (algebraMap F M) (Away.adele r) * algebraMap M _ (m i), ?_⟩
      simp only [map_mul, rat, adele_map_algebraMap, Away.proj_adele, ← Algebra.smul_def, mul_smul_comm, ofParts_apply, map_sum, Finset.smul_sum, G]
  have key (S : Finset (Fin n)) (o : 0 ∉ S) (z : Fin n → Adele M) (h : ∀ m : M, Commute (∑ i ∈ S, G i * adeleM (z i)) (Alg.of _ (ofM m))) : ∑ i ∈ S, G i * adeleM (z i) = 0 := by
    induction S using Finset.induction_on generalizing z with
    | empty => simp
    | insert j S mem ih =>
      obtain ⟨θ, ne⟩ := DFunLike.ne_iff.1 (pow_ne_one_of_lt_orderOf (x := frob) (n := j.1) (by grind) (j.2.trans_eq orderOf_frob.symm))
      have e : (∑ i ∈ insert j S, G i * adeleM (z i)) * Alg.of _ (ofM ((frob ^ j.1) θ - θ)) =
          ∑ i ∈ insert j S, G i * adeleM (algebraMap M _ ((frob ^ i.1).symm ((frob ^ j.1) θ) - θ) * z i) := by
        rw [map_sub, map_sub, mul_sub, h, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sub, sub_mul, mul_comm (algebraMap M _ θ), map_sub, map_mul, map_mul, rat, rat, mul_sub]
        simp only [← mul_assoc, G, ← map_mul, gen_pow_mul, AlgEquiv.apply_symm_apply]
      conv_rhs at e => rw [Finset.sum_insert mem, AlgEquiv.symm_apply_apply, sub_self, map_zero, zero_mul, map_zero, mul_zero, zero_add]
      exact (((sub_ne_zero.2 ne).isUnit.map (ofM : M →ₐ[F] D)).map (Alg.of FullAdeleRing)).mul_left_eq_zero.1 (e.trans (ih (by grind) _ fun m =>
        e ▸ (h m).mul_left (((Commute.all ..).map _).map _)))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at h ⊢
  simp only [show G 0 = 1 by simp [G], one_mul] at h ⊢
  exact ⟨z 0, by rw [key _ (by simp) z fun m => by convert (h m).sub_left (rat m ▸ (Commute.all (z 0) _).map adeleM) using 1; abel, add_zero]⟩

theorem exists_ideleM {x : (Full D)ˣ} (h : ∀ m : M, Commute x.1 (Alg.of _ (ofM m))) : ∃ t, Special.std.idele t = x := by
  obtain ⟨y, a⟩ := exists_adeleM h
  obtain ⟨z, b⟩ := exists_adeleM fun m => (h m).units_inv_left
  refine ⟨.mkOfMulEqOne y z ?_, Units.ext a⟩
  let e := finBasis F M
  refine (SteinbergRankThree.adeleCoords e).injective (funext fun i => ?_)
  obtain ⟨f, k⟩ := LinearMap.dualMap_surjective_of_injective (f := (ofM : M →ₐ[F] D).toLinearMap) (ofM : M →ₐ[F] D).toRingHom.injective (e.coord i)
  obtain ⟨c, l⟩ := exists_eq_baseReducedTrace f
  have (z : Adele M) : Away.adele (trd (Alg.of FullAdeleRing c * adeleM z)) = SteinbergRankThree.adeleCoords e z i := by
    have (m : M) : baseReducedTrace (c * ofM m) = e.repr m i := (l _).symm.trans congr($k m)
    simp only [adele_eq_sum _ e, Finset.mul_sum, mul_smul_comm, ← map_mul, map_sum, map_smul, reducedTrace_of₂, this]; simp [Finsupp.single_apply, apply_ite]
  rw [← this, ← this, map_mul adeleM, a, b, x.mul_inv, map_one]

theorem exists_agree (z : p ≠ 0) (t : Idele M) : ∃ u : Idele M, (∀ v : Place M, (p : 𝓞 M) ∈ v.asIdeal → ev v u.1 = 1) ∧
    realMat (Special.std.idele u).1 = realMat (Special.std.idele t).1 ∧ Agree p (Special.std.idele u).1 (Special.std.idele t).1 := by
  have (S : Finset (Place M)) : ∃ u : Idele M, arch u.1 = arch t.1 ∧ ∀ v, ev v u.1 = if v ∈ S then 1 else ev v t.1 :=
    ⟨Away.idele (Units.map (Away.proj S).toMonoidHom t), by simp [Away.val_idele], fun v => by
      split_ifs with h <;> simp [Away.val_idele, Away.ev_adele, Away.ev_idem_of_mem, Away.ev_idem, Away.ev_proj, h]⟩
  obtain ⟨u, a, b⟩ := this (Ideal.finite_factors (I := .span {(p : 𝓞 M)}) (by simpa)).toFinset
  refine ⟨u, fun v m => by simp [b, m], realMat_adele_congr ofM a, fun v h n => fin_adele_congr ofM h fun w e => (b w).trans (ite_eq_right fun m => n ?_)⟩
  exact e ▸ Ideal.mem_comap.2 (by rw [map_natCast]; simpa using m)

theorem exists_coprime_mul (prime : p.Prime) {z : Adele M} (h : ∀ v : Place M, (p : 𝓞 M) ∈ v.asIdeal → ev v z = 1) : ∃ j : ℕ, j.Coprime p ∧ j • z ∈ integral M := by
  obtain ⟨N, n, k⟩ := GaussianFoundations.Ideles.exists_nat_mul_integral z
  obtain ⟨e, j, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n p prime.ne_one
  refine ⟨j, (prime.coprime_iff_not_dvd.2 d).symm, fun v => ?_⟩
  by_cases m : (p : 𝓞 M) ∈ v.asIdeal
  · simpa [h v m] using IsUltrametricDist.norm_natCast_le_one (v.adicCompletion M) j
  have := (FinitePlace.norm_eq_one_iff_notMem M v p).2 m
  rw [map_natCast, map_natCast] at this; simpa [this] using k v

theorem leAt_trans {Λ Λ' Λ'' : Submodule ℤ D} (h : LeAt p Λ Λ') (k : LeAt p Λ' Λ'') : LeAt p Λ Λ'' := fun a m =>
  let ⟨i, c, e⟩ := h a m
  let ⟨j, d, f⟩ := k (i • a) ((Submodule.Quotient.mk_eq_zero _).1 e)
  ⟨j * i, d.mul_left c, by rwa [mul_smul]⟩

theorem eventually_leAt (Λ Λ' : Submodule ℤ D) [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] : ∀ᶠ Q in large, LeAt Q.p Λ Λ' := by
  obtain ⟨S, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := Λ)
  filter_upwards [S.eventually_all.2 fun a _ => eventually_tame Λ' a] with Q h
  exact (e ▸ Submodule.span_le.2 h : Λ ≤ (tame Λ' Q.p).toIntSubmodule.comap Λ'.mkQ)

theorem eventually_standard (g) : ∀ᶠ Q in large, ∀ t : Idele M, (∀ v : Place M, (Q.p : 𝓞 M) ∈ v.asIdeal → ev v t.1 = 1) → Standard Q.p (lattice (Special.std.idele t * g)) := by
  obtain ⟨N, fine⟩ := exists_fine g Empty.elim
  obtain ⟨l, l0, den⟩ := exists_smul_adele (ofM : M →ₐ[F] D)
  filter_upwards [eventually_leAt order (lattice g), eventually_leAt (lattice g) order, large_iff.2 ⟨N * l, fun _ h => h⟩] with Q a b lt t h
  have key (u t : Idele M) (h : ∀ v : Place M, (Q.p : 𝓞 M) ∈ v.asIdeal → ev v (u⁻¹ * t).1 = 1) :
      LeAt Q.p (lattice (Special.std.idele u * g)) (lattice (Special.std.idele t * g)) := fun x m => by
    obtain ⟨j, c, int⟩ := exists_coprime_mul Q.prime h
    refine fine.leAt (φ := .id) (d := 1) ((Nat.coprime_of_lt_prime (mul_ne_zero fine.pos.ne' l0) lt Q.prime).symm.mul_left c) (by simp) ?_ x ⟨x, m, rfl⟩
    rw [map_one, mul_one, ← Units.val_mul, ← map_inv, ← map_mul, mul_smul, mul_smul]
    simpa only [mul_one, map_nsmul] using! (smul_mem_multiples fine.pos.ne').2 (den _ int)
  exact ⟨leAt_trans a (by simpa using key 1 t (by simpa)), leAt_trans (by simpa using key t 1 (by simpa)) b⟩

theorem point_eq_zero [Fact p.Prime] {x : Full D} (h : x * g.1 ∈ integers) : (omits_empty (p := p)).point (lattice g) x = 0 := by
  obtain ⟨N, z, same⟩ := (omits_empty (p := p)).exists_point_eq (lattice g)
  obtain ⟨l, l0, int⟩ := exists_multiples_le
  obtain ⟨q, ⟨q0, dvd⟩, mul⟩ := ((eventually_dvd z.bot_lt).and (eventually_mul_multiples 1 g.1 l0)).exists
  obtain ⟨d, m⟩ := exists_sub_multiples q0.ne' x
  rw [← same _ _ (Addr.multiples_le dvd m), Omits.point_of]
  exact toTame_of_mem (by simpa [mem_lattice, sub_mul] using add_mem (int (mul _ m)) h)

def columns (H : Matrix Ix Ix ℂ) : Matrix Ix Ix ℂ := .of fun k l => if k.1 = l.1 then H k l else 0

theorem rational_columns (h : (point s).Rational H) : (point s).Rational (columns H) := by
  refine ⟨.ext fun i j => by simp only [columns, of_apply, apply_ite star, eq_comm (a := j.1), h.1.apply i j, star_zero], fun a b => ?_⟩
  let e := (finBasis ℚ M).reindex (Fintype.equivFinOfCardEq (AlgHom.card ℚ M Qbar)).symm
  have dual : of (fun (σ : M →ₐ[ℚ] Qbar) i => σ (e.traceDual i)) * of (fun i (σ : M →ₐ[ℚ] Qbar) => σ (e i)) = 1 := mul_eq_one_comm.1 <| Matrix.ext fun i j => by
    simpa [mul_apply, one_apply, apply_ite] using (trace_eq_sum_embeddings (K := ℚ) Qbar (x := e i * e.traceDual j)).symm
  choose q k using fun i => h.rat ((action s).act (e i) a) ((action s).act (IsCMField.complexConj M (e.traceDual i)) b)
  refine ⟨∑ i, q i, ?_⟩
  simp only [Rat.cast_sum, ← k, Torus.form, ← Complex.im_sum, herm, mulVec, dotProduct, Finset.mul_sum, Pi.star_apply, Torus.Action.emb_act, action_type, toComplex_complexConj]
  rw [Finset.sum_comm (γ := M →ₐ[ℚ] Qbar)]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  have := congr(toC ($dual (type s i.1).toRatAlgHom (type s j.1).toRatAlgHom) * (star ((point s).emb b i) * (H i j * (point s).emb a j)))
  simp only [mul_apply, map_sum, Finset.sum_mul, one_apply, show (type s i.1).toRatAlgHom = (type s j.1).toRatAlgHom ↔ i.1 = j.1 from
    ((RingHom.equivRatAlgHom M Qbar).injective.comp (type_injective s)).eq_iff] at this
  refine .trans (by by_cases c : i.1 = j.1 <;> simp [columns, c]) (this.symm.trans (Finset.sum_congr rfl fun _ _ => by simp; ring))

omit [Finite α] in
theorem exists_at_columns (f : ∀ w, (realMat g.1 w).IsDiag) (s) (a : α → D × ℝ) (p : 0 < w) (d : 0 < δ) : ∃ u x, At s g a w u δ x ∧ x.frame = axes 1 ∧ Columns x.H := by
  have pol := pol_of_fits (s := s) (.inr f) 1
  have pos := (pol ▸ (polarised s g 1).posDef).smul p
  have col : columns (polar s (realMat g.1)) = polar s (realMat g.1) := by
    have (k l : Ix) (n : k.1 ≠ l.1) : mulMat s 1 (realMat g.1) k l = 0 := ite_eq_right_iff.2 fun e => by simp [f k.1.1 fun j => n (Prod.ext e j).symm]
    refine Matrix.ext fun k l => ite_eq_left_iff.2 fun n => (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases e : j.1 = k.1 <;> simp [diagonalClassOfWeights, this, e, n]
  obtain ⟨H, h⟩ := exists_classes (point s) (lattice g) .factorial (Submodule.smul_mem _ (1 + δ / 2) (Submodule.smul_mem _ w (pol ▸ (polarised s g 1).real)))
  have smul (r : ℝ) (H) : columns (r • H) = r • columns H := by ext; simp [columns]
  have t := (Continuous.tendsto (f := columns) (continuous_matrix fun _ _ => by simp only [columns, of_apply]; split <;> fun_prop) _).comp h.tendsto
  simp only [Function.comp_def, smul, col] at t
  obtain ⟨i, ample, k⟩ := ((h.ample (pos.smul (by positivity))).and ((tendsto_const_nhds.prodMk_nhds t).eventually (eventually_above pos d))).exists
  have rat := rational_columns ample.rational
  have k := k pos.1 (rat.1.smul (.all _))
  obtain ⟨j, j0, div⟩ := rat.exists_divisible (lattice g) 24 (by simp)
  have N : (0 : ℝ) < Maass.Scale.factorial.N i := mod_cast Nat.factorial_pos i
  generalize (Maass.Scale.factorial.N i : ℝ) = r at k N
  refine ⟨r⁻¹ / j, .of (polarised s g 1) (fun j => (torsion g (a j).1, (a j).2)) ⟨?_, div⟩ _, ⟨p, by positivity, .inr f, rfl, rfl, fun _ => torsion_spec .., fun _ => rfl,
    fun _ => rfl, ?_⟩, rfl, fun k l n => by simp [columns, n]⟩
  · simpa [smul_smul, N.ne', Nat.cast_smul_eq_nsmul] using (pos.add_posSemidef k.1).smul (show 0 < j * r by positivity)
  rwa [Problem.of_H, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (by positivity)]

end SteinbergForms.Legs.Heights
