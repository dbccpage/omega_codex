import Gln.GaussianModel.RankTwo.BaseField.Existence.Defs
import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.Main
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodes

noncomputable section
namespace RayClassTheory
open GaussianFoundations Filter Topology NumberField Module Function
open GaussianFoundations.Ideles hiding Class
open scoped IsMulCommutative
variable {F : Type} [Field F] [NumberField F] {Y : Flow} {d : ℕ}

variable (F) in
private theorem unramified : ∀ᶠ p : Place F in cofinite, (pnorm p).Prime → (pnorm p : 𝓞 F) ∉ p.asIdeal ^ 2 := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).compl_mem_cofinite] with p (n : ¬p.asIdeal ∣ _) prime m
  have int := Nat.prime_iff_prime_int.1 prime
  have := PrincipalIdealRing.isMaximal_of_irreducible int.irreducible
  exact n (by simpa using pow_sub_one_dvd_differentIdeal ℤ (p := .span {(pnorm p : ℤ)}) p.asIdeal 2 (mt Ideal.span_singleton_eq_bot.1 int.ne_zero) (by simpa [Ideal.map_span]))

private theorem equidistributed (q : Onto F Y) {P : Set (Place F)} {g : Y → ℝ} (c : Continuous g) (s : HasCompactSupport g)
    (one : ∀ p : P, (pnorm p.1).Prime) (all : {p | (pnorm p).Prime ∧ p ∉ P}.Finite) :
    Tendsto (fun z => ∑' p : P, Real.log (pnorm p.1) / pnorm p.1 * g (q.map (primeClass p.1) * z⁻¹)) (comap Y.pos atTop) (𝓝 (∫ y, g y)) := by
  refine (PrimeFacts.tendsto_flow q g c s).congr' ?_
  obtain ⟨R, bound⟩ := s.exists_bound_of_continuousOn Y.continuous_pos.continuousOn
  filter_upwards [(all.eventually_all.2 fun p _ => eventually_gt_atTop (Real.log (pnorm p) + R)).comap Y.pos] with z late
  refine (Injective.tsum_eq (g := fun p : P => (⟨p, one p⟩ : DegOne F)) (fun _ _ e => Subtype.ext congr($e.1)) fun p n => ⟨⟨p, by_contra fun m => ?_⟩, rfl⟩).symm
  have := abs_le.1 (show |Real.log (pnorm p.1) + -Y.pos z| ≤ R by simpa using bound _ (subset_closure (right_ne_zero_of_mul n)))
  linarith [late p ⟨p.2, m⟩]

private theorem exists_complement [IsMulCommutative Y] (j : AddChar (ℝ × (Fin d → UnitAddCircle)) Y) (inj : Injective j) [(image j).FiniteIndex] :
    ∃ (k : ℕ) (ord : Fin k → ℕ) (ray : AddChar (∀ i, ZMod (ord i)) Y), (∀ i, NeZero (ord i)) ∧ (∀ c, Y.pos (ray c) = 0) ∧ Bijective fun c => (ray c : Y ⧸ image j) := by
  obtain ⟨r, e⟩ := (Baer.of_divisible (ℝ × (Fin d → UnitAddCircle))).extension_property_addMonoidHom j.toAddMonoidHom inj (.id _)
  replace e t : r (.ofMul (j t)) = t := congr($e t)
  let σ : Y ⧸ image j →* Y := QuotientGroup.lift _ (.mk' (fun y => y / j (r (.ofMul y))) fun _ _ => by rw [ofMul_mul, map_add, j.map_add_eq_mul, div_mul_div_comm])
    fun _ ⟨t, k⟩ => div_eq_one.2 (by rw [← k, e])
  have s : ∀ x, (σ x : Y ⧸ image j) = x := QuotientGroup.forall_mk.2 fun y => (QuotientGroup.mk_div ..).trans (div_eq_self.2 ((QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩))
  obtain ⟨ι, _, n, l, ⟨f⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Y ⧸ image j)
  let g := (f.trans (MulEquiv.piMultiplicative _).symm).trans (RingEquiv.piCongrLeft' (fun i => ZMod (n i)) (Fintype.equivFin ι)).toAddEquiv.toMultiplicative
  refine ⟨_, _, AddChar.toMonoidHomEquiv.symm (σ.comp g.symm.toMonoidHom), fun _ => .of_gt (l _), fun c => ?_, ?_⟩
  · have := Y.pos_pow (σ (g.symm (.ofAdd c))) (Nat.card (Y ⧸ image j))
    rw [← map_pow, pow_card_eq_one', map_one, Y.pos_one] at this
    exact (zero_eq_mul.1 this).resolve_left (mod_cast Nat.card_pos.ne')
  · convert g.symm.bijective.comp Multiplicative.ofAdd.bijective using 1
    exact funext fun _ => s _

private theorem exists_aux (q : Onto F Y) {S : Subgroup Y} (o : IsOpen (S : Set Y)) {ι : Type} [Finite ι] (y : ι → Y) {P : Place F → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∃ p : ι → Place F, Injective (pnorm ∘ p) ∧ ∀ i, (pnorm (p i)).Prime ∧ P (p i) ∧ (q.map (primeClass (p i)) : Y ⧸ S) = y i := by
  obtain ⟨num, inj⟩ := exists_injective_nat ι
  obtain ⟨R, bound⟩ := ((eventually_cofinite.1 h).image pnorm).bddAbove
  have : ∀ y : Y, ∃ᶠ n in atTop, ∃ p, pnorm p = n ∧ (pnorm p).Prime ∧ P p ∧ (q.map (primeClass p) : Y ⧸ S) = y := q.surjective.forall.2 fun c => frequently_atTop.2 fun n => by
    obtain ⟨p, l, e⟩ := Takagi.exists_prime (S := S.comap q.map.toMonoidHom) (o.preimage q.map.continuous) c (n + R)
    exact ⟨_, by omega, p, rfl, p.2, by_contra fun k => (bound ⟨p, k, rfl⟩).not_gt (by omega), by simpa [QuotientGroup.eq] using e⟩
  obtain ⟨φ, mono, k⟩ := extraction_forall_of_frequently fun n => this (extend num y 1 n)
  choose p e k using k
  exact ⟨p ∘ num, by simpa only [comp_def, e] using mono.injective.comp inj, fun i => inj.extend_apply y 1 i ▸ k _⟩

end RayClassTheory

namespace RankTwoForms.Datum
open GaussianFoundations GaussianFoundations.Motives Filter Topology NumberField Module RayClassTheory
open GaussianFoundations.Ideles hiding Class
open scoped IsMulCommutative
variable {F : Type} [Field F] [NumberField F] {N : Ideal (𝓞 F)} {Y : Flow}

instance : ClassFields := ⟨fun _ _ _ _ => Takagi.exists_classField⟩

theorem exists_level (n : N ≠ ⊥) : ∃ M ≤ N, M ≠ ⊥ ∧ (M * differentIdeal ℤ (𝓞 F)).IsPrincipal := by
  obtain ⟨a, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mul_ne_zero n (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)))
  obtain ⟨I, e⟩ := Ideal.dvd_span_singleton.2 m
  exact ⟨N * I, Ideal.le_of_dvd (dvd_mul_right ..), mul_ne_zero n (by rintro rfl; simp [z] at e), a, (mul_right_comm ..).trans e.symm⟩

private def logs (q : Onto F Y) (n : ℕ) {C : Type} [AddCommGroup C] (ray : AddChar C Y) : AddSubmonoid (ArchOf F × C × Additive (Ideal (𝓞 F))) where
  carrier := {z | ∃ y, (y, z.2.2.toMul) ∈ spans F n ∧ q.map (expIdele F z.1) * ray z.2.1 = q.map y}
  zero_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := fun ⟨x, m, e⟩ ⟨y, k, f⟩ => ⟨x * y, ((spans F n).mul_mem m k :), by
    have := q.isMulCommutative
    simp [AddChar.map_add_eq_mul, ← e, ← f, mul_mul_mul_comm]⟩

theorem induction {P : ∀ (F : Type) [Field F] [NumberField F], (F →+* Qbar) → Ideal (𝓞 F) → Prop} (h : ∀ D : Datum, D.HasBase → P D.F D.emb D.N)
    (F : Type) [Field F] [NumberField F] (emb : F →+* Qbar) {N : Ideal (𝓞 F)} (n : N ≠ ⊥) : ∃ M ≤ N, M ≠ ⊥ ∧ P F emb M := by
  refine (exists_level n).imp fun N => .imp_right fun ⟨ne, principal⟩ => ⟨ne, ?_⟩
  replace n : N.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 ne
  obtain ⟨τ, L, _, W, G, rest⟩ := exists_ground
  obtain ⟨A⟩ := G.ideleCode emb n
  obtain ⟨Y, q, code, lie, lip, faithful, div, eq⟩ := A.isTheta.exists_code (.refl _) (by
    by_contra! k; simpa using pos_of_U (A.faithful (real F 1) fun _ => k ..))
  have := q.isMulCommutative
  have ker c (e : q.map c = 1) : c ∈ U F N.absNorm := A.faithful c fun z => by simp [← eq, e]
  obtain ⟨d, log, j, o, re, tr, exp⟩ := exists_chart q lie n ker
  have lift (z : ℝ × (Fin d → UnitAddCircle)) : ∃ y : Fin d → ℝ, (∀ i, y i ∈ Set.Ico (-2⁻¹) 2⁻¹) ∧ (z.1, fun i => (y i : UnitAddCircle)) = z :=
    ⟨fun i => AddCircle.equivIco 1 (-2⁻¹ : ℝ) (z.2 i), fun i => (Subtype.prop (AddCircle.equivIco 1 (-2⁻¹ : ℝ) _)).imp_right (·.trans_eq (by norm_num)),
      Prod.ext rfl (funext fun i => (AddCircle.equivIco 1 _).left_inv (z.2 i))⟩
  have pos z : Y.pos (j z) = z.1 := by obtain ⟨y, -, e⟩ := lift z; rw [← e, exp (z.1, y), q.pos_map, pos_expIdele, tr]
  have real t : j (t, 0) = Y.real t := (exp (t, 0)).trans (by rw [re, expIdele_real]; exact q.map_real t)
  have : (RayClassTheory.image j).FiniteIndex := ⟨(RayClassTheory.image j).index_comap_of_surjective (f := q.map.toMonoidHom) q.surjective ▸
    (Takagi.finiteIndex (S := (RayClassTheory.image j).comap q.map.toMonoidHom) (o.isOpen_range.preimage q.map.continuous)).1⟩
  obtain ⟨k, ord, ray, _, zero, bij⟩ := RayClassTheory.exists_complement j o.injective
  have one z : (j z : Y ⧸ RayClassTheory.image j) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨z, rfl⟩
  have (p : Place F) : ∃ (y : Fin d → ℝ) (c : _), (∀ i, y i ∈ Set.Ico (-2⁻¹) 2⁻¹) ∧ j (Real.log (pnorm p), fun i => y i) * ray c = q.map (primeClass p) := by
    obtain ⟨c, e⟩ := bij.2 (q.map (primeClass p))
    obtain ⟨z, (e : j z = _)⟩ := QuotientGroup.eq.1 e
    obtain ⟨y, m, l⟩ := lift z
    exact ⟨y, c, m, by rw [show Real.log (pnorm p) = z.1 by simp [← pos, e, zero], l, e, inv_mul_cancel_comm]⟩
  choose turn cls m frob using this
  have good := (RayClassTheory.unramified F).and (eventually_norm_nat F n)
  obtain ⟨aux, inj, ha⟩ := RayClassTheory.exists_aux q (S := RayClassTheory.image j) o.isOpen_range (fun i : Option (Fin k) => ray (i.elim 1 (-Pi.single · 1))) good
  have ca i : cls (aux i) = i.elim 1 (-Pi.single · 1) := bij.1 (by simpa only [← frob, QuotientGroup.mk_mul, one, one_mul] using (ha i).2.2)
  let x (p : Place F) := log (Real.log (pnorm p), turn p)
  have mem {p : Place F} (u : ‖(N.absNorm : p.adicCompletion F)‖ = 1) : (x p, cls p, .ofMul p.asIdeal) ∈ logs q N.absNorm ray :=
    ⟨_, mem_spans u, exp _ ▸ frob p⟩
  have ma i := mem (ha i).2.1.2
  have gen {z} (m : z ∈ logs q N.absNorm ray) (c : z.2.1 = 0) : ∃ a : 𝓞 F, .span {a} = z.2.2.toMul ∧ a - 1 ∈ N ∧ ∀ w, (z.1 w).exp = w.embedding a :=
    let ⟨_, s, e⟩ := m; (exists_generator n s (ker _ (by simp [← e, c]))).imp fun _ => .imp_right (.imp_left (N.mem_of_dvd · N.absNorm_mem))
  choose auxGen a₁ a₂ a₃ using fun i => gen (nsmul_mem (ma (some i)) (ord i)) (by simp [-nsmul_eq_mul, ca, ← Pi.single_smul])
  obtain ⟨mu, m₁, m₂, m₃⟩ := gen (sum_mem (t := .univ) fun i _ => ma i) (by simp [Prod.fst_sum, Prod.snd_sum, ca, Finset.univ_sum_single, ← Pi.one_def])
  replace m₁ : Ideal.span {mu} = ∏ i, (aux i).asIdeal := by simpa [Prod.snd_sum] using m₁
  let S := {p : Place F | (pnorm p).Prime ∧ ↑(pnorm p) ∉ p.asIdeal ^ 2 ∧ ‖(N.absNorm : p.adicCompletion F)‖ = 1 ∧ mu ∉ p.asIdeal}
  have most : {p | (pnorm p).Prime ∧ p ∉ S}.Finite :=
    (eventually_cofinite.1 (good.and (Ideal.finite_factors (m₁.trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => (aux i).ne_bot))).eventually_cofinite_notMem)).subset
      fun p ⟨prime, n⟩ ⟨g, k⟩ => n ⟨prime, g.1 prime, g.2, mt Ideal.dvd_span_singleton.2 k⟩
  choose gen g₁ g₂ g₃ using fun p : S => gen (add_mem (mem p.2.2.2.1) (sum_mem (t := .univ) fun i _ => nsmul_mem (ma (some i)) (cls p i).val)) (by
    simp [-nsmul_eq_mul, Prod.fst_sum, Prod.snd_sum, ca, ← Pi.single_smul]; simp [Finset.univ_sum_single])
  refine h
    { F, emb, N, principal, d, log, k, aux, ord, auxGen, mu, gen, N_ne_bot := ne, log_real t v := congr($(re t) v), trace := tr
      unit k := (RayClassTheory.exists_unit n (ker _ (by rw [← exp, ← j.map_zero_eq_one]; congr; ext; simp))).imp fun _ => .imp_left (N.mem_of_dvd · N.absNorm_mem)
      aux_injective := inj.of_comp, aux_prime i := (ha i).1, aux_unramified i := (ha i).2.1.1 (ha i).1, ord_pos _ := NeZero.pos _
      span_auxGen := a₁, auxGen_mem := a₂, logRoot i := x (aux (some i)), exp_logRoot := by simpa using a₃
      span_mu := m₁, mu_mem := m₂, logMu := log.symm (∑ i, x (aux i)), exp_logMu := by simpa [Prod.fst_sum] using m₃
      primes := S, cofinite := most, turn p := turn p, cls p i := (cls p i).val, prime p := p.2.1, unramified p := p.2.2.1, mu_notMem p := p.2.2.2.2
      span_gen p := by simpa [Prod.snd_sum] using g₁ p, dvd_gen := g₂, turn_mem p := m p, cls_lt _ _ := ZMod.val_lt _, exp_turn p := by simpa [Prod.fst_sum, -ZMod.natCast_val] using g₃ p
      equidistributed r f lt c s := ?_ }
    ⟨τ, L, _, W, G, ⟨{ A with faithful u k := U_le (one_dvd _) (A.faithful u k) }, Y, q, lie, ⟨j, ray, o, bij, pos, zero, real, fun p => by simpa using frob p.1⟩,
      code, fun p => (div p).trans (A.div_eq _), lip, faithful.injective, eq⟩, rest⟩
  obtain ⟨g, c, s, e, off, int⟩ := exists_extension j o pos c s
  rw [← int, ← Nat.cast_prod, show ∏ i, ord i = (RayClassTheory.image j).index by simpa using! Nat.card_eq_of_bijective _ bij,
    mul_div_cancel_left₀ _ (mod_cast Subgroup.FiniteIndex.index_ne_zero)]
  refine ((RayClassTheory.equidistributed q c s (·.2.1) most).comp (tendsto_comap_iff (f := fun t => j (t, 0) * ray (r ·)).2 (by
    simpa [Function.comp_def, pos, zero] using! tendsto_id))).congr fun t => tsum_congr fun p => ?_
  have : (fun i => (cls p i).val) = r ↔ cls p = fun i => (r i : ZMod (ord i)) := ⟨fun e => by simp [← e], fun e => by simp [e, Nat.mod_eq_of_lt (lt _)]⟩
  simp only [this, ← frob, ← div_eq_mul_inv, mul_div_mul_comm, ← j.map_sub_eq_div]
  split_ifs with k
  · simp [k, e]
  · rw [off _ fun m => k (bij.1 (by simpa [one, div_eq_one] using (QuotientGroup.eq_one_iff _).2 m)), mul_zero]

end RankTwoForms.Datum
