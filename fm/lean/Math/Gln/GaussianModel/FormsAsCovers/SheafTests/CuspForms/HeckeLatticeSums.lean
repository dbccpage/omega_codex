import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.SublatticeValues
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SmithLocalSublattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.IntermediateLattices

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open Grand Grand.𝔸 Grand.Chain FormsAsCovers.Tube NumberField Global FormsAsCovers.Tests.Hecke Filter Topology
open RamanujanBound.Cusp (GA global comp LatAt)
open RamanujanBound.Statement (matrixAt adeleAt)
open RamanujanBound.Lat (std down)
open scoped Matrix

section

variable {E : Type} [Field E] [NumberField E] {k j : ℕ} {v : Ideal (𝓞 E)} {ϖ : 𝓞 E}

variable (k v) in
def reduce : (Fin k → 𝓞 E) →ₛₗ[Ideal.Quotient.mk v] Fin k → 𝓞 E ⧸ v := ⟨⟨fun t i => Ideal.Quotient.mk v (t i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

omit [NumberField E] in
theorem reduce_surjective : Function.Surjective (reduce k v) := Ideal.Quotient.mk_surjective.comp_left

theorem finrank_smith {v : GaussianFoundations.Ideles.Place E} (p : v.asIdeal = .span {ϖ}) {s : Submodule _ _} {γ c}
    (e : s.comap (reduce k v.asIdeal) = (smith ϖ γ c).mulVecLin.range) : Module.finrank (𝓞 E ⧸ v.asIdeal) s + ∑ i, c i = k := by
  let _ := Ideal.Quotient.field v.asIdeal
  have a : s.toAddSubgroup.comap (reduce k v.asIdeal).toAddMonoidHom =
      (AddSubgroup.pi .univ fun i => (v.asIdeal ^ c i).toAddSubgroup).comap γ⁻¹.1.mulVecLin.toAddMonoidHom :=
    AddSubgroup.ext fun t => (SetLike.ext_iff.1 e t).trans (mem_smith.trans (by simp [AddSubgroup.mem_pi, p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]))
  replace a := congrArg AddSubgroup.index a
  rw [AddSubgroup.index_comap_of_surjective _ reduce_surjective, AddSubgroup.index_comap_of_surjective _ (Matrix.mulVec_surjective_iff_isUnit.2 γ⁻¹.isUnit),
    AddSubgroup.index_pi] at a
  replace a : s.toAddSubgroup.index = ∏ i, (v.asIdeal ^ c i).absNorm := a
  have : Nat.card s * _ = _ := s.toAddSubgroup.card_mul_index
  rw [a, Module.natCard_eq_pow_finrank (K := 𝓞 E ⧸ v.asIdeal), Nat.card_fun, show Nat.card (𝓞 E ⧸ v.asIdeal) = v.asIdeal.absNorm from rfl] at this
  exact Nat.pow_right_injective (GaussianFoundations.Ideles.one_lt_pnorm v) (by simpa only [map_pow, Finset.prod_pow_eq_pow_sum, Nat.card_fin, pow_add] using this)

theorem exists_neighbours [IsPrincipalIdealRing (𝓞 E)] {v : GaussianFoundations.Ideles.Place E} (p : v.asIdeal = .span {ϖ}) {O : Type} (K : Type) [CommRing O] [Field K] [Algebra O K] [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O K] [Algebra (𝓞 E) O] [Algebra (𝓞 E) K] [IsScalarTower (𝓞 E) O K] [Finite (IsLocalRing.ResidueField O)]
    (h : Completes O ϖ) (k) : ∃ A : Submodule (𝓞 E ⧸ v.asIdeal) (Fin k → 𝓞 E ⧸ v.asIdeal) → RamanujanBound.Lat O K k,
      (∀ j, Set.BijOn A {s | Module.finrank (𝓞 E ⧸ v.asIdeal) s + j = k} (down j (std O K k))) ∧
      ∀ s : Submodule (𝓞 E ⧸ v.asIdeal) (Fin k → 𝓞 E ⧸ v.asIdeal), ∃ (M : Matrix (Fin k) (Fin k) (𝓞 E)) (j : ℕ), s.comap (reduce k _) = M.mulVecLin.range ∧ Module.finrank (𝓞 E ⧸ v.asIdeal) s + j = k ∧
        Associated M.det (ϖ ^ j) ∧ ∀ g : GL (Fin k) K, g.1 = M.map (algebraMap _ _) → g • std O K k = A s := by
  have ker (t) : reduce k v.asIdeal t = 0 ↔ ∀ i, ϖ ∣ t i :=
    funext_iff.trans (forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem.trans (by rw [p, Ideal.mem_span_singleton]))
  choose γ c e using fun s : Submodule _ _ => exists_smith (j := 1) (L := s.comap (reduce k v.asIdeal)) h.prime fun t => by
    rw [Submodule.mem_comap, (ker _).2 (by simp)]; exact zero_mem s
  have part (s) := (h.globalPart_diag (K := K)).trans (e s).symm
  have bot : globalPart (𝓞 E) ((std O K k).scale 1) = (reduce k v.asIdeal).ker := by
    convert h.globalPart_diag (K := K) (k := k) (γ := 1) (c := 1) using 2
    · simp [← RamanujanBound.Lat.diag_zero, RamanujanBound.Lat.scale_diag]
    · ext; rw [mem_smith]; simp [ker]
  have level (s) := diag_below (O := O) (K := K) (γ := γ s) (c := c s)
  refine ⟨fun s => (γ s).map (algebraMap _ K) • RamanujanBound.Lat.diag O K fun i => c s i, fun j => ⟨fun s m => ?_, fun s _ t _ o => ?_, fun B m => ?_⟩,
    fun s => ⟨_, _, e s, finrank_smith p (e s), det_smith, fun _ => h.smul_std⟩⟩
  · refine RamanujanBound.Lat.mem_between.2 ⟨h.le_of_global ?_ (by rw [bot, part]; exact LinearMap.ker_le_comap _), (level s).1, ?_⟩
    · exact RamanujanBound.Lat.scale_one_le.2 fun _ => Submodule.smul_mem _ _
    · rw [(level s).2, Nat.add_left_cancel ((finrank_smith p (e s)).trans m.symm)]; simp
  · exact Submodule.comap_injective_of_surjective reduce_surjective ((part s).symm.trans ((congrArg _ o).trans (part t)))
  obtain ⟨a, b, l⟩ := RamanujanBound.Lat.mem_between.1 m
  have o := (part _).trans (Submodule.comap_map_eq_self (p := globalPart (𝓞 E) B) (bot.ge.trans fun _ m => RamanujanBound.Lat.le_def.1 a m))
  generalize (globalPart (𝓞 E) B).map (reduce k v.asIdeal) = s at o
  obtain rfl := (h.le_of_global (level s).1 o.le).antisymm (h.le_of_global b o.ge)
  rw [(level s).2, RamanujanBound.Lat.level_std, zero_sub, neg_inj, Nat.cast_inj] at l
  exact ⟨s, l ▸ finrank_smith p (e s), rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem tendsto_matrixAt {v : GaussianFoundations.Ideles.Place E} {p : ℕ} (m : ↑p ∈ v.asIdeal) (h) (x : Fin k → GaussianFoundations.Ideles.Adele E) :
    Tendsto (fun l : ℕ => p ^ l • ((matrixAt v h).1 *ᵥ x - x)) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
  obtain ⟨y, e⟩ : ∃ y, ((matrixAt v h).1 *ᵥ x - x) i = adeleAt v y := by
    refine ⟨∑ j, (h i j - if i = j then 1 else 0) * GaussianFoundations.Ideles.ev v (x j), ?_⟩
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, RamanujanBound.Cusp.matrixAt_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_sub_cancel_left, map_sum]
    refine Finset.sum_congr rfl fun j _ => GaussianFoundations.Ideles.Adele.ext ?_ fun w => ?_
    · rw [map_mul, RamanujanBound.Cusp.arch_adeleAt, RamanujanBound.Cusp.arch_adeleAt, zero_mul]
    obtain rfl | ne := eq_or_ne w v
    · rw [map_mul, RamanujanBound.Cusp.ev_adeleAt, RamanujanBound.Cusp.ev_adeleAt]
    · rw [map_mul, RamanujanBound.Cusp.ev_adeleAt_ne ne, RamanujanBound.Cusp.ev_adeleAt_ne ne, zero_mul]
  have : ‖(p : v.adicCompletion E)‖ < 1 := by simpa only [map_natCast] using (FinitePlace.norm_lt_one_iff_mem E v p).2 m
  simp only [Pi.smul_apply, e, ← map_nsmul]
  exact (RamanujanBound.Cusp.continuous_adeleAt.tendsto' 0 _ (map_zero _)).comp (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).mul_const y)

end

variable {n N p : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {v : GaussianFoundations.Ideles.Place (Fld n)} {ϖ : 𝓞 (Fld n)} {b : (Fld n)ˣ} {x y : Frame n}
  {g h : GA (frank n) (Fld n)} {u : GL (Fin n) 𝔸}

theorem exists_shifts (m : x ∈ frames n) (l : reframe u ∈ linearGL n) : ∃ y ∈ frames n, Shifts u x y := by
  obtain ⟨⟨g, e⟩, h, o⟩ := And.intro (mem_frames.1 m) (exists_restrictScalarsGL_eq l)
  obtain rfl := reframe.injective (reframe_rep.trans o)
  obtain ⟨y, γ, k⟩ := exists_global (h⁻¹ * g)
  exact ⟨y, mem_frames.2 ⟨_, k⟩, (coords n).mat⁻¹ * restrictScalarsRat₂ n γ * (coords n).mat, by rw [← k, ← rep_global, ← e]; simp [mul_assoc]⟩

theorem lattice_shifts [NeZero N] (e : rep n g = adelic x) (s : Shifts (rep n h) x y) : lattice N (h⁻¹ * g) = span N y :=
  s.elim fun γ k => lattice_rat (γ := γ) (by rw [map_mul, map_inv, e, mul_assoc, k, inv_mul_cancel_left])

theorem mem_adelicLattice_iff_exists_sub_diag {M} (i : IsInt u (toInt (coords n).vec M)) (e : b.1 = ϖ) (l : ∀ t, ϖ • t ∈ M.mulVecLin.range) {x} :
    x ∈ win u ↔ ∃ t ∈ M.mulVecLin.range, x - Tube.diag ((coords n).vec t) ∈ win (reframe.symm (multGL n b)) := by
  have j := isInt_mult e
  generalize reframe.symm (multGL n b) = w at j
  obtain ⟨C, c⟩ := exists_factor (A := ϖ • 1) (A' := M) (by rintro _ ⟨t, rfl⟩; simpa [Matrix.smul_mulVec] using l t)
  let F := (Int.castRingHom 𝔸).mapMatrix.comp (toInt (coords n).vec)
  have int (A) {x} (m : finite x ∈ 𝔸.lattice (Fin n) 1) : finite (F A *ᵥ x) ∈ 𝔸.lattice (Fin n) 1 := by
    simp only [mem_lattice, mem_multiples_one] at m ⊢
    exact (entries_mem (Zhat.comap (RingHom.snd ℝ 𝔸f))).1 (fun _ _ => intCast_mem ..) x m
  constructor
  · intro m
    obtain ⟨t, k⟩ := (coords n).vec.surjective.exists.1 (j.dense (mem_window_iff_mem_lattice.1 m))
    refine ⟨M *ᵥ t, ⟨t, rfl⟩, ?_⟩
    have C : Commute w u := .units_of_val (by rw [i, j]; exact ((Commute.one_left M).smul_left ϖ).map F)
    rw [← toInt_mulVec, ← i.diag, ← mulVec_inv u x, ← Matrix.mulVec_sub, mem_window_iff_mem_lattice, Matrix.mulVec_mulVec, C.inv_left.units_val, ← Matrix.mulVec_mulVec]
    exact i.mem k
  rintro ⟨_, ⟨t, rfl⟩, m⟩
  rw [← sub_add_cancel x (Tube.diag ((coords n).vec (M.mulVecLin t)))]
  refine add_mem ?_ (toInt_mulVec (e := (coords n).vec) M t ▸ i.diag_mem _)
  rw [← mulVec_inv w (x - _), show w.1 = u.1 * F C by rw [i, j, c]; exact map_mul F M C, ← Matrix.mulVec_mulVec, mulVec_mem_adelicLattice_iff]
  exact int C m

set_option backward.isDefEq.respectTransparency false in
theorem exists_frame_at {M : Matrix _ _ (𝓞 (Fld n))} {j : ℕ} (s : v.asIdeal = .span {ϖ}) (d : Associated M.det (ϖ ^ j)) (A : LatAt (frank n) v)
    (o : ∀ g : GL (Fin (frank n)) (v.adicCompletion (Fld n)), g.1 = M.map (algebraMap _ _) → g • std _ _ _ = A) :
    ∃ γ : GL _ (Fld n), γ.1 = M.map (algebraMap _ _) ∧ ∃ y, rep n (global γ) = rep n (matrixAt v A.rep) * adelic y := by
  obtain ⟨γ, e, m⟩ := exists_unitsOff s d
  have k := QuotientGroup.eq.1 (RamanujanBound.Cusp.smul_std_eq_iff.1 (A.rep_smul.trans (o (comp v (global γ)) (Matrix.ext fun i j => by
    simp only [RamanujanBound.Cusp.comp_apply, Matrix.GeneralLinearGroup.map_apply, e]; rfl)).symm))
  generalize comp v (global γ) = a at k m
  obtain ⟨y, h⟩ := exists_frame (mul_mem (a := matrixAt v (A.rep⁻¹ * a)) (Grand.Cusp.mem_unitsOff.2 fun w _ => by
    obtain rfl | ne := eq_or_ne w v
    exacts [by rwa [RamanujanBound.Cusp.comp_matrixAt], by simp [ne]]) m)
  exact ⟨γ, e, y, by rw [← h]; simp [mul_assoc]⟩

theorem exists_windows (s : v.asIdeal = .span {ϖ}) (e : b.1 = ϖ) (m : ↑p ∈ v.asIdeal) [Fintype (Hecke.Subspace n v.asIdeal)] :
    ∃ W : Windows n v.asIdeal b p, ∀ (N : ℕ) [NeZero N], ↑N ∉ v.asIdeal → ∀ x ∈ frames n, ∀ y : _ → Frame n, (∀ s, Shifts (W.u s) x (y s)) →
      ∀ j f, hecke v j f (span N x) = ∑ s ∈ Finset.univ.filter fun s : Hecke.Subspace n v.asIdeal => Module.finrank (𝓞 (Fld n) ⧸ v.asIdeal) s + j = frank n,
        f (span N (y s)) := by
  have : IsScalarTower (𝓞 (Fld n)) (v.adicCompletionIntegers (Fld n)) (v.adicCompletion (Fld n)) := .of_algebraMap_eq' rfl
  obtain ⟨A, bij, k⟩ := exists_neighbours s (v.adicCompletion (Fld n)) (completes s) (frank n)
  refine ⟨⟨fun s => rep n (matrixAt v (A s).rep), fun _ => by rw [reframe_rep]; exact restrictScalarsGL_mem .., fun _ => realGL_matrixAt _, fun t x => ?_,
    fun {t x} => ?_, fun t => ?_⟩, fun N _ o x m y h j f => ?_⟩
  · obtain ⟨x, rfl⟩ := (integralCoords n).surjective x
    have c : Continuous fun x => finite (integralCoords n x) := by simp only [integralCoords_eq]; fun_prop
    rw [val_rep, repMat_integralCoords, ← (integralCoords n).map_sub]
    exact ((c.tendsto' 0 0 (by simp)).comp (tendsto_matrixAt m (A t).rep x)).congr fun l => by simp only [Function.comp, map_nsmul]
  · obtain ⟨M, j, r, -, d, o⟩ := k t
    obtain ⟨γ, i, y, h⟩ := exists_frame_at s d (A t) o
    have : x ∈ win (rep n (matrixAt v (A t).rep)) ↔ x ∈ win (rep n (global γ)) := by
      rw [h, mem_window_iff_mem_lattice, mem_window_iff_mem_lattice, mul_inv_rev, ← map_inv adelic, Units.val_mul, ← Matrix.mulVec_mulVec]
      exact .symm (by rw [adelic, MonoidHom.mk'_apply, Chain.join, joinGL_mulVec, finite_vec, integralGL_mem_iff ⟨_, rfl⟩])
    rw [this, mem_adelicLattice_iff_exists_sub_diag (isInt_rep i) e fun z => r.le ?_, ← r]; rfl
    rw [Submodule.mem_comap, LinearMap.map_smulₛₗ, Ideal.Quotient.eq_zero_iff_mem.2 (s.ge (Ideal.mem_span_singleton_self ϖ)), zero_smul]
    exact zero_mem t
  · obtain ⟨-, j, -, r, -⟩ := k t
    have : (0 : ℝ) < v.asIdeal.absNorm := Nat.cast_pos.2 (GaussianFoundations.Ideles.one_lt_pnorm v).le
    rw [absDet_rep, Grand.Cusp.detNorm_eq_exp, detPos_down (j := j) (by rw [RamanujanBound.Lat.rep_smul]; exact (bij j).1 r), Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log this, ← congrArg ((v.asIdeal.absNorm : ℝ) ^ ·) r, pow_add]
    field_simp
  obtain ⟨g, e⟩ := mem_frames.1 m
  rw [← lattice_frame e, hecke_lattice o]
  exact (Finset.sum_nbij A (fun _ m => (bij j).1 (Finset.mem_filter.1 m).2) (by simpa using (bij j).2.1) (by simpa using (bij j).2.2)
    fun t _ => congrArg f (lattice_shifts e (h t)).symm).symm

end FormsAsCovers.Tests.Cusp
