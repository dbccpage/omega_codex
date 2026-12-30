import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AdicSize
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Free
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Lang
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Function Fibre Finset

variable {I : Index} {S : I → System} {φ : Fibre I S} {R M Q κ : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [Fintype κ] {n b : I → ℕ} {ε : ℝ}

variable (R) in
def NoRel (n b : ℕ) (x : κ → M) : Prop :=
  ∀ c : κ → ℤ, (∀ j, |c j| < (Adic.L R : ℤ) ^ b) → ∑ j, c j • x j ∈ mults R M n → c = 0

variable (R) in
abbrev ray (n : I → ℕ) (x : I → M) (i : I) : Res R R (n i) →+ Res R M (n i) := Res.map (n i) (.toSpanSingleton R M (x i))

theorem ray_one (x : I → M) (i : I) : ray R n x i (Submodule.Quotient.mk 1) = Res.mk R (n i) (x i) :=
  congrArg (Res.mk R _) (one_smul R _)

theorem sum_mk_eq_zero {n : ℕ} (c : κ → ℤ) (x : κ → M) :
    ∑ j, c j • Res.mk R n (x j) = 0 ↔ ∑ j, c j • x j ∈ mults R M n := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
  simp only [map_zsmul, Submodule.mkQ_apply]

theorem gen_res [Module.Free R M] [Module.Finite R M] (n : ℕ) : Gen (Module.finrank R M) (Res R M n) :=
  Gen.map ⟨(Int.castAddHom _).compLeft _, Surjective.comp_left ZMod.intCast_surjective⟩
    (Res.coords (Module.finBasis R M) n).symm.toAddMonoidHom (AddEquiv.surjective _)

open Classical in
theorem exists_list [Module.Free R Q] [Module.Finite R Q] (hn : I.Modulus n) (hb : I.PowSize R b ε) (hε : 0 < ε)
    (f : I → M → Q) (q : ℕ) (Ξ : ℕ → I → Finset M) (ne : ∀ k i, (Ξ k i).Nonempty) :
    ∃ (J : ℕ) (x : Fin J → I → M) (l : Fin J → Fin q), (∀ j, ∀ᶠ i in I.𝒰, x j i ∈ Ξ (l j) i) ∧
      (∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => f i (x j i)) ∧
      ∀ᶠ i in I.𝒰, ∑ k ∈ range q, Real.log #((Ξ k i).image fun x => Res.mk R (n i) (f i x)) ≤
        (∑ j, (l j + 1 : ℝ) + q * (Module.finrank R Q + 1)) * Real.log (2 * Adic.L R ^ b i) := by
  obtain ⟨a, ha⟩ := hn.sample_res R Q
  obtain ⟨K, hK⟩ := exists_nat_gt (a / ε)
  have : ∀ᶠ i in I.𝒰, ∃ (J : Fin K) (l : Fin J → Fin q) (x : Fin J → M), (∀ j, x j ∈ Ξ (l j) i) ∧
      NoRel R (n i) (b i) (fun j => f i (x j)) ∧
      ∑ k ∈ range q, Real.log #((Ξ k i).image fun x => Res.mk R (n i) (f i x)) ≤
        (∑ j, (l j + 1 : ℝ) + q * (Module.finrank R Q + 1)) * Real.log (2 * Adic.L R ^ b i) := by
    filter_upwards [(hb.pow K).gt_of_sizeLE ha ((div_lt_iff₀ hε).1 hK)] with i lt
    obtain ⟨s, l, fr, hl, le⟩ := exists_free (gen_res (n i)) (Adic.pow_pos R (b i)) (fun x => Res.mk R (n i) (f i x)) q (Ξ · i)
    have sK : #s < K := lt_of_not_ge fun h => (Nat.cast_le (α := ℝ)).2
      ((Nat.pow_le_pow_right (Adic.pow_pos R (b i)) h).trans fr.pow_le) |>.not_gt (by simpa using lt)
    let e := s.equivFin.symm
    refine ⟨⟨_, sK⟩, fun j => ⟨l (e j), (hl _ (e j).2).1⟩, fun j => e j, fun j => (hl _ (e j).2).2,
      fun c hc z => fr.list e c (by simpa using hc) ((sum_mk_eq_zero _ _).2 z), ?_⟩
    rw [← sum_coe_sort, ← e.sum_comp, ← Nat.cast_le (α := ℝ), Nat.cast_prod, Nat.cast_pow] at le
    have p (k) : (0 : ℝ) < #((Ξ k i).image fun x => Res.mk R (n i) (f i x)) := by simpa using ne k i
    have := Real.log_le_log (prod_pos fun k _ => p k) le
    rw [Real.log_pow, Real.log_prod fun k _ => (p k).ne'] at this
    simpa using this
  obtain ⟨J, this⟩ := Ultrafilter.eventually_exists_iff.1 this
  obtain ⟨l, this⟩ := Ultrafilter.eventually_exists_iff.1 this
  obtain ⟨x, h⟩ := I.skolem this
  exact ⟨J, fun j i => x i j, l, fun j => h.mono fun _ h => h.1 j, h.mono fun _ h => h.2.1, h.mono fun _ h => h.2.2⟩

theorem lim_pow (hb : I.PowSize R b ε) : I.lim (fun i => b i * Real.log (Adic.L R) / I.U i) = ε :=
  Index.lim_eq (by simpa using hb.tendsto)

variable [StateTheory]

theorem box_β (hn : I.Modulus n) (le : b ≤ n) :
    φ.Box (fun i => (S i).β R (n i) (b i)) fun i => (Res.down R R (n i) (b i)).ker := (isLattice_β R).box n b hn le

theorem rk_β (hn : I.Modulus n) (le : b ≤ n) (hb : I.PowSize R b ε) :
    φ.rk (fun i => (S i).β R (n i) (b i)) (fun _ => .id _) = ε := by
  rw [(box_β hn le).rk_id, Index.lim_eq (hb.index_ker_down R le).tendsto]; simp

variable [NoisesExist] {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]

omit [Fintype κ] [StateTheory] [NoisesExist] in
theorem mem_sup_map {E E' : Type*} [AddCommGroup E] [AddCommGroup E'] {A : κ → AddSubgroup E} {f : κ → E →+ E'}
    {s : Finset κ} {y} : y ∈ s.sup (fun j => (A j).map (f j)) ↔ ∃ c : κ → E, (∀ j, c j ∈ A j) ∧ ∑ j ∈ s, f j (c j) = y := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => e ▸ sum_mem fun j m =>
    (le_sup (f := fun j => (A j).map (f j)) m) ⟨_, h j, rfl⟩⟩
  induction s using Finset.induction_on generalizing y with
  | empty => exact ⟨0, fun _ => zero_mem _, by simpa [eq_comm] using h⟩
  | insert a s ha ih =>
    rw [sup_insert, AddSubgroup.mem_sup] at h
    obtain ⟨_, ⟨u, hu, rfl⟩, z, hz, rfl⟩ := h
    obtain ⟨c, hc, rfl⟩ := ih hz
    refine ⟨update c a u, (forall_update_iff c fun j x => x ∈ A j).2 ⟨hu, fun j _ => hc j⟩, ?_⟩
    rw [sum_insert ha, update_self, sum_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_of_not_mem m ha)]]

omit [StateTheory] in
theorem dim_direct {A : κ → AddSubgroup (φ.E X)} {f : κ → ∀ i, X i →+ X' i} (d : ∀ j, Def (A j))
    (inj : ∀ c : κ → φ.E X, (∀ j, c j ∈ A j) → ∑ j, φ.hom (f j) (c j) = 0 → c = 0) (s : Finset κ) :
    dim (s.sup fun j => (A j).map (φ.hom (f j))) = ∑ j ∈ s, dim (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have key {u} (hu : u ∈ A a) (m : φ.hom (f a) u ∈ s.sup fun j => (A j).map (φ.hom (f j))) : u = 0 := by
      obtain ⟨c, hc, e⟩ := mem_sup_map.1 m
      simpa [ha] using congrFun (inj (fun j => (if j = a then u else 0) - if j ∈ s then c j else 0)
        (fun j => sub_mem (by split_ifs with h <;> simp [h, hu]) (by split_ifs <;> simp [hc]))
        (by simp [apply_ite (φ.hom (f _)), e])) a
    have := HasDim.modular ((d a).map (f a)) (HasDim.Def.finsetSup (s := s) fun j _ => (d j).map (f j))
    rw [(AddSubgroup.eq_bot_iff_forall (_ ⊓ _)).2 (by rintro _ ⟨⟨u, hu, rfl⟩, m⟩; simp [key hu m]),
      ((d a).dim_map_eq_iff _).2 fun u hu z => key hu (z ▸ zero_mem _), ih] at this
    simpa [ha] using this

theorem direct_mod {x : κ → I → M} (hn : I.Modulus n) (le : b ≤ n) (fr : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i)
    (c : κ → φ.E fun i => Res R R (n i)) (hc : ∀ j, c j ∈ φ.N fun i => (S i).β R (n i) (b i))
    (z : ∑ j, φ.hom (ray R n (x j)) (c j) = 0) : c = 0 := by
  classical
  obtain ⟨ε, hb⟩ := (hn.mono le).exists_powSize R
  have B := (box_β (φ := φ) (R := R) hn le).toState
  obtain ⟨Z, hZ, pr, sg⟩ := exists_pi (X := fun (_ : κ) i => Res R R (n i)) fun _ => B
  let G i : (κ → Res R R (n i)) →+ Res R M (n i) := ∑ j, (ray R n (x j) i).comp (Pi.evalAddMonoidHom _ j)
  let s j i := AddMonoidHom.single (fun _ : κ => Res R R (n i)) j
  let p j i := Pi.evalAddMonoidHom (fun _ : κ => Res R R (n i)) j
  have Gs (j i y) : G i (s j i y) = ray R n (x j) i y := by simp [G, s, Pi.single_apply, apply_ite (Res.map _ _)]
  have lo := hZ.count (t := fun _ => b) (f := G) (x := s) hn (fun _ => le) sg (fr.mono fun i h c lt z =>
    h c lt ((sum_mk_eq_zero _ _).1 (by simpa only [Gs, ray_one] using z)))
  have ds : ∀ j ∈ univ, Def ((φ.N fun i => (S i).β R (n i) (b i)).map (φ.hom (s j))) := fun j _ => B.def_N.map _
  have hi := (hZ.def_N.dim_mono (.finsetSup ds) fun y hy => mem_sup_map.2
    ⟨fun j => φ.hom (p j) y, fun j => (hZ.mor_iff B).1 (pr j) y hy, by
      simp only [hom_hom, ← hom_sum]
      exact (hom_ext (by simp [s, p, univ_sum_single]) y).trans (hom_id y)⟩).trans
    ((HasDim.Def.dim_finsetSup_le ds).trans (sum_le_sum fun j _ => B.def_N.dim_map_le _))
  rw [B.dim_N, rk_β hn le hb] at hi
  rw [lim_pow hb, ← hZ.dim_map_N] at lo
  have := (hZ.def_N.dim_map_eq_iff G).1 ((hZ.def_N.dim_map_le G).antisymm (hi.trans lo)) (∑ j, φ.hom (s j) (c j))
    (sum_mem fun j _ => (B.mor_iff hZ).1 (sg j) _ (hc j))
    (by rw [map_sum, ← z]; exact sum_congr rfl fun j _ => (hom_hom ..).trans (hom_ext (Gs j) _))
  ext1 j
  have := congrArg (φ.hom (p j)) this
  rwa [map_sum, sum_eq_single j (fun k _ ne => (hom_hom ..).trans (hom_eq_zero (.of_forall fun i => by
    ext1; simp [p, s, ne.symm]) _)) (by simp), hom_hom, hom_ext (f' := fun _ => .id _) (by simp [p, s]), hom_id,
    map_zero] at this

theorem sum_le_rk {Y : ∀ i, (S i).Flag (Res R M (n i))} {x : κ → I → M} {u : κ → ℝ} {f : I → M →ₗ[R] Q} (h : φ.State Y)
    (hn : I.Modulus n) (le : b ≤ n) (hb : I.PowSize R b ε) (hu : ∀ j, u j ∈ Set.Icc 0 1)
    (m : ∀ j, φ.Mor (fun i => ((u j : ℝ) • ((S i).β R (n i) (b i)))) Y (ray R n (x j)))
    (fr : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => f i (x j i)) :
    ∑ j, u j * ε ≤ φ.rk Y fun i => Res.map (n i) (f i) := by
  have B := (box_β (φ := φ) (R := R) hn le).toState
  have Bu (j) := B.smul (hu j).1
  have := dim_direct (fun j => (Bu j).def_N) (fun c hc => direct_mod (x := fun j i => f i (x j i)) hn le fr c fun j =>
    ((Bu j).N_le_iff B).2 (by simpa using B.mor_smul (hu j).1 (hu j).2) (hc j)) univ
  simp only [(Bu _).dim_N, B.rk_smul (hu _).1, rk_β hn le hb] at this
  rw [← this, ← h.dim_map_N]
  refine (HasDim.Def.finsetSup fun j _ => (Bu j).def_N.map _).dim_mono (h.def_N.map _) (Finset.sup_le fun j _ => ?_)
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨_, ((Bu j).mor_iff h).1 (m j) c hc, (hom_hom ..).trans (hom_ext (fun i y => ?_) _)⟩
  simp only [AddMonoidHom.comp_apply, Res.map_toSpanSingleton, map_nsmul, Res.map_mk]

end ShtukaTheory.Lang
