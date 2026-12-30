import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Cocycles
import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Main
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.ExtendingMaps
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.Main

noncomputable section

namespace RamanujanBound.Stable
open CategoryTheory Function Variety Variety.Mod Filter

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {M : X.Mod} {g h : X.G} {x : X.Point} {D : ℕ}

theorem exists_smul_torsion (x : X.Point) : ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ ι : Type, ∀ m ∈ X.torsion (ι →₀ X.A), t.val • m = 0 := by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_bot (X := X) (IsNoetherian.noetherian (X.torsion X.A)) le_rfl
  obtain ⟨t, ht, nx⟩ := x.exists_form
  exact ⟨t ^ n, mt (x.isPrime.mem_of_pow_mem n) nx, fun ι m hm => Finsupp.ext fun i =>
    hn.le (Submodule.smul_mem_smul (Ideal.pow_mem_pow ht n) (map_mem_torsion (Finsupp.lapply i) hm))⟩

variable (hh : X.Ample h) (hx : IsMax x) [IsRegularLocalRing x.Ring] (hD : ringKrullDim x.Ring = D)

namespace Chain
variable {C : Chain X} (deep : (C.K 0).Deep D h g)
include hh hD deep

theorem exists_smul_H (j i : ℕ) (hi : i < D) :
    ∃ a : X.Form, a.val ∉ x.ideal ∧ ∀ᶠ n : ℕ in atTop, ∀ c ∈ ((C.K j).H i).deg (g - n • h), a.val • c = 0 := by
  induction j generalizing i with
  | zero => exact ⟨1, x.ideal.one_notMem, .of_forall fun n c hc => smul_eq_zero_of_right _ ((deep i hi n).le hc)⟩
  | succ j ih =>
    have E : X.ShortExact (C.e j).hom (C.p j).hom := .of_on (.of_injective (C.inj j)) (.of_exact (C.exact j)) (.of_null (C.null j))
    obtain ⟨a, na, ha⟩ := deepAt_O hD h hh (g - C.b j) i hi
    replace ha : ∀ᶠ n : ℕ in atTop, ∀ c ∈ ((C.K (j + 1)).H i).deg (g - n • h), X.mapH i (C.e j).hom (a.val • c) = 0 := by
      classical
      filter_upwards [ha] with n ha c hc
      refine (X.congrH i (finsuppLEquivDirectSum X.A X.A (C.ι j))).map_eq_zero_iff.1 (H_sum_eq_zero fun l => ?_)
      rw [congrH_apply, mapH_mapH, mapH_mapH, map_smul]
      exact ha _ ((X.O.H i).mem_of_eq (mapH_mem (N := X.O) (e := -C.b j) (fun _ _ hm => (Submodule.mem_iInf _).1 ((C.e j).map_mem hm) l) hc) (by module))
    cases i with
    | zero => exact ⟨a, na, ha.mono fun _ H c hc => E.injective ((H c hc).trans (map_zero _).symm)⟩
    | succ i =>
      obtain ⟨b, nb, hb⟩ := ih i (by omega)
      obtain ⟨m, hm⟩ := (hh.eventually_generated (-a.deg)).exists
      obtain ⟨t, ht, nt⟩ := hm x
      refine ⟨b * (⟨_, t, ht⟩ * a), x.isPrime.mul_notMem nb (x.isPrime.mul_notMem nt na), ?_⟩
      filter_upwards [ha, (tendsto_sub_atTop_nat m).eventually hb, eventually_ge_atTop m] with n ha hb l c hc
      obtain ⟨n, rfl⟩ := exists_add_of_le l
      obtain ⟨y, hy, e⟩ := E.exists₁ (d := g - n • h) ((Mod.H _ _).smul_mem' ht ((Mod.H _ _).smul_mem a.mem hc) (by module))
        (by rw [map_smul, ha c hc, smul_zero])
      rw [Form.val_mul, Form.val_mul, mul_smul, mul_smul, ← e, ← map_smul, hb y (by simpa using hy), map_zero]

include hx in
theorem cocyclesStablyAnnihilated_free (i j : ℕ) : C.CocyclesStablyAnnihilated x (C.F i) j := .of fun e φ hφ z => by
  obtain ⟨t, nt, ht⟩ := exists_smul_torsion x
  let d : C.F (j + 1) ⟶ X.free fun _ : C.ι j => -C.b j := C.d j
  have E : X.ShortExact (incl _ d.hom.range).hom (C.p j).hom :=
    ⟨fun m h => (Subtype.ext h : m = 0) ▸ zero_mem _, by rintro ⟨_, m, rfl⟩; exact (congrArg (· ∈ _) (C.onto_d m)).mpr (zero_mem _),
      fun m h a ha => (C.exists_pow h a ha).imp fun _ h => ⟨⟨_, h⟩, rfl⟩, null_quotient.1 (C.null j)⟩
  obtain ⟨a, na, ha⟩ : ∃ a : X.Form, a.val ∉ x.ideal ∧
      ∀ᶠ n : ℕ in atTop, ∀ c ∈ ((image d).H D).deg (g - n • h), X.mapH D d.hom.range.subtype c = 0 → a.val • c = 0 := by
    cases D with
    | zero => exact ⟨1, x.ideal.one_notMem, .of_forall fun _ c _ z => smul_eq_zero_of_right _ (E.injective (z.trans (map_zero _).symm))⟩
    | succ D =>
      refine (exists_smul_H hh hD deep j D D.lt_succ_self).imp fun a H => ⟨H.1, H.2.mono fun n H c hc z => ?_⟩
      obtain ⟨y, hy, rfl⟩ := E.exists₁ hc z
      rw [← map_smul, H y hy, map_zero]
  obtain ⟨r, hr⟩ := eventually_atTop.1 ha
  obtain ⟨u, hu⟩ := exists_desc (P := X.free fun _ : C.ι i => e + t.deg + -C.b i)
    ⟨t.val • φ, fun hm => (Submodule.mem_iInf _).2 fun l => X.O.mem_of_eq ((Submodule.mem_iInf _).1
      (smul_mem (L := X.free fun _ : C.ι i => -C.b i) hφ t _ _ hm) l) (add_assoc ..)⟩
    (toImage_surjective d) fun m hm => ht _ _ (C.mem_torsion φ z (C.onto_eq_zero (congrArg Subtype.val hm)))
  obtain ⟨c, nc, H⟩ := exists_extend hh hx hD (C.b j) (e + t.deg + -C.b i) (g - r • h) a na
  obtain ⟨ψ, hψ⟩ := H _ _ d.hom.range u fun n y hy => hr _ (r.le_add_right n) y (Mod.mem_of_eq _ hy (by module))
  exact ⟨_, x.isPrime.mul_notMem nc nt, ψ, fun m =>
    (hψ (toImage d m)).trans ((congrArg (c.val • ·.hom m) hu).trans (mul_smul c.val t.val (φ m)).symm)⟩

end Chain

include hx hD in
theorem exists_stable (hh : X.Polarises h) {g' : X.G} (reg : M.Regular h g') (deep : M.Deep D h g) {B : Finset X.G} (gen : M.spanDeg B = ⊤) :
    ∃ c : X.Form, c.val ∉ x.ideal ∧ c.val ∈ stable X.A M := by
  obtain ⟨C, rfl⟩ := exists_chain hh reg
  obtain ⟨c, nc, n, kills⟩ := exists_kills k x.ideal
  obtain ⟨j, hj⟩ := C.exists_cocyclesStablyAnnihilated nc kills
  obtain ⟨_, _, a, r⟩ := C.regular (j + 1)
  have dies : C.CocyclesStablyAnnihilated x (C.K 1) 0 := Nat.decreasingInduction (motive := fun j _ => C.CocyclesStablyAnnihilated x (C.K (j + 1)) j)
    (fun _ _ H => H.syzygy (C.cocyclesStablyAnnihilated_free hh.ample hx hD deep _ _)) (hj _ _ _ a r) j.zero_le
  obtain ⟨c, nc, ψ, -, hψ⟩ := dies 0 (C.onto 1).hom (fun _ _ hm => by simpa using (C.onto 1).map_mem hm) C.onto_d
  obtain ⟨t, nt, ht⟩ := exists_smul_torsion x
  choose s ns hs using C.near 0 x
  let p := (C.onto 0).hom
  have mem m : (∏ b ∈ B, s b).val • m ∈ p.range := by
    refine (spanDeg_le (S := p.range.comap (LinearMap.lsmul X.A _ _))).2 (fun b hb m hm => ?_) (gen.ge trivial)
    obtain ⟨u, e⟩ := Finset.dvd_prod_of_mem s hb
    rw [Submodule.mem_comap, LinearMap.lsmul_apply, e, mul_comm, Form.val_mul, mul_smul]
    exact Submodule.smul_mem _ _ (hs b m hm trivial)
  let u := c.val • LinearMap.id - (C.into 0).hom ∘ₗ ψ
  let w := p.ker.liftQ (t.val • u) fun m hm => ht _ _ (C.mem_torsion u (fun m => by simp [u, hψ]; exact sub_self _) hm)
  let v := w ∘ₗ p.quotKerEquivRange.symm.toLinearMap
  have key (m : p.range) : p (v m) = t.val • c.val • m.1 := by
    obtain ⟨_, m, rfl⟩ := m
    refine (congrArg (fun y => p (w y)) (p.quotKerEquivRange_symm_apply_image m _)).trans ?_
    change p (t.val • u m) = _
    simp [u, p]
  refine ⟨t * (c * ∏ b ∈ B, s b), x.isPrime.mul_notMem nt (x.isPrime.mul_notMem nc ?_),
    mem_stable (v ∘ₗ (LinearMap.lsmul X.A _ _).codRestrict _ mem) p fun m => (key _).trans (by simp [mul_smul])⟩
  simp [Ideal.IsPrime.prod_mem_iff, ns]

end RamanujanBound.Stable
