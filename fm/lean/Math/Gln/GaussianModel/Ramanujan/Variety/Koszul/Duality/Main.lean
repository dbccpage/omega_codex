import Gln.GaussianModel.Ramanujan.Variety.Koszul.Depth
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.DualisingSheaf
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

namespace RamanujanBound.Variety
open CategoryTheory Filter

variable {k : Type} [Field k] {X : Variety k} {M N P : X.Mod} {h : X.G} {D : ℕ} {x : X.Point}

def Mod.DeepAt (M : X.Mod) (D : ℕ) (x : X.Point) : Prop := ∀ h, X.Ample h → ∀ g, ∀ i < D,
  ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ᶠ n : ℕ in atTop, ∀ c ∈ (M.H i).deg (g - n • h), s.val • c = 0

variable [X.Projective]

theorem Coherent.deepAt_iff (hM : X.Coherent M) : M.DeepAt D x ↔ ∀ i < D, Subsingleton (M.DualAt i x) := by
  refine ⟨fun H i hi => notMem_supp_iff_stalk.1 (Mod.notMem_supp_of_deg _ fun d f hf => ?_), fun H h hh g i hi => Duality.exists_form hM (H i hi) hh g⟩
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨s, hs, z⟩ := H h hh 0 i hi
  obtain ⟨n, z, a, ha, hx⟩ := (z.and (hh x (-d - s.deg))).exists
  exact ⟨a * s.val, x.isPrime.mul_notMem hx hs, Mod.Functional.ext_deg (h := 0 - n • h) ((M.dualCohomology i).smul_mem (X.mul_mem ha s.mem rfl) hf)
    (zero_mem _) (by abel) fun c hc => by rw [Mod.Functional.lin_smul, mul_smul, z c hc]; simp⟩

theorem Coherent.deepAt_of_notMem (hM : X.Coherent M) (hx : x ∉ X.supp M) : M.DeepAt D x := hM.deepAt_iff.2 fun i _ => hM.subsingleton_dualAt hx i

theorem Coherent.exists_deep (hM : X.Coherent M) (hh : X.Ample h) (hx : ∀ x ∈ X.supp M, IsMax x → M.DeepAt D x) (g : X.G) :
    ∃ r : ℕ, M.Deep D h (g - r • h) := by
  let J (i r : ℕ) : Ideal X.A := ⨅ n ≥ r, (⊥ : Submodule X.A (M.H i)).colon ((M.H i).deg (g - n • h))
  have mem {i r a} : a ∈ J i r ↔ ∀ n ≥ r, ∀ c ∈ (M.H i).deg (g - n • h), a • c = 0 := by simp [J, Submodule.mem_colon]
  have H (i : Fin D) : ∀ᶠ r in atTop, X.irr ≤ (J i r).radical := by
    obtain ⟨_, s, hs, z⟩ := exists_forms_of_closed isClosed_univ (P := fun s : X.Form => ∀ᶠ r in atTop, s.val ∈ J i r) fun x _ => by
      obtain ⟨y, l, hy⟩ := x.exists_isMax
      obtain ⟨s, hs, z⟩ := (em _).elim (hx y · hy) hM.deepAt_of_notMem h hh g i i.2
      exact ⟨s, fun m => hs (l m), (eventually_forall_ge_atTop.2 z).mono fun _ => mem.2⟩
    exact (eventually_all.2 hs).mono fun r m => ((irr_le_radical_span s).2 (z · trivial)).trans <|
      Ideal.radical_mono (Ideal.span_le.2 (Set.range_subset_iff.2 m))
  obtain ⟨r, H⟩ := (eventually_all.2 H).exists
  obtain ⟨l, d⟩ := Mod.exists_deep_of_smul hh (Finset.univ.inf fun i : Fin D => J i r)
    ((Finset.le_inf fun i _ => H i).trans (map_finset_inf Ideal.radicalInfTopHom ..).ge) D (g - r • h)
  refine ⟨r + l, ?_⟩
  rw [add_smul, ← sub_sub]
  exact d M fun i hi n c hc a ha => mem.1 (Submodule.mem_finsetInf.1 ha ⟨i, hi⟩ (Finset.mem_univ _)) (r + n) (r.le_add_right n) c <| by
    rwa [add_smul, ← sub_sub]

theorem Duality.cuts_modIdeal (hM : X.Coherent M) {s : List X.Form} {I : Ideal X.A} [X.Homog I] (hI : I = .ofList (s.map Form.val))
    (h : RingTheory.Sequence.IsWeaklyRegular (x.Stalk M) (s.map Form.val)) : Cuts M (M.modIdeal I) x s :=
  ⟨hM, h, _, (M.toQuot _).shifts, Submodule.mkQ_surjective _, fun _ ht => (Submodule.mkQ_surjective _).forall.2 fun _ =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul (hI ▸ Ideal.subset_span (List.mem_map_of_mem ht)) trivial),
    fun m z => ⟨1, x.ideal.one_notMem, by rw [one_smul, ← hI]; exact (Submodule.Quotient.mk_eq_zero _).1 z⟩⟩

theorem Coherent.deepAt_of_regular (hM : X.Coherent M) (s : List X.Form) (mem : ∀ t ∈ s, t.val ∈ x.ideal)
    (h : RingTheory.Sequence.IsWeaklyRegular (x.Stalk M) (s.map Form.val)) : M.DeepAt s.length x :=
  have : X.Homog (.ofList (s.map Form.val)) := X.homog_span (List.forall_mem_map.2 fun t _ => ⟨_, t.mem⟩)
  hM.deepAt_iff.2 ((Duality.cuts_modIdeal hM rfl h).below mem)

theorem deepAt_O [IsRegularLocalRing x.Ring] (h : ringKrullDim x.Ring = D) : X.O.DeepAt D x := by
  obtain ⟨s, rfl, E, C⟩ := Duality.exists_cuts h
  exact C.coherent.deepAt_iff.2 (C.below E.mem)

theorem Coherent.deepAt_of_flat (hM : X.Coherent M) [Module.Flat x.Ring (x.Stalk M)] (h : X.O.DeepAt D x) : M.DeepAt D x := by
  obtain ⟨S, _, fg, null⟩ := hM.exists_homog
  have := Module.Finite.iff_fg.2 fg
  have iso {T} : X.IsoOn T (M.incl S).hom := isoOn_subtype.2 (by simp [null.supp_eq])
  obtain ⟨s, hs, ⟨F⟩⟩ := (iso.flatOn_iff.2 (show X.FlatOn {x} M by rintro _ rfl; assumption)).exists_frame rfl
  intro e he g i hi
  choose t ht z using fun j => h e he (g + (s.deg - F.deg j)) i hi
  refine ⟨(∏ j, t j) * s, x.isPrime.mul_notMem (by simpa [Ideal.IsPrime.prod_mem_iff]) hs, (eventually_all.2 z).mono fun n z c hc => ?_⟩
  obtain ⟨c, mem, rfl⟩ := Mod.exists_preimage (Mod.mapH (M.incl S) i) hc ((Mod.mapH_bijective iso i).2 c)
  have sum : LinearMap.lsmul X.A S s.val = ∑ j, .toSpanSingleton X.A S (F.vec j) ∘ₗ F.coord j := LinearMap.ext fun m => by simp [F.sum_coord]
  rw [← map_smul, Form.val_mul, mul_smul, ← mapH_lsmul s.val, sum, mapH_sum, LinearMap.sum_apply, Finset.smul_sum, Finset.sum_eq_zero, map_zero]
  intro j hj
  rw [← mapH_mapH, ← map_smul, Form.val_prod, ← Finset.prod_erase_mul _ _ hj, mul_smul,
    z j _ (sub_add_eq_add_sub g _ _ ▸ Mod.mapH_mem (F.coord_mem j) mem), smul_zero, map_zero]

theorem Coherent.deepAt_modIdeal (hM : X.Coherent M) (s : List X.Form) {I : Ideal X.A} [X.Homog I] (hI : I = .ofList (s.map Form.val))
    (h : RingTheory.Sequence.IsWeaklyRegular (x.Stalk M) (s.map Form.val)) (d : M.DeepAt (D + s.length) x) : (M.modIdeal I).DeepAt D x :=
  (deepAt_iff (M := M.modIdeal I) (hM.quot _)).2 ((Duality.cuts_modIdeal hM hI h).lower (hM.deepAt_iff.1 d))

end RamanujanBound.Variety
