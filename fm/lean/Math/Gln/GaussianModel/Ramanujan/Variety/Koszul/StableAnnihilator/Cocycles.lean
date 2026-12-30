import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalCohomologyShift
import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.ExactUpToTorsion
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

noncomputable section

namespace RamanujanBound.Stable
open CategoryTheory Function Variety Variety.Mod

variable {k : Type} [CommRing k] {X : Variety k} {L M N : X.Mod} {g h e : X.G} {ι : Type} {x : X.Point} {i j : ℕ}

theorem exists_part (ψ : M →ₗ[X.A] L) (e : X.G) : ∃ φ ∈ M.homDeg L e, ∀ g, ∀ m ∈ M.deg g, φ m = L.proj (g + e) (ψ m) := by
  let u : M ⟶ L.twist e := homOfParts (fun g => .mk' (fun m => ⟨L.proj (g + e) (ψ m), L.proj_mem ..⟩) (by simp))
    fun g h a ha m => by simp [add_assoc, L.proj_add_smul ha]
  exact ⟨u.hom, fun _ _ => u.map_mem, fun _ _ hm => homOfParts_apply _ _ hm⟩

theorem exists_part_lift (f : N ⟶ L) {φ : M →ₗ[X.A] L} (hφ : φ ∈ M.homDeg L e) (ψ : M →ₗ[X.A] N) (h : ∀ m, f (ψ m) = φ m) :
    ∃ ψ ∈ M.homDeg N e, ∀ m, f (ψ m) = φ m :=
  have ⟨u, hu, eu⟩ := exists_part ψ e
  ⟨u, hu, M.induction (fun g m hm => by rw [eu g m hm, ← proj_hom, h, L.proj_of_mem (hφ g m hm)]) (by simp +contextual)⟩

theorem exists_lift [Module.Projective X.A M] (f : N ⟶ L) {φ : M →ₗ[X.A] L} (hφ : φ ∈ M.homDeg L e) (h : ∀ m, φ m ∈ f.hom.range) :
    ∃ ψ ∈ M.homDeg N e, ∀ m, f (ψ m) = φ m :=
  have ⟨ψ, eψ⟩ := Module.projective_lifting_property _ (φ.codRestrict _ h) f.hom.surjective_rangeRestrict
  exists_part_lift f hφ ψ fun m => congr(($eψ m).1)

theorem smul_mem {φ : M →ₗ[X.A] L} (hφ : φ ∈ M.homDeg L e) (c : X.Form) : c.val • φ ∈ M.homDeg L (e + c.deg) :=
  fun g m hm => L.smul_mem' c.mem (hφ g m hm) (by module)

def Near (x : X.Point) (L : X.Mod) (S T : Submodule X.A L) : Prop := ∀ a, ∃ c : X.Form, c.val ∉ x.ideal ∧ ∀ m ∈ L.deg a, m ∈ S → c.val • m ∈ T

theorem near_of_ray {S T : Submodule X.A L} (hh : X.Ample h) (H : ∀ n : ℕ, ∀ m ∈ L.deg (g + n • h), m ∈ S → m ∈ T) : Near x L S T := fun a =>
  have ⟨n, hn⟩ := (hh.eventually_generated (g - a)).exists
  have ⟨t, ht, nx⟩ := hn x
  ⟨⟨_, t, ht⟩, nx, fun _ hm hS => H n _ (L.smul_mem' ht hm (by module)) (S.smul_mem t hS)⟩

theorem Near.apply {S T : Submodule X.A L} (H : Near x L S T) {φ} (hφ : φ ∈ (X.free fun _ : ι => g).homDeg L e) (h : ∀ m, φ m ∈ S) :
    ∃ c : X.Form, c.val ∉ x.ideal ∧ ∀ m, c.val • φ m ∈ T := (H (-g + e)).imp fun c ⟨nx, H⟩ => ⟨nx, fun m => by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | single i a =>
    rw [← Finsupp.smul_single_one, map_smul, smul_comm]
    refine T.smul_mem _ (H _ (hφ _ _ ((Submodule.mem_iInf _).2 fun j => ?_)) (h _))
    obtain rfl | n := eq_or_ne i j <;> simp [X.one_mem, *]⟩

variable (X) in
structure Chain where
  K : ℕ → X.Mod
  ι : ℕ → Type
  b : ℕ → X.G
  p (i : ℕ) : X.free (fun _ : ι i => -b i) ⟶ K i
  e (i : ℕ) : K (i + 1) ⟶ X.free fun _ : ι i => -b i
  inj (i : ℕ) : Injective (e i).hom
  exact (i : ℕ) : Function.Exact (e i).hom (p i).hom
  null (i : ℕ) : X.Null (K i ⧸ (p i).hom.range)
  near (i : ℕ) (x : X.Point) : Near x (K i) ⊤ (p i).hom.range
  regular (i : ℕ) : ∃ h g, X.Ample h ∧ (K i).Regular h g

theorem exists_chain [X.Projective] (hh : X.Polarises h) (r : M.Regular h g) : ∃ C : Chain X, C.K 0 = M := by
  obtain ⟨m, hg, hm⟩ := (hh.ample.generated.and (Filter.eventually_ne_atTop 0)).exists
  replace hh := hh.nsmul hm
  replace r := r.nsmul m
  generalize m • h = h at *
  choose a a' H using fun g => (eventually_cover hh hg g).exists
  let T : ℕ → Σ' (M : X.Mod) (g : X.G), M.Regular h g := Nat.rec ⟨M, g, r⟩ fun _ t => ⟨_, _, (H _ _ t.2.2).2.2⟩
  have H i := H _ _ (T i).2.2
  exact ⟨⟨fun i => (T i).1, _, _, fun i => (T i).1.coverDeg ((T i).2.1 + a (T i).2.1 • h), fun i => ⟨Submodule.subtype _, id⟩,
    fun _ => Subtype.val_injective, fun _ => LinearMap.exact_subtype_ker_map _, fun i => by rw [range_coverDeg]; exact (H i).1,
    fun i _ => near_of_ray (g := (T i).2.1 + a (T i).2.1 • h) hh.ample fun n m hm _ =>
      range_coverDeg.ge ((H i).2.1 _ (Nat.le_add_right _ n) m (Mod.mem_of_eq _ hm (by module))), fun i => ⟨_, _, hh.ample, (T i).2.2⟩⟩, rfl⟩

namespace Chain
variable (C : Chain X)

def F (i : ℕ) : X.Mod := X.free fun _ : C.ι i => -C.b i
def onto (i : ℕ) : C.F i ⟶ C.K i := C.p i
def into (i : ℕ) : C.K (i + 1) ⟶ C.F i := C.e i
def d (i : ℕ) : C.F (i + 1) ⟶ C.F i := C.onto (i + 1) ≫ C.into i

instance : Module.Projective X.A (C.F i) := inferInstanceAs (Module.Projective X.A (_ →₀ X.A))

@[simp] theorem onto_into (m) : C.onto i (C.into i m) = 0 := (C.exact i).apply_apply_eq_zero m
@[simp] theorem onto_d (m) : C.onto i (C.d i m) = 0 := C.onto_into _
@[simp] theorem d_d (m) : C.d i (C.d (i + 1) m) = 0 := (congrArg (C.into i).hom (C.onto_d m)).trans (map_zero _)

theorem onto_eq_zero {m} (h : C.d i m = 0) : C.onto (i + 1) m = 0 := C.inj i (h.trans (map_zero _).symm)

theorem exists_pow {m} (h : C.onto i m = 0) : ∀ a ∈ X.irr, ∃ n : ℕ, a ^ n • m ∈ (C.d i).hom.range := fun a ha => by
  obtain ⟨m, rfl⟩ := (C.exact i m).1 h
  obtain ⟨n, v, e⟩ := null_quotient.1 (C.null _) m a ha
  exact ⟨n, v, (congrArg (C.into i).hom e).trans (map_smul ..)⟩

theorem mem_torsion (φ : C.F i →ₗ[X.A] L) (z : ∀ m, φ (C.d i m) = 0) {m} (h : C.onto i m = 0) : φ m ∈ X.torsion L := fun a ha =>
  (C.exists_pow h a ha).imp fun _ ⟨_, e⟩ => by rw [← map_smul, ← e, z]

def CocyclesStablyAnnihilated (x : X.Point) (L : X.Mod) (j : ℕ) : Prop := ∀ e, ∀ φ ∈ (C.F (j + 1)).homDeg L e, (∀ m, φ (C.d (j + 1) m) = 0) →
  ∃ c : X.Form, c.val ∉ x.ideal ∧ ∃ ψ ∈ (C.F j).homDeg L (e + c.deg), ∀ m, ψ (C.d j m) = c.val • φ m

variable {C}

theorem CocyclesStablyAnnihilated.of (H : ∀ e, ∀ φ ∈ (C.F (j + 1)).homDeg L e, (∀ m, φ (C.d (j + 1) m) = 0) →
    ∃ c ∉ x.ideal, ∃ ψ : C.F j →ₗ[X.A] L, ∀ m, ψ (C.d j m) = c • φ m) : C.CocyclesStablyAnnihilated x L j := fun e φ hφ z => by
  obtain ⟨c, nx, ψ, h⟩ := H e φ hφ z
  obtain ⟨a, ha⟩ := not_forall.1 (mt X.O.mem_of_proj_mem nx)
  obtain ⟨u, hu, eq⟩ := exists_part ψ (e + a)
  refine ⟨⟨a, _, X.O.proj_mem a c⟩, ha, u, hu, Mod.induction _ (fun g m hm => ?_) (by simp +contextual)⟩
  rw [eq g _ ((C.d j).map_mem hm), h, L.proj_smul_right (hφ g m hm), ← add_assoc, add_sub_cancel_left]

theorem CocyclesStablyAnnihilated.syzygy (hK : C.CocyclesStablyAnnihilated x (C.K (i + 1)) (j + 1)) (hF : C.CocyclesStablyAnnihilated x (C.F i) j) : C.CocyclesStablyAnnihilated x (C.K i) j := .of fun e φ hφ z => by
  obtain ⟨c₁, n₁, h₁⟩ := (C.near i x).apply hφ fun _ => trivial
  obtain ⟨u, hu, eu⟩ := exists_lift (C.onto i) (smul_mem hφ c₁) h₁
  obtain ⟨v, hv, ev⟩ := exists_lift (C.into i) (φ := u ∘ₗ (C.d _).hom) (fun g m hm => hu g _ ((C.d _).map_mem hm)) fun m =>
    (C.exact i _).1 ((eu _).trans (by simp [z]))
  obtain ⟨c₂, n₂, ψ, hψ, eψ⟩ := hK _ v hv fun m => (show Injective (C.into i).hom from C.inj i) (by simp [ev])
  obtain ⟨c₃, n₃, χ, -, eχ⟩ := hF _ (c₂.val • u - (C.into i).hom ∘ₗ ψ) (sub_mem (smul_mem hu c₂) fun g m hm => (C.into i).map_mem (hψ g m hm))
    (by simp [eψ, ev])
  exact ⟨_, x.isPrime.mul_notMem n₃ (x.isPrime.mul_notMem n₂ n₁), (C.onto i).hom ∘ₗ χ, by simp [eχ, eu, mul_smul]⟩

theorem CocyclesStablyAnnihilated.dies_of_cosyzygy (f : L ⟶ M) (q : M ⟶ N) (ex : Function.Exact f.hom q.hom) (hq : Surjective q.hom) (near : Near x L f.hom.ker ⊥)
    (hM : C.CocyclesStablyAnnihilated x M (j + 1)) (hN : C.CocyclesStablyAnnihilated x N j) : C.CocyclesStablyAnnihilated x L (j + 1) := .of fun e φ hφ z => by
  obtain ⟨c₁, n₁, ψ, hψ, eψ⟩ := hM e (f.hom ∘ₗ φ) (fun g m hm => f.map_mem (hφ g m hm)) (by simp [z])
  obtain ⟨c₂, n₂, χ, hχ, eχ⟩ := hN _ (q.hom ∘ₗ ψ) (fun g m hm => q.map_mem (hψ g m hm)) (by simp [eψ, ex.apply_apply_eq_zero])
  obtain ⟨u, hu, eu⟩ := exists_lift q hχ fun _ => hq _
  obtain ⟨v, hv, ev⟩ := exists_lift f (φ := c₂.val • ψ - u ∘ₗ (C.d _).hom) (sub_mem (smul_mem hψ c₂) fun g m hm => hu g _ ((C.d _).map_mem hm))
    fun m => (ex _).1 (by simp [eu, eχ])
  obtain ⟨c₃, n₃, h₃⟩ : ∃ c : X.Form, c.val ∉ x.ideal ∧ ∀ m, c.val • (v (C.d _ m) - c₂.val • c₁.val • φ m) = 0 :=
    near.apply (show v ∘ₗ (C.d _).hom - c₂.val • c₁.val • φ ∈ (C.F _).homDeg L _ from
      sub_mem (fun g m hm => hv g _ ((C.d _).map_mem hm)) (smul_mem (smul_mem hφ c₁) c₂))
      (show ∀ m, f (v (C.d _ m) - c₂.val • c₁.val • φ m) = 0 by simp [ev, eψ])
  exact ⟨_, x.isPrime.mul_notMem n₃ (x.isPrime.mul_notMem n₂ n₁), c₃.val • v, by simpa [mul_smul, smul_sub, sub_eq_zero] using h₃⟩

theorem exists_cocyclesStablyAnnihilated {c : X.A} {n : ℕ} (nx : c ∉ x.ideal) (kills : ∀ M, Kills c n M) :
    ∃ j, ∀ (L : X.Mod) h g, X.Ample h → L.Regular h g → C.CocyclesStablyAnnihilated x L j := by
  obtain ⟨r, t, ht⟩ := exists_forms X.irr_fg
  have mem j : (t j).val ∈ X.irr := ht ▸ Ideal.subset_span ⟨j, rfl⟩
  have shift (L : X.Mod) : ∃ (M : X.Mod) (f : L ⟶ M), f.hom.ker ≤ X.torsion L ∧ (∀ i, Perp M X.irr i) ∧
      ∀ j g, L.GoodFrom (j + 1) g → (coker f).GoodFrom j g := by
    have bij j : Bijective fun m : L.away (t j) => (t j).val • m :=
      (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap _ L) ⟨_, Submonoid.mem_powers (t j).val⟩)
    let f := piLift fun j => L.toAway (t j)
    have le : f.hom.ker ≤ X.torsion L := fun m hm => mem_torsion_iff_radical.2 <| ht ▸ Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => by
      obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers (t j).val) (LocalizedModule.mkLinearMap _ L)).1 (congrFun hm j)
      exact ⟨n, e⟩
    exact ⟨_, f, le, fun i => perp_pi fun j => perp_of_bijective (mem j) (bij j) i, fun j g h => h.coker (f := f) (f' := toQuot _ _)
      (good_pi.2 fun j => good_of_chart (Ideal.le_radical (mem j)) (bij j)) (.of_null le) f.hom.exact_map_mkQ_range (Submodule.mkQ_surjective _)⟩
  have perp i (L : X.Mod) (H : ∀ g, L.Good g) : Perp L X.irr i := by
    induction i using Nat.strong_induction_on generalizing L with | _ i ih =>
    obtain ⟨M, f, le, p, s⟩ := shift L
    exact .of_injective ((injective_iff f).2 fun g m hm z => (H g).eq_zero hm (le z)) (p i) fun j _ =>
      ih j (by omega) (coker f) fun g => (s 0 g (H g).from).good
  have dies {L : X.Mod} (p : ∀ i, Perp L X.irr i) j : C.CocyclesStablyAnnihilated x L (n + j) := .of fun _ φ _ z => ⟨c, nx,
    exists_comp_eq_smul kills p (F := fun j => C.F j) (fun j => (C.d j).hom) (fun _ => C.d_d) (fun _ _ h => C.exists_pow (C.onto_eq_zero h))
      (n.le_add_right j) φ z⟩
  obtain ⟨j, hj⟩ := exists_goodFrom X
  refine ⟨n + j, fun L h g hh reg => ?_⟩
  replace hj := hj L
  induction j generalizing L with
  | zero => exact dies (perp · L fun g => (hj g).good) 0
  | succ j ih =>
    obtain ⟨M, f, le, p, s⟩ := shift L
    exact .dies_of_cosyzygy f (M.toQuot f.hom.range) f.hom.exact_map_mkQ_range (Submodule.mkQ_surjective _)
      (near_of_ray hh fun n _ hm z => (reg n).eq_zero hm (le z)) (dies p (j + 1)) (ih _ (fun n => (s 0 _ (reg n).from).good) fun g => s j g (hj g))

end Chain
end RamanujanBound.Stable
