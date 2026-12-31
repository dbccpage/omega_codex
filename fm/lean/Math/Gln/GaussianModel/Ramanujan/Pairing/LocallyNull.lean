import Gln.GaussianModel.Ramanujan.Pairing.TotalModule
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Function

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {u v : B}

section
variable (R) (T : Type) [AddCommGroup T] [Module R T] [Module B T] [SMulCommClass B R T]

def tors (u : B) : Submodule R T where
  carrier := {m | ∃ n : ℕ, u ^ n • m = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by
    rw [smul_add, pow_add, mul_smul _ _ (_ : T), ← mul_smul, pow_mul_comm, mul_smul, a, pow_mul_comm, mul_smul, b]; simp⟩
  smul_mem' r _ h := h.imp fun _ e => by rw [smul_comm, e, smul_zero]

def Faint [BigLength R] (u : B) : Prop := moduleLength R (T ⧸ tors R T u) = 0

variable {R T} [BigLength R] {T' T'' : Type} [AddCommGroup T'] [Module R T'] [Module B T'] [SMulCommClass B R T'] [AddCommGroup T'']
  [Module R T''] [Module B T''] [SMulCommClass B R T'']

theorem moduleLength_quotient_le_of_ker {T W : Type} [AddCommGroup T] [Module R T] [AddCommGroup W] [Module R W] {A : Submodule R T} (f : T →ₗ[R] W)
    (h : ∀ m, f m = 0 → m ∈ A) : moduleLength R (T ⧸ A) ≤ moduleLength R W :=
  (moduleLength_le_of_surjective _ (Submodule.factor_surjective (p := f.ker) h)).trans ((moduleLength_congr f.quotKerEquivRange).trans_le (moduleLength_submodule_le _))

theorem Faint.of_ker {W : Type} [AddCommGroup W] [Module R W] (f : T →ₗ[R] W) (z : moduleLength R W = 0) (h : ∀ m, f m = 0 → ∃ n : ℕ, u ^ n • m = 0) :
    Faint R T u := nonpos_iff_eq_zero.1 ((moduleLength_quotient_le_of_ker f h).trans z.le)

theorem Faint.of_torsion (h : ∀ m : T, ∃ n : ℕ, u ^ n • m = 0) : Faint R T u := .of_ker (W := Unit) 0 (by simp) fun m _ => h m

theorem Faint.of_maps {ι : Type} [Countable ι] {s : ι → B} (z : ∀ i, Faint R T' (s i)) (f : ι → T →ₗ[R] T')
    (h : ∀ m, (∀ i, ∃ n : ℕ, s i ^ n • f i m = 0) → ∃ n : ℕ, u ^ n • m = 0) : Faint R T u :=
  .of_ker (.pi fun i => (tors R T' (s i)).mkQ ∘ₗ f i) (nonpos_iff_eq_zero.1 ((moduleLength_pi_le _).trans (ENNReal.tsum_eq_zero.2 z).le))
    fun m e => h m fun i => (Submodule.Quotient.mk_eq_zero (tors R T' (s i))).1 (congrFun e i)

theorem Faint.of_exact (f : T' →ₗ[R] T) (g : T →ₗ[R] T'') (hf : ∀ (b : B) m, f (b • m) = b • f m) (hg : ∀ (b : B) m, g (b • m) = b • g m)
    (e : ∀ m, g m = 0 → m ∈ f.range) (a : Faint R T' u) (b : Faint R T'' u) : Faint R T u := by
  let f' := (tors R T' u).mapQ (tors R T u) f fun _ h => h.imp fun _ z => by rw [← hf, z, map_zero]
  let g' := (tors R T u).mapQ (tors R T'' u) g fun _ h => h.imp fun _ z => by rw [← hg, z, map_zero]
  let p (n : ℕ) := (tors R T u).mapQ (tors R T u) (DistribSMul.toLinearMap R T (u ^ n)) fun m h => h.imp fun _ z => by
    change _ • u ^ n • m = 0
    rw [← mul_smul, pow_mul_comm, mul_smul, z, smul_zero]
  have inj n : Injective (p n) := (injective_iff_map_eq_zero _).2 <| (Submodule.mkQ_surjective _).forall.2 fun m z =>
    let ⟨i, z⟩ := (Submodule.Quotient.mk_eq_zero (tors R T u)).1 z
    (Submodule.Quotient.mk_eq_zero _).2 ⟨i + n, by rw [pow_add, mul_smul]; exact z⟩
  have le : g'.ker ≤ ⨆ n, f'.range.comap (p n) := (Submodule.mkQ_surjective _).forall.2 fun m z => by
    obtain ⟨n, z⟩ := (Submodule.Quotient.mk_eq_zero (tors R T'' u)).1 z
    obtain ⟨m', z⟩ := e _ ((hg ..).trans z)
    exact Submodule.mem_iSup_of_mem n ⟨Submodule.mkQ _ m', congrArg (Submodule.mkQ _) z⟩
  have z n : moduleLength R (f'.range.comap (p n)) = 0 := nonpos_iff_eq_zero.1 <|
    (moduleLength_le_of_injective ((p n).submoduleComap f'.range) fun _ _ h => Subtype.ext (inj n congr($h.1))).trans ((moduleLength_range_le f').trans a.le)
  rw [Faint, moduleLength_eq_ker_add_range g', ← nonpos_iff_eq_zero]
  grw [moduleLength_mono le, moduleLength_iSup_le, moduleLength_submodule_le g'.range, b.le]
  simp [z]

theorem exists_pow_smul_of_mem {S : Set B} (c : ∀ s ∈ S, ∀ b, Commute s b) {n : ℕ} (h : u ^ n ∈ Ideal.span S) {m : T}
    (k : ∀ s ∈ S, ∃ i : ℕ, s ^ i • m = 0) : ∃ i : ℕ, u ^ i • m = 0 := by
  classical
  obtain ⟨t, l, h⟩ := Submodule.mem_span_finite_of_mem_span h
  suffices ∃ i : ℕ, (u ^ n) ^ i • m = 0 from let ⟨i, e⟩ := this; ⟨n * i, by rwa [pow_mul]⟩
  let J : Ideal B := (Submodule.span B {m}).annihilator
  suffices IsNilpotent (Ideal.Quotient.mk J (u ^ n)) from this.imp fun i e =>
    Submodule.mem_annihilator.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow ..).trans e)) _ (Submodule.mem_span_singleton_self m)
  replace k : ∀ s ∈ t, IsNilpotent (Ideal.Quotient.mk J s) := fun s hs => (k s (l hs)).imp fun i e => by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_annihilator]
    simp only [Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun b => by rw [← mul_smul, (c s (l hs) b).pow_left i, mul_smul, e, smul_zero]
  generalize u ^ n = w at h
  induction t using Finset.induction_on generalizing w with
  | empty => exact ⟨1, by simp_all⟩
  | insert s t _ ih =>
    rw [Finset.coe_insert] at h l
    obtain ⟨b, w, h', rfl⟩ := Submodule.mem_span_insert.1 h
    obtain ⟨i, e⟩ := ih ((Set.subset_insert ..).trans l) (fun s hs => k s (by simp [hs])) w h'
    replace c := c s (l (.inl rfl))
    obtain ⟨d, hd⟩ : ∃ d, (b • s + w) ^ i = d * s + w ^ i := by
      clear e
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨d, e⟩ := ih
        exact ⟨d * (b * s + w) + w ^ i * b, by rw [pow_succ, e, add_mul, mul_assoc, c, smul_eq_mul, pow_succ]; noncomm_ring⟩
    refine .of_pow (m := i) ?_
    rw [← map_pow, hd, map_add, map_pow, e, add_zero, map_mul]
    exact ((c d).symm.map _).isNilpotent_mul_left (k s (by simp))

theorem Faint.of_mem {S : Set B} (c : ∀ s ∈ S, ∀ b, Commute s b) (z : ∀ s ∈ S, Faint R T s) {n : ℕ} (h : u ^ n ∈ Ideal.span S) : Faint R T u :=
  let ⟨t, l, h⟩ := Submodule.mem_span_finite_of_mem_span h
  .of_maps (ι := t) (fun s => z _ (l s.2)) (fun _ => .id) fun _ k => exists_pow_smul_of_mem (fun s m => c s (l m)) h fun s m => k ⟨s, m⟩

end

variable {M N : GrMod 𝒜 (ModuleCat.{0} R)}

namespace Tot

theorem map_eq (f : M ⟶ N) : map f = DirectSum.lmap fun a => (f.app a).hom :=
  hom_ext fun a m => (map_of f m).trans (DirectSum.lmap_lof (fun a => (f.app a).hom) a m).symm

theorem map_injective (f : M ⟶ N) [Mono f] : Injective (map f) :=
  map_eq f ▸ (DirectSum.lmap_injective _).2 fun a => (ModuleCat.mono_iff_injective (f.app a)).1 inferInstance

theorem map_surjective (f : M ⟶ N) [Epi f] : Surjective (map f) :=
  map_eq f ▸ (DirectSum.lmap_surjective _).2 fun a => (ModuleCat.epi_iff_surjective (f.app a)).1 inferInstance

theorem map_exact {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : S.Exact) : (map S.g).ker = (map S.f).range := by
  rw [map_eq, map_eq]
  refine (DirectSum.ker_lmap _).trans (.trans ?_ (DirectSum.range_lmap _).symm)
  congr 2
  exact funext fun a => ((GrMod.exact_iff S).1 h a).moduleCat_range_eq_ker.symm

end Tot

variable [BigLength R]

variable (𝒜 R) in
def faint (u : B) : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M => Faint R (Tot M) u

open ZeroObject in
instance : (faint 𝒜 R u).IsSerreClass :=
  have ex {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : S.Exact) : faint 𝒜 R u S.X₁ → faint 𝒜 R u S.X₃ → faint 𝒜 R u S.X₂ :=
    Faint.of_exact _ _ (Tot.map_smul S.f) (Tot.map_smul S.g) (Tot.map_exact h).le
  have z : faint 𝒜 R u 0 := Faint.of_torsion fun m => ⟨0, by
    induction m using Tot.induction with
    | add _ _ a b => rw [smul_add, a, b, add_zero]
    | of a m => simpa using (ModuleCat.subsingleton_of_isZero (GrMod.isZero_iff.1 (isZero_zero _) a)).elim m 0⟩
  { exists_zero := ⟨_, isZero_zero _, z⟩
    prop_of_mono f _ := ex (S := .mk (X₁ := 0) 0 f zero_comp) ((ShortComplex.exact_iff_mono _ rfl).2 ‹_›) z
    prop_of_epi f _ h := ex (S := .mk (X₃ := 0) f 0 comp_zero) ((ShortComplex.exact_iff_epi _ rfl).2 ‹_›) h z
    prop_X₂_of_shortExact h := ex h.exact }

end RamanujanBound.Pairing
