import Gln.GaussianModel.Varieties.Fibre.LargePlace.ExactDirectImage
import Gln.GaussianModel.Cohomology.Classes.BaseChange.FiniteCoefficients

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent TensorProduct
open scoped CategoryTheory
open Jets (rlen)

variable {R K Λ : Type} [Ring R] [Algebra Qbar R] [Norm R] [Neumann R] [Ring K] [Algebra Qbar K] [Norm K] [Neumann K] [Ring Λ] [Algebra Qbar Λ] [Norm Λ] [Neumann Λ]
  {S : Blocks} {Z : Variety Qbar} [e' : Embedded Z S] (P : Pairing Qbar R K Λ)

section
variable {E F G : Z.Rep R} (N : Z.Rep K)

theorem isoOn_of_chi (u : E ⟶ F) (onto : Z.SurjOn .univ u.hom) (a : E.IsSheaf) (b : F.IsSheaf) (h : ∀ᶠ n : ℕ in atTop, E.chi (n • e'.unit 1) = F.chi (n • e'.unit 1)) :
    Z.IsoOn .univ u.hom := by
  have s := Rep.Short.of_on (Rep.fromKer u) u (.of_injective Subtype.val_injective) (.of_exact u.hom.exact_subtype_ker_map) onto
  have k := s.isSheaf₁ a b
  have ample := (e'.polarises (u := 1) fun _ => one_pos).ample
  refine .mk (Mod.injOn_of_deg u.mod fun x _ g m hm z => ?_) onto
  obtain ⟨n, eq, fine, f, hf, nf⟩ := (h.and ((k.eventually ample 0).and (ample x (-g)))).exists
  replace fine : (Rep.ker u).Fine (n • e'.unit 1) := by simpa using fine 0
  have := k.finite 0; have := k.projective 0
  have : Subsingleton (((Rep.ker u).H 0).Part (n • e'.unit 1)) := (realDim_eq_zero_iff (R := R)).1 <| fine.chi.symm.trans <| by
    simpa [ClassSpace.twist_cl, ClassSpace.chi_cl (a.twist _), ClassSpace.chi_cl (b.twist _), ClassSpace.chi_cl (k.twist _), Rep.chi_twist, eq] using congr(ClassSpace.chi (ClassSpace.twist (n • e'.unit 1) $(s.cl k b)))
  obtain ⟨t, nt, z⟩ := mem_torsion_iff_forms.1 (toH_eq_zero.1 congr(($(Subsingleton.elim ((Rep.ker u).toH.part _
    ⟨f • ⟨m, z⟩, (E.smul_mem' hf hm : _ ∈ E.deg (n • e'.unit 1))⟩) 0)).val)) x
  exact ⟨_, x.isPrime.mul_notMem nt nf, (mul_smul ..).trans congr(($z).1)⟩

theorem exists_productMap (u : E ⟶ F) : ∃ f : P.product E N ⟶ P.product F N, ∀ z, f (P.toProduct E N z) = P.toProduct F N (u.hom.rTensor N z) :=
  (P.isMap_product E N).exists_hom (P.isMap_product F N) (Rep.outerMap u (𝟙 N))

def productMap (u : E ⟶ F) : P.product E N ⟶ P.product F N := (exists_productMap P N u).choose

theorem productMap_apply (u : E ⟶ F) (m n) : productMap P N u (P.toProduct E N (m ⊗ₜ n)) = P.toProduct F N (u m ⊗ₜ n) := (exists_productMap P N u).choose_spec _

theorem product_apply {T : Z.Rep Λ} {f g : P.product E N ⟶ T} (h : ∀ m n, f (P.toProduct E N (m ⊗ₜ n)) = g (P.toProduct E N (m ⊗ₜ n))) (z) : f z = g z := by
  rw [P.product_ext h]

theorem exact_product {u : E ⟶ F} {v : F ⟶ G} (x : Exact u.hom v.hom) (s : Surjective v.hom) :
    Exact (productMap P N u).hom (productMap P N v).hom ∧ Surjective (productMap P N v).hom := by
  let t := Mod.tensorMap v.mod (𝟙 N.toMod)
  let c := Rep.toCoker (productMap P N u)
  have onto : Surjective t.hom := v.hom.rTensor_surjective N s
  obtain ⟨l, hl⟩ : ∃ l : G ⊗[Z.A] N →ₗ[Z.A] Rep.coker (productMap P N u), ∀ z, l (t z) = c (P.toProduct F N z) :=
    have le : t.hom.ker ≤ (c.hom ∘ₗ (P.toProduct F N).hom).ker := fun z m => by
      obtain ⟨z, rfl⟩ := (rTensor_exact N x s z).1 m
      exact (Submodule.Quotient.mk_eq_zero (productMap P N u).hom.range).2 ⟨_, (exists_productMap P N u).choose_spec z⟩
    ⟨t.hom.ker.liftQ _ le ∘ₗ (t.hom.quotKerEquivOfSurjective onto).symm.toLinearMap, fun z => congrArg (t.hom.ker.liftQ _ le) (t.hom.quotKerEquivOfSurjective_symm_apply onto z)⟩
  obtain ⟨q, hq⟩ := P.exists_product_lift G N _ ⟨l, fun m => by
    obtain ⟨z, m, rfl⟩ := Mod.exists_preimage t m (onto _); exact hl z ▸ c.map_mem ((P.toProduct F N).map_mem ‹_›)⟩ fun r k => s.forall.2 fun m n =>
    (congrArg (l <| · ⊗ₜ _) (v.comm r m)).symm.trans <| (hl (_ ⊗ₜ _)).trans <| (congrArg c (P.toProduct_act F N r k m n)).trans <| (c.comm ..).trans (congrArg _ (hl (m ⊗ₜ n)).symm)
  refine ⟨fun z => ⟨fun h => (Submodule.Quotient.mk_eq_zero (productMap P N u).hom.range).1 ?_, fun ⟨y, h⟩ => h ▸ ?_⟩, fun z => (Submodule.Quotient.mk_eq_zero _).1 (show Rep.toCoker (productMap P N v) z = 0 from ?_)⟩
  · exact (product_apply P N (f := productMap P N v ≫ q) (g := c) (fun m n => (congrArg q (productMap_apply ..)).trans ((hq _).trans (hl (m ⊗ₜ n)))) z).symm.trans
      ((congrArg q h).trans (map_zero _))
  · exact product_apply P N (f := productMap P N u ≫ productMap P N v) (g := 0) (fun m n => show productMap P N v (productMap P N u _) = 0 by
      rw [productMap_apply, productMap_apply, x.apply_apply_eq_zero, zero_tmul, map_zero]) y
  · exact product_apply P N (g := 0) (s.forall.2 fun m n => (Submodule.Quotient.mk_eq_zero (productMap P N v).hom.range).2 ⟨_, productMap_apply P N v m n⟩) z

variable [Z.IsSmooth]

variable (E) in
def Naive : Prop := E.IsSheaf ∧ (P.product E N).IsSheaf ∧ ClassSpace.cap P (.id Z) E.cl N.cl = (P.product E N).cl

variable (Z) in
theorem exists_naive : ∃ d, ∀ {R K Λ : Type} [Ring R] [Algebra Qbar R] [Norm R] [Neumann R] [Ring K] [Algebra Qbar K] [Norm K] [Neumann K] [Ring Λ] [Algebra Qbar Λ] [Norm Λ]
    [Neumann Λ] (P : Pairing Qbar R K Λ) {E : Z.Rep R} {N : Z.Rep K}, E.Syzygy d → N.IsSheaf → Naive P E N :=
  (ClassSpace.eventually_cap_cl (.id Z)).exists.imp fun _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P E N s t =>
    have l := P.product_congr (Pairing.like_pull_self E) (.refl N); ⟨s.isSheaf, (h _ _ _ P E N s t).imp l.isSheaf (·.trans l.cl)⟩

theorem short_product {u : E ⟶ F} {v : F ⟶ G} (s : Tor.Short u.mod v.mod) (a : Naive P E N) (b : Naive P F N) (c : Naive P G N) :
    Z.ShortExact (productMap P N u).mod.hom (productMap P N v).mod.hom := by
  obtain ⟨x, onto⟩ := exact_product P N s.exact s.surj
  have t := Rep.Short.of_exact (Rep.fromKer _) (productMap P N v) Subtype.val_injective (LinearMap.exact_subtype_ker_map _) onto
  have k := t.isSheaf₁ b.2.1 c.2.1
  have eq := t.cl k c.2.1
  rw [← b.2.2, (Rep.Short.of_exact u v s.inj s.exact s.surj).cl a.1 c.1, map_add, _root_.add_apply, a.2.2, c.2.2, add_left_inj] at eq
  have := isoOn_of_chi (Rep.lift (productMap P N u) x.apply_apply_eq_zero) (.of_surjective fun z => ((x z.1).1 z.2).imp fun _ => Subtype.ext) a.2.1 k <| .of_forall fun n => by
    simpa [ClassSpace.twist_cl, ClassSpace.chi_cl (a.2.1.twist _), ClassSpace.chi_cl (k.twist _), Rep.chi_twist] using congr(ClassSpace.chi (ClassSpace.twist (n • e'.unit 1) $eq))
  exact .of_on (injOn_iff.2 fun x h m z => injOn_iff.1 this.inj x h m (Subtype.ext z)) (.of_exact x) (.of_surjective onto)

variable (Z R) in
abbrev free (n : ℕ) (g : Z.G) : Z.Rep R := Z.freeOn R (Fin n → R) (-g)

theorem isFree (n g) : (free R Z n g).IsFree := Rep.isFree_free _ ⟨inferInstance, inferInstance⟩ _

theorem shorts (u : E ⟶ F) : ∃ (G : Z.Rep R) (π : E ⟶ G) (i : G ⟶ F), π ≫ i = u ∧ Tor.Short (Rep.fromKer u).mod π.mod ∧ Tor.Short i.mod (Rep.toCoker u).mod :=
  have x := u.hom.exact_map_mkQ_range
  ⟨Rep.ker (Rep.toCoker u), Rep.lift u x.apply_apply_eq_zero, Rep.fromKer _, rfl,
    ⟨Subtype.val_injective, fun m => Subtype.ext_iff.trans (u.hom.exact_subtype_ker_map m), fun z => ((x z.1).1 z.2).imp fun _ => Subtype.ext⟩,
    Subtype.val_injective, LinearMap.exact_subtype_ker_map _, Submodule.mkQ_surjective _⟩

include e' in
theorem syzygy_of_short {u : E ⟶ F} {v : F ⟶ G} (s : Tor.Short u.mod v.mod) (f : F.IsFree) {d} (h : G.Syzygy d) : E.Syzygy d :=
  .mono (n := d + 1) ⟨F, G, .of_exact u v s.inj s.exact s.surj, f, h⟩ d.le_succ

end

variable {A I : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {X : Variety A} [e : Embedded X S] [Jets.Base X]
  {w : I → Type} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)] {p : I → ℕ} {θ : Action A K K w} {θ' : Action A Λ Λ w} {E : I → X.Mod}

variable (R X) in
structure Probe where
  (m n k : ℕ)
  (deg start : S.ι → ℕ)
  form : Fin k → X.A
  mem (j) : form j ∈ X.deg (e.unit deg)
  coef : Fin m → Fin k → Fin n → R

variable (E) in
def Probe.op (T : Probe R X) (φ : R → Λ) (f : Fin T.k → I → X.A) : (Fin T.m → Fun A Λ w (E ·)) →ₗ[Λ] Fin T.n → Fun A Λ w (E ·) :=
  ⟨⟨fun s c l => ∑ b, ∑ j, mul Λ E (f j) (s b) l * φ (T.coef b j c), fun _ _ => by ext; simp [add_mul, sum_add_distrib]⟩, fun _ _ => by ext; simp [mul_sum, mul_assoc]⟩

variable (p θ' E) in
def Probe.kernel (T : Probe R X) (φ : R → Λ) (g : I → X.G) := Submodule.pi .univ (fun _ => θ'.span fun i => (E i).deg (g i)) ⊓ (T.op E φ (T.form · ^ p ·)).ker

variable (θ θ') in
def Action.Extends : Prop := ∀ m q, θ'.op m (P.right q) = P.right (θ.op m q)

variable [Z.IsSmooth]

theorem exists_free (x : θ.Extends P θ') (pos : ∀ i, 0 < Fintype.card (w i)) (same : θ'.filter = θ.filter) (b : Big p (size w) E) {N : Z.Rep K} {N' : Z.Rep Λ} {val : N →ₗ[K] _}
    {val' : N' →ₗ[Λ] _} (h : Realises p θ E val) (h' : Realises p θ' E val') (ι : N.toMod ⟶ N'.toMod) (lin : ∀ (r : K) m, ι (r • m) = P.right r • ι m)
    (eq : ∀ m l, val' (ι m) l = P.right (val m l)) (n g) : ∃ ψ : P.product (free R Z n g) N ⟶ .pi fun _ : Fin n => N'.twist (-g), Z.IsoOn .univ ψ.hom ∧
      ∀ (a : Z.A) v m c, ψ (P.toProduct (free R Z n g) N ((a ⊗ₜ v) ⊗ₜ m)) c = a • P.left (v c) • ι m := by
  obtain ⟨f, hf⟩ : ∃ f : free R Z n g ⊗[Z.A] N →ₗ[Z.A] Fin n → N', ∀ (a : Z.A) v m c, f ((a ⊗ₜ v) ⊗ₜ m) c = a • P.left (v c) • ι m :=
    ⟨TensorProduct.lift (LinearMap.liftBaseChange Z.A (⟨⟨fun v => .pi fun c => N'.act (P.left (v c)) ∘ₗ ι.hom, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ :
      (Fin n → R) →ₗ[Qbar] N →ₗ[Z.A] Fin n → N')), fun _ _ _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := P.exists_product_lift (free R Z n g) N (.pi fun _ : Fin n => N'.twist (-g)) ⟨f, fun m => Mod.tensor_induction m
    (fun d d' _ k m l z => Mod.times_induction (M := Z.O) k (fun a k v => Mod.mem_pi.2 fun c => Set.mem_of_eq_of_mem (hf ..) (N'.smul_mem' k (N'.act_mem _ (ι.map_mem l)) (by rw [← z]; abel)))
      fun _ _ a b => by rw [add_tmul, map_add]; exact add_mem a b) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩
    fun r s t m => TensorProduct.inductionOn t (fun a v => funext fun c => (hf a (r • v) (s • m) c).trans <| .trans (show _ = (P.left r * P.right s) • a • P.left (v c) • ι m by
      rw [lin, smul_comm _ a]; simp only [smul_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, (P.commute (v c) s).eq]) (congrArg _ (hf ..).symm))
      fun _ _ a b => by simp only [map_add, add_tmul, a, b]
  replace hψ (a v m c) := congr($(hψ ((a ⊗ₜ v) ⊗ₜ m)) c).trans (hf ..)
  obtain ⟨d, naive⟩ := exists_naive Z
  obtain ⟨-, sheaf, cl⟩ := naive P ((isFree n g).syzygy d) (h.isSheaf b)
  have s := (h'.isSheaf b).twist (-g)
  refine ⟨ψ, isoOn_of_chi ψ (e'.surjOn_of_cone (g := g) ψ.mod fun d ⟨v, z⟩ (m : _ → N') k => ?_) sheaf (.pi fun _ => s) ?_, hψ⟩
  · obtain ⟨_, ⟨c⟩⟩ := (b.bounded (slow_prime v)).coords
    choose y mem hy using fun j => (h.bij v).surjOn (θ.pure_mem (c.mem j) 1)
    replace k (a) : m a ∈ N'.deg (e'.unit v) := N'.mem_of_eq (Mod.mem_pi.1 k a) (z.trans (sub_eq_add_neg ..)).symm
    refine ⟨∑ a, ∑ j, val' (m a) (c.cov j) • (P.toProduct (free R Z n g) N (((1 : Z.A) ⊗ₜ Pi.single a 1) ⊗ₜ y j) : P.product _ N), funext fun a => ?_⟩
    refine .trans ?_ ((h'.bij v).injOn (sum_mem fun j (_ : j ∈ univ) => N'.act_mem (val' (m a) (c.cov j)) (ι.map_mem (mem j))) (k a) ?_)
    · change (ψ ≫ Rep.piProj _ a).lin _ = _
      simp only [map_sum, (ψ ≫ Rep.piProj _ a).lin.map_smul]
      simp only [show ∀ t, (ψ ≫ Rep.piProj _ a).lin t = ψ t a from fun _ => rfl, hψ]
      rw [Fintype.sum_eq_single a fun _ n => by simp [n.symm]]; simp; rfl
    · refine (map_sum ..).trans (.trans (sum_congr rfl fun j _ => (val'.map_smul ..).trans ?_) (θ'.expand c ((h'.bij v).mapsTo (k a))))
      rw [show val' (ι (y j)) = θ'.pure (c.vec j) 1 from funext fun l => by rw [eq, hy, θ.pure_apply, ← x, map_one]; rfl, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨u, u', z⟩ := e'.exists_add_unit g
  filter_upwards [Jets.eventually_le u'] with t l
  obtain ⟨v, z⟩ : ∃ v, e'.unit v = t • e'.unit 1 + -g := e'.mem_cone.1 <| by
    convert add_mem (e'.sub_mem_cone (l 1 fun _ => one_pos)) (e'.unit_mem_cone u) using 1; rw [e'.unit_times, ← z]; abel
  have B := b.bounded (slow_prime v)
  obtain ⟨r, lim⟩ := θ.exists_ratio pos (B.choose_spec · |>.le)
  have chi {K : Type} [Ring K] [Algebra Qbar K] [Norm K] [Neumann K] {θ : Action A K K w} {N : Z.Rep K} {val : N →ₗ[K] _} (h : Realises p θ E val)
      (lim : θ.Ratio (fun i => finrank A ((E i).deg (p i • e.unit v))) r) :
      ClassSpace.chi (ClassSpace.twist (t • e'.unit 1) (ClassSpace.twist (-g) N.cl)) = r := by
    obtain ⟨fine, ⟨f⟩⟩ := h.fine b v
    rw [ClassSpace.twist_cl, ClassSpace.twist_cl, ClassSpace.chi_cl (((h.isSheaf b).twist _).twist _), Rep.chi_twist, Rep.chi_twist, zero_add, ← z, fine.chi,
      Rep.dimH_of_good ((h.good b.nice).good v (zero_add _)), realModuleDim_congr f]
    exact (θ.finLen_and_rlen_span_eq pos moduleDim_self B lim).2
  have tw {F : Z.Rep Λ} (s : F.IsSheaf) (g) : F.chi g = ClassSpace.chi (ClassSpace.twist g F.cl) := by rw [ClassSpace.twist_cl, ClassSpace.chi_cl (s.twist _), Rep.chi_twist, zero_add]
  rw [tw sheaf, tw (.pi fun _ => s), ← cl, ClassSpace.cl_pi fun _ => s, ← ClassSpace.twist_cl, ← ClassSpace.twist_cl, ClassSpace.cl_times .of_finite, ClassSpace.twist_cap]
  simp only [map_smul, _root_.smul_apply, ClassSpace.ord_O, ClassSpace.one_cap, map_sum, chi h' (show Tendsto _ _ _ from same ▸ lim), ← ClassSpace.map_twist, ClassSpace.chi_map]
  erw [chi h lim]; simp

variable (X) in
def Probe.Measures (T : Probe R X) (x : ClassSpace Z R) : Prop :=
  ∀ {K Λ I : Type} [Ring K] [Algebra Qbar K] [Norm K] [Neumann K] [Ring Λ] [Algebra Qbar Λ] [Norm Λ] [Neumann Λ] (P : Pairing Qbar R K Λ) {w : I → Type} [∀ i, Fintype (w i)]
    [∀ i, DecidableEq (w i)] {p} {θ : Action A K K w} {θ' : Action A Λ Λ w} (H : θ.HasLargeCharacteristic p), θ'.HasLargeCharacteristic p → θ.Extends P θ' → θ'.filter = θ.filter →
    ∀ {E}, Big p (size w) E → rlen Λ (T.kernel p θ' E P.left (p · • e.unit T.start)) = ClassSpace.chi (ClassSpace.twist (e'.unit T.start) (ClassSpace.cap P (.id Z) x (H.cl Z E)))

theorem exists_sum_tmul {V ι : Type} [AddCommGroup V] [Module Qbar V] [Module R V] [IsScalarTower Qbar R V] [Fintype ι] {v} (B : Basis ι A (X.deg (e.unit v))) {t}
    (m : t ∈ (Z.O.times R V).deg (e'.unit v)) : ∃ r : ι → V, t = ∑ j, (e.change e').ring (B j) ⊗ₜ[Qbar] r j := by
  have span {a} (m : a ∈ Z.deg (e'.unit v)) : a ∈ Submodule.span Qbar ((e.change e').ring '' X.deg (e.unit v)) := by
    obtain ⟨f, w, rfl⟩ := (e'.deg_eq _).le m
    refine MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun f _ => e'.reduce f ∈ _) (by simp) (fun _ _ _ _ a b => by simpa using add_mem a b) (fun d r z => ?_) w
    rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨_, e.reduce_mem (MvPolynomial.isWeightedHomogeneous_monomial _ d 1 z), by simp⟩)
  refine Mod.times_induction (M := Z.O) m (fun a m x => ?_)
    fun _ _ ⟨r, a⟩ ⟨s, b⟩ => ⟨r + s, by simp only [a, b, Pi.add_apply, tmul_add, sum_add_distrib]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar (v := ((e.change e').ring <| B ·))).1 <| Submodule.span_le.2 (Set.forall_mem_image.2 fun f m =>
    (Submodule.mem_span_range_iff_exists_fun Qbar (v := ((e.change e').ring <| B ·))).2 ⟨(algebraMap A _ <| Jets.coord B · f), by
      simpa [Algebra.smul_def, Map.Linear.commutes] using congr((e.change e').ring $(Jets.sum_coord B m))⟩) (span m)
  exact ⟨(c · • x), (sum_tmul ..).trans (sum_congr rfl fun _ _ => smul_tmul ..)⟩

variable (X) in
theorem exists_entries {V : Type} [AddCommGroup V] [Module Qbar V] [Module R V] [IsScalarTower Qbar R V] (g : Z.G) :
    ∃ (k : ℕ) (v : _) (f : Fin k → X.A), (∀ j, f j ∈ X.deg (e.unit v) ∧ (e.change e').ring (f j) ∈ Z.deg g) ∧
      ∀ t ∈ (Z.O.times R V).deg g, ∃ r : Fin k → V, t = ∑ j, (e.change e').ring (f j) ⊗ₜ[Qbar] r j := by
  by_cases c : g ∈ e'.cone
  swap; exact ⟨0, 0, nofun, nofun, fun t m => ⟨0, Mod.times_induction (M := Z.O) m (fun a m v => (congrArg (· ⊗ₜ v) (e'.eq_zero_of_notMem m c)).trans (zero_tmul ..)) (by simp +contextual)⟩⟩
  obtain ⟨v, rfl⟩ := e'.mem_cone.1 c
  let B := finBasis A (X.deg (e.unit v))
  exact ⟨_, v, (B ·), fun j => ⟨(B j).2, by simpa using (e.change e').map_mem (B j).2⟩, fun _ => exists_sum_tmul B⟩

set_option maxHeartbeats 800000 in
variable (R X Z) in
theorem exists_testObject_measures : ∃ d, ∀ {m n a b} (u : free R Z m b ⟶ free R Z n a), (Rep.coker u).Syzygy d → ∃ T : Probe R X, T.Measures X (ClassSpace.twist b (Rep.ker u).cl) := by
  obtain ⟨d, naive⟩ := exists_naive Z
  refine ⟨d, fun {m n a b} u s₀ => ?_⟩
  obtain ⟨B, π, i, comp, left, right⟩ := shorts u
  have s₁ := syzygy_of_short right (isFree ..) s₀
  have s₂ := syzygy_of_short left (isFree ..) s₁
  have step (E : {E : Z.Rep R // E.Syzygy d}) : ∃ (F : {E : Z.Rep R // E.Syzygy d}) (G : Z.Rep R) (n g : _) (i : F.1 ⟶ free R Z n g) (π : _ ⟶ G), Tor.Short i.mod π.mod ∧ G.Like E.1 :=
    have ⟨_, r⟩ := (E.2.isSheaf.eventually Z.ample_pol 0).exists
    have ⟨_, _, _, _, u, l⟩ := r.exists_presentation Z.polarises_pol
    have ⟨F, _, i, _, _, s⟩ := shorts u
    ⟨⟨F, syzygy_of_short s (isFree ..) (l.symm.syzygy E.2)⟩, _, _, _, i, _, s, l⟩
  choose next _ rank deg _ _ short like using step
  obtain ⟨start, big⟩ : ∃ v, ∀ j ∈ range Z.width, e'.unit v + b + -deg (next^[j] ⟨_, s₂⟩) ∈ e'.cone := Eventually.exists (f := atTop) <| (eventually_all_finset _).2 fun j _ =>
    have ⟨x, y, z⟩ := e'.exists_add_unit (deg (next^[j] ⟨_, s₂⟩) - b)
    (eventually_ge_atTop y).mono fun v l => Set.mem_of_eq_of_mem (by rw [← z]; abel) (add_mem (e'.sub_mem_cone l) (e'.unit_mem_cone x))
  obtain ⟨k, v, f, mem, entries⟩ := exists_entries X (R := R) (V := Fin n → R) (b + -a)
  choose r hr using fun c => entries (u ((1 : Z.A) ⊗ₜ Pi.single c 1)) (u.map_mem (Mod.tmul_mem_times (M := Z.O) (Z.O.mem_of_eq Z.one_mem (add_neg_cancel b).symm) _))
  let T : Probe R X := ⟨m, n, k, v, start, f, (mem · |>.1), r⟩
  refine ⟨T, fun {K Λ I} _ _ _ _ _ _ _ _ P w _ _ p θ θ' H H' ext same E bE => ?_⟩
  obtain ⟨⟨N, low, val, h⟩, N', low', val', h'⟩ := H.exists_sheaf Z E, H'.exists_sheaf Z E
  replace naive {F : Z.Rep R} (s : F.Syzygy d) := naive P s (h.isSheaf bE)
  obtain ⟨ι, lin, eq⟩ := h.exists_hom h' low P.right ⟨⟨(P.right ∘ ·), by simp [funext_iff]⟩, by simp [funext_iff]⟩
    (fun v => θ.span_le (N := (θ'.span _).comap _) fun x k q => Action.mem_of_apply (fun _ => (ext ..).symm) (θ'.pure_mem k _)) fun _ _ _ _ => rfl
  choose ψ iso hψ using exists_free P ext H.pos same bE h h' ι lin (congr_fun <| eq ·)
  choose t ht using fun r : R => h'.exists_map h' low' ((LinearMap.toSpanSingleton Λ Λ (P.left r)).compLeft _) (fun v => θ'.span_le (N := (θ'.span _).comap _) fun x k q =>
    Action.mem_of_apply (fun l => by
      have (m : _) (q : Λ) : θ'.op m q = q * P.right (θ.op m 1) := by rw [← ext, map_one, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      change θ'.op _ q * _ = θ'.op _ _
      rw [this, this, mul_assoc, mul_assoc, (P.commute ..).eq]) (θ'.pure_mem k (q * P.left r))) fun _ _ _ _ => rfl
  have tι (r x) : t r (ι x) = P.left r • ι x := low.induction x (fun v x k => (h'.bij v).injOn ((t r).map_mem (ι.map_mem k)) (N'.act_mem _ (ι.map_mem k))
    (by rw [ht, map_smul, eq]; exact funext fun _ => (P.commute ..).eq.symm)) fun _ _ a b => by simp only [map_add, smul_add, a, b]
  obtain ⟨D, hD⟩ : ∃ D : (Rep.pi fun _ : Fin m => N'.twist (-b)) ⟶ .pi fun _ : Fin n => N'.twist (-a), ∀ (x : _ → N') c, D x c = ∑ l, ∑ j, (e.change e').ring (f j) • t (r l j c) (x l) := by
    let μ (j) : N'.twist (-b) ⟶ N'.twist (-a) := ⟨⟨.lsmul Z.A N' ((e.change e').ring (f j)), fun k => N'.smul_mem' (mem j).2 k⟩, fun r x => ((N'.act r).map_smul _ x).symm⟩
    exact ⟨Rep.piLift fun c => ∑ l, ∑ j, Rep.piProj _ l ≫ Rep.twistMap (t (r l j c)) (-b) ≫ μ j, fun x c =>
      let ev : ((Rep.pi fun _ : Fin m => N'.twist (-b)) ⟶ N'.twist (-a)) →+ N' := .mk' (· x) fun _ _ => rfl
      (map_sum ev ..).trans (sum_congr rfl fun _ _ => map_sum ev ..)⟩
  have square := product_apply P N (f := ψ m b ≫ D) (g := productMap P N π ≫ productMap P N i ≫ ψ n a) fun z x => by
    change D (ψ m b _) = ψ n a (productMap P N i (productMap P N π _))
    rw [productMap_apply, productMap_apply, show i (π z) = u z from congr($comp z)]
    refine TensorProduct.inductionOn z (fun s y => funext fun c => ?_) fun _ _ a b => by simp only [map_add, add_tmul, a, b]
    have : u (s ⊗ₜ y) = ∑ l, ∑ j, (s • (e.change e').ring (f j)) ⊗ₜ[Qbar] (y l • r l j) := by
      rw [Rep.Present.apply_tmul u s y]; simp only [hr, map_sum, smul_sum]; rfl
    rw [hD, this]
    change _ = (ψ n a ≫ Rep.piProj _ c).hom _
    simp only [sum_tmul, map_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => .trans ?_ (hψ ..).symm
    rw [hψ, (t _).hom.map_smul, show t _ (P.left (y l) • ι x) = P.left (y l) • t _ _ from (t _).comm .., tι, smul_smul, smul_smul, ← map_mul, mul_comm]; rfl
  have x₁ := short_product P N left (naive s₂) (naive ((isFree ..).syzygy d)) (naive s₁)
  have x₂ := short_product P N right (naive s₁) (naive ((isFree ..).syzygy d)) (naive s₀)
  let j := productMap P N (Rep.fromKer u) ≫ ψ m b
  have zero (z) : D (j z) = 0 := (square _).trans ((congrArg (productMap P N i ≫ ψ n a) ((exact_product P N left.exact left.surj).1.apply_apply_eq_zero z)).trans (map_zero _))
  have ex : Z.ExactOn .univ j.hom D.hom := (exactOn_congr (a := .id) (f := (productMap P N (Rep.fromKer u)).hom) (f' := j.hom) (.of_surjective surjective_id) (iso m b) ((iso n a).inj.comp (x₂.injOn _)) rfl (LinearMap.ext square)).1 (x₁.exactOn _)
  have alike := Rep.like_of_isoOn (F := Rep.ker D) (Rep.lift j zero) <| .mk (injOn_iff.2 fun x h y z => injOn_iff.1 ((iso m b).inj.comp (x₁.injOn _)) x h y congr(($z).1))
    (surjOn_iff.2 fun x h (y : D.hom.ker) => ((exactOn_iff zero).1 ex x h y.1 y.2).imp fun _ => .imp_right (.imp fun _ => Subtype.ext))
  have good {n g} {d} (c : d + g ∈ e'.cone) : (Rep.pi fun _ : Fin n => N'.twist g).Good d := Mod.good_pi.2 fun _ => Mod.good_twist.2 ((h'.good bE.nice).at (by simpa))
  have fine := alike.fine <| Rep.fine_of_resolution (K := fun j => P.product (next^[j] ⟨_, s₂⟩).1 N) (g := e'.unit start + b)
    (L := fun j => P.product (free R Z (rank (next^[j] ⟨_, s₂⟩)) (deg (next^[j] ⟨_, s₂⟩))) N) (fun j => by
      rw [iterate_succ_apply']
      generalize next^[j] _ = F
      exact (Rep.Short.of_shortExact _ _ (short_product P N (short F) (naive (next F).2) (naive ((isFree ..).syzygy d)) (naive ((like F).symm.syzygy F.2)))).congr
        (.refl _) (.refl _) (P.product_congr (like F) (.refl N)))
    (fun _ => (naive ((isFree ..).syzygy d)).2.1) fun j l => (Rep.like_of_isoOn _ (iso _ _)).symm.fine
      ((Rep.IsSheaf.pi fun _ => (h'.isSheaf bE).twist _).fine (good (big j (mem_range.2 l))).higher)
  rw [H.cl_of h, ClassSpace.twist_cap, (naive s₂).2.2, alike.cl, ClassSpace.twist_cl, ClassSpace.twist_cl, ClassSpace.chi_cl (((alike.isSheaf (naive s₂).2.1).twist _).twist _), Rep.chi_twist, Rep.chi_twist, zero_add]
  have at_ {x : Fin m → N'} : x ∈ (Rep.pi fun _ => N'.twist (-b)).deg (e'.unit start + b) ↔ ∀ l, x l ∈ N'.deg (e'.unit start) :=
    Mod.mem_pi.trans (forall_congr' fun _ => iff_of_eq (congrArg (_ ∈ N'.deg ·) (add_neg_cancel_right ..)))
  have null {g x} (k : x ∈ N'.deg g) (z : val' x = 0 ∨ x ∈ Z.torsion N') : x = 0 := (low' g x k).elim id fun ⟨v, y⟩ =>
    z.elim (fun z => (h'.bij v).injOn (y ▸ k) (zero_mem _) (by simpa)) (((h'.good bE.nice).good v (by simpa)).eq_zero k)
  have op (x : _ → N') (c) : val' (D x c) = T.op E P.left (f · ^ p ·) (val' ∘ x) c := funext fun l => by simp only [hD, map_sum, h'.smul, ht, Finset.sum_apply]; rfl
  have g := good (n := m) (g := -b) (d := e'.unit start + b) (by simp)
  refine (fine.chi.trans <| (Rep.dimH_of_good (E := Rep.ker D) (.of (fun x k z => Subtype.ext (g.eq_zero k (map_mem_torsion D.hom.ker.subtype z))) (fun c k => ?_) fine.higher)).trans <|
    realModuleDim_congr (.ofBijective ⟨⟨fun x => ⟨val' ∘ x.val.1, fun l _ => (h'.bij _).mapsTo (at_.1 x.mem l),
      funext fun c => (op _ c).symm.trans (congr(val' ($(x.val.2) c)).trans (map_zero _))⟩, fun _ _ => Subtype.ext (funext fun _ => map_add val' ..)⟩,
      fun _ _ => Subtype.ext (funext fun _ => val'.map_smul ..)⟩ ⟨fun x y z => ?_, fun s => ?_⟩)).symm
  · obtain ⟨x, k, z⟩ := g.exists ((Mod.mapH (Rep.fromKer D).mod 0).map_mem k)
    have : Z.toH _ (D x) = 0 := (mapH_toH ..).symm.trans <| (congrArg _ z).trans <| (mapH_mapH ..).trans <| by
      rw [show D.hom ∘ₗ (Rep.fromKer D).mod.hom = 0 from LinearMap.ext (·.2)]; simp
    exact ⟨⟨x, funext fun c => null (Mod.mem_pi.1 (D.map_mem k) c) (.inr (map_mem_torsion (Rep.piProj _ c).hom (toH_eq_zero.1 this)))⟩,
      Mod.mapH_injective (f := (Rep.fromKer D).mod) (.of_injective Subtype.val_injective) ((mapH_toH ..).trans z)⟩
  · exact Rep.Part.ext (Subtype.ext (funext fun l => (h'.bij _).injOn (at_.1 x.mem l) (at_.1 y.mem l) congr(($z).1 l)))
  · choose x k z using fun l => (h'.bij start).surjOn (s.2.1 l trivial)
    replace z : val' ∘ x = s.1 := funext z
    exact ⟨⟨⟨x, funext fun c => null (Mod.mem_pi.1 (D.map_mem (at_.2 k)) c) (.inl (by rw [op, z]; exact congr($(s.2.2) c)))⟩, at_.2 k⟩, Subtype.ext z⟩

variable (R Z) in
theorem exists_onto (m b v) : ∃ (k : ℕ) (π : free R Z k (e'.unit v + b) ⟶ free R Z m b), Z.SurjOn .univ π.hom := by
  let g (j : Fin m × Fin (S.width + 1)) : (free R Z m b).Part (e'.unit v + b) :=
    ⟨(e'.axes v).val j.2 ⊗ₜ Pi.single j.1 1, Mod.tmul_mem_times (M := Z.O) (Z.O.mem_of_eq ((e'.axes v).mem j.2) (add_neg_cancel_right ..).symm) _⟩
  let π := (free R Z m b).fromFree (Fintype.linearCombination R (g ∘ finProdFinEquiv.symm))
  refine ⟨_, π, surjOn_iff.2 fun x _ y => have ⟨j, n⟩ := exists_notMem (e'.axes v) x; ⟨_, n, show _ ∈ π.hom.range from ?_⟩⟩
  rw [show y = (𝟙 (free R Z m b)) y from rfl]
  refine TensorProduct.inductionOn y (fun a r => ?_) fun _ _ a b => by rw [map_add, smul_add]; exact add_mem a b
  rw [Rep.Present.apply_tmul, smul_comm, smul_sum]
  refine Submodule.smul_mem _ a (sum_mem fun l _ => ⟨(1 : Z.A) ⊗ₜ Pi.single (finProdFinEquiv (l, j)) (r l), (Rep.fromFree_tmul ..).trans ?_⟩)
  rw [one_smul, Fintype.linearCombination_apply_single, comp_apply, Equiv.symm_apply_apply]
  exact congrArg (· ⊗ₜ[Qbar] (r l • Pi.single l (1 : R) : Fin m → R)) (mul_one ((e'.axes v).val j)).symm

variable (R X Z) in
theorem mem_of_isClosed_of_measures {V : Submodule ℝ (ClassSpace Z R)} (closed : IsClosed (V : Set (ClassSpace Z R))) (h : ∀ (T : Probe R X) x, T.Measures X x → x ∈ V) (x) : x ∈ V := by
  obtain ⟨d, probe⟩ := exists_testObject_measures R Z X
  have cl {E F G : Z.Rep R} {u : E ⟶ F} {v : F ⟶ G} (s : Tor.Short u.mod v.mod) (f) (g : G.Syzygy d) :=
    (Rep.Short.of_exact u v s.inj s.exact s.surj).cl (syzygy_of_short s f g).isSheaf g.isSheaf
  replace h {m n a b} (u : free R Z m b ⟶ free R Z n a) (s : (Rep.coker u).Syzygy d) : ClassSpace.twist b (Rep.coker u).cl + (m : ℝ) • 1 - (n : ℝ) • ClassSpace.twist (b + -a) 1 ∈ V := by
    obtain ⟨⟨B, _, _, -, left, right⟩, T, t⟩ := shorts u, probe u s
    convert h T _ t
    rw [eq_sub_of_add_eq (cl left (isFree ..) (syzygy_of_short right (isFree ..) s)).symm, eq_sub_of_add_eq (cl right (isFree ..) s).symm]
    have (n : ℕ) (g : Z.G) : (free R Z n g).cl = (n : ℝ) • ClassSpace.twist (-g) 1 := by rw [← ClassSpace.twist_cl, ClassSpace.cl_times .of_finite, ClassSpace.ord_O]; simp
    simp only [this, map_sub, map_smul, ClassSpace.twist_twist]; simp [-ClassSpace.twist_cl]; abel_nf
  have null {m n a b} (u : free R Z m b ⟶ free R Z n a) (s : Z.SurjOn .univ u.hom) := by
    have z : Z.Null (Rep.coker u) := (Submodule.mkQ_surjective _).forall.2 <| Mod.apply_mem_torsion (Rep.toCoker u).mod fun x m =>
      (surjOn_iff.1 s x trivial m).imp fun a => And.imp_right (Submodule.Quotient.mk_eq_zero u.hom.range (x := a • m)).2
    exact ClassSpace.cl_of_null z ▸ h u (Rep.syzygy_of_null z d)
  have one : (1 : ClassSpace Z R) ∈ V := by
    simpa using null (0 : free R Z 1 0 ⟶ free R Z 0 0) (.of_surjective fun x : Z.A ⊗[Qbar] (Fin 0 → R) => ⟨0, Subsingleton.elim _ x⟩)
  have line {g} (c : g ∈ e'.cone) : ClassSpace.twist g (1 : ClassSpace Z R) ∈ V := by
    obtain ⟨v, rfl⟩ := e'.mem_cone.1 c
    obtain ⟨k, π, s⟩ := exists_onto R Z 1 0 v
    simpa using sub_mem (V.smul_mem (k : ℝ) one) (null π s)
  have large (g : Z.G) : ∀ᶠ n : ℕ in atTop, n • e'.unit 1 + -g ∈ e'.cone := have ⟨u, u', z⟩ := e'.exists_add_unit g
    (Jets.eventually_le u').mono fun t l => by
      convert add_mem (e'.sub_mem_cone (l 1 fun _ => one_pos)) (e'.unit_mem_cone u) using 1; rw [e'.unit_times, ← z]; abel
  refine ClassSpace.mem_of_twist closed (e'.polarises (u := 1) fun _ => one_pos).ample d (fun E s => ?_) x
  obtain ⟨_, r⟩ := (s.isSheaf.eventually Z.ample_pol 0).exists
  obtain ⟨m, n, a, b, u, l⟩ := r.exists_presentation Z.polarises_pol
  filter_upwards [large a, large b] with t ca cb
  obtain ⟨v, z⟩ := e'.mem_cone.1 cb
  obtain ⟨k, π, onto⟩ := exists_onto R Z m b v
  let q : Rep.coker (π ≫ u) ⟶ Rep.coker u := Variety.Rep.desc (Rep.toCoker u) fun _ ⟨x, z⟩ => (Submodule.Quotient.mk_eq_zero u.hom.range).2 ⟨π x, z⟩
  replace l := (Rep.like_of_isoOn q <| .mk
    (injOn_iff.2 fun x _ => (Submodule.mkQ_surjective _).forall.2 fun y z => by
      obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_eq_zero u.hom.range).1 z
      exact (surjOn_iff.1 onto x trivial y).imp fun c => And.imp_right fun ⟨w, z⟩ => (Submodule.Quotient.mk_eq_zero _ (x := c • u y)).2 ⟨w, (congrArg u z).trans (u.hom.map_smul ..)⟩)
    (.of_surjective ((Submodule.mkQ_surjective u.hom.range).forall.2 fun y => ⟨Submodule.Quotient.mk y, rfl⟩))).trans l
  have := h (π ≫ u) (l.symm.syzygy s)
  rwa [l.cl, z, neg_add_cancel_right, V.sub_mem_iff_left (V.smul_mem _ (line ca)), V.add_mem_iff_left (V.smul_mem _ one), ClassSpace.twist_cl] at this

end GaussianVarieties.Fibre
