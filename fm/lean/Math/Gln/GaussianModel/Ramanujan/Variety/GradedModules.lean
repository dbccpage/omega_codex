import Gln.GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {ι : Type}

section
variable {G T : Type} [DecidableEq G] [AddCommGroup T] [Module k T]

theorem isInternal_of_sum {deg : G → Submodule k T} (span : ∀ S : Submodule k T, (∀ g, ∀ m ∈ deg g, m ∈ S) → ∀ m, m ∈ S)
    (indep : ∀ (t : Finset G) (x : G → T), (∀ g ∈ t, x g ∈ deg g) → ∑ g ∈ t, x g = 0 → ∀ g ∈ t, x g = 0) : DirectSum.IsInternal deg :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 indep)
    (Submodule.eq_top_iff'.2 (span _ fun g _ => Submodule.mem_iSup_of_mem g))

theorem isInternal_of_maps (X : Variety k) {deg : X.G → Submodule k T} (span : ∀ S : Submodule k T, (∀ g, ∀ m ∈ deg g, m ∈ S) → ∀ m, m ∈ S)
    (detect : ∀ m, (∀ (N : X.Mod) (u : T →+ N) (c : X.G), (∀ g, ∀ x ∈ deg g, u x ∈ N.deg (g + c)) → u m = 0) → m = 0) :
    DirectSum.IsInternal deg :=
  isInternal_of_sum span fun _ x hx e _ hg => detect _ fun N u c h =>
    N.mem_of_sum_mem (S := ⊥) (add_left_injective c) (fun g hg => h g _ (hx g hg)) (by simp [← map_sum, e]) hg

theorem _root_.RamanujanBound.smul_mem_of_span {A : Type} [CommRing A] [Algebra k A] [Module A T] [IsScalarTower k A T] {s : Set T} {S : Submodule k T} {a : A} {x : T}
    (hx : x ∈ Submodule.span k s) (h : ∀ x ∈ s, a • x ∈ S) : a • x ∈ S :=
  Submodule.span_le (p := S.comap ((LinearMap.lsmul A T a).restrictScalars k)) |>.2 h hx
end

theorem exists_tensor_proj (N : Y.Mod) (M : X.Mod) [Module X.A N] (e : X.G →+ Y.G)
    (he : ∀ {g h a n}, a ∈ X.deg g → n ∈ N.deg h → a • n ∈ N.deg (e g + h)) (l : Y.G) :
    ∃ p : N ⊗[X.A] M →+ N ⊗[X.A] M, ∀ {g h n m}, n ∈ N.deg g → m ∈ M.deg h → p (n ⊗ₜ m) = if g + e h = l then n ⊗ₜ m else 0 := by
  obtain ⟨v, hv⟩ := M.exists_addHom fun h =>
    ((LinearMap.toAddMonoidHom'.comp (TensorProduct.mk X.A N M).toAddMonoidHom).comp (N.proj (l - e h)).toAddMonoidHom).flip
  have key {g h n m} (hn : n ∈ N.deg g) (hm : m ∈ M.deg h) : v.flip n m = if g + e h = l then n ⊗ₜ m else 0 := by
    simp [hv hm, N.proj_eq_ite hn, eq_sub_iff_add_eq, ite_tmul]
  refine ⟨liftAddHom v.flip fun a n m => ?_, key⟩
  induction a using X.O.induction with
  | add a b ha hb => simp only [add_smul, map_add, AddMonoidHom.add_apply, ha, hb]
  | mem _ a ha =>
  induction n using N.induction with
  | add a b ha hb => simp only [smul_add, map_add, AddMonoidHom.add_apply, ha, hb]
  | mem _ n hn =>
  induction m using M.induction with
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | mem _ m hm => rw [key (he ha hn) hm, key hn (M.smul_mem ha hm), smul_tmul, map_add, add_assoc, add_left_comm]

namespace Mod
variable (M N : X.Mod) {g h : X.G}

abbrev twist (g : X.G) : X.Mod where
  carrier := M
  deg h := M.deg (h + g)
  internal := X.isInternal_of_maps (fun _ e => M.induction (fun h m hm => e (h - g) m (by simpa)) fun _ _ => add_mem)
    fun _ e => e M (.id _) g fun _ _ => id
  smul_mem ha hm := M.smul_mem' ha hm

instance (priority := 50) : CommRing X.O := X.ring
instance (priority := 50) : Algebra k X.O := X.algebra
instance (priority := 50) : CommRing (X.O.twist g) := X.ring
instance (priority := 50) : Algebra k (X.O.twist g) := X.algebra

abbrev sub (S : Submodule X.A M) [M.Homog S] : X.Mod where
  carrier := S
  deg g := (M.deg g).comap (S.subtype.restrictScalars k)
  internal := X.isInternal_of_maps
    (fun T e m => by
      rw [← show ∑ g ∈ M.degrees m, ⟨_, M.proj_mem_of_mem m.2 g⟩ = m from Subtype.ext (by simp [sum_proj])]
      exact sum_mem fun g _ => e g _ (M.proj_mem ..))
    fun _ e => Subtype.ext (e M S.subtype.toAddMonoidHom 0 (by simp))
  smul_mem := M.smul_mem

abbrev quot (S : Submodule X.A M) [M.Homog S] : X.Mod where
  carrier := M ⧸ S
  deg g := (M.deg g).map (S.mkQ.restrictScalars k)
  internal := isInternal_of_sum (fun T e => S.mkQ_surjective.forall.2 (M.induction (fun g m h => e g _ ⟨m, h, rfl⟩) fun _ _ => T.add_mem))
    fun t x hx e g hg => by
      choose! m hm q using hx
      rw [← Finset.sum_congr rfl q, ← map_sum] at e
      rw [← q g hg]
      exact (Submodule.Quotient.mk_eq_zero S).2 (M.mem_of_sum_mem Function.injective_id hm ((Submodule.Quotient.mk_eq_zero S).1 e) hg)
  smul_mem := by rintro g h a _ ha ⟨m, hm, rfl⟩; exact ⟨_, M.smul_mem ha hm, rfl⟩

abbrev modIdeal (I : Ideal X.A) [X.Homog I] : X.Mod := M.quot (I • ⊤)

@[simps] def incl (S : Submodule X.A M) [M.Homog S] : M.sub S ⟶ M := ⟨S.subtype, id⟩
@[simps] def toQuot (S : Submodule X.A M) [M.Homog S] : M ⟶ M.quot S := ⟨S.mkQ, fun h => ⟨_, h, rfl⟩⟩

variable {M N} in
abbrev ker (f : M ⟶ N) : X.Mod := M.sub f.hom.ker
variable {M N} in
abbrev image (f : M ⟶ N) : X.Mod := N.sub f.hom.range
variable {M N} in
abbrev coker (f : M ⟶ N) : X.Mod := N.quot f.hom.range

@[simps] def mul (s : X.Form) : M ⟶ M.twist s.deg := ⟨LinearMap.lsmul X.A M s.val, fun h => M.smul_mem' s.mem h⟩

abbrev prod : X.Mod where
  carrier := M × N
  deg g := (M.deg g).prod (N.deg g)
  internal := X.isInternal_of_maps
    (fun S e x => x.fst_add_snd ▸ add_mem
      (M.induction (fun g m h => e g _ ⟨h, zero_mem (N.deg g)⟩) (fun _ _ => (S.comap (.inl k M N)).add_mem) x.1 : (x.1, 0) ∈ S)
      (N.induction (fun g m h => e g _ ⟨zero_mem (M.deg g), h⟩) (fun _ _ => (S.comap (.inr k M N)).add_mem) x.2 : (0, x.2) ∈ S))
    fun _ e => Prod.ext (e M (.fst ..) 0 (by simp +contextual)) (e N (.snd ..) 0 (by simp))
  smul_mem ha hm := ⟨M.smul_mem ha hm.1, N.smul_mem ha hm.2⟩

abbrev pi [Finite ι] (M : ι → X.Mod) : X.Mod where
  carrier := ∀ i, M i
  deg g := .pi .univ fun i => (M i).deg g
  internal := X.isInternal_of_maps
    (fun S e x => by
      classical
      refine Pi.single_induction (· ∈ S) x S.zero_mem (fun _ _ => add_mem) fun i => ?_
      refine (M i).induction (fun g m h => e g _ fun j _ => ?_) fun _ _ => (S.comap (.single k (M ·) i)).add_mem
      obtain rfl | n := eq_or_ne j i <;> simp [*])
    fun _ e => funext fun i => e (M i) (Pi.evalAddMonoidHom _ i) 0 (by simp +contextual)
  smul_mem ha hm i hi := (M i).smul_mem ha (hm i hi)

abbrev sum (M : ι → X.Mod) : X.Mod where
  carrier := DirectSum ι fun i => M i
  deg g := ⨅ i, ((M i).deg g).comap (DirectSum.component k ι (fun i => M i) i)
  internal := X.isInternal_of_maps
    (fun S e x => by
      classical
      refine DirectSum.induction_on x S.zero_mem (fun i => ?_) fun _ _ => add_mem
      refine (M i).induction (fun g m h => e g _ ((Submodule.mem_iInf _).2 fun j => ?_)) fun _ _ => (S.comap (DirectSum.lof k ι (M ·) i)).add_mem
      obtain rfl | n := eq_or_ne j i <;> simp [← DirectSum.apply_eq_component, DirectSum.of_eq_of_ne, *])
    fun _ e => DFinsupp.ext fun i => e (M i) (DirectSum.component k ι (M ·) i).toAddMonoidHom 0 (by simp +contextual)
  smul_mem := fun ha hm => (Submodule.mem_iInf _).2 fun i => (M i).smul_mem ha ((Submodule.mem_iInf _).1 hm i)

abbrev _root_.RamanujanBound.Variety.free (X : Variety k) (d : ι → X.G) : X.Mod where
  carrier := ι →₀ X.A
  deg g := ⨅ i, (X.deg (g + d i)).comap (Finsupp.lapply i)
  internal := X.isInternal_of_maps
    (fun S e x => by
      refine Finsupp.induction_linear x S.zero_mem (fun _ _ => add_mem) fun i => ?_
      refine X.O.induction (fun g m h => e (g - d i) _ ((Submodule.mem_iInf _).2 fun j => ?_)) fun _ _ => (S.comap (Finsupp.lsingle i)).add_mem
      obtain rfl | n := eq_or_ne i j <;> simp [*])
    fun _ e => Finsupp.ext fun i => e X.O (Finsupp.applyAddHom i) (d i) (by simp +contextual)
  smul_mem := fun ha hm => (Submodule.mem_iInf _).2 fun i => X.mul_mem ha ((Submodule.mem_iInf _).1 hm i) (add_assoc ..).symm

def tensorDeg (g : X.G) : Submodule k (M ⊗[X.A] N) :=
  .span k {x | ∃ a b, ∃ m ∈ M.deg a, ∃ n ∈ N.deg b, a + b = g ∧ m ⊗ₜ n = x}

abbrev tensor : X.Mod where
  carrier := M ⊗[X.A] N
  deg := M.tensorDeg N
  internal := by
    refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun x => ?_) fun g => ?_
    · refine x.inductionOn (fun m n => ?_) fun _ _ => add_mem
      refine M.induction (fun a m hm => N.induction (fun b n hn => ?_) (by simp +contextual [tmul_add, add_mem]) n) (by simp +contextual [add_tmul, add_mem]) m
      exact Submodule.mem_iSup_of_mem (a + b) (Submodule.subset_span ⟨a, b, m, hm, n, hn, rfl, rfl⟩)
    · refine (exists_tensor_proj M N (.id _) M.smul_mem g).imp fun p hp h x hx => ?_
      refine Submodule.closure_induction (by simp) (fun x y _ _ a b => by rw [map_add, a, b, ite_add_zero]) ?_ hx
      rintro c _ ⟨a, b, m, hm, n, hn, rfl, rfl⟩
      exact hp (Submodule.smul_mem _ c hm) hn
  smul_mem := fun ha hx => smul_mem_of_span hx <| by
    rintro _ ⟨a, b, m, hm, n, hn, rfl, rfl⟩
    exact Submodule.subset_span ⟨_, b, _, M.smul_mem ha hm, n, hn, add_assoc .., rfl⟩

theorem tmul_mem {l : X.G} {m : M} {n : N} (hm : m ∈ M.deg g) (hn : n ∈ N.deg h) (e : g + h = l := by first | rfl | abel | module) :
    m ⊗ₜ n ∈ (M.tensor N).deg l := Submodule.subset_span ⟨g, h, m, hm, n, hn, e, rfl⟩

variable {M N} in
@[simps] def tensorMap {M' N' : X.Mod} (f : M ⟶ M') (f' : N ⟶ N') : M.tensor N ⟶ M'.tensor N' := ⟨map f.hom f'.hom, fun hx => Submodule.apply_mem_span_image_of_mem_span ((map f.hom f'.hom).restrictScalars k) hx |> Submodule.span_mono (by
    rintro _ ⟨_, ⟨a, b, m, hm, n, hn, e, rfl⟩, rfl⟩
    exact ⟨a, b, _, f.map_mem hm, _, f'.map_mem hn, e, rfl⟩)⟩

def homDeg (g : X.G) : Submodule k (M →ₗ[X.A] N) where
  carrier := {f | ∀ h, ∀ m ∈ M.deg h, f m ∈ N.deg (h + g)}
  zero_mem' _ _ _ := zero_mem _
  add_mem' a b h m hm := add_mem (a h m hm) (b h m hm)
  smul_mem' c _ a h m hm := Submodule.smul_mem _ c (a h m hm)

theorem exists_homDeg (u : M →ₗ[X.A] N) (g : X.G) : ∃ v : M →ₗ[X.A] N, ∀ {h m}, m ∈ M.deg h → v m = N.proj (h + g) (u m) := by
  obtain ⟨v, hv⟩ := M.exists_addHom fun h => (N.proj (h + g)).toAddMonoidHom.comp u.toAddMonoidHom
  refine ⟨⟨v.toAddHom, fun a m => ?_⟩, hv⟩
  change v (a • m) = a • v m
  induction a using X.O.induction with
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | mem _ a ha => exact M.induction (fun _ m hm => by simp [hv hm, hv (M.smul_mem ha hm), add_assoc, N.proj_add_smul ha]) (by simp +contextual) m

theorem isInternal_homDeg [f : Module.Finite X.A M] : DirectSum.IsInternal (M.homDeg N) := by
  refine X.isInternal_of_maps (fun S h u => ?_) fun u h => LinearMap.ext <| M.induction
    (fun g m hm => h N (.mk' (· m) fun _ _ => rfl) g fun l _ hu => add_comm g l ▸ hu g m hm) (by simp +contextual)
  choose v hv using M.exists_homDeg N u
  obtain ⟨n, d, m, hm, e⟩ := M.exists_generators f.fg_top
  let t := Finset.univ.biUnion fun i => (N.degrees (u (m i))).image (· - d i)
  suffices u = ∑ g ∈ t, v g from this ▸ sum_mem fun g _ => h g _ fun _ _ hm => hv g hm ▸ N.proj_mem ..
  refine LinearMap.ext_on_range e fun i => ?_
  simp only [LinearMap.sum_apply, hv _ (hm i)]
  refine (N.sum_proj _).symm.trans (Finset.sum_of_injOn (· - d i) sub_left_injective.injOn
    (fun g hg => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩) (fun g _ hg => ?_) (by simp))
  exact by_contra fun z => hg ⟨d i + g, by simpa, by simp⟩

abbrev ihom [Module.Finite X.A M] : X.Mod where
  carrier := M →ₗ[X.A] N
  deg := M.homDeg N
  internal := M.isInternal_homDeg N
  smul_mem ha hf h m hm := N.smul_mem' ha (hf h m hm)

theorem eventually_away (s : X.Form) {x : LocalizedModule (.powers s.val) M}
    (hx : x ∈ ⨆ n : ℕ, ((M.deg (g + n • s.deg)).map ((LocalizedModule.mkLinearMap _ M).restrictScalars k)).comap
      ((LinearMap.lsmul X.A _ (s.val ^ n)).restrictScalars k)) :
    ∀ᶠ n : ℕ in .atTop, ∃ m ∈ M.deg (g + n • s.deg), LocalizedModule.mkLinearMap _ M m = s.val ^ n • x := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    obtain ⟨m, hm, e⟩ := hx
    filter_upwards [Filter.eventually_ge_atTop n] with j h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact ⟨_, M.smul_mem' (X.pow_mem s.mem j) hm (by module), by rw [map_smul, pow_add, mul_smul]; exact congrArg _ e⟩
  | zero => exact .of_forall fun _ => ⟨0, zero_mem _, by simp⟩
  | add x y _ _ a b => exact (a.and b).mono fun _ ⟨⟨m, hm, a⟩, n, hn, b⟩ => ⟨_, add_mem hm hn, by rw [map_add, a, b, smul_add]⟩

abbrev away (s : X.Form) : X.Mod where
  carrier := LocalizedModule (.powers s.val) M
  deg g := ⨆ n : ℕ, ((M.deg (g + n • s.deg)).map ((LocalizedModule.mkLinearMap _ M).restrictScalars k)).comap
    ((LinearMap.lsmul X.A _ (s.val ^ n)).restrictScalars k)
  internal := by
    let φ := LocalizedModule.mkLinearMap (.powers s.val) M
    refine isInternal_of_sum (fun S e => ?_) fun t x hx e g hg => ?_
    · refine LocalizedModule.induction_on ?_
      rintro m ⟨_, n, rfl⟩
      rw [IsLocalizedModule.mk_eq_mk']
      refine M.induction (fun g m hm => e (g - n • s.deg) _ (Submodule.mem_iSup_of_mem n ⟨m, by simpa, ?_⟩))
        (by simp +contextual [IsLocalizedModule.mk'_add, add_mem]) m
      exact (IsLocalizedModule.mk'_cancel' φ m (⟨_, n, rfl⟩ : Submonoid.powers s.val)).symm
    · obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset t).2 fun g hg => M.eventually_away s (hx g hg)).exists
      choose! m hm q using hn
      obtain ⟨⟨_, j, rfl⟩, z⟩ := (IsLocalizedModule.eq_zero_iff (.powers s.val) φ (m := ∑ g ∈ t, m g)).1 <| by
        rw [map_sum, Finset.sum_congr rfl q, ← Finset.smul_sum, e, smul_zero]
      have : s.val ^ j • m g = 0 := M.mem_of_sum_mem (S := ⊥) ((add_right_injective _).comp (add_left_injective _))
        (fun g hg => M.smul_mem (X.pow_mem s.mem j) (hm g hg)) (Finset.smul_sum.symm.trans z) hg
      refine IsLocalizedModule.smul_injective φ (⟨_, j + n, rfl⟩ : Submonoid.powers s.val) ?_
      simp only [Submonoid.mk_smul, pow_add, mul_smul, ← q g hg, ← map_smul, this, map_zero, smul_zero]
  smul_mem := fun {g h a x} ha hx => by
    obtain ⟨n, m, hm, e⟩ := (M.eventually_away s hx).exists
    exact Submodule.mem_iSup_of_mem n ⟨a • m, M.smul_mem' ha hm (add_assoc ..).symm,
      (map_smul (LocalizedModule.mkLinearMap _ M) a m).trans (e ▸ smul_comm a (s.val ^ n) x)⟩

@[simps] def toAway (s : X.Form) : M ⟶ M.away s := ⟨LocalizedModule.mkLinearMap _ M, fun {_ m} h => Submodule.mem_iSup_of_mem 0 ⟨m, by simpa, by simp⟩⟩

end Mod

namespace Map
variable (f : Map Y X)

def Pull (M : Type) [AddCommGroup M] [Module X.A M] : Type := letI := f.ring.toAlgebra; Y.A ⊗[X.A] M

section
variable (M : Type) [AddCommGroup M] [Module X.A M]
instance : AddCommGroup (f.Pull M) := letI := f.ring.toAlgebra; TensorProduct.addCommGroup
instance : Module Y.A (f.Pull M) := letI := f.ring.toAlgebra; TensorProduct.leftModule
instance : Module k' (f.Pull M) := .compHom _ (algebraMap k' Y.A)
instance : IsScalarTower k' Y.A (f.Pull M) := .of_algebraMap_smul fun _ _ => rfl

def toPull : M →ₛₗ[f.ring] f.Pull M :=
  letI := f.ring.toAlgebra
  { toFun m := ((1 : Y.A) ⊗ₜ[X.A] m : Y.A ⊗[X.A] M)
    map_add' _ _ := tmul_add ..
    map_smul' a m := (tmul_smul a (1 : Y.A) m).trans (algebraMap_smul Y.A a _).symm }

variable {M} in
def pullLin {N : Type} [AddCommGroup N] [Module X.A N] (u : M →ₗ[X.A] N) : f.Pull M →ₗ[Y.A] f.Pull N :=
  letI := f.ring.toAlgebra; u.baseChange Y.A

@[simp] theorem pullLin_toPull {N : Type} [AddCommGroup N] [Module X.A N] (u : M →ₗ[X.A] N) (m : M) :
    f.pullLin u (f.toPull M m) = f.toPull N (u m) := rfl
end

abbrev pull (M : X.Mod) : Y.Mod where
  carrier := f.Pull M
  deg l := .span k' {x | ∃ g h, ∃ b ∈ Y.deg g, ∃ m ∈ M.deg h, g + f.deg h = l ∧ b • f.toPull M m = x}
  internal := by
    let _ := f.ring.toAlgebra
    have t (b : Y.A) (m : M) : b ⊗ₜ[X.A] m = b • f.toPull M m := tmul_eq_smul_one_tmul b m
    refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun x => ?_) fun g => ?_
    · refine TensorProduct.inductionOn (R := X.A) (M := Y.A) (N := M) x (fun b m => ?_) fun _ _ => Submodule.add_mem _
      rw [t]
      refine M.induction (fun h m hm => Y.O.induction (fun g b hb => ?_) (fun _ _ a b => by rw [add_smul]; exact add_mem a b) b)
        (fun _ _ a b => by rw [map_add, smul_add]; exact add_mem a b) m
      exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨g, h, b, hb, m, hm, rfl, rfl⟩)
    · obtain ⟨p, hp⟩ : ∃ p : f.Pull M →+ f.Pull M, ∀ {l h b m}, b ∈ Y.deg l → m ∈ M.deg h →
          p (b • f.toPull M m) = if l + f.deg h = g then b • f.toPull M m else 0 :=
        (exists_tensor_proj Y.O M f.deg (fun ha => Y.O.smul_mem (f.map_mem ha)) g).imp fun p hp _ _ b m hb hm => t b m ▸ hp hb hm
      refine ⟨p, fun h x hx => Submodule.closure_induction (by simp) (fun x y _ _ a b => by rw [map_add, a, b, ite_add_zero]) ?_ hx⟩
      rintro c _ ⟨_, _, b, hb, m, hm, rfl, rfl⟩
      rw [← smul_assoc]
      exact hp (Submodule.smul_mem _ c hb) hm
  smul_mem := fun ha hx => smul_mem_of_span hx <| by
    rintro _ ⟨_, h, b, hb, m, hm, rfl, rfl⟩
    exact Submodule.subset_span ⟨_, h, _, Y.mul_mem ha hb rfl, m, hm, add_assoc .., mul_smul ..⟩

@[simps] def pullMap {M N : X.Mod} (u : M ⟶ N) : f.pull M ⟶ f.pull N := ⟨f.pullLin u.hom, fun hx => Submodule.apply_mem_span_image_of_mem_span ((f.pullLin u.hom).restrictScalars k') hx |> Submodule.span_mono (by
    rintro _ ⟨_, ⟨g, h, b, hb, m, hm, e, rfl⟩, rfl⟩
    exact ⟨g, h, b, hb, _, u.map_mem hm, e, by simp⟩)⟩

end Map
end RamanujanBound.Variety
