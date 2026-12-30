import Gln.GaussianModel.Ramanujan.Variety.Defs

noncomputable section
namespace RamanujanBound
open DirectSum
variable {k : Type} [CommRing k]

theorem isInternal_of_proj {G M : Type*} [DecidableEq G] [AddCommGroup M] [Module k M] {deg : G → Submodule k M}
    (span : ⨆ g, deg g = ⊤) (proj : ∀ g, ∃ p : M →+ M, ∀ h, ∀ m ∈ deg h, p m = if h = g then m else 0) : IsInternal deg := by
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun g => Submodule.disjoint_def.2 fun m hm h => ?_) span
  obtain ⟨p, hp⟩ := proj g
  rw [← show p m = m by simpa using hp g m hm]
  rw [iSup_subtype'] at h
  exact Submodule.iSup_induction _ (motive := (p · = 0)) h (fun i x hx => by simp [hp _ _ hx, i.2]) (by simp) (by simp +contextual)

namespace Variety
variable {X : Variety k}

namespace Mod
variable (M : X.Mod) {N : X.Mod} {g h : X.G} {a : X.A}

def proj (g : X.G) : M →ₗ[k] M := (M.deg g).subtype ∘ₗ DirectSum.component k _ _ g ∘ₗ (decomposeLinearEquiv M.deg).toLinearMap

theorem proj_apply (m : M) : M.proj g m = decompose M.deg m g := rfl
@[simp] theorem proj_mem (g : X.G) (m : M) : M.proj g m ∈ M.deg g := (decompose M.deg m g).2

@[elab_as_elim] theorem induction {P : M → Prop} (mem : ∀ g, ∀ m ∈ M.deg g, P m) (add : ∀ m n, P m → P n → P (m + n)) (m : M) : P m :=
  Decomposition.inductionOn M.deg (mem 0 0 (zero_mem _)) (fun m => mem _ _ m.2) add m

theorem iSup_deg : ⨆ g, M.deg g = ⊤ := M.internal.submodule_iSup_eq_top

open Classical in
def degrees (m : M) : Finset X.G := (decompose M.deg m).support

@[simp] theorem mem_degrees {m : M} : g ∈ M.degrees m ↔ M.proj g m ≠ 0 := by simp [degrees, proj_apply]
theorem sum_proj (m : M) : ∑ g ∈ M.degrees m, M.proj g m = m := by classical exact sum_support_decompose M.deg m

theorem proj_of_mem {m : M} (hm : m ∈ M.deg g) : M.proj g m = m := decompose_of_mem_same _ hm
theorem proj_of_ne {m : M} (hm : m ∈ M.deg h) (n : h ≠ g) : M.proj g m = 0 := decompose_of_mem_ne _ hm n
theorem proj_eq_ite {m : M} (hm : m ∈ M.deg h) (g : X.G) : M.proj g m = if h = g then m else 0 := by
  split_ifs with e
  exacts [M.proj_of_mem (e ▸ hm), M.proj_of_ne hm e]

theorem mem_iff_proj {m : M} : m ∈ M.deg g ↔ M.proj g m = m := ⟨M.proj_of_mem, fun e => e ▸ M.proj_mem g m⟩
theorem deg_unique {m : M} (hg : m ∈ M.deg g) (hh : m ∈ M.deg h) (n : m ≠ 0) : g = h :=
  by_contra fun e => n (by rw [← M.proj_of_mem hh, M.proj_of_ne hg e])

theorem smul_mem' {m : M} {l : X.G} (ha : a ∈ X.deg g) (hm : m ∈ M.deg h) (e : g + h = l := by first | rfl | abel | module) :
    a • m ∈ M.deg l := e ▸ M.smul_mem ha hm

theorem _root_.RamanujanBound.Variety.mul_mem (X : Variety k) {g h l : X.G} {a b : X.A} (ha : a ∈ X.deg g) (hb : b ∈ X.deg h)
    (e : g + h = l := by first | rfl | abel | module) : a * b ∈ X.deg l := X.O.smul_mem' ha hb e

theorem _root_.RamanujanBound.Variety.one_mem (X : Variety k) : 1 ∈ X.deg 0 := SetLike.one_mem_graded _
theorem _root_.RamanujanBound.Variety.pow_mem (X : Variety k) {g : X.G} {a : X.A} (ha : a ∈ X.deg g) (n : ℕ) : a ^ n ∈ X.deg (n • g) :=
  SetLike.pow_mem_graded n ha

theorem proj_comm {k' : Type} [CommRing k'] {Y : Variety k'} (N : Y.Mod) {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F)
    {e : X.G → Y.G} (he : e.Injective) (hf : ∀ g, ∀ m ∈ M.deg g, f m ∈ N.deg (e g)) (g : X.G) (m : M) :
    N.proj (e g) (f m) = f (M.proj g m) := by
  induction m using M.induction with
  | mem h m hm => simp [N.proj_eq_ite (hf h m hm), M.proj_eq_ite hm, he.eq_iff, apply_ite f]
  | add m n hm hn => simp [hm, hn]

variable {M} in
@[simp] theorem proj_hom (f : M ⟶ N) (g : X.G) (m : M) : N.proj g (f m) = f (M.proj g m) :=
  M.proj_comm N f.hom Function.injective_id (fun _ _ => f.map_mem) g m

theorem proj_add_smul (ha : a ∈ X.deg g) (h : X.G) (m : M) : M.proj (g + h) (a • m) = a • M.proj h m :=
  M.proj_comm M (LinearMap.lsmul X.A M a) (add_right_injective g) (fun _ _ => M.smul_mem ha) h m

theorem proj_smul (ha : a ∈ X.deg g) (h : X.G) (m : M) : M.proj h (a • m) = a • M.proj (h - g) m := by
  simpa using M.proj_add_smul ha (h - g) m

theorem proj_smul_right {m : M} (hm : m ∈ M.deg g) (h : X.G) (a : X.A) : M.proj h (a • m) = X.O.proj (h - g) a • m := by
  simpa using X.O.proj_comm M (LinearMap.toSpanSingleton X.A M m) (add_left_injective g) (fun _ _ ha => M.smul_mem ha hm) (h - g) a

variable {M} in
theorem exists_preimage (f : M ⟶ N) {n : N} (hn : n ∈ N.deg g) (h : ∃ m, f m = n) : ∃ m ∈ M.deg g, f m = n := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨M.proj g m, M.proj_mem .., by rw [← proj_hom, N.proj_of_mem hn]⟩

variable {S T : Submodule X.A M}

theorem proj_mem_of_mem [h : M.Homog S] {m : M} (hm : m ∈ S) (g : X.G) : M.proj g m ∈ S := h.out g hm
theorem homog_of_proj (h : ∀ g, ∀ m ∈ S, M.proj g m ∈ S) : M.Homog S := ⟨h⟩
theorem mem_of_proj_mem {m : M} (h : ∀ g, M.proj g m ∈ S) : m ∈ S := M.sum_proj m ▸ sum_mem fun g _ => h g

theorem mem_of_sum_mem [M.Homog S] {ι : Type*} {e : ι → X.G} (he : e.Injective) {t : Finset ι} {x : ι → M} (hx : ∀ i ∈ t, x i ∈ M.deg (e i))
    (h : ∑ i ∈ t, x i ∈ S) {i : ι} (hi : i ∈ t) : x i ∈ S := by
  have := M.proj_mem_of_mem h (e i)
  rwa [map_sum, t.sum_eq_single_of_mem i hi fun j hj n => M.proj_of_ne (hx j hj) (he.ne n), M.proj_of_mem (hx i hi)] at this

theorem exists_addHom {V : Type*} [AddCommMonoid V] (u : X.G → M →+ V) : ∃ v : M →+ V, ∀ {g m}, m ∈ M.deg g → v m = u g m :=
  ⟨(toAddMonoid fun g => (u g).comp (M.deg g).subtype.toAddMonoidHom).comp (decomposeAddEquiv M.deg).toAddMonoidHom,
    fun hm => by simp [decompose_of_mem M.deg hm]⟩

theorem le_of_homog [M.Homog S] (h : ∀ g, ∀ m ∈ M.deg g, m ∈ S → m ∈ T) : S ≤ T := fun m hm =>
  M.mem_of_proj_mem fun g => h g _ (M.proj_mem g m) (M.proj_mem_of_mem hm g)

theorem homog_span {s : Set M} (h : ∀ m ∈ s, ∃ g, m ∈ M.deg g) : M.Homog (.span X.A s) := by
  refine M.homog_of_proj fun g m hm => ?_
  obtain ⟨n, a, v, rfl⟩ := Submodule.mem_span_set'.1 hm
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨l, hl⟩ := h _ (v i).2
  rw [M.proj_smul_right hl]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (v i).2)

theorem homog_of_le (h : ∀ T : Submodule X.A M, (∀ g, ∀ m ∈ M.deg g, m ∈ S → m ∈ T) → S ≤ T) : M.Homog S := by
  convert M.homog_span (s := {m | m ∈ S ∧ ∃ g, m ∈ M.deg g}) fun _ h => h.2
  exact le_antisymm (h _ fun g m a b => Submodule.subset_span ⟨b, g, a⟩) (Submodule.span_le.2 fun _ h => h.1)

instance : M.Homog (no_index ⊥) := M.homog_of_proj (by simp)
instance : M.Homog (no_index ⊤) := M.homog_of_proj (by simp)
instance [M.Homog S] [M.Homog T] : M.Homog (no_index (S ⊓ T)) := M.homog_of_proj fun g _ h => ⟨M.proj_mem_of_mem h.1 g, M.proj_mem_of_mem h.2 g⟩

instance [M.Homog S] [M.Homog T] : M.Homog (no_index (S ⊔ T)) := M.homog_of_le fun _ h =>
  sup_le (M.le_of_homog fun g m a b => h g m a (Submodule.mem_sup_left b)) (M.le_of_homog fun g m a b => h g m a (Submodule.mem_sup_right b))

instance {ι : Sort*} {S : ι → Submodule X.A M} [∀ i, M.Homog (S i)] : M.Homog (no_index (⨆ i, S i)) := M.homog_of_le fun _ h =>
  iSup_le fun i => M.le_of_homog fun g m a b => h g m a (Submodule.mem_iSup_of_mem i b)

instance {ι : Sort*} {S : ι → Submodule X.A M} [∀ i, M.Homog (S i)] : M.Homog (no_index (⨅ i, S i)) := M.homog_of_proj fun g m h => by
  rw [Submodule.mem_iInf] at h ⊢
  exact fun i => M.proj_mem_of_mem (h i) g

instance (f : M ⟶ N) [M.Homog S] : N.Homog (no_index (S.map f.hom)) := N.homog_of_proj <| by
  rintro g _ ⟨m, h, rfl⟩
  exact ⟨_, M.proj_mem_of_mem h g, by simp⟩

instance (f : N ⟶ M) [M.Homog S] : N.Homog (no_index (S.comap f.hom)) := N.homog_of_proj fun g _ h => by simpa using M.proj_mem_of_mem (S := S) h g
instance (f : M ⟶ N) : M.Homog (no_index f.hom.ker) := inferInstanceAs (M.Homog (.comap f.hom ⊥))
instance (f : M ⟶ N) : N.Homog (no_index f.hom.range) := by rw [← Submodule.map_top]; infer_instance

instance (I : Ideal X.A) [h : X.Homog I] : X.O.Homog I := ⟨by convert h.out; exact Subsingleton.elim ..⟩
theorem _root_.RamanujanBound.Variety.Homog.of_mod {I : Ideal X.A} (h : X.O.Homog I) : X.Homog I := ⟨by convert h.out; exact Subsingleton.elim ..⟩

instance homog_smul (I : Ideal X.A) [X.Homog I] [M.Homog S] : M.Homog (no_index (I • S)) := M.homog_of_le fun T h =>
  Submodule.smul_le.2 fun a ha => M.le_of_homog (S := S) (T := T.comap (LinearMap.lsmul X.A M a)) fun _ m hm hS =>
    X.O.le_of_homog (S := I) (T := T.comap (LinearMap.toSpanSingleton X.A M m))
      (fun _ _ hb hI => h _ _ (M.smul_mem hb hm) (Submodule.smul_mem_smul hI hS)) ha

instance [M.Homog S] [M.Homog T] : X.Homog (no_index (S.colon T)) := .of_mod <| X.O.homog_of_proj fun g a ha => Submodule.mem_colon.2 <|
  M.le_of_homog (S := T) (T := S.comap (LinearMap.lsmul X.A M (X.O.proj g a))) fun h m hm hT => by
    simpa [M.proj_smul_right hm] using M.proj_mem_of_mem (Submodule.mem_colon.1 ha m hT) (g + h)

instance : X.Homog (Module.annihilator X.A M) := by
  convert (inferInstance : X.Homog ((⊥ : Submodule X.A M).colon (⊤ : Submodule X.A M)))
  ext; simp [Module.mem_annihilator, Submodule.mem_colon]

theorem exists_generators [M.Homog S] (h : S.FG) :
    ∃ (n : ℕ) (d : Fin n → X.G) (v : Fin n → M), (∀ i, v i ∈ M.deg (d i)) ∧ Submodule.span X.A (.range v) = S := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ m : s, M.degrees m)
  refine ⟨n, fun i => (e.symm i).2, fun i => M.proj (e.symm i).2 (e.symm i).1, by simp, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact M.proj_mem_of_mem (hs.le (Submodule.subset_span (e.symm i).1.2)) _
  · refine hs.ge.trans (Submodule.span_le.2 fun m hm => ?_)
    rw [SetLike.mem_coe, ← M.sum_proj m]
    exact sum_mem fun g hg => Submodule.subset_span ⟨e ⟨⟨m, hm⟩, g, hg⟩, by beta_reduce; rw [e.symm_apply_apply]⟩

end Mod

variable {I J : Ideal X.A}

instance : X.Homog ⊥ := ⟨.bot _⟩
instance : X.Homog ⊤ := ⟨.top _⟩
instance [h : X.Homog I] [h' : X.Homog J] : X.Homog (I ⊓ J) := ⟨h.out.inf h'.out⟩
instance [h : X.Homog I] [h' : X.Homog J] : X.Homog (I ⊔ J) := ⟨h.out.sup h'.out⟩
instance [h : X.Homog I] [h' : X.Homog J] : X.Homog (I * J) := ⟨h.out.mul h'.out⟩
instance {ι : Sort*} {I : ι → Ideal X.A} [h : ∀ i, X.Homog (I i)] : X.Homog (⨆ i, I i) := ⟨.iSup fun i => (h i).out⟩
instance {ι : Sort*} {I : ι → Ideal X.A} [h : ∀ i, X.Homog (I i)] : X.Homog (⨅ i, I i) := ⟨.iInf fun i => (h i).out⟩

instance [X.Homog I] (n : ℕ) : X.Homog (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; infer_instance
  | succ n _ => rw [pow_succ]; infer_instance

theorem homog_span (X : Variety k) {s : Set X.A} (h : ∀ a ∈ s, ∃ g, a ∈ X.deg g) : X.Homog (.span s) := .of_mod (X.O.homog_span h)

instance (s : X.Form) : X.Homog (.span {s.val}) := X.homog_span fun _ h => ⟨_, h ▸ s.mem⟩
instance {ι : Type*} (s : ι → X.Form) : X.Homog (.span (.range fun i => (s i).val)) := X.homog_span (Set.forall_mem_range.2 fun i => ⟨_, (s i).mem⟩)

namespace Form
instance instOne : One X.Form := ⟨0, 1, X.one_mem⟩
instance instMul : Mul X.Form := ⟨fun s t => ⟨s.deg + t.deg, s.val * t.val, X.mul_mem s.mem t.mem⟩⟩
instance instPowNat : Pow X.Form ℕ := ⟨fun s n => ⟨n • s.deg, s.val ^ n, X.pow_mem s.mem n⟩⟩
@[simp] theorem val_one : (1 : X.Form).val = 1 := rfl
@[simp] theorem deg_one : (1 : X.Form).deg = 0 := rfl
@[simp] theorem val_mul (s t : X.Form) : (s * t).val = s.val * t.val := rfl
@[simp] theorem deg_mul (s t : X.Form) : (s * t).deg = s.deg + t.deg := rfl
@[simp] theorem val_pow (s : X.Form) (n : ℕ) : (s ^ n).val = s.val ^ n := rfl
@[simp] theorem deg_pow (s : X.Form) (n : ℕ) : (s ^ n).deg = n • s.deg := rfl

instance : CommMonoid X.Form :=
  Function.Injective.commMonoid (fun s : X.Form => (Multiplicative.ofAdd s.deg, s.val))
    (fun _ _ h => Form.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) rfl (fun _ _ => rfl) fun _ _ => rfl

@[simp] theorem val_prod {ι : Type*} (t : Finset ι) (s : ι → X.Form) : (∏ i ∈ t, s i).val = ∏ i ∈ t, (s i).val := by
  induction t using Finset.cons_induction <;> simp [*]
@[simp] theorem deg_prod {ι : Type*} (t : Finset ι) (s : ι → X.Form) : (∏ i ∈ t, s i).deg = ∑ i ∈ t, (s i).deg := by
  induction t using Finset.cons_induction <;> simp [*]
end Form

theorem le_of_forms [X.Homog I] (h : ∀ s : X.Form, s.val ∈ I → s.val ∈ J) : I ≤ J :=
  X.O.le_of_homog (S := I) fun g a ha => h ⟨g, a, ha⟩

theorem exists_form [X.Homog I] (h : ¬ I ≤ J) : ∃ s : X.Form, s.val ∈ I ∧ s.val ∉ J := by
  contrapose! h
  exact le_of_forms h

theorem exists_forms [X.Homog I] (h : I.FG) : ∃ (n : ℕ) (s : Fin n → X.Form), Ideal.span (.range fun i => (s i).val) = I := by
  obtain ⟨n, d, v, hv, e⟩ := X.O.exists_generators (S := I) h
  exact ⟨n, fun i => ⟨d i, v i, hv i⟩, e⟩

instance {k' : Type} [CommRing k'] {Y : Variety k'} (f : Map Y X) [X.Homog I] : Y.Homog (I.map f.ring) := .of_mod <|
  Y.O.homog_of_le fun _ h => Ideal.map_le_iff_le_comap.2 <| le_of_forms fun s hs => h _ _ (f.map_mem s.mem) (Ideal.mem_map_of_mem _ hs)

def core (X : Variety k) (I : Ideal X.A) : Ideal X.A := (I.homogeneousCore X.deg).toIdeal

instance : X.Homog (X.core I) := ⟨(I.homogeneousCore X.deg).isHomogeneous⟩
theorem core_le : X.core I ≤ I := Ideal.toIdeal_homogeneousCore_le ..
theorem mem_core {g : X.G} {a : X.A} (h : a ∈ X.deg g) : a ∈ X.core I ↔ a ∈ I :=
  ⟨(core_le ·), Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨g, h⟩⟩
@[simp] theorem le_core [X.Homog I] : I ≤ X.core J ↔ I ≤ J := ⟨(·.trans core_le), fun h => le_of_forms fun s hs => (mem_core s.mem).2 (h hs)⟩
@[simp] theorem core_eq [X.Homog I] : X.core I = I := le_antisymm core_le (le_core.2 le_rfl)

theorem _root_.RamanujanBound.exists_linearOrder (G : Type) [AddCommGroup G] [IsAddTorsionFree G] : ∃ _ : LinearOrder G, IsOrderedAddMonoid G := by
  let ι := Module.Free.ChooseBasisIndex ℚ (DivisibleHull G)
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let b := Module.Free.chooseBasis ℚ (DivisibleHull G)
  let f (g : G) : Lex (ι →₀ ℚ) := toLex (b.repr g)
  let o := LinearOrder.lift' f (toLex.injective.comp (b.repr.injective.comp DivisibleHull.coe_injective))
  exact ⟨o, Function.Injective.isOrderedAddMonoid f (by simp [f]) .rfl⟩

theorem isPrime_of_forms [X.Homog I] (n : I ≠ ⊤) (h : ∀ s t : X.Form, s.val * t.val ∈ I → s.val ∈ I ∨ t.val ∈ I) : I.IsPrime := by
  obtain ⟨o, _⟩ := exists_linearOrder X.G
  have key (d : DecidableEq X.G) (_ : GradedRing X.deg) (hI : I.IsHomogeneous X.deg) : I.IsPrime := by
    obtain rfl := Subsingleton.elim d o.toDecidableEq
    let _ := o.toDecidableEq
    exact hI.isPrime_of_homogeneous_mem_or_mem n fun ⟨_, a⟩ ⟨_, b⟩ => h ⟨_, _, a⟩ ⟨_, _, b⟩
  exact key X.dec X.graded Homog.out

instance [h : I.IsPrime] : (X.core I).IsPrime :=
  isPrime_of_forms (ne_top_of_le_ne_top h.ne_top core_le) fun s t m => by simpa [mem_core s.mem, mem_core t.mem] using h.mem_or_mem (core_le m)

instance [X.Homog I] : X.Homog I.radical := .of_mod <| X.O.homog_of_proj fun g a ha => by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at ha ⊢
  exact fun P ⟨h, _⟩ => core_le (X.O.proj_mem_of_mem (S := X.core P) (ha ⟨le_core.2 h, inferInstance⟩) g)

@[simps] def Point.of (P : Ideal X.A) [P.IsPrime] (h : ¬ X.irr ≤ P) : X.Point := ⟨X.core P, by simpa⟩

namespace Map
variable {k' : Type} [CommRing k'] {Y : Variety k'} (f : Map Y X) {y : Y.Point}

def pt (y : Y.Point) : X.Point := .of (y.ideal.comap f.ring) (f.irr_not_le y)

theorem mem_pt {g : X.G} {a : X.A} (h : a ∈ X.deg g) : a ∈ (f.pt y).ideal ↔ f.ring a ∈ y.ideal := mem_core h
theorem le_pt [X.Homog I] : I ≤ (f.pt y).ideal ↔ I.map f.ring ≤ y.ideal := le_core.trans Ideal.map_le_iff_le_comap.symm
theorem zeros_map [X.Homog I] : Y.zeros (I.map f.ring) = f.pt ⁻¹' X.zeros I := Set.ext fun _ => f.le_pt.symm
@[gcongr] theorem pt_mono {y z : Y.Point} (h : y ≤ z) : f.pt y ≤ f.pt z := f.le_pt.2 ((f.le_pt.1 le_rfl).trans h)

end Map
end Variety
end RamanujanBound
