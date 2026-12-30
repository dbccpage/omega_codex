import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open Function TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {P X : Variety k} {Q : Variety k'} {ι K L : Type} [CommRing K] [Algebra k K] [CommRing L]
  [Algebra k L]

private theorem extend_mem {g : P.G} (u : (P.extend K).A →+* Q.A) (V : Submodule k' Q.A) (h : ∀ z : K, ∀ s ∈ P.deg g, u (z ⊗ₜ s) ∈ V)
    {m : (P.extend K).A} (hm : m ∈ (P.extend K).deg g) : u m ∈ V := by
  obtain ⟨n, rfl⟩ := hm
  induction n with
  | tmul z s => exact h z s s.2
  | add _ _ a b => rw [LinearMap.map_add]; exact (congrArg (· ∈ V) (map_add u _ _)).mpr (add_mem a b)

private theorem irr_le_of_comp (f : Map Q P) (u : (P.extend K).A →+* Q.A) (h : ∀ s, u ((P.extendMap K).ring s) = f.ring s) :
    Q.irr ≤ ((P.extend K).irr.map u).radical := by
  have := f.irr_le
  rwa [← show u.comp (P.extendMap K).ring = f.ring from RingHom.ext h, ← Ideal.map_map] at this

variable (K) in
@[simps] def Map.extend (f : Map P X) [f.Linear] : Map (P.extend K) (X.extend K) :=
  ⟨(Algebra.TensorProduct.map (.id K K) f.alg).toRingHom, f.deg,
    extend_mem _ _ fun z _ h => Submodule.tmul_mem_baseChange_of_mem z (f.map_mem h),
    irr_le_of_comp (f.comp (P.extendMap K)) _ fun _ => rfl⟩

instance (f : Map P X) [f.Linear] : (f.extend K).Linear := ⟨(Algebra.TensorProduct.map (.id K K) f.alg).commutes⟩

variable (P) in
@[simps] def changeMap (φ : K →ₐ[k] L) : Map (P.extend L) (P.extend K) :=
  ⟨(Algebra.TensorProduct.map φ (.id k P.A)).toRingHom, .id _,
    extend_mem _ _ fun z _ h => Submodule.tmul_mem_baseChange_of_mem (φ z) h,
    irr_le_of_comp (P.extendMap L) _ fun s => congrArg (· ⊗ₜ[k] s) (map_one φ)⟩

variable (P) in
@[simps] def specialMap (φ : K →ₐ[k] k) : Map P (P.extend K) :=
  ⟨(Algebra.TensorProduct.productMap ((Algebra.ofId k P.A).comp φ) (.id k P.A)).toRingHom, .id _,
    extend_mem _ _ fun z s h => (Algebra.smul_def (φ z) s ▸ Submodule.smul_mem _ (φ z) h : algebraMap k P.A (φ z) * s ∈ _),
    irr_le_of_comp (.id P) _ (Algebra.TensorProduct.productMap_right_apply _ _)⟩

theorem extend_tmul (z : K) (s : P.A) : z ⊗ₜ[k] s = algebraMap K (P.extend K).A z * (P.extendMap K).ring s :=
  show z ⊗ₜ[k] s = z ⊗ₜ[k] 1 * 1 ⊗ₜ[k] s by simp

@[elab_as_elim] theorem extend_induction {C : (P.extend K).A → Prop} (mul : ∀ z s, C (algebraMap K _ z * (P.extendMap K).ring s))
    (add : ∀ m n, C m → C n → C (m + n)) (m : (P.extend K).A) : C m :=
  TensorProduct.inductionOn (motive := C) m (fun z s => extend_tmul z s ▸ mul z s) add

@[elab_as_elim] theorem extend_deg_induction {C : (P.extend K).A → Prop} {g : P.G} {m : (P.extend K).A} (hm : m ∈ (P.extend K).deg g)
    (mul : ∀ z, ∀ s ∈ P.deg g, C (algebraMap K _ z * (P.extendMap K).ring s)) (add : ∀ m n, C m → C n → C (m + n)) : C m := by
  obtain ⟨n, rfl⟩ := hm
  induction n with
  | tmul z s => exact (congrArg C (extend_tmul z s.1)).mpr (mul z s s.2)
  | add _ _ a b => rw [LinearMap.map_add]; exact add _ _ a b

theorem mem_pt_extendMap (z : (P.extend K).Point) {s : P.A} : s ∈ ((P.extendMap K).pt z).ideal ↔ (P.extendMap K).ring s ∈ z.ideal :=
  ⟨fun h => core_le (X := P) h, fun h => P.O.mem_of_proj_mem fun g => ((P.extendMap K).mem_pt (P.O.proj_mem g s)).2 <|
    P.O.proj_comm (P.extend K).O (P.extendMap K).ring injective_id (fun _ _ => (P.extendMap K).map_mem) g s ▸
      (P.extend K).O.proj_mem_of_mem (S := z.ideal) h g⟩

theorem changeMap_extendMap (φ : K →ₐ[k] L) (s : P.A) : (P.changeMap φ).ring ((P.extendMap K).ring s) = (P.extendMap L).ring s :=
  congrArg (· ⊗ₜ[k] s) (map_one φ)

theorem changeMap_algebraMap (φ : K →ₐ[k] L) (z : K) : (P.changeMap φ).ring (algebraMap K _ z) = algebraMap L _ (φ z) := rfl

theorem specialMap_extendMap (φ : K →ₐ[k] k) (s : P.A) : (P.specialMap φ).ring ((P.extendMap K).ring s) = s :=
  Algebra.TensorProduct.productMap_right_apply _ _ s

theorem specialMap_algebraMap (φ : K →ₐ[k] k) (z : K) : (P.specialMap φ).ring (algebraMap K _ z) = algebraMap k _ (φ z) :=
  Algebra.TensorProduct.productMap_left_apply _ _ z

private theorem irr_le_cut {I : Ideal P.A} {J : Ideal Q.A} [P.Homog I] [Q.Homog J] (f : Map Q P) (h : I ≤ J.comap f.ring) :
    (Q.cut J).irr ≤ ((P.cut I).irr.map (Ideal.quotientMap J f.ring h)).radical :=
  (f.comp (Q.cutMap J)).irr_le.trans_eq (congrArg _ (Ideal.map_map (Ideal.Quotient.mk I) (Ideal.quotientMap J f.ring h)).symm)

variable (P ι) in
structure Family where
  deg : ι → P.G
  den : ι → P.A
  num : ι → P.A
  den_mem (i : ι) : den i ∈ P.deg (deg i)
  num_mem (i : ι) : num i ∈ P.deg (deg i)
  free (i : ι) (x : P.Point) : den i ∈ x.ideal → ∃ j, den j = den i ∧ num j ∉ x.ideal

namespace Family

@[simps] def lines (S : ι → P.System (Fin 2)) : P.Family ι :=
  ⟨fun i => (S i).deg, fun i => (S i).val 0, fun i => (S i).val 1, fun i => (S i).mem 0, fun i => (S i).mem 1, fun i x h => by
    obtain ⟨j, n⟩ := (irr_le_radical_span (S i).form).1 (S i).irr_le x
    fin_cases j
    exacts [(n h).elim, ⟨i, rfl, n⟩]⟩

@[simps] def ofSystems {σ : ι → Type} (S : ∀ i, P.System (σ i)) (o : ∀ i, σ i) : P.Family (Σ i, {s // s ≠ o i}) :=
  ⟨fun i => (S i.1).deg, fun i => (S i.1).val (o i.1), fun i => (S i.1).val i.2, fun i => (S i.1).mem _, fun i => (S i.1).mem _, fun i x h =>
    let ⟨j, n⟩ := (irr_le_radical_span (S i.1).form).1 (S i.1).irr_le x
    ⟨⟨i.1, j, fun e => n (e ▸ h)⟩, rfl, n⟩⟩

variable (F : P.Family ι)

@[simps] def comap (f : Map Q P) : Q.Family ι :=
  ⟨fun i => f.deg (F.deg i), fun i => f.ring (F.den i), fun i => f.ring (F.num i), fun i => f.map_mem (F.den_mem i),
    fun i => f.map_mem (F.num_mem i), fun i x h =>
      (F.free i (f.pt x) ((f.mem_pt (F.den_mem i)).2 h)).imp fun j e => ⟨congrArg _ e.1, (f.mem_pt (F.num_mem j)).not.1 e.2⟩⟩

variable (K) in
abbrev extend : (P.extend K).Family ι := F.comap (P.extendMap K)

@[simps] def form (c : ι → k) (i : ι) : P.Form := ⟨F.deg i, F.num i - c i • F.den i, sub_mem (F.num_mem i) (Submodule.smul_mem _ _ (F.den_mem i))⟩

def ideal (c : ι → k) : Ideal P.A := .span (.range fun i => (F.form c i).val)
instance (c : ι → k) : P.Homog (F.ideal c) := inferInstanceAs (P.Homog (.span _))

theorem mem_zeros {c : ι → k} {x : P.Point} : x ∈ P.zeros (F.ideal c) ↔ ∀ i, F.num i - c i • F.den i ∈ x.ideal :=
  Ideal.span_le.trans Set.range_subset_iff

theorem den_notMem {c : ι → k} {x : P.Point} (h : x ∈ P.zeros (F.ideal c)) (i : ι) : F.den i ∉ x.ideal := fun m => by
  obtain ⟨j, e, n⟩ := F.free i x m
  exact n (by simpa [e] using add_mem (F.mem_zeros.1 h j) (x.ideal.smul_of_tower_mem (c j) m))

theorem form_comap [Algebra k k'] (f : Map Q P) [f.Linear] (c : ι → k) (i : ι) :
    ((F.comap f).form (fun i => algebraMap k k' (c i)) i).val = f.ring (F.form c i).val := by
  simp only [form_val, comap_num, comap_den, Algebra.smul_def, map_sub, map_mul, Map.Linear.commutes]

theorem ideal_comap [Algebra k k'] (f : Map Q P) [f.Linear] (c : ι → k) :
    (F.comap f).ideal (fun i => algebraMap k k' (c i)) = (F.ideal c).map f.ring := by
  simp only [ideal, form_comap, Ideal.map_span, ← Set.range_comp, comp_def]

theorem ideal_le_ker {E : Type} [CommRing E] (g : P.A →+* E) {c : ι → k} (h : ∀ i, g (F.num i) = g (algebraMap k _ (c i)) * g (F.den i)) :
    F.ideal c ≤ RingHom.ker g := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp [Algebra.smul_def, h])

theorem ideal_le_comap (G : Q.Family ι) (g : P.A →+* Q.A) {c : ι → k} {d : ι → k'} (num : ∀ i, g (F.num i) = G.num i) (den : ∀ i, g (F.den i) = G.den i)
    (h : ∀ i, g (algebraMap k _ (c i)) = algebraMap k' _ (d i)) : F.ideal c ≤ (G.ideal d).comap g :=
  Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, by simp [Algebra.smul_def, h, num, den]⟩)

abbrev special (c : ι → k) : Variety k := P.cut (F.ideal c)

abbrev fibre (a : ι → K) : Variety K := (F.extend K).special a

abbrev fibreMap (a : ι → K) : Map (F.fibre a) P := (P.extendMap K).comp (cutMap _ _)
instance (a : ι → K) : (F.fibreMap a).Linear := ⟨fun c => congrArg (cutMap _ _).ring (Map.Linear.commutes (f := P.extendMap K) c)⟩

abbrev fibreTo (a : ι → K) (f : Map P X) [f.Linear] : Map (F.fibre a) (X.extend K) := (f.extend K).comp (cutMap _ _)

@[simps deg] def change (φ : K →ₐ[k] L) {a : ι → K} {b : ι → L} (h : ∀ i, φ (a i) = b i) : Map (F.fibre b) (F.fibre a) :=
  have l := (F.extend K).ideal_le_comap (F.extend L) (P.changeMap φ).ring (c := a) (d := b) (fun _ => changeMap_extendMap ..)
    (fun _ => changeMap_extendMap ..) fun i => by rw [changeMap_algebraMap, h]
  ⟨Ideal.quotientMap _ (P.changeMap φ).ring l, .id _, by rintro g _ ⟨s, hs, rfl⟩; exact ⟨_, (P.changeMap φ).map_mem hs, rfl⟩, irr_le_cut _ l⟩

@[simps deg] def specialise (φ : K →ₐ[k] k) {a : ι → K} {c : ι → k} (h : ∀ i, φ (a i) = c i) : Map (F.special c) (F.fibre a) :=
  have l := (F.extend K).ideal_le_comap F (P.specialMap φ).ring (c := a) (d := c) (fun _ => specialMap_extendMap ..)
    (fun _ => specialMap_extendMap ..) fun i => by rw [specialMap_algebraMap, h]
  ⟨Ideal.quotientMap _ (P.specialMap φ).ring l, .id _, by rintro g _ ⟨s, hs, rfl⟩; exact ⟨_, (P.specialMap φ).map_mem hs, rfl⟩, irr_le_cut _ l⟩

variable {a : ι → K} {b : ι → L} {c : ι → k}

theorem fibre_num (a : ι → K) (i : ι) : (F.fibreMap a).ring (F.num i) = algebraMap K _ (a i) * (F.fibreMap a).ring (F.den i) :=
  (Ideal.Quotient.eq (I := (F.extend K).ideal a) (x := (F.extend K).num i) (y := algebraMap K _ (a i) * (F.extend K).den i)).2
    (Ideal.subset_span ⟨i, by simp only [form_val, Algebra.smul_def]⟩)

@[elab_as_elim] theorem fibre_induction {C : (F.fibre a).A → Prop} (mul : ∀ z s, C (algebraMap K _ z * (F.fibreMap a).ring s))
    (add : ∀ m n, C m → C n → C (m + n)) (m : (F.fibre a).A) : C m := by
  obtain ⟨m⟩ := m
  induction m using extend_induction with
  | mul z s => exact mul z s
  | add _ _ a b => exact add _ _ a b

theorem fibre_ext {E : Type} [CommRing E] {u v : (F.fibre a).A →+* E} (h : ∀ z, u (algebraMap K _ z) = v (algebraMap K _ z))
    (h' : ∀ s, u ((F.fibreMap a).ring s) = v ((F.fibreMap a).ring s)) : u = v :=
  RingHom.ext (F.fibre_induction (fun z s => by rw [map_mul, map_mul, h, h']) fun _ _ a b => by rw [map_add, map_add, a, b])

theorem exists_fibre_lift {E : Type} [CommRing E] (ψ : K →+* E) (φ : P.A →+* E) (e : ∀ c, ψ (algebraMap k K c) = φ (algebraMap k _ c))
    (h : ∀ i, φ (F.num i) = ψ (a i) * φ (F.den i)) :
    ∃ g : (F.fibre a).A →+* E, (∀ z, g (algebraMap K _ z) = ψ z) ∧ ∀ s, g ((F.fibreMap a).ring s) = φ s := by
  let := (φ.comp (algebraMap k _)).toAlgebra
  let g : (P.extend K).A →+* E := (Algebra.TensorProduct.productMap (R := k) ⟨ψ, e⟩ ⟨φ, fun _ => rfl⟩).toRingHom
  have l (z) : g (algebraMap K _ z) = ψ z := Algebra.TensorProduct.productMap_left_apply _ _ z
  have r (s) : g ((P.extendMap K).ring s) = φ s := Algebra.TensorProduct.productMap_right_apply _ _ s
  exact ⟨Ideal.Quotient.lift _ g ((F.extend K).ideal_le_ker g fun i => by rw [comap_num, comap_den, l, r, r, h]), l, r⟩

theorem change_algebraMap (φ : K →ₐ[k] L) (h : ∀ i, φ (a i) = b i) (z : K) : (F.change φ h).ring (algebraMap K _ z) = algebraMap L _ (φ z) := rfl

theorem change_fibreMap (φ : K →ₐ[k] L) (h : ∀ i, φ (a i) = b i) (s : P.A) : (F.change φ h).ring ((F.fibreMap a).ring s) = (F.fibreMap b).ring s :=
  congrArg (cutMap _ _).ring (changeMap_extendMap φ s)

theorem specialise_algebraMap (φ : K →ₐ[k] k) (h : ∀ i, φ (a i) = c i) (z : K) : (F.specialise φ h).ring (algebraMap K _ z) = algebraMap k _ (φ z) :=
  congrArg (cutMap _ _).ring (specialMap_algebraMap φ z)

theorem specialise_fibreMap (φ : K →ₐ[k] k) (h : ∀ i, φ (a i) = c i) (s : P.A) : (F.specialise φ h).ring ((F.fibreMap a).ring s) = (P.cutMap _).ring s :=
  congrArg (cutMap _ _).ring (specialMap_extendMap φ s)

@[simp] theorem fibreMap_comp_change (φ : K →ₐ[k] L) (h : ∀ i, φ (a i) = b i) : (F.fibreMap a).comp (F.change φ h) = F.fibreMap b :=
  Map.ext (RingHom.ext (F.change_fibreMap φ h)) rfl

@[simp] theorem fibreMap_comp_specialise (φ : K →ₐ[k] k) (h : ∀ i, φ (a i) = c i) : (F.fibreMap a).comp (F.specialise φ h) = P.cutMap _ :=
  Map.ext (RingHom.ext (F.specialise_fibreMap φ h)) rfl

theorem specialise_surjective (φ : K →ₐ[k] k) (h : ∀ i, φ (a i) = c i) : Surjective (F.specialise φ h).ring := by
  rintro ⟨s⟩
  exact ⟨_, F.specialise_fibreMap φ h s⟩

theorem ker_specialise (φ : K →ₐ[k] k) (h : ∀ i, φ (a i) = c i) :
    RingHom.ker (F.specialise φ h).ring = (RingHom.ker φ).map (algebraMap K (F.fibre a).A) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 fun z (hz : φ z = 0) => ?_)
  · set J := (RingHom.ker φ).map (algebraMap K (F.fibre a).A)
    let g := (Ideal.Quotient.mk J).comp (F.fibreMap a).ring
    have e (z : K) : g (algebraMap k P.A (φ z)) = Ideal.Quotient.mk J (algebraMap K _ z) := Ideal.Quotient.eq.2 <| by
      rw [Map.Linear.commutes (f := F.fibreMap a), ← map_sub]
      exact Ideal.mem_map_of_mem _ (by simp)
    have l : F.ideal c ≤ RingHom.ker g := F.ideal_le_ker g fun i => by
      rw [← h, e]
      exact congrArg (Ideal.Quotient.mk J) (F.fibre_num a i)
    let u : (F.special c).A →+* _ := Ideal.Quotient.lift _ g l
    have : u.comp (F.specialise φ h).ring = Ideal.Quotient.mk J :=
      F.fibre_ext (fun z => (congrArg u (F.specialise_algebraMap φ h z)).trans (e z)) fun s => congrArg u (F.specialise_fibreMap φ h s)
    exact fun m (hm : _ = _) => Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← this, RingHom.comp_apply, hm, map_zero])
  · exact (F.specialise_algebraMap φ h z).trans (by rw [hz, map_zero])

def FlatAt (M : Type) [AddCommGroup M] [Module P.A M] (c : ι → k) : Prop :=
  ∀ l : List ι, l.Nodup → (∀ i, i ∈ l) → P.RegularSeq M (l.map fun i => (F.form c i).val)

theorem flatAt_of_list [IsNoetherianRing P.A] {M : Type} [AddCommGroup M] [Module P.A M] [Module.Finite P.A M] {l : List ι} (n : l.Nodup)
    (m : ∀ i, i ∈ l) (h : P.RegularSeq M (l.map fun i => (F.form c i).val)) : F.FlatAt M c := fun _ n' m' =>
  h.perm (((List.perm_ext_iff_of_nodup n n').2 fun i => iff_of_true (m i) (m' i)).map _)

theorem ofList_form {l : List ι} (m : ∀ i, i ∈ l) : Ideal.ofList (l.map fun i => (F.form c i).val) = F.ideal c :=
  congrArg Ideal.span (by ext; simp [m])

end Family
end RamanujanBound.Variety
