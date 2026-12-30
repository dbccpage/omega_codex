import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps

noncomputable section
namespace RamanujanBound.Variety.Family
open Function TensorProduct

private theorem flat_of_pushout {K L B C : Type} [CommRing K] [CommRing L] [CommRing B] [CommRing C] [Algebra K B] {φ : K →+* L} (flat : φ.Flat)
    (u : B →+* C) (v : L →+* C) (e : ∀ z, v (φ z) = u (algebraMap K B z))
    (ext : ∀ g : C →+* C, (∀ b, g (u b) = u b) → (∀ z, g (v z) = v z) → g = .id C)
    (lift : ∀ (E : Type) [CommRing E] (α : B →+* E) (β : L →+* E), (∀ z, α (algebraMap K B z) = β (φ z)) →
      ∃ g : C →+* E, g.comp u = α ∧ ∀ z, g (v z) = β z) : u.Flat := by
  let := φ.toAlgebra
  let := (u.comp (algebraMap K B)).toAlgebra
  have : Module.Flat K L := flat
  let f := (Algebra.TensorProduct.productMap (R := K) ⟨u, fun _ => rfl⟩ ⟨v, e⟩).toRingHom
  have hf (b z) : f (b ⊗ₜ z) = u b * v z := rfl
  obtain ⟨g, l, r⟩ := lift (B ⊗[K] L) (algebraMap _ _) Algebra.TensorProduct.includeRight.toRingHom
    fun z => (Algebra.TensorProduct.includeRight.commutes z).symm
  have l (b) : g (u b) = b ⊗ₜ 1 := congr($l b)
  have i : LeftInverse g f := fun m => by induction m <;> simp_all
  have s := ext (f.comp g) (by simp [l, hf]) (by simp [r, hf])
  convert ((RingHom.flat_algebraMap_iff (R := B) (S := B ⊗[K] L)).2 inferInstance).comp
    (.of_bijective (f := f) ⟨i.injective, fun c => ⟨g c, congr($s c)⟩⟩)
  ext; simp [hf]

private theorem seqAt_retract {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B) (σ : B →+* A) {T : Submonoid A} {U : Submonoid B}
    (l : T ≤ U.comap ι) {J : Ideal B} (e : ∀ b, ι (σ b) - b ∈ J) {s : List B} (h : SeqAt T A (J.map σ) (s.map σ)) : SeqAt U B J s := by
  induction s generalizing J with
  | nil => trivial
  | cons a s ih =>
    refine ⟨regAt_ring.2 fun m hm => ?_, ih (fun b => Ideal.mem_sup_left (e b)) (by simpa [Ideal.map_sup, Ideal.map_span] using h.2)⟩
    obtain ⟨b, hb, h⟩ := regAt_ring.1 h.1 (σ m) (by simpa using Ideal.mem_map_of_mem σ hm)
    have : J.map σ ≤ J.comap ι := Ideal.map_le_iff_le_comap.2 fun c hc => by simpa using add_mem (e c) hc
    exact ⟨ι b, l hb, by simpa [mul_sub] using J.sub_mem (this h) (J.mul_mem_left (ι b) (e m))⟩

section
variable {k : Type} [CommRing k] {P : Variety k} {ι K L : Type} (F : P.Family ι) {c : ι → k} [CommRing K] [Algebra k K] [CommRing L] [Algebra k L]
  {a : ι → K} {b : ι → L}

theorem fibre_irr (a : ι → K) : (F.fibre a).irr = P.irr.map (F.fibreMap a).ring := Ideal.map_map ..

instance (φ : K →ₐ[k] L) (h : ∀ i, φ (a i) = b i) : (F.change φ h).Affine := ⟨by
  rw [fibre_irr, fibre_irr, Ideal.map_map, ← F.fibreMap_comp_change φ h]
  exact Ideal.le_radical⟩

instance (φ : K →ₐ[k] k) (h : ∀ i, φ (a i) = c i) : (F.specialise φ h).Affine := ⟨by
  rw [fibre_irr, Ideal.map_map, ← Map.comp_ring, F.fibreMap_comp_specialise φ h]
  exact Ideal.le_radical⟩

theorem flat_change (φ : K →ₐ[k] L) (h : ∀ i, φ (a i) = b i) (flat : φ.toRingHom.Flat) : (F.change φ h).ring.Flat := by
  refine flat_of_pushout flat _ (algebraMap L _) (fun z => (F.change_algebraMap φ h z).symm)
    (fun g l r => F.fibre_ext r fun s => by rw [← F.change_fibreMap φ h, l]; rfl) fun E _ α β e => ?_
  have e : ∀ z, α (algebraMap K _ z) = β (φ z) := e
  obtain ⟨g, l, r⟩ := F.exists_fibre_lift (a := b) β (α.comp (F.fibreMap a).ring)
    (fun c => by rw [RingHom.comp_apply, Map.Linear.commutes, e, φ.commutes]) fun i => by rw [RingHom.comp_apply, fibre_num, map_mul, e, h]; rfl
  exact ⟨g, F.fibre_ext (fun z => by rw [RingHom.comp_apply, change_algebraMap, l, e]) fun s => by rw [RingHom.comp_apply, change_fibreMap, r]; rfl, l⟩

end

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {ι K : Type} {F : P.Family ι} {c : ι → k}

section
variable [CommRing K] [Algebra k K] [IsNoetherianRing K] {a : ι → K} {t : K} (h : F.FlatAt P.A c) (φ : K →ₐ[k] k) (e : ∀ i, φ (a i) = c i)
  (ker : ∀ z, φ z = 0 ↔ t ∣ z) (reg : IsSMulRegular K t)
include h e ker reg

private theorem seqAt_arc {l : List ι} (n : l.Nodup) (all : ∀ i, i ∈ l) {z : (P.extend K).Point} (hz : ∀ i, ((F.extend K).form a i).val ∈ z.ideal)
    (ht : algebraMap K _ t ∈ z.ideal) :
    SeqAt z.ideal.primeCompl (P.extend K).A ⊥ (l.map (fun i => ((F.extend K).form a i).val) ++ [algebraMap K _ t]) := by
  refine Point.seqAt_perm ?_ (List.perm_append_singleton ..).symm (List.forall_mem_cons.2 ⟨ht, List.forall_mem_map.2 fun i _ => hz i⟩)
  have near (b) : (P.extendMap K).ring ((P.specialMap φ).ring b) - b ∈ Ideal.span {algebraMap K (P.extend K).A t} := by
    induction b using extend_induction with
    | mul u s =>
      rw [map_mul, specialMap_algebraMap, specialMap_extendMap, map_mul, Map.Linear.commutes, ← sub_mul, ← map_sub]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (map_dvd _ ((ker _).1 (by simp))))
    | add _ _ a b => rw [map_add, map_add, add_sub_add_comm]; exact add_mem a b
  have form (i) : (P.specialMap φ).ring ((F.extend K).form a i).val = (F.form c i).val := by
    simp only [form_val, comap_num, comap_den, Algebra.smul_def, map_sub, map_mul, specialMap_algebraMap, specialMap_extendMap, e]
  refine ⟨regAt_bot.2 fun m hm => ⟨1, Submonoid.one_mem _, ?_⟩, seqAt_retract (T := ((P.extendMap K).pt z).ideal.primeCompl) (P.extendMap K).ring _
    (U := z.ideal.primeCompl) (fun _ => (mem_pt_extendMap z).not.1) (fun b => Ideal.mem_sup_right (near b)) ?_⟩
  · have : IsSMulRegular (K ⊗[k] P.A) t := Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.1 reg)
    rw [algebraMap_smul] at hm
    rw [one_smul]
    exact this.right_eq_zero_of_smul hm
  · have := regularSeq_iff_seqAt.1 (h l n all) ((P.extendMap K).pt z) <| Ideal.span_le.2 <| List.forall_mem_map.2 fun i _ =>
      (mem_pt_extendMap z).2 (form i ▸ (z.ideal.sub_mem_iff_left (hz i)).1 (z.ideal.span_singleton_le_iff_mem.2 ht (near _)))
    simpa only [bot_sup_eq, Ideal.map_span, Set.image_singleton, specialMap_algebraMap, (ker t).2 dvd_rfl, map_zero, Ideal.span_singleton_zero,
      List.map_map, comp_def, form] using this

theorem FlatAt.curve [Finite ι] : (F.fibre a).RegularSeq (F.fibre a).A [algebraMap K _ t] := by
  obtain ⟨l, n, all⟩ := Finite.exists_univ_list ι
  refine regularSeq_iff_seqAt.2 fun y hy => ⟨regAt_bot.2 ?_, trivial⟩
  rintro ⟨m⟩ hm
  have E := ideal_pt_cut _ _ y
  have := (seqAt_append.1 (seqAt_arc h φ e ker reg n all (z := (cutMap _ _).pt y) ((F.extend K).mem_zeros.1 ((range_pt_cut _ _).subset ⟨y, rfl⟩))
    (E.ge (hy (Ideal.subset_span (List.mem_singleton_self _)))))).2.1
  rw [bot_sup_eq, ofList_form _ all] at this
  obtain ⟨b, hb, l⟩ := regAt_ring.1 this m (Ideal.Quotient.eq_zero_iff_mem.1 hm)
  exact ⟨Ideal.Quotient.mk _ b, fun m => hb (E.ge m), Ideal.Quotient.eq_zero_iff_mem.2 l⟩

theorem FlatAt.extend_local [IsLocalRing K] : (F.extend K).FlatAt (P.extend K).A a := by
  refine fun l n all => regularSeq_iff_seqAt.2 fun x hx => ?_
  obtain ⟨z, hz, m⟩ := x.exists_special
  rw [ofList_form _ all] at hx
  exact (seqAt_append.1 (seqAt_arc h φ e ker reg n all ((F.extend K).mem_zeros.1 (mem_zeros_of_le hx hz))
    (m t fun u => (u.map φ).ne_zero ((ker t).2 dvd_rfl)))).1.mono fun _ n m => n (hz m)

end

private def constant : PowerSeries k →ₐ[k] k := ⟨PowerSeries.constantCoeff, by simp⟩

theorem FlatAt.arc [Finite ι] (h : F.FlatAt P.A c) {a : ι → PowerSeries k} (e : ∀ i, (a i).constantCoeff = c i) :
    (F.fibre a).RegularSeq (F.fibre a).A [algebraMap (PowerSeries k) _ .X] :=
  h.curve constant e (fun _ => PowerSeries.X_dvd_iff.symm) (mul_right_injective₀ PowerSeries.X_ne_zero)

theorem FlatAt.extend (h : F.FlatAt P.A c) {a : ι → PowerSeries k} (e : ∀ i, (a i).constantCoeff = c i) :
    (F.extend (PowerSeries k)).FlatAt (P.extend (PowerSeries k)).A a :=
  h.extend_local constant e (fun _ => PowerSeries.X_dvd_iff.symm) (mul_right_injective₀ PowerSeries.X_ne_zero)

end RamanujanBound.Variety.Family
