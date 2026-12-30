import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs

open ChangeOfWeight Filter

noncomputable section
namespace IntegralDuality
namespace CocycleCohomologyTransfer
open Classicality

section
variable {S : Type} [CommRing S] {C C' : NonnegCochainComplex S}

theorem mk_zero {D : NonnegCochainComplex S} {j : ℕ} (v : LinearMap.ker (D.d j)) : (Submodule.Quotient.mk v : ComplexCohomology D j) = 0 ↔ v.1 ∈ D.B j :=
  Submodule.Quotient.mk_eq_zero ((D.B j).submoduleOf (LinearMap.ker (D.d j)))

theorem mk_eq {D : NonnegCochainComplex S} {j : ℕ} (v w : LinearMap.ker (D.d j)) :
    (Submodule.Quotient.mk v : ComplexCohomology D j) = Submodule.Quotient.mk w ↔ v.1 - w.1 ∈ D.B j :=
  Submodule.Quotient.eq ((D.B j).submoduleOf (LinearMap.ker (D.d j)))

theorem cohomologyMap_mk₄ (f : NonnegCochainMap C C') (j : ℕ) (v : LinearMap.ker (C.d j)) :
    hm f j (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f.cocycleMap₃ j v) := rfl

theorem hm_surjective_of_cocycles (f : NonnegCochainMap C C') (j : ℕ)
    (h : ∀ z' : C'.X j, C'.d j z' = 0 → ∃ z : C.X j, C.d j z = 0 ∧ f.f j z - z' ∈ C'.B j) :
    Function.Surjective (hm f j) := by
  intro y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨z, hz, hb⟩ := h a.1 a.2
  exact ⟨Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 hz⟩, (mk_eq (f.cocycleMap₃ j ⟨z, LinearMap.mem_ker.2 hz⟩) a).2 hb⟩

theorem hm_injective_of_cocycles (f : NonnegCochainMap C C') (j : ℕ) (h : ∀ z : C.X j, C.d j z = 0 → f.f j z ∈ C'.B j → z ∈ C.B j) :
    Function.Injective (hm f j) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hy' := (mk_zero (f.cocycleMap₃ j a)).1 hy
  exact (mk_zero a).2 (h a.1 a.2 hy')

theorem exists_cocycle_of_surjective_cohomologyMap (f : NonnegCochainMap C C') (j : ℕ) (hs : Function.Surjective (hm f j)) (z' : C'.X j) (hz : C'.d j z' = 0) :
    ∃ z : C.X j, C.d j z = 0 ∧ f.f j z - z' ∈ C'.B j := by
  obtain ⟨y, hy⟩ := hs (Submodule.Quotient.mk ⟨z', LinearMap.mem_ker.2 hz⟩)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨a.1, a.2, (mk_eq (f.cocycleMap₃ j a) ⟨z', LinearMap.mem_ker.2 hz⟩).1 hy⟩

theorem mem_coboundaries_of_injective_cohomologyMap (f : NonnegCochainMap C C') (j : ℕ) (hi : Function.Injective (hm f j)) (z : C.X j) (hz : C.d j z = 0)
    (hb : f.f j z ∈ C'.B j) : z ∈ C.B j := by
  have h0 : hm f j (Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 hz⟩) = hm f j 0 :=
    ((mk_zero (f.cocycleMap₃ j ⟨z, LinearMap.mem_ker.2 hz⟩)).2 hb).trans (map_zero _).symm
  exact (mk_zero ⟨z, LinearMap.mem_ker.2 hz⟩).1 (hi h0)
end

section
variable {S S' : Type} [CommRing S] [CommRing S']

theorem B_map {D : NonnegCochainComplex S'} {D' : NonnegCochainComplex S} (e : ∀ j, D.X j ≃+ D'.X j) (he : ∀ j v, e (j + 1) (D.d j v) = D'.d j (e j v)) :
    ∀ j v, v ∈ D.B j ↔ e j v ∈ D'.B j
  | 0, v => by
    simp only [NonnegCochainComplex.B, Submodule.mem_bot]
    exact ⟨fun h => by rw [h, map_zero], fun h => (e 0).injective (h.trans (map_zero _).symm)⟩
  | k + 1, v => by
    simp only [NonnegCochainComplex.B, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨e k y, (he k y).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨(e k).symm y, (e (k + 1)).injective ?_⟩
      rw [he, AddEquiv.apply_symm_apply]; exact hy

theorem cyc_map {D : NonnegCochainComplex S'} {D' : NonnegCochainComplex S} (e : ∀ j, D.X j ≃+ D'.X j) (he : ∀ j v, e (j + 1) (D.d j v) = D'.d j (e j v))
    (j : ℕ) (v : D.X j) : D.d j v = 0 ↔ D'.d j (e j v) = 0 := by
  rw [← he, (e (j + 1)).map_eq_zero_iff]

theorem bij_transfer {D₁ D₁' : NonnegCochainComplex S'} {D₂ D₂' : NonnegCochainComplex S} (e : ∀ j, D₁.X j ≃+ D₂.X j)
    (he : ∀ j v, e (j + 1) (D₁.d j v) = D₂.d j (e j v)) (e' : ∀ j, D₁'.X j ≃+ D₂'.X j)
    (he' : ∀ j v, e' (j + 1) (D₁'.d j v) = D₂'.d j (e' j v)) (f₁ : NonnegCochainMap D₁ D₁') (f₂ : NonnegCochainMap D₂ D₂')
    (hf : ∀ j v, e' j (f₁.f j v) = f₂.f j (e j v)) (j : ℕ) (hb : Function.Bijective (hm f₁ j)) :
    Function.Bijective (hm f₂ j) := by
  refine ⟨hm_injective_of_cocycles f₂ j fun z hz hB => ?_, hm_surjective_of_cocycles f₂ j fun z' hz' => ?_⟩
  · have hz1 : D₁.d j ((e j).symm z) = 0 := by
      rw [cyc_map e he, AddEquiv.apply_symm_apply]; exact hz
    have h1 : f₁.f j ((e j).symm z) ∈ D₁'.B j := by
      rw [B_map e' he', hf, AddEquiv.apply_symm_apply]; exact hB
    have := (B_map e he j _).1 (mem_coboundaries_of_injective_cohomologyMap f₁ j hb.1 _ hz1 h1)
    rwa [AddEquiv.apply_symm_apply] at this
  · have hz1 : D₁'.d j ((e' j).symm z') = 0 := by
      rw [cyc_map e' he', AddEquiv.apply_symm_apply]; exact hz'
    obtain ⟨z, hz, hB⟩ := exists_cocycle_of_surjective_cohomologyMap f₁ j hb.2 _ hz1
    refine ⟨e j z, (cyc_map e he j z).1 hz, ?_⟩
    have := (B_map e' he' j _).1 hB
    rwa [map_sub, hf, AddEquiv.apply_symm_apply] at this
end

section
variable {S : Type} [CommRing S] {C C' : NonnegCochainComplex S}

theorem bij_of_bij (f : NonnegCochainMap C C') (hb : ∀ j, Function.Bijective (f.f j)) (j : ℕ) : Function.Bijective (hm f j) := by
  let e : ∀ j, C.X j ≃+ C'.X j := fun j => AddEquiv.ofBijective (f.f j).toAddMonoidHom (hb j)
  have he : ∀ j v, e (j + 1) (C.d j v) = C'.d j (e j v) := fun j v => f.comm j v
  refine ⟨hm_injective_of_cocycles f j fun z hz hB => (B_map e he j z).2 hB, hm_surjective_of_cocycles f j fun z' hz' => ?_⟩
  obtain ⟨z, rfl⟩ := (hb j).2 z'
  exact ⟨z, (cyc_map e he j z).2 hz', by rw [sub_self]; exact Submodule.zero_mem _⟩

theorem card_mid {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (α : A →+ B) (β : B →+ C)
    (h : ∀ b, β b = 0 → ∃ a, α a = b) [Finite A] [Finite C] : Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  classical
  let s : C → B := fun c => if h : ∃ b, β b = c then h.choose else 0
  have hs : ∀ b, β (s (β b)) = β b := fun b => by
    have h1 : ∃ b', β b' = β b := ⟨b, rfl⟩
    simp only [s, dif_pos h1]; exact h1.choose_spec
  have hk : ∀ b, β (b - s (β b)) = 0 := fun b => by rw [map_sub, hs, sub_self]
  let t : B → A := fun b => (h _ (hk b)).choose
  have ht : ∀ b, α (t b) = b - s (β b) := fun b => (h _ (hk b)).choose_spec
  have hinj : Function.Injective fun b => (β b, t b) := by
    intro b b' e
    simp only [Prod.mk.injEq] at e
    have := ht b
    rw [e.2, ht b', e.1] at this
    exact (sub_left_inj.1 this).symm
  have : Finite B := Finite.of_injective _ hinj
  refine ⟨this, ?_⟩
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, mul_comm] at this
  exact this

theorem hc_mid {X Y Z : NonnegCochainComplex S} (a : NonnegCochainMap X Y) (b : NonnegCochainMap Y Z) (ha : ∀ j, Function.Injective (a.f j))
    (hb : ∀ j, Function.Surjective (b.f j)) (hab : ∀ j v, b.f j v = 0 → ∃ w, a.f j w = v) (j : ℕ)
    (y : ComplexCohomology Y j) (hy : hm b j y = 0) : ∃ x, hm a j x = y := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz' : Y.d j z = 0 := hz
  have h1 : b.f j z ∈ Z.B j := (mk_zero (b.cocycleMap₃ j ⟨z, hz⟩)).1 hy
  have key : ∀ w : X.X j, a.f j w = z → ∃ x, hm a j x = Submodule.Quotient.mk ⟨z, hz⟩ := fun w hw => by
    have hw' : X.d j w = 0 := ha (j + 1) (by rw [map_zero, a.comm, hw]; exact hz')
    exact ⟨Submodule.Quotient.mk ⟨w, LinearMap.mem_ker.2 hw'⟩, congrArg Submodule.Quotient.mk (Subtype.ext hw)⟩
  cases j with
  | zero =>
    have : b.f 0 z = 0 := (Submodule.mem_bot S).1 h1
    obtain ⟨w, hw⟩ := hab 0 z this
    exact key w hw
  | succ k =>
    obtain ⟨c, hc⟩ := LinearMap.mem_range.1 h1
    obtain ⟨c', rfl⟩ := hb k c
    have h2 : b.f (k + 1) (z - Y.d k c') = 0 := by rw [map_sub, b.comm, hc, sub_self]
    obtain ⟨w, hw⟩ := hab _ _ h2
    have hw' : X.d (k + 1) w = 0 := ha (k + 2) (by rw [map_zero, a.comm, hw, map_sub, Y.dd, sub_zero]; exact hz')
    refine ⟨Submodule.Quotient.mk ⟨w, LinearMap.mem_ker.2 hw'⟩, (mk_eq (a.cocycleMap₃ _ ⟨w, LinearMap.mem_ker.2 hw'⟩) ⟨z, hz⟩).2 ?_⟩
    show a.f (k + 1) w - z ∈ Y.B (k + 1)
    rw [hw, sub_sub_cancel_left]
    exact LinearMap.mem_range.2 ⟨-c', by rw [map_neg]⟩
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)

theorem bdd_mid {T₁ T₂ T₃ : ComplexTower₂ R} (a : ∀ n i, NonnegCochainMap (T₁.X n i) (T₂.X n i)) (b : ∀ n i, NonnegCochainMap (T₂.X n i) (T₃.X n i))
    (ha : ∀ n i j, Function.Injective ((a n i).f j)) (hb : ∀ n i j, Function.Surjective ((b n i).f j))
    (hab : ∀ n i j v, (b n i).f j v = 0 → ∃ w, (a n i).f j w = v) (h₁ : T₁.Bdd U) (h₃ : T₃.Bdd U) : T₂.Bdd U := by
  intro i j
  obtain ⟨c₁, hc₁⟩ := h₁ i j
  obtain ⟨c₃, hc₃⟩ := h₃ i j
  refine ⟨c₁ * c₃, ?_⟩
  filter_upwards [hc₁, hc₃] with n hn₁ hn₃
  have := hn₁.1; have := hn₃.1
  have := card_mid (hm (a n i) j).toAddMonoidHom (hm (b n i) j).toAddMonoidHom
    (fun y hy => hc_mid (a n i) (b n i) (ha n i) (hb n i) (hab n i) j y hy)
  exact ⟨this.1, this.2.trans (Nat.mul_le_mul hn₁.2 hn₃.2)⟩

theorem hm_tr_refl_apply (T : ComplexTower₂ R) (n i j : ℕ) (v : ComplexCohomology (T.X n i) j) : hm (T.tr n (le_refl i)) j v = v := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact congrArg Submodule.Quotient.mk (Subtype.ext (T.tr_id n i j a.1))

theorem comp_lm (hL : T.TwLaw) {T₁ T₂ T₃ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₃) (h : T₁.Hom T₃)
    (H : ∀ i, ∃ (i' : ℕ) (h₁ : f.σ (g.σ i) ≤ i') (h₂ : h.σ i ≤ i'), ∀ n j v,
      (g.f n i).f j ((f.f n (g.σ i)).f j ((T₁.tr n h₁).f j v)) = (h.f n i).f j ((T₁.tr n h₂).f j v)) (j : ℕ) (x : T₁.L U j) :
    g.lm U j (f.lm U j x) = h.lm U j x := by
  refine (hL R U).1 T₁ T₂ T₃ f g h (fun i => ?_) j x
  obtain ⟨i', h₁, h₂, hH⟩ := H i
  refine ⟨i', h₁, h₂, Filter.Eventually.of_forall fun n j v => ?_⟩
  rw [cohomologyMap_comp₅, cohomologyMap_comp₅, cohomologyMap_comp₅]
  exact cohomologyMap_congr₃ _ _ j (hH n j) v
end

section
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (U : Ultrafilter ℕ) {ρ : ∀ n, R' n →+* R n}
open AdditiveComplexMapCohomology AdditiveTowerMapLimit

theorem lE_nat {T₁ T₂ : ComplexTower₂ R'} {T₁' T₂' : ComplexTower₂ R} (E₁ : SemilinearTowerEquiv ρ T₁ T₁') (E₂ : SemilinearTowerEquiv ρ T₂ T₂') (σ : ℕ → ℕ) (mono : Monotone σ)
    (f : ∀ n i, NonnegCochainMap (T₁.X n (σ i)) (T₂.X n i))
    (hf : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (f n i).f j ((T₁.tr n (mono h)).f j v) = (T₂.tr n h).f j ((f n i').f j v))
    (g : ∀ n i, NonnegCochainMap (T₁'.X n (σ i)) (T₂'.X n i))
    (hg : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (g n i).f j ((T₁'.tr n (mono h)).f j v) = (T₂'.tr n h).f j ((g n i').f j v))
    (hfg : ∀ n i j v, E₂.e n i j ((f n i).f j v) = (g n i).f j (E₁.e n (σ i) j v)) (j : ℕ) (x : T₁.L U j) :
    lE U E₂ j ((⟨σ, mono, f, hf⟩ : T₁.Hom T₂).lm U j x) = (⟨σ, mono, g, hg⟩ : T₁'.Hom T₂').lm U j (lE U E₁ j x) := by
  refine Subtype.ext (funext fun i => ?_)
  show huE U E₂ i j (upH U (fun n => f n i) j (x.1 (σ i))) = upH U (fun n => g n i) j (huE U E₁ (σ i) j (x.1 (σ i)))
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 (σ i))
  rw [← ha]
  refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
  show hc E₂ n i j (hm (f n i) j (a n)) = hm (g n i) j (hc E₁ n (σ i) j (a n))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (a n)
  rw [← hb]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (hfg n i j b.1))
end

end CocycleCohomologyTransfer
end IntegralDuality

end
