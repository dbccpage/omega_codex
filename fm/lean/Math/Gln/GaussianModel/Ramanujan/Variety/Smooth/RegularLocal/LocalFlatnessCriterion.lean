import Mathlib

namespace RamanujanBound.RegularLocal
open IsLocalRing RingTheory.Sequence TensorProduct Function Submodule
variable {R N F : Type} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F] {K L : Submodule R F} {I J : Ideal R}
  {l : List R}

variable (N) in
def TorFree (K : Submodule R F) : Prop := ∀ t : N ⊗[R] K, K.subtype.lTensor N t = 0 → t = 0

theorem TorFree.injective (h : TorFree N K) : Injective (K.subtype.lTensor N) := (injective_iff_map_eq_zero _).2 h

abbrev into (K : Submodule R F) (v : F) : Ideal R := K.comap (LinearMap.toSpanSingleton R F v)

theorem lTensor_inclusion (h : K ≤ L) (t : N ⊗[R] K) : L.subtype.lTensor N ((inclusion h).lTensor N t) = K.subtype.lTensor N t := by
  rw [← LinearMap.lTensor_comp_apply]; rfl

theorem exists_into (v : F) {t : N ⊗[R] K} (h : (inclusion (le_sup_left : K ≤ K ⊔ R ∙ v)).lTensor N t = 0) :
    ∃ u, (into K v).subtype.lTensor N u = 0 ∧ ((LinearMap.toSpanSingleton R F v).submoduleComap K).lTensor N u = t := by
  let f : into K v →ₗ[R] K × R := ((LinearMap.toSpanSingleton R F v).submoduleComap K).prod (into K v).subtype
  let g : K × R →ₗ[R] ↥(K ⊔ R ∙ v) :=
    (inclusion le_sup_left).coprod (-LinearMap.toSpanSingleton R _ ⟨v, mem_sup_right (mem_span_singleton_self v)⟩)
  have hg (p : K × R) : (g p).1 = p.1 - p.2 • v := by simp [g, sub_eq_add_neg]
  have e : Exact f g := fun p => by
    rw [Subtype.ext_iff, hg, ZeroMemClass.coe_zero, sub_eq_zero]
    exact ⟨fun h => ⟨⟨p.2, show p.2 • v ∈ K from h ▸ p.1.2⟩, Prod.ext (Subtype.ext h.symm) rfl⟩, by rintro ⟨c, rfl⟩; rfl⟩
  have s : Surjective g := fun ⟨w, hw⟩ => by
    obtain ⟨k, hk, _, m, rfl⟩ := mem_sup.1 hw
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
    exact ⟨(⟨k, hk⟩, -c), Subtype.ext (by simp [hg])⟩
  obtain ⟨u, hu⟩ := (lTensor_exact N e s ((LinearMap.inl R K R).lTensor N t)).1 (by rwa [← LinearMap.lTensor_comp_apply, LinearMap.coprod_inl])
  refine ⟨u, ?_, ?_⟩
  · simpa [← LinearMap.lTensor_comp_apply, f] using congrArg ((LinearMap.snd R K R).lTensor N) hu
  · simpa [← LinearMap.lTensor_comp_apply, f] using congrArg ((LinearMap.fst R K R).lTensor N) hu

theorem TorFree.eq_zero {v : F} (c : TorFree N (into K v)) {t : N ⊗[R] K}
    (h : (inclusion (le_sup_left : K ≤ K ⊔ R ∙ v)).lTensor N t = 0) : t = 0 := by
  obtain ⟨u, hu, rfl⟩ := exists_into v h
  rw [c u hu, map_zero]

theorem torFree_of_steps {G : Set F} (hG : span R G = ⊤) (h : ∀ s ⊆ G, ∀ v ∈ G, TorFree N (into (K ⊔ span R s) v)) : TorFree N K := by
  classical
  intro t ht
  let D (L : Submodule R F) : Prop := ∃ h : K ≤ L, (inclusion h).lTensor N t = 0
  have mono {L L'} (le : L ≤ L') : D L → D L' := fun ⟨h, e⟩ => ⟨h.trans le, by
    have := congrArg ((inclusion le).lTensor N) e
    rwa [map_zero, ← LinearMap.lTensor_comp_apply] at this⟩
  obtain ⟨Q, fg, d⟩ : ∃ Q : Submodule R F, Q.FG ∧ D (K ⊔ Q) := by
    obtain ⟨P, fg, le, y, hy⟩ := exists_fg_le_eq_rTensor_inclusion (TensorProduct.comm R N K t)
    obtain ⟨Q, le', fg', e⟩ := eq_zero_of_fg_of_subtype_eq_zero fg (t := y) (by
      have := congrArg (K.subtype.rTensor N) hy
      rw [LinearMap.rTensor_comm, ht, map_zero, ← LinearMap.rTensor_comp_apply] at this
      exact this.symm)
    refine ⟨Q, fg', le_sup_left, (TensorProduct.comm ..).injective ?_⟩
    have := congrArg ((inclusion (le_sup_right : Q ≤ K ⊔ Q)).rTensor N) e
    rw [← LinearMap.rTensor_comm, hy]
    rwa [map_zero, ← LinearMap.rTensor_comp_apply] at this ⊢
  obtain ⟨q, rfl⟩ := fg
  obtain ⟨s, hs, le⟩ := subset_span_finite_of_subset_span (R := R) (s := G) (t := q) (by simp [hG])
  replace d := mono (sup_le_sup_left (span_le.2 le) K) d
  clear le
  induction s using Finset.induction with
  | empty =>
    obtain ⟨_, e⟩ := mono (L' := K) (by simp) d
    exact (LinearMap.lTensor_id_apply ..).symm.trans e
  | insert v s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨_, e⟩ := mono (L' := K ⊔ span R s ⊔ R ∙ v) (by rw [Finset.coe_insert, span_insert, sup_assoc, sup_comm (R ∙ v)]) d
    exact ih hs.2 ⟨le_sup_left, (h s hs.2 v hs.1).eq_zero (by rwa [← LinearMap.lTensor_comp_apply])⟩

theorem torFree_top : TorFree N (⊤ : Submodule R F) := fun _ => (LinearEquiv.lTensor N topEquiv).map_eq_zero_iff.1

theorem torFree_ofList (h : IsWeaklyRegular N l) : TorFree N (Ideal.ofList l) := by
  induction l using List.reverseRecOn with
  | nil => rw [Ideal.ofList_nil]; exact fun _ _ => Subsingleton.elim ..
  | append_singleton l a ih =>
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem] at h
    rw [Ideal.ofList_append, Ideal.ofList_singleton]
    replace ih := ih h.1
    replace h := h.2
    generalize Ideal.ofList l = I at *
    let i := (inclusion (le_sup_left : I ≤ I ⊔ .span {a})).lTensor N
    let b : ↥(I ⊔ .span {a}) := ⟨a, mem_sup_right (mem_span_singleton_self a)⟩
    have split (t) : ∃ u n, t = i u + n ⊗ₜ b := by
      induction t with
      | tmul n c =>
        obtain ⟨k, hk, _, m, e⟩ := mem_sup.1 c.2
        obtain ⟨r, rfl⟩ := mem_span_singleton.1 m
        exact ⟨n ⊗ₜ ⟨k, hk⟩, r • n, by rw [LinearMap.lTensor_tmul, smul_tmul, ← tmul_add]; exact congrArg _ (Subtype.ext e.symm)⟩
      | add _ _ p q =>
        obtain ⟨u, n, rfl⟩ := p
        obtain ⟨u', n', rfl⟩ := q
        exact ⟨u + u', n + n', by rw [map_add, add_tmul]; abel⟩
    have mem (u : N ⊗[R] I) : TensorProduct.rid R N (I.subtype.lTensor N u) ∈ I • (⊤ : Submodule R N) := by
      induction u with
      | tmul n c => exact smul_mem_smul c.2 trivial
      | add _ _ p q => simpa using add_mem p q
    have back {n : N} (hn : n ∈ I • (⊤ : Submodule R N)) : n ⊗ₜ b ∈ i.range := by
      refine smul_induction_on hn (fun r hr n _ => ⟨n ⊗ₜ ⟨r * a, I.mul_mem_right a hr⟩, by rw [smul_tmul]; rfl⟩) fun _ _ p q => ?_
      rw [add_tmul]; exact add_mem p q
    intro t ht
    obtain ⟨w, rfl⟩ : t ∈ i.range := by
      obtain ⟨u, n, rfl⟩ := split t
      refine add_mem ⟨u, rfl⟩ (back (h n ((Submodule.add_mem_iff_right _ (mem u)).1 ?_)))
      have := congrArg (TensorProduct.rid R N) ht
      rw [map_add, map_add, lTensor_inclusion, map_zero] at this
      exact this ▸ zero_mem _
    rw [ih w (by rwa [lTensor_inclusion] at ht), map_zero]

variable (S : Type) [CommRing S] [Algebra R S] [Module S N] [IsScalarTower R S N]

theorem torFree_iff_of_isUnit {b : R} (u : IsUnit (algebraMap R S b)) (le : K ≤ L) (h : ∀ v ∈ L, b • v ∈ K) : TorFree N K ↔ TorFree N L := by
  let m : L →ₗ[R] K := (LinearMap.lsmul R F b).restrict h
  have cancel {E : Submodule R F} {t : N ⊗[R] E} (e : (b • LinearMap.id (R := R)).lTensor N t = 0) : t = 0 :=
    u.smul_eq_zero.1 (by simpa using e)
  refine ⟨fun k t ht => cancel ?_, fun k t ht => cancel ?_⟩
  · change (inclusion le ∘ₗ m).lTensor N t = 0
    rw [LinearMap.lTensor_comp_apply, k (m.lTensor N t), map_zero]
    rw [← LinearMap.lTensor_comp_apply, show K.subtype ∘ₗ m = b • L.subtype from rfl]
    simp [ht]
  · change (m ∘ₗ inclusion le).lTensor N t = 0
    rw [LinearMap.lTensor_comp_apply, k _ ((lTensor_inclusion le t).trans ht), map_zero]

variable [IsLocalRing S] [IsNoetherianRing S] [Module.Finite S N] [IsNoetherianRing R]

theorem TorFree.of_regular {a : R} (h : TorFree N (I ⊔ R ∙ a)) (m : algebraMap R S a ∈ maximalIdeal S) (le : into I a ≤ I) : TorFree N I := by
  have : Module.Finite S (N ⊗[R] I) := .equiv (AlgebraTensorModule.cancelBaseChange R S S N I)
  let T := (AlgebraTensorModule.lTensor S N I.subtype).ker
  refine fun t ht => (eq_bot_of_le_smul_of_le_jacobson_bot _ T (IsNoetherian.noetherian T) (fun t ht => ?_) (maximalIdeal_le_jacobson _)).le ht
  obtain ⟨u, hu, rfl⟩ := exists_into a (h _ ((lTensor_inclusion _ t).trans ht))
  convert smul_mem_smul m (show (inclusion le).lTensor N u ∈ T from (lTensor_inclusion le u).trans hu)
  rw [algebraMap_smul, ← LinearMap.smul_apply, ← LinearMap.lTensor_smul]
  congr 2
  exact LinearMap.ext fun c => Subtype.ext (mul_comm c.1 a)

theorem torFree_of_class (P : Ideal R → Prop)
    (H : ∀ I, P I → TorFree N I ∨ ∃ a ∉ I, algebraMap R S a ∈ maximalIdeal S ∧ P (I ⊔ .span {a}) ∧ P (into I a)) (h : P I) : TorFree N I := by
  induction I using IsNoetherian.induction with | hgt I ih => ?_
  obtain t | ⟨a, n, m, p, q⟩ := H I h
  · exact t
  have t := ih (I ⊔ R ∙ a) (lt_sup_iff_notMem.2 n) p
  by_cases le : into I a ≤ I
  · exact t.of_regular S m le
  · exact fun u hu => (ih _ (lt_of_le_not_ge (fun _ => Ideal.mul_mem_right a I) le) q).eq_zero (t _ ((lTensor_inclusion _ u).trans hu))

theorem flat_of_torFree [IsLocalRing R] [IsLocalHom (algebraMap R S)] (h : TorFree N (maximalIdeal R)) : Module.Flat R N := by
  refine Module.Flat.iff_lTensor_injective'.2 fun I => (torFree_of_class S (fun _ => True) (fun I _ => ?_) trivial).injective
  obtain rfl | n := eq_or_ne I ⊤
  · exact .inl torFree_top
  obtain rfl | lt := (le_maximalIdeal n).eq_or_lt
  · exact .inl h
  obtain ⟨a, m, n⟩ := SetLike.exists_of_lt lt
  exact .inr ⟨a, n, map_nonunit _ a m, trivial, trivial⟩

theorem flat_of_isWeaklyRegular [IsLocalRing R] [IsLocalHom (algebraMap R S)] (e : .ofList l = maximalIdeal R) (h : IsWeaklyRegular N l) :
    Module.Flat R N := flat_of_torFree S (e ▸ torFree_ofList h)

end RamanujanBound.RegularLocal
