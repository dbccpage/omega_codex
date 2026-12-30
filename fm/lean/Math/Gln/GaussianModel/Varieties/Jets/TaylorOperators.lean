import Gln.GaussianModel.Varieties.Jets.ThickGraph

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function Filter TensorProduct

variable {k : Type} [CommRing k] {X Y : Variety k} {S : Blocks} [e : Embedded X S]

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

omit e in
@[elab_as_elim] theorem box_deg_induction {g : X.G × Y.G} {C : (X.prod Y).A → Prop} {r : (X.prod Y).A} (h : r ∈ (X.prod Y).deg g)
    (mul : ∀ a ∈ X.deg g.1, ∀ b ∈ Y.deg g.2, C ((X.snd Y).ring b * (X.fst Y).ring a)) (add : ∀ r s, C r → C s → C (r + s)) : C r :=
  prod_induction (C := C) h (fun a m b n => (show (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[k] Y.A) = a ⊗ₜ b by simp) ▸ mul a m b n) add

omit e in
theorem box_mem {g h a b} (m : a ∈ X.deg g) (n : b ∈ Y.deg h) : (X.snd Y).ring b * (X.fst Y).ring a ∈ (X.prod Y).deg (g, h) :=
  (X.prod Y).mul_mem ((X.snd Y).map_mem n) ((X.fst Y).map_mem m) (Prod.ext (zero_add g) (add_zero h))

omit e in
theorem exists_op (d : X.A →ₗ[k] X.A) : ∃ D : FirstVariableOperator X, ∀ a, D.hom (𝔵 a) = d a := by
  let Φ : (X.prod X).A →+ X.A := (TensorProduct.lift (LinearMap.mul k X.A ∘ₗ d)).toAddMonoidHom
  have h (a b) : Φ (𝔶 b * 𝔵 a) = d a * b := congrArg Φ (show (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[k] X.A) = a ⊗ₜ b by simp)
  exact ⟨⟨Φ, fun c r => box_induction (fun a b => by rw [← mul_assoc, ← map_mul, h, h, mul_left_comm]) (fun _ _ a b => by simp only [mul_add, map_add, a, b]) r⟩,
    fun a => mul_one (d a)⟩

omit e in
theorem along_sum (p : Map Y X) [p.Linear] {ι : Type} [Fintype ι] {D : ι → FirstVariableOperator X} {v : ι → (X.prod X).A} {w g d z} {I : Ideal (X.prod X).A}
    (h : ∀ a ∈ X.deg g, 𝔶 w * 𝔵 a - ∑ r, 𝔶 ((D r).hom (𝔵 a)) * v r ∈ I) (m : z ∈ (X.prod Y).deg (g, d)) :
    (X.snd Y).ring (p.ring w) * z - ∑ r, (X.snd Y).ring ((D r).along p z) * (cross p).ring (v r) ∈ I.map (cross p).ring := by
  refine box_deg_induction m (fun a m b _ => ?_) fun _ _ a b => by convert add_mem a b using 1; simp only [map_add, add_mul, sum_add_distrib]; ring
  convert Ideal.mul_mem_left _ ((X.snd Y).ring b) (Ideal.mem_map_of_mem (cross p).ring (h a m)) using 1
  rw [← pair_fst (X.fst Y) (p.comp (X.snd Y)) a]
  simp only [FirstVariableOperator.along_cross]
  simp only [map_sub, map_sum, map_mul, cross_snd, mul_sub, mul_sum, mul_assoc]; ring

variable (X) in
structure Term (t b : S.ι → ℕ) where
  ord : S.ι → ℕ
  lt (i) : ord i < t i
  D : FirstVariableOperator X
  kills (i) : D.Kills (affine e i ^ (ord i + 1))
  v : (X.prod X).A
  mem : v ∈ (X.prod X).deg (e.unit b, e.unit ord)
  power : v ∈ e.power ord

theorem Term.kills_thick {t b} (T : Term X t b) : T.D.Kills (e.thick t) := .iSup fun i r h =>
  T.kills i r (Ideal.pow_le_pow_right (T.lt i) (Ideal.pow_right_mono (diag_le_affine e i) _ h))

theorem basic_mem (χ) {b} {α : Multi S} (l : α.ord ≤ b) : basic e χ b α ∈ (X.prod X).deg (e.unit b, e.unit α.ord) :=
  (X.prod X).mul_mem ((X.fst X).map_mem (mon_mem e _ _)) (zeta_mem e χ α) (Prod.ext ((e.unit_plus ..).symm.trans (congrArg _ (tsub_add_cancel_of_le l))) (zero_add _))

variable [base : Base X]

variable (X) in
theorem exists_thick : ∃ c, ∀ t, e.prod.GoodFrom ((X.prod X).O.sub (e.thick t)) (e.unit (c + t), e.unit (c + t)) ∧
    e.prod.GoodFrom ((X.prod X).O.quot (e.thick t)) (e.unit (c + t), e.unit (c + t)) := by
  obtain ⟨c, c', h⟩ := exists_good_thick (Map.id X) fun _ => id
  refine ⟨c + c', fun t => forall_and.1 fun v => h t _ _ ⟨c' + v ∘ .inl, ?_⟩ ⟨c + v ∘ .inr, ?_⟩ _ ?_⟩
  iterate 2
    change e.unit _ = _ + e.unit _ - _ - e.unit _
    simp only [e.unit_plus]; abel
  rw [show (cross (Map.id X)).ring = .id _ from RingHom.ext fun r => box_induction (fun a b => by rw [map_mul, pair_fst, pair_snd]; rfl)
    (fun _ _ a b => by simp only [map_add, a, b]) r, Ideal.map_id]

theorem eventually_mon_mem {I : Type} (n : I → S.ι → ℕ) (pos : ∀ z i, 0 < n z i) (J : I → Ideal X.A) (h : ∀ χ : Charts S, ∃ c : ℕ, ∀ z, (∏ i, den e χ i ^ n z i) ^ c ∈ J z) :
    ∀ᶠ c : ℕ in atTop, ∀ j z, mon e j (n z) ^ c ∈ J z := eventually_all.2 fun j => by
  let P (a : S.ι → X.A) := ∃ c : ℕ, ∀ z, (∏ i, a i ^ n z i) ^ c ∈ J z
  suffices ∀ (s : Finset S.ι) (a : S.ι → X.A), (∀ i ∈ s, a i = (e.system i).val (j i)) →
      (∀ i ∉ s, ∃ χ : Chart (S.factor i), a i = χ.f.aeval (e.system i).val) → P a from
    eventually_atTop.2 ((this univ _ (fun _ _ => rfl) (by simp)).imp fun c h m l z => Ideal.pow_mem_of_pow_mem _ (h z) l)
  intro s
  induction s using Finset.induction with intro a x y
  | empty =>
    choose χ q using fun i => y i (notMem_empty i)
    exact funext q ▸ h χ
  | insert i s m ih =>
    obtain ⟨w, hw⟩ : ∃ w : I → X.A, ∀ b, P (update a i b) ↔ ∃ c : ℕ, ∀ z, b ^ (n z i * c) * w z ^ c ∈ J z :=
      ⟨fun z => ∏ l ∈ univ \ {i}, a l ^ n z l, fun b => by
        simp only [P, fun z => apply_update (fun l (a : X.A) => a ^ n z l), prod_update_of_mem (mem_univ i), mul_pow, pow_mul]⟩
    let K : Ideal X.A :=
      { carrier := {b | P (update a i b)}
        zero_mem' := (hw _).2 ⟨1, fun z => by simp [(pos z i).ne']⟩
        smul_mem' f g h := (hw _).2 (((hw _).1 h).imp fun c h z => by rw [smul_eq_mul, mul_pow, mul_assoc]; exact Ideal.mul_mem_left _ _ (h z))
        add_mem' f g := by
          obtain ⟨c, f⟩ := (hw _).1 f
          obtain ⟨d, g⟩ := (hw _).1 g
          exact (hw _).2 ⟨c + d, fun z => Ideal.add_pow_mem_of_pow_mem_of_le (Submodule.comap (LinearMap.mulRight _ _) (J z))
            ((J z).mem_of_dvd (mul_dvd_mul_left _ (pow_dvd_pow _ (by simp))) (f z)) ((J z).mem_of_dvd (mul_dvd_mul_left _ (pow_dvd_pow _ (by simp))) (g z))
            (by simp [mul_add])⟩ }
    obtain ⟨r, k⟩ : a i ∈ K.radical := K.radical_eq_sInf.ge <| Ideal.mem_sInf.2 fun Q ⟨l, _⟩ => by_contra fun n => by
      obtain ⟨χ, n⟩ := exists_den (x i (by simp) ▸ n)
      refine n (l (ih _ (fun l k => by rw [update_of_ne (ne_of_mem_of_not_mem k m), x l (by simp [k])]) fun l k => ?_))
      obtain rfl | q := eq_or_ne l i
      exacts [⟨χ, update_self ..⟩, by simpa [q, k] using y l]
    obtain ⟨c, k⟩ := (hw _).1 k
    exact update_eq_self i a ▸ (hw _).2 ⟨c * (r + 1), fun z => (J z).mem_of_dvd ⟨a i ^ (n z i * c) * w z ^ (c * r), by ring⟩ (k z)⟩

theorem exists_exact : ∃ c, ∀ χ : Charts S, ∃ C : ℕ, ∀ t w D, Taylor e χ t w D → ∀ b, c + t ≤ b → ∀ a ∈ X.deg (e.unit b),
    𝔶 (mon e χ.axis 1 ^ C * mon e χ.axis b) * (𝔶 (w * mon e χ.axis b) * 𝔵 a - ∑ α ∈ boundedMultiIndices t, 𝔶 ((D α).hom (𝔵 a)) * basic e χ b α) ∈ e.thick t := by
  have := base.noetherian
  obtain ⟨c, good⟩ := exists_thick X
  refine ⟨c, fun χ => (exists_cancel (mon e χ.axis 1)).imp fun C cancel t w D T b l a ha => ?_⟩
  have le : t ≤ b := le_add_self.trans l
  obtain ⟨N, m⟩ := T.form (le.trans le_self_add) ha
  set q := 𝔶 (w * mon e χ.axis b) * 𝔵 a - ∑ α ∈ boundedMultiIndices t, 𝔶 ((D α).hom (𝔵 a)) * basic e χ b α
  have first : 𝔶 (mon e χ.axis 1 ^ C * mon e χ.axis b) * q ∈ AddSubgroup.closure {r | ∃ c, ∃ a ∈ X.deg (e.unit b), r = 𝔶 (c * mon e χ.axis b) * 𝔵 a} := by
    simp only [q, mul_sub, mul_sum]
    refine sub_mem (AddSubgroup.subset_closure ⟨mon e χ.axis 1 ^ C * w * mon e χ.axis b, a, ha, by simp only [map_mul]; ring⟩) (sum_mem fun α h => ?_)
    exact box_deg_induction (basic_mem χ fun i => (mem_boundedMultiIndices.1 h i).le.trans (le i))
      (fun x m y _ => AddSubgroup.subset_closure ⟨mon e χ.axis 1 ^ C * (D α).hom (𝔵 a) * y, x, m, by simp only [map_mul]; ring⟩) fun _ _ a b => by simpa only [mul_add] using add_mem a b
  clear_value q
  refine (Submodule.Quotient.mk_eq_zero _).1 ((good t).2.eq_zero ?_ fun f hf => ?_)
  · refine AddSubgroup.closure_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem) (fun _ _ => neg_mem) first
    rintro _ ⟨y, x, m, rfl⟩
    rw [map_mul, mul_assoc]
    have := e.sub_mem_cone l
    exact Submodule.smul_mem _ (𝔶 y) (e.prod.mem_above (Mod.mk_mem (M := (X.prod X).O) _ (box_mem m (mon_mem e χ.axis b))) (e.mem_cone_prod.2 ⟨this, this⟩))
  suffices f ∈ Ideal.radical (Submodule.comap (LinearMap.mulRight _ (𝔶 (mon e χ.axis 1 ^ C * mon e χ.axis b) * q)) (e.thick t)) from this.imp fun _ => (Submodule.Quotient.mk_eq_zero _).2
  refine (Ideal.radical_eq_sInf _).ge <| Ideal.mem_sInf.2 fun Q ⟨ann, prime⟩ => by_contra fun n => ?_
  obtain ⟨χ', hy, hx⟩ := exists_charts (Q := Q) (fun h => n (h hf))
    (iSup_le fun i => prime.le_of_pow_le fun r h => ann (Ideal.mul_mem_right _ (e.thick t) (Ideal.mem_iSup_of_mem i h)))
  obtain ⟨C', T'⟩ := exists_taylor e χ'
  obtain ⟨D', T'⟩ := T' t
  have unit := (Q.comap 𝔶).primeCompl.mul_mem (prod_pow_notMem hy fun i => C' + 2 * t i) (mon_notMem hy b)
  generalize ∏ i, den e χ' i ^ (C' + 2 * t i) = w' at T' unit
  have zero (α) (h : α ∈ boundedMultiIndices t) : (D' α).hom (𝔶 (mon e χ.axis 1 ^ C * mon e χ.axis b) * q) = 0 := by
    let K := ⨆ i, affine e i ^ t i
    obtain ⟨r, k⟩ : 𝔶 (mon e χ.axis 1) ∈ Ideal.radical (Submodule.comap (LinearMap.mulRight _ q) K) :=
      (Ideal.radical_eq_sInf _).ge <| Ideal.mem_sInf.2 fun P ⟨ann, prime⟩ => by
        have z := prime.mem_of_pow_mem _ (ann ((iSup_mono fun i => Ideal.pow_right_mono (diag_le_affine e i) _ : e.thick t ≤ K) m))
        have d (i p) := Ideal.Quotient.eq.2 (prime.le_of_pow_le (fun r h => ann (K.mul_mem_right _ (Ideal.mem_iSup_of_mem i h))) (diff_mem e i p))
        simpa only [← Ideal.Quotient.eq_zero_iff_mem, mon, map_mul, map_prod, map_pow, d, mul_self_eq_zero] using z
    rw [FirstVariableOperator.map_mul, mul_right_comm, cancel r, zero_mul]
    rw [← FirstVariableOperator.map_mul, map_pow]
    exact FirstVariableOperator.Kills.iSup (fun i r m => T'.kills α h i r (Ideal.mem_sup_left (Ideal.pow_le_pow_right (mem_boundedMultiIndices.1 h i) m))) _ k
  let P := ((e.thick t).map (algebraMap _ (Localization.AtPrime Q))).comap (algebraMap (X.prod X).A _)
  have loc (r) : r ∈ P ↔ ∃ h ∉ Q, h * r ∈ e.thick t := IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl ..
  generalize 𝔶 (mon e χ.axis 1 ^ C * mon e χ.axis b) * q = r at first zero ann
  have : 𝔶 (w' * mon e χ'.axis b) * r - ∑ α ∈ boundedMultiIndices t, 𝔶 ((D' α).hom r) * basic e χ' b α ∈ P := by
    clear zero ann
    induction first using AddSubgroup.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => convert add_mem a b using 1; simp only [map_add, add_mul, sum_add_distrib]; ring
    | neg _ _ a => convert neg_mem a using 1; simp only [map_neg, neg_mul, sum_neg_distrib]; ring
    | mem _ h =>
      obtain ⟨y, x, m, rfl⟩ := h
      obtain ⟨n, h⟩ := T'.form (le.trans le_self_add) m
      convert P.mul_mem_left (𝔶 (y * mon e χ.axis b)) ((loc _).2 ⟨_, Q.primeCompl.pow_mem (Q.primeCompl.mul_mem (hx 1) (mon_notMem hy 1)) n, h⟩) using 1
      simp only [FirstVariableOperator.map_mul]
      simp only [map_mul, mul_sub, mul_sum, mul_assoc]; ring
  rw [sum_eq_zero fun α h => by rw [zero α h, map_zero, zero_mul], sub_zero] at this
  obtain ⟨h, n, m⟩ := (loc _).1 this
  exact prime.mul_notMem n unit (ann (show _ * r ∈ e.thick t by rwa [mul_assoc]))

variable (X)

theorem exists_terms : ∃ (a : S.ι → ℕ) (c : ℕ), ∀ t b, a + t ≤ b → ∀ j, ∃ (ι : Idx) (T : ι → Term X t b), ∀ f ∈ X.deg (e.unit b),
    𝔶 (mon e j b ^ c) * 𝔵 f - ∑ r, 𝔶 ((T r).D.hom (𝔵 f)) * (T r).v ∈ e.thick t := by
  have := base.noetherian
  obtain ⟨a, ex⟩ := exists_exact (X := X)
  let J (t b) : Ideal X.A :=
    { carrier := {w | ∃ (ι : Idx) (T : ι → Term X t b), ∀ f ∈ X.deg (e.unit b), 𝔶 w * 𝔵 f - ∑ r, 𝔶 ((T r).D.hom (𝔵 f)) * (T r).v ∈ e.thick t}
      zero_mem' := ⟨.of Empty, Empty.elim, by simp⟩
      add_mem' := fun ⟨ι, T, h⟩ ⟨κ, U, k⟩ => ⟨.of (ι ⊕ κ), Sum.elim T U, fun f m => by
        convert add_mem (h f m) (k f m) using 1; simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add]; ring⟩
      smul_mem' := fun c _ ⟨ι, T, h⟩ => ⟨ι, fun r => { T r with
          D := ⟨(AddMonoidHom.mulLeft c).comp (T r).D.hom, fun _ _ => (congrArg (c * ·) (FirstVariableOperator.map_mul ..)).trans (mul_left_comm ..)⟩
          kills := fun i _ m => mul_eq_zero_of_right c ((T r).kills i _ m) }, fun f m => by
        convert Ideal.mul_mem_left _ (𝔶 c) (h f m) using 1
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, map_mul, mul_sub, mul_sum, mul_assoc, smul_eq_mul]⟩ }
  refine ⟨a + 1, (eventually_mon_mem (I := {p : _ × _ // a + 1 + p.1 ≤ p.2}) (·.1.2) (fun z i => (le_add_self.trans (le_self_add.trans z.2)) i)
    (fun z => J z.1.1 z.1.2) fun χ => ?_).exists.imp fun c h t b l j => h j ⟨(t, b), l⟩⟩
  obtain ⟨C, ex⟩ := ex χ
  obtain ⟨C', T⟩ := exists_taylor e χ
  refine ⟨C + C' + 4, fun ⟨(t, b), l⟩ => ?_⟩
  obtain ⟨D, T⟩ := T t
  have le (i) : t i + 1 ≤ b i := by have := l i; simp at this; omega
  have dvd (v) : mon e χ.axis v ∣ ∏ i, den e χ i ^ v i := prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (axis_dvd_den i) _
  specialize ex t _ D T b (le_trans (by gcongr; exact le_self_add) l)
  set c := mon e χ.axis 1 ^ C * mon e χ.axis b
  refine Ideal.mem_of_dvd _ (a := c * ((∏ i, den e χ i ^ (C' + 2 * t i)) * mon e χ.axis b)) ?_ ⟨.of (boundedMultiIndices t), fun α =>
    ⟨α.1.ord, mem_boundedMultiIndices.1 α.2, ⟨(AddMonoidHom.mulLeft c).comp (D α.1).hom, fun _ _ => (congrArg (c * ·) (FirstVariableOperator.map_mul ..)).trans (mul_left_comm ..)⟩,
      fun i r m => mul_eq_zero_of_right c (T.kills _ α.2 i r (Ideal.mem_sup_left m)), _,
      basic_mem χ fun i => (mem_boundedMultiIndices.1 α.2 i).le.trans (Nat.le_of_succ_le (le i)), Ideal.mul_mem_left _ _ (zeta_mem_power e _)⟩, fun f m => ?_⟩
  · refine (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (dvd 1) C) (dvd b)) (mul_dvd_mul_left _ (dvd b))).trans ?_
    simp only [← prod_pow, ← prod_mul_distrib, ← pow_mul, ← pow_add, Pi.one_apply]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (by nlinarith [le i])
  · convert ex f m using 1
    rw [← sum_coe_sort (boundedMultiIndices t)]
    clear_value c
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, map_mul, mul_sub, mul_sum, mul_assoc]

structure Frame (J : Ideal (X.prod X).A) (g h : X.G) (w : X.A) where
  ι : Idx
  D : ι → FirstVariableOperator X
  v : ι → (X.prod X).A
  kills (r) : (D r).Kills J
  D_mem (r a) : (D r).hom (𝔵 a) ∈ X.deg h
  v_mem (r) : v r ∈ (X.prod X).deg (g, h)
  sum : ∀ a ∈ X.deg g, 𝔶 w * 𝔵 a - ∑ r, 𝔶 ((D r).hom (𝔵 a)) * v r ∈ J

theorem exists_frame : ∃ (a : S.ι → ℕ) (c : ℕ), ∀ t b w, a + t ≤ b → c • b ≤ w → ∀ j, Nonempty (Frame X (e.thick t) (e.unit b) (e.unit w) (mon e j w ^ 2)) := by
  obtain ⟨a, c, h⟩ := exists_terms X
  refine ⟨a, c + 1, fun t b w l l' j => ?_⟩
  obtain ⟨ι, T, h⟩ := h t b l j
  obtain ⟨w, rfl⟩ := exists_add_of_le l'
  choose s hs using fun r => exists_add_of_le (show (T r).ord ≤ b from fun i => ((T r).lt i).le.trans (le_add_self.trans l i))
  let d (r) := c • e.unit b - e.unit (T r).ord
  let m (r) := mon e j (b + w + (T r).ord)
  choose D hD using fun r => exists_op (LinearMap.mulLeft k (m r) ∘ₗ X.O.proj (d r) ∘ₗ (⟨((T r).D.hom.comp (𝔵 : X.A →+ _)).toAddHom, fun c a =>
    show (T r).D.hom (𝔵 (c • a)) = c • (T r).D.hom (𝔵 a) by
      rw [Algebra.smul_def, Algebra.smul_def, ← FirstVariableOperator.map_mul, map_mul, Map.Linear.commutes, Map.Linear.commutes]⟩ : X.A →ₗ[k] X.A) ∘ₗ X.O.proj (e.unit b))
  replace hD (r a) : (D r).hom (𝔵 a) = m r * X.O.proj (d r) ((T r).D.hom (𝔵 (X.O.proj (e.unit b) a))) := hD r a
  refine ⟨ι, D, fun r => 𝔶 (mon e j (c • b + w + s r)) * (T r).v, fun r f hf => ?_,
    fun r a => hD r a ▸ X.mul_mem (mon_mem e _ _) (X.O.proj_mem ..) (by simp only [d, e.unit_plus, e.unit_times]; module),
    fun r => (X.prod X).mul_mem ((X.snd X).map_mem (mon_mem e _ _)) (T r).mem
      (Prod.ext (zero_add _) ((e.unit_plus ..).symm.trans (congrArg _ (by rw [add_assoc, add_comm (s r), ← hs r]; module)))), fun f hf => ?_⟩
  · have this (g) {f} (hf : f ∈ (X.prod X).deg g) : (D r).hom f = if g.1 = e.unit b then m r * X.O.proj (g.2 + d r) ((T r).D.hom f) else 0 := by
      refine box_deg_induction hf (fun x hx y hy => ?_) fun _ _ a b => by simp only [map_add, a, b, mul_add, ite_add_zero]
      rw [FirstVariableOperator.map_mul, FirstVariableOperator.map_mul, hD, X.O.proj_eq_ite hx]
      split
      exacts [(mul_left_comm ..).trans (congrArg _ (X.O.proj_add_smul hy ..).symm), by simp]
    rw [← (X.prod X).O.sum_proj f, map_sum]
    exact sum_eq_zero fun g _ => (this g ((X.prod X).O.proj_mem g f)).trans (by simp [(T r).kills_thick _ ((X.prod X).O.proj_mem_of_mem hf g)])
  have proj (r y) : (X.prod X).O.proj (e.unit b, c • e.unit b) (𝔶 y * (T r).v) = 𝔶 (X.O.proj (d r) y) * (T r).v :=
    ((X.prod X).O.proj_smul_right (T r).mem ..).trans <| congrArg (· * _) <| .trans (by congr 2; exact Prod.ext (sub_self _) rfl)
      (X.O.proj_comm (X.prod X).O 𝔶 (Prod.mk_right_injective 0) (fun _ _ => (X.snd X).map_mem) (d r) y)
  have := (X.prod X).O.proj_mem_of_mem (h f hf) (e.unit b, c • e.unit b)
  rw [map_sub, map_sum, (X.prod X).O.proj_of_mem (box_mem hf (X.pow_mem (mon_mem e j b) c))] at this
  convert Ideal.mul_mem_left _ (𝔶 (mon e j b ^ c * mon e j (b + w) ^ 2)) this using 1
  rw [mul_sub, mul_sum]
  refine congrArg₂ _ ?_ (sum_congr rfl fun r _ => ?_)
  · simp only [mon_add, mon_smul, map_mul, map_pow]; ring
  · have := congrArg (mon e j) (hs r)
    rw [mon_add] at this
    simp only [proj, hD, X.O.proj_of_mem hf, m, mon_add, mon_smul, this, map_mul, map_pow]; ring

end GaussianVarieties.Jets
