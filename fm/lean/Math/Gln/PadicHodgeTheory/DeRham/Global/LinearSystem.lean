import Gln.Reciprocity.FontaineMazur.Local.Periods.RegisterElementCoordinates

noncomputable section

open Function FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine
open Real (log)

namespace GlobalDeRham

variable {ι d o : Type} [Fintype ι] [Fintype d] [Fintype o] [DecidableEq ι] [DecidableEq o]

def blockY {R : Type*} [Zero R] (Ψ : ι → Matrix d d R) (s : ι → R) : Matrix (ι × d ⊕ ι × o) (d ⊕ ι × o) R :=
  Matrix.fromBlocks (.of fun x e => Ψ x.1 x.2 e) 0 0 (.diagonal fun x => s x.1)

def blockW {R : Type*} [Zero R] (h R' : ι → Matrix o d R) : Matrix (o ⊕ ι × o) (ι × d ⊕ d) R :=
  Matrix.fromBlocks (.of fun r x => h x.1 r x.2) 0 0 (.of fun x e => R' x.1 x.2 e)

variable (ι o) in
def link {A D Z : Type} [AddCommGroup A] [AddCommGroup D] [AddCommGroup Z] (c : A ≃+ (d → Z)) :
    ((A × D) × ((d ⊕ ι × o) ⊕ (ι × d ⊕ ι × o) → Z)) × ((A × D) × ((ι × d ⊕ d) ⊕ (o ⊕ ι × o) → Z)) →+
      (d → Z) × (d → Z) × (ι × d → Z) × (ι × o → Z) × (o → Z) :=
  .mk' (fun v => (fun e => v.1.2 (.inl (.inl e)) - c v.1.1.1 e, fun e => v.2.2 (.inl (.inr e)) - c v.2.1.1 e,
    fun x => v.2.2 (.inl (.inl x)) - v.1.2 (.inr (.inl x)), fun x => v.1.2 (.inl (.inr x)) - v.2.2 (.inr (.inr x)),
    fun r => v.2.2 (.inr (.inl r)) - ∑ a, v.1.2 (.inr (.inr (a, r))))) fun v w => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> funext x <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib] <;> abel

def Linked {N : Type*} [AddCommGroup N] (m μ : d → N) (y : (d ⊕ ι × o) ⊕ (ι × d ⊕ ι × o) → N)
    (w : (ι × d ⊕ d) ⊕ (o ⊕ ι × o) → N) : Prop :=
  (∀ e, y (.inl (.inl e)) = m e) ∧ (∀ e, w (.inl (.inr e)) = μ e) ∧ (∀ x, w (.inl (.inl x)) = y (.inr (.inl x))) ∧
    (∀ x, y (.inl (.inr x)) = w (.inr (.inr x))) ∧ ∀ r, w (.inr (.inl r)) = ∑ a, y (.inr (.inr (a, r)))

section Algebra

variable {N : Type*} [AddCommGroup N] (Ψ : ι → Matrix d d (N →+ N)) (s : ι → N →+ N) (h R : ι → Matrix o d (N →+ N))
  {m μ : d → N} {y : (d ⊕ ι × o) ⊕ (ι × d ⊕ ι × o) → N} {w : (ι × d ⊕ d) ⊕ (o ⊕ ι × o) → N}

theorem blockY_iff : (∀ a, y (.inr a) = ∑ b, blockY Ψ s a b (y (.inl b))) ↔
    (∀ x : ι × d, y (.inr (.inl x)) = ∑ e, Ψ x.1 x.2 e (y (.inl (.inl e)))) ∧
      ∀ x : ι × o, y (.inr (.inr x)) = s x.1 (y (.inl (.inr x))) := by
  rw [Sum.forall]
  refine and_congr (forall_congr' fun x => ?_) (forall_congr' fun x => ?_)
  · simp [blockY, Fintype.sum_sum_type]
  · rw [Fintype.sum_sum_type, Fintype.sum_eq_single x fun b ne => by simp [blockY, ne.symm]]
    simp [blockY]

omit [DecidableEq ι] [DecidableEq o] [Fintype o] in
theorem blockW_iff : (∀ a, w (.inr a) = ∑ b, blockW h R a b (w (.inl b))) ↔
    (∀ r, w (.inr (.inl r)) = ∑ a, ∑ e, h a r e (w (.inl (.inl (a, e))))) ∧
      ∀ x : ι × o, w (.inr (.inr x)) = ∑ e, R x.1 x.2 e (w (.inl (.inr e))) := by
  rw [Sum.forall]
  refine and_congr (forall_congr' fun x => ?_) (forall_congr' fun x => ?_)
  · simp [blockW, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · simp [blockW, Fintype.sum_sum_type]

theorem exists_linked_iff : (∃ y w, (∀ a, y (.inr a) = ∑ b, blockY Ψ s a b (y (.inl b))) ∧
      (∀ a, w (.inr a) = ∑ b, blockW h R a b (w (.inl b))) ∧ Linked m μ y w) ↔
    ∀ r, ∑ a, ∑ e, h a r e (∑ e', Ψ a e e' (m e')) = ∑ a, s a (∑ e, R a r e (μ e)) := by
  simp only [blockY_iff, blockW_iff, Linked]
  constructor
  · rintro ⟨y, w, ⟨y1, y2⟩, ⟨w1, w2⟩, l1, l2, l3, l4, l5⟩ r
    have := l5 r
    rw [w1] at this
    simpa only [l3, y1, l1, y2, l4, w2, l2] using this
  · intro H
    refine ⟨Sum.elim (Sum.elim m fun x => ∑ e, R x.1 x.2 e (μ e))
        (Sum.elim (fun x => ∑ e, Ψ x.1 x.2 e (m e)) fun x => s x.1 (∑ e, R x.1 x.2 e (μ e))),
      Sum.elim (Sum.elim (fun x => ∑ e, Ψ x.1 x.2 e (m e)) μ)
        (Sum.elim (fun r => ∑ a, ∑ e, h a r e (∑ e', Ψ a e e' (m e'))) fun x => ∑ e, R x.1 x.2 e (μ e)),
      ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, H⟩

theorem eq_zero_of_linked (hy : ∀ a, y (.inr a) = ∑ b, blockY Ψ s a b (y (.inl b)))
    (hw : ∀ a, w (.inr a) = ∑ b, blockW h R a b (w (.inl b))) (l : Linked m μ y w) (hm : ∀ e, m e = 0)
    (hμ : ∀ e, μ e = 0) : (∀ a, y a = 0) ∧ ∀ a, w a = 0 := by
  obtain ⟨y1, y2⟩ := (blockY_iff Ψ s).1 hy
  obtain ⟨w1, w2⟩ := (blockW_iff h R).1 hw
  obtain ⟨l1, l2, l3, l4, -⟩ := l
  refine ⟨?_, ?_⟩ <;> rintro ((x | x) | (x | x)) <;>
    simp only [w1, l3, y1, l1, y2, l4, w2, l2, hm, hμ, map_zero, Finset.sum_const_zero]

end Algebra

omit [Fintype d] in
theorem pow_smul_pow_smul {A : Type} [AddCommGroup A] {ℓ L j : ℕ} (c : A ≃+ (d → ZMod (ℓ ^ L))) (le : j ≤ L) (x : A) :
    (ℓ ^ (L - j) • AddMonoidHom.id A) ((ℓ ^ j • AddMonoidHom.id A) x) = 0 := by
  change ℓ ^ (L - j) • ℓ ^ j • x = 0
  rw [smul_smul, pow_sub_mul_pow _ le]
  refine c.injective (funext fun e => ?_)
  rw [map_nsmul, map_zero, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

omit [Fintype d] in
theorem coord_smul_apply {A Z : Type} [AddCommGroup A] [AddCommGroup Z] (c : A ≃+ (d → Z)) (n : ℕ) (e : d) (x : A) :
    ((Pi.evalAddMonoidHom (fun _ => Z) e).comp c.toAddMonoidHom) ((n • AddMonoidHom.id A) x) =
      (n • AddMonoidHom.id Z) (((Pi.evalAddMonoidHom (fun _ => Z) e).comp c.toAddMonoidHom) x) :=
  map_nsmul _ n x

theorem card_ker_smul_le {A : Type} [AddCommGroup A] {q n : ℕ} [NeZero q] (pos : 0 < n) (c : A ≃+ (d → ZMod q)) :
    Nat.card (n • AddMonoidHom.id A).ker ≤ n ^ Fintype.card d := by
  have one : Nat.card (nsmulAddMonoidHom n : ZMod q →+ ZMod q).ker ≤ n := by
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker]
    exact Nat.gcd_le_right _ pos
  let f : (n • AddMonoidHom.id A).ker → d → (nsmulAddMonoidHom n : ZMod q →+ ZMod q).ker := fun x e =>
    ⟨c x e, by
      have hx : n • (x : A) = 0 := x.2
      change n • c x e = 0
      rw [← Pi.smul_apply, ← map_nsmul, hx, map_zero, Pi.zero_apply]⟩
  have inj : Function.Injective f := fun x x' e =>
    Subtype.ext (c.injective (funext fun a => congrArg Subtype.val (congrFun e a)))
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := d)]
  exact Nat.pow_le_pow_left one _

theorem log_card_ker_le {A : Type} [AddCommGroup A] {ℓ L j : ℕ} [Fact ℓ.Prime] (c : A ≃+ (d → ZMod (ℓ ^ L))) :
    log (Nat.card (ℓ ^ j • AddMonoidHom.id A).ker) ≤ Fintype.card d * (j * log ℓ) := by
  have : Finite A := .of_injective _ c.injective
  have := Real.log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 (card_ker_smul_le (NeZero.pos (ℓ ^ j)) c))
  rwa [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at this

theorem log_card_zmod (ℓ L : ℕ) : log (Nat.card (ZMod (ℓ ^ L))) = L * log ℓ := by
  rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow]

section Link

omit [DecidableEq ι] [DecidableEq o]

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Scale ℕ} {P : ℕ → Traces.Points} {β : ∀ k, (P k).Pairing} (E : Elements S β)
  {A D : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (D k)] {L : ℕ → ℕ}
  (c : ∀ k, A k ≃+ (d → ZMod (ℓ ^ L k)))

theorem tuple_eq_zero {J : Type} [Fintype J] (t : E.El fun k => J → A k) : t = 0 ↔ ∀ j, E.proj j t = 0 :=
  ⟨fun e j => by rw [e, map_zero], fun e => E.tuple_ext fun j => by rw [e, map_zero]⟩

theorem prod_eq_zero (t : E.El fun k => A k × D k) : t = 0 ↔ E.fst t = 0 ∧ E.snd t = 0 := by
  rw [← E.pair_eq_zero, E.pair_fst_snd]

theorem exists_coord (t : d → E.El fun k => ZMod (ℓ ^ L k)) : ∃ x : E.El A, ∀ e, coord E c e x = t e := by
  refine ⟨E.map (fun k => (c k).symm.toAddMonoidHom) (E.tuple t), fun e => ?_⟩
  change E.proj e (E.map (fun k => (c k).toAddMonoidHom) (E.map (fun k => (c k).symm.toAddMonoidHom) (E.tuple t))) = _
  rw [E.map_map_eq_self (fun k a => (c k).apply_symm_apply a), E.proj_tuple]

theorem coord_smul (n : ℕ → ℕ) (e : d) (x : E.El A) :
    coord E c e (E.map (fun k => n k • AddMonoidHom.id (A k)) x) =
      E.map (fun k => n k • AddMonoidHom.id (ZMod (ℓ ^ L k))) (coord E c e x) := by
  rw [coord_eq, coord_eq]
  exact E.map_comm (fun k a => coord_smul_apply (c k) (n k) e a) x

variable (v : E.El fun k => ((A k × D k) × ((d ⊕ ι × o) ⊕ (ι × d ⊕ ι × o) → ZMod (ℓ ^ L k))) ×
    ((A k × D k) × ((ι × d ⊕ d) ⊕ (o ⊕ ι × o) → ZMod (ℓ ^ L k))))

theorem link₁ (e : d) : E.proj e (E.fst (E.map (fun k => link (D := D k) ι o (c k)) v)) =
    E.proj (.inl (.inl e)) (E.snd (E.fst v)) - coord E c e (E.fst (E.fst (E.fst v))) := by
  simp only [Elements.proj, Elements.fst, Elements.snd, coord_eq, ← Elements.comp_map, ← Elements.sum_map,
    ← Elements.sub_map]
  refine FontaineMazurTheory.Local.Periods.map_congr E (fun k x => ?_) v
  first | rfl | simp [link]

theorem link₂ (e : d) : E.proj e (E.fst (E.snd (E.map (fun k => link (D := D k) ι o (c k)) v))) =
    E.proj (.inl (.inr e)) (E.snd (E.snd v)) - coord E c e (E.fst (E.fst (E.snd v))) := by
  simp only [Elements.proj, Elements.fst, Elements.snd, coord_eq, ← Elements.comp_map, ← Elements.sum_map,
    ← Elements.sub_map]
  refine FontaineMazurTheory.Local.Periods.map_congr E (fun k x => ?_) v
  first | rfl | simp [link]

theorem link₃ (p : ι × d) : E.proj p (E.fst (E.snd (E.snd (E.map (fun k => link (D := D k) ι o (c k)) v)))) =
    E.proj (.inl (.inl p)) (E.snd (E.snd v)) - E.proj (.inr (.inl p)) (E.snd (E.fst v)) := by
  simp only [Elements.proj, Elements.fst, Elements.snd, coord_eq, ← Elements.comp_map, ← Elements.sum_map,
    ← Elements.sub_map]
  refine FontaineMazurTheory.Local.Periods.map_congr E (fun k x => ?_) v
  first | rfl | simp [link]

theorem link₄ (p : ι × o) : E.proj p (E.fst (E.snd (E.snd (E.snd (E.map (fun k => link (D := D k) ι o (c k)) v))))) =
    E.proj (.inl (.inr p)) (E.snd (E.fst v)) - E.proj (.inr (.inr p)) (E.snd (E.snd v)) := by
  simp only [Elements.proj, Elements.fst, Elements.snd, coord_eq, ← Elements.comp_map, ← Elements.sum_map,
    ← Elements.sub_map]
  refine FontaineMazurTheory.Local.Periods.map_congr E (fun k x => ?_) v
  first | rfl | simp [link]

theorem link₅ (r : o) : E.proj r (E.snd (E.snd (E.snd (E.snd (E.map (fun k => link (D := D k) ι o (c k)) v))))) =
    E.proj (.inr (.inl r)) (E.snd (E.snd v)) - ∑ a, E.proj (.inr (.inr (a, r))) (E.snd (E.fst v)) := by
  simp only [Elements.proj, Elements.fst, Elements.snd, coord_eq, ← Elements.comp_map, ← Elements.sum_map,
    ← Elements.sub_map]
  refine FontaineMazurTheory.Local.Periods.map_congr E (fun k x => ?_) v
  first | rfl | simp [link]

theorem link_eq_zero_iff : (E.map (fun k => link (D := D k) ι o (c k)) v) = 0 ↔
    Linked (fun e => coord E c e (E.fst (E.fst (E.fst v)))) (fun e => coord E c e (E.fst (E.fst (E.snd v))))
      (fun a => E.proj a (E.snd (E.fst v))) (fun a => E.proj a (E.snd (E.snd v))) := by
  refine (prod_eq_zero E _).trans (and_congr ?_ ((prod_eq_zero E _).trans (and_congr ?_
    ((prod_eq_zero E _).trans (and_congr ?_ ((prod_eq_zero E _).trans (and_congr ?_ ?_)))))))
  · exact (tuple_eq_zero E _).trans (forall_congr' fun e => by rw [link₁, sub_eq_zero])
  · exact (tuple_eq_zero E _).trans (forall_congr' fun e => by rw [link₂, sub_eq_zero])
  · exact (tuple_eq_zero E _).trans (forall_congr' fun e => by rw [link₃, sub_eq_zero])
  · exact (tuple_eq_zero E _).trans (forall_congr' fun e => by rw [link₄, sub_eq_zero])
  · exact (tuple_eq_zero E _).trans (forall_congr' fun e => by rw [link₅, sub_eq_zero])

end Link

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Scale ℕ} {P : ℕ → Traces.Points} {β : ∀ k, (P k).Pairing} (E : Elements S β)
  {A D : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (D k)] {L : ℕ → ℕ}
  [S.Moderate A] [S.Moderate D] [S.Moderate fun k => ZMod (ℓ ^ L k)] (c : ∀ k, A k ≃+ (d → ZMod (ℓ ^ L k)))

local notation "𝐍" => E.El fun k => ZMod (ℓ ^ L k)

theorem isDefHom_coord (e : d) : E.IsDefHom (coord E c e) := by
  unfold coord
  infer_instance

theorem exists_image {U V T : ℕ → Type} [∀ k, AddCommGroup (U k)] [∀ k, AddCommGroup (V k)] [∀ k, AddCommGroup (T k)]
    [S.Moderate U] [S.Moderate V] [S.Moderate T] (X X' : AddSubgroup (E.El fun k => A k × D k)) [E.IsDef X] [E.IsDef X']
    (Y : AddSubgroup (E.El U)) [E.IsDef Y] (W : AddSubgroup (E.El V)) [E.IsDef W]
    (g : ∀ k, ((A k × D k) × U k) × ((A k × D k) × V k) →+ T k)
    (inj : ∀ v : E.El fun k => ((A k × D k) × U k) × ((A k × D k) × V k),
      E.snd (E.fst v) ∈ Y → E.snd (E.snd v) ∈ W → E.map g v = 0 → E.fst (E.fst (E.fst v)) = 0 →
      E.fst (E.fst (E.snd v)) = 0 → v = 0) :
    ∃ Sol : AddSubgroup (E.El fun k => A k × A k), E.IsDef Sol ∧
      E.dim Sol = E.dim (E.prod (E.prod X Y) (E.prod X' W) ⊓ (E.map g).ker) ∧
      ∀ m μ, E.pair m μ ∈ Sol ↔ ∃ v : E.El fun k => ((A k × D k) × U k) × ((A k × D k) × V k),
        E.fst (E.fst v) ∈ X ∧ E.snd (E.fst v) ∈ Y ∧ E.fst (E.snd v) ∈ X' ∧
        E.snd (E.snd v) ∈ W ∧ E.map g v = 0 ∧ E.fst (E.fst (E.fst v)) = m ∧ E.fst (E.fst (E.snd v)) = μ := by
  have m1 : S.Moderate fun k => A k × D k := inferInstance
  have m2 : S.Moderate fun k => (A k × D k) × U k := inferInstance
  have m3 : S.Moderate fun k => (A k × D k) × V k := inferInstance
  have m4 : S.Moderate fun k => ((A k × D k) × U k) × ((A k × D k) × V k) := inferInstance
  have m5 : S.Moderate fun k => A k × A k := inferInstance
  have d1 : E.IsDef (E.prod X Y) := inferInstance
  have d2 : E.IsDef (E.prod X' W) := inferInstance
  have d3 : E.IsDef (E.prod (E.prod X Y) (E.prod X' W)) := inferInstance
  have d4 : E.IsDefHom (E.map g) := inferInstance
  have d5 : E.IsDef (E.map g).ker := inferInstance
  have d6 : E.IsDef (E.prod (E.prod X Y) (E.prod X' W) ⊓ (E.map g).ker) := inferInstance
  obtain ⟨f, ef⟩ : ∃ f : ∀ k, ((A k × D k) × U k) × ((A k × D k) × V k) →+ A k × A k,
      ∀ v : E.El fun k => ((A k × D k) × U k) × ((A k × D k) × V k), E.map f v = E.pair (E.fst (E.fst (E.fst v))) (E.fst (E.fst (E.snd v))) :=
    ⟨fun k => ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.fst _ _).comp (.fst _ _))).prod
      ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.fst _ _).comp (.snd _ _))), fun v => by
      simp only [Elements.prod_map, Elements.comp_map, Elements.fst_map, Elements.snd_map]⟩
  have d7 : E.IsDefHom (E.map f) := inferInstance
  have d8 : E.IsDef ((E.prod (E.prod X Y) (E.prod X' W) ⊓ (E.map g).ker).map (E.map f)) := ⟨(E.map' f d6.out).1⟩
  refine ⟨_, d8, E.dim_map _ _ ?_, fun m μ => ?_⟩
  · rintro v ⟨⟨⟨-, hy⟩, -, hw⟩, hl⟩ hv
    rw [ef, E.pair_eq_zero] at hv
    exact inj v hy hw hl hv.1 hv.2
  · simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, Elements.mem_prod, AddMonoidHom.mem_ker, ef,
      Elements.pair_inj, and_assoc]

theorem exists_solutions (Ψ : ι → Matrix d d (𝐍 →+ 𝐍)) (s : ι → 𝐍 →+ 𝐍) (h R : ι → Matrix o d (𝐍 →+ 𝐍))
    (X X' : AddSubgroup (E.El fun k => A k × D k)) [E.IsDef X] [E.IsDef X']
    (Y : AddSubgroup (E.El fun k => (d ⊕ ι × o) ⊕ (ι × d ⊕ ι × o) → ZMod (ℓ ^ L k))) [E.IsDef Y]
    (W : AddSubgroup (E.El fun k => (ι × d ⊕ d) ⊕ (o ⊕ ι × o) → ZMod (ℓ ^ L k))) [E.IsDef W]
    (zero : ∀ z : E.El D, z = 0)
    (hY : ∀ z, z ∈ Y ↔ ∀ a, E.proj (.inr a) z = ∑ b, blockY Ψ s a b (E.proj (.inl b) z))
    (hW : ∀ z, z ∈ W ↔ ∀ a, E.proj (.inr a) z = ∑ b, blockW h R a b (E.proj (.inl b) z)) :
    ∃ Sol : AddSubgroup (E.El fun k => A k × A k), E.IsDef Sol ∧
      E.dim Sol = E.dim (E.prod (E.prod X Y) (E.prod X' W) ⊓ (E.map fun k => link ι o (c k)).ker) ∧
      ∀ m μ, E.pair m μ ∈ Sol ↔ E.pair m 0 ∈ X ∧ E.pair μ 0 ∈ X' ∧
        ∀ r, ∑ a, ∑ e, h a r e (∑ e', Ψ a e e' (coord E c e' m)) = ∑ a, s a (∑ e, R a r e (coord E c e μ)) := by
  have flat (t : E.El fun k => A k × D k) : E.pair (E.fst t) 0 = t := by
    rw [← zero (E.snd t), E.pair_fst_snd]
  have m1 : S.Moderate fun k => (d ⊕ ι × o) ⊕ (ι × d ⊕ ι × o) → ZMod (ℓ ^ L k) := inferInstance
  have m2 : S.Moderate fun k => (ι × d ⊕ d) ⊕ (o ⊕ ι × o) → ZMod (ℓ ^ L k) := inferInstance
  have m3 : S.Moderate fun k => (ι × o → ZMod (ℓ ^ L k)) × (o → ZMod (ℓ ^ L k)) := inferInstance
  have m4 : S.Moderate fun k => (ι × d → ZMod (ℓ ^ L k)) × (ι × o → ZMod (ℓ ^ L k)) × (o → ZMod (ℓ ^ L k)) :=
    inferInstance
  have m5 : S.Moderate fun k => (d → ZMod (ℓ ^ L k)) × (d → ZMod (ℓ ^ L k)) × (ι × d → ZMod (ℓ ^ L k)) ×
    (ι × o → ZMod (ℓ ^ L k)) × (o → ZMod (ℓ ^ L k)) := inferInstance
  obtain ⟨Sol, hdef, hdim, hmem⟩ := exists_image E X X' Y W (fun k => link (D := D k) ι o (c k)) (by
    intro v hy hw hl h1 h2
    obtain ⟨h3, h4⟩ := eq_zero_of_linked Ψ s h R (y := fun a => E.proj a (E.snd (E.fst v)))
      (w := fun a => E.proj a (E.snd (E.snd v))) ((hY (E.snd (E.fst v))).1 hy) ((hW (E.snd (E.snd v))).1 hw)
      ((link_eq_zero_iff E c v).1 hl) (fun e => by simp only [h1, map_zero]) (fun e => by simp only [h2, map_zero])
    exact (prod_eq_zero E _).2 ⟨(prod_eq_zero E _).2 ⟨(prod_eq_zero E _).2 ⟨h1, zero _⟩, (tuple_eq_zero E _).2 h3⟩,
      (prod_eq_zero E _).2 ⟨(prod_eq_zero E _).2 ⟨h2, zero _⟩, (tuple_eq_zero E _).2 h4⟩⟩)
  refine ⟨Sol, hdef, hdim, fun m μ => (hmem m μ).trans ⟨?_, ?_⟩⟩
  · rintro ⟨v, hx, hy, hx', hw, hl, rfl, rfl⟩
    refine ⟨?_, ?_, (exists_linked_iff Ψ s h R).1 ⟨fun a => E.proj a (E.snd (E.fst v)),
      fun a => E.proj a (E.snd (E.snd v)), (hY (E.snd (E.fst v))).1 hy, (hW (E.snd (E.snd v))).1 hw,
      (link_eq_zero_iff E c v).1 hl⟩⟩
    · rw [flat]; exact hx
    · rw [flat]; exact hx'
  · rintro ⟨hx, hx', H⟩
    obtain ⟨y, w, hy, hw, hl⟩ :=
      (exists_linked_iff Ψ s h R (m := fun e => coord E c e m) (μ := fun e => coord E c e μ)).2 H
    refine ⟨E.pair (E.pair (E.pair m 0) (E.tuple y)) (E.pair (E.pair μ 0) (E.tuple w)), ?_⟩
    rw [link_eq_zero_iff]
    simp only [Elements.fst_pair, Elements.snd_pair, hY, hW, Elements.proj_tuple]
    first | exact ⟨hx, hy, hx', hw, hl, trivial, trivial⟩ | exact ⟨hx, hy, hx', hw, hl⟩ | exact ⟨hx, hy, hx', hw, hl, rfl, rfl⟩

theorem dim_le_of_row (z : d → 𝐍 →+ 𝐍) [∀ e, E.IsDefHom (z e)] (X : AddSubgroup (E.El A)) [E.IsDef X] {j : ℕ → ℕ}
    (le : ∀ k, j k ≤ L k) (ker : ∀ x ∈ X, ∑ e, z e (coord E c e x) = 0)
    (inj : ∀ x ∈ X, E.map (fun k => ℓ ^ (L k - j k) • AddMonoidHom.id (A k)) x = 0 → x = 0)
    (kills : ∀ e v, z e (E.map (fun k => ℓ ^ j k • AddMonoidHom.id (ZMod (ℓ ^ L k))) v) = 0)
    (f : 𝐍 →+ 𝐍) [E.IsDefHom f] (range : ∀ v, ∃ t : d → 𝐍, f v = ∑ e, z e (t e)) :
    E.dim X + (E.value fun k => L k * log ℓ) ≤ (E.value fun k => Fintype.card d * (j k * log ℓ)) + E.dim f.ker := by
  have := isDefHom_coord E c
  obtain ⟨u, hu, eu⟩ : ∃ u : E.El A →+ 𝐍, E.IsDefHom u ∧ ∀ x, u x = ∑ e, z e (coord E c e x) :=
    ⟨∑ e, (z e).comp (coord E c e), inferInstance, fun x => by
      rw [AddMonoidHom.finsetSum_apply]; rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = E.map fun k => ℓ ^ j k • AddMonoidHom.id (A k) := ⟨_, rfl⟩
  have hq : E.IsDefHom q := by rw [eq]; infer_instance
  have meet : X ⊓ q.range = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 ?_
    rintro _ ⟨hx, x, rfl⟩
    refine inj _ hx ?_
    rw [eq]
    exact E.map_map_eq_zero (fun k a => pow_smul_pow_smul (c k) (le k) a) x
  have join : X ⊔ q.range ≤ u.ker := by
    refine sup_le (fun x hx => (eu x).trans (ker x hx)) ?_
    rintro _ ⟨x, rfl⟩
    refine (eu _).trans (Finset.sum_eq_zero fun e _ => ?_)
    rw [eq, coord_smul E c (fun k => ℓ ^ j k)]
    exact kills e _
  have sub : f.range ≤ u.range := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨t, ht⟩ := range v
    obtain ⟨x, hx⟩ := exists_coord E c t
    exact ⟨x, by simp only [eu, hx, ht]⟩
  have h1 := E.dim_sup_add_dim_inf X q.range
  rw [meet, E.dim_bot] at h1
  have h2 := E.dim_mono join
  have h3 := E.dim_mono sub
  have h4 := E.rank_add_dim_ker u
  have h5 := E.rank_add_dim_ker q
  have h6 := E.rank_add_dim_ker f
  have h7 : E.dim q.ker ≤ E.value fun k => Fintype.card d * (j k * log ℓ) := by
    rw [eq, E.dim_ker_map]
    exact E.value_mono fun k => log_card_ker_le (c k)
  have h8 : (E.entropy fun k => ZMod (ℓ ^ L k)) = E.value fun k => L k * log ℓ :=
    congrArg E.value (funext fun k => log_card_zmod ℓ (L k))
  unfold Elements.rank at h4 h5 h6
  linarith

end GlobalDeRham
