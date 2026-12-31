import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.SubquotientDefect
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Multiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound GaussianFoundations.Laurent QuaternionForms Filter Topology Matrix FormsAsCovers.Summit.Model FormsAsCovers.Summit.Model.Over Tests.Filtration
open Grand Grand.Variety
open scoped ENNReal

section
variable {K α : Type} [OpField K] [Fintype α] {W : Submodule Kᵐᵒᵖ (α → K)} (h : ∀ c : K, ∀ v ∈ W, ev c • v ∈ W)
include h

theorem isEven_subtype : IsEven (fun c (v : W) => (⟨_, h c v v.2⟩ : W)) id W.subtype := ⟨by simp, fun _ _ => rfl⟩

theorem exists_shrink {n : ℕ} (l : Rk W ⊥ ≤ n) : ∃ s : (α → K) →ₗ[Kᵐᵒᵖ] Fin n → K, (∀ (c : K) v, s (ev c • v) = ev c • s v) ∧ Rk (W ⊓ s.ker) ⊥ = 0 := by
  obtain ⟨F, odd, s⟩ := (isEven_subtype h).exists_odd Function.surjective_id
  have comm := odd_mulVec (A := F) fun i j => odd.of fun _ e => congrFun₂ e i j
  obtain ⟨j, z, e⟩ := (isEven_subtype (W := Mx.img F) fun c _ ⟨v, e⟩ => ⟨ev c • v, e ▸ comm c v⟩).shrink Function.surjective_id (n := n)
    (by grw [Rk.top_bot_subtype, Rk.triangle _ W.subtype.range, s.dense, zero_add, W.range_subtype, l])
  refine ⟨j ∘ₗ (Mx.lin F).rangeRestrict, fun c v => .trans (congrArg j (by exact Subtype.ext (comm c v))) (e c ⟨_, v, rfl⟩), le_zero_iff.1 ?_⟩
  rw [← z]
  refine le_trans (Rk.mono ?_ (Submodule.map_bot _).le) (Rk.map_le (Mx.img F).subtype j.ker ⊥)
  exact fun v m => ⟨⟨_, v, rfl⟩, m.2, s.fix ⟨v, m.1⟩⟩

end

variable {P : Type} [Grand.Limit.Divisors P] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b v : Deg H} {ε r w : ℝ}

def offField (M : Y.Mod H) (a : Deg H) : ℝ≥0∞ := sInf {x | ∃ (α : Type) (_ : Fintype α) (Γ : Submodule Y.Cᵐᵒᵖ (M.obj a × (α → Y.C))),
  (∀ c, ∀ p ∈ Γ, (M.act a a (Y.all.of 0 (Y.const c)) p.1, ev (UltraPower.mk late c) • p.2) ∈ Γ) ∧
    Rk ⊤ (Γ.map (.fst Y.Cᵐᵒᵖ (M.obj a) (α → Y.C))) + Rk (Γ.comap (.inl Y.Cᵐᵒᵖ (M.obj a) (α → Y.C))) ⊥ ≤ x}

theorem offField_eq_zero : Over.IsOver M a → offField M a = 0 := fun ⟨n, ι, z, e⟩ => le_zero_iff.1 <| sInf_le ⟨Fin n, inferInstance, ι.graph,
  fun c p (m : _ = _) => show _ = _ by rw [m, ← e, Over.mul, sub_self], by
    rw [Rk.eq_zero (Y := ι.graph.map _) fun v _ => ⟨(v, ι v), rfl, rfl⟩, zero_add, ← z]; exact Rk.mono_left fun _ => Eq.symm⟩

theorem comm_apply (f : M ⟶ N) (s) (v : M.obj a) : f.app a (M.act a a s v) = N.act a a s (f.app a v) := congr($(f.comm a a s) v)

set_option maxHeartbeats 800000 in
theorem isDefect_field {T : Set (Deg H)} (z : 0 ∈ T) : IsDefect T (offField (Y := Y)) where
  le M a := sInf_le ⟨Empty, inferInstance, ⊤, fun _ _ _ => trivial, by rw [Submodule.map_top, Submodule.range_fst, Rk.self, zero_add]; rfl⟩
  pull {M N} f a x l := by
    replace l := l 0 z
    rw [add_zero, Rate.elen_kernel_eq_Rk] at l
    rw [offField.eq_1 N, ENNReal.sInf_add]
    refine le_iInf₂ fun y ⟨α, i, Γ, h, k⟩ => sInf_le ⟨α, i, Γ.comap ((f.app a).hom.prodMap .id), fun c p m => ?_, le_trans ?_ (add_le_add k l)⟩
    · exact (congrArg (fun v => (v, _) ∈ Γ) (comm_apply f ..)).mpr (h c _ m)
    rw [add_assoc]
    exact add_le_add ((Rk.mono le_top (X' := ⊤) (Y' := (Γ.map (.fst ..)).comap (f.app a).hom) fun v ⟨p, m, e⟩ =>
        Submodule.mem_map.2 ⟨(v, p.2), show (f.app a v, p.2) ∈ Γ from (show p.1 = f.app a v from e) ▸ m, rfl⟩).trans (Rk.comap_le (f := (f.app a).hom) ⊤ (Γ.map (.fst ..))))
      ((Rk.triangle _ (f.app a).hom.ker _).trans (add_le_add (Rk.comap_le (f := (f.app a).hom) (Γ.comap (.inl ..)) ⊥) le_rfl))
  push {M N} f a := by
    rw [offField.eq_1 M, ENNReal.sInf_add, Rate.elen_cokernel_eq_Rk]
    refine le_iInf₂ fun y ⟨α, i, Γ, h, k⟩ => sInf_le ⟨α, i, Γ.map ((f.app a).hom.prodMap .id), ?_, le_trans ?_ (add_le_add k le_rfl)⟩
    · rintro c _ ⟨p, m, rfl⟩; exact ⟨_, h c p m, Prod.ext (comm_apply f ..) rfl⟩
    rw [add_right_comm, add_comm _ (Rk ⊤ (f.app a).hom.range)]
    refine add_le_add ((Rk.anti_right ?_).trans (Rk.top_map_le (f.app a).hom (Γ.map (.fst ..)))) ((Rk.mono ?_ (Submodule.map_bot _).le).trans (Rk.map_le (f := (f.app a).hom) _ ⊥))
    · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩; exact ⟨_, ⟨p, m, rfl⟩, rfl⟩
    · exact fun v ⟨p, m, e⟩ => ⟨p.1, show (p.1, 0) ∈ Γ from (show p.2 = 0 from congrArg Prod.snd e) ▸ m, congrArg Prod.fst e⟩
  sum M N a := by
    rw [offField.eq_1 M, offField.eq_1 N, sInf_eq_iInf, sInf_eq_iInf]
    refine ENNReal.le_iInf₂_add_iInf₂ fun x ⟨α, _, Γ, h, k⟩ y ⟨β, _, Δ, h', k'⟩ => ?_
    let p := ((biprod.fst : M ⊞ N ⟶ _).app a).hom; let q := ((biprod.snd : M ⊞ N ⟶ _).app a).hom
    have inj : Function.Injective (p.prod q) := Function.LeftInverse.injective (g := fun v => (biprod.inl : _ ⟶ M ⊞ N).app a v.1 + (biprod.inr : _ ⟶ M ⊞ N).app a v.2)
      fun v => congr(($(biprod.total (X := M) (Y := N))).app a v)
    refine sInf_le ⟨α ⊕ β, inferInstance, Γ.comap (p.prodMap (.funLeft _ _ .inl)) ⊓ Δ.comap (q.prodMap (.funLeft _ _ .inr)), fun c v m =>
      ⟨(congrArg (fun v => (v, _) ∈ Γ) (comm_apply (biprod.fst : M ⊞ N ⟶ _) ..)).mpr (h c _ m.1),
        (congrArg (fun v => (v, _) ∈ Δ) (comm_apply (biprod.snd : M ⊞ N ⟶ _) ..)).mpr (h' c _ m.2)⟩, le_trans ?_ (add_le_add k k')⟩
    rw [add_add_add_comm, ← Rk.prod _ (Γ.map _), ← Rk.prod (Γ.comap _), Submodule.prod_top, Submodule.prod_bot]
    refine le_trans ?_ (add_le_add (Rk.comap_le (p.prod q) _ _) (Rk.comap_le (p.prod q) _ _))
    refine add_le_add (Rk.mono le_top ?_) (Rk.mono (fun _ => id) (LinearMap.ker_eq_bot.2 inj).le)
    exact fun v ⟨⟨s, m, e⟩, t, n, f⟩ => ⟨(v, Sum.elim s.2 t.2), ⟨show (p v, s.2) ∈ Γ from (show s.1 = p v from e) ▸ m, show (q v, t.2) ∈ Δ from (show t.1 = q v from f) ▸ n⟩, rfl⟩
  twist _ _ _ := rfl

def NearEven (M : Y.Mod H) (a : Deg H) (n : ℕ) (ε : ℝ) : Prop := ∃ j : M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin n → Y.C, elen (M.obj a) ≤ Rk j.range ⊥ + .ofReal ε ∧
  ∀ c, Rk (j ∘ₗ (mul M a a (Y.const c)).hom - ev (UltraPower.mk late c) • j).range ⊥ ≤ .ofReal ε

theorem nearEven_of {α : Type} [Fintype α] {W : Submodule Y.Cᵐᵒᵖ (α → Y.C)} (h : ∀ c : Y.C, ∀ v ∈ W, ev c • v ∈ W) (l : Rk W ⊥ ≤ n) (j : M.obj a →ₗ[Y.Cᵐᵒᵖ] α → Y.C)
    (big : elen (M.obj a) ≤ Rk (j.range ⊓ W) ⊥ + .ofReal ε) (e : ∀ c, Rk (j ∘ₗ (mul M a a (Y.const c)).hom - ev (UltraPower.mk late c) • j).range ⊥ ≤ .ofReal ε) :
    NearEven M a n ε := by
  obtain ⟨s, even, z⟩ := exists_shrink h l
  refine ⟨s ∘ₗ j, big.trans (add_le_add ?_ le_rfl), fun c => ((Rk.mono ?_ (Submodule.map_bot s).le).trans (Rk.map_le ..)).trans (e c)⟩
  · rw [← Rk.map_add_ker s, LinearMap.range_comp]
    exact (add_le_add (Rk.mono_left (Submodule.map_mono inf_le_left)) ((Rk.mono_left (inf_le_inf_right _ inf_le_right)).trans z.le)).trans (add_zero _).le
  · rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, (map_sub s ..).trans (congrArg _ (even ..))⟩

theorem nearEven_of_lt (h : offField M a < .ofReal ε) (l : elen (M.obj a) ≤ n) : NearEven M a n ε := by
  obtain ⟨x, ⟨α, _, Γ, inv, k⟩, lt⟩ := sInf_lt_iff.1 h
  replace k := k.trans lt.le
  obtain ⟨F, odd, s⟩ := (isEven_subtype (W := Γ.comap (.inr ..)) ((UltraPower.mk_surjective late).forall.2 fun c v m => by simpa using inv c _ m)).exists_odd
    Function.surjective_id
  let p : Γ →ₗ[Y.Cᵐᵒᵖ] M.obj a := .fst .. ∘ₗ Γ.subtype
  let y : Γ →ₗ[Y.Cᵐᵒᵖ] α → Y.C := .snd .. ∘ₗ Γ.subtype
  let q := y - Mx.lin F ∘ₗ y
  have even c (v : Γ) : q ⟨_, inv c v v.2⟩ = ev (UltraPower.mk late c) • q v :=
    (congrArg (ev (UltraPower.mk late c) • y v - ·) (odd_mulVec (A := F) (fun i j => odd.of fun _ e => congrFun₂ e i j) (UltraPower.mk late c) (y v))).trans (smul_sub ..).symm
  have le : p.ker ≤ q.ker := fun v e => sub_eq_zero.2 (s.fix ⟨y v, show (0, v.1.2) ∈ Γ from (show v.1.1 = 0 from e) ▸ v.2⟩).symm
  obtain ⟨j, e⟩ : ∃ j : M.obj a →ₗ[Y.Cᵐᵒᵖ] α → Y.C, ∀ v, j (p v) = q v := by
    obtain ⟨ι, z⟩ := exists_embedding l
    obtain ⟨_, t⟩ := exists_shows (ι := ι ∘ₗ p.range.subtype) (le_zero_iff.1 (z ▸ (Rk.anti_right p.range.ker_subtype.le).trans (Rk.comap_le (f := p.range.subtype) ι.ker ⊥)))
    obtain ⟨A, -, e⟩ := t.exists_matrix (p.ker.liftQ q le ∘ₗ p.quotKerEquivRange.symm.toLinearMap)
    exact ⟨Mx.lin A ∘ₗ ι, fun v => (e ⟨_, v, rfl⟩).trans (congrArg (p.ker.liftQ q le) (p.quotKerEquivRange_symm_apply_image v _))⟩
  refine nearEven_of (W := q.range) ((UltraPower.mk_surjective late).forall.2 fun c _ ⟨v, e⟩ => ⟨_, e ▸ even c v⟩) ?_ j ?_ fun c => ?_
  · exact (Rk.range_left ..).trans_le ((Rk.anti_right le).trans ((Rk.range_left p ⊥).ge.trans ((Rk.mono_left le_top).trans l)))
  · have one : Rk q.ker p.ker ≤ Rk (Γ.comap (.inl Y.Cᵐᵒᵖ (M.obj a) (α → Y.C))) ⊥ := by
      refine (Rk.triangle _ ((Γ.comap (.inr ..)).subtype.range.comap y) _).trans ((add_le_add (((Rk.mono_left (X := q.ker) (X' := (Mx.img F).comap y)
        fun v e => ⟨y v, (sub_eq_zero.1 e).symm⟩).trans
        (Rk.comap_le (f := y) (Mx.img F) _)).trans s.dense.le) ((Rk.map_bot p _).ge.trans (Rk.mono_left ?_))).trans (zero_add _).le)
      rintro _ ⟨v, ⟨u, e⟩, rfl⟩; exact (congrArg (· ∈ Γ) (Prod.ext (sub_zero _) (sub_eq_zero.2 e.symm) : v.1 - (0, u.1) = (v.1.1, 0))).mp (Γ.sub_mem v.2 u.2)
    grw [inf_of_le_right fun _ ⟨v, k⟩ => ⟨p v, (e v).trans k⟩, ← k, ← one, Rk.range_left, add_left_comm, ← LinearMap.ker, ← Rk.triangle, ← Rk.map_bot]
    simpa only [p, Submodule.map_comp, Submodule.map_subtype_top] using! Rk.triangle ⊤ (.map p ⊤) ⊥
  · refine (Rk.range_left ..).trans_le ((Rk.anti_right ?_).trans (le_self_add.trans k))
    rintro _ ⟨v, m, rfl⟩
    suffices j (M.act a a (Y.all.of (a - a) (Y.const c)) v.1) = ev (UltraPower.mk late c) • j (p ⟨v, m⟩) from sub_eq_zero.2 this
    rw [sub_self, e, ← even, ← e]; rfl

theorem even_iff {m ι} {R : Matrices Y.all Y.C m} (h : R.IsMatrixModel M ι) (p : 0 ≤ ε) {A : Matrix (Fin n) (Fin (m a)) Y.C}
    {j : M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin n → Y.C} (e : A * R.act a a 1 = A) (k : ∀ v, A *ᵥ ι a v = j v) :
    (elen (M.obj a) ≤ Rk j.range ⊥ + .ofReal ε ∧ ∀ c, Rk (j ∘ₗ (mul M a a (Y.const c)).hom - ev (UltraPower.mk late c) • j).range ⊥ ≤ .ofReal ε) ↔
      Mx.rk (R.act a a 1) ≤ Mx.rk A + ε ∧ ∀ c, Mx.rk (A * R.act a a (Y.const c) - ev (UltraPower.mk late c) • A) ≤ ε := by
  have s := h.shows a
  refine and_congr ?_ (forall_congr' fun c => ?_)
  · rw [show elen (M.obj a) = _ from (congrArg (Rk · ⊥) LinearMap.range_id.symm).trans (s.rank (f := .id) s.ker s.idem s.fix), s.rank (f := j) (ι' := .id) (by simp) e k,
      ← ENNReal.ofReal_add (Mx.rk_nonneg A) p, ENNReal.ofReal_le_ofReal_iff (add_nonneg (Mx.rk_nonneg A) p)]
  · rw [s.rank (ι' := .id) (A := A * R.act a a (Y.const c) - ev (UltraPower.mk late c) • A) (by simp)
      (by rw [Matrix.sub_mul, Matrix.mul_assoc, R.mul_one (const_mem_sub c a), Matrix.smul_mul, e]), ENNReal.ofReal_le_ofReal_iff p]
    intro v; rw [sub_mulVec, ← mulVec_mulVec, h.comm (const_mem_sub c a), smul_mulVec, k, k]; rfl

theorem nearEven_iff {m ι} {R : Matrices Y.all Y.C m} (h : R.IsMatrixModel M ι) (p : 0 ≤ ε) : NearEven M a n ε ↔ ∃ A : Matrix (Fin n) _ Y.C, A * R.act a a 1 = A ∧
    Mx.rk (R.act a a 1) ≤ Mx.rk A + ε ∧ ∀ c, Mx.rk (A * R.act a a (Y.const c) - ev (UltraPower.mk late c) • A) ≤ ε :=
  ⟨fun ⟨j, l⟩ => ((h.shows a).exists_matrix j).imp fun _ ⟨e, k⟩ => ⟨e, (even_iff h p e k).1 l⟩, fun ⟨A, e, l⟩ => ⟨Mx.lin A ∘ₗ ι a, (even_iff h p e fun _ => rfl).2 l⟩⟩

theorem exists_scaled (fin : ∀ a, elen (M.obj a) ≠ ∞) (p : 0 ≤ w) (l : w ≤ 1) : ∃ N, IsMultiple w M N ∧ (∀ a, IsLat Y.C (N.obj a)) ∧
    ∀ {a n ε} {m : ℕ}, 0 ≤ ε → NearEven M a n ε → w * n ≤ m → NearEven N a m (w * ε) := by
  obtain ⟨⟨_, R, ι, h, -⟩, φ, even, rk⟩ := And.intro (exists_even fin) (exists_corner Y.C p l)
  have of := (R.map φ).of_module
  refine ⟨(R.map φ).module, fun _ _ _ _ a b x => by rw [of.rank, h.rank, ← rk]; rfl, inferInstance, fun {a n ε m} z near le => ?_⟩
  obtain ⟨A, e, big, small⟩ := (nearEven_iff h z).1 near
  have smul {β : Type} (c : Y.C) (B : Matrix (Fin n) β Y.C) : (ev c • B).map φ = ev c • B.map φ := Matrix.ext fun _ _ => even ..
  obtain ⟨u, v⟩ := (even_iff (A := A.map φ) (j := Mx.lin (A.map φ) ∘ₗ Submodule.subtype _) of (mul_nonneg p z) (by rw [Matrices.map_act, ← Matrix.map_mul, e]) fun _ => rfl).2
    ⟨by grw [Matrices.map_act, rk, rk, big, mul_add], fun c => by grw [Matrices.map_act, ← Matrix.map_mul, ← smul, ← Matrix.map_sub _ (map_sub φ), rk, small]⟩
  refine nearEven_of (W := Mx.img ((1 : Matrix (Fin n) (Fin n) Y.C).map φ)) ?_ (by simpa only [Mx.Rk_img, rk, Mx.rk_one, Fintype.card_fin, ENNReal.ofReal_le_natCast]) _ ?_ v
  · rintro c _ ⟨x, rfl⟩
    exact ⟨(ev c • 1 : Matrix (Fin n) (Fin n) Y.C).map φ *ᵥ x, 
      show (1 : Matrix (Fin n) (Fin n) Y.C).map φ *ᵥ _ = ev c • ((1 : Matrix (Fin n) (Fin n) Y.C).map φ *ᵥ x) by rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.one_mul, smul, smul_mulVec]⟩
  · rwa [inf_of_le_left]
    rintro _ ⟨x, rfl⟩; exact ⟨A.map φ *ᵥ x.1, 
      show (1 : Matrix (Fin n) (Fin n) Y.C).map φ *ᵥ A.map φ *ᵥ x.1 = A.map φ *ᵥ x.1 by rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.one_mul]⟩

theorem NearEven.reach_const (h : NearEven M a n ε) (fin : ∀ a, elen (M.obj a) ≠ ∞) (p : 0 ≤ ε) (c) : reach M a a (Y.const c) ≤ n * ‖UltraPower.mk late c‖ + 2 * ε := by
  obtain ⟨_, R, ι, of, -⟩ := exists_even fin
  obtain ⟨A, e, big, small⟩ := (nearEven_iff of p).1 h
  have m := const_mem_sub (Y := Y) c a
  have k := rk_frobenius A (R.act a a 1) (R.act a a (Y.const c))
  have t := (Mx.rk_add_le (A * R.act a a (Y.const c) - ev (UltraPower.mk late c) • A) (ev (UltraPower.mk late c) • A)).trans (add_le_add (small c) le_rfl)
  grw [sub_add_cancel, smul_eq_diagonal_mul, Mx.rk_mul_le_left (diagonal _)] at t
  rw [e, R.one_mul m, ← of.reach m] at k
  simp only [Mx.rk_diagonal, rkOf_field, norm_hom, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at t
  linarith

theorem NearEven.kernels (h : NearEven M a n ε) (fin : ∀ a, elen (M.obj a) ≠ ∞) (p : 0 ≤ ε) (k : Kernels M a v r) (c : Grand.Limit.IsConvex v.1) {s} (m : s ∈ Y.all.sec v) :
    dim M a ≤ reach M a (a + v) s + r + (n * (1 - ‖Y.fn s‖) + 2 * ε) := by
  obtain ⟨z, i, c, l, u⟩ := exists_completion c m
  have j : z * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul i (Y.const_mem_sec c)
  have := k _ (add_mem m j) u
  rw [← add_sub_cancel_left a v] at m i j
  grw [reach_add_le (fin a) m j, reach_mul_le (fin a) (const_mem_sub c a) i, h.reach_const fin p, l] at this
  linarith

theorem isOver_of_matrix {α : Type} [Fintype α] {ι : M.obj a →ₗ[Y.Cᵐᵒᵖ] α → Y.C} {E} (s : Shows ι E) (A : Matrix (Fin n) α Y.C) (e : A * E = A) (l : Mx.rk E ≤ Mx.rk A)
    (k : ∀ c v, A *ᵥ ι (mul M a a (Y.const c) v) = ev (UltraPower.mk late c) • (A *ᵥ ι v)) : Over.IsOver M a := by
  have t := Rk.range_add_ker (Mx.lin A ∘ₗ ι)
  rw [s.rank (f := Mx.lin A ∘ₗ ι) (ι' := .id) (by simp) e fun _ => rfl, ← LinearMap.range_id, s.rank (f := .id) s.ker s.idem s.fix] at t
  exact ⟨n, Mx.lin A ∘ₗ ι, le_zero_iff.1 (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (t.trans_le (by grw [add_zero, l]))), k⟩

section
variable {M : ℕ × ℕ × ℕ → Y.Mod H} (L : Over.Flat M) {ε : ℕ × ℕ × ℕ → ℝ} (pos : ∀ q, 0 ≤ ε q) (lim : Tendsto ε tripleUltrafilter (𝓝 0)) (h : ∀ q, NearEven (M q) a n (ε q))
include pos lim h

theorem exists_limit_matrix : ∃ A : Matrix (Fin n) (Fin (L.n a)) Y.flat.C, A * L.limit.act a a 1 = A ∧ Mx.rk (L.limit.act a a 1) ≤ Mx.rk A ∧
    ∀ c, A * L.limit.act a a (emb Y.flat.C Y.flat.Fn c) = ev c • A := by
  choose A e big small using fun q => (nearEven_iff (L.of q) (pos q)).1 (h q)
  rw [← map_one Y.seq, L.act_seq (s := 1) fun _ => Y.all.one_mem_sub a]
  refine ⟨limitMatrix A, (limitMatrix_mul₂ A _).symm.trans (congrArg limitMatrix (funext e)), ?_, fun c => ?_⟩
  · exact (le_of_tendsto_of_tendsto' (tendsto_limitMatrix fun q => (L.term q).act a a 1) ((tendsto_limitMatrix A).add lim) big).trans (add_zero _).le
  obtain ⟨c, rfl⟩ := mk₃_surjective.comp (UltraPower.mk_surjective late).comp_left c
  have e : emb Y.flat.C Y.flat.Fn (mk₃ (UltraPower.mk late ∘ c)) = Y.seq (Y.const <| c ·) := (emb_mk₃ _).trans (congrArg mk₃ (funext fun q => (Y.fn_const _).symm))
  rw [Function.comp_apply, e, L.act_seq fun _ => const_mem_sub _ a, ← limitMatrix_mul₂, limitMatrix_eq (T := fun q => A q * (L.term q).act a a (Y.const (c q)))
    (T' := fun q => ev (UltraPower.mk late (c q)) • A q) (squeeze_zero (fun _ => Mx.rk_nonneg _) (fun q => small q (c q)) lim)]
  exact Matrix.ext fun i j => (map_mul mk₃ (fun q => ev (UltraPower.mk late (c q))) fun q => A q i j).trans (congrArg (· * _) (move_mk₃ ..).symm)

theorem isOver_flat : Over.IsOver L.mod a := by
  obtain ⟨A, e, l, k⟩ := exists_limit_matrix L pos lim h
  refine isOver_of_matrix (M := L.mod) (ι := Submodule.subtype _) (L.limit.of_module.shows a) A e l fun c v => ?_
  refine (congrArg (A *ᵥ ·) (L.mul_apply (const_mem_sub c a) v)).trans ?_
  rw [Y.flat.fn_const, mulVec_mulVec, k]; exact smul_mulVec ..

theorem kernels_flat (big : X.IsBig H) {δ : ℝ} (p : 0 < δ) (c : Grand.Limit.IsConvex v.1) (k : ∀ q, Kernels (M q) a (v + δ • (convex P).polar H) r) :
    Kernels L.mod a v r := fun s m u => by
  rw [← add_sub_cancel_left a v] at m c k
  generalize a + v = b at *
  rw [L.reach_mod m]
  replace m := fn_mem_wideSec m; replace u := u.map Y.flat.fn
  generalize Y.flat.fn s = s at *
  obtain ⟨τ, den, t, f, e⟩ := exists_den big m
  obtain ⟨θ, f⟩ := Eventually.exists f
  have unit := isUnit_iff_rank.1 (e ▸ u.mul den.2)
  have one : 1 ∈ Y.wide.sec ↑(a + (b - a + δ • (convex P).polar H) - b) := Y.wide.one ((big.smul p).nonneg.trans_eq (by push_cast; abel))
  have den := show Y.seq τ ∈ Y.wide.sec ↑(a - a) by simpa using! den.1.mem big (zero_mem (convex P).Convex)
  obtain ⟨t', i, q⟩ : ∃ t' : _ → Y.Ring, (∀ q, t' q ∈ Y.all.sec ↑(b - a + δ • (convex P).polar H)) ∧ Y.seq t' = Y.seq t :=
    ⟨fun q => if θ.1 q ≤ δ then t q else 0, fun q => by
      dsimp only; split; exacts [Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right ‹_› big.nonneg)) (f q), zero_mem _],
      mk₃_eq_iff.2 (tendsto_const_nhds.congr' ((θ.2.2.eventually_le_const p).mono fun q l => by simp [l]))⟩
  have reach := L.tendsto_reach (a := a) (b := a + (b - a + δ • (convex P).polar H)) (by simpa only [add_sub_cancel_left] using i)
  have := le_of_tendsto_of_tendsto' (L.tendsto_dim a) ((reach.add_const r).add ((((tendsto_mk₃ (Y.fn <| t' ·)).const_sub 1).const_mul _).add (lim.const_mul 2)))
    fun q => (h q).kernels (L.finite q) (pos q) (k q) (Grand.Limit.Divisors.add_mem c (big.smul p).convex) (i q)
  rw [show ‖mk₃ (Y.fn <| t' ·)‖ = 1 from (congrArg _ q).trans unit, sub_self, mul_zero, mul_zero, add_zero, add_zero, q, ← e,
    ← L.limit.mul den (by simpa using Y.wide.mul_mem_sub m one)] at this
  grw [this, Mx.rk_mul_le_left, ← _root_.one_mul s, ← L.limit.mul m one, Mx.rk_mul_le_right, _root_.one_mul]

end

end FormsAsCovers.Summit.Transport.Frame
