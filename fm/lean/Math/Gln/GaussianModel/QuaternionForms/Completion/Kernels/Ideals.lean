import Gln.GaussianModel.QuaternionForms.Completion.Kernels.QuotientLattice
import Gln.GaussianModel.QuaternionForms.Completion.Basic
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Theorems

noncomputable section
namespace QuaternionForms.Kernels
open GaussianFoundations.Laurent Set Function Filter Topology PowerSeries Global
open GaussianFoundations (Flow)
open scoped ENNReal MvPowerSeries.WithPiTopology

variable {F R L ι : Type} [VField F] [NRing R] [CField L] {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem pair_induction {p : Pair F → Prop} {b : Pair F} (h : b ⫫ z) (var : ∀ a, a ⫫ z → p (ConfigurationRing.var F 0 a) ∧ p (ConfigurationRing.var F 1 a))
    (add : ∀ a b, p a → p b → p (a + b)) (mul : ∀ a b, p a → p b → p (a * b)) : p b := by
  have up {α : Type} [MulAction 𝔖 α] [Nominal α] (x : α) : ∃ f : Frame, ∀ g : 𝔖, g • f ⫫ z → g • x ⫫ z := (exists_frame x).imp fun f l g a => by
    simpa using (l.of_frame (by simpa using a.symm.smul g⁻¹ : g⁻¹ • z ⫫ f)).symm.smul g
  let Q : Subsemiring (Pair F) := {
    carrier := {b | ∃ f : Frame, ∀ g : 𝔖, g • f ⫫ z → p (g • b)}
    zero_mem' := (up (0 : 𝒪 F)).imp fun _ u g a => by simpa using (var _ (u g a)).1
    one_mem' := (up (1 : 𝒪 F)).imp fun _ u g a => by simpa using (var _ (u g a)).1
    add_mem' := fun ⟨f, h⟩ ⟨f', k⟩ => (up (f, f')).imp fun _ u g a => by
      simpa using add _ _ (h g (prod_apart.1 (u g a)).1) (k g (prod_apart.1 (u g a)).2)
    mul_mem' := fun ⟨f, h⟩ ⟨f', k⟩ => (up (f, f')).imp fun _ u g a => by
      simpa using mul _ _ (h g (prod_apart.1 (u g a)).1) (k g (prod_apart.1 (u g a)).2) }
  have m (i a) : ConfigurationRing.var F i a ∈ Q := (up a).imp fun _ u g d => by have := var _ (u g d); fin_cases i <;> simp_all only [map_smul] <;> simp [this]
  obtain ⟨f, k⟩ : b ∈ Q := RTensor.mem (Q := ({ Q with neg_mem' := fun h => by simpa using Q.mul_mem (m 0 (-1)) h } : Subring (Pair F)))
    (fun a => show ConfigurationRing.base F _ a ∈ Q from (ConfigurationRing.var F (0 : Fin 2)).const a ▸ m 0 _) m b
  obtain ⟨g, e, a⟩ := h.exists_copy f
  exact e ▸ k g a

theorem exists_within_mem (c : ConstResidue F) {N : RIdeal (𝒪 F)} (two : ∀ q, ∀ a ∈ N, 𝒪.ofConst F q * a ∈ N) {a : 𝒪 F} {t : ℝ} (m : a ∈ N)
    (l : ¬t ≤ v (a : F)) : ∃ τ ∈ N, Within 0 t (τ : F) := by
  obtain ⟨s, l, p⟩ : ∃ s < t, rks s (a : F) ≠ 0 := by simpa [le_v_iff_rks] using l
  have z : 0 ≤ s := not_lt.1 fun h => p (rks_eq_zero_of_le a.v_nonneg h)
  obtain ⟨b, h⟩ := exists_splits s (a : F)
  obtain ⟨τ, w⟩ := Levels.exists_near F z l
  obtain ⟨x, y, e⟩ := exists_compression (x := c.red (.mk _ h.left)) (n := ⌈(rks s (a : F))⁻¹⌉₊) <| by
    rw [c.rank_red, 𝒪.coe_mk, rks_idem h.idem_left le_rfl, h.rank_left, ← inv_le_iff_one_le_mul₀ ((rks_nonneg ..).lt_of_ne' p)]
    exact Nat.le_ceil _
  have u : Within 0 0 (∑ i, 𝒪.ofConst F (x i) * .mk _ h.left * 𝒪.ofConst F (y i)).val :=
    within_iff_rks.2 ⟨𝒪.v_nonneg _, by rw [← c.rank_red]; simp [-ConstResidue.rank_red, e]⟩
  refine ⟨_ * τ, ?_, (u.mul w).mono (by simpa) (by simp)⟩
  rw [Finset.sum_mul]
  refine N.sum_mem fun i _ => ?_
  convert two (x i) _ (RIdeal.mul_mem m (.mk (b * y i * τ)
    (by simpa using le_v_mul (h.inv.trans (v_le_mul_right (𝒪.ofConst F (y i)).v_nonneg _)) w.le))) using 1
  ext; simp [mul_assoc]

variable {Z : Flow} {α : Translations L Z} {o : α.Place} (A : o.Germ) {c : Const A.F →ᵣ R}

@[simps] def pt (x : Point c) : Var (c.comp A.const.toNHom) := ⟨x.hom.comp A.y.hom, fun _ => x.const (A.const _)⟩

def two : Two L →ᵣ Pair A.F := (pt A (ConfigurationRing.var _ 0)).pair (pt A (ConfigurationRing.var _ 1))

variable {A}

@[simp] theorem two_x (a) : two A (Two.x L a) = ConfigurationRing.var _ 0 (A.y a) := by simp [two]
@[simp] theorem two_y (a) : two A (Two.y L a) = ConfigurationRing.var _ 1 (A.y a) := by simp [two]
theorem pair_two (x y : Point c) (f) : x.pair y (two A f) = (pt A x).pair (pt A y) f := Var.map_pair ..
theorem int_y (σ : o.D) (a) : A.S.int σ (A.y a) = A.y (α.ent σ a) := 𝒪.ext (A.equivariant ..)
theorem rks_y (a) : rks 0 ((A.y a : A.F) - A.const (o.z a)) = 0 := A.value (by simp)

variable (A) in
theorem residue : ConstResidue A.F := fun x => by
  obtain ⟨a, h⟩ := A.dense x 1
  have m := A.finite.1 (by simpa using le_v_sub x.v_nonneg (le_v_of_le h zero_le_one) : 0 ≤ v (A.ι a))
  refine ⟨_, (A.const (o.z a)).mem, ?_⟩
  rw [← sub_add_sub_cancel _ (A.ι a), A.coe_const, rks_add_of_rks_eq_zero (A.value m), rks_eq_zero_of_le h one_pos]

@[simp] theorem red_y (a) : (residue A).red (A.y a) = A.const (o.z a) := (residue A).red_eq_iff.2 (rks_y a)

variable (Γ : Ideals α) (T : SeriesSpace A.F) {P Q : Profile Z} {f : Two L}

def ker (P : Profile Z) : RIdeal (𝒪 A.F)⟦X⟧ := cl ((Γ.I P).push (T.pair.comp (two A).toAct))

variable {Γ T}

theorem isClosed_ker : IsClosed (ker Γ T P : Set (𝒪 A.F)⟦X⟧) := isClosed_cl
theorem mem_ker (m : f ∈ Γ.I P) : T.pair (two A f) ∈ ker Γ T P := le_cl (RIdeal.mem_push (T.pair.comp (two A).toAct) m)
theorem ker_anti : Antitone (ker Γ T) := fun _ _ l => cl_le (RIdeal.push_le _ |>.2 fun _ m => mem_ker (Γ.anti l m)) isClosed_ker

theorem of_le_pull [Nominal γ] {c : Const L →ᵣ R} {x y : Var c} {Ψ : Act R (MvPowerSeries ι (𝒪 A.F))} {N : RIdeal _}
    (closed : hull c (N.pull Ψ) ≤ N.pull Ψ) (z : γ) (h : ∀ f ∈ Γ.I P, f ⫫ z → Ψ (x.pair y f) ∈ N) : Γ.of P x y ≤ N.pull Ψ := by
  obtain ⟨s, a, m, l⟩ := Γ.exists_generators P z
  exact (RIdeal.push_le _).2 fun f k => closed <| map_mem_hull (l k) _ (by simp) fun _ k => le_hull <|
    (iSup_le fun n => img_le.2 (h _ (m n) (a.apply n)) : ⨆ n, img (s n) ≤ (N.pull Ψ).pull (x.pair y)) k

theorem hull_pair {N : RIdeal (𝒪 A.F)⟦X⟧} (c : IsClosed (N : Set (𝒪 A.F)⟦X⟧)) :
    hull ((ConfigurationRing.base A.F _).comp A.const.toNHom) (N.pull T.pair) ≤ N.pull T.pair :=
  hull_pull A.base (T.frames 0) (fun q a => (congrArg T.pair ((ConfigurationRing.var _ 1).const _).symm).trans (T.pair_snd (A.base.apart a))) c

theorem ker_le [Nominal γ] {N : RIdeal (𝒪 A.F)⟦X⟧} (c : IsClosed (N : Set (𝒪 A.F)⟦X⟧)) (z : γ) (h : ∀ f ∈ Γ.I P, f ⫫ z → T.pair (two A f) ∈ N) :
    ker Γ T P ≤ N := cl_le ((RIdeal.push_le _).2 fun _ m => of_le_pull (hull_pair c) z h (RIdeal.mem_push _ m)) c

theorem lies_ker : Lies (range T.frame) (ker Γ T P) := by
  have (g : 𝔖) (e : g • T.act = T.act) : ker Γ T P ≤ g⁻¹ • ker Γ T P :=
    ker_le (isClosed_ker.preimage (continuous_copy _)) (T.frames 0, g⁻¹ • T.frames 0) fun f m a => by
      rw [RIdeal.mem_copy, inv_inv, pair_induction (p := fun b => g • T.pair b = T.pair (g • b)) ((two A).apart a) (fun a h => ?_)
        (by simp +contextual) (by simp +contextual)]
      · simpa using mem_ker (T := T) (Γ.smul_mem g m)
      obtain ⟨h, k⟩ := apart_prod.1 h
      replace k : g • a ⫫ T.frames 0 := by simpa using k.smul g
      rw [← map_smul (ConfigurationRing.var _ _).hom, ← map_smul (ConfigurationRing.var _ _).hom, T.pair_fst h, T.pair_snd h, T.pair_fst k, T.pair_snd k]
      simp [T.actOver_apply, Act.smul_eq_iff.1 e]
  refine (lies_iff (countable_range _)).2 fun g h => le_antisymm ?_ (by simpa using this g⁻¹ (inv_smul_eq_iff.2 (T.lies.fixed h).symm))
  simpa using (RIdeal.copy_le_copy (g := g)).2 (this g (T.lies.fixed h))

theorem stable_ker {a : 𝒪 A.F} (h : a ⫫ T.frame) : T.actOver (𝒪.ofConst _) a ∈ (ker Γ T P).stab :=
  RIdeal.mem_stab_iff_le.2 <| ker_le (isClosed_ker.preimage (continuous_const_mul _)) (T.frames 0, a) fun f m d => by
    rw [RIdeal.mem_colon, (pair_induction (p := fun b => Commute (T.actOver (𝒪.ofConst _) a) (T.pair b)) ((two A).apart d) (fun b k => ?_)
      (fun _ _ x y => by simpa using x.add_right y) fun _ _ x y => by simpa using x.mul_right y).eq]
    · exact RIdeal.mul_mem (mem_ker m) _
    obtain ⟨k, l⟩ := apart_prod.1 k
    rw [T.pair_fst k, T.pair_snd k]
    have := T.act_apart (T.frames_zero_fst ▸ Frame.fst_apart k.symm)
    exact ⟨l.symm.comm.map _, (Series.C_apart₁ (Apart.symm (by rw [T.actOver_apply]; apart))).symm.comm⟩

theorem order_le_red (n : A.Normal Γ) : T.order (P.comap (Cocompact.incl o.D)).mass ≤ (ker Γ T P).push (residue A).red.series := by
  have red (a) : (residue A).red.series (T.actOver (𝒪.ofConst _) a) = T.act a := PowerSeries.ext (by simp [T.actOver_apply])
  have fr (a : 𝒪 A.F) : fresh (T.frames 0) 0 a ⫫ T.frame := T.frames_zero_fst ▸ Frame.apart_fst (by simp)
  let N := (((ker Γ T P).push (residue A).red.series).pull T.act).pull (freshHom (T.frames 0) 0)
  have l : Γ.of P A.y A.origin ≤ N := (RIdeal.push_le _).2 fun f m => by
    obtain ⟨g, e⟩ := exists_fresh_eq (T.frames 0) 0 f
    refine (mem_push_red _).2 ⟨_, mem_ker (e ▸ Γ.smul_mem g m : fresh (T.frames 0) 0 f ∈ _), ?_⟩
    rw [pair_induction (p := fun b => (residue A).red.series (T.pair b) = T.act ((Point.id _).pair ((residue A).origin _) b))
      ((two A).apart (fresh_apart ..)) (fun a h => ?_) (by simp +contextual) (by simp +contextual), two,
      Var.map_pair _ A.y A.origin _ (by simp) (by simp [Translations.Place.Germ.base])]
    · simp
    · simp [T.pair_fst h, T.pair_snd h, red, T.const ((residue A).red.apart (T.frames_zero_fst ▸ Frame.apart_fst h))]
  have left (x) (a) (m : a ∈ N) : x * a ∈ N := let ⟨g, k, e⟩ := (mem_push_red _).1 m
    (mem_push_red _).2 ⟨_, stable_ker (fr x) g k, by simp [red, e]⟩
  set m := (P.comap (Cocompact.incl o.D)).mass
  have p : 0 ≤ m := Profile.mass_nonneg _
  refine le_push_red _ isClosed_ker (le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_))
  obtain ⟨a, k, len⟩ : ∃ a ∈ Γ.of P A.y A.origin, len (a : A.F) < .ofReal (m + ε) := by
    simpa only [Len_top, iInf_lt_iff, exists_prop] using (n P).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 (by simpa : m < m + ε))
  obtain ⟨τ, this, w⟩ := exists_within_mem (residue A) (fun _ => left _) (l k) (mt le_len len.not_ge)
  obtain ⟨g, c⟩ := exists_fresh_eq (T.frames 0) 0 τ
  refine (Gauge.anti_right _ ((T.order_le_img (s := m + ε) (fr τ) ?_).trans (img_le.2 this))).trans (by simp [T.rk_order p])
  exact c ▸ w.smul g

variable (j : A.Jets Γ T) (n : A.Normal Γ)
include j n

theorem isBasisMod_ker {κ : Type} [Fintype κ] {p : κ → Const A.F} {b} (h : IsBasisMod C (T.order (P.comap (Cocompact.incl o.D)).mass) p b) :
    IsBasisMod C (ker Γ T P) (fun i => 𝒪.ofConst _ (p i)) fun i => (𝒪.ofConst _).series (b i) :=
  isBasisMod_of_levels _ isClosed_ker h (order_le_red n) fun s => by
    grw [← T.order_of_nonpos le_rfl, T.rk_order le_rfl, sub_zero,
      j (T.pair.comp (two A).toAct) ⟨T.frames 0, fun a d => by simp [T.pair_fst (A.y.hom.apart d), T.pair_snd (A.y.hom.apart d)]⟩]
    refine iSup_mono fun N => (Gauge.triangle _ _ (ker Γ T P ⊔ deep s ⊔ img (X ^ N)) _).trans_eq ?_
    have := levelLE_cl ((Γ.I P).push (T.pair.comp (two A).toAct)) N s
    rw [iSup_unique] at this
    convert add_zero _
    rw [sup_assoc (ker ..), Gauge.sup_left, add_eq_zero]
    exact ⟨this, Gauge.eq_zero _ (by order)⟩

theorem exists_basis (m : ℝ) : ∃ (k : ℕ) (p : Fin k → 𝒪 A.F) (b : _), ∀ P : Profile Z, (P.comap (Cocompact.incl o.D)).mass = m →
    IsBasisMod C (ker Γ T P) p b ∧ SRk ⊤ (ker Γ T P) = .ofReal m := by
  obtain ⟨f, k, -, e, d⟩ := T.exists_order_eq m
  obtain ⟨p, -, -, h⟩ := exists_division d (apart_unit (z := f))
  have h := e ▸ h.toIsBasisMod
  refine ⟨k, fun i => 𝒪.ofConst _ (p i), fun i => (𝒪.ofConst _).series (monomial i (p i)), ?_⟩
  rintro P rfl
  refine ⟨isBasisMod_ker j n h, (seriesRank_eq_sum_of_isBasisMod (isBasisMod_ker j n h)).trans ((seriesRank_eq_sum_of_isBasisMod h).symm.trans ?_)⟩
  rw [← T.order_of_nonpos le_rfl, T.rk_order le_rfl, sub_zero]

theorem isKernel_ker (P) : T.IsKernel (ker Γ T P) := ⟨lies_ker, stable_ker, let ⟨k, p, b, h⟩ := exists_basis j n _; ⟨k, p, b, (h P rfl).1⟩⟩
theorem rk_ker (P) : SRk ⊤ (ker Γ T P) = .ofReal (P.comap (Cocompact.incl o.D)).mass := let ⟨_, _, _, h⟩ := exists_basis j n _; (h P rfl).2

theorem ker_le_ker (l : P.comap (Cocompact.incl o.D) ≤ Q.comap (Cocompact.incl o.D)) : ker Γ T Q ≤ ker Γ T P := by
  obtain ⟨_, _, _, h⟩ := exists_basis j n (Q.comap (Cocompact.incl o.D)).mass
  exact ((h (P ⊔ Q) (by simp [l])).1.eq_of_le (h Q rfl).1 (ker_anti le_sup_right)).ge.trans (ker_anti le_sup_left)

end QuaternionForms.Kernels
