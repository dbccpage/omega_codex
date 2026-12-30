import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.HallGenerators

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open GaussianFoundations.TestsBoundedBy (even odd spare)

variable {P C F α : Type} [Divisors P] [OpField C] [OpField F] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H}

local notation "𝐡" => Tests.Space.polar H

theorem exists_odd_of {E : Matrix α α F} (all : ∀ g : 𝔖, E * spare g • E = spare g • E) : ∃ Q : Matrix α α F, Q.map od * E = E ∧ E * Q.map od = Q.map od := by
  have mul (g : 𝔖) (A B : Matrix α α F) : g • (A * B) = g • A * g • B := Matrix.map_mul (f := MulSemiringAction.toRingHom 𝔖 F g)
  obtain ⟨V, -, v, l⟩ := (Nominal.lies fun i j => E i j).exists_countable
  replace l : Lies V E := l
  obtain ⟨g, far⟩ := Site.exists_disjoint (v.preimage even.injective) (v.preimage even.injective)
  obtain ⟨f, fix, o⟩ := Free.exists_into (v.image (spare g)) l odd
  replace o : Lies (range odd) fun i j => (f • E) i j := o.mono <| union_subset (by
    rintro _ ⟨⟨t, m, rfl⟩, n⟩; obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
    exacts [(disjoint_left.1 far (by simpa using n) ⟨t, m, rfl⟩).elim, by simp]) subset_rfl
  choose Q e using fun i j => exists_oddEmbedding_eq ((o.apply i).apply j)
  have back : spare g • E * E = E := by simpa only [mul, map_inv, smul_inv_smul] using congrArg (spare g • ·) (all g⁻¹)
  have p := congrArg (f • ·) (all g); have q := congrArg (f • ·) back
  simp only [mul, (l.image _).fixed fix] at p q
  refine ⟨.of Q, (Matrix.ext e : (Matrix.of Q).map od = f • E) ▸ ⟨?_, ?_⟩⟩
  · exact (congrArg _ back.symm).trans (by rw [← Matrix.mul_assoc, p, back])
  · exact (congrArg _ q.symm).trans (by rw [← Matrix.mul_assoc, all, q])

theorem spare_mulVec {β : Type} (g : 𝔖) {M : Matrix β α F} (o : ∀ i j, Lies (range odd) (M i j)) (v) : M *ᵥ (spare g • v) = spare g • (M *ᵥ v) :=
  funext fun i => by simp only [mulVec, dotProduct, Pi.smul_apply, Finset.smul_sum, smul_mul', fun j => (o i j).fixed (g := spare g) (by simp)]

theorem exists_odd_img {Z : Submodule Fᵐᵒᵖ (α → F)} (s : Saturated Z) (k : ∀ g : 𝔖, ∀ v ∈ Z, spare g • v ∈ Z) : ∃ Q : Matrix α α F, Mx.img (Q.map od) = Z := by
  obtain ⟨W, rfl⟩ := Mx.exists_eq_img (saturated_iff_fg.1 s)
  obtain ⟨B, reg, -⟩ := Mx.regular W
  obtain ⟨Q, x, y⟩ := exists_odd_of (E := W * B) fun g => Matrix.ext fun i j => by
    obtain ⟨u, q⟩ := k g _ (Mx.img_mul_le W B (Mx.col_mem _ j))
    exact congrFun (q ▸ (mulVec_mulVec u (W * B) W).trans (congrArg (· *ᵥ u) reg) : (W * B) *ᵥ (spare g • fun i => (W * B) i j) = spare g • fun i => (W * B) i j) i
  exact ⟨Q, le_antisymm (Mx.img_le_img.2 ⟨_, y.symm.trans (Matrix.mul_assoc ..)⟩) (Mx.img_le_img.2 ⟨W * B * W, by rw [← Matrix.mul_assoc, x, reg]⟩)⟩

section
variable (C) [Consts C F] [Serves C F]

theorem exists_swap (g : 𝔖) {S : Set F} (c : S.Countable) : ∃ θ : C, IsUnit θ ∧ ∀ x ∈ S, ev (emb C F θ) * x = spare g • x * ev (emb C F θ) := by
  obtain ⟨x, all⟩ := countable_iff_exists_subset_range.1 c
  obtain ⟨V, -, v, l⟩ := (lies_prod.2 ⟨Nominal.lies x, Nominal.lies (spare g • x)⟩).exists_countable
  obtain ⟨θ, u, o, e⟩ := Serves.out (K := C) (spare g) (V ∩ range odd) x (v.mono inter_subset_left) (by rintro _ ⟨-, s, rfl⟩; simp)
  obtain ⟨f, fix, o⟩ := Free.exists_into v o even
  obtain ⟨t, q⟩ := exists_even (o.mono fun t => by obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp +contextual)
  refine ⟨t, isUnit_iff_rank.2 (by rw [← norm_hom ev t, q, Laurent.rank_smul, isUnit_iff_rank.1 u]), fun _ m => ?_⟩
  obtain ⟨n, rfl⟩ := all m
  have : f • (emb C F θ * x n) = f • (spare g • x n * emb C F θ) := congrArg _ (e n)
  rw [← map_ev, q, map_smul]
  rwa [smul_mul', smul_mul', ((lies_prod.1 l).1.apply n).fixed fix, show f • spare g • x n = _ from ((lies_prod.1 l).2.apply n).fixed fix] at this

theorem exists_witness (x : α → F) : ∃ w : C, ∀ (g : 𝔖) θ, ev θ * w = spare g • w * ev θ → ∀ i, ev (emb C F θ) * x i = spare g • x i * ev (emb C F θ) := by
  obtain ⟨y, all⟩ := countable_iff_exists_subset_range.1 (countable_range x)
  obtain ⟨f, move⟩ := exists_move_on odd (countable_range x)
  obtain ⟨w, u, -, e⟩ := Serves.out (K := C) f ∅ y countable_empty nofun
  refine ⟨w, fun g θ h i => ((u.map (emb C F)).map (MulSemiringAction.toRingHom 𝔖 F (spare g))).mul_left_cancel ?_⟩
  obtain ⟨n, q⟩ := all ⟨i, rfl⟩
  have p : emb C F w * x i = od (x i) * emb C F w := (q ▸ e n).trans (congrArg (· * _) (move _ ⟨i, rfl⟩).symm)
  have r := congrArg (spare g • ·) p
  replace h := congrArg (emb C F) h
  simp only [_root_.map_mul, map_ev, _root_.map_smul] at h
  simp only [smul_mul', (lies_range_odd_oddEmbedding (x i)).fixed (g := spare g) (by simp)] at r
  rw [MulSemiringAction.toRingHom_apply, ← mul_assoc, ← h, mul_assoc, p, (commute_evenEmbedding_oddEmbedding ..).left_comm, h, ← mul_assoc, ← r, mul_assoc]

theorem exists_odd {E : Matrix α α F} (h : ∀ c : C, E * ev (emb C F c) • E = ev (emb C F c) • E) : ∃ Q : Matrix α α F, Q.map od * E = E ∧ E * Q.map od = Q.map od :=
  exists_odd_of fun g => by
    obtain ⟨θ, u, e⟩ := exists_swap C g (countable_range fun p : α × α => E p.1 p.2)
    have := h θ
    rw [show ev (emb C F θ) • E = op (ev (emb C F θ)) • spare g • E from Matrix.ext fun i j => e _ ⟨(i, j), rfl⟩, Matrix.mul_smul] at this
    exact ((u.map (emb C F)).map ev).op.smul_left_cancel.1 this

end

variable (M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ))

def IsThick (e : Deg H) : Prop := ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃a b s⦄, a = e ∨ b = e → b = a + θ • 𝐡 → s ∈ Y.all.sec ↑(θ • 𝐡) → IsUnit s →
  dim M a + dim M b - 2 * reach M a b s ≤ ε

variable [Consts Y.C F]

structure Embeds {n : ℕ} (ι : M.obj a →ₗ[Fᵐᵒᵖ] Fin n → F) : Prop where
  ker : Rk ι.ker ⊥ = 0
  const (c v) : ι (M.act a a (Y.all.of (a - a) (Y.const c)) v) = ev (emb Y.C F (UltraPower.mk late c)) • ι v

variable {G : Degrees H} {n : Deg H → ℕ}

structure Rows.IsRowMatrixModel (R : Rows F G n Y.all.sec) (ι : ∀ a, M.obj a →ₗ[Fᵐᵒᵖ] Fin (n a) → F) : Prop where
  shows {a : Deg H} : G a → Shows (ι a) (R.act a a 1)
  comm {a b : Deg H} {s : Y.Ring} : G a → G b → s ∈ Y.all.sec ↑(b - a) → ∀ v, R.act a b s *ᵥ ι a v = ι b (M.act a b (Y.all.of (b - a) s) v)

variable {M} {ι : ∀ a, M.obj a →ₗ[Fᵐᵒᵖ] Fin (n a) → F}

omit [Consts Y.C F] in
theorem Rows.IsRowMatrixModel.reach {R : Rows F G n Y.all.sec} (h : R.IsRowMatrixModel M ι) {s} (p : G a) (q : G b) (m : s ∈ Y.all.sec ↑(b - a)) : Model.reach M a b s = Mx.rk (R.act a b s) := by
  refine congrArg ENNReal.toReal (.trans (b := Rk (((M.act a b (Y.all.of (b - a) s)).hom.range).map (ι b)) ⊥) ?_ ?_)
  · rw [Rk.map_bot]; exact ((Rk.triangle _ (ι b).ker _).trans_eq (by rw [(h.shows q).ker, add_zero])).antisymm (Rk.anti_right bot_le)
  rw [← LinearMap.range_comp, ← show Mx.lin (R.act a b s) ∘ₗ ι a = ι b ∘ₗ _ from LinearMap.ext (h.comm p q m), LinearMap.range_comp]
  refine (Rk.mono_left LinearMap.map_le_range).antisymm ((Rk.triangle _ ((ι a).range.map (Mx.lin (R.act a b s))) _).trans (add_le_of_nonpos_left ?_))
  exact (Rk.mono_left ((congrArg Mx.img (R.mul_one m)).ge.trans (Mx.img_mul ..).le)).trans ((Rk.map_le ..).trans_eq (h.shows p).dense)

variable [Serves Y.C F]

theorem exists_common (g : 𝔖) (s : Y.Ring) (x : α → F) : ∃ c, IsUnit (UltraPower.mk late c) ∧ Y.const c * s = g • s * Y.const c ∧
    ∀ i, ev (emb Y.C F (UltraPower.mk late c)) * x i = spare g • x i * ev (emb Y.C F (UltraPower.mk late c)) := by
  obtain ⟨w, k⟩ := exists_witness Y.C x
  obtain ⟨w, rfl⟩ := UltraPower.mk_surjective late w
  obtain ⟨θ, u, e⟩ := exists_swap (UltraPower Y.K late) g ((countable_range (ev <| s ·)).union (countable_range (emb _ (UltraPower Y.F late) <| w ·)))
  refine ⟨fun _ => θ, u.map (UltraPower.diag late), funext fun n => sub_eq_zero.1 (norm_eq_zero.1 ?_), k g _ ?_⟩
  · have := e _ (.inl ⟨n, rfl⟩)
    rw [show spare g • ev (s n) = ev (g • s n) from Mean.smul_move (TestsBoundedBy.spare_even g) _, ← _root_.map_mul, ← _root_.map_mul] at this
    exact (norm_hom ev _).symm.trans (norm_eq_zero.2 ((map_sub ..).trans (sub_eq_zero.2 this)))
  rw [← show UltraPower.mk late (fun _ => ev θ) = ev (UltraPower.mk late fun _ => θ) from map_ev (UltraPower.diag late) θ, UltraPower.smul_mk, ← _root_.map_mul, ← _root_.map_mul]
  exact congrArg _ (funext fun n => (emb _ (UltraPower Y.F late)).injective (by simpa only [Pi.mul_apply, Pi.smul_apply, _root_.map_mul, map_ev, _root_.map_smul] using e _ (.inr ⟨n, rfl⟩)))

theorem Embeds.exists_odd {k} {f : M.obj a →ₗ[Fᵐᵒᵖ] Fin k → F} (h : Embeds M f) : ∃ Q : Matrix (Fin k) (Fin k) F, Shows f (Q.map od) := by
  obtain ⟨E, s⟩ := exists_shows h.ker
  obtain ⟨Q, left, right⟩ := Weak.exists_odd Y.C (E := E) <| (UltraPower.mk_surjective late).forall.2 fun c => by
    simpa only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul] using s.ext (A := E * ev (emb Y.C F (UltraPower.mk late c)) • (1 : Matrix (Fin k) _ F))
      (B := ev (emb Y.C F (UltraPower.mk late c)) • 1) fun v => by rw [← mulVec_mulVec, smul_mulVec, one_mulVec, ← h.const, s.fix]
  exact ⟨Q, { ker := h.1, fix := fun v => by rw [← s.fix, mulVec_mulVec, left], dense := le_zero_iff.1 ((Rk.mono_left (right ▸ Mx.img_mul_le ..)).trans_eq s.dense) }⟩

theorem Embeds.exists_small {k} {f : M.obj a →ₗ[Fᵐᵒᵖ] Fin k → F} (h : Embeds M f) : ∃ f : M.obj a →ₗ[Fᵐᵒᵖ] Fin ⌈dim M a⌉₊ → F, Embeds M f := by
  obtain ⟨Q, s⟩ := h.exists_odd
  have fin : Rk (⊤ : Submodule Fᵐᵒᵖ (M.obj a)) ⊥ ≠ ⊤ := ne_top_of_le_ne_top (Rk.ne_top f.range ⊥) ((Rk.triangle _ f.ker _).trans_eq (by rw [h.ker, add_zero, Rk.range_left]; rfl))
  have : Mx.rk (Q.map od) ≤ dim M a := ENNReal.toReal_mono fin ((Rk.triangle _ f.range _).trans (by rw [s.dense, zero_add, Rk.range_left]; exact Rk.anti_right bot_le))
  obtain ⟨U, W, q⟩ := exists_through (A := Q) (p := (1 : Matrix (Fin ⌈dim M a⌉₊) _ F)) (mul_one 1) (by rw [← Action.rk_map od Q]; exact this.trans (by simpa using Nat.le_ceil _))
  refine ⟨Mx.lin (W.map od) ∘ₗ f, le_zero_iff.1 ((Rk.mono_left fun v (z : W.map od *ᵥ f v = 0) => ?_).trans_eq h.1), fun c v => ?_⟩
  · rw [LinearMap.mem_ker, ← s.fix, ← q, Matrix.map_mul, ← mulVec_mulVec, z, mulVec_zero]
  · rw [LinearMap.comp_apply, h.const]; exact odd_mulVec (A := W.map od) (fun i j => lies_range_odd_oddEmbedding (W i j)) _ (f v)

theorem exists_shown (h : ∀ a, G a → Embeds M (ι a)) : ∃ R : Rows F G n Y.all.sec, R.IsRowMatrixModel M ι ∧ ∀ a, (∃ Q : Matrix _ _ F, Q.map od = R.act a a 1) ∧
    ∀ c, R.act a a (Y.const c) = ev (emb Y.C F (UltraPower.mk late c)) • R.act a a 1 := by
  choose! Q k using fun a g => (h a g).exists_odd
  have eq {a b} {x y : Matrix (Fin (n b)) (Fin (n a)) F} (g : G a) (p : x * (Q a).map od = x) (q : y * (Q a).map od = y) (e : ∀ v, x *ᵥ ι a v = y *ᵥ ι a v) : x = y :=
    p.symm.trans (((k a g).ext e).trans q)
  obtain ⟨R, spec⟩ := Rows.exists_of (G := G) (K := F) (n := n) Y.all.one_mem_sub (fun a b s x => x * (Q a).map od = x ∧ ∀ v, x *ᵥ ι a v = ι b (M.act a b (Y.all.of (b - a) s) v))
    (fun {a b s} g _ _ => (k a g).exists_matrix (ι b ∘ₗ (M.act a b (Y.all.of (b - a) s)).hom))
    (fun g _ m l p q r => eq g r.1 (by rw [Matrix.add_mul, p.1, q.1]) (by simp [add_mulVec, p.2, q.2, r.2, Tests.Filtration.of_add m l]))
    fun g _ _ m l p q => ⟨Y.all.mul_mem_sub m l, fun _ r => eq g (by rw [Matrix.mul_assoc, p.1]) r.1 (by simp [← mulVec_mulVec, p.2, q.2, r.2, ← Tests.Filtration.act_of M m l])⟩
  have one {a} (g : G a) : R.act a a 1 = (Q a).map od := have p := spec g g (R.one a); eq g p.1 (k a g).idem (by simp [p.2, (k a g).fix, Tests.Filtration.of_one, M.act_one])
  refine ⟨R, ⟨fun g => one g ▸ k _ g, fun p q m => (spec p q m).2⟩, fun a => ?_⟩
  by_cases g : G a; swap; exact ⟨⟨0, by simp [R.off _ (g ·.1)]⟩, fun _ => by rw [R.off _ (g ·.1), R.off _ (g ·.1), smul_zero]⟩
  exact one g ▸ ⟨⟨_, rfl⟩, fun c => have p := spec g g (const_mem_sub c a)
    eq g p.1 (by rw [Matrix.smul_mul, (k a g).idem]) fun v => by rw [p.2, (h a g).const, smul_mulVec, (k a g).fix]⟩

theorem exists_action (h : ∀ a, G a → ∃ (k : ℕ) (f : M.obj a →ₗ[Fᵐᵒᵖ] Fin k → F), Embeds M f) (thick : ∀ e, G e → IsThick M e) :
    ∃ (A : Action G (emb Y.C F)) (ι : _), A.R.IsRowMatrixModel M ι ∧ A.n = (⌈dim M ·⌉₊) := by
  choose! ι h using fun a g => (h a g).choose_spec.choose_spec.exists_small
  obtain ⟨R, of, k⟩ := exists_shown h
  have len {a} (g : G a) : dim M a = R.dim a := reach_one.symm.trans (of.reach g g (R.one a))
  have key {a ε} {θ : ℝ} (g : G a) (p : 0 < θ) (l : ∀ s ∈ Y.all.sec ↑(θ • 𝐡), IsUnit s → dim M a + dim M (a + θ • 𝐡) - 2 * reach M a (a + θ • 𝐡) s ≤ ε) :
      R.dim (a + θ • 𝐡) ≤ R.dim a + ε ∧ R.Kernels a (θ • 𝐡) ε := by
    replace l s (m : s ∈ Y.all.sec ↑(θ • 𝐡)) (u : IsUnit s) : R.dim a + R.dim (a + θ • 𝐡) - 2 * Mx.rk (R.act a (a + θ • 𝐡) s) ≤ ε := by
      linarith [len g, len (G.up g p), of.reach g (G.up g p) (mem_step m a), l s m u]
    obtain ⟨z, m, u⟩ := Y.exists_central (Divisors.smul_mem p.le H.2)
    exact ⟨by linarith [l z m u, R.rk_le_left (mem_step (u := θ • 𝐡) m a)], fun s m u => by linarith [l s m u, R.rk_le_right (mem_step m a)]⟩
  refine ⟨⟨_, R, fun {a b s} g m => ?_, (k · |>.2), fun g p => ((thick _ g _ p).and self_mem_nhdsWithin).mono fun _ h => key g h.2 fun _ => h.1 (.inl rfl) rfl,
    fun {a _} g p => ((thick a g _ p).and ((G.down g).and self_mem_nhdsWithin)).mono fun θ h => by
      simpa only [sub_add_cancel] using key h.2.1 h.2.2 fun _ => h.1 (.inr (sub_add_cancel ..)) rfl⟩, ι, of, rfl⟩
  obtain ⟨c, u, e, turn⟩ := exists_common g s fun p : _ × _ => R.act a b s p.1 p.2
  obtain ⟨Q, q⟩ := (k a).1
  replace e := congrArg (R.act a b) e
  rw [← R.mul' (fun _ h => h) m (const_mem_sub c b), ← R.mul' (fun h _ => h) (const_mem_sub c a) (Y.hasSwaps.copy g m), (k a).2, (k b).2, Matrix.smul_mul, R.one_mul m,
    show ev (emb Y.C F (UltraPower.mk late c)) • R.act a a 1 = op (ev (emb Y.C F (UltraPower.mk late c))) • R.act a a 1 from q ▸ Matrix.ext fun _ _ => commute_evenEmbedding_oddEmbedding ..,
    Matrix.mul_smul, R.mul_one (Y.hasSwaps.copy g m)] at e
  exact Matrix.ext fun i j => ((u.map (emb Y.C F)).map ev).mul_right_cancel ((congrFun₂ e i j).symm.trans (turn (i, j)))

end FormsAsCovers.Summit.Weak
