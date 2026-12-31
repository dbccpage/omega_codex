import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GeneratorMaps

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over RamanujanBound Matrix
open Free (act act_act act_one act_lim Gives)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β : Type} [OpField K] [OpField F] [Fintype α] [Fintype β]

theorem lies_of_commute (J : Site ↪ Site) {x : K} (h : ∀ c, Commute (move J c) x) : Lies (Set.range J)ᶜ x := by
  obtain ⟨T, c, o⟩ := exists_lies x
  refine ⟨T \ .range J, Set.inter_subset_right, c.mono Set.inter_subset_left, fun g fix => ?_⟩
  obtain ⟨θ, u, l, e⟩ := OpField.swaps g _ (fun _ => x) (c.mono Set.inter_subset_left) fix
  obtain ⟨k, same, l⟩ := Free.exists_into c l J
  obtain ⟨t, -, m⟩ := exists_moved (J := J) (l.mono ((Set.union_subset (fun _ m => not_not.1 fun n => m.2 ⟨m.1, n⟩) le_rfl).trans Set.image_univ.ge))
  refine u.mul_left_injective ((e 0).symm.trans (MulAction.injective k ?_))
  simp only [smul_mul', o.fixed same, ← m, (h t).eq]

theorem exists_kernel {T} (N : Matrix α β K) (o : ∀ a b, Lies T (N a b)) {J : Site ↪ Site} (sub : .range J ⊆ T) :
    ∃ X : Matrix β β K, (∀ a b, Lies T (X a b)) ∧ Mx.img X = Mx.ker N := by
  classical
  obtain ⟨R, e, -⟩ := Mx.regular N
  obtain ⟨A, le, c, l⟩ := (lies_pi.2 fun a => lies_pi.2 (o a)).exists_countable
  obtain ⟨g, fix, k⟩ := Free.exists_into c (Nominal.lies fun b a => R b a) J
  have same (a b) : g • N a b = N a b := congrFun₂ (l.fixed fix) a b
  replace e : N * of (g • R · ·) * N = N := Matrix.ext fun a b => by
    simpa only [mul_apply, Finset.smul_sum, smul_mul', same, of_apply] using congrArg (g • · a b) e
  refine ⟨1 - of (g • R · ·) * N, fun a b => (lying K T).sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ((lying K T).sum_mem fun i _ =>
    (lying K T).mul_mem (((k.apply a).apply i).mono (Set.union_subset (Set.inter_subset_left.trans le) sub)) (o i b)), le_antisymm ?_ fun x m => ⟨x, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; simp [Matrix.mul_sub, ← Matrix.mul_assoc, e]
  · simp [sub_mulVec, ← mulVec_mulVec, Mx.mem_ker.1 m]

theorem exists_extend {A : Type} [AddCommGroup A] [Module Kᵐᵒᵖ A] {X Z : Submodule Kᵐᵒᵖ A} {n : ℕ} (l : X ≤ Z) (h : Rk Z ⊥ = n) (f : X →ₗ[Kᵐᵒᵖ] β → K) :
    ∃ g : A →ₗ[Kᵐᵒᵖ] β → K, ∀ x : X, g x = f x := by
  obtain ⟨φ, z⟩ := exists_functionals h
  obtain ⟨E, s⟩ := exists_shows (ι := LinearMap.pi φ ∘ₗ X.subtype) (bot_unique <| le_of_le_of_eq (by
    rw [LinearMap.ker_comp, ← X.ker_subtype, ← Submodule.comap_bot X.subtype, Rk.comap_comap, X.range_subtype]; exact Rk.mono_left (inf_le_inf_right _ l)) z)
  obtain ⟨A, -, e⟩ := s.exists_matrix f
  exact ⟨Mx.lin A ∘ₗ .pi φ, e⟩

def PermutationTwist (_ : 𝔖) (N : Type) : Type := N

namespace PermutationTwist
variable {N N' : Type} [AddCommGroup N] [Module Kᵐᵒᵖ N] [AddCommGroup N'] [Module Kᵐᵒᵖ N'] (g : 𝔖)

instance instAddCommGroup : AddCommGroup (PermutationTwist g N) := ‹_›
instance : Module Kᵐᵒᵖ (PermutationTwist g N) := .compHom N (MulSemiringAction.toRingHom 𝔖 K g).op

def val : PermutationTwist g N ≃+ N := .refl _

def map (f : N →ₗ[Kᵐᵒᵖ] N') : PermutationTwist g N →ₗ[Kᵐᵒᵖ] PermutationTwist g N' := ⟨f.toAddHom, fun c => f.map_smul (op (g • c.unop))⟩

def sub (X : Submodule Kᵐᵒᵖ N) : Submodule Kᵐᵒᵖ (PermutationTwist g N) := ⟨X.toAddSubmonoid, fun c _ m => X.smul_mem (op (g • c.unop)) m⟩

theorem Rk_sub (X Y : Submodule Kᵐᵒᵖ N) : Rk (sub g X) (sub g Y) = Rk X Y :=
  (Free.Rk_transport (M := PermutationTwist g N) (N := N) (X := sub g X) (Y := sub g Y) (X' := X) (Y' := Y) (MulSemiringAction.toRingEquiv 𝔖 K g) (val g) (fun _ _ => rfl)
    (fun _ => .rfl) fun _ => .rfl).symm

end PermutationTwist

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {u v w : ℝ × ℝ} {a b c : Deg H} {M : Y.Mod H}
  (L : Flat fun _ => M)

theorem exists_limMap (f : I → M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) : ∃ g : L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L.mod.obj b, ∀ x, g (L.lim a x) = L.lim b fun q => f q (x q) := by
  obtain ⟨g, e⟩ : ∃ g : L.mod.obj a →+ L.mod.obj b, ∀ x, g (L.lim a x) = L.lim b fun q => f q (x q) :=
    ⟨_, (L.lim a).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv L.lim_surjective)
      ⟨(L.lim b).comp (AddMonoidHom.pi fun q => (f q).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ q)), fun x z => L.lim_eq_zero.2 <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (L.lim_eq_zero.1 z) (fun _ => bot_le) fun q => by
          simpa [Submodule.map_span] using Rk.map_le (f q) (Y.Cᵐᵒᵖ ∙ x q) ⊥⟩⟩
  refine ⟨⟨g, MulOpposite.forall.2 <| mk₃_surjective.forall.2 fun c => L.lim_surjective.forall.2 fun x => ?_⟩, e⟩
  change g _ = op (mk₃ c : Y.flat.C) • g _
  rw [← L.lim_smul, e, e, ← L.lim_smul]; simp only [LinearMap.map_smul]

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S) {x : AmbientSpace Y.C F} {z : I → F}

def reserved : Set Site := S.A ∪ S.B ∪ .range T.spare

variable (M) in
structure Maps (a b : Deg H) where
  app : I → ∀ v, M.obj (a + T.deg v) →ₗ[Y.Cᵐᵒᵖ] M.obj (b + T.deg v)
  comm (q : I) {u v w : ℝ × ℝ} {s : Y.Ring} : v + u ≤ w → s ∈ Y.all.sec (T.deg u) → Lies T.reserved s → ∀ x, app q w (mul M _ _ s x) = mul M _ _ s (app q v x)

variable {T}

def Maps.lim (f : T.Maps M a b) (v : ℝ × ℝ) := (exists_limMap L (f.app · v)).choose

theorem Maps.lim_lim (f : T.Maps M a b) (x) : f.lim L v (L.lim _ x) = L.lim _ fun q => f.app q v (x q) := (exists_limMap L (f.app · v)).choose_spec x

theorem act_seq {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec (T.deg u)) (p : 0 ≤ u) (l : v + u ≤ w) (x) :
    act L (a + T.deg v) (a + T.deg w) (Y.seq s) (L.lim _ x) = L.lim _ fun q => mul M _ _ (s q) (x q) := act_lim L (fun q => Y.sec_le (T.step l) (m q)) (T.wide m p l) x

theorem Maps.lim_act (f : T.Maps M a b) {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec (T.deg u)) (o : ∀ q, Lies T.reserved (s q)) (p : 0 ≤ u) (l : v + u ≤ w) (x) :
    f.lim L w (act L _ _ (Y.seq s) x) = act L _ _ (Y.seq s) (f.lim L v x) := by
  obtain ⟨x, rfl⟩ := L.lim_surjective x
  rw [act_seq L m p l, f.lim_lim, f.lim_lim, act_seq L m p l]; exact congrArg _ (funext fun q => f.comm q l (m q) (o q) _)

variable (T M) in
structure Letter (a : Deg H) where
  h : Deg H
  ξ : I → M.obj h
  good : IsGood S ξ
  f : T.Maps M h a

namespace Letter
variable (e : T.Letter M a)

def π (v : ℝ × ℝ) (x : AmbientSpace Y.C F) : L.mod.obj (a + T.deg v) := e.f.lim L v (T.π L e.ξ _ x)

theorem π_one (l : v ≤ w) (m : x ∈ S.O v) : e.π L w x = act L _ _ 1 (e.π L v x) := by
  have k := e.f.lim_act L (u := 0) (s := 1) (fun _ => Y.all.one (T.nonneg le_rfl)) (fun _ => .of_fixed smul_one) le_rfl ((add_zero v).trans_le l)
  rw [Y.seq.map_one] at k; rw [π, T.π_one L e.good l m, k, π]

theorem act_π (m : vec Y.C z ∈ S.O v) {s : I → Y.Ring} (k : ∀ q, s q ∈ Y.all.sec (T.deg u)) (o : ∀ q, Lies T.reserved (s q)) (p : 0 ≤ u) (l : v + u ≤ w) {y}
    (g : Gives L S.κ e.ξ (e.h + T.deg w) (fun q => ev (Y.fn (s q)) * T.ι (z q)) (L.lim _ y)) :
    act L _ (a + T.deg w) (Y.seq s) (e.π L v (vec Y.C z)) = L.lim _ fun q => e.f.app q w (y q) := by
  rw [π, ← e.f.lim_act L k o p l, ← e.f.lim_lim, (T.sends L e.good m).eq_of_gives e.good (T.wide k p l) g]; rfl

theorem exists_ψ (v) : ∃ g : AmbientSpace Y.C F →ₗ[(Up Y.C)ᵐᵒᵖ] PermutationTwist S.γ (L.mod.obj (a + T.deg v)), ∀ x ∈ S.O v, PermutationTwist.val _ (g x) = e.π L v (S.Θ x) := by
  obtain ⟨n, l⟩ := exists_nat_ge (max v.1 v.2)
  obtain ⟨g, k⟩ := exists_extend (n := n * n) (β := Fin (L.n (a + T.deg v))) (S.O_mono (b := (n, n)) (max_le_iff.1 l)) (by simp [S.Rk_O, area])
    ⟨⟨fun x i => S.γ • (e.π L v (S.Θ x)).1 i, fun x y => funext fun i => by
      rw [Submodule.coe_add, S.Θ_add x.2 y.2, π, T.π_add L e.good (S.Θ_mem x.2) (S.Θ_mem y.2), LinearMap.map_add]; exact smul_add ..⟩, fun c x => funext fun i => by
      refine (congrArg (S.γ • ·.1 i) ((congrArg (e.π L v) (S.Θ_smul x.2 c.unop)).trans
        ((congrArg _ (T.π_smul L e.good (S.Θ_mem x.2) _)).trans (LinearMap.map_smul ..)))).trans ((smul_mul' ..).trans (congrArg _ (S.smul_smul c.unop)))⟩
  refine ⟨PermutationTwist.map S.γ (Mx.lin (L.limit.act _ _ 1)).rangeRestrict ∘ₗ ⟨⟨fun x i => S.γ • x i, fun _ _ => funext fun _ => smul_add ..⟩, fun _ _ => funext fun _ => smul_mul' ..⟩ ∘ₗ g,
    fun x m => Subtype.ext (.trans (congrArg (L.limit.act _ _ 1 *ᵥ ·) (funext fun i => ?_)) ((L.limit.of_module.shows _).fix (e.π L v (S.Θ x))))⟩
  exact (congrArg (S.γ • · i) (k ⟨x, m⟩)).trans (S.smul_smul _)

def ψ (v : ℝ × ℝ) := (e.exists_ψ L v).choose

theorem val_ψ (m : x ∈ S.O v) : PermutationTwist.val _ (e.ψ L v x) = e.π L v (S.Θ x) := (e.exists_ψ L v).choose_spec x m

theorem lies_term {s} (m : s ∈ Y.all.sec (T.deg v)) (o : Lies S.Bᶜ s) (q i) :
    Lies (TestsBoundedBy.even '' S.B)ᶜ (L.ι q _ (e.f.app q v (mul M _ _ s (e.ξ q))) i) := by
  rw [← T.range_second, ← Set.range_comp]
  refine lies_of_commute (T.second.trans TestsBoundedBy.even) ((UltraPower.mk_surjective _).forall.2 fun c => ?_)
  have on : Lies S.B (Y.const (move T.second c)) := ((lies_move T.second (Nominal.lies c)).mono (by simp [T.range_second])).of fun g e =>
    funext fun n => ((emb _ _).map_smul' g _).symm.trans (congrArg _ (congrFun e n))
  have same : move (T.second.trans TestsBoundedBy.even) (UltraPower.mk late c) = ev (UltraPower.mk late (move T.second c)) := by
    obtain ⟨A, count, l⟩ := exists_lies (UltraPower.mk late c)
    obtain ⟨g, eg⟩ := Site.exists_extend count T.second.injective.injOn
    obtain ⟨k, ek⟩ := Site.exists_extend (count.image g) TestsBoundedBy.even.injective.injOn
    rw [map_move _ (UltraPower.mk late) fun _ _ => (UltraPower.smul_mk ..).symm, move_eq _ l eg, show ev _ = _ from move_eq _ (l.image g) ek, ← mul_smul]
    exact move_eq _ l fun s m => (ek _ ⟨s, m, rfl⟩).trans (congrArg _ (eg s m))
  have k := congrFun (L.even (q := q) (e.good.steady.plain.isOver _) (move T.second c) (e.f.app q v (mul M _ _ s (e.ξ q)))) i
  replace m := T.low (a := e.h) m le_rfl
  rw [← e.f.comm q (add_zero v).le (Y.sec_le (T.nonneg le_rfl) (Y.const_mem_sec _)) (on.mono fun _ m => .inl (.inr m)), Over.mul_mul m (const_mem_sub ..),
    show Y.const _ * s = s * Y.const _ from funext fun n => (Apart.commute ⟨_, on.apply n, o.apply n⟩).eq, ← Over.mul_mul (const_mem_sub ..) m, e.good.odd q,
    LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul] at k
  rw [same]; exact k.symm

end Letter

theorem exists_relations [Serves Y.C F] (e : α → T.Letter M a) (v) : ∃ z : Matrix α α (Up F), (∀ i j, S.IsPoly v (z i j) ∧ Lies S.Aᶜ (z i j)) ∧
    (∀ x : α → AmbientSpace Y.C F, (∀ i, x i ∈ S.O v) → ∑ i, (e i).π L v (S.Θ (x i)) = 0 → ∃ t : α → AmbientSpace Y.C F, ∀ i, ∑ j, z i j • t j = x i) ∧
    ∀ j {u w x}, x ∈ S.O u → v + u + ((1, 1) + (1, 1)) ≤ w → ∑ i, (e i).π L w (S.Θ (z i j • x)) = 0 := by
  classical
  obtain ⟨C⟩ := T.nonempty_exact v one_pos
  have off : S.A ∪ .range T.spare ⊆ S.Bᶜ := (S.disjoint.union_left T.disjoint).subset_compl_right
  have res : S.A ∪ .range T.spare ⊆ T.reserved := Set.union_subset_union_left _ Set.subset_union_left
  let η (q i) := Free.comb (C := Y.C) fun l => mul M _ ((e i).h + T.deg (v + (1, 1))) (C.β q l) ((e i).ξ q)
  have : ∀ q, ∃ X : Matrix (α × Fin (S.n q)) (α × Fin (S.n q)) Y.C, (∀ a b, Lies (TestsBoundedBy.even '' S.B)ᶜ (X a b)) ∧
      ∀ c, c ∈ Mx.img X ↔ (∀ p, S.cut q v * c p = c p) ∧ ∑ i, (e i).f.app q _ (η q i fun l => c (i, l)) = 0 := fun q => by
    have odd : Set.range TestsBoundedBy.odd ⊆ (TestsBoundedBy.even '' S.B)ᶜ := (disjoint_halves.mono_left (Set.image_subset_range ..)).subset_compl_left
    obtain ⟨X, o, k⟩ := exists_kernel (fromRows (diagonal fun _ => S.cut q v - 1)
      (of fun r (p : α × Fin (S.n q)) => L.ι q _ ((e p.1).f.app q (v + (1, 1)) (mul M _ _ (C.β q p.2) ((e p.1).ξ q))) r)) (Sum.rec (fun a b => by
        rw [fromRows_apply_inl, diagonal_apply]; split_ifs
        exacts [(lying Y.C _).sub_mem ((lying Y.C _).mul_mem ((lies_move _ (S.lies_V q v)).mono
          ((Set.disjoint_image_iff TestsBoundedBy.even.injective).2 S.disjoint).subset_compl_right) ((lies_range_odd_oddEmbedding _).mono odd)) (one_mem _), (lying Y.C _).zero_mem])
        fun r p => (e p.1).lies_term L (C.num q p.2) (((C.lies q).2.1.apply _).mono off) q r) odd
    have := (e ·|>.good.steady.plain.space (a + T.deg (v + (1, 1))))
    refine ⟨X, o, fun c => ?_⟩
    rw [k, Mx.mem_ker, fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
    refine and_congr (by simp only [funext_iff, mulVec_diagonal, sub_one_mul, Pi.zero_apply, sub_eq_zero]) ?_
    obtain n | ⟨⟨i⟩⟩ := isEmpty_or_nonempty α
    · simp [funext_iff, mulVec, dotProduct]
    have := this i
    rw [← (L.ι q _).map_eq_zero_iff (LinearMap.ker_eq_bot.1 (bot_unique (QuaternionForms.saturated_bot ((L.of q).shows _).ker)))]
    refine Eq.congr_left (funext fun r => ?_)
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, η, Free.comb_apply, map_sum, LinearMap.map_smul, Finset.sum_apply]; rfl
  choose X o mem using this
  obtain ⟨z, poly, big, small⟩ := S.exists_matrix X o fun q a b => ((mem q (X q · b)).1 ⟨Pi.single b 1, by rw [Mx.lin_apply, mulVec_single_one]; rfl⟩).1 a
  refine ⟨z, poly, fun x m zero => ?_, fun j u w x m l => ?_⟩
  · choose c has k using fun i => S.O_le _ (S.Θ_mem (m i))
    have val (i) : act L _ _ (Y.seq C.σ) ((e i).π L v (S.out (c i))) = L.lim _ fun q => (e i).f.app q _ (η q i (c i q)) :=
      (e i).act_π L (show S.out (c i) ∈ _ from k i ▸ S.Θ_mem (m i)) C.den (fun q => (C.lies q).1.mono res) zero_le_one le_rfl (gives_out L _ C le_rfl (has i))
    replace zero := congrArg (act L _ (a + T.deg (v + (1, 1))) (Y.seq C.σ)) zero
    simp only [map_sum, ← k, val, LinearMap.map_zero] at zero
    rw [← map_sum, Finset.sum_fn, L.lim_eq_zero] at zero
    obtain ⟨t, one, zero⟩ := exists_kill (K := Y.C) _ fun ε p => zero.eventually_le_const (ENNReal.ofReal_pos.2 p)
    refine (big (fun i q => op (t q) • c i q) fun q => (mem ..).2 ⟨fun p => (has p.1).smul t q p.2, .trans ?_ (zero q)⟩).imp fun _ h i => ?_
    · simp only [Finset.smul_sum, ← LinearMap.map_smul]
    · rw [h, ← S.op_out, one, op_one, one_smul, k, S.Θ_Θ (m i)]
  obtain ⟨d, col, k⟩ := small j (S.O_le _ m)
  obtain ⟨C'⟩ := (T.clear' u).nonempty (fun q p => T.ι.lies_iff.2 ((lying F _).mul_mem (S.lies_E' ..) ((emb _ F).lies_iff.2 (S.lies_V' ..)))) T.spare one_pos
  have res' : S.B ∪ .range T.spare ⊆ T.reserved := Set.union_subset_union_left _ Set.subset_union_right
  have inn (i) : S.both (d i) ∈ S.O (v + u) := (k i).2 ▸ S.Θ_mem ((poly i j).1.mem m)
  have l' : v + (1, 1) + (u + (1, 1)) ≤ w := by rwa [add_add_add_comm]
  have two : (0 : ℝ × ℝ) ≤ (1, 1) + (1, 1) := add_nonneg zero_le_one zero_le_one
  have den (q) : (C'.σ * C.σ) q ∈ Y.all.sec (T.deg ((1, 1) + (1, 1))) := by rw [map_add]; exact Y.all.mul (C'.den q) (C.den q)
  have val (i) : act L _ _ (Y.seq (C'.σ * C.σ)) ((e i).π L (v + u) (S.both (d i))) =
      L.lim _ fun q => (e i).f.app q w (∑ p, mul M _ _ (C'.β q p) (η q i (d i q p.1 p.2))) := by
    refine (e i).act_π L (inn i) den (fun q => (lies_prod.2 ⟨(C'.lies q).1.mono res', (C.lies q).1.mono res⟩).of (by simp +contextual)) two l ?_
    choose y left right le using fun q => exists_gcd (C'.y q) (Y.fn (C'.σ q) * C.y q)
    have low (q p) := T.low (a := (e i).h) (C.num q p) le_rfl
    have high (q p) := Y.sec_le (T.step (a := (e i).h) l') (C'.num q p)
    refine (congrArg₂ (fun z y => Gives L S.κ (e i).ξ _ z (L.lim _ y)) (funext fun q => ?_) (funext fun q => ?_)).mp (gives_comb L (e i).ξ
      (a := fun q (p : (_ × _) × _) => Y.fn (C'.σ q) * T.ι (S.E' q p.1.1 p.1.2 * emb _ _ (S.V' q u)) * (Y.fn (C.σ q) * T.ι (S.pad q v p.2)))
      (null_of_le C'.null (null_mono C.null fun _ => Laurent.rank_mul_le_right ..) le) (fun q p => Y.all.mul_mem_sub (low q p.2) (high q p.1)) (fun q p => ?_) fun q p => d i q p.1.1 p.1.2 p.2)
    all_goals have comm {s : Y.Fn} (o : Lies (S.A ∪ .range T.spare) s) (j l) : Commute (T.ι (S.E' q j l * emb _ _ (S.V' q u))) s :=
      Apart.commute ⟨_, T.ι.lies_iff.2 ((lying F _).mul_mem (S.lies_E' ..) ((emb _ F).lies_iff.2 (S.lies_V' ..))), o.mono off⟩
    · have swap (l) : Commute (ev (emb _ F (S.V' q u))) (ev (S.pad q v l)) :=
        (commute_off (S.off (S.lies_V' ..)) ((lying F _).mul_mem (S.lies_E ..) ((emb _ F).lies_iff.2 (S.lies_V ..)))).map ev
      have same (j a l) : ev (S.E' q j a * emb _ _ (S.V' q u)) * (ev (S.pad q v l) * emb _ _ (d i q j a l)) = ev (S.E' q j a) * (ev (S.E q l) * emb _ _ (d i q j a l)) := by
        rw [map_mul, mul_assoc, (swap l).left_comm, ← map_ev, ← map_mul, ((k i).1 ..).1, Pads.pad, map_mul ev, mul_assoc, ← map_ev, ← map_mul, Pads.V_mul ((k i).1 ..).2]
      simp only [comb_eq, Fintype.sum_prod_type, map_sum, Finset.mul_sum, ← same]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc (Y.fn _), (comm ((C.lies q).1.of fun g e => by rw [← fn_smul, e]) j a).left_comm]
      simp only [Pi.mul_apply, map_mul, map_ev, T.const, mul_assoc]
    · simp only [η, Free.comb_apply, map_sum, LinearMap.map_smul, Over.mul_mul (low ..) (high ..)]; exact Fintype.sum_prod_type _
    · obtain ⟨s, e⟩ := C.dvd q p.2
      rw [eq_add_of_sub_eq e, mul_add, map_mul Y.fn, add_sub_assoc, ← sub_mul]
      refine .add (Dvd.dvd.trans ⟨_, (right q).symm⟩ ?_) ((Dvd.dvd.trans ⟨_, (left q).symm⟩ (C'.dvd q p.1)).mul_right _)
      rw [mul_assoc, (comm (C.lies q).2.2 ..).left_comm, ← mul_assoc]; exact dvd_mul_right ..
  have zero : act L _ (a + T.deg w) (Y.seq (C'.σ * C.σ)) (∑ i, (e i).π L (v + u) (S.both (d i))) = 0 := by
    simp only [map_sum, val]
    rw [← map_sum, Finset.sum_fn]
    refine .trans (congrArg _ (funext fun q => Finset.sum_comm.trans (Finset.sum_eq_zero fun p _ => ?_))) (L.lim _).map_zero
    simp only [(e _).f.comm q l' (C'.num q p) (((C'.lies q).2.1.apply p).mono res')]
    rw [← map_sum, ((mem ..).1 (col q p.1 p.2)).2, map_zero]
  have le := (le_add_of_nonneg_right two).trans l
  have one : 1 ∈ Y.wideSec ↑(a + T.deg w - (a + T.deg (v + u))) := Y.wide.one ((T.nonneg le_rfl).trans (T.step (by simpa using le)))
  have wide {σ} (n : Free.IsNarrow Y σ) : mk₃ σ ∈ Y.wideSec ↑(a + T.deg w - (a + T.deg w)) := let ⟨_, e, m, _⟩ := n.exists (a + T.deg w); e ▸ m
  simp only [(k _).2, (e _).π_one L le (inn _)]
  refine (C.narrow.bijective L _).1 ((C'.narrow.bijective L _).1 ?_)
  rw [← map_sum, act_act L (wide C.narrow) (wide C'.narrow), act_act L one (Y.wide.mul_mem_sub (wide C.narrow) (wide C'.narrow)), _root_.mul_one,
    LinearMap.map_zero, LinearMap.map_zero, ← seq_apply, ← seq_apply, ← RingHom.map_mul, zero]

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
