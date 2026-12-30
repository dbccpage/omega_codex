import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GermModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ModelScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.MeanDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleBoxRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (steady_mem)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open FormsAsCovers.Summit.Products (xs)
open FormsAsCovers.Summit.Prime.Yoneda (Mean ray)

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {P F K α β : Type} [OpField F] [Divisors P] [Ring K] [Algebra ℚ K] [BigLength K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site}
  {g o z z' : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {O : Finer.Over (Y.all.deg H)}
  {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {φ : O.B' →+* ℕ → Y.flat.Fn} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s : α → β → Y.flat.Fn} {y : Y.flat.Fn}
  {W : Set (Deg H)}

variable (L a b s) in
def applied : (∀ i, L.mod.obj (a i)) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ j, L.mod.obj (b j) := .pi fun j => ∑ i, act L (a i) (b j) (s i j) ∘ₗ .proj i

omit [Fintype β] in
theorem applied_apply (v j) : applied L a b s v j = ∑ i, act L (a i) (b j) (s i j) (v i) := LinearMap.sum_apply ..

theorem exists_entry (q : Query (Y.all.deg H) W) (i j) : ∃ s ∈ Y.all.sec ↑((q.b j).1 - (q.a i).1), Y.all.of ((q.b j).1 - (q.a i).1) s = q.s i j :=
  Tests.Filtration.exists_of (q.mem i j)

omit [Algebra ℚ K] in
theorem mrank_empty (a : Empty → Deg H) (b : β → Deg H) (x) (V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)) : mrank a b x V = 0 := by
  rw [mrank, CategoryTheory.Limits.biproduct.hom_ext' (CategoryTheory.Limits.biproduct.matrix fun i j => V.act (a i) (b j) (x i j)) 0 (·.elim)]; simp

def entry (q : Query (Y.all.deg H) W) (i : Fin q.m) (j : Fin q.n) : Y.Ring := (exists_entry q i j).choose

def targets (q : Query (Y.all.deg H) W) : Query (Y.all.deg H) W :=
  ⟨q.n, q.n, q.b, q.b, fun i j => if i = j then 1 else 0, fun i j => by split_ifs with e; exacts [by rw [e, sub_self]; exact SetLike.GradedOne.one_mem, zero_mem _]⟩

namespace Subquotient
variable (Q : Subquotient L J near)

variable (a b s y g) in
def boxRank : ℝ := xs ((Submodule.pi .univ (Q.N <| a ·)).map (applied L a b s)) (.pi .univ fun j => Q.K (b j) ⊔ (act L (b j - g) (b j) y).range)

theorem boxRank_le {a' : α → Deg H} {b' : β → Deg H} {e : Deg H} {x : (Subring.center Y.Ring)ˣ} (up : x.1.1 ∈ Y.all.sec e) (down : x⁻¹.1.1 ∈ Y.all.sec ↑(-e))
    (ms : ∀ i j, s i j ∈ Y.wideSec ↑(b j - a i)) (my : y ∈ Y.wideSec g) (good : ∀ i, a i ∈ Q.good) (p : ∀ i, a i + e = a' i) (q : ∀ j, b j + e = b' j) :
    Q.boxRank g a' b' s y ≤ Q.boxRank g a b s y := by
  obtain rfl := funext p; obtain rfl := funext q
  have swap {c c' k k' : Deg H} {t} (m : t ∈ Y.wideSec ↑(k - c)) (u : c + e = c') (v : k + e = k') (w) :
      act L c' k' t (act L c c' (Y.steady x.1) w) = act L k k' (Y.steady x.1) (act L c k t w) := by
    subst u v
    rw [Free.act_act L (wide_step (steady_mem up) _) (by rwa [add_sub_add_right_eq_sub]), Free.act_act L m (wide_step (steady_mem up) _), (NearSectionPair.commute_steady x.1 t).eq]
  let f := LinearMap.piMap fun j => act L (b j) (b j + e) (Y.steady x.1)
  refine le_trans (Products.relLength_mono₂ ?_ ?_) ((Products.relLength_map_left f _ (.map f _)).trans_le (Products.relLength_mono₂ le_rfl (Submodule.le_comap_map ..)))
  · rintro _ ⟨v, m, rfl⟩
    refine ⟨_, ⟨fun i => act L _ (a i) (Y.steady x⁻¹.1) (v i), fun i _ => Q.keeps (good i) ?_ (m i trivial), rfl⟩, funext fun j => ?_⟩
    · obtain ⟨γ, k⟩ := exists_mover J x⁻¹.1.1
      rw [sub_add_cancel_left, ← smul_center γ, ← k]; exact Q.mem down
    change act L _ _ _ (applied L a b s _ j) = _
    simp only [applied_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← swap (ms i j) rfl rfl, Free.act_act L (by rw [sub_add_cancel_left]; exact steady_mem down) (wide_step (steady_mem up) _), ← map_mul, ← Subring.coe_mul, x.mul_inv,
      Subring.coe_one, map_one, Free.act_one]
  rintro _ ⟨v, m, rfl⟩ j -
  obtain ⟨k, mem, _, ⟨w, rfl⟩, eq⟩ := Submodule.mem_sup.1 (m j trivial)
  change act L _ _ _ (v j) ∈ _
  rw [← eq, LinearMap.map_add, ← swap (c' := b j + e - g) (by rwa [sub_sub_cancel]) (by abel) rfl]
  exact Submodule.add_mem_sup ((Q.fixed (steady_mem up)).2 (add_sub_cancel_left ..) mem) ⟨_, rfl⟩

variable {Q}

set_option maxHeartbeats 800000 in
theorem IsModule.boxRank (mod : Q.IsModule O φ V) (le : Q.K ≤ Q.N) {f : Axes.Form O.deg} {U} (quot : IsQuot f ((GrMod.twistF O.deg _ o).obj V) U) (val : φ f.x = fun _ => y)
    (mem : y ∈ near f.g) (pure : ∀ ⦃c c'⦄, c ∈ Q.good → c + f.g = c' → (Q.N c').comap (act L c c' y) ≤ Q.N c) {x : α → β → O.B'} (good : ∀ i, a i + o ∈ Q.good)
    (high : ∀ j, b j - f.g + o ∈ Q.good ∧ b j + o ∈ Q.good) (ms : ∀ i j, x i j ∈ O.deg (b j - a i) ∧ s i j ∈ near ↑(b j - a i) ∧ φ (x i j) = fun _ => s i j) :
    mrank a b x U = Q.boxRank f.g (a · + o) (b · + o) s y := by
  classical
  let Z := Submodule.pi .univ fun j => (Q.N (b j - f.g + o)).map (act L _ (b j + o) y)
  have zero (c c') : act L c c' 0 = 0 := LinearMap.ext fun v => by simpa using! Prime.Yoneda.act_sum L (a := c) (b := c') (α := Empty) (s := nofun) nofun v
  have key {α : Type} [Fintype α] {a : α → Deg H} {x : α → β → O.B'} {s : α → β → Y.flat.Fn} (good : ∀ i, a i + o ∈ Q.good)
      (ms : ∀ i j, x i j ∈ O.deg (b j - a i) ∧ s i j ∈ near ↑(b j - a i) ∧ φ (x i j) = fun _ => s i j) :=
    (quot.mrank_eq a b x).trans <| (mod.rank (a := (Sum.elim a (b · - f.g) · + o)) (b := (b · + o)) (x := Sum.elim x fun i j => if i = j then f.x else 0)
      (s := Sum.elim s fun i j => if i = j then y else 0) (Sum.rec good (high · |>.1)) (high · |>.2) (by
        rintro (i | i) j <;> rw [add_sub_add_right_eq_sub]
        · exact ms i j
        dsimp only [Sum.elim_inr]; split_ifs with e
        exacts [by rw [e, sub_sub_cancel]; exact ⟨f.mem, mem, val⟩, ⟨zero_mem _, zero_mem _, map_zero φ⟩])).trans <|
      congrArg (xs · (.pi .univ (Q.K <| b · + o))) (show _ = (Submodule.pi .univ (Q.N <| a · + o)).map (applied L _ (b · + o) s) ⊔ Z by
        have e (v) : applied L (Sum.elim a (b · - f.g) · + o) (b · + o) (Sum.elim s fun i j => if i = j then y else 0) v =
            applied L (a · + o) _ s (v <| .inl ·) + fun j => act L _ _ y (v (.inr j)) := funext fun j => by
          rw [Pi.add_apply, applied_apply, applied_apply, Fintype.sum_sum_type]
          exact congrArg _ ((Fintype.sum_eq_single j fun i n => by simp only [Sum.elim_inr, n, ite_false, zero]; rfl).trans (by simp))
        refine le_antisymm ?_ fun v m => ?_
        · rintro _ ⟨v, m, rfl⟩
          exact Set.mem_of_eq_of_mem (e v) (Submodule.add_mem_sup ⟨_, fun i _ => m (.inl i) trivial, rfl⟩ fun j _ => ⟨_, m (.inr j) trivial, rfl⟩)
        obtain ⟨_, ⟨u, p, rfl⟩, w, q, rfl⟩ := Submodule.mem_sup.1 m
        choose t q eq using (q · trivial)
        exact ⟨Sum.rec u t, fun i _ => i.rec (p · trivial) q, (e _).trans (congrArg _ (funext eq))⟩)
  have one := key good ms
  have two := (congrArg (· + _) (mrank_empty Empty.elim b Empty.elim U)).symm.trans <| (key (a := Empty.elim) (x := Empty.elim) (s := Empty.elim) (·.elim) (·.elim)).trans <|
    congrArg (xs · (.pi .univ (Q.K <| b · + o))) (sup_eq_right.2 (by rintro _ ⟨v, -, rfl⟩; exact Z.zero_mem))
  have sub : (Submodule.pi .univ (Q.N <| a · + o)).map (applied L _ (b · + o) s) ≤ .pi .univ (Q.N <| b · + o) := by
    rintro _ ⟨v, m, rfl⟩ j -
    rw [applied_apply]; exact sum_mem fun i _ => Q.keeps (high j).2 (by rw [add_sub_add_right_eq_sub]; exact (ms i j).2.1) (m i trivial)
  rw [Subquotient.boxRank]
  generalize (Submodule.pi .univ (Q.N <| a · + o)).map (applied L _ (b · + o) s) = A at one sub
  refine .trans (b := xs A (Z ⊔ .pi .univ (Q.K <| b · + o))) (by simp only [Prime.Yoneda.relLength_eq_mass_sup_sub, sup_assoc] at one two ⊢; linarith) ?_
  simp only [Prime.Yoneda.relLength_eq_mass_sup_sub]
  have row (j) : (act L (b j + o - f.g) (b j + o) y).range = (act L (b j - f.g + o) (b j + o) y).range := by rw [sub_add_eq_add_sub]
  suffices e : A ⊓ (Z ⊔ .pi .univ (Q.K <| b · + o)) = A ⊓ .pi .univ fun j => Q.K (b j + o) ⊔ (act L (b j + o - f.g) (b j + o) y).range by
    rw [← Prime.Yoneda.relLength_eq_mass_sup_sub, ← Prime.Yoneda.relLength_eq_mass_sup_sub, xs, xs, ← Rk.inf_self A, inf_comm, e, inf_comm, Rk.inf_self]
  simp only [row]
  refine (inf_le_inf_left _ (sup_le (Submodule.pi_mono fun _ _ => le_sup_of_le_right LinearMap.map_le_range) (Submodule.pi_mono fun _ _ => le_sup_left))).antisymm fun v m => ⟨m.1, ?_⟩
  choose k p w q e using fun j => Submodule.mem_sup.1 (m.2 j trivial)
  refine Submodule.mem_sup.2 ⟨w, fun j _ => ?_, k, fun j _ => p j, funext fun j => (add_comm ..).trans (e j)⟩
  obtain ⟨t, eq⟩ := q j
  exact ⟨t, pure (high j).1 (by abel) (Set.mem_of_eq_of_mem (s := Q.N (b j + o)) (eq.trans (eq_sub_of_add_eq' (e j))) (sub_mem (sub m.1 j trivial) (le _ (p j)))), eq⟩

variable (Q T o y) in
def HasMean (θ : ℝ × ℝ) (q : Query (Y.all.deg H) W) (σ ε : ℝ) : Prop :=
  Mean θ (fun v => |Q.boxRank (T.deg θ) (q.a · + o + T.deg v) (q.b · + o + T.deg v) (left Y J <| entry q · ·) y - σ * v.1|) ε

set_option maxHeartbeats 1600000 in
theorem IsModule.hasRanks (mod : Q.IsModule O φ V) (le : Q.K ≤ Q.N) (legs : AreLegs z z' T) (rich : HasUnits X)
    (lefts : ∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s) {f : Axes.Form O.deg} {x} {u : Y.flat.Fnˣ} {θ : ℝ × ℝ} {l l' ε δ : ℝ} (θ0 : 0 ≤ θ)
    (l0 : 0 < l) (l1 : 0 < l') (val : φ f.x = fun _ => x) (deg : f.g = plane z z' θ) (mem : x ∈ near f.g) (up : u.1 ∈ near ↑(T.deg θ - f.g)) (down : u⁻¹.1 ∈ Y.wideSec ↑(f.g - T.deg θ))
    (comm : Commute x u) (pure : ∀ c ∈ Q.good, (Q.N (c + T.deg θ)).comap (act L c _ (x * u)) ≤ Q.N c) (good : ∀ c ∈ W, c + o ∈ Q.good) {𝓕 : Finset (Query (Y.all.deg H) W)} {σ : _ → ℝ}
    (means : ∀ q ∈ 𝓕, ∀ r ∈ [q, targets q], Q.HasMean o T (x * u) θ r (σ r) ε) (small : (ε + ε) * l < δ) :
    HasRanks (l • z) (l' • z') ((GrMod.twistF O.deg _ o).obj V) f 𝓕 (σ · * l) (fun q => σ (targets q) * l) δ := by
  obtain ⟨⟨U, quot⟩, η, lo, hi⟩ := And.intro (exists_quot f ((GrMod.twistF O.deg _ o).obj V)) (exists_between ((lt_div_iff₀ l0).2 small))
  have unit (v : ℝ × ℝ) : (T.deg v - plane z z' v).1 ∈ Grand.Limit.units P := by
    have k (i j) := let ⟨n, φ, e⟩ := legs i j; (e ▸ X.unit n φ : (T.deg (i, j) - (i • z + j • z')).1 ∈ Grand.Limit.units P)
    refine Set.mem_of_eq_of_mem (congrArg Subtype.val (?_ : _ = v.1 • (T.deg ((1 : ℕ), (0 : ℕ)) - (1 • z + 0 • z')) + v.2 • (T.deg ((0 : ℕ), (1 : ℕ)) - (0 • z + 1 • z'))))
      (add_mem (Submodule.smul_mem _ v.1 (k 1 0)) (Submodule.smul_mem _ v.2 (k 0 1)))
    rw [show T.deg v = v.1 • T.deg ((1 : ℕ), (0 : ℕ)) + v.2 • T.deg ((0 : ℕ), (1 : ℕ)) by rw [← map_smul, ← map_smul, ← map_add]; simp]
    change _ - (v.1 • z + v.2 • z') = _; module
  have rows (c : W) {v} (p : 0 ≤ v) : c + o + T.deg v ∈ Q.good ∧ c + plane z z' v + o ∈ Q.good := have k := Q.up (good c c.2) (T.isConvex p)
    ⟨k, Set.mem_of_eq_of_mem (by abel) (Q.up (g := -(T.deg v - plane z z' v)) k (Divisors.unit_mem (neg_mem (unit v))))⟩
  have wide : x * u ∈ Y.wideSec (T.deg θ) := by simpa using Q.wide (Q.mul mem up)
  have range (c) : (act L (c - f.g) c x).range = (act L (c - T.deg θ) c (x * u)).range := by
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨v, rfl⟩
    · exact ⟨_, (Free.act_act L (by rwa [sub_sub_sub_cancel_left]) (by rwa [sub_sub_cancel]) v).trans (congrArg (act L _ c · v) (u.mul_inv_cancel_right x))⟩
    · exact ⟨_, Free.act_act L (by rw [sub_sub_sub_cancel_left]; exact Q.wide up) (by rw [sub_sub_cancel]; exact Q.wide mem) v⟩
  have same (q : Query (Y.all.deg H) W) {v} (p : θ ≤ v) : mrank (q.a · + plane z z' v) (q.b · + plane z z' v) (O.hom <| q.s · ·) U =
      Q.boxRank (T.deg θ) (q.a · + o + T.deg v) (q.b · + o + T.deg v) (left Y J <| entry q · ·) (x * u) := by
    have k (i j) := (exists_entry q i j).choose_spec
    rw [mod.boxRank (s := (left Y J <| entry q · ·)) le quot val mem ?_ (fun _ => (rows _ (θ0.trans p)).2)
      (fun j => ⟨by rw [add_sub_assoc, deg, ← map_sub]; exact (rows _ (sub_nonneg.2 p)).2, (rows _ (θ0.trans p)).2⟩)
      fun i j => by rw [add_sub_add_right_eq_sub]; exact ⟨O.mem (q.mem i j), Q.mem (k i j).1, (congrArg (φ <| O.hom ·) (k i j).2.symm).trans (lefts _ _ (k i j).1)⟩]
    · obtain ⟨e, a, b⟩ := (rich.isModel (Y := Y)).scalar (unit v)
      refine .trans (b := Q.boxRank (T.deg θ) (q.a · + plane z z' v + o) (q.b · + plane z z' v + o) (left Y J <| entry q · ·) (x * u)) (by simp only [Subquotient.boxRank, range])
        (le_antisymm (Q.boxRank_le (e := -(T.deg v - plane z z' v)) a (by rwa [neg_neg]) ?_ wide (fun _ => (rows _ (θ0.trans p)).1) (fun _ => by abel) fun _ => by abel)
          (Q.boxRank_le (e := T.deg v - plane z z' v) b a ?_ wide (fun _ => (rows _ (θ0.trans p)).2) (fun _ => by abel) fun _ => by abel))
      all_goals simp only [add_sub_add_right_eq_sub]; exact fun i j => Q.wide (Q.mem (k i j).1)
    rintro c _ m rfl w k
    refine pure c m ?_
    rw [Submodule.mem_comap, comm.eq, ← Free.act_act L (wide_step (Q.wide mem) c) (by rw [add_sub_add_left_eq_sub]; exact Q.wide up)]
    exact Q.keeps (Q.up m (T.isConvex θ0)) (by rwa [add_sub_add_left_eq_sub]) k
  obtain ⟨n, pos, all⟩ := ((eventually_gt_atTop 0).and (𝓕.eventually_all.2 fun q m => Mean.add (means q m (targets q) (by simp)) (means q m q (by simp)) η lo)).exists
  have p0 (i : ℕ) : 0 ≤ ray θ 0 i := add_nonneg ⟨le_rfl, zero_le_one⟩ (nsmul_nonneg θ0 _)
  refine ⟨U, n, fun i => ((ray θ 0 (n + i)).1 / l, (ray θ 0 (n + i)).2 / l'), quot, pos, fun i => ⟨div_nonneg (p0 _).1 l0.le, div_nonneg (p0 _).2 l1.le⟩, fun q m => ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const l0).eventually (all q m), (tendsto_natCast_atTop_atTop.const_mul_atTop
    (mul_pos (Nat.cast_pos.2 pos) (sub_pos.2 ((lt_div_iff₀ l0).1 hi)))).eventually_ge_atTop (∑ i ∈ .range n, (|σ (targets q) * ((n + i + 1) • θ).1| + |σ q * ((n + i + 1) • θ).1|))]
    with p bound large
  refine le_trans ?_ ((add_le_add bound large).trans_eq (by ring))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have high : θ ≤ ray θ (p * l) (n + i + 1) := le_add_of_nonneg_of_le ⟨by positivity, zero_le_one⟩ (le_self_nsmul θ0 (by omega))
  have row : f.g + plane (l • z) (l' • z') ((ray θ 0 (n + i)).1 / l, (ray θ 0 (n + i)).2 / l') + p • l • z = plane z z' (ray θ (p * l) (n + i + 1)) := by
    have e (z z' : Deg H) (v : ℝ × ℝ) : plane z z' v = v.1 • z + v.2 • z' := rfl
    simp only [deg, e, smul_smul, div_mul_cancel₀ _ l0.ne', div_mul_cancel₀ _ l1.ne']; match_scalars <;> simp [Prime.Yoneda.ray] <;> ring
  have total (c : Fin q.n → Deg H) : ∑ j, len (U.obj (c j)) = mrank c c (O.hom <| (targets q).s · ·) U := by
    rw [mrank, show CategoryTheory.Limits.biproduct.matrix _ = CategoryTheory.CategoryStruct.id _ from CategoryTheory.Limits.biproduct.hom_ext _ _ fun j =>
      CategoryTheory.Limits.biproduct.hom_ext' _ _ fun i => by obtain rfl | e := eq_or_ne i j <;> simp [targets, *]]; simp
  have near (a b c d : ℝ) : |a - b * l * c| ≤ |a - b * (c * l + d)| + |b * d| := le_of_eq_of_le (congrArg _ (by ring)) (abs_add_le ..)
  beta_reduce
  rw [row, total, add_add_add_comm, ← same q high, ← same (targets q) high]
  exact add_le_add (near ..) (near ..)

end Subquotient
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
